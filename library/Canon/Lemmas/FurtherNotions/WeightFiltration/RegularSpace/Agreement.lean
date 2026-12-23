/-
The weight filtration from one semi-simplicial variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Rows
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.Hypercovering

/-!
# Weights from one semi-simplicial variety

Let `X` be a semi-simplicial smooth projective variety over a space `T`, whose realisation has the
cohomology of `T`, for example a hypercovering.  Then the weight filtration of `T` is given by `X`
alone, because `X` and every other semi-simplicial variety map to a common hypercovering, and maps
are strict.

## Main results

* `FurtherNotions.WeightFiltration.RegularSpace.weightFiltration_eq_ker`
* `FurtherNotions.WeightFiltration.RegularSpace.nonempty_gr_linearEquiv`
-/

open AlgebraicTopology FurtherTheory Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {m r : ℕ}

/-- The composite of maps of truncated semi-simplicial varieties. -/
def TruncationHom.comp {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {h : r ≤ m} {D : SmoothTruncation Z r}
    {X Y : SmoothTruncation Z m} (g : TruncationHom le_rfl X Y) (f : TruncationHom h D X) :
    TruncationHom h D Y where
  toFun p hp x := g.toFun p (hp.trans_le h) (f.toFun p hp x)
  isRegular p hp := isRegularPairMap_comp (g.isRegular p _) (f.isRegular p hp)
  continuous p hp := (g.continuous p _).comp (f.continuous p hp)
  face_toFun p hp i x := (g.face_toFun p _ i _).trans (congrArg _ (f.face_toFun p hp i x))
  toBase_toFun p hp x := (g.toBase_toFun p _ _).trans (f.toBase_toFun p hp x)

/-- There is an empty variety. -/
theorem exists_isEmpty_points : ∃ S : SmoothProjectiveVariety, IsEmpty S.points :=
  ⟨⟨0, 0, 0, ∅, ⟨{1}, by simp⟩, fun _ ⟨_, h, _⟩ => h.elim⟩, ⟨fun x => x.2⟩⟩

namespace RegularSpace

variable {T : Type} [TopologicalSpace T] (𝓡 : RegularSpace T)

/-- A semi-simplicial variety over `T` and one with fewer levels have a sum. -/
theorem exists_sum (h : r ≤ m) {X : SmoothTruncation pointPair m}
    {ε : (levelSpace X).Augmentation T} (hε : ∀ h, 𝓡.IsRegular (ε.toFun h))
    {D : SmoothTruncation pointPair r} {η : (levelSpace D).Augmentation T}
    (hη : ∀ h, 𝓡.IsRegular (η.toFun h)) :
    ∃ (Y : SmoothTruncation pointPair m) (ζ : (levelSpace Y).Augmentation T)
      (f : TruncationHom le_rfl X Y) (g : TruncationHom h D Y), (∀ h, 𝓡.IsRegular (ζ.toFun h)) ∧
        ζ.comp f.levelSpaceHom = ε ∧ ζ.comp g.levelSpaceHom = η := by
  classical
  -- the levels of `D`, followed by empty varieties
  obtain ⟨O, hO, hO'⟩ : ∃ O : ℕ → SmoothProjectiveVariety, (∀ p : Fin r, D.obj p = O p) ∧
      ∀ p, r ≤ p → IsEmpty (O p).points := by
    obtain ⟨S, hS⟩ := exists_isEmpty_points
    exact ⟨fun p => if hp : p < r then D.obj ⟨p, hp⟩ else S, fun p => by simp, fun p hp => by
      beta_reduce
      rwa [dif_neg hp.not_gt]⟩
  obtain ⟨obj, face, hface, hcface, face_face, toBase, h1, h2, h3⟩ := D
  obtain rfl : obj = fun p : Fin r => O p := funext hO
  have hempty {p : ℕ} (hp : ¬p < r) : IsEmpty (O p).points := hO' p (not_lt.1 hp)
  let E : Extension X :=
    { obj := fun p _ => O p
      face := fun p hp i x => if h' : p + 1 < r then sumInl _ _ (face p h' i x) else
        ((hempty h').false x).elim
      isRegular_face := fun p hp i => by
        by_cases h' : p + 1 < r
        · simp only [h', dite_true]
          exact isRegularPairMap_comp (isRegularPairMap_sumHomeo_inl _ _) (hface p h' i)
        · exact fun x => ((hempty h').false x).elim
      face_face := fun p hp i j hij x => by
        by_cases h' : p + 2 < r
        · have h'' : p + 1 < r := by omega
          simp only [h', h'', dite_true, sumElim_inl]
          exact congrArg _ (face_face p h' i j hij x)
        · exact ((hempty h').false x).elim }
  -- the map of the sum to `T`
  have hreg (h0 : 0 < m) : ∃ κ : C((O 0).points, T), 𝓡.IsRegular κ ∧ ∀ h', κ = η.toFun h' := by
    by_cases h' : 0 < r
    · exact ⟨η.toFun h', hη h', fun _ => rfl⟩
    · obtain ⟨S, κ, hκ, -⟩ := 𝓡.exists_surjective
      have := 𝓡.comp hκ (f := fun x : (O 0).points => ((hempty h').false x).elim)
        fun x => ((hempty h').false x).elim
      exact ⟨⟨_, 𝓡.continuous this⟩, this, fun h'' => absurd h'' h'⟩
  choose κ hκ hκη using hreg
  have hζ h0 : 𝓡.IsRegular (sumElim (κ h0) (ε.toFun h0)) := 𝓡.isRegular_sumElim (hκ h0) (hε h0)
  let ζ : (levelSpace E.total).Augmentation T :=
    { toFun := fun h0 => ⟨sumElim (κ h0) (ε.toFun h0), 𝓡.continuous (hζ h0)⟩
      toFun_face := fun h0 x => by
        obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := sum_cases x
        · by_cases h' : 0 + 1 < r
          · have key i : sumElim (κ (Nat.lt_of_succ_lt h0)) (ε.toFun (Nat.lt_of_succ_lt h0))
                (E.totalFace 0 h0 i (sumInl _ _ x)) =
                  η.toFun (Nat.lt_of_succ_lt h') (face 0 h' i x) := by
              rw [← hκη, Extension.totalFace, sumElim_inl]
              simp only [E, h', dite_true]
              exact sumElim_inl _ _ _
            exact (key 0).trans ((η.toFun_face h' x).trans (key 1).symm)
          · exact ((hempty h').false x).elim
        · have key i : sumElim (κ (Nat.lt_of_succ_lt h0)) (ε.toFun (Nat.lt_of_succ_lt h0))
              (E.totalFace 0 h0 i (sumInr _ _ x)) =
                ε.toFun (Nat.lt_of_succ_lt h0) (X.face 0 h0 i x) :=
            (congrArg _ (sumElim_inr _ _ x)).trans (sumElim_inr _ _ _)
          exact (key 0).trans ((ε.toFun_face h0 x).trans (key 1).symm) }
  refine ⟨E.total, ζ, E.incl, ⟨fun p hp x => sumInl _ _ x, fun p hp =>
    isRegularPairMap_sumHomeo_inl _ _, fun p hp => (sumInlMap _ _).continuous, fun p hp i x => ?_,
    fun _ _ _ => Subsingleton.elim _ _⟩, hζ, ?_, ?_⟩
  · exact (sumElim_inl _ _ x).trans (dif_pos hp)
  · ext h0 x
    exact sumElim_inr _ _ x
  · ext h0 x
    exact (sumElim_inl _ _ x).trans (DFunLike.congr_fun (hκη _ h0) x)

/-- A semi-simplicial variety over `T` and one with fewer levels map to a common hypercovering. -/
theorem exists_isHypercovering_hom (h : r ≤ m) {X : SmoothTruncation pointPair m}
    {ε : (levelSpace X).Augmentation T} (hε : ∀ h, 𝓡.IsRegular (ε.toFun h))
    {D : SmoothTruncation pointPair r} {η : (levelSpace D).Augmentation T}
    (hη : ∀ h, 𝓡.IsRegular (η.toFun h)) :
    ∃ (Y : SmoothTruncation pointPair m) (ζ : (levelSpace Y).Augmentation T)
      (f : TruncationHom le_rfl X Y) (g : TruncationHom h D Y), (∀ h, 𝓡.IsRegular (ζ.toFun h)) ∧
        ζ.IsHypercovering ∧ ζ.comp f.levelSpaceHom = ε ∧ ζ.comp g.levelSpaceHom = η := by
  obtain ⟨S, θ, f, g, hθ, rfl, rfl⟩ := 𝓡.exists_sum h hε hη
  obtain ⟨E, ζ, hζ, hhyp, rfl⟩ := 𝓡.exists_extension hθ
  exact ⟨E.total, ζ, E.incl.comp f, E.incl.comp g, hζ, hhyp, rfl, rfl⟩

end RegularSpace

variable {T : Type} [TopologicalSpace T]

/-- The pull-back to the realisations along a map over `T`. -/
theorem map_realisationMap_comp {k : Type} [CommRing k] {h : r ≤ m}
    {D : SmoothTruncation pointPair r} {X : SmoothTruncation pointPair m} (f : TruncationHom h D X)
    (ε : (levelSpace X).Augmentation T) {i : ℕ} (c : singularCohomologyB k T k i) :
    singularCohomologyB.map k k i (ε.comp f.levelSpaceHom).realisationMap c =
      singularCohomologyB.map k k i f.realisation
        (singularCohomologyB.map k k i ε.realisationMap c) :=
  (LinearMap.congr_fun (congrArg (singularCohomologyB.map k k i)
    (ε.realisationMap_comp f.levelSpaceHom)) c).trans
      (LinearMap.congr_fun (singularCohomologyB.map_comp k k i _ _) c)

namespace RegularSpace

variable (𝓡 : RegularSpace T) {X : SmoothTruncation pointPair m}
  {ε : (levelSpace X).Augmentation T} (hε : ∀ h, 𝓡.IsRegular (ε.toFun h))

include hε in
/-- If the pull-back to the realisation of `X` is injective on the real cohomology of degree `i`,
then `W_k` of `H^i(T; ℚ)` is the kernel of the pull-back to the levels `p < i - k` of `X`. -/
theorem weightFiltration_eq_ker {i : ℕ} (hi : i + 1 < m)
    (hX : Function.Injective (singularCohomologyB.map ℝ ℝ i ε.realisationMap)) (k : ℕ)
    (h : i - k ≤ m) : 𝓡.weightFiltration i k = LinearMap.ker (singularCohomologyB.map ℚ ℚ i
      (ε.comp (firstLevelsHom X h).levelSpaceHom).realisationMap) := by
  refine le_antisymm (fun c hc => 𝓡.mem_weightFiltration.1 hc _ le_rfl _ _ fun h0 =>
    hε (h0.trans_le h)) fun c hc => 𝓡.mem_weightFiltration.2 fun r hr D η hη => ?_
  obtain ⟨Y, ζ, f, g, hζ, hY, rfl, rfl⟩ := 𝓡.exists_isHypercovering_hom (hr.trans h) hε hη
  have h1 : singularCohomologyB.map ℝ ℝ i (firstLevelsHom X h).realisation
      (singularCohomologyB.map ℝ ℝ i f.realisation
        (singularCohomologyB.map ℝ ℝ i ζ.realisationMap (realClass T i c))) = 0 := by
    refine (congrArg _ (map_realisationMap_comp f ζ _)).symm.trans ?_
    refine (map_realisationMap_comp (firstLevelsHom X h) _ _).symm.trans ?_
    refine (coefficientMap_map _ _ _).symm.trans ?_
    exact (congrArg _ hc).trans (map_zero _)
  obtain ⟨b, hb, hbc⟩ := f.exists_map_firstLevels_eq_zero h _ h1
  obtain ⟨b, rfl⟩ := (ζ.map_realisationMap_bijective (𝓡.isExactBelow hY ℝ ℝ) hi).2 b
  have h2 : b = realClass T i c := hX ((map_realisationMap_comp f ζ b).trans (hbc.trans
    (map_realisationMap_comp f ζ _).symm))
  have h3 : singularCohomologyB.map ℚ ℚ i
      (ζ.comp (firstLevelsHom Y h).levelSpaceHom).realisationMap c = 0 := by
    refine realClass_injective _ _ ((coefficientMap_map _ _ _).trans ?_)
    exact ((map_realisationMap_comp (firstLevelsHom Y h) ζ _).trans (h2 ▸ hb)).trans
      (map_zero _).symm
  have h4 : ζ.comp g.levelSpaceHom = (ζ.comp (firstLevelsHom Y h).levelSpaceHom).comp
    (g.toFirstLevels h hr).levelSpaceHom := rfl
  rw [h4]
  exact (map_realisationMap_comp (g.toFirstLevels h hr) _ c).trans
    ((congrArg _ h3).trans (map_zero _))

include hε in
/-- If the pull-back to the realisation of `X` is bijective on the cohomology of degree `p + q`,
the piece of weight `q` of `H^(p+q)(T; ℚ)` is the cohomology at the level `p` of
`H^q(X_0; ℚ) → H^q(X_1; ℚ) → …`. -/
theorem nonempty_gr_linearEquiv {p q : ℕ} (h : p + q + 1 < m)
    (hX : Function.Bijective (singularCohomologyB.map ℚ ℚ (p + q) ε.realisationMap))
    (hX' : Function.Injective (singularCohomologyB.map ℝ ℝ (p + q) ε.realisationMap)) :
    Nonempty ((𝓡.weightFiltration (p + q)).gr q ≃ₗ[ℚ] secondPage X q p (by omega)) := by
  let e := LinearEquiv.ofBijective
    (levelCohomology ℚ X (p + q) ∘ₗ singularCohomologyB.map ℚ ℚ (p + q) ε.realisationMap)
    ((levelCohomology_bijective ℚ X (p + q)).comp hX)
  have key (l : ℕ) (x : ((singularCochains ℚ).levels X).doubleComplex.cocycles (p + q)) :
      e.symm (Submodule.Quotient.mk x) ∈ 𝓡.weightFiltration (p + q) l ↔
        DoubleComplex.VanishesBelow _ (p + q - l) x.1 := by
    obtain ⟨c, hc⟩ := e.surjective (Submodule.Quotient.mk x)
    have hl : p + q - l ≤ m := by omega
    rw [← hc, e.symm_apply_apply, 𝓡.weightFiltration_eq_ker hε h hX' l hl, LinearMap.mem_ker,
      map_realisationMap_comp]
    refine (levelCohomology_mem_vanishing_iff hl).symm.trans ?_
    rw [← DoubleComplex.mk_mem_vanishing, ← hc]
    rfl
  refine nonempty_linearEquiv_secondPage rfl _ e.symm (fun x => ?_) fun x => ?_
  · rw [key, Nat.add_sub_cancel]
  · rcases q with _ | q
    · rw [DoubleComplex.vanishesBelow_succ_iff_mem_coboundaries x.2, ← DoubleComplex.mk_eq_zero]
      exact e.symm.map_eq_zero_iff
    · refine (key q x).trans ?_
      rw [show p + (q + 1) - q = p + 1 by omega]

include hε in
/-- **The weight spectral sequence** of a hypercovering `X` of `T` degenerates at the second page:
the piece of weight `q` of `H^(p+q)(T; ℚ)` is the cohomology at the level `p` of
`H^q(X_0; ℚ) → H^q(X_1; ℚ) → …`. -/
theorem nonempty_gr_linearEquiv_of_isHypercovering {p q : ℕ} (hX : ε.IsHypercovering)
    (h : p + q + 1 < m) :
    Nonempty ((𝓡.weightFiltration (p + q)).gr q ≃ₗ[ℚ] secondPage X q p (by omega)) :=
  𝓡.nonempty_gr_linearEquiv hε h (ε.map_realisationMap_bijective (𝓡.isExactBelow hX ℚ ℚ) h)
    (ε.map_realisationMap_bijective (𝓡.isExactBelow hX ℝ ℝ) h).1

end RegularSpace

end FurtherNotions.WeightFiltration
