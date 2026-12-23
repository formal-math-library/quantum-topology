import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.TowerInitial

/-!
# Maps to the limit of a tower are affine when their projections are

Let `X` be a left fibration over a quasicategory `B` with colimits of small graphs and `E` the
limit of a tower of left fibrations over `B` with left fibrations as transition maps.  A map from
`X` to `E` over `B` is affine as soon as all its projections to the stages are.  Each projection is
replaced by its paths, a left fibration, so that the fibre products with a point of `E` form a
tower of left fibrations with the one of `E` as limit.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Ch. 2, §1.1.6;
Lurie, *Higher topos theory*, Proposition 4.4.3.2.

## Main results

* `LanglandsSpectral.isAffineMorphism_of_isEquivalence_comp`: cancelling an equivalence.
* `LanglandsSpectral.isAffineMorphism_of_tower`: the theorem.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.altSlice DerivedGeometry

noncomputable section

namespace LanglandsSpectral

/-- **A map is affine when its composite with an equivalence into its source is.** -/
theorem isAffineMorphism_of_isEquivalence_comp {X P Y : SSet.{u}} [Quasicategory Y] {c : X ⟶ P}
    {g : P ⟶ Y} (hc : InfinityCat.IsEquivalence c) (h : IsAffineMorphism (c ≫ g)) :
    IsAffineMorphism g := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff hτ hs]
  obtain ⟨v, hv⟩ := (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso τ g c)).2
    (h.exists_isStronglyInitial_pullback hτ hs)
  have hP : leftFibrations (pullback.snd τ g) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ g hτ
  obtain ⟨_, _, G, -, hG⟩ := id hc
  exact ⟨_, ((SSet.leftFibrations.isCoCartesianFibration
    hP).exists_isEquivalence_lift_of_isPullback (IsPullback.of_hasPullback _ c) hc
      hG.symm).1.isStronglyInitial_app hv⟩

namespace tower

variable {X Y Y' B : SSet.{u}} {q : X ⟶ B} {p : Y ⟶ B} {p' : Y' ⟶ B}

/-- The paths into the values of a map. -/
abbrev valuePaths (f : X ⟶ Y) (p : Y ⟶ B) : SSet.{u} :=
  pullback f (VerticalPath.target p)

/-- The starts of the paths into the values of a map. -/
abbrev valuePathsStart (f : X ⟶ Y) (p : Y ⟶ B) : valuePaths f p ⟶ Y :=
  pullback.snd f (VerticalPath.target p) ≫ VerticalPath.source p

/-- The starts lie over the points of the map. -/
theorem valuePathsStart_comp {f : X ⟶ Y} (hf : f ≫ p = q) :
    valuePathsStart f p ≫ p = pullback.fst f (VerticalPath.target p) ≫ q := by
  rw [Category.assoc, VerticalPath.source_comp, ← VerticalPath.target_comp, ← hf,
    pullback.condition_assoc]

/-- The constant paths at the values. -/
abbrev constantPaths (f : X ⟶ Y) (p : Y ⟶ B) : X ⟶ valuePaths f p :=
  pullback.lift (𝟙 X) (f ≫ VerticalPath.refl p)
    (by rw [Category.assoc, VerticalPath.refl_target, Category.id_comp, Category.comp_id])

/-- The constant paths start at the values. -/
theorem constantPaths_start (f : X ⟶ Y) (p : Y ⟶ B) :
    constantPaths f p ≫ valuePathsStart f p = f := by
  rw [pullback.lift_snd_assoc, Category.assoc, VerticalPath.refl_source, Category.comp_id]

/-- Forgetting the path is a trivial fibration. -/
theorem rlp_valuePaths_fst (f : X ⟶ Y) (hp : leftFibrations p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.fst f (VerticalPath.target p)) :=
  MorphismProperty.pullback_fst (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _
    hp.rlp_monomorphisms_target

/-- The starts are a left fibration. -/
theorem leftFibrations_valuePathsStart {f : X ⟶ Y} (hf : f ≫ p = q) (hq : leftFibrations q)
    (hp : leftFibrations p) : leftFibrations (valuePathsStart f p) := by
  intro A Z j hj
  refine ⟨fun {top bot} sq => ?_⟩
  have h₀ : top ≫ pullback.snd _ _ ≫ VerticalPath.source p = j ≫ bot := sq.w
  have h₁ : (top ≫ pullback.fst f (VerticalPath.target p)) ≫ q = j ≫ bot ≫ p := by
    rw [Category.assoc, ← valuePathsStart_comp hf, ← Category.assoc, sq.w, Category.assoc]
  have := hq j hj
  have sqx : CommSq (top ≫ pullback.fst f (VerticalPath.target p)) j q (bot ≫ p) := ⟨h₁⟩
  have hpair : bot ≫ p = (sqx.lift ≫ f) ≫ p := by rw [Category.assoc, hf, sqx.fac_right]
  have := hp.leftFibrations_ends j hj
  have sqγ : CommSq (top ≫ pullback.snd f (VerticalPath.target p)) j (VerticalPath.ends p)
      (pullback.lift bot (sqx.lift ≫ f) hpair) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, VerticalPath.ends_fst, pullback.lift_fst]
      exact h₀
    · simp only [Category.assoc, VerticalPath.ends_snd, pullback.lift_snd]
      rw [← pullback.condition, reassoc_of% sqx.fac_left]⟩
  have hs := congrArg (· ≫ pullback.fst p p) sqγ.fac_right
  have ht := congrArg (· ≫ pullback.snd p p) sqγ.fac_right
  simp only [Category.assoc, VerticalPath.ends_fst, pullback.lift_fst] at hs
  simp only [Category.assoc, VerticalPath.ends_snd, pullback.lift_snd] at ht
  refine ⟨⟨⟨pullback.lift sqx.lift sqγ.lift ht.symm, pullback.hom_ext ?_ ?_, ?_⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, sqx.fac_left]
  · rw [Category.assoc, pullback.lift_snd, sqγ.fac_left]
  · rw [pullback.lift_snd_assoc, hs]

variable {φ : Y' ⟶ Y} (hφ : φ ≫ p = p')

/-- The images of the paths into the values. -/
abbrev valuePathsMap {f : X ⟶ Y} {f' : X ⟶ Y'} (hf : f' ≫ φ = f) :
    valuePaths f' p' ⟶ valuePaths f p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ VerticalPath.map φ hφ)
    (by rw [Category.assoc, VerticalPath.map_target, ← hf, pullback.condition_assoc])

/-- The image of a path starts at the image of its start. -/
theorem valuePathsMap_start {f : X ⟶ Y} {f' : X ⟶ Y'} (hf : f' ≫ φ = f) :
    valuePathsMap hφ hf ≫ valuePathsStart f p = valuePathsStart f' p' ≫ φ := by
  rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc, VerticalPath.map_source]

/-- Along a left fibration the paths form a left fibration over their images and starts. -/
theorem leftFibrations_valuePathsMap {f : X ⟶ Y} {f' : X ⟶ Y'} (hf : f' ≫ φ = f)
    (hφ' : leftFibrations φ) :
    leftFibrations (pullback.lift (valuePathsMap hφ hf) (valuePathsStart f' p')
      (valuePathsMap_start hφ hf) : valuePaths f' p' ⟶ pullback (valuePathsStart f p) φ) := by
  intro A Z j hj
  refine ⟨fun {top bot} sq => ?_⟩
  let x := bot ≫ pullback.fst (valuePathsStart f p) φ ≫ pullback.fst _ _
  let γ := bot ≫ pullback.fst (valuePathsStart f p) φ ≫ pullback.snd _ _
  let y := bot ≫ pullback.snd (valuePathsStart f p) φ
  have h₁ : top ≫ pullback.fst _ _ = j ≫ x := by
    simpa [x, pullback.lift_fst, pullback.lift_fst_assoc] using
      congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst _ _) sq.w
  have h₂ : top ≫ pullback.snd _ _ ≫ VerticalPath.map φ hφ = j ≫ γ := by
    simpa [γ, pullback.lift_fst_assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.fst _ _ ≫ pullback.snd _ _) sq.w
  have h₃ : top ≫ pullback.snd _ _ ≫ VerticalPath.source p' = j ≫ y := by
    simpa [y, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) sq.w
  have hy₀ : γ ≫ VerticalPath.source p = y ≫ φ := by
    simp only [γ, y, Category.assoc]
    exact congrArg (bot ≫ ·) pullback.condition
  have hy₁ : γ ≫ VerticalPath.target p = (x ≫ f') ≫ φ := by
    simp only [γ, x, Category.assoc, hf]
    rw [pullback.condition]
  have hyB : y ≫ p' = (x ≫ f') ≫ p' := by
    rw [← hφ, ← Category.assoc y, ← hy₀, Category.assoc, VerticalPath.source_comp,
      ← VerticalPath.target_comp, ← Category.assoc γ, hy₁]
    simp only [Category.assoc]
  have hb : γ ≫ VerticalPath.ends p =
      pullback.lift y (x ≫ f') hyB ≫ VerticalPath.endsMap φ hφ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, VerticalPath.ends_fst, VerticalPath.endsMap_fst]
      rw [pullback.lift_fst_assoc, hy₀]
    · simp only [Category.assoc, VerticalPath.ends_snd, VerticalPath.endsMap_snd]
      rw [pullback.lift_snd_assoc, hy₁]
  have := VerticalPath.leftFibrations_map_ends φ hφ hφ' j hj
  have sq' : CommSq (top ≫ pullback.snd f' (VerticalPath.target p')) j
      (pullback.lift (VerticalPath.map φ hφ) (VerticalPath.ends p') (VerticalPath.map_ends φ hφ))
      (pullback.lift γ (pullback.lift y (x ≫ f') hyB) hb) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      exact h₂
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_snd, VerticalPath.ends_fst, pullback.lift_fst]
        exact h₃
      · simp only [Category.assoc, pullback.lift_snd, VerticalPath.ends_snd]
        rw [← pullback.condition, reassoc_of% h₁]⟩
  have hm := congrArg (· ≫ pullback.fst _ _) sq'.fac_right
  have hs := congrArg (· ≫ pullback.snd _ _ ≫ pullback.fst p' p') sq'.fac_right
  have ht := congrArg (· ≫ pullback.snd _ _ ≫ pullback.snd p' p') sq'.fac_right
  simp only [Category.assoc, pullback.lift_fst] at hm
  simp only [Category.assoc, pullback.lift_snd_assoc, VerticalPath.ends_fst,
    pullback.lift_fst] at hs
  simp only [Category.assoc, pullback.lift_snd_assoc, VerticalPath.ends_snd,
    pullback.lift_snd] at ht
  refine ⟨⟨⟨pullback.lift x sq'.lift ht.symm, pullback.hom_ext ?_ ?_, ?_⟩⟩⟩
  · rw [Category.assoc, pullback.lift_fst, h₁]
  · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [Category.assoc, pullback.lift_fst, x]
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc]
      exact hm
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact hs

end tower

open tower in
/-- **A map to the limit of a tower is affine when its projections are.** -/
theorem isAffineMorphism_of_tower {B : SSet.{u}} [Quasicategory B]
    (hgraph : ∀ (P : SSet.{u}) [∀ m, Small.{w} (P.obj m)] [P.HasDimensionLT 2] (p : P ⟶ B),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    {Y : ℕ → SSet.{u}} (p : ∀ n, Y n ⟶ B) (hp : ∀ n, leftFibrations (p n))
    (r : ∀ n, Y (n + 1) ⟶ Y n) (hr : ∀ n, leftFibrations (r n))
    (hrp : ∀ n, r n ≫ p n = p (n + 1)) {E : SSet.{u}} {pE : E ⟶ B} (hpE : leftFibrations pE)
    (ω : ∀ n, E ⟶ Y n) (hωl : ∀ n, leftFibrations (ω n)) (hωp : ∀ n, ω n ≫ p n = pE)
    (hω : ∀ n, ω (n + 1) ≫ r n = ω n)
    (glueE : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ Y n), (∀ n, y (n + 1) ≫ r n = y n) →
      ∃ f : Z ⟶ E, ∀ n, f ≫ ω n = y n)
    (extE : ∀ {Z : SSet.{u}} (f g : Z ⟶ E), (∀ n, f ≫ ω n = g ≫ ω n) → f = g)
    {X : SSet.{u}} {q : X ⟶ B} (hq : leftFibrations q) (f : X ⟶ E) (hf : f ≫ pE = q)
    (haff : ∀ n, IsAffineMorphism (f ≫ ω n)) : IsAffineMorphism f := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations hpE
  have : ∀ n, Quasicategory (Y n) := fun n => quasicategory_of_leftFibrations (hp n)
  have hfn : ∀ n, (f ≫ ω n) ≫ p n = q := fun n => by rw [Category.assoc, hωp, hf]
  have hcE : ∀ {Y' : SSet.{u}} {p' : Y' ⟶ B}, leftFibrations p' → ∀ {f' : X ⟶ Y'},
      f' ≫ p' = q → InfinityCat.IsEquivalence (constantPaths f' p') :=
          fun {Y' p'} hp' {f'} hf' => by
    have := quasicategory_of_leftFibrations hp'
    have := quasicategory_of_leftFibrations (leftFibrations_valuePathsStart hf' hq hp')
    refine IsEquivalence.of_comp_right
      (isEquivalence_of_trivialFibration (pullback.fst f' (VerticalPath.target p'))
        fun n => rlp_valuePaths_fst f' hp' _ (MorphismProperty.monomorphisms.infer_property _)) ?_
    rw [pullback.lift_fst]
    exact isEquivalence_identity X
  -- the projections are affine on paths
  have hg : ∀ n, IsAffineMorphism (valuePathsStart (f ≫ ω n) (p n)) := fun n =>
    isAffineMorphism_of_isEquivalence_comp (hcE (hp n) (hfn n))
      ((constantPaths_start _ _).symm ▸ haff n)
  have := quasicategory_of_leftFibrations (leftFibrations_valuePathsStart hf hq hpE)
  suffices hP : IsAffineMorphism (valuePathsStart f pE) by
    have := (isAffineMorphism_of_isEquivalence (hcE hpE hf)).comp hP
    rwa [constantPaths_start] at this
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ E)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff hτ hs]
  have hτn : ∀ n, leftFibrations (τ ≫ ω n) := fun n =>
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ (hωl n)
  -- the tower of fibre products
  let L : ℕ → SSet.{u} := fun n => pullback (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n))
  have hmap : ∀ n, (f ≫ ω (n + 1)) ≫ r n = f ≫ ω n := fun n => by rw [Category.assoc, hω]
  let m := fun n => valuePathsMap (hrp n) (hmap n)
  have hrL : ∀ n, pullback.fst (τ ≫ ω (n + 1)) (valuePathsStart (f ≫ ω (n + 1)) (p (n + 1))) ≫
      τ ≫ ω n = (pullback.snd _ _ ≫ m n) ≫ valuePathsStart (f ≫ ω n) (p n) := fun n => by
    rw [Category.assoc, valuePathsMap_start, ← pullback.condition_assoc, Category.assoc, hω]
  let rL : ∀ n, L (n + 1) ⟶ L n := fun n =>
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ m n) (hrL n)
  have hrL' : ∀ n, leftFibrations (rL n) := fun n => by
    intro A Z j hj
    refine ⟨fun {top bot} sq => ?_⟩
    let t := bot ≫ pullback.fst (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n))
    let v := bot ≫ pullback.snd (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n))
    have ht : top ≫ pullback.fst _ _ = j ≫ t := by
      simpa [t, rL, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) sq.w
    have hv : top ≫ pullback.snd _ _ ≫ m n = j ≫ v := by
      simpa [v, rL, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) sq.w
    have htv : v ≫ valuePathsStart (f ≫ ω n) (p n) = (t ≫ τ ≫ ω (n + 1)) ≫ r n := by
      simp only [t, v, Category.assoc, hω]
      rw [pullback.condition]
    have := leftFibrations_valuePathsMap (hrp n) (hmap n) (hr n) j hj
    have sq' : CommSq (top ≫ pullback.snd _ _) j
        (pullback.lift (m n) (valuePathsStart (f ≫ ω (n + 1)) (p (n + 1)))
          (valuePathsMap_start (hrp n) (hmap n)))
        (pullback.lift v (t ≫ τ ≫ ω (n + 1)) htv) := ⟨by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        exact hv
      · simp only [Category.assoc, pullback.lift_snd]
        rw [← pullback.condition, reassoc_of% ht]⟩
    have h₁ := congrArg (· ≫ pullback.fst _ _) sq'.fac_right
    have h₂ := congrArg (· ≫ pullback.snd _ _) sq'.fac_right
    simp only [Category.assoc, pullback.lift_fst] at h₁
    simp only [Category.assoc, pullback.lift_snd] at h₂
    refine ⟨⟨⟨pullback.lift t sq'.lift h₂.symm, pullback.hom_ext ?_ ?_,
      pullback.hom_ext ?_ ?_⟩⟩⟩
    · rw [Category.assoc, pullback.lift_fst, ht]
    · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]
    · simp only [rL, Category.assoc, pullback.lift_fst, t]
    · simp only [rL, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact h₁
  -- its limit
  have hlim : ∀ n, pullback.fst τ (valuePathsStart f pE) ≫ τ ≫ ω n =
      (pullback.snd _ _ ≫ valuePathsMap (hωp n) (rfl : f ≫ ω n = _)) ≫
        valuePathsStart (f ≫ ω n) (p n) := fun n => by
    rw [Category.assoc, valuePathsMap_start, ← pullback.condition_assoc]
  let Ω : ∀ n, pullback τ (valuePathsStart f pE) ⟶ L n := fun n =>
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ valuePathsMap (hωp n) rfl) (hlim n)
  have hmapω : ∀ n, VerticalPath.map (ω (n + 1)) (hωp (n + 1)) ≫ VerticalPath.map (r n) (hrp n) =
      VerticalPath.map (ω n) (hωp n) := fun n => by
    apply VerticalPath.hom_ext
    rw [comp_whiskerRight_assoc, VerticalPath.map_ev, VerticalPath.map_ev_assoc,
      VerticalPath.map_ev, hω]
  have hL : ∀ n, leftFibrations (pullback.fst (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n)) ≫
      τ ≫ pE) := fun n =>
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _
        (leftFibrations_valuePathsStart (hfn n) hq (hp n)))
      (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hpE)
  refine exists_isStronglyInitial_of_tower hgraph
    (fun n => pullback.fst (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n)) ≫ τ ≫ pE) hL rL hrL'
    (fun n => by rw [pullback.lift_fst_assoc])
    (fun n => (hg n).exists_isStronglyInitial_pullback (hτn n) hs) Ω
    (fun n => pullback.hom_ext (by simp only [Ω, rL, Category.assoc, pullback.lift_fst]) (by
      simp only [Ω, rL, m, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      congr 1
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hmapω]))
    ?_ ?_
  · intro Z z hz
    let a := fun n => z n ≫ pullback.snd (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n)) ≫
      pullback.snd (f ≫ ω n) (VerticalPath.target (p n))
    let t := fun n => z n ≫ pullback.fst (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n))
    let x := fun n => z n ≫ pullback.snd (τ ≫ ω n) (valuePathsStart (f ≫ ω n) (p n)) ≫
      pullback.fst (f ≫ ω n) (VerticalPath.target (p n))
    have ht : ∀ n, t n = t 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih]
        simp only [t, ← hz n, rL, Category.assoc, pullback.lift_fst]
    have hx : ∀ n, x n = x 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih]
        simp only [x, ← hz n, rL, m, Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
    have ha : ∀ n, (a (n + 1) ▷ Δ[1] ≫ VerticalPath.ev (p (n + 1))) ≫ r n =
        a n ▷ Δ[1] ≫ VerticalPath.ev (p n) := fun n => by
      rw [Category.assoc, ← VerticalPath.map_ev (r n) (hrp n), ← comp_whiskerRight_assoc]
      simp only [a, ← hz n, rL, m, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    obtain ⟨H, hH⟩ := glueE (fun n => a n ▷ Δ[1] ≫ VerticalPath.ev (p n)) ha
    have hend₀ : ∀ n, a n ≫ VerticalPath.source (p n) = t n ≫ τ ≫ ω n := fun n => by
      simp only [a, t, Category.assoc]
      rw [pullback.condition]
    have hend₁ : ∀ n, a n ≫ VerticalPath.target (p n) = x n ≫ f ≫ ω n := fun n => by
      simp only [a, x, Category.assoc]
      rw [pullback.condition]
    have hHB : H ≫ pE = fst _ _ ≫ t 0 ≫ τ ≫ pE := by
      rw [← hωp 0, ← Category.assoc H, hH, Category.assoc, VerticalPath.ev_comp,
        whiskerRight_fst_assoc, ← VerticalPath.source_comp, ← Category.assoc (a 0), hend₀]
      simp only [Category.assoc]
    let γ := VerticalPath.curry pE H hHB
    have hγ₀ : γ ≫ VerticalPath.source pE = t 0 ≫ τ := extE _ _ fun n => by
      rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, Category.assoc, hH,
        ← VerticalPath.comp_source, hend₀, ht]
      simp only [t, Category.assoc]
    have hγ₁ : γ ≫ VerticalPath.target pE = x 0 ≫ f := extE _ _ fun n => by
      rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, Category.assoc, hH,
        ← VerticalPath.comp_target, hend₁, hx]
      simp only [x, Category.assoc]
    refine ⟨pullback.lift (t 0) (pullback.lift (x 0) γ hγ₁.symm) (by
      rw [pullback.lift_snd_assoc, hγ₀]), fun n => pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_)⟩
    · simp only [Ω, Category.assoc, pullback.lift_fst]
      exact (ht n).symm
    · simp only [Ω, Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
      exact (hx n).symm.trans rfl
    · simp only [Ω, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      apply VerticalPath.hom_ext
      rw [comp_whiskerRight_assoc, VerticalPath.map_ev, ← Category.assoc,
        VerticalPath.whiskerRight_curry_ev, hH]
  · intro Z g g' h
    refine pullback.hom_ext ?_ (pullback.hom_ext ?_ (VerticalPath.hom_ext _
      (extE _ _ fun n => ?_)))
    · simpa [Ω, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) (h 0)
    · simpa [Ω, pullback.lift_fst, pullback.lift_snd_assoc] using
        congrArg (· ≫ pullback.snd _ _ ≫ pullback.fst _ _) (h 0)
    · simp only [comp_whiskerRight, Category.assoc, ← VerticalPath.map_ev (ω n) (hωp n)]
      simp only [← comp_whiskerRight_assoc]
      congr 2
      simpa [Ω, pullback.lift_snd, pullback.lift_snd_assoc] using
        congrArg (· ≫ pullback.snd _ _ ≫ pullback.snd _ _) (h n)

end LanglandsSpectral

end
