/-
Triangle maps whose path at the top vertex is regular in low index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.ContinuationMap
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.LevelParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleMaps

/-!
# Triangle maps and paths that are regular in low index

At a corner that is a cycle let the path at the top vertex be regular in low index only, on a set of
generators that is closed under classes of discs.  A joining of this path to a regular one has a
bijective chain map.  So triangle maps are chain maps that commute with `U`, and two of them with
the same path at the top vertex are chain homotopic, as for regular paths.  It follows that a
triangle map followed by a continuation map is homotopic to every triangle map with the other path.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleMap.isEquivariantChainMap`: triangle maps are chain
  maps.
* `FurtherProofs.FloerNaturality.IsTriangleMap.areEquivariantlyHomotopic`: two of them.
* `FurtherProofs.FloerNaturality.IsTriangleMap.comp_joining`: a continuation map after a triangle
  map.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs HasFlavour)
open FloerTheory.TriangleEdges (convolve_subtype)
open FurtherTheory.TriangleEdges (convolve_triangleLevelCount)
open FloerAnalysis.FlavourLevels (convolve HasStrongDomainAntichain restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FloerAnalysis

variable {R M M' M'' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M''] {U δ : Module.End R M} {U' δ' : Module.End R M'}
  {U'' δ'' : Module.End R M''} {φ φ' : M →ₗ[R] M'} {ξ : M' →ₗ[R] M''}

/-- The inverse of a bijective equivariant chain map is one. -/
theorem IsEquivariantChainMap.symm (h : IsEquivariantChainMap U' δ' U'' δ'' ξ)
    (hξ : Function.Bijective ξ) :
    IsEquivariantChainMap U'' δ'' U' δ' (LinearEquiv.ofBijective ξ hξ).symm.toLinearMap := by
  have key : ∀ {u : Module.End R M'} {v : Module.End R M''}, ξ ∘ₗ u = v ∘ₗ ξ →
      (LinearEquiv.ofBijective ξ hξ).symm.toLinearMap ∘ₗ v =
        u ∘ₗ (LinearEquiv.ofBijective ξ hξ).symm.toLinearMap := fun {u v} e => by
    refine LinearMap.ext fun z => (LinearEquiv.ofBijective ξ hξ).injective ?_
    obtain ⟨y, rfl⟩ := hξ.2 z
    have hy : (LinearEquiv.ofBijective ξ hξ).symm (ξ y) = y :=
      (LinearEquiv.ofBijective ξ hξ).symm_apply_apply y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hy]
    exact (LinearMap.congr_fun e y).symm
  exact ⟨key h.1, key h.2⟩

/-- Maps that are chain homotopic after a bijective chain map are chain homotopic. -/
theorem AreEquivariantlyHomotopic.of_comp_left (h : IsEquivariantChainMap U' δ' U'' δ'' ξ)
    (hξ : Function.Bijective ξ)
    (e : AreEquivariantlyHomotopic U δ U'' δ'' (ξ ∘ₗ φ) (ξ ∘ₗ φ')) :
    AreEquivariantlyHomotopic U δ U' δ' φ φ' := by
  have key : ∀ ψ : M →ₗ[R] M',
      (LinearEquiv.ofBijective ξ hξ).symm.toLinearMap ∘ₗ (ξ ∘ₗ ψ) = ψ := fun ψ =>
    LinearMap.ext fun x => (LinearEquiv.ofBijective ξ hξ).symm_apply_apply (ψ x)
  have := e.comp_left (h.symm hξ)
  rwa [key, key] at this

/-- Maps that are chain homotopic before a bijective chain map are chain homotopic. -/
theorem AreEquivariantlyHomotopic.of_comp_right {ψ ψ' : M' →ₗ[R] M''}
    (h : IsEquivariantChainMap U δ U' δ' φ) (hφ : Function.Bijective φ)
    (e : AreEquivariantlyHomotopic U δ U'' δ'' (ψ ∘ₗ φ) (ψ' ∘ₗ φ)) :
    AreEquivariantlyHomotopic U' δ' U'' δ'' ψ ψ' := by
  have key : ∀ χ : M' →ₗ[R] M'',
      (χ ∘ₗ φ) ∘ₗ (LinearEquiv.ofBijective φ hφ).symm.toLinearMap = χ := fun χ =>
    LinearMap.ext fun x => congrArg χ ((LinearEquiv.ofBijective φ hφ).apply_symm_apply x)
  have := e.comp_right (h.symm hφ)
  rwa [key, key] at this

end FloerAnalysis

namespace FurtherProofs.FloerNaturality

section Flavour

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {f : Flavour} (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hS : FlavourLevels.IsClassClosed D S)
  (hstrong : (-1 : ℤ) ∈ f.levels → HasStrongDomainAntichain D S)

include hk hp hp' hS hstrong

/-- The discs of a path that is regular in low index give a differential in the flavour. -/
theorem hasFlavour_setCount {J : D.target.Path D.d} (hJ : A.IsPath J) (hlow : IsLowRegular p S J) :
    HasFlavour f (FlavourLevels.setCount D m J S) where
  neg := FlavourLevels.setCount_of_neg m J S
  finite h := by
    obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
    exact (hlow.hasFiniteSupport_setCount hp hp' hJ hk (fun x hx y h => (hS x y h).1 hx) hw
      (hstrong h) m).finite

/-- The strips of a joining that is regular in low index give a map in the flavour. -/
theorem hasFlavour_stripCount
    {K : ℝ → D.target.Path D.d} {J J' : D.target.Path D.d} {T : ℝ}
    (H : IsLowRegularJoining A p S K J J' T) :
    HasFlavour f (stripCount D m (fun s t => K t s) S) := by
  have e : stripCount D m (fun s t => K t s) S =
      fun a b => DiscLevels.pointCount (Degeneration.familyPoints K) (D.w m) a.1 b.1 :=
    funext₃ fun a b n => continuationCount_eq_pointCount m K a.1 b.1 n
  rw [e]
  exact ⟨fun a b n hn => H.pointCount_of_neg m b.1 hn, fun h =>
    (H.hasFiniteSupport_pointCount hk m hp hp' hS (hstrong h)).finite⟩

end Flavour

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {f : Flavour} {J : Fin N → Fin N → D.PathOn}
  {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)} {G₃ : Set (D.Generator i l)}
  {θ : D.Generator j l} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  (H : IsTriangleCorner Δ p m f J G₁ G₂ G₃ θ hij hjl hil) (hp : 2 < p) (hp' : p ≠ ⊤)
  (h₁ : (-1 : ℤ) ∈ f.levels → HasStrongDomainAntichain (D.pair i j hij) G₁)
  (h₃ : (-1 : ℤ) ∈ f.levels → HasStrongDomainAntichain (D.pair i l hil) G₃)
  {P P' : D.PathOn} {φ φ' : (G₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2)}

include H hp hp'

/-- At a regular path the counts at the corner commute with the discs. -/
theorem IsTriangleCorner.convolve_comm (hP : Δ.IsRegularPath p i l hil P)
    {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
    (hc : IsTriangleCount Δ p m (withTop J i l P) G₁ G₂ G₃ c) :
    convolve (restrictCoeff (discs m (J i j)) G₁ G₁) (restrictCoeff (fun x v => c x θ v) G₁ G₃) =
      convolve (restrictCoeff (fun x v => c x θ v) G₁ G₃) (restrictCoeff (discs m P) G₃ G₃) := by
  funext x v n
  obtain ⟨K, hK, he⟩ := hc n.toNat
  have hij' : Δ.IsRegularPath p i j hij (withTop J i l P i j) := by
    rw [withTop_left J P hjl]; exact H.fst
  have hjl' : Δ.IsRegularPath p j l hjl (withTop J i l P j l) := by
    rw [withTop_right J P hij]; exact H.snd
  have hil' : Δ.IsRegularPath p i l hil (withTop J i l P i l) := by
    rwa [withTop_self]
  have h := convolve_triangleLevelCount Δ hij hjl hil hp hp' hij' hjl' hil' hK H.one m
    (FurtherTheory.TriangleLevels.levelEndsAt_of_antichain Δ hij hjl hil hp hp' hij' hjl' hil' hK
      H.one m H.antichain₁ H.closed₁ H.antichain₂ H.closed₂ H.antichain₃ H.closed₃ H.triangles x.2
      H.mem v.2) n
  rw [withTop_left J P hjl, withTop_right J P hij, withTop_self] at h
  have h0 : convolve (discs m (J j l)) (fun y' v => Associativity.triangles m K x y' v) θ v.1 n =
      0 :=
    finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => by
      rw [H.cycle y k, zero_mul]
  replace h := (add_zero _).symm.trans ((congrArg (_ + ·) h0.symm).trans h)
  have hle : ∀ k ∈ Finset.Icc 0 n, k ≤ (n.toNat : ℤ) ∧ n - k ≤ (n.toNat : ℤ) := fun k hk => by
    rw [Finset.mem_Icc] at hk
    omega
  -- the counts are those of one family
  have e₁ : convolve (restrictCoeff (discs m (J i j)) G₁ G₁)
      (restrictCoeff (fun x v => c x θ v) G₁ G₃) x v n =
        convolve (discs m (J i j)) (fun x' v => Associativity.triangles m K x' θ v) x.1 v.1 n := by
    refine Eq.trans ?_ (convolve_subtype (G := G₁) (a := discs m (J i j))
      (b := fun x' v => Associativity.triangles m K x' θ v) x.1 v.1
      (fun x' hx' => Or.inl fun k => ?_) n).symm
    · exact finsum_congr fun x' => Finset.sum_congr rfl fun k hk =>
        congrArg (_ * ·) (he x' x'.2 θ H.mem v v.2 (n - k) (hle k hk).2).symm
    · by_contra hne
      exact hx' ((H.closed₁ x.1 x' (FlavourLevels.nonempty_cls_of_count_ne_zero
        (D := D.pair i j hij) hne)).1 x.2)
  have e₂ : convolve (restrictCoeff (fun x v => c x θ v) G₁ G₃) (restrictCoeff (discs m P) G₃ G₃)
      x v n = convolve (fun x v' => Associativity.triangles m K x θ v') (discs m P) x.1 v.1 n := by
    refine Eq.trans ?_ (convolve_subtype (G := G₃)
      (a := fun x v' => Associativity.triangles m K x θ v') (b := discs m P) x.1 v.1
      (fun v' hv' => Or.inr fun k => ?_) n).symm
    · exact finsum_congr fun v' => Finset.sum_congr rfl fun k hk =>
        congrArg (· * _) (he x x.2 θ H.mem v' v'.2 k (hle k hk).1).symm
    · by_contra hne
      exact hv' ((H.closed₃ v' v.1 (FlavourLevels.nonempty_cls_of_count_ne_zero
        (D := D.pair i l hil) hne)).2 v.2)
  rw [e₁, e₂]
  exact h

include h₁ h₃

/-- Triangle maps at a regular path are chain maps. -/
theorem IsTriangleMap.isEquivariantChainMap_of_isRegularPath (hP : Δ.IsRegularPath p i l hil P)
    (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) G₁ f.levels)
      (levelDifferential (restrictCoeff (discs m (J i j)) G₁ G₁) f.levels)
      (lowerLevel (ZMod 2) G₃ f.levels)
      (levelDifferential (restrictCoeff (discs m P) G₃ G₃) f.levels) φ := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨c, hc, rfl⟩ := hφ
  have hf := H.hasFlavour hc
  have ha : HasFlavour f (restrictCoeff (discs m (J i j)) G₁ G₁) :=
    hasFlavour_setCount (D := D.pair i j hij) (A := Δ.pairData i j hij) H.one m hp hp' H.closed₁ h₁
      H.fst.path (isLowRegular_of_isRegularPath H.fst G₁)
  have hb : HasFlavour f (restrictCoeff (discs m P) G₃ G₃) :=
    hasFlavour_setCount (D := D.pair i l hil) (A := Δ.pairData i l hil) H.one m hp hp' H.closed₃ h₃
      hP.path (isLowRegular_of_isRegularPath hP G₃)
  exact ⟨hf.levelMap_lowerLevel, (ha.levelMap_comp hf).trans ((congrArg (levelMap · f.levels)
    (H.convolve_comm hp hp' hP hc)).trans (hf.levelMap_comp hb).symm)⟩

variable (hP : (Δ.pairData i l hil).IsPath P)
  (hlow : IsLowRegular (D := D.pair i l hil) p G₃ P)

omit h₁ in
/-- **A continuation map after a triangle map** is a triangle map with the other top path. -/
theorem IsTriangleMap.comp_joining (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ) {S : ℝ → D.PathOn}
    {T : ℝ} (hS : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S P P' T) :
    IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P'
      (levelMap (restrictCoeff (strips m S) G₃ G₃) f.levels ∘ₗ φ) :=
  hφ.comp_strips H hp hp' hS
    (hasFlavour_stripCount (D := D.pair i l hil) H.one m hp hp' H.closed₃ h₃ hS)

include hP hlow

omit h₁ in
/-- A path that is regular in low index has a bijective chain map to a regular one, which takes
triangle maps to triangle maps. -/
theorem IsTriangleCorner.exists_regular_top :
    ∃ (Q : D.PathOn) (B : (G₃ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2)),
      Δ.IsRegularPath p i l hil Q ∧ Function.Bijective B ∧
      IsEquivariantChainMap (lowerLevel (ZMod 2) G₃ f.levels)
        (levelDifferential (restrictCoeff (discs m P) G₃ G₃) f.levels)
        (lowerLevel (ZMod 2) G₃ f.levels)
        (levelDifferential (restrictCoeff (discs m Q) G₃ G₃) f.levels) B ∧
      ∀ φ, IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ →
        IsTriangleMap Δ p m f J G₁ G₂ G₃ θ Q (B ∘ₗ φ) := by
  obtain ⟨Q, hQ⟩ := (Δ.holdsForGenericPath_isRegularPath hp hp' hil).exists_path
  obtain ⟨S, hS, -⟩ := exists_isLowRegularJoining (Δ.pairData i l hil) hp hp' hlow
    (isLowRegular_of_isRegularPath hQ G₃) hP hQ.path
  obtain ⟨g, hg, hB, -⟩ := hS.exists_bijective_inducesOnHomology H.one m hp hp' H.closed₃ f
    H.antichain₃ h₃
  exact ⟨Q, _, hQ, hB, ⟨hg.2.1, hg.1⟩, fun φ hφ => hφ.comp_joining H hp hp' h₃ hS⟩

/-- **Triangle maps are chain maps** that commute with `U`. -/
theorem IsTriangleMap.isEquivariantChainMap (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) G₁ f.levels)
      (levelDifferential (restrictCoeff (discs m (J i j)) G₁ G₁) f.levels)
      (lowerLevel (ZMod 2) G₃ f.levels)
      (levelDifferential (restrictCoeff (discs m P) G₃ G₃) f.levels) φ := by
  obtain ⟨Q, B, hQ, hB, hBc, hBφ⟩ := H.exists_regular_top hp hp' h₃ hP hlow
  exact (AreEquivariantlyHomotopic.of_comp_left hBc hB
    ((hBφ φ hφ).isEquivariantChainMap_of_isRegularPath H hp hp' h₁ h₃ hQ).homotopic).1

/-- **Two triangle maps with one path at the top vertex are chain homotopic**, also when this path
is regular in low index only. -/
theorem IsTriangleMap.areEquivariantlyHomotopic (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ)
    (hφ' : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G₁ f.levels)
      (levelDifferential (restrictCoeff (discs m (J i j)) G₁ G₁) f.levels)
      (lowerLevel (ZMod 2) G₃ f.levels)
      (levelDifferential (restrictCoeff (discs m P) G₃ G₃) f.levels) φ φ' := by
  obtain ⟨Q, B, hQ, hB, hBc, hBφ⟩ := H.exists_regular_top hp hp' h₃ hP hlow
  refine AreEquivariantlyHomotopic.of_comp_left hBc hB
    ⟨(hBφ φ hφ).isEquivariantChainMap_of_isRegularPath H hp hp' h₁ h₃ hQ,
      (hBφ φ' hφ').isEquivariantChainMap_of_isRegularPath H hp hp' h₁ h₃ hQ,
      (hBφ φ hφ).homotopic H hp hp' hQ (hBφ φ' hφ') ?_ ?_⟩
  · exact hasFlavour_setCount (D := D.pair i j hij) (A := Δ.pairData i j hij) H.one m hp hp'
      H.closed₁ h₁ H.fst.path (isLowRegular_of_isRegularPath H.fst G₁)
  · exact hasFlavour_setCount (D := D.pair i l hil) (A := Δ.pairData i l hil) H.one m hp hp'
      H.closed₃ h₃ hQ.path (isLowRegular_of_isRegularPath hQ G₃)

end FurtherProofs.FloerNaturality
