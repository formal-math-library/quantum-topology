/-
Maps between the complexes of two pairs of families on all marked surfaces.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.CoherentMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.ChangedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SplicedMaps

/-!
# Rules for maps between complexes of two pairs of families

A rule assigns maps of complexes to two paths over a marked surface, for two pairs of families of a
multi-diagram and data of it.  If it allows continuation maps before and after its maps, if its maps
for regular paths are homotopic for all data, and if they do not change along continuous paths over
a curve of marked surfaces, then their classes form a coherent map between the complexes of all
paths of all data.

## Main definitions

* `FurtherProofs.FloerNaturality.IsLocalRule`: rules over single marked surfaces.
* `FurtherProofs.FloerNaturality.IsCornerRule`: rules that do not change along marked surfaces.

## Main results

* `FurtherProofs.FloerNaturality.pathIso_hom_eq`: the class of all continuation maps of two paths.
* `FurtherProofs.FloerNaturality.IsCornerRule.exists_isCoherentMap`: the coherent map.
-/

open CategoryTheory Set Function Filter Topology HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Joining

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set D.Generator} {m : Fin D.k}
  {f : Flavour} {hk : D.k = 1} {hS : IsDiscSetting D f S} {X : MarkedSurface D.Surface}

/-- **All continuation maps** of two paths have the class of their isomorphism, for all data that
have both paths. -/
theorem pathIso_hom_eq {r r' : PathDatum S X} {A : AnalyticData D}
    {K : ℝ → (markedDiagram D X).target.Path D.d} {T : ℝ}
    (h : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K r.2.1 r'.2.1 T) :
    (pathIso m f hk hS r r').hom =
      VariableComplex.homMk (C := lowComplex m f S X r.2.1) (C' := lowComplex m f S X r'.2.1)
        (levelMap (markedStrips m S X K) f.levels)
        (isEquivariantChainMap_joining hk hS h).1 := by
  let r₀ : PathDatum S X := ⟨A, r.2.1, h.isPath_bot, r.2.2.2⟩
  let r₁ : PathDatum S X := ⟨A, r'.2.1, h.isPath_top, r'.2.2.2⟩
  have h₁ : pathIso m f hk hS r₀ r₁ = lowIso m f hk hS r₀.2 r₁.2 :=
    (pathIso_eq m f hk hS r₀ r₁ r₁.2.2.2 r₁.2.2.1 r₁.2.2.1).trans
      ((congrArg (lowIso m f hk hS r₀.2 r₁.2 ≪≫ ·)
        (lowIso_self m f hk hS r₁.2)).trans (Iso.trans_refl _))
  have h₂ : pathIso m f hk hS r₁ r' = Iso.refl _ := pathIso_data m f hk hS r₁ r'.2.2.1
  have key : pathIso m f hk hS r r' = lowIso m f hk hS r₀.2 r₁.2 := by
    rw [← pathIso_trans m f hk hS r r₀ r', ← pathIso_trans m f hk hS r₀ r₁ r', h₁, h₂,
      pathIso_data m f hk hS r h.isPath_bot]
    exact (Iso.refl_trans _).trans (Iso.trans_refl _)
  exact (congrArg Iso.hom key).trans (homMk_joining hk hS (r := r₀.2) (r' := r₁.2) h).symm

end Joining

/-- A map between chain maps that are bijective is a chain map when the composite is one. -/
theorem isEquivariantChainMap_of_comp_comp {R M₀ M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₀]
    [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃]
    [Module R M₃] {U₀ δ₀ : Module.End R M₀} {U₁ δ₁ : Module.End R M₁} {U₂ δ₂ : Module.End R M₂}
    {U₃ δ₃ : Module.End R M₃} {α : M₀ →ₗ[R] M₁} {φ : M₁ →ₗ[R] M₂} {β : M₂ →ₗ[R] M₃}
    (hα : IsEquivariantChainMap U₀ δ₀ U₁ δ₁ α) (hα' : Surjective α)
    (hβ : IsEquivariantChainMap U₂ δ₂ U₃ δ₃ β) (hβ' : Injective β)
    (h : IsEquivariantChainMap U₀ δ₀ U₃ δ₃ (β ∘ₗ φ ∘ₗ α)) :
    IsEquivariantChainMap U₁ δ₁ U₂ δ₂ φ := by
  have key : ∀ {e₀ : Module.End R M₀} {e₁ : Module.End R M₁} {e₂ : Module.End R M₂}
      {e₃ : Module.End R M₃}, α ∘ₗ e₀ = e₁ ∘ₗ α → β ∘ₗ e₂ = e₃ ∘ₗ β →
        (β ∘ₗ φ ∘ₗ α) ∘ₗ e₀ = e₃ ∘ₗ β ∘ₗ φ ∘ₗ α → φ ∘ₗ e₁ = e₂ ∘ₗ φ :=
    fun {e₀ e₁ e₂ e₃} h₁ h₂ h₃ => LinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := hα' x
      refine hβ' ?_
      have h₁ := LinearMap.congr_fun h₁ x
      have h₂ := LinearMap.congr_fun h₂ (φ (α x))
      have h₃ := LinearMap.congr_fun h₃ x
      simp only [LinearMap.comp_apply] at h₁ h₂ h₃ ⊢
      rw [← h₁, h₃, h₂]
  exact ⟨key hα.1 hβ.1 h.1, key hα.2 hβ.2 h.2⟩

/-- Morphisms that agree between two objects correspond to each other. -/
theorem hom_comp_eq_of_conj {C : Type*} [Category C] {P A A' B B' R : C} {i : P ≅ A} {k : A ≅ A'}
    {i' : P ≅ A'} (h : i ≪≫ k = i') {j : B ≅ R} {l : B ≅ B'} {j' : B' ≅ R} (h' : l ≪≫ j' = j)
    {φ : A ⟶ B} {φ' : A' ⟶ B'} (H : i.hom ≫ φ ≫ j.hom = i'.hom ≫ φ' ≫ j'.hom) :
    k.hom ≫ φ' = φ ≫ l.hom := by
  subst h h'
  simpa using H.symm

/-- Morphisms between complexes with equal coefficients that have one chain map. -/
theorem sigma_homMk_eq {G G' R : Type} [CommRing R] {L : Set ℤ}
    {a a' : G → G → ℤ → R} {b b' : G' → G' → ℤ → R} (ha : a = a') (hb : b = b')
    {φ : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    (h : IsEquivariantChainMap (lowerLevel R G L) (levelDifferential a L) (lowerLevel R G' L)
      (levelDifferential b L) φ)
    (h' : IsEquivariantChainMap (lowerLevel R G L) (levelDifferential a' L) (lowerLevel R G' L)
      (levelDifferential b' L) φ) :
    (⟨(.ofCoefficients a L, .ofCoefficients b L), VariableComplex.homMk
        (C := .ofCoefficients a L) (C' := .ofCoefficients b L) φ h⟩ :
      Σ Z : VariableComplex.{0, 0} R × VariableComplex.{0, 0} R, Z.1 ⟶ Z.2) =
        ⟨(.ofCoefficients a' L, .ofCoefficients b' L), VariableComplex.homMk
          (C := .ofCoefficients a' L) (C' := .ofCoefficients b' L) φ h'⟩ := by
  subst ha hb
  rfl

section Rule

variable {N : ℕ} {M : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {a b a' b' : Fin N} (hab : a ≠ b)
  (hab' : a' ≠ b') (m : Fin M.k) {f : Flavour} {S : Set (M.Generator a b)}
  {S' : Set (M.Generator a' b')}

/-- Maps between the complexes of two pairs of families, assigned to data and to paths over marked
surfaces. -/
structure IsLocalRule (V : ∀ Z : MarkedSurface M.Surface, MultiAnalyticData M → MarkedPath Z →
    MarkedPath Z → ((S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) → Prop) :
    Prop where
  /-- With continuation maps before and after, the maps are again such maps. -/
  comp : ∀ {Z Δ P P' R R' A C T T' φ},
    IsLowRegularJoining (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)) 3
      (markedGenerator (M.pair a b hab) Z '' S) A P' P T →
    IsLowRegularJoining (markedData (D := M.pair a' b' hab') Z (Δ.pairData a' b' hab')) 3
      (markedGenerator (M.pair a' b' hab') Z '' S') C R R' T' → V Z Δ P R φ →
        V Z Δ P' R' (levelMap (markedStrips (D := M.pair a' b' hab') m S' Z C) f.levels ∘ₗ φ ∘ₗ
          levelMap (markedStrips (D := M.pair a b hab) m S Z A) f.levels)
  /-- For regular paths the maps of any two data are homotopic. -/
  homotopic : ∀ {Z Δ Δ' P R φ φ'}, (markedMultiData Z Δ).IsRegularPath 3 a b hab P →
    (markedMultiData Z Δ).IsRegularPath 3 a' b' hab' R →
    (markedMultiData Z Δ').IsRegularPath 3 a b hab P →
    (markedMultiData Z Δ').IsRegularPath 3 a' b' hab' R → V Z Δ P R φ → V Z Δ' P R φ' →
      AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount (D := M.pair a b hab) m S Z P) f.levels)
        (lowerLevel (ZMod 2) S' f.levels)
        (levelDifferential (markedCount (D := M.pair a' b' hab') m S' Z R) f.levels) φ φ'

/-- A local rule with maps that do not change along the marked surfaces. -/
structure IsCornerRule (V : ∀ Z : MarkedSurface M.Surface, MultiAnalyticData M → MarkedPath Z →
    MarkedPath Z → ((S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) → Prop) : Prop
    extends IsLocalRule hab hab' m V where
  /-- Along continuous paths there are maps that do not change near the time zero. -/
  persists : ∀ (Δ : MultiAnalyticData M) (c : ℝ → MarkedSurface M.Surface)
    (r : ∀ t, LowPath (D := M.pair a b hab) (Δ.pairData a b hab) 3 S (c t))
    (q : ∀ t, LowPath (D := M.pair a' b' hab') (Δ.pairData a' b' hab') 3 S' (c t)),
    IsContinuousCurve Δ.nearDiagonal c (fun t => (r t).1) →
    IsContinuousCurve Δ.nearDiagonal c (fun t => (q t).1) →
      ∃ φ, ∀ᶠ t in 𝓝 0, V (c t) Δ (r t).1 (q t).1 φ

variable {hab hab' m} {V : ∀ Z : MarkedSurface M.Surface, MultiAnalyticData M → MarkedPath Z →
    MarkedPath Z → ((S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) → Prop}
  (hk : M.k = 1)

/-- A regular path over a marked surface is one that is regular in low index. -/
def lowPathOf {Δ : MultiAnalyticData M} {Z : MarkedSurface M.Surface} {P : MarkedPath Z}
    (S : Set (M.Generator a b)) (hP : (markedMultiData Z Δ).IsRegularPath 3 a b hab P) :
    LowPath (D := M.pair a b hab) (Δ.pairData a b hab) 3 S Z :=
  ⟨P, (isNearlySymmetricPathFor_markedMultiData Z Δ hab).1 hP.path,
    isLowRegular_of_isRegularPath hP _⟩

section Local

variable (hV : IsLocalRule hab hab' m V) (hS : IsDiscSetting (M.pair a b hab) f S)
  (hS' : IsDiscSetting (M.pair a' b' hab') f S')

include hV hk hS hS'

/-- The maps of a rule are chain maps. -/
theorem IsLocalRule.isEquivariantChainMap {Z : MarkedSurface M.Surface} {Δ : MultiAnalyticData M}
    {r : PathDatum (D := M.pair a b hab) S Z} {q : PathDatum (D := M.pair a' b' hab') S' Z}
    (hr : (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)).IsPath r.2.1)
    (hq : (markedData (D := M.pair a' b' hab') Z (Δ.pairData a' b' hab')).IsPath q.2.1)
    {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    (hφ : V Z Δ r.2.1 q.2.1 φ) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount (D := M.pair a b hab) m S Z r.2.1) f.levels)
      (lowerLevel (ZMod 2) S' f.levels)
      (levelDifferential (markedCount (D := M.pair a' b' hab') m S' Z q.2.1) f.levels) φ := by
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hab
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hab'
  obtain ⟨A, hA⟩ := (lowPathOf S hP).exists_joining ⟨r.2.1, hr, r.2.2.2⟩
  obtain ⟨C, hC⟩ := LowPath.exists_joining ⟨q.2.1, hq, q.2.2.2⟩ (lowPathOf S' hR)
  have h := hV.comp hA hC hφ
  have hA' := isEquivariantChainMap_joining (D := M.pair a b hab) (m := m) (f := f) hk hS hA
  have hC' := isEquivariantChainMap_joining (D := M.pair a' b' hab') (m := m) (f := f) hk hS'
    hC
  exact isEquivariantChainMap_of_comp_comp hA'.1 hA'.2.surjective hC'.1 hC'.2.injective
    (hV.homotopic hP hR hP hR h h).1

/-- The maps of a rule for two pairs of paths correspond to each other. -/
theorem IsLocalRule.pathIso_comp {Z : MarkedSurface M.Surface} {Δ Δ' : MultiAnalyticData M}
    {r r' : PathDatum (D := M.pair a b hab) S Z} {q q' : PathDatum (D := M.pair a' b' hab') S' Z}
    (hr : (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)).IsPath r.2.1)
    (hq : (markedData (D := M.pair a' b' hab') Z (Δ.pairData a' b' hab')).IsPath q.2.1)
    (hr' : (markedData (D := M.pair a b hab) Z (Δ'.pairData a b hab)).IsPath r'.2.1)
    (hq' : (markedData (D := M.pair a' b' hab') Z (Δ'.pairData a' b' hab')).IsPath q'.2.1)
    {φ φ' : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    (hφ : V Z Δ r.2.1 q.2.1 φ) (hφ' : V Z Δ' r'.2.1 q'.2.1 φ') {h h' : _} :
    (pathIso (D := M.pair a b hab) m f hk hS r r').hom ≫
        VariableComplex.homMk (C := lowComplex (D := M.pair a b hab) m f S Z r'.2.1)
          (C' := lowComplex (D := M.pair a' b' hab') m f S' Z q'.2.1) φ' h' =
      VariableComplex.homMk (C := lowComplex (D := M.pair a b hab) m f S Z r.2.1)
          (C' := lowComplex (D := M.pair a' b' hab') m f S' Z q.2.1) φ h ≫
        (pathIso (D := M.pair a' b' hab') m f hk hS' q q').hom := by
  obtain ⟨P, hP, hP'⟩ :=
    exists_isRegularPath_common (markedMultiData Z Δ) (markedMultiData Z Δ') hab
  obtain ⟨R, hR, hR'⟩ :=
    exists_isRegularPath_common (markedMultiData Z Δ) (markedMultiData Z Δ') hab'
  let p₀ : PathDatum (D := M.pair a b hab) S Z := ⟨_, lowPathOf S hP⟩
  let s₀ : PathDatum (D := M.pair a' b' hab') S' Z := ⟨_, lowPathOf S' hR⟩
  obtain ⟨A, hA⟩ := (lowPathOf S hP).exists_joining ⟨r.2.1, hr, r.2.2.2⟩
  obtain ⟨A', hA'⟩ := (lowPathOf S hP').exists_joining ⟨r'.2.1, hr', r'.2.2.2⟩
  obtain ⟨C, hC⟩ := LowPath.exists_joining ⟨q.2.1, hq, q.2.2.2⟩ (lowPathOf S' hR)
  obtain ⟨C', hC'⟩ := LowPath.exists_joining ⟨q'.2.1, hq', q'.2.2.2⟩ (lowPathOf S' hR')
  have e₁ := pathIso_hom_eq (D := M.pair a b hab) (m := m) (f := f) (hk := hk) (hS := hS)
    (r := p₀) (r' := r) hA
  have e₁' := pathIso_hom_eq (D := M.pair a b hab) (m := m) (f := f) (hk := hk) (hS := hS)
    (r := p₀) (r' := r') hA'
  have e₂ := pathIso_hom_eq (D := M.pair a' b' hab') (m := m) (f := f) (hk := hk) (hS := hS')
    (r := q) (r' := s₀) hC
  have e₂' := pathIso_hom_eq (D := M.pair a' b' hab') (m := m) (f := f) (hk := hk) (hS := hS')
    (r := q') (r' := s₀) hC'
  refine hom_comp_eq_of_conj (pathIso_trans (D := M.pair a b hab) m f hk hS p₀ r r')
    (pathIso_trans (D := M.pair a' b' hab') m f hk hS' q q' s₀) ?_
  rw [e₁, e₁', e₂, e₂']
  exact (VariableComplex.homMk_eq_iff _ _).2
    (hV.homotopic hP hR hP' hR' (hV.comp hA hC hφ) (hV.comp hA' hC' hφ'))

end Local

variable (hS : IsClassClosed (M.pair a b hab) S) (hord : HasDomainOrder (M.pair a b hab) S)
  (hS' : IsClassClosed (M.pair a' b' hab') S') (hord' : HasDomainOrder (M.pair a' b' hab') S')

include hk hS hord hS' hord'

/-- **The maps of a rule are a coherent map** between the complexes of the paths of all data over
all marked surfaces. -/
theorem IsCornerRule.exists_isCoherentMap (hV : IsCornerRule hab hab' m V) : ∃ g,
    (pathFamily (D := M.pair a b hab) m f hk hS hord).IsCoherentMap
      (pathFamily (D := M.pair a' b' hab') m f hk hS' hord') g ∧
    ∀ Z (r : PathDatum (D := M.pair a b hab) S Z) (q : PathDatum (D := M.pair a' b' hab') S' Z) Δ φ,
      (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)).IsPath r.2.1 →
      (markedData (D := M.pair a' b' hab') Z (Δ.pairData a' b' hab')).IsPath q.2.1 →
      V Z Δ r.2.1 q.2.1 φ → ∃ h, g Z r q = VariableComplex.homMk
        (C := lowComplex (D := M.pair a b hab) m f S Z r.2.1)
        (C' := lowComplex (D := M.pair a' b' hab') m f S' Z q.2.1) φ h := by
  have h₁ := hord.isDiscSetting (f := f) hS
  have h₂ := hord'.isDiscSetting (f := f) hS'
  obtain ⟨Δ₀⟩ := nonempty_multiAnalyticData M
  let R : ∀ Z (r : PathDatum (D := M.pair a b hab) S Z)
      (q : PathDatum (D := M.pair a' b' hab') S' Z),
      (lowComplex (D := M.pair a b hab) m f S Z r.2.1 ⟶
        lowComplex (D := M.pair a' b' hab') m f S' Z q.2.1) → Prop := fun Z r q Φ =>
    ∃ Δ φ, (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)).IsPath r.2.1 ∧
      (markedData (D := M.pair a' b' hab') Z (Δ.pairData a' b' hab')).IsPath q.2.1 ∧
      V Z Δ r.2.1 q.2.1 φ ∧ ∃ h, Φ = VariableComplex.homMk φ h
  have hloc : ∀ c : ℝ → MarkedSurface M.Surface, IsSurfaceFamily univ (fun t => (c t).map) →
      ∃ (r : ∀ t, PathDatum (D := M.pair a b hab) S (c t))
        (q : ∀ t, PathDatum (D := M.pair a' b' hab') S' (c t)),
        IsContinuousDatum (D := M.pair a b hab) c r ∧
          IsContinuousDatum (D := M.pair a' b' hab') c q ∧ ∃ Φ₀, R (c 0) (r 0) (q 0) Φ₀ ∧
          ∀ᶠ t in 𝓝 0, ∃ Φ, R (c t) (r t) (q t) Φ ∧
            (⟨(lowComplex (D := M.pair a b hab) m f S (c t) (r t).2.1,
                lowComplex (D := M.pair a' b' hab') m f S' (c t) (q t).2.1), Φ⟩ :
              Σ Z : VariableComplex.{0, 0} (ZMod 2) × VariableComplex.{0, 0} (ZMod 2), Z.1 ⟶ Z.2) =
                ⟨(lowComplex (D := M.pair a b hab) m f S (c 0) (r 0).2.1,
                  lowComplex (D := M.pair a' b' hab') m f S' (c 0) (q 0).2.1), Φ₀⟩ := fun c hc => by
    obtain ⟨P, hP, hlow, hcP⟩ := exists_isPath_forall_curve (D := M.pair a b hab) (p := 3)
      (by norm_num) ENNReal.ofNat_ne_top ![Δ₀.pairData a b hab] hk (fun x hx y h => (hS x y h).1 hx)
      hord hc
    obtain ⟨Q, hQ, hlow', hcQ⟩ := exists_isPath_forall_curve (D := M.pair a' b' hab') (p := 3)
      (by norm_num) ENNReal.ofNat_ne_top ![Δ₀.pairData a' b' hab'] hk
      (fun x hx y h => (hS' x y h).1 hx) hord' hc
    obtain ⟨φ, hφ⟩ := hV.persists Δ₀ c (fun t => ⟨P t, hP 0 t, hlow t⟩)
      (fun t => ⟨Q t, hQ 0 t, hlow' t⟩) (hcP 0) (hcQ 0)
    have hch := fun (t : ℝ) ht => hV.isEquivariantChainMap hk h₁ h₂ (Δ := Δ₀) (Z := c t)
      (r := ⟨_, P t, hP 0 t, hlow t⟩) (q := ⟨_, Q t, hQ 0 t, hlow' t⟩) (hP 0 t) (hQ 0 t) (φ := φ) ht
    refine ⟨fun t => ⟨_, P t, hP 0 t, hlow t⟩, fun t => ⟨_, Q t, hQ 0 t, hlow' t⟩,
      ⟨_, _, rfl, hcP 0⟩, ⟨_, _, rfl, hcQ 0⟩, VariableComplex.homMk φ (hch 0 hφ.self_of_nhds),
      ⟨Δ₀, φ, hP 0 0, hQ 0 0, hφ.self_of_nhds, _, rfl⟩, ?_⟩
    filter_upwards [hφ, eventually_markedCount_eq (D := M.pair a b hab) hk m hS hord
      (r := fun t => ⟨P t, hP 0 t, hlow t⟩) (hcP 0), eventually_markedCount_eq
      (D := M.pair a' b' hab') hk m hS' hord' (r := fun t => ⟨Q t, hQ 0 t, hlow' t⟩) (hcQ 0)]
      with t ht e e'
    exact ⟨VariableComplex.homMk φ (hch t ht), ⟨Δ₀, φ, hP 0 t, hQ 0 t, ht, _, rfl⟩,
      sigma_homMk_eq e e' _ _⟩
  refine (CoherentFamily.exists_isCoherentMap
    (F := pathFamily (D := M.pair a b hab) m f hk hS hord)
    (G := pathFamily (D := M.pair a' b' hab') m f hk hS' hord') R (fun Z => ?_) ?_
      fun c r q hr _ => ?_).imp fun g hg => ⟨hg.1, fun Z r q Δ φ hr hq hφ =>
        ⟨hV.isEquivariantChainMap hk h₁ h₂ hr hq hφ,
          hg.2 Z r q _ ⟨Δ, φ, hr, hq, hφ, _, rfl⟩⟩⟩
  · obtain ⟨r, q, -, -, Φ, hΦ, -⟩ := hloc (fun _ => Z) (Z.isSurfaceFamily_const univ)
    exact ⟨r 0, q 0, Φ, hΦ⟩
  · rintro Z r r' q q' _ _ ⟨Δ, φ, hr, hq, hφ, h, rfl⟩ ⟨Δ', φ', hr', hq', hφ', h', rfl⟩
    exact hV.pathIso_comp hk h₁ h₂ hr hq hr' hq' hφ hφ'
  · obtain ⟨A, r₀, rfl, hr₀⟩ := hr
    exact hloc c hr₀.isSurfaceFamily

end Rule

end FurtherProofs.FloerNaturality
