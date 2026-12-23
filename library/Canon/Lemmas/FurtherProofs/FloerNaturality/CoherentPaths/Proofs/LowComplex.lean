/-
The complexes of the paths over all marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.HomotopyCategory
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.JoiningMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.LowPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.Relabelled

/-!
# The complexes of the paths over all marked surfaces

A pointed diagram can be read with every complex structure on its surface.  The discs of a path for
such a structure between the generators of a fixed set give a complex on these generators.  Over one
structure the continuation maps of two paths that are regular in low index have one class, an
isomorphism in the homotopy category, and these classes compose.

## Main definitions

* `FurtherProofs.FloerNaturality.markedCount`, `FurtherProofs.FloerNaturality.markedStrips`: the
  numbers of discs and strips.
* `FurtherProofs.FloerNaturality.lowComplex`: the complex of a path.
* `FurtherProofs.FloerNaturality.lowIso`: the isomorphism of two paths.

## Main results

* `FurtherProofs.FloerNaturality.lowIso_trans`: the isomorphisms compose.
* `FurtherProofs.FloerNaturality.homMk_joining`: they are the classes of all continuation maps.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.VariableComplex

variable {R : Type*} [CommRing R] {C C' : VariableComplex R}

/-- The isomorphism of a bijective equivariant chain map. -/
def isoOfBijective {φ : C.carrier →ₗ[R] C'.carrier}
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ)
    (hφ : Bijective φ) : C ≅ C' :=
  isoMk (χ := (LinearEquiv.ofBijective φ hφ).symm.toLinearMap) ⟨h, h.symm hφ, by
    rw [show (LinearEquiv.ofBijective φ hφ).symm.toLinearMap ∘ₗ φ = LinearMap.id from
      LinearMap.ext (LinearEquiv.ofBijective φ hφ).symm_apply_apply]
    exact IsEquivariantChainMap.id.homotopic, by
    rw [show φ ∘ₗ (LinearEquiv.ofBijective φ hφ).symm.toLinearMap = LinearMap.id from
      LinearMap.ext (LinearEquiv.ofBijective φ hφ).apply_symm_apply]
    exact IsEquivariantChainMap.id.homotopic⟩

/-- The complex with a differential that is given by coefficients. -/
abbrev ofCoefficients {G : Type} {R : Type} [CommRing R] (a : G → G → ℤ → R) (L : Set ℤ) :
    VariableComplex.{0, 0} R where
  carrier := G × L →₀ R
  variableMap := lowerLevel R G L
  differential := levelDifferential a L

/-- Isomorphisms of complexes with equal coefficients are equal when chain maps in their classes are
homotopic. -/
theorem sigma_iso_eq {G G' R : Type} [CommRing R] {L : Set ℤ} {a a' : G → G → ℤ → R}
    {b b' : G' → G' → ℤ → R} (ha : a = a') (hb : b = b')
    {e : ofCoefficients a L ≅ ofCoefficients b L} {e' : ofCoefficients a' L ≅ ofCoefficients b' L}
    {φ φ' : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    (hφ : IsEquivariantChainMap (lowerLevel R G L) (levelDifferential a L) (lowerLevel R G' L)
      (levelDifferential b L) φ)
    (hφ' : IsEquivariantChainMap (lowerLevel R G L) (levelDifferential a' L) (lowerLevel R G' L)
      (levelDifferential b' L) φ')
    (he : homMk (C := ofCoefficients a L) (C' := ofCoefficients b L) φ hφ = e.hom)
    (he' : homMk (C := ofCoefficients a' L) (C' := ofCoefficients b' L) φ' hφ' = e'.hom)
    (h : AreEquivariantlyHomotopic (lowerLevel R G L) (levelDifferential a' L) (lowerLevel R G' L)
      (levelDifferential b' L) φ φ') :
    (⟨(ofCoefficients a L, ofCoefficients b L), e⟩ :
      Σ Z : VariableComplex.{0, 0} R × VariableComplex.{0, 0} R, Z.1 ≅ Z.2) =
        ⟨(ofCoefficients a' L, ofCoefficients b' L), e'⟩ := by
  subst ha hb
  rw [show e = e' from Iso.ext (he.symm.trans (((homMk_eq_iff _ _).2 h).trans he'))]

end FurtherTheory.FloerNaturality.VariableComplex

namespace FurtherProofs.FloerNaturality

/-- Composites of maps that are carried along are carried along. -/
theorem comp_comp_eq {R M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃] {e₁ : M₁ →ₗ[R] N₁}
    {e₂ : M₂ →ₗ[R] N₂} {e₃ : M₃ →ₗ[R] N₃} {φ : M₁ →ₗ[R] M₂} {ψ : N₁ →ₗ[R] N₂} {φ' : M₂ →ₗ[R] M₃}
    {ψ' : N₂ →ₗ[R] N₃} (h : ψ ∘ₗ e₁ = e₂ ∘ₗ φ) (h' : ψ' ∘ₗ e₂ = e₃ ∘ₗ φ') :
    (ψ' ∘ₗ ψ) ∘ₗ e₁ = e₃ ∘ₗ φ' ∘ₗ φ := by
  rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h', LinearMap.comp_assoc]

/-- A map that is carried to a bijective one by bijective maps is bijective. -/
theorem bijective_of_comp_eq {R M₁ M₂ N₁ N₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {e₁ : M₁ →ₗ[R] N₁} {e₂ : M₂ →ₗ[R] N₂} {φ : M₁ →ₗ[R] M₂} {ψ : N₁ →ₗ[R] N₂}
    (h : ψ ∘ₗ e₁ = e₂ ∘ₗ φ) (h₁ : Bijective e₁) (h₂ : Bijective e₂) (hψ : Bijective ψ) :
    Bijective φ := by
  have := hψ.comp h₁
  rw [← LinearMap.coe_comp, h, LinearMap.coe_comp] at this
  exact (h₂.of_comp_iff' _).1 this

variable {D : PointedDiagram} (m : Fin D.k) (f : Flavour) (S : Set D.Generator)
  (X : MarkedSurface D.Surface)

/-- The numbers of discs of a path over the marked surface `X` between the generators in `S`. -/
abbrev markedCount (P : (markedDiagram D X).target.Path D.d) (x y : S) (n : ℤ) : ZMod 2 :=
  DiscLevels.count (markedDiagram D X).lower (markedDiagram D X).upper ((markedDiagram D X).w m) P
    (markedGenerator D X x) (markedGenerator D X y) n

/-- The numbers of strips of a family over the marked surface `X` between the generators in `S`. -/
abbrev markedStrips (K : ℝ → (markedDiagram D X).target.Path D.d) (x y : S) : ℤ → ZMod 2 :=
  continuationCount (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
    ((markedDiagram D X).w m) (fun s t => K t s) (markedGenerator D X x).1 (markedGenerator D X y).1

/-- The complex of a path over the marked surface `X` on the generators in `S`. -/
abbrev lowComplex (P : (markedDiagram D X).target.Path D.d) : VariableComplex.{0, 0} (ZMod 2) :=
  .ofCoefficients (markedCount m S X P) f.levels

variable {m f S X}

/-- A set of generators that is closed under classes is closed on every marked surface. -/
theorem isClassClosed_markedGenerator (hS : IsClassClosed D S) :
    IsClassClosed (markedDiagram D X) (markedGenerator D X '' S) := by
  rintro x y ⟨φ⟩
  obtain ⟨x, rfl⟩ := (markedGenerator D X).surjective x
  obtain ⟨y, rfl⟩ := (markedGenerator D X).surjective y
  rw [(markedGenerator D X).injective.mem_set_image, (markedGenerator D X).injective.mem_set_image]
  exact hS x y ⟨(D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).symm φ⟩

variable (X) in
/-- Antichains of domains are antichains on every marked surface. -/
theorem isDiscSetting_marked (hS : IsDiscSetting D f S) :
    IsDiscSetting (markedDiagram D X) f (markedGenerator D X '' S) := by
  have key : ∀ {x y : D.Generator} (φ : Degeneration.Cls (markedDiagram D X).lower
      (markedDiagram D X).upper (markedGenerator D X x) (markedGenerator D X y)) {g μ},
      IsMaslovIndex (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper) φ μ →
      IsDomain (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper) φ g →
      ∃ ψ : Degeneration.Cls D.lower D.upper x y,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ ∧
        IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ (g ∘ X.map) := fun {x y} φ {g μ} hμ hg => by
    obtain ⟨φ, rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).surjective φ
    exact ⟨φ, (D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x y φ μ).1 hμ,
      isDomain_marked X hg⟩
  refine ⟨isClassClosed_markedGenerator hS.closed, ?_, fun hf => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ φ' g g' μ hμ hμ' hg hg' hw hle q hq
    obtain ⟨ψ, h₁, h₂⟩ := key φ hμ hg
    obtain ⟨ψ', h₁', h₂'⟩ := key φ' hμ' hg'
    rw [offCurves_marked] at hq hle
    obtain ⟨q, hq, rfl⟩ := hq
    exact hS.antichain x hx y hy ψ ψ' _ _ μ h₁ h₁' h₂ h₂' hw
      (fun p hp => hle _ (mem_image_of_mem _ hp)) q hq
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ φ' g g' μ hμ hμ' hg hg' hle q hq
    obtain ⟨ψ, h₁, h₂⟩ := key φ hμ hg
    obtain ⟨ψ', h₁', h₂'⟩ := key φ' hμ' hg'
    rw [offCurves_marked] at hq hle
    obtain ⟨q, hq, rfl⟩ := hq
    exact hS.strong hf x hx y hy ψ ψ' _ _ μ h₁ h₁' h₂ h₂'
      (fun p hp => hle _ (mem_image_of_mem _ hp)) q hq

/-- The map of a family over the strip, with the generators read in the marked surface. -/
theorem levelMap_comp_relabel (K : ℝ → (markedDiagram D X).target.Path D.d) :
    levelMap (stripCount (markedDiagram D X) m (fun s t => K t s) (markedGenerator D X '' S))
        f.levels ∘ₗ relabel (ZMod 2) f.levels ((markedGenerator D X).image S) =
      relabel (ZMod 2) f.levels ((markedGenerator D X).image S) ∘ₗ
        levelMap (markedStrips m S X K) f.levels :=
  levelMap_comp_lmapDomain _ _ (fun _ _ _ => rfl) _

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {A : AnalyticData D} (hk : D.k = 1)
  (hS : IsDiscSetting D f S)
  {P P' P'' : (markedDiagram D X).target.Path D.d}
  {K K' K'' : ℝ → (markedDiagram D X).target.Path D.d} {T T' T'' : ℝ}

include hk hS

/-- The map of a joining is a bijective chain map. -/
theorem isEquivariantChainMap_joining
    (h : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K P P' T) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount m S X P) f.levels) (lowerLevel (ZMod 2) S f.levels)
        (levelDifferential (markedCount m S X P') f.levels)
        (levelMap (markedStrips m S X K) f.levels) ∧
      Bijective (levelMap (markedStrips m S X K) f.levels) := by
  have hX := isDiscSetting_marked X hS
  obtain ⟨g, hg, hb, -⟩ := h.exists_bijective_inducesOnHomology (D := markedDiagram D X) hk m
    (by norm_num) ENNReal.ofNat_ne_top hX.closed f hX.antichain hX.strong
  have hrel := levelMap_comp_relabel (m := m) (f := f) (S := S) K
  refine ⟨(areEquivariantlyHomotopic_relabel ((markedGenerator D X).image S)
    ((markedGenerator D X).image S) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hrel hrel
      (IsEquivariantChainMap.homotopic ⟨hg.2.1, hg.1⟩)).1,
    bijective_of_comp_eq hrel (bijective_relabel _) (bijective_relabel _) hb⟩

/-- **The maps of joinings compose** up to chain homotopy. -/
theorem comp_joining_marked
    (h : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K P P' T)
    (h' : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K' P' P'' T')
    (h'' : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K'' P P'' T'') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P'') f.levels)
      (levelMap (markedStrips m S X K') f.levels ∘ₗ levelMap (markedStrips m S X K) f.levels)
      (levelMap (markedStrips m S X K'') f.levels) := by
  have H := comp_joining (D := markedDiagram D X) hk m (isDiscSetting_marked X hS) h h' h''
  exact areEquivariantlyHomotopic_relabel (L := f.levels) ((markedGenerator D X).image S)
    ((markedGenerator D X).image S) (a := markedCount m S X P) (a' := markedCount m S X P'')
    (b := setCount (markedDiagram D X) m P (markedGenerator D X '' S))
    (b' := setCount (markedDiagram D X) m P'' (markedGenerator D X '' S))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (comp_comp_eq (levelMap_comp_relabel K) (levelMap_comp_relabel K')) (levelMap_comp_relabel K'')
    H

omit hk hS in
/-- Two paths that are regular in low index have a joining. -/
theorem LowPath.exists_joining (r r' : LowPath A 3 S X) :
    ∃ K, IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K r.1 r'.1 1 :=
  (exists_isLowRegularJoining (markedData X A) (by norm_num) ENNReal.ofNat_ne_top r.2.2 r'.2.2
    r.2.1 r'.2.1).imp fun _ h => h.1

variable (m f)

/-- The isomorphism of the complexes of two paths over one marked surface: the class of their
continuation maps. -/
def lowIso (r r' : LowPath A 3 S X) : lowComplex m f S X r.1 ≅ lowComplex m f S X r'.1 :=
  VariableComplex.isoOfBijective
    (isEquivariantChainMap_joining hk hS (r.exists_joining r').choose_spec).1
    (isEquivariantChainMap_joining hk hS (r.exists_joining r').choose_spec).2

/-- The isomorphisms compose. -/
theorem lowIso_trans (r r' r'' : LowPath A 3 S X) :
    lowIso m f hk hS r r' ≪≫ lowIso m f hk hS r' r'' = lowIso m f hk hS r r'' :=
  Iso.ext ((VariableComplex.homMk_eq_iff _ _).2 (comp_joining_marked hk hS
    (r.exists_joining r').choose_spec (r'.exists_joining r'').choose_spec
    (r.exists_joining r'').choose_spec))

variable {m f}

/-- **All continuation maps** of two paths over one marked surface have this class. -/
theorem homMk_joining {r r' : LowPath A 3 S X}
    (h : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K r.1 r'.1 T) :
    VariableComplex.homMk (C := lowComplex m f S X r.1) (C' := lowComplex m f S X r'.1)
        (levelMap (markedStrips m S X K) f.levels)
        (isEquivariantChainMap_joining hk hS h).1 =
      (lowIso m f hk hS r r').hom := by
  have h₀ := (r.exists_joining r).choose_spec
  exact (VariableComplex.homMk_eq_iff _ _).2 ((comp_joining_marked hk hS h₀ h h).symm.trans
    (comp_joining_marked hk hS h₀ h (r.exists_joining r').choose_spec))

end FurtherProofs.FloerNaturality
