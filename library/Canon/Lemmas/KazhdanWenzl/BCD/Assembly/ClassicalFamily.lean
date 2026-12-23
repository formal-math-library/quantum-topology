/-
Marked categorifications of a classical representation ring along a family of parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelMultiplicities
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Labelled

/-!
# The classical rings along a family of parameters

* `TubaWenzl.exists_marked_classical_family`: if the polynomial representations carry at `q = 1` a
  generated nondegenerate tower with a corner rule along a family of box rules and the family has
  models at all points of a connected space, the ring of the polynomial representations has
  marked categorifications at all points.
-/

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

namespace TubaWenzl

universe v u

variable {G : Type} [Group G] {n : Type} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ}
  [IsTensor ℂ (FDRep.IsPolynomial ι).FullSubcategory]
  [IsSemisimple (FDRep.IsPolynomial ι).FullSubcategory]

/-- **The classical rings along a family.** Let the polynomial representations have, at a point
with `q = 1` and `r⁻¹ = c`, a generated nondegenerate power tower on the vector representation
with a corner rule along a family of box rules, and let every point have a model. Then at every
point some categorification of the ring has the eigenvalues of the parameters, with the
orthogonal marks if `c = 1` and the symplectic marks if `c = -1`. -/
theorem exists_marked_classical_family
    (hss : ∀ i, Representation.IsSemisimpleRepresentation (PolynomialRep.vectorPow ι i).ρ)
    (hneg : ∃ g₀, ι g₀ = -1) {Q : Type} [TopologicalSpace Q] [PreconnectedSpace Q]
    {F : ParamFamily ℂ Q} {W : WalkFamily F} {S : Set YoungDiagram} {f : W.V → YoungDiagram}
    (hΓ : ∀ t, (W.rule t).IsMarkedBoxRule S (f ∘ (W.vertex t).symm))
    (R : ∀ t, ∃ R : W.Realisation.{0, 0, v, u} t, R.γ = 1)
    {t₀ : Q} {c : ℂ} (hq : ((F.par t₀).q : ℂ) = 1) (hr : ((F.par t₀).r : ℂ)⁻¹ = c)
    {p : ExactPairing (polyVector ι) (polyVector ι)}
    {T : Tower (F.par t₀) fun m => End (lpow (polyVector ι) m)} (hT : T.IsPowerTower p 1)
    (hnd : T.IsNondegenerate) (hgen : ∀ m, Function.Surjective (T.genHom m))
    (K : T.CornerRule (W.rule t₀)) (t : Q) :
    let V := polyVector ι
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    let Marked := fun x₂ x₁₁ : GrothendieckRing (FDRep.IsPolynomial ι).FullSubcategory =>
      ∃ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ
          (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory))
        (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling S X ∧
        (𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk (X oneBox) ∧
          𝒞.iso.1 x₂ = GrothendieckRing.mk (X twoRow) ∧
          𝒞.iso.1 x₁₁ = GrothendieckRing.mk (X twoCol)) ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) ((F.par t).q : ℂ)
          (-((F.par t).q : ℂ)⁻¹) ((F.par t).r : ℂ)⁻¹
    (c = 1 → Marked (GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1)
      (GrothendieckRing.mk E)) ∧
    (c = -1 → Marked (GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E)
      (GrothendieckRing.mk E - 1)) := by
  intro V E Marked
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := (FDRep.IsPolynomial ι).FullSubcategory)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := (FDRep.IsPolynomial ι).FullSubcategory)
  let R₀ : W.Realisation t₀ :=
    { C := (FDRep.IsPolynomial ι).FullSubcategory
      X := V
      pairing := p
      γ := 1
      γ_ne := one_ne_zero
      tower := T
      isPowerTower := hT
      corners := K
      isNondegenerate := hnd
      generated := hgen
      exists_retract := fun Z _ => exists_retract_lpow_polyVector hss Z
      hom_eq_zero := fun {m m'} hm φ => hom_lpow_polyVector_eq_zero hneg hm φ }
  obtain ⟨Y, hY, hobj, ⟨e⟩, heig⟩ := R₀.exists_labelling f rfl (hΓ t₀)
  rw [hq, hr, inv_one] at heig
  obtain ⟨h, h'⟩ := marks_polynomial hY (hΓ t₀).mem.2.1 (hΓ t₀).mem.2.2 e heig
  exact ⟨fun hc => WalkFamily.exists_marked_of_models (x := (GrothendieckRing.mk V,
      GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1,
      GrothendieckRing.mk E)) f hΓ R R₀ hY hobj (RingEquiv.refl _) (Set.image_id _) (h hc) t,
    fun hc => WalkFamily.exists_marked_of_models (x := (GrothendieckRing.mk V,
      GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E,
      GrothendieckRing.mk E - 1)) f hΓ R R₀ hY hobj (RingEquiv.refl _) (Set.image_id _)
      (h' hc) t⟩

end TubaWenzl
