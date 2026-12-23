/-
The identifications of the Chern–Simons lines over one class of flat connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Gauge

/-!
# Lifts between the lines over a class

Two flat connections with the smallest stabiliser acting trivially that have the same class are
related by a gauge transformation, and all the gauge transformations between them have the same
lift to the lines. This lift identifies the lines over one class, compatibly with composition.

## Main definitions and results

* `ChernSimons.StarModuli.exists_gauge`
* `ChernSimons.gaugeLiftMap`, `ChernSimons.gaugeLiftMap_eq`
* `ChernSimons.gaugeLiftMap_self`, `ChernSimons.gaugeLiftMap_comp`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

open SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

/-- Connections with the same class are related by a gauge transformation. -/
theorem StarModuli.exists_gauge {A' A : flatStar D P}
    (h : StarModuli.mk D P A' = StarModuli.mk D P A) : ∃ φ, P.IsPullback φ A'.1 A.1 := by
  have heq : Equivalence fun A A' : flatStar D P => ∃ φ, P.IsPullback φ A'.1 A.1 :=
    ⟨fun B => ⟨gaugeRefl P, IsPullback.refl B.1⟩,
      fun ⟨φ, hφ⟩ => ⟨gaugeSymm φ, hφ.symm⟩,
      fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ⟨gaugeTrans ψ φ, IsPullback.trans (fun _ => rfl) hφ hψ⟩⟩
  exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h.symm)

/-- The lifts of two gauge transformations between the same two connections of `𝒜♭_*` agree:
their quotient fixes a connection, hence acts trivially. -/
theorem IsGaugeLift.eq_of_mem_flatStar {A' A : P.Connection} (hA : A ∈ flatStar D P)
    {φ ψ : P.Gauge} (hφ : P.IsPullback φ A A') (hψ : P.IsPullback ψ A A')
    {Φ Ψ : D.line (P.field A').surface.orientation (P.field A').connection →ₗ[ℂ] D.line (P.field
        A).surface.orientation (P.field A).connection} (hΦ : IsGaugeLift D P φ Φ)
    (hΨ : IsGaugeLift D P ψ Ψ) : Φ = Ψ := by
  obtain ⟨Θ, hΘ, -, hiso⟩ := exists_isGaugeLift D hψ.symm
  have hfix : ∀ χ : P.Gauge, P.IsPullback χ A A' →
      ∀ X : D.line (P.field A').surface.orientation (P.field A').connection →ₗ[ℂ] D.line (P.field
          A).surface.orientation (P.field A).connection, IsGaugeLift D P χ X →
        LinearMap.id = X.comp Θ := fun χ hχ X hX =>
    IsGaugeLift.comp (χ := gaugeTrans χ (gaugeSymm ψ)) (fun _ => rfl) hψ.symm hχ hΘ hX
      (hA.2.2 _ (IsPullback.trans (fun _ => rfl) hψ.symm hχ))
  refine LinearMap.ext fun σ => ?_
  obtain ⟨τ, rfl⟩ := hiso.bijective.2 σ
  exact LinearMap.congr_fun ((hfix φ hφ Φ hΦ).symm.trans (hfix ψ hψ Ψ hΨ)) τ

open scoped Classical in
/-- The map of lines, from that of `A'` to that of `A`, of any gauge transformation that pulls
`A'` back to `A`, for connections of `𝒜♭_*` with the same class; zero when the classes differ. -/
def gaugeLiftMap (A' A : flatStar D P) :
    D.line (P.field A'.1).surface.orientation (P.field A'.1).connection →ₗ[ℂ] D.line (P.field
        A.1).surface.orientation (P.field A.1).connection :=
  if h : StarModuli.mk D P A' = StarModuli.mk D P A then
    (exists_isGaugeLift D (StarModuli.exists_gauge h.symm).choose_spec).choose
  else 0

/-- The identification of the lines over a class is the lift of every gauge transformation
between the two connections. -/
theorem gaugeLiftMap_eq {A' A : flatStar D P} {φ : P.Gauge} (h : P.IsPullback φ A.1 A'.1)
    {Ψ : D.line (P.field A'.1).surface.orientation (P.field A'.1).connection →ₗ[ℂ] D.line (P.field
        A.1).surface.orientation (P.field A.1).connection} (hΨ : IsGaugeLift D P φ Ψ) :
    gaugeLiftMap A' A = Ψ := by
  have e : StarModuli.mk D P A' = StarModuli.mk D P A :=
    (Quot.sound ⟨φ, h⟩ : Quot.mk _ A' = Quot.mk _ A)
  rw [gaugeLiftMap, dif_pos e]
  exact IsGaugeLift.eq_of_mem_flatStar A.2 (StarModuli.exists_gauge e.symm).choose_spec h
    (exists_isGaugeLift D (StarModuli.exists_gauge e.symm).choose_spec).choose_spec.1 hΨ

/-- The identification of the lines over a class is a gauge lift. -/
theorem exists_isGaugeLift_gaugeLiftMap {A' A : flatStar D P}
    (h : StarModuli.mk D P A' = StarModuli.mk D P A) :
    ∃ φ, P.IsPullback φ A.1 A'.1 ∧ IsGaugeLift D P φ (gaugeLiftMap A' A) := by
  obtain ⟨φ, hφ⟩ := StarModuli.exists_gauge h.symm
  obtain ⟨Ψ, hΨ, -⟩ := exists_isGaugeLift D hφ
  exact ⟨φ, hφ, (gaugeLiftMap_eq hφ hΨ).symm ▸ hΨ⟩

/-- The identification of the lines over a class is an isometry. -/
theorem isIsometry_gaugeLiftMap {A' A : flatStar D P}
    (h : StarModuli.mk D P A' = StarModuli.mk D P A) : IsIsometry D (gaugeLiftMap A' A) := by
  obtain ⟨φ, hφ⟩ := StarModuli.exists_gauge h.symm
  obtain ⟨Ψ, hΨ, -, hiso⟩ := exists_isGaugeLift D hφ
  rw [gaugeLiftMap_eq hφ hΨ]
  exact hiso

/-- The identification of a line with itself is the identity. -/
theorem gaugeLiftMap_self (A : flatStar D P) : gaugeLiftMap A A = LinearMap.id :=
  gaugeLiftMap_eq (IsPullback.refl A.1) (A.2.2.2 _ (IsPullback.refl A.1))

/-- The identifications of the lines over one class compose. -/
theorem gaugeLiftMap_comp {A'' A' A : flatStar D P}
    (h : StarModuli.mk D P A'' = StarModuli.mk D P A')
    (h' : StarModuli.mk D P A' = StarModuli.mk D P A) :
    gaugeLiftMap A'' A = (gaugeLiftMap A' A).comp (gaugeLiftMap A'' A') := by
  obtain ⟨ψ, hψ, hΨ⟩ := exists_isGaugeLift_gaugeLiftMap h
  obtain ⟨φ, hφ, hΦ⟩ := exists_isGaugeLift_gaugeLiftMap h'
  have hχ : P.IsPullback (gaugeTrans φ ψ) A.1 A''.1 := IsPullback.trans (fun _ => rfl) hψ hφ
  obtain ⟨X, hX, -⟩ := exists_isGaugeLift D hχ
  rw [gaugeLiftMap_eq hχ hX]
  exact hΨ.comp (fun _ => rfl) hψ hφ hΦ hX

end ChernSimons
