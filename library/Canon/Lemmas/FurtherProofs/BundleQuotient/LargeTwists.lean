/-
Frames of sections of large twists over a local ring.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockFrames
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree

/-!
# Frames of large twists

A family of torsors over a local ring has no first cohomology in large twists, so the sections form
a free module. Its rank is given by the Riemann–Roch theorem over an algebraic closure of the
residue field.

## Main results

* `BundleQuotient.Setting.card_eq_of_isFrame`: the number of members of a frame.
* `BundleQuotient.exists_forall_isFrame`: frames over a local ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands CurveField Module TensorProduct
open AlgebraicSet (Place)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

universe u

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- The number of members of a frame of a twist without first cohomology. -/
theorem Setting.card_eq_of_isFrame (D : Setting C.toTwoChartCurve H)
    (hD : (Matrix.of D.c).det = 1) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {T : TwoChartTorsor H C.toTwoChartCurve K} (hT : Function.Surjective (T.cech D.c D.m)) {r : ℕ}
    {v : Fin r → T.P₀.rows D.c × T.P₁.rows D.c} (hv : T.IsFrame D.c D.m v) : r = D.a := by
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have := C.toTwoChartCurve.isDomain (K := K)
  let F := FractionRing (K ⊗[k] C.toTwoChartCurve.A)
  let ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F := IsScalarTower.toAlgHom K _ F
  have hψ : TwoChartCurve.IsFunctionField ψ := ⟨IsFractionRing.injective _ F, fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[k] C.toTwoChartCurve.A) z
    exact ⟨a, b, rfl⟩⟩
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ D.isComatrix
  let P : Place K F →₀ ℤ := poleDivisor (ψ (C.toTwoChartCurve.coord K))
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := K) hψ.transcendental
  obtain ⟨h₁, h₂⟩ := (T.isFrame_iff_linearIndependent hψ D.isComatrix hP₀ hP₁ D.m hv.mem).1 hv
  have h₃ := (T.surjective_cech_iff hψ D.isComatrix hP₀ hP₁ D.m).1 hT
  have h₄ := chi_twist_eq (T.isLatticeFamily_lattice hψ D.isComatrix) (D.m • P)
  rw [T.chi_lattice hψ D.isComatrix hD, T.finrank_fibre ψ D.isComatrix, chi, ← h₂,
    finrank_span_eq_card h₁, finrank_zero_of_subsingleton, Fintype.card_fin] at h₄
  have h₅ := D.degree_add_one_sub_genus hψ
  have h₆ : (r : ℤ) = D.n * D.e := by
    rw [← h₅]
    linear_combination h₄
  rw [D.a_eq_mul]
  exact_mod_cast h₆

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

/-- **Families over a local ring have frames for all large twists.** -/
theorem exists_forall_isFrame {V : BlockRepresentation k H} (hV : (Matrix.of V.c).det = 1)
    {O : Type u} [CommRing O] [IsLocalRing O] [Algebra k O]
    (T : TwoChartTorsor H C.toTwoChartCurve O) :
    ∃ m₀ : ℤ, ∀ D : Setting C.toTwoChartCurve H, D.toBlockRepresentation = V → m₀ ≤ D.m →
      Function.Surjective (T.cech D.c (D.m - 1)) ∧
        ∃ w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c, T.IsFrame D.c D.m w := by
  obtain ⟨m₀, hm₀⟩ := T.exists_surjective_cech V.isComatrix
  refine ⟨m₀ + 1, ?_⟩
  rintro D rfl hm
  have hT := hm₀ D.m (by omega)
  refine ⟨hm₀ _ (by omega), ?_⟩
  obtain ⟨_, _⟩ := T.finite_projective_sections D.isComatrix hT
  have := free_of_flat_of_isLocalRing (R := O) (P := LinearMap.ker (T.cechBase D.c D.m))
  have hb := T.isFrame_of_basis (finBasis O (LinearMap.ker (T.cechBase D.c D.m)))
  let K := AlgebraicClosure (IsLocalRing.ResidueField O)
  let f : O →ₐ[k] K := IsScalarTower.toAlgHom k O K
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom f
  rw [← D.card_eq_of_isFrame hV (h.surjective_cech D.isComatrix hT) (h.isFrame D.isComatrix hT hb)]
  exact ⟨_, hb⟩

end BundleQuotient
