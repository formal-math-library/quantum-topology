/-
The local model at a Nahm pole whose triple commutes with nothing but zero.
-/
import Canon.Lemmas.Gauge.NahmPole.Frobenius
import Canon.Lemmas.FurtherTheorems.NahmPole.SpinHalf

/-!
# The pole of a quasiregular triple

A triple of `su(2)` in the Lie algebra of a closed group of unitary matrices satisfies the
hypotheses of the local model at a Nahm pole as soon as no element but zero commutes with it:
neither simplicity of the group nor principality of the triple is needed.

## Main results

* `FurtherTheorems.NahmPole.exists_poleModel`: the Lie algebra with the pole of such a triple.
-/

open Matrix NahmPole
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.NahmPole

/-- **The model of a quasiregular triple.**  The Lie algebra of a closed group of unitary matrices,
with the inner product of the Frobenius norm and the operators of a triple that commutes with
nothing but zero, satisfies the hypotheses of the local model. -/
theorem exists_poleModel {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
    (hcl : IsClosed (G : Set (Matrix n n ℂ))) (hu : ∀ g ∈ G, g ∈ unitaryGroup n ℂ)
    {t : Fin 3 → Matrix n n ℂ} (ht : ∀ a, t a ∈ Gauge.lieAlgebra G)
    (hrel : t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
      t 2 * t 0 - t 0 * t 2 = t 1)
    (h0 : ∀ X ∈ Gauge.lieAlgebra G, (∀ a, t a * X = X * t a) → X = 0) :
    let _ := Gauge.frobeniusInner n
    let L := Submodule.span ℝ (Gauge.lieAlgebra G)
    (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) ∧
      ∃ (proj : Matrix n n ℂ →ₗ[ℝ] L) (cl : Fin 3 → L →ₗ[ℝ] L),
        (∀ X, proj (L.subtype X) = X) ∧
        (∀ a X, L.subtype (cl a X) = t a * L.subtype X - L.subtype X * t a) ∧
        (∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) ∧ IsTriple cl ∧
        ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫ := by
  let _ := Gauge.frobeniusInner n
  set L := Submodule.span ℝ (Gauge.lieAlgebra G)
  obtain ⟨proj, hproj⟩ := L.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hmem : ∀ X : L, (X : Matrix n n ℂ) ∈ Gauge.lieAlgebra G := fun X =>
    (Gauge.mem_span_lieAlgebra_iff hcl).1 X.2
  let β : L →ₗ[ℝ] L →ₗ[ℝ] L := LinearMap.mk₂ ℝ (fun X => Gauge.lieAd hcl X)
    (fun X X' Y => Subtype.ext <| by simp [add_mul, mul_add]; abel)
    (fun r X Y => Subtype.ext <| by simp [smul_sub]) (fun X => map_add _) fun r X => map_smul _ r
  have hskew : ∀ X P Q : L, ⟪β X P, Q⟫ = -⟪P, β X Q⟫ := fun X P Q =>
    Gauge.re_trace_commutator (Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hu (hmem X))
  have htr := Gauge.isTriple_lieAd hcl ht hrel
  refine ⟨fun X hX Y hY => Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hcl
      (hmem ⟨X, hX⟩) (hmem ⟨Y, hY⟩)),
    proj, fun a => β ⟨t a, Submodule.subset_span (ht a)⟩, fun X => LinearMap.congr_fun hproj X,
    fun a X => rfl, fun a => hskew _, htr,
    two_mul_le_casimir_of_centralizer hskew (fun X Y => Subtype.ext (neg_sub _ _).symm)
      (fun X Y Z => Subtype.ext ?_) htr fun X hX =>
        Subtype.ext (h0 X (hmem X) fun a => sub_eq_zero.1 (congrArg Subtype.val (hX a)))⟩
  show (X : Matrix n n ℂ) * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X =
    ((X * Y - Y * X) * Z - Z * (X * Y - Y * X)) + (Y * (X * Z - Z * X) - (X * Z - Z * X) * Y)
  noncomm_ring

end FurtherTheorems.NahmPole
