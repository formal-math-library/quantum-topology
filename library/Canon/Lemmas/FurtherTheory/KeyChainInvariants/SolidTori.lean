/-
The solid tori of a surgery as positive tubes for the opposite orientation.
-/
import Canon.Lemmas.FurtherTheory.KeyChainInvariants.Positive
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Manifold3.OrientedSurgery

/-!
# The solid tori of a surgery

A surgery puts solid tori `ℝ × ℂ → M` around the new circles.  With the direction of the circle
reversed they are open embeddings of `ℂ × S¹` that are positive for the opposite orientation
of the surgered manifold.

## Main definitions and results

* `FurtherTheory.KeyChainInvariants.SolidTori`: the pieces of a surgery.
* `FurtherTheory.KeyChainInvariants.exists_solidTori`: every surgery has them.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.KeyChainInvariants

open Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {L : Knot.Link (𝓡 3) Y n}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The pieces of a surgery with coefficients `P a / Q a`: the complement of the link and the new
solid tori, with the direction of the cores reversed. -/
structure SolidTori (T : Knot.Tube L) (P Q : Fin n → ℤ) (oM : Manifold.Orientation (𝓡 3) M) where
  /-- The embedding of the complement of the link. -/
  map : L.complement → M
  /-- The new solid tori. -/
  torus : Fin n → ℂ × Circle → M
  /-- The turns of the new parallel around the old component. -/
  r : Fin n → ℤ
  /-- The turns of the new parallel along the old component. -/
  s : Fin n → ℤ
  isOpenEmbedding_map : IsOpenEmbedding map
  isOpenEmbedding_torus : ∀ a, IsOpenEmbedding (torus a)
  isPositiveAt : ∀ a, IsPositiveAt (-oM) (torus a) (0, 1)
  det : ∀ a, s a * P a - Q a * r a = 1
  torus_exp : ∀ a (t u θ : ℝ), torus a (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I), Circle.exp t) =
    map (SurgeryData.gluePoint T a (P a) (Q a) (r a) (s a) (-t) u θ)
  eq_of_core : ∀ a w a' w', torus a (0, w) = torus a' (0, w') → a = a'
  core_notMem : ∀ a w, torus a (0, w) ∉ range map
  mem_or_core : ∀ x, x ∈ range map ∨ ∃ a w, x = torus a (0, w)
  map_mem : ∀ a (y : L.complement) x, (y : Y) = T a x → map y ∈ range (torus a)

/-- **Every surgery has its solid tori.** -/
theorem exists_solidTori {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube L} {P Q : Fin n → ℤ}
    {oM : Manifold.Orientation (𝓡 3) M} (hM : IsOrientedDehnSurgery oY T P Q oM) :
    Nonempty (SolidTori T P Q oM) := by
  obtain ⟨hT2, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hM
  have hbh := fun a x => SurgeryData.bijective_mfderiv_of_preservesAt (hho a x)
  obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  let g : Fin n → ℂ × Circle → M := fun a x => T' a (Complex.arg ((x.2⁻¹ : Circle) : ℂ), x.1)
  have hgh : ∀ a (t : ℝ) (w : ℂ), g a (w, Circle.exp t) = h a (-t, w) := fun a t w => by
    simp only [g, ← Circle.exp_neg]
    rw [T'.apply_arg_exp a (-t) w, hT']
  have hcore : ∀ a w, g a (0, w) = h a (-Complex.arg (w : ℂ), 0) := fun a w => by
    rw [← hgh, Circle.exp_arg]
  refine ⟨⟨e, g, r, s, he, fun a => ?_, fun a => ?_, hdet, fun a t u θ => ?_,
    fun a w a' w' hw => ?_, fun a w => ?_, fun x => ?_, fun a y x hy => ?_⟩⟩
  · refine isOpenEmbedding_of_injective ?_ ?_
    · have h1 := (T'.continuous_apply_int_mul_arg a 1).comp
        (continuous_snd.inv.prodMk continuous_fst : Continuous fun x : ℂ × Circle => (x.2⁻¹, x.1))
      simpa [g, Function.comp_def] using h1
    · rintro ⟨w, z⟩ ⟨w', z'⟩ hz
      obtain ⟨-, hw, m, hm⟩ := T'.injective hz
      refine Prod.ext hw (inv_injective ?_)
      rw [← Circle.exp_arg z⁻¹, ← Circle.exp_arg z'⁻¹]
      exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · refine isPositiveAt_neg_iff_inv.2 ?_
    rw [show invTorus (0, 1) = (0, 1) by simp [invTorus]]
    refine isPositiveAt_of_preservesAt (h := h a) (hhs a).continuous (hho a _)
      ((hhs a).mdifferentiable (by simp) _) fun t w => ?_
    simp only [Function.comp_apply, invTorus, ← Circle.exp_neg, hgh, neg_neg]
  · rw [hgh, SurgeryData.apply_exp hglue]
  · rw [hcore, hcore, ← hT', ← hT'] at hw
    exact (T'.injective hw).1
  · rw [hcore]
    exact SurgeryData.core_notMem_range he.isInducing (fun i => (hhs i).continuous) hglue a _
  · rcases eq_univ_iff_forall.1 hcov x with hx | hx
    · exact Or.inl hx
    obtain ⟨a, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
    rcases eq_or_ne w 0 with rfl | hw
    · exact Or.inr ⟨a, Circle.exp (-t), by rw [hgh, neg_neg]⟩
    · exact Or.inl (SurgeryData.apply_mem_range hglue a t hw)
  · obtain ⟨⟨t, w⟩, hx, -⟩ := SurgeryData.exists_apply_eq hdet hglue a y (t₁ := x.1) (w₁ := x.2) hy
    exact ⟨(w, Circle.exp (-t)), by rw [hx, hgh, neg_neg]⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The points of a new solid torus at distance one from the core, as points of the complement of
the link. -/
theorem SolidTori.exists_torus_eq {T : Knot.Tube L} {P Q : Fin n → ℤ}
    {oM : Manifold.Orientation (𝓡 3) M} (D : SolidTori T P Q oM) (a : Fin n) (θ t : ℝ) :
    ∃ y : L.complement, D.torus a (Circle.exp θ, Circle.exp t) = D.map y ∧
      (y : Y) = T a (Q a * θ - D.s a * t, Circle.exp (P a * θ - D.r a * t)) := by
  refine ⟨_, ?_, (SurgeryData.coe_gluePoint T a (P a) (Q a) (D.r a) (D.s a) (-t) 0 θ).trans ?_⟩
  · rw [← D.torus_exp, Circle.coe_exp, Complex.ofReal_zero, zero_add]
  · rw [Circle.coe_exp, Complex.ofReal_zero, zero_add]
    simp only [mul_neg, ← sub_eq_add_neg]

end FurtherTheory.KeyChainInvariants
