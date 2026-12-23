/-
Gauge equivalence of connections over global quotients.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Green
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push

/-!
# Gauge equivalence over global quotients

A gauge transformation over a connected manifold which keeps an irreducible connection is `1` or
`-1`.  So a gauge transformation between connections over a quotient by finitely many moves is
carried by each move to itself or to its negative, and if it is carried to itself by all moves, then
it is a gauge transformation over the quotient.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsIrreducible.eq_one_or_eq_neg_one`: the gauge
  transformations which keep an irreducible connection.
* `FurtherProofs.Orbifold.QuaternionBundle.isGaugeEquivalent_of_onCover`: gauge equivalence over
  quotients.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

/-- **Gauge transformations which keep an irreducible connection** over a connected manifold are
`1` and `-1`. -/
theorem IsIrreducible.eq_one_or_eq_neg_one (hi : F.IsIrreducible A) (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) (h : F.gaugeTransform u A = A) : u = 1 ∨ u = -1 := by
  have h1 : F.IsSmooth fun x => star (u x) := isSmooth_star hu.1
  -- the imaginary part is parallel
  have h2 : (fun x => u x - star (u x)) = 0 := by
    refine hi _ (hu.1.sub h1) (fun x => by simp) (funext fun x => PiLp.ext fun i => ?_)
    have h2 : F.deriv i (fun x => u x - star (u x)) x = F.deriv i u x - star (F.deriv i u x) := by
      rw [MetricBundle.deriv_sub (hu.1.isDiffAt x) (h1.isDiffAt x), deriv_star (hu.1.isDiffAt x)]
    have h3 : F.deriv i u x = u x * A x i - A x i * u x := by
      have h3 := congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => u x * a i) (congrFun h x)
      simp only [gaugeTransform_apply, mul_add, mul_assoc,
        mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x)] at h3
      exact eq_sub_of_add_eq' h3
    rw [covForm_apply, h2, h3, Ring.lie_def, star_sub, star_mul, star_mul,
      Quaternion.star_eq_neg.2 (hA.2 x i)]
    change _ = 0
    noncomm_ring
  have h3 (x : M) : u x = 1 ∨ u x = -1 := by
    refine mul_self_eq_one_iff.1 ?_
    have h3 : u x * star (u x) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.2, one_mul,
        Quaternion.coe_one]
    rwa [← sub_eq_zero.1 (congrFun h2 x)] at h3
  -- the real part is continuous
  have h4 : Continuous fun x => (innerₗ ℍ[ℝ]) 1 (u x) :=
    (MetricBundle.isSmooth_trivial.1 (F.isParallel_re.isSmooth hu.1)).continuous
  by_contra! h5
  obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro (Function.ne_iff.1 h5.1) (Function.ne_iff.1 h5.2)
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge h4 (c := 0)
    ⟨x, by simp [(h3 x).resolve_left hx]⟩ ⟨y, by simp [(h3 y).resolve_right hy]⟩
  rcases h3 z with h6 | h6 <;> simp [h6] at hz

end InstantonKnot.QuaternionBundle

namespace Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {s : Finset (Move I X)} {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : Cover I X → ℍ[ℝ]}

/-- **Gauge equivalence over quotients.**  Connections over a quotient are gauge equivalent if they
are so over the manifold, `A` is irreducible there, and the moves do not change the sign of the
gauge transformation. -/
theorem isGaugeEquivalent_of_onCover [PreconnectedSpace (Cover I X)]
    (hs : IsUniformized (univ : Set (Cover I X)) s) (hA : F.IsConnection A)
    (hi : F.onCover.IsIrreducible (A ∘ proj)) (hu : u ∈ F.onCover.gaugeGroup)
    (h : F.onCover.gaugeTransform u (A ∘ proj) = B ∘ proj)
    (h' : ∀ m ∈ s, ∃ y ∈ regular, u (move m y) ≠ -u y) : F.IsGaugeEquivalent A B := by
  have hA' := isConnection_comp_proj_iff.2 hA
  have h0 := InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup hu
  -- the moves keep the gauge transformation
  have h1 {m : Move I X} (hm : m ∈ s) {y : Cover I X} (hy : y ∈ regular) : u (move m y) = u y := by
    have h2 {y : Cover I X} (hy : y ∈ regular) : IsMatched m y :=
      ⟨hs.subset_source hm (mem_univ y), .inl hy⟩
    set w := F.along m u
    have hwu {y : Cover I X} (hy : y ∈ regular) : w y = u (move m y) := F.along_eq (h2 hy)
    have hw : w ∈ F.onCover.gaugeGroup := by
      refine ⟨InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => F.isSmoothAt_along
        (hu.1.isSmoothAt _) (hs.subset_source hm (mem_univ y)), fun y => ?_⟩
      simp only [w, MetricBundle.along, LinearIsometryEquiv.norm_map, hu.2]
    have h3 : F.onCover.gaugeTransform w (A ∘ proj) = F.onCover.gaugeTransform u (A ∘ proj) := by
      refine (hA'.gaugeTransform hw).1.eq_of_dense (hA'.gaugeTransform hu).1 dense_regular
        fun y hy => ?_
      have h4 := congrFun h (move m y)
      rw [Function.comp_apply, proj_move m (h2 hy).1, ← Function.comp_apply (f := B), ← h] at h4
      rw [← h4]
      ext i : 1
      have h5 : F.onCover.deriv i w y = F.onCover.deriv i u (move m y) :=
        F.deriv_along (h2 hy) (hu.1.isDiffAt _) i
      rw [InstantonKnot.QuaternionBundle.gaugeTransform_apply,
        InstantonKnot.QuaternionBundle.gaugeTransform_apply, h5, Function.comp_apply,
        Function.comp_apply, proj_move m (h2 hy).1, hwu hy]
    have hu' := InstantonKnot.QuaternionBundle.inv_mem_gaugeGroup hu
    have h4 : (u * fun y => (u y)⁻¹) = 1 := funext fun y => mul_inv_cancel₀ (h0 y)
    have h5 : F.onCover.gaugeTransform (w * fun y => (u y)⁻¹) (A ∘ proj) = A ∘ proj := by
      rw [InstantonKnot.QuaternionBundle.gaugeTransform_mul hw hu', h3,
        ← InstantonKnot.QuaternionBundle.gaugeTransform_mul hu hu', h4,
        InstantonKnot.QuaternionBundle.gaugeTransform_one]
    rcases hi.eq_one_or_eq_neg_one hA' (mul_mem hw hu') h5 with h6 | h6
    · rw [← hwu hy, ← one_mul (u y)]
      exact (mul_inv_eq_iff_eq_mul₀ (h0 y)).1 (congrFun h6 y)
    · obtain ⟨z, hz, h7⟩ := h' m hm
      rw [← hwu hz, ← neg_one_mul] at h7
      exact (h7 ((mul_inv_eq_iff_eq_mul₀ (h0 z)).1 (congrFun h6 z))).elim
  obtain ⟨v, hv, rfl⟩ := MetricBundle.exists_isSmooth_of_dense (F := F.toMetricBundle)
    dense_regular hu.1 fun y hy z hz => by
      obtain ⟨m, hm, rfl⟩ := hs.surjOn (mem_univ y) ⟨mem_univ z, hz.symm⟩
      exact (h1 hm hy).symm
  have h2 := (isOpenQuotientMap_proj I X).surjective
  exact ⟨v, ⟨hv, h2.forall.2 hu.2⟩,
    h2.injective_comp_right ((gaugeTransform_comp_proj hv A).trans h)⟩

end Orbifold.QuaternionBundle

end FurtherProofs
