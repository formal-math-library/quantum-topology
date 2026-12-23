/-
The inverse of a crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Marked

/-!
# Inverse crossings

If `Y'` arises from `Y` by cutting along two copies of `S` and gluing crosswise, then `Y` arises in
the same way from `Y'`.

## Main results

* `FurtherProofs.Orbifold.Join.IsCrossing.symm`
* `FurtherProofs.Orbifold.Join.IsFrameCrossing.symm`
* `FurtherProofs.Orbifold.Join.IsMarkedCrossing.symm`
-/

open scoped Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*} [TopologicalSpace S]
  [OrbifoldSpace I' S] {n : ℕ} {TS : MetricFrame I' S n} {T : MetricFrame I Y (n + 1)}
  {T' : MetricFrame I Y' (n + 1)} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'}

/-- The inverse map takes points off the middles to points off the middles. -/
private theorem ne_symm_apply
    (h : ∀ (b : Bool) (x : ℝ) (s : S), x ≤ 0 → Ψ (u b (x, s)) = v b (x, s)) {y : Y'}
    (hy : ∀ b s, v b (0, s) ≠ y) (b : Bool) (s : S) : u b (0, s) ≠ Ψ.symm y := fun h1 =>
  hy b s ((h b 0 s le_rfl).symm.trans (Ψ.eq_symm_apply.1 h1))

/-- The local inverse of a bijection. -/
private theorem eventuallyEq_symm {j : OpenPartialHomeomorph Y Y'} {y : Y'}
    (hj : Ψ.symm y ∈ j.source) (h : j =ᶠ[𝓝 (Ψ.symm y)] Ψ) :
    y ∈ j.symm.source ∧ j.symm =ᶠ[𝓝 y] Ψ.symm := by
  have h1 : j (Ψ.symm y) = y := h.eq_of_nhds.trans (Ψ.apply_symm_apply y)
  have h2 : y ∈ j.target := h1 ▸ j.map_source hj
  have h3 : j.symm y = Ψ.symm y := h1 ▸ (j.left_inv hj).trans (by rw [h1])
  refine ⟨h2, ?_⟩
  filter_upwards [j.open_target.mem_nhds h2, (j.symm.continuousAt h2).eventually (h3 ▸ h)]
    with z hz hz'
  exact (Ψ.symm_apply_eq.2 ((j.right_inv hz).symm.trans hz')).symm

theorem IsFrameCrossing.symm (h : IsFrameCrossing TS T T' u v Ψ) :
    IsFrameCrossing TS T' T v u Ψ.symm where
  isPair := h.isPair'
  isPair' := h.isPair
  apply_of_nonpos b x s hx := Ψ.symm_apply_eq.2 (h.apply_of_nonpos b x s hx).symm
  apply_of_pos b x s hx := Ψ.symm_apply_eq.2 (by rw [h.apply_of_pos _ x s hx, Bool.not_not])
  isPositive := h.isPositive'
  isPositive' := h.isPositive
  exists_isPositive y hy := by
    obtain ⟨j, hj, h1, h2⟩ := h.exists_isPositive _ (ne_symm_apply h.apply_of_nonpos hy)
    exact ⟨j.symm, (eventuallyEq_symm hj h1).1, (eventuallyEq_symm hj h1).2, h2.symm⟩

theorem IsCrossing.symm (h : IsCrossing G F F' u v Ψ) : IsCrossing G F' F v u Ψ.symm where
  isPair := h.isPair'
  isPair' := h.isPair
  apply_of_nonpos b x s hx := Ψ.symm_apply_eq.2 (h.apply_of_nonpos b x s hx).symm
  apply_of_pos b x s hx := Ψ.symm_apply_eq.2 (by rw [h.apply_of_pos _ x s hx, Bool.not_not])
  agreesAlong := h.agreesAlong'
  agreesAlong' := h.agreesAlong
  agreesAt y hy := by
    obtain ⟨j, hj, h1, h2⟩ := h.agreesAt _ (ne_symm_apply h.apply_of_nonpos hy)
    exact ⟨j.symm, (eventuallyEq_symm hj h1).1, (eventuallyEq_symm hj h1).2, h2.symm⟩

theorem IsMarkedCrossing.symm {P : Set S} {V w : Set Y} {κ κ' : Type*} {O : κ → Set Y}
    {p : κ → Y → ℍ[ℝ]} {O' : κ' → Set Y'} {p' : κ' → Y' → ℍ[ℝ]}
    (h : IsMarkedCrossing G F F' u v Ψ P V w O p O' p') :
    IsMarkedCrossing G F' F v u Ψ.symm P (Ψ '' V) (Ψ '' w) O' p' O p where
  toIsCrossing := h.toIsCrossing.symm
  isUnitLift := h.isUnitLift'
  isUnitLift' := (Ψ.symm_image_image V).symm ▸ h.isUnitLift
  isOddAt := forall_mem_image.2 h.isOddAt'
  isOddAt' := forall_mem_image.2 fun y hy => (Ψ.symm_apply_apply y).symm ▸ h.isOddAt y hy
  continuousOn_collar := h.continuousOn_collar'
  continuousOn_collar' := h.continuousOn_collar
  continuousOn_ratio k l := by
    refine (((h.continuousOn_ratio l k).comp (f := Ψ.symm) (fun y hy =>
      (h.toIsCrossing.symm.agreesAt y hy.1).continuousAt.continuousWithinAt) fun y hy =>
        ⟨ne_symm_apply h.apply_of_nonpos hy.1, hy.2.2, (Ψ.apply_symm_apply y).symm ▸ hy.2.1⟩).inv₀
      fun y _ => ?_).congr fun y _ => by simp
    rw [← norm_ne_zero_iff]
    simp [(h.isUnitLift.isUnitFrame l).1, (h.isUnitLift'.isUnitFrame k).1]

end FurtherProofs.Orbifold.Join
