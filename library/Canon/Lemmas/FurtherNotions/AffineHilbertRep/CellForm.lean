/-
The invariant forms on the cell modules of the affine Temperley-Lieb category.
-/
import Canon.Lemmas.FurtherTheory.CellModuleDimension
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.ShadedFactor

/-!
# Invariant forms on cell modules

For a scalar `z` of modulus one the cell modules `W_{t,z}`, `t ≥ 1`, carry an invariant form with
value `1` at the generator. The reflection of a diagram `E` from `t` to `n` points takes a vector of
`W_{t,z}(n)` to a multiple of the generator, whose coefficient is the conjugate of the pairing of
the vector with the class of `E`.

## Main results

* `FurtherNotions.CellForm.span_value_shaded`: the classes of the shaded diagrams span the cell modules.
* `FurtherNotions.CellForm.exists_cellForm`: the invariant form.
-/

open AnnularTL AnnularTL.CellModule

namespace FurtherNotions.CellForm

variable {t n p : ℕ} {z : ℂˣ}

/-- The curves of a diagram pair off its points, so that there is an even number of them. -/
theorem even_add_of_diagram (D : Diagram n p) : Even (n + p) := by
  have hw := Winding.isPartial_wind D
  have h : ∑ _x : Fin n ⊕ Fin p, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => (Winding.wind D x).1) (fun _ _ => by decide)
      (fun x _ _ h => (hw.fixed x).1 h) (fun _ _ => Finset.mem_univ _)
      (fun x _ => congrArg Prod.fst (hw.symm x))
  simpa [ZMod.natCast_eq_zero_iff_even, ← Nat.cast_add] using h

/-- A diagram from `[k]` that joins all inner points to the outer circle is shaded after a turn of
the inner circle. -/
theorem exists_isShaded_shiftInner {k : ℕ+} {y : ShadedObj}
    (D : Diagram (ShadedObj.marked k).size y.size)
    (h : D.throughCount = (ShadedObj.marked k).size) :
    ∃ c : ℤ, (D.shiftInner c).IsShaded (.marked k) y := by
  have hall := (Diagram.throughCount_eq_iff D).1 h
  let o : Point (ShadedObj.marked k).size := (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩)
  obtain ⟨b, hb⟩ := Sum.isRight_iff.1 (hall o)
  have hn : (ShadedObj.marked k).size ≠ 0 := (Nat.mul_pos Nat.two_pos k.pos).ne'
  have hy : y.size ≠ 0 := (Fin.pos b.2).ne'
  have hpar : ∀ {a b}, D.arc (Sum.inl a) = Sum.inr b →
      Winding.crossParity (Winding.wind D) = (a.pos : ZMod 2) + b.pos := fun {a b} hab => by
    rw [Diagram.crossParity_of_uncut D a.pos b.pos fun v => Diagram.rightOfCut_arc_of_through D hab,
      if_neg hn, if_neg hy]
  have hturn : ((D.shiftInner b.pos).arc (Sum.inl (o.shift (-b.pos)))) = Sum.inr b := by
    rw [Diagram.shiftInner_arc_inl_eq_inr, Point.shift_shift, neg_add_cancel, Point.shift_zero, hb]
  refine ⟨b.pos, fun a b' hab => ?_, fun hl => absurd (hl _) (by rw [hturn]; nofun)⟩
  have h1 := (hpar (Diagram.shiftInner_arc_inl_eq_inr.1 hab)).symm.trans (hpar hb)
  rw [Point.pos_shift, show o.pos = 0 by simp [o, Point.pos]] at h1
  cases y with
  | empty s => exact absurd rfl hy
  | marked m =>
    have h2 : ((a.pos + b'.pos : ℤ) : ZMod 2) = 0 := by
      push_cast at h1 ⊢
      linear_combination h1
    rw [ZMod.intCast_eq_zero_iff_even, Int.even_iff] at h2
    show decide (a.pos % 2 ≠ 0) = decide (b'.pos % 2 ≠ 0)
    exact decide_eq_decide.2 (by omega)

/-- Turning the inner circle by `c` points multiplies by `z ^ c`. -/
theorem value_shiftInner_zpow (ht : 0 < t) (D : Diagram t n) (c : ℤ) :
    value z (D.shiftInner c) = ((z ^ c : ℂˣ) : ℂ) • value z D := by
  by_cases h : D.throughCount = t
  · have hl := D.loops_eq_zero (0, ⟨0, ht⟩) ((Diagram.throughCount_eq_iff D).1 h _)
    exact (value_coe ⟨D.shiftInner c, (throughCount_shiftInner_iff c D).2 h, hl⟩).trans
      ((FurtherTheory.CellDimension.classOf_eq_zpow_smul z (D := ⟨D, h, hl⟩)
        (fun h => absurd h ht.ne') rfl).trans (congrArg _ (value_coe ⟨D, h, hl⟩).symm))
  · rw [value, dif_neg fun h' => h ((throughCount_shiftInner_iff c D).1 h'), value, dif_neg h,
      smul_zero]

/-- The classes of the diagrams span the cell module. -/
theorem span_value (z : ℂˣ) (t n : ℕ) :
    Submodule.span ℂ (Set.range fun D : CellDiagram t n => value z D.diagram) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ (hf trivial) (hg trivial)
  | single D r =>
    have h : classOf z D ∈ Set.range fun D : CellDiagram t n => value z D.diagram :=
      ⟨D, value_coe D⟩
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span h)

/-- The classes of the shaded diagrams span the cell modules. -/
theorem span_value_shaded (z : ℂˣ) (k : ℕ+) (y : ShadedObj) :
    Submodule.span ℂ (Set.range fun D : ShadedDiagram (.marked k) y => value z D.1) = ⊤ := by
  rw [eq_top_iff, ← span_value, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  obtain ⟨c, hc⟩ := exists_isShaded_shiftInner (k := k) D.diagram D.throughCount_eq
  have h := value_shiftInner_zpow (z := z) (Nat.mul_pos Nat.two_pos k.pos) D.diagram c
  rw [← inv_smul_eq_iff₀ (Units.ne_zero _)] at h
  exact Set.mem_of_eq_of_mem h.symm
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hc⟩, rfl⟩))

/-- With as many curves as points the cell module is spanned by the radial diagram. -/
theorem span_value_id (z : ℂˣ) (ht : 0 < t) : ℂ ∙ value z (Diagram.id t) = ⊤ := by
  rw [eq_top_iff, ← span_value, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  obtain ⟨c, hc⟩ := D.diagram.exists_eq_rotation ht D.throughCount_eq
  show value z D.diagram ∈ _
  rw [hc, Diagram.rotation, value_shiftInner_zpow ht]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The coefficient of the radial diagram. -/
theorem exists_coefficient (z : ℂˣ) (ht : 0 < t) :
    ∃ e : CellModule t z t →ₗ[ℂ] ℂ, e (value z (Diagram.id t)) = 1 := by
  have h : value z (Diagram.id t) ≠ 0 := fun h => by
    have h1 : Module.finrank ℂ (CellModule t z t) = 1 :=
      (FurtherTheory.finrank_cellModule z t 0).trans (Nat.choose_zero_right _)
    rw [← finrank_top, ← span_value_id z ht, h, Submodule.span_zero_singleton, finrank_bot] at h1
    exact Nat.zero_ne_one h1
  obtain ⟨e, he⟩ := (LinearMap.toSpanSingleton ℂ _ _).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton ℂ h)
  exact ⟨e, by simpa using congr($he 1)⟩

/-- The reflection of a rotation turns the other way. -/
theorem adjoint_rotation (t : ℕ) (c : ℤ) :
    (Diagram.rotation t c).adjoint = Diagram.rotation t (-c) :=
  Diagram.ext (funext fun x => by
    rcases x with x | x <;>
      simp [Diagram.adjoint, Diagram.rotation_arc_inl, Diagram.rotation_arc_inr]) rfl

/-- A rotation acts on the cell module with as many curves as points by a power of `z`. -/
theorem act_rotation (δ : ℂ) (ht : 0 < t) (c : ℤ) (u : CellModule t z t) :
    act δ z (Diagram.rotation t c) u = ((z ^ c : ℂˣ) : ℂ) • u := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1
    ((span_value_id z ht).ge (Submodule.mem_top (x := u)))
  rw [map_smul, act_value, Diagram.circles_id_right, pow_zero, one_smul, Diagram.comp_id,
    Diagram.rotation, value_shiftInner_zpow ht, smul_comm]

/-- The reflection of a diagram that does not join all inner points to the outer circle acts as zero
on the cell module. -/
theorem act_adjoint_eq_zero (δ : ℂ) (ht : 0 < t) {E : Diagram t n} (h : E.throughCount ≠ t)
    (v : CellModule t z n) : act δ z E.adjoint v = 0 := by
  refine congr($(hom_ext (f := act δ z E.adjoint) (g := 0) fun D => ?_) v)
  rw [act_classOf, value, dif_neg fun h' => h ?_, smul_zero, LinearMap.zero_apply]
  obtain ⟨c, hc⟩ := Diagram.exists_eq_rotation _ ht h'
  refine throughCount_of_comp D.diagram.adjoint E ?_
  rw [← Diagram.adjoint_adjoint E, ← Diagram.adjoint_comp, hc, adjoint_rotation]
  exact (throughCount_shiftInner_iff _ _).2 (by simp [Diagram.throughCount, Diagram.id])

/-- **The invariant form of a cell module** at a scalar of modulus one, for a linear form `e` on the
multiples of the generator: the pairing with the class of `E` is the conjugate of the value of `e`
after the reflection of `E`. -/
theorem exists_cellForm (δ : ℝ) (ht : 0 < t) (hz : ‖(z : ℂ)‖ = 1) (e : CellModule t z t →ₗ[ℂ] ℂ) :
    ∃ B : ∀ n, CellModule t z n →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ,
      (∀ (n p : ℕ) (a : Diagram n p) (v : CellModule t z n) (w : CellModule t z p),
        B p (act δ z a v) w = B n v (act δ z a.adjoint w)) ∧
      ∀ (n : ℕ) (v : CellModule t z n) (E : Diagram t n),
        B n v (value z E) = starRingEnd ℂ (e (act δ z E.adjoint v)) := by
  let g : ∀ {n}, Diagram t n → CellModule t z n →ₗ⋆[ℂ] ℂ := fun E =>
    (starRingEnd ℂ).toSemilinearMap.comp (e ∘ₗ act (δ : ℂ) z E.adjoint)
  have hg : ∀ n, cellRelations t z n ≤ LinearMap.ker
      (Finsupp.linearCombination ℂ fun E : CellDiagram t n => g E.diagram) := fun n => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨-, D, D', hD, rfl⟩
    have h1 : ∀ v, act (δ : ℂ) z D'.diagram.adjoint v =
        ((z ^ (-1 : ℤ) : ℂˣ) : ℂ) • act (δ : ℂ) z D.diagram.adjoint v := fun v => by
      have h := congr($(act_comp (t := t) (z := z) (δ : ℂ) (Diagram.rotation t (-1))
        D.diagram.adjoint) v)
      rw [← adjoint_rotation, Diagram.circles_adjoint, (Diagram.comp_rotation _ _).2, pow_zero,
        one_smul, ← Diagram.adjoint_comp, ← hD, LinearMap.comp_apply, adjoint_rotation,
        act_rotation _ ht] at h
      exact h.symm
    have h2 : (starRingEnd ℂ (z : ℂ))⁻¹ = z := by rw [← Complex.inv_eq_conj hz, inv_inv]
    refine LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_)
    simp [g, h1, h2]
  let G : ∀ n, CellModule t z n →ₗ[ℂ] CellModule t z n →ₗ⋆[ℂ] ℂ := fun n =>
    (cellRelations t z n).liftQ _ (hg n)
  have hG' : ∀ {n} (E : CellDiagram t n), G n (classOf z E) = g E.diagram := fun E => by
    simp [G, classOf]
  have hG : ∀ {n} (E : Diagram t n) v,
      G n (value z E) v = starRingEnd ℂ (e (act δ z E.adjoint v)) := fun {n} E v => by
    by_cases h : E.throughCount = t
    · have hl := E.loops_eq_zero (0, ⟨0, ht⟩) ((Diagram.throughCount_eq_iff E).1 h _)
      rw [show value z E = classOf z ⟨E, h, hl⟩ from value_coe ⟨E, h, hl⟩, hG']
      rfl
    · rw [value, dif_neg h, act_adjoint_eq_zero δ ht h, map_zero, map_zero, map_zero,
        LinearMap.zero_apply]
  refine ⟨fun n => (G n).flip, fun n p a v w => ?_, fun n v E => hG E v⟩
  refine congr($(hom_ext (f := (G p).flip (act δ z a v))
    (g := (G n).flip v ∘ₗ act δ z a.adjoint) fun E => ?_) w)
  show G p (classOf z E) (act δ z a v) = G n (act δ z a.adjoint (classOf z E)) v
  rw [hG', act_classOf, map_smul, LinearMap.smul_apply, hG]
  show starRingEnd ℂ (e (act δ z E.diagram.adjoint (act δ z a v))) = _
  have h := congr($(act_comp (t := t) (z := z) (δ : ℂ) E.diagram.adjoint a) v)
  rw [LinearMap.comp_apply] at h
  rw [h, Diagram.adjoint_comp, ← Diagram.circles_adjoint a.adjoint, Diagram.adjoint_adjoint a]
  simp

end FurtherNotions.CellForm
