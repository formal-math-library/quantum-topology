import Canon.Lemmas.FurtherProofs.BlobGluing.CollarCovers

/-!
# Sliding collars

Let `V` be a manifold `M` with a collar on a part `Y` of the boundary.  A longer collar on `Y`,
followed by a collar on the whole boundary, is part of a longer collar on the boundary of `V`; the
rest of this collar is a cylinder on the rest of the boundary of `M`.

## Main definitions

* `PLBlob.BoundaryPart.slide`, `PLBlob.BoundaryPart.slideRest`: the embeddings.

## Main results

* `PLBlob.BoundaryPart.exists_isCover_slide`
-/

open Set PLTopology

noncomputable section

namespace PLBlob.BoundaryPart

variable {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

/-- A manifold with a collar on a part of the boundary, and with a collar on the boundary of the
result, in coordinates. -/
theorem mem_collar_collar {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {q : Fin (M.ambientDim + 1 + 1) → ℝ} :
    q ∈ ((whole (p.collar (.mk hb) 0 (.inl rfl))).collar (.mk hc) 0 (.inl rfl)).carrier ↔
      q 0 = 0 ∧ (q 1 = 0 ∧ Fin.tail (Fin.tail q) ∈ M.carrier ∨
        q 1 ∈ Icc 0 b ∧ Fin.tail (Fin.tail q) ∈ p.partSet) ∨
      q 0 ∈ Icc 0 c ∧ (q 1 = 0 ∧ (∃ y, (M.incl (p.restIncl y)).1 = Fin.tail (Fin.tail q)) ∨
        q 1 = b ∧ Fin.tail (Fin.tail q) ∈ p.partSet ∨
          q 1 ∈ Icc 0 b ∧ Fin.tail (Fin.tail q) ∈ rimSet k p.partSet) := by
  refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
  have hb' : 0 + b - 0 = b := by ring
  have h (r) (hr : r ∈ (p.collar (.mk hb) 0 (.inl rfl)).carrier) :=
    hb' ▸ (p.isLocallyCube_collar (J := .mk hb) (.inl rfl) hr).2
  constructor
  · rintro ⟨y, hy⟩
    have hq : Fin.tail q ∈ (p.collar (.mk hb) 0 (.inl rfl)).boundary.carrier := hy ▸ y.2
    exact (h _ (boundarySet_subset _ hq)).1 hq
  · intro h'
    have hq : Fin.tail q ∈ (p.collar (.mk hb) 0 (.inl rfl)).carrier := by
      rcases h' with ⟨h, y, hy⟩ | ⟨h, hy⟩ | ⟨h, hy⟩
      · exact .inl ⟨h, hy ▸ (M.incl (p.restIncl y)).2⟩
      · exact .inr ⟨⟨h.symm ▸ hb.le, h.le⟩, hy⟩
      · exact .inr ⟨h, rimSet_subset _ hy⟩
    exact ⟨⟨_, (h _ hq).2 h'⟩, rfl⟩

/-- The numbers by which points are moved. -/
def slideShift {N : ℕ} (q : Fin (N + 1 + 1) → ℝ) : ℝ := max 0 (min 1 (q 0 + q 1 - 1))

theorem slideShift_cases {N : ℕ} (q : Fin (N + 1 + 1) → ℝ) : q 0 + q 1 ≤ 1 ∧ slideShift q = 0 ∨
    1 ≤ q 0 + q 1 ∧ q 0 + q 1 ≤ 2 ∧ slideShift q = q 0 + q 1 - 1 ∨
      2 ≤ q 0 + q 1 ∧ slideShift q = 1 := by
  rw [slideShift]
  rcases le_total (q 0 + q 1) 1 with h | h
  · exact .inl ⟨h, by rw [min_eq_right (by linarith), max_eq_left (by linarith)]⟩
  rcases le_total (q 0 + q 1) 2 with h' | h'
  · exact .inr (.inl ⟨h, h', by rw [min_eq_right (by linarith), max_eq_right (by linarith)]⟩)
  · exact .inr (.inr ⟨h', by rw [min_eq_left (by linarith), max_eq_right zero_le_one]⟩)

section

variable {u v c : ℝ} (hc : u + v ≤ 1 ∧ c = 0 ∨ 1 ≤ u + v ∧ u + v ≤ 2 ∧ c = u + v - 1 ∨
  2 ≤ u + v ∧ c = 1) {A B C D : Prop}
include hc

theorem mem_of_slide (h : u = 0 ∧ (v = 0 ∧ A ∨ v ∈ Icc 0 2 ∧ B) ∨
      u ∈ Icc 0 1 ∧ (v = 0 ∧ C ∨ v = 2 ∧ B ∨ v ∈ Icc 0 2 ∧ D)) :
    u + c = 0 ∧ (v - c = 0 ∧ A ∨ v - c ∈ Icc 0 1 ∧ B) ∨
      u + c ∈ Icc 0 2 ∧ (v - c = 0 ∧ C ∨ v - c = 1 ∧ B ∨ v - c ∈ Icc 0 1 ∧ D) := by
  rcases h with ⟨rfl, ⟨rfl, hA⟩ | ⟨⟨hv, hv'⟩, hB⟩⟩ |
    ⟨⟨hu, hu'⟩, ⟨rfl, hC⟩ | ⟨rfl, hB⟩ | ⟨⟨hv, hv'⟩, hD⟩⟩
  · obtain rfl : c = 0 := by rcases hc with hc | hc | hc <;> linarith
    exact .inl ⟨by simp, .inl ⟨by simp, hA⟩⟩
  · rcases hc with ⟨h, rfl⟩ | ⟨h, h', rfl⟩ | ⟨h, rfl⟩
    · exact .inl ⟨by simp, .inr ⟨⟨by linarith, by linarith⟩, hB⟩⟩
    · exact .inr ⟨⟨by linarith, by linarith⟩, .inr (.inl ⟨by linarith, hB⟩)⟩
    · exact .inr ⟨⟨by linarith, by linarith⟩, .inr (.inl ⟨by linarith, hB⟩)⟩
  · obtain rfl : c = 0 := by rcases hc with hc | hc | hc <;> linarith
    exact .inr ⟨⟨by linarith, by linarith⟩, .inl ⟨by simp, hC⟩⟩
  · obtain rfl : c = 1 := by rcases hc with hc | hc | hc <;> linarith
    exact .inr ⟨⟨by linarith, by linarith⟩, .inr (.inl ⟨by linarith, hB⟩)⟩
  · refine .inr ⟨?_, .inr (.inr ⟨?_, hD⟩)⟩ <;> rcases hc with hc | hc | hc <;>
      constructor <;> linarith

theorem exists_slide (h : u = 0 ∧ (v = 0 ∧ A ∨ v ∈ Icc 0 1 ∧ B) ∨
      u ∈ Icc 0 2 ∧ (v = 0 ∧ C ∨ v = 1 ∧ B ∨ v ∈ Icc 0 1 ∧ D)) :
    (u - c = 0 ∧ (v + c = 0 ∧ A ∨ v + c ∈ Icc 0 2 ∧ B) ∨
      u - c ∈ Icc 0 1 ∧ (v + c = 0 ∧ C ∨ v + c = 2 ∧ B ∨ v + c ∈ Icc 0 2 ∧ D)) ∨
        u - 1 ∈ Icc 0 1 ∧ v = 0 ∧ C := by
  rcases h with ⟨rfl, ⟨rfl, hA⟩ | ⟨⟨hv, hv'⟩, hB⟩⟩ |
    ⟨⟨hu, hu'⟩, ⟨rfl, hC⟩ | ⟨rfl, hB⟩ | ⟨⟨hv, hv'⟩, hD⟩⟩
  · obtain rfl : c = 0 := by rcases hc with hc | hc | hc <;> linarith
    exact .inl (.inl ⟨by simp, .inl ⟨by simp, hA⟩⟩)
  · obtain rfl : c = 0 := by rcases hc with hc | hc | hc <;> linarith
    exact .inl (.inl ⟨by simp, .inr ⟨⟨by linarith, by linarith⟩, hB⟩⟩)
  · rcases le_total u 1 with h | h
    · obtain rfl : c = 0 := by rcases hc with hc | hc | hc <;> linarith
      exact .inl (.inr ⟨⟨by linarith, by linarith⟩, .inl ⟨by simp, hC⟩⟩)
    · exact .inr ⟨⟨by linarith, by linarith⟩, rfl, hC⟩
  · rcases le_total u 1 with h | h
    · obtain rfl : c = u := by rcases hc with hc | hc | hc <;> linarith
      exact .inl (.inl ⟨by simp, .inr ⟨⟨by linarith, by linarith⟩, hB⟩⟩)
    · obtain rfl : c = 1 := by rcases hc with hc | hc | hc <;> linarith
      exact .inl (.inr ⟨⟨by linarith, by linarith⟩, .inr (.inl ⟨by norm_num, hB⟩)⟩)
  · refine .inl (.inr ⟨?_, .inr (.inr ⟨?_, hD⟩)⟩) <;> rcases hc with hc | hc | hc <;>
      constructor <;> linarith

end

/-- Let `V` be `M` with the collar `Y × [0, 1]` and `V'` be `M` with the collar `Y × [0, 2]`.  The
embedding of `V' ∪ ∂V' × [0, 1]` in `V ∪ ∂V × [0, 2]`. -/
def slide (q : (whole (p.collar (.mk two_pos) 0 (.inl rfl))).collar .unit 0 (.inl rfl)) :
    (whole (p.collar .unit 0 (.inl rfl))).collar (.mk two_pos) 0 (.inl rfl) :=
  ⟨Fin.cons (q.1 (0 : Fin (M.ambientDim + 1 + 1)) + slideShift (N := M.ambientDim) q.1)
    (Fin.cons (q.1 (1 : Fin (M.ambientDim + 1 + 1)) - slideShift (N := M.ambientDim) q.1)
      (Fin.tail (Fin.tail (n := M.ambientDim + 1) q.1))),
    (p.mem_collar_collar one_pos two_pos).2 (mem_of_slide (slideShift_cases (N := M.ambientDim) q.1)
      ((p.mem_collar_collar two_pos one_pos).1 q.2))⟩

/-- The cylinder on the rest of the boundary of `M`, in `V ∪ ∂V × [0, 2]`. -/
def slideRest (q : p.rest.cylinder .unit) :
    (whole (p.collar .unit 0 (.inl rfl))).collar (.mk two_pos) 0 (.inl rfl) :=
  ⟨Fin.cons (1 + (p.rest.cylinderHeight .unit q).1)
    (p.collarRest .unit (.inl rfl) (p.rest.cylinderProj .unit q)).1,
    (p.mem_collar_collar one_pos two_pos).2 (.inr ⟨⟨add_nonneg zero_le_one q.2.1.1,
      (add_le_add_right q.2.1.2 1).trans_eq one_add_one_eq_two⟩, .inl ⟨rfl,
        p.rest.cylinderProj .unit q, rfl⟩⟩)⟩

theorem isPL_slide : IsPL p.slide := by
  refine (isPL_iff_isPLOn (f' := fun q : Fin (M.ambientDim + 1 + 1) → ℝ =>
    (Fin.cons (q 0 + slideShift q) (Fin.cons (q 1 - slideShift q) (Fin.tail (Fin.tail q))) :
      Fin (M.ambientDim + 1 + 1) → ℝ)) fun _ => rfl).2 fun _ _ => ⟨univ, Filter.univ_mem, ?_⟩
  have h : IsPLOn (slideShift : (Fin (M.ambientDim + 1 + 1) → ℝ) → ℝ) univ :=
    (isPLOn_const 0 _).max ((isPLOn_const 1 _).min
      (((isPLOn_apply 0 _).add (isPLOn_apply 1 _)).sub (isPLOn_const 1 _)))
  refine isPLOn_pi <| Fin.cases ((isPLOn_apply 0 _).add h) <| Fin.cases ((isPLOn_apply 1 _).sub h)
    fun i => isPLOn_apply i.succ.succ _

theorem slide_injective : Function.Injective p.slide := fun q r h => by
  have h' := congrArg Subtype.val h
  have h0 : q.1 (0 : Fin (M.ambientDim + 1 + 1)) + slideShift (N := M.ambientDim) q.1 =
      r.1 (0 : Fin (M.ambientDim + 1 + 1)) + slideShift (N := M.ambientDim) r.1 :=
    congrFun h' (0 : Fin (M.ambientDim + 1 + 1))
  have h1 : q.1 (1 : Fin (M.ambientDim + 1 + 1)) - slideShift (N := M.ambientDim) q.1 =
      r.1 (1 : Fin (M.ambientDim + 1 + 1)) - slideShift (N := M.ambientDim) r.1 :=
    congrFun h' (1 : Fin (M.ambientDim + 1 + 1))
  have hs : slideShift (N := M.ambientDim) q.1 = slideShift (N := M.ambientDim) r.1 :=
    congrArg (fun s => max 0 (min 1 (s - 1))) (by linarith)
  rw [hs] at h0 h1
  exact Subtype.ext (funext (Fin.cases (add_right_cancel h0) (Fin.cases (sub_left_injective h1)
    fun i => congrFun h' i.succ.succ)))

theorem isPL_slideRest : IsPL p.slideRest :=
  isPL_cons (g := fun q => (⟨1 + (p.rest.cylinderHeight .unit q).1, trivial⟩ : (univ : Set ℝ)))
    ((isPL_iff_isPLOn (f' := fun q : Fin (p.rest.ambientDim + 1) → ℝ => 1 + q 0) fun _ => rfl).2
      fun _ _ => ⟨univ, Filter.univ_mem, (isPLOn_const 1 _).add (isPLOn_apply 0 _)⟩)
    ((p.isPL_collarRest .unit _).comp (p.rest.isPL_cylinderProj .unit)) fun _ => rfl

theorem slideRest_injective : Function.Injective p.slideRest := fun _ _ h =>
  have h' := congrArg Subtype.val h
  Manifold.cylinder_ext (Subtype.ext (add_left_cancel
    (congrFun h' (0 : Fin (M.ambientDim + 1 + 1))))) (p.collarRest_injective .unit (.inl rfl)
      (Subtype.ext (congrArg Fin.tail h')))

theorem exists_slide_eq (w : (whole (p.collar .unit 0 (.inl rfl))).collar (.mk two_pos) 0
    (.inl rfl)) : w ∈ range p.slide ∨ w ∈ range p.slideRest := by
  obtain ⟨w, hw⟩ := w
  rcases exists_slide (slideShift_cases (N := M.ambientDim) w)
    ((p.mem_collar_collar one_pos two_pos).1 hw) with h | ⟨h, h0, y, hy⟩
  · refine .inl ⟨⟨Fin.cons _ (Fin.cons _ (Fin.tail (Fin.tail (n := M.ambientDim + 1) w))),
      (p.mem_collar_collar two_pos one_pos).2 h⟩, Subtype.ext ?_⟩
    have hs (a b c : ℝ) : a - c + max 0 (min 1 (a - c + (b + c) - 1)) =
        a - c + max 0 (min 1 (a + b - 1)) := by ring_nf
    have hs' (a b c : ℝ) : b + c - max 0 (min 1 (a - c + (b + c) - 1)) =
        b + c - max 0 (min 1 (a + b - 1)) := by ring_nf
    exact funext (Fin.cases ((hs _ _ _).trans (sub_add_cancel _ _)) (Fin.cases
      ((hs' _ _ _).trans (add_sub_cancel_right _ _)) fun i => rfl))
  · refine .inr ⟨p.rest.slice ⟨_, h⟩ y, Subtype.ext (funext (Fin.cases (add_sub_cancel _ _)
      (Fin.cases h0.symm fun i => congrFun hy i)))⟩

/-- The two embeddings cover `V ∪ ∂V × [0, 2]`. -/
theorem exists_isCover_slide {R : Manifold k} {ρ : R → p.rest.cylinder .unit} (hρ : IsPL ρ)
    (hρi : Function.Injective ρ)
    (hρr : range ρ = range (p.rest.cylinderStart .unit) ∪ range (p.rest.cylinderSide .unit)) :
    ∃ e e', (∀ z, (Manifold.incl _ (e z)).1 = Fin.cons 1 (p.restCylinder .unit (ρ z)).1) ∧
      (p.rest.cylinder .unit).incl ∘ e' = ρ ∧ IsCover p.slide p.slideRest e e' := by
  have hc (y : R) : ∃ v : (whole (p.collar (.mk two_pos) 0 (.inl rfl))).collar .unit 0 (.inl rfl),
      v.1 = Fin.cons 1 (p.restCylinder .unit (ρ y)).1 ∧ v ∈ range (Manifold.incl _) := by
    suffices h : ∃ b, ((p.collar (.mk two_pos) 0 (.inl rfl)).incl b).1 =
        (p.restCylinder .unit (ρ y)).1 by
      obtain ⟨b, hb⟩ := h
      exact ⟨(whole _).collarCylinder .unit (.inl rfl) (Manifold.cylinderEnd _ .unit b),
        congrArg (Fin.cons (α := fun _ : Fin (M.ambientDim + 1 + 1) => ℝ) (1 : ℝ)) hb,
        (mem_range_collar_right_incl _).2 (.inr (.inl ⟨b, rfl⟩))⟩
    rcases hρr.subset ⟨y, rfl⟩ with ⟨x, hx⟩ | ⟨q, hq⟩
    · obtain ⟨b, hb⟩ := (p.mem_range_collar_right_incl (J := .mk two_pos)).2 (.inl ⟨x, rfl⟩)
      exact ⟨b, hx ▸ congrArg Subtype.val hb⟩
    · obtain ⟨x, hx⟩ := p.restIncl_mem_range_iff.2 ⟨p.rest.bdry.cylinderProj .unit q, rfl⟩
      obtain ⟨ι, -, -, hι⟩ := p.exists_corner
      obtain ⟨z, -, rfl⟩ := (hι _ _).1 hx.symm
      obtain ⟨b, hb⟩ := (p.mem_range_collar_right_incl (J := .mk two_pos)).2
        (.inr (.inr ⟨Y.bdry.slice ⟨_, q.2.1.1, q.2.1.2.trans one_le_two⟩ z, rfl⟩))
      refine ⟨b, hq ▸ (congrArg Subtype.val hb).trans ?_⟩
      exact congrArg (fun b => (Fin.cons (p.rest.bdry.cylinderHeight .unit q).1 (M.incl b).1 :
        Fin (M.ambientDim + 1) → ℝ)) hx
  choose c hc hc' using hc
  have hr : IsPL (p.restCylinder .unit) := isPL_cons (p.rest.isPL_cylinderHeight .unit)
    ((M.isPL_incl.comp p.isPL_restIncl).comp (p.rest.isPL_cylinderProj .unit)) fun _ => rfl
  have hcρ : p.slide ∘ c = p.slideRest ∘ ρ := funext fun y => by
    have ht : _ ∈ Icc (0 : ℝ) 1 := (p.rest.cylinderHeight .unit (ρ y)).2
    have hs : max 0 (min 1 (1 + (p.rest.cylinderHeight .unit (ρ y)).1 - 1)) =
        (p.rest.cylinderHeight .unit (ρ y)).1 := by
      rw [add_sub_cancel_left, min_eq_right ht.2, max_eq_right ht.1]
    refine Subtype.ext ((congrArg (fun q : Fin (M.ambientDim + 1 + 1) → ℝ =>
      (Fin.cons (q 0 + slideShift q) (Fin.cons (q 1 - slideShift q) (Fin.tail (Fin.tail q))) :
        Fin (M.ambientDim + 1 + 1) → ℝ)) (hc y)).trans ?_)
    exact funext (Fin.cases (congrArg (1 + ·) hs) (Fin.cases (sub_eq_zero.2 hs.symm) fun i => rfl))
  have := exists_isCover (N := R) (c := c) (c' := ρ) p.isPL_slide p.isPL_slideRest
    p.slide_injective p.slideRest_injective p.exists_slide_eq
    (isPL_cons (isPL_const (⟨1, trivial⟩ : (univ : Set ℝ))) (hr.comp hρ) hc) hρ
    (hcρ ▸ p.slideRest_injective.comp hρi : Function.Injective (p.slide ∘ c)).of_comp hρi hc'
    (fun y => (p.rest).mem_range_cylinder_incl.2 ((hρr.subset ⟨y, rfl⟩).imp_right .inr))
    fun v q => ⟨fun h => ?_, ?_⟩
  · obtain ⟨e, e', he, he', h⟩ := this
    exact ⟨e, e', fun z => (congrArg Subtype.val (congrFun he z)).trans (hc z), he', h⟩
  · obtain ⟨y, rfl⟩ : q ∈ range ρ := by
      have h' := congrArg Subtype.val h
      have h0 : v.1 (0 : Fin (M.ambientDim + 1 + 1)) + slideShift (N := M.ambientDim) v.1 =
          1 + (p.rest.cylinderHeight .unit q).1 := congrFun h' (0 : Fin (M.ambientDim + 1 + 1))
      have h1 : v.1 (1 : Fin (M.ambientDim + 1 + 1)) - slideShift (N := M.ambientDim) v.1 = 0 :=
        congrFun h' (1 : Fin (M.ambientDim + 1 + 1))
      have h2 : Fin.tail (Fin.tail (n := M.ambientDim + 1) v.1) =
        (M.incl (p.restIncl (p.rest.cylinderProj .unit q))).1 :=
          congrArg (fun q : Fin (M.ambientDim + 1 + 1) → ℝ => Fin.tail (Fin.tail q)) h'
      have ht : _ ∈ Icc (0 : ℝ) 1 := (p.rest.cylinderHeight .unit q).2
      have hs := slideShift_cases (N := M.ambientDim) v.1
      have h3 : v.1 (1 : Fin (M.ambientDim + 1 + 1)) = (p.rest.cylinderHeight .unit q).1 := by
        rcases hs with hs | hs | hs <;> linarith [ht.1, ht.2]
      rw [hρr]
      rcases (p.mem_collar_collar two_pos one_pos).1 v.2 with
        ⟨hu, -⟩ | ⟨hu, ⟨hv, -⟩ | ⟨hv, -⟩ | ⟨hv, hx⟩⟩
      · linarith
      · exact .inl ⟨p.rest.cylinderProj .unit q,
          Manifold.cylinder_ext (Subtype.ext (hv.symm.trans h3)) rfl⟩
      · linarith [ht.2]
      · obtain ⟨y, hy⟩ := rimSet_subset _ hx
        obtain ⟨z, hz⟩ := p.restIncl_mem_range_iff.1
          ⟨y, M.incl_injective (Subtype.ext (hy.trans h2))⟩
        exact .inr ⟨p.rest.bdry.slice (p.rest.cylinderHeight .unit q) z,
          Manifold.cylinder_ext rfl hz⟩
    exact ⟨y, p.slide_injective (h.trans (congrFun hcρ y).symm), rfl⟩
  · rintro ⟨y, rfl, rfl⟩
    exact congrFun hcρ y

end PLBlob.BoundaryPart

end
