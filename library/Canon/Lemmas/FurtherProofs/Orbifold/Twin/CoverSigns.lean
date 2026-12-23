/-
Signs of closed curves from double covers.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Signs
import Canon.Lemmas.Topology.CechHolonomy

/-!
# Signs from double covers

Along a curve in the base of a double cover, which is closed at the time `2π`, the two points over
the start either come back to themselves or are exchanged.  This gives signs of closed curves.  Real
functions on open sets which are determined up to a common sign at each point give a double cover.

## Main result

* `FurtherProofs.Orbifold.exists_isSign_of_mul`: the signs of functions up to a common sign.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Topology FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

variable {M ι : Type*} [TopologicalSpace M] {R : Set M} (c : LocalPrimitives ι R ℤˣ)
  {y z : ℝ → M} {e : ℝ → c.Total}

/-- The curve `e` in the double cover lies over `y`. -/
private structure IsOver (y : ℝ → M) (e : ℝ → c.Total) : Prop where
  continuousOn : ContinuousOn e (Icc 0 (2 * Real.pi))
  pt_eq : ∀ t ∈ Icc 0 (2 * Real.pi), ((e t).pt : M) = y t

open scoped Classical in
/-- The sign of a curve. -/
private def coverSign (y : ℝ → M) : ℤˣ :=
  if ∃ e, IsOver c y e ∧ (e (2 * Real.pi)).val ≠ (e 0).val then -1 else 1

variable {c}

private theorem left_mem : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩

private theorem right_mem : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩

/-- Points in a fibre of the double cover. -/
private theorem translate_eq {p q : c.Total} (h : p.pt = q.pt) :
    c.translate (p.val * q.val) q = p := by
  obtain ⟨x, u⟩ := p
  obtain ⟨x', v⟩ := q
  obtain rfl : x = x' := h
  simp [LocalPrimitives.translate, mul_assoc]

private theorem IsOver.val_eq (he : IsOver c y e) :
    (e (2 * Real.pi)).val = coverSign c y * (e 0).val := by
  by_cases h : (e (2 * Real.pi)).val = (e 0).val
  · rw [coverSign, if_neg, one_mul, h]
    rintro ⟨e', he', h'⟩
    have h2 : EqOn (fun t => (e' t).pt) (fun t => (e t).pt) (Icc 0 (2 * Real.pi)) := fun t ht =>
      Subtype.ext ((he'.pt_eq t ht).trans (he.pt_eq t ht).symm)
    have h1 := c.isCoveringMap_pt.eqOn_of_comp_eqOn isPreconnected_Icc he'.continuousOn
      ((c.continuous_translate _).comp_continuousOn he.continuousOn) h2 left_mem
        (translate_eq (h2 left_mem)).symm
    exact h' ((congrArg LocalPrimitives.Total.val (h1 right_mem)).trans
      ((congrArg ((e' 0).val * (e 0).val * ·) h).trans
        (congrArg LocalPrimitives.Total.val (h1 left_mem)).symm))
  · rw [coverSign, if_pos ⟨e, he, h⟩]
    rcases Int.units_eq_one_or (e (2 * Real.pi)).val with h2 | h2 <;>
      rcases Int.units_eq_one_or (e 0).val with h3 | h3 <;> simp_all

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {x : M}

/-- Flat loops have lifts to the double cover. -/
private theorem exists_lift (hy : IsFlatPath x x y) (hR : range y ⊆ R) :
    ∃ e : C(ℝ, c.Total), (∀ t, ((e t).pt : M) = y t) ∧ (∀ t ≤ 1 / 3, e t = e 0) ∧
      ∀ t, 2 / 3 ≤ t → e t = e 1 := by
  let f : C(ℝ, R) := ⟨fun t => ⟨y t, hR ⟨t, rfl⟩⟩, hy.1.continuous.subtype_mk _⟩
  obtain ⟨e, ⟨-, he⟩, -⟩ := c.isCoveringMap_pt.existsUnique_continuousMap_lifts f 0 ⟨f 0, 1⟩ rfl
  have h1 (t : ℝ) : ((e t).pt : M) = y t := congrArg Subtype.val (congrFun he t)
  refine ⟨e, h1, fun t ht => ?_, fun t ht => ?_⟩
  · refine c.isCoveringMap_pt.constOn_of_comp (isPreconnected_Iic (a := (1 / 3 : ℝ)))
      e.continuous.continuousOn (fun a ha b hb => Subtype.ext ?_) ht (by norm_num)
    rw [h1, h1, hy.2.1 a ha, hy.2.1 b hb]
  · refine c.isCoveringMap_pt.constOn_of_comp (isPreconnected_Ici (a := (2 / 3 : ℝ)))
      e.continuous.continuousOn (fun a ha b hb => Subtype.ext ?_) ht (by norm_num)
    rw [h1, h1, hy.2.2 a ha, hy.2.2 b hb]

private theorem coverSign_composite (hy : IsFlatPath x x y) (hz : IsFlatPath x x z)
    (hyR : range y ⊆ R) (hzR : range z ⊆ R) :
    coverSign c (composite y z) = coverSign c z * coverSign c y := by
  obtain ⟨e, he, he0, he1⟩ := exists_lift (c := c) hy hyR
  obtain ⟨e', he', he0', he1'⟩ := exists_lift (c := c) hz hzR
  have hπ := Real.pi_gt_three
  have h1 : c.translate ((e 1).val * (e' 0).val) (e' 0) = e 1 := translate_eq (Subtype.ext (by
    rw [he, he', hy.2.2 1 (by norm_num), hz.2.1 0 (by norm_num)]))
  let E (t : ℝ) : c.Total := if t ≤ 1 / 2 then e (6 * t - 2) else
    c.translate ((e 1).val * (e' 0).val) (e' (6 * t - 3))
  have h2 : IsOver c (composite y z) E := by
    refine ⟨(Continuous.if_le (by fun_prop) ((c.continuous_translate _).comp (by fun_prop))
      continuous_id continuous_const fun t ht => ?_).continuousOn, fun t _ => ?_⟩
    · rw [show t = 1 / 2 from ht, Function.comp_apply]
      norm_num
      exact h1.symm
    · simp only [E, composite]
      split_ifs
      · exact he _
      · exact he' _
  have h3 : IsOver c y e := ⟨e.continuous.continuousOn, fun t _ => he t⟩
  have h4 : IsOver c z e' := ⟨e'.continuous.continuousOn, fun t _ => he' t⟩
  have h5 := h2.val_eq
  have h6 : E 0 = e 0 := by
    simp only [E]
    rw [if_pos (by norm_num), he0 _ (by norm_num)]
  have h7 : E (2 * Real.pi) = c.translate ((e 1).val * (e' 0).val) (e' 1) := by
    simp only [E]
    rw [if_neg (by linarith), he1' (6 * (2 * Real.pi) - 3) (by linarith)]
  have h8 := h3.val_eq
  have h9 := h4.val_eq
  rw [he1 _ (by linarith)] at h8
  rw [he1' _ (by linarith)] at h9
  rw [h6, h7] at h5
  change (e 1).val * (e' 0).val * (e' 1).val = _ at h5
  rw [h8, h9] at h5
  have h10 := Int.units_mul_self (e' 0).val
  refine mul_right_cancel (b := (e 0).val) (h5.symm.trans ?_)
  calc _ = coverSign c z * coverSign c y * (e 0).val * ((e' 0).val * (e' 0).val) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = _ := by rw [h10, mul_one]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
private theorem eventually_coverSign_eq (hR : IsOpen R) {y : C(ℝ, M)} (hy : y (2 * Real.pi) = y 0)
    (hyR : range y ⊆ R) : ∀ᶠ z : C(ℝ, M) in 𝓝 y, z (2 * Real.pi) = z 0 →
      coverSign c z = coverSign c y := by
  obtain ⟨a, ha⟩ := c.exists_mem_U ⟨y 0, hyR ⟨0, rfl⟩⟩
  let A : Set C(ℝ, M) := {z | MapsTo z (Icc 0 (2 * Real.pi)) R ∧ z 0 ∈ Subtype.val '' c.U a}
  have hA : IsOpen A := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hR).inter
    ((hR.isOpenMap_subtype_val _ (c.isOpen_U a)).preimage (continuous_eval_const 0))
  have hyA : y ∈ A := ⟨fun t _ => hyR ⟨t, rfl⟩, _, ha, rfl⟩
  have hI (s : I) : 2 * Real.pi * s ∈ Icc 0 (2 * Real.pi) :=
    ⟨by have := s.2.1; positivity, mul_le_of_le_one_right Real.two_pi_pos.le s.2.2⟩
  let H : C(I × A, R) := ⟨fun p => ⟨p.2.1 (2 * Real.pi * p.1), p.2.2.1 (hI p.1)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  have h0 (z : A) : (⟨z.1 0, z.2.1 left_mem⟩ : R) ∈ c.U a := by
    obtain ⟨x, hx, h⟩ := z.2.2
    exact (Subtype.ext h : x = ⟨z.1 0, z.2.1 left_mem⟩) ▸ hx
  let f : C(A, c.Total) := ⟨fun z => ⟨⟨z.1 0, z.2.1 left_mem⟩, 1 * c.g a _⟩,
    (c.continuous_section a 1).comp
      (Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) h0)⟩
  have h1 (z : A) : H (0, z) = (f z).pt := Subtype.ext (by simp [H, f])
  let G := c.isCoveringMap_pt.liftHomotopy H f h1
  have hG (p : I × A) : (G p).pt = H p :=
    congrFun (c.isCoveringMap_pt.liftHomotopy_lifts H f h1) p
  have h2 (z : A) : (G (1, z)).val = coverSign c z.1 * c.g a ⟨z.1 0, z.2.1 left_mem⟩ := by
    have h3 : IsOver c z.1 fun t => G (projIcc 0 1 zero_le_one (t / (2 * Real.pi)), z) := by
      refine ⟨(G.continuous.comp (by fun_prop)).continuousOn, fun t ht => ?_⟩
      have h4 : t / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 ht.2⟩
      rw [hG, projIcc_of_mem _ h4]
      exact congrArg z.1 (mul_div_cancel₀ t Real.two_pi_pos.ne')
    have h4 := h3.val_eq
    simp only [div_self Real.two_pi_pos.ne', zero_div, projIcc_left, projIcc_right] at h4
    refine h4.trans (congrArg (coverSign c z.1 * LocalPrimitives.Total.val ·)
      (c.isCoveringMap_pt.liftHomotopy_zero H f h1 z)) |>.trans ?_
    exact congrArg _ (one_mul _)
  have h3 {z : A} (hz : z.1 (2 * Real.pi) = z.1 0) : (G (1, z)).pt = ⟨z.1 0, z.2.1 left_mem⟩ := by
    rw [hG]
    exact Subtype.ext ((congrArg z.1 (mul_one _)).trans hz)
  have h4 : ∀ᶠ z : A in 𝓝 ⟨y, hyA⟩, G (1, z) ∈ c.sheet a (coverSign c y) := by
    refine (G.continuous.comp (Continuous.prodMk_right 1)).continuousAt.eventually_mem
      ((c.isOpen_sheet a _).mem_nhds ⟨?_, ?_⟩)
    · exact (h3 (z := ⟨y, hyA⟩) hy).symm ▸ h0 _
    · exact (h2 ⟨y, hyA⟩).trans (by rw [← h3 (z := ⟨y, hyA⟩) hy]; rfl)
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h4
  filter_upwards [h4, hA.mem_nhds hyA] with z h5 hz hz'
  have h6 := (h5 ⟨z, hz⟩ rfl).2
  rw [h2, h3 (z := ⟨z, hz⟩) hz'] at h6
  exact mul_right_cancel h6

/-- The signs of a double cover. -/
private theorem exists_isSign_cover (hR : IsOpen R) (c : LocalPrimitives ι R ℤˣ) :
    ∃ χ : (ℝ → M) → ℝ, IsSign R χ ∧ ∀ y e, IsOver c y e →
      (((e (2 * Real.pi)).val : ℤ) : ℝ) = χ y * ((e 0).val : ℤ) := by
  refine ⟨fun y => (coverSign c y : ℤ), ⟨fun y => ?_, fun hy hz hyR hzR => ?_, fun _ hy hyR => ?_⟩,
    fun y e h => ?_⟩
  · rcases Int.units_eq_one_or (coverSign c y) with h | h <;> simp [h]
  · rw [coverSign_composite hy hz hyR hzR]
    push_cast
    rfl
  · filter_upwards [eventually_coverSign_eq (c := c) hR hy hyR] with z h _ hz
    rw [h hz]
  · rw [h.val_eq]
    push_cast
    rfl

private theorem IsSign.mono {R' : Set M} {χ : (ℝ → M) → ℝ} (h : IsSign R' χ) (hR : R ⊆ R') :
    IsSign R χ where
  eq_one_or := h.eq_one_or
  map_composite hy hz hyR hzR := h.map_composite hy hz (hyR.trans hR) (hzR.trans hR)
  eventually_eq hy hy' hyR := h.eventually_eq hy hy' (hyR.trans hR)

section Functions

variable {D : ι → Set M} {φ : ι → M → ℝ}

/-- The sign of a number as a unit. -/
private def unitSign (r : ℝ) : ℤˣ := if 0 < r then 1 else -1

private theorem unitSign_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    unitSign (r * s) = unitSign r * unitSign s := by
  rcases lt_or_gt_of_ne hr with h | h <;> rcases lt_or_gt_of_ne hs with h' | h'
  · simp [unitSign, h.not_gt, h'.not_gt, mul_pos_of_neg_of_neg h h']
  · simp [unitSign, h.not_gt, h', (mul_neg_of_neg_of_pos h h').not_gt]
  · simp [unitSign, h, h'.not_gt, (mul_neg_of_pos_of_neg h h').not_gt]
  · simp [unitSign, h, h', mul_pos h h']

private theorem eventually_unitSign_eq {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s : Set X}
    {x : X} (hf : ContinuousWithinAt f s x) (hx : f x ≠ 0) :
    ∀ᶠ y in 𝓝[s] x, f y ≠ 0 ∧ unitSign (f y) = unitSign (f x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with y hy
    simp [unitSign, h.not_gt, hy.not_gt, hy.ne]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with y hy
    simp [unitSign, h, hy, hy.ne']

private theorem unitSign_coe (u : ℤˣ) : unitSign ((u : ℤ) : ℝ) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [unitSign]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
private theorem isOpen_ne_zero (hD : ∀ a, IsOpen (D a))
    (hφ : ∀ a b, ContinuousOn (fun x => φ a x * φ b x) (D a ∩ D b)) (a : ι) :
    IsOpen {x | x ∈ D a ∧ φ a x ≠ 0} := by
  convert (hφ a a).isOpen_inter_preimage ((hD a).inter (hD a)) isOpen_ne (t := {r | r ≠ 0}) using 1
  ext x
  simp

/-- The double cover of functions up to a common sign. -/
private def signCover (hD : ∀ a, IsOpen (D a))
    (hφ : ∀ a b, ContinuousOn (fun x => φ a x * φ b x) (D a ∩ D b)) :
    LocalPrimitives ι {x | ∃ a, x ∈ D a ∧ φ a x ≠ 0} ℤˣ where
  U a := Subtype.val ⁻¹' {x | x ∈ D a ∧ φ a x ≠ 0}
  g a x := unitSign (φ a x)
  isOpen_U a := (isOpen_ne_zero hD hφ a).preimage continuous_subtype_val
  exists_mem_U x := x.2
  eventually_eq a b x hxa hxb := by
    have h1 := eventually_unitSign_eq (hφ b a x ⟨hxb.1, hxa.1⟩) (mul_ne_zero hxb.2 hxa.2)
    rw [((hD b).inter (hD a)).nhdsWithin_eq ⟨hxb.1, hxa.1⟩] at h1
    refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds h1, fun y hy hya hyb => ?_⟩
    have h2 := hy.2
    rw [unitSign_mul hyb.2 hya.2, unitSign_mul hxb.2 hxa.2] at h2
    simpa only [Int.units_inv_eq_self] using h2

/-- **The signs of functions** which are determined up to a common sign. -/
theorem exists_isSign_of_mul (hD : ∀ a, IsOpen (D a))
    (hφ : ∀ a b, ContinuousOn (fun x => φ a x * φ b x) (D a ∩ D b))
    (hR : ∀ x ∈ R, ∃ a, x ∈ D a ∧ φ a x ≠ 0) :
    ∃ χ : (ℝ → M) → ℝ, IsSign R χ ∧ ∀ (y : ℝ → M) (ε : ℝ → ℤˣ), Continuous y → range y ⊆ R →
      (∀ a, ContinuousOn (fun t => ((ε t : ℤ) : ℝ) * φ a (y t))
        (Icc 0 (2 * Real.pi) ∩ y ⁻¹' D a)) → ((ε (2 * Real.pi) : ℤ) : ℝ) = χ y * (ε 0 : ℤ) := by
  set c := signCover hD hφ
  have h1 : IsOpen {x | ∃ a, x ∈ D a ∧ φ a x ≠ 0} := by
    rw [ofPred_exists]
    exact isOpen_iUnion (isOpen_ne_zero hD hφ)
  obtain ⟨χ, hχ, h2⟩ := exists_isSign_cover h1 c
  refine ⟨χ, hχ.mono hR, fun y ε hy hyR hε => ?_⟩
  let Y (t : ℝ) : {x | ∃ a, x ∈ D a ∧ φ a x ≠ 0} := ⟨y t, hR _ (hyR ⟨t, rfl⟩)⟩
  have hY : Continuous Y := hy.subtype_mk _
  refine h2 y (fun t => ⟨Y t, ε t⟩) ⟨fun t ht => ?_, fun t _ => rfl⟩
  obtain ⟨a, ha⟩ := (Y t).2
  have hne (u : ℤˣ) : ((u : ℤ) : ℝ) ≠ 0 := by simp
  have h3 := eventually_unitSign_eq (hε a t ⟨ht, ha.1⟩) (mul_ne_zero (hne _) ha.2)
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
    (hy.continuousAt.preimage_mem_nhds ((hD a).mem_nhds ha.1)))] at h3
  set h := ε t * c.g a (Y t) with hh
  have h4 : ContinuousAt (fun s => (⟨Y s, h * c.g a (Y s)⟩ : c.Total)) t := by
    have h5 : ContinuousOn (fun x => (⟨x, h * c.g a x⟩ : c.Total)) (c.U a) :=
      continuousOn_iff_continuous_domRestrict.2 (c.continuous_section a h)
    exact ContinuousAt.comp (g := fun x => (⟨x, h * c.g a x⟩ : c.Total))
      (h5.continuousAt ((c.isOpen_U a).mem_nhds ha)) hY.continuousAt
  have h5 (s : ℝ) (hs : ε s * c.g a (Y s) = h) : ε s = h * c.g a (Y s) := by
    rw [← hs, mul_assoc, Int.units_mul_self, mul_one]
  refine h4.continuousWithinAt.congr_of_eventuallyEq (h3.mono fun s hs => ?_)
    (congrArg (LocalPrimitives.Total.mk (Y t)) (h5 t rfl))
  refine congrArg (LocalPrimitives.Total.mk (Y s)) (h5 s ?_)
  have h6 := hs.2
  rwa [unitSign_mul (hne _) (right_ne_zero_of_mul hs.1), unitSign_mul (hne _) ha.2, unitSign_coe,
    unitSign_coe] at h6

end Functions

end FurtherProofs.Orbifold
