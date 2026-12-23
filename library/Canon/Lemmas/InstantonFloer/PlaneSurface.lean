import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.InstantonFloer.PlaneTube

/-!
# The singular bundle over `ℝ⁴` along the plane `ℝ² × 0`

The double cover of the plane is trivial. Over the two lifts of `ℝ⁴` to the non-Hausdorff double the
bundle is trivial, and off the plane the two frames differ by the clutching map.
-/

open Topology MulOpposite Set

noncomputable section

namespace InstantonFloer.PlaneSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

open Manifold.PlaneTube

/-- The normal coordinate `q₂ + i q₃`. -/
def normal (q : ℝ⁴) : ℂ := ⟨q 2, q 3⟩

theorem continuous_normal : Continuous normal := by
  refine Complex.equivRealProdCLM.symm.continuous.comp (g := fun p : ℝ × ℝ => _)
    (f := fun q : ℝ⁴ => (q 2, q 3)) ?_
  fun_prop

theorem normal_eq_zero_iff {q : ℝ⁴} : normal q = 0 ↔ normalL q = 0 := by
  constructor
  · intro h
    have h2 : q 2 = 0 := congrArg Complex.re h
    have h3 : q 3 = 0 := congrArg Complex.im h
    ext i; fin_cases i <;> simp [normalL, h2, h3]
  · intro h
    have h2 : q 2 = 0 := congrArg (fun v : ℝ⁴ => v 2) h
    have h3 : q 3 = 0 := congrArg (fun v : ℝ⁴ => v 3) h
    exact Complex.ext h2 h3

theorem mem_range_incl {q : ℝ⁴} : q ∈ range incl ↔ normal q = 0 := by
  rw [normal_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact normalL_inclL a
  · intro h
    exact ⟨tangentL q, (by simpa [h] using inclL_tangentL_add_normalL q : inclL (tangentL q) = q)⟩

theorem isClosed_range_incl : IsClosed (range incl) := by
  have : range incl = {q | normal q = 0} := Set.ext fun _ => mem_range_incl
  rw [this]
  exact isClosed_eq continuous_normal continuous_const

/-- The trivial double cover of the plane. -/
def cover : ℝ² × Bool → range incl := rangeFactorization incl ∘ Prod.fst

/-- The sheet `b` of the double cover. -/
def sheet (b : Bool) (s : range incl) : ℝ² × Bool := (tangentL s.1, b)

theorem continuous_sheet (b : Bool) : Continuous (sheet b) :=
  (tangentL.continuous.comp continuous_subtype_val).prodMk continuous_const

theorem cover_sheet (b : Bool) (s : range incl) : cover (sheet b s) = s := by
  obtain ⟨_, a, rfl⟩ := s
  exact Subtype.ext (congrArg inclL (tangentL_inclL a))

/-- The lift of `ℝ⁴` through the sheet `b`. -/
def lift (b : Bool) : ℝ⁴ → NonHausdorffDouble (range incl) cover :=
  NonHausdorffDouble.ofSection (sheet b)

theorem double_ext {a b : NonHausdorffDouble (range incl) cover} (h : a.toSum = b.toSum) :
    a = b := by
  cases a; cases b; cases h; rfl

theorem toSum_lift_of_mem {b : Bool} {q : ℝ⁴} (h : q ∈ range incl) :
    (lift b q).toSum = .inr (tangentL q, b) := by
  simp [lift, NonHausdorffDouble.ofSection, h, sheet]

theorem toSum_lift_of_notMem {b : Bool} {q : ℝ⁴} (h : q ∉ range incl) :
    (lift b q).toSum = .inl q := by
  simp [lift, NonHausdorffDouble.ofSection, h]

theorem incl_tangentL {q : ℝ⁴} (h : q ∈ range incl) : incl (tangentL q) = q := by
  obtain ⟨a, rfl⟩ := h
  exact congrArg inclL (tangentL_inclL a)

theorem eq_of_lift_eq {b c : Bool} {q q' : ℝ⁴} (h : lift b q = lift c q') :
    q = q' ∧ (b = c ∨ q ∉ range incl) := by
  have h' := congrArg NonHausdorffDouble.toSum h
  by_cases hq : q ∈ range incl <;> by_cases hq' : q' ∈ range incl
  · rw [toSum_lift_of_mem hq, toSum_lift_of_mem hq'] at h'
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
    exact ⟨(incl_tangentL hq).symm.trans ((congrArg incl h'.1).trans (incl_tangentL hq')),
      Or.inl h'.2⟩
  · rw [toSum_lift_of_mem hq, toSum_lift_of_notMem hq'] at h'
    exact (Sum.inr_ne_inl h').elim
  · rw [toSum_lift_of_notMem hq, toSum_lift_of_mem hq'] at h'
    exact (Sum.inl_ne_inr h').elim
  · rw [toSum_lift_of_notMem hq, toSum_lift_of_notMem hq'] at h'
    exact ⟨Sum.inl_injective h', Or.inr hq⟩

theorem lift_injective (b : Bool) : Function.Injective (lift b) := fun _ _ h => (eq_of_lift_eq h).1

theorem lift_eq_lift {b c : Bool} {q : ℝ⁴} (hq : q ∉ range incl) : lift b q = lift c q :=
  double_ext (by rw [toSum_lift_of_notMem hq, toSum_lift_of_notMem hq])

theorem continuous_lift (b : Bool) : Continuous (lift b) :=
  NonHausdorffDouble.continuous_ofSection isClosed_range_incl (continuous_sheet b) (cover_sheet b)

theorem isOpenMap_lift (b : Bool) : IsOpenMap (lift b) := by
  intro O hO
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨O, {e : ℝ² × Bool | e.2 = b ∧ incl e.1 ∈ O}, hO, ?_, ?_, ?_⟩
  · have : {e : ℝ² × Bool | e.2 = b ∧ incl e.1 ∈ O} =
        (fun e : ℝ² × Bool => (incl e.1, e.2)) ⁻¹' (O ×ˢ {b}) := by
      ext e; simp [and_comm]
    rw [this]
    exact (hO.prod (isOpen_discrete _)).preimage
      ((inclL.continuous.comp continuous_fst).prodMk continuous_snd)
  · ext k
    obtain ⟨_, a, rfl⟩ := k
    constructor
    · rintro ⟨e, he, hek⟩
      have : incl e.1 = incl a := congrArg Subtype.val hek
      exact (this ▸ he.2 : incl a ∈ O)
    · exact fun hk => ⟨(a, b), ⟨rfl, hk⟩, rfl⟩
  · ext y
    constructor
    · rintro ⟨q, hqO, rfl⟩
      by_cases hq : q ∈ range incl
      · simp only [Set.mem_ofPred_eq, toSum_lift_of_mem hq, Sum.elim_inr, true_and]
        rw [incl_tangentL hq]
        exact hqO
      · simpa only [Set.mem_ofPred_eq, toSum_lift_of_notMem hq, Sum.elim_inl] using hqO
    · rcases y with ⟨z | ⟨k, c⟩, hz⟩ <;> intro hy
      · exact ⟨z, hy, double_ext (toSum_lift_of_notMem (hz z rfl))⟩
      · obtain ⟨rfl, hk⟩ := hy
        refine ⟨incl k, hk, double_ext ?_⟩
        rw [toSum_lift_of_mem ⟨k, rfl⟩]
        exact congrArg (fun a => Sum.inr (a, c)) (tangentL_inclL k)

theorem isOpenEmbedding_lift (b : Bool) : IsOpenEmbedding (lift b) :=
  .of_continuous_injective_isOpenMap (continuous_lift b) (lift_injective b) (isOpenMap_lift b)

theorem exists_mem_range_lift (y : NonHausdorffDouble (range incl) cover) :
    ∃ b, y ∈ range (lift b) := by
  rcases y with ⟨z | ⟨k, c⟩, hz⟩
  · exact ⟨true, z, double_ext (toSum_lift_of_notMem (hz z rfl))⟩
  · refine ⟨c, incl k, double_ext ?_⟩
    rw [toSum_lift_of_mem ⟨k, rfl⟩]
    exact congrArg (fun a => Sum.inr (a, c)) (tangentL_inclL k)

/-! ### The clutching map -/

theorem clutchingMap_mul_self (z : ℂ) : clutchingMap z * clutchingMap z = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clutchingMap] <;>
    nlinarith [Real.cos_sq_add_sin_sq z.arg]

theorem continuousOn_clutchingMap : ContinuousOn clutchingMap {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hn : Continuous fun z : {z : ℂ | z ≠ 0} => ‖(z : ℂ)‖ :=
    continuous_norm.comp continuous_subtype_val
  have hn0 : ∀ z : {z : ℂ | z ≠ 0}, ‖(z : ℂ)‖ ≠ 0 := fun z => norm_ne_zero_iff.2 z.2
  have hcos : Continuous fun z : {z : ℂ | z ≠ 0} => Real.cos (z : ℂ).arg :=
    ((Complex.continuous_re.comp continuous_subtype_val).div hn hn0).congr
      fun z => (Complex.cos_arg z.2).symm
  have hsin : Continuous fun z : {z : ℂ | z ≠ 0} => Real.sin (z : ℂ).arg :=
    ((Complex.continuous_im.comp continuous_subtype_val).div hn hn0).congr
      fun z => (Complex.sin_arg _).symm
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [clutchingMap] <;>
    first | exact continuous_const | exact hcos | exact hsin | exact hcos.neg

/-- The twist of the frames over the sheets: none over one sheet, the clutching map over the
other. -/
def twist : Bool → ℂ → SO3
  | true, _ => 1
  | false, z => clutchingMap z

theorem twist_mul_self (b : Bool) (z : ℂ) : twist b z * twist b z = 1 := by
  cases b
  exacts [clutchingMap_mul_self z, one_mul 1]

/-! ### The bundle -/

/-- The total space: a point of the double and a frame. -/
@[ext] structure Total where
  /-- The base point. -/
  pt : NonHausdorffDouble (range incl) cover
  /-- The frame. -/
  fr : SO3

/-- The frames over the two lifts of `ℝ⁴`. -/
def frame (b : Bool) (p : ℝ⁴ × SO3) : Total := ⟨lift b p.1, twist b (normal p.1) * p.2⟩

/-- The finest topology that makes both frames continuous. -/
instance : TopologicalSpace Total :=
  .coinduced (frame true) inferInstance ⊔ .coinduced (frame false) inferInstance

instance : MulAction SO3ᵐᵒᵖ Total where
  smul k x := ⟨x.pt, x.fr * k.unop⟩
  one_smul _ := Total.ext rfl (mul_one _)
  mul_smul _ _ _ := Total.ext rfl (mul_assoc _ _ _).symm

theorem smul_frame (b : Bool) (k : SO3) (p : ℝ⁴ × SO3) :
    op k • frame b p = frame b (p.1, p.2 * k) :=
  Total.ext rfl (mul_assoc _ _ _)

theorem frame_injective (b : Bool) : Function.Injective (frame b) := by
  intro x y h
  have h1 := lift_injective b (congrArg Total.pt h)
  have h2 := congrArg Total.fr h
  simp only [frame, h1] at h2
  exact Prod.ext h1 (mul_left_cancel h2)

/-- The change of frame. -/
def shift (p : ℝ⁴ × SO3) : ℝ⁴ × SO3 := (p.1, clutchingMap (normal p.1) * p.2)

theorem frame_not {b : Bool} {p : ℝ⁴ × SO3} (hp : p.1 ∉ range incl) :
    frame (!b) p = frame b (shift p) := by
  refine Total.ext (lift_eq_lift hp) ?_
  cases b <;> simp [frame, shift, twist, ← mul_assoc, clutchingMap_mul_self]

theorem preimage_frame_image (b : Bool) (U : Set (ℝ⁴ × SO3)) :
    frame (!b) ⁻¹' (frame b '' U) = {p | normal p.1 ≠ 0} ∩ shift ⁻¹' U := by
  ext p
  constructor
  · rintro ⟨p', hU, h⟩
    obtain ⟨h1, h2⟩ := eq_of_lift_eq (congrArg Total.pt h)
    have hp : p.1 ∉ range incl := h1 ▸ h2.resolve_left (by cases b <;> simp)
    rw [frame_not hp] at h
    exact ⟨mt mem_range_incl.2 hp, (frame_injective b h ▸ hU : shift p ∈ U)⟩
  · rintro ⟨hp, hU⟩
    exact ⟨_, hU, (frame_not (mt mem_range_incl.1 hp)).symm⟩

theorem continuousOn_shift : ContinuousOn shift {p | normal p.1 ≠ 0} :=
  continuousOn_fst.prodMk ((continuousOn_clutchingMap.comp
    (continuous_normal.comp continuous_fst).continuousOn fun _ h => h).mul continuousOn_snd)

theorem isOpenEmbedding_frame (b : Bool) : IsOpenEmbedding (frame b) := by
  refine .of_continuous_injective_isOpenMap ?_ (frame_injective b) fun U hU => ?_
  · refine continuous_iff_coinduced_le.2 ?_
    cases b
    exacts [le_sup_right, le_sup_left]
  · have h1 : IsOpen (frame b ⁻¹' (frame b '' U)) := by
      rwa [(frame_injective b).preimage_image U]
    have h2 : IsOpen (frame (!b) ⁻¹' (frame b '' U)) := preimage_frame_image b U ▸
      continuousOn_shift.isOpen_inter_preimage
        (isOpen_ne_fun (continuous_normal.comp continuous_fst) continuous_const) hU
    cases b
    exacts [isOpen_sup.2 ⟨h2, h1⟩, isOpen_sup.2 ⟨h1, h2⟩]

theorem mem_range_frame {b : Bool} {x : Total} : x ∈ range (frame b) ↔ x.pt ∈ range (lift b) := by
  refine ⟨fun ⟨p, hp⟩ => ⟨p.1, congrArg Total.pt hp⟩, fun ⟨q, hq⟩ => ?_⟩
  exact ⟨(q, (twist b (normal q))⁻¹ * x.fr), Total.ext hq (mul_inv_cancel_left _ _)⟩

theorem exists_frame (x : Total) : ∃ b p, frame b p = x :=
  (exists_mem_range_lift x.pt).imp fun _ h => mem_range_frame.2 h

/-- The trivialization over the lift of `ℝ⁴` through the sheet `b`. -/
def trivialization (b : Bool) : Bundle.Trivialization SO3 Total.pt where
  toOpenPartialHomeomorph :=
    ((isOpenEmbedding_frame b).toOpenPartialHomeomorph _).symm.trans
      (((isOpenEmbedding_lift b).prodMap IsOpenEmbedding.id).toOpenPartialHomeomorph _)
  baseSet := range (lift b)
  open_baseSet := (isOpenEmbedding_lift b).isOpen_range
  source_eq := by
    ext x
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
      Set.mem_preimage]
    exact mem_range_frame
  target_eq := by
    ext x
    simp [Set.range_prodMap]
  proj_toFun x hx := by
    obtain ⟨p, rfl⟩ : x ∈ range (frame b) := by simpa using hx.1
    change lift b ((IsOpenEmbedding.toOpenPartialHomeomorph (frame b)
      (isOpenEmbedding_frame b)).symm (frame b p)).1 = _
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rfl

theorem trivialization_frame (b : Bool) (p : ℝ⁴ × SO3) :
    trivialization b (frame b p) = (lift b p.1, p.2) := by
  change Prod.map (lift b) id ((IsOpenEmbedding.toOpenPartialHomeomorph (frame b)
    (isOpenEmbedding_frame b)).symm (frame b p)) = _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- The bundle over the double of `ℝ⁴` along the plane. -/
def bundle : SO3Bundle (NonHausdorffDouble (range incl) cover) where
  E := Total
  continuousSMul := by
    refine ⟨continuous_iff_continuousAt.2 fun ⟨k, x⟩ => ?_⟩
    obtain ⟨b, p, rfl⟩ := exists_frame x
    have h : IsOpenEmbedding (Prod.map id (frame b) : SO3ᵐᵒᵖ × _ → SO3ᵐᵒᵖ × Total) :=
      IsOpenEmbedding.id.prodMap (isOpenEmbedding_frame b)
    refine (h.continuousAt_iff (x := (k, p))).1 ?_
    have h' : ((fun x : SO3ᵐᵒᵖ × Total => x.1 • x.2) ∘ Prod.map id (frame b)) =
        fun y : SO3ᵐᵒᵖ × (ℝ⁴ × SO3) => frame b (y.2.1, y.2.2 * y.1.unop) :=
      funext fun y => smul_frame b y.1.unop y.2
    rw [h']
    exact ((isOpenEmbedding_frame b).continuous.comp
      (continuous_snd.fst.prodMk
        (continuous_snd.snd.mul (continuous_unop.comp continuous_fst)))).continuousAt
  proj := Total.pt
  proj_smul _ _ := rfl
  exists_trivialization y := by
    obtain ⟨b, hb⟩ := exists_mem_range_lift y
    refine ⟨trivialization b, hb, fun x hx g => ?_⟩
    rw [(trivialization b).source_eq] at hx
    obtain ⟨p, rfl⟩ := mem_range_frame.2 hx
    rw [smul_frame, trivialization_frame, trivialization_frame]

end InstantonFloer.PlaneSurface
