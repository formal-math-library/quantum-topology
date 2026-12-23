/-
Framed curves in space have classes of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Units
import Canon.Lemmas.HigherFusion.Ribbon.CurveProduct
import Canon.Lemmas.HigherFusion.Ribbon.CurveClassMod
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The class of framed curves in space

The framed `1`-tangles in three dimensions, read in a box, are framed curves in the sense of
`HigherFusion.Ribbon.IsFramedCurve`, which have classes of framed tangles.

## Main definitions

* `FurtherTheorems.FramedCurves.HasClass`: the class of framed curves in space.

## Main statements

* `FurtherTheorems.FramedCurves.exists_hasClass`, `FurtherTheorems.FramedCurves.HasClass.unique`
* `FurtherTheorems.FramedCurves.HasClass.of_isIsotopic`: isotopic tangles have the same class.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

/-- The word on a face, from the points in increasing order. -/
theorem faceSigns_eq_of_strictMono {S : Set EuclideanThree} {v : EuclideanThree → EuclideanThree}
    {h : ℝ}
    {w : List Bool} {x : Fin w.length → EuclideanThree} (hS : S ∩ {x | height x = h} = range x)
    (hx : StrictMono fun i => (toBox (x i)).1) (hv : ∀ i, decide (height (v (x i)) < 0) = w.get i) :
    faceSigns S v h = w := by
  classical
  have hfin : (S ∩ {x | height x = h}).Finite := hS ▸ finite_range x
  rw [faceSigns, dif_pos hfin]
  set l : List (Lex (ℝ × Bool)) := List.ofFn fun i => toLex ((toBox (x i)).1, w.get i)
  have hl : l.Pairwise (· < ·) := List.pairwise_ofFn.2 fun i j hij =>
    Prod.Lex.toLex_lt_toLex.2 (.inl (hx hij))
  have h1 :
    (hfin.toFinset.image fun x => toLex ((toBox x).1, decide (height (v x) < 0))) = l.toFinset := by
    ext p
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, hS, List.mem_toFinset, l, List.mem_ofFn']
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [hv]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, by rw [hv]⟩
  rw [h1, (List.toFinset_sort _ (hl.imp ne_of_lt)).2 (hl.imp le_of_lt), List.map_ofFn]
  exact List.ofFn_get w

end HigherFusion.Ribbon

namespace FurtherTheorems

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] {T : Set (E × ℝ)} {f : E × ℝ → ι → E} {y : E × ℝ} {e : E}

/-- The tangent vectors of the curves are those that are orthogonal to the normal vectors. -/
theorem IsFramedAt.isTangent_iff (h : IsFramedAt T f y)
    (hι : Fintype.card ι + 1 = Module.finrank ℝ E) :
    IsTangent T y (e, 0) ↔ ∀ j, ⟪f y j, e⟫ = 0 := by
  refine ⟨fun he j => h.inner_eq_zero j he, fun he => ?_⟩
  obtain ⟨x, u⟩ := y
  rw [← h.mem_tangentSpace_iff]
  obtain ⟨c, F, hc, hF, hF', hd⟩ := h.exists_localEquation
  have h1 : tangentSpace {x | (x, u) ∈ T} x = (Submodule.span ℝ (range (f (x, u))))ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.le_orthogonal_iff_le_orthogonal, Submodule.span_le]
      rintro _ ⟨j, rfl⟩ e he
      rw [real_inner_comm]
      exact h.inner_eq_zero j (h.mem_tangentSpace_iff.1 he)
    · have h2 := hF'.finrank_ker_add
      have h3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (range (f (x, u))))
      rw [tangentSpace_eq_ker hF' h.mem]
      rw [finrank_span_eq_card h.linearIndependent] at h3
      simp only [Module.finrank_prod, Module.finrank_self] at hc h2 h3 ⊢
      omega
  rw [h1, Submodule.mem_orthogonal]
  refine fun v hv => Submodule.span_induction (p := fun v _ => ⟪v, e⟫ = 0) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hv
  rintro _ ⟨j, rfl⟩
  exact he j

/-- The space of dimension three. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The vector product. -/
def cross (a b : Space) : Space := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

theorem inner_left_cross (a b : Space) : ⟪a, cross a b⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact dot_self_cross a.ofLp b.ofLp

theorem inner_right_cross (a b : Space) : ⟪b, cross a b⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact dot_cross_self a.ofLp b.ofLp

theorem cross_ne_zero {a b : Space} (h : LinearIndependent ℝ ![a, b]) : cross a b ≠ 0 := by
  intro h0
  refine (crossProduct_ne_zero_iff_linearIndependent (v := a.ofLp) (w := b.ofLp)).2 ?_
    ((WithLp.toLp_injective 2).eq_iff' rfl |>.1 h0)
  have := h.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
  have e : (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![a, b] = ![a.ofLp, b.ofLp] := by
    funext i
    fin_cases i <;> rfl
  exact e ▸ this

theorem continuous_cross : Continuous fun q : Space × Space => cross q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp [cross_apply] <;> fun_prop

namespace FramedCurves

open HigherFusion.Ribbon (EuclideanThree toBox endVector slice IsBoxFamily IsFibreField
  IsFramingField)

/-- The point of the cube with the coordinates of a box. -/
def toCube (x : Space) : EuclideanSpace ℝ (Fin (1 + 2)) := !₂[(1 - x 1) / 2, x 0, x 2]

/-- A normal vector in the cube, read in the box. -/
def boxVec (g : EuclideanSpace ℝ (Fin (1 + 2))) : Space :=
  !₂[g 1, -(g 0) / 2, g 2]

@[simp]
theorem toCube_depth (x : Space) : toCube x (depth 0) = (1 - x 1) / 2 := rfl

@[simp]
theorem toCube_row (x : Space) : toCube x row = x 0 := rfl

@[simp]
theorem toCube_height (x : Space) : toCube x FramedCurves.height = x 2 := rfl

theorem contDiff_toCube : ContDiff ℝ ∞ toCube := by
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).div_const 2
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

variable {a b : List Bool} {T : Set (EuclideanSpace ℝ (Fin (1 + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ → Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2))}

/-- A family read in the box. -/
def boxSet (T : Set (EuclideanSpace ℝ (Fin (1 + 2)) × ℝ)) : Set (Space × ℝ) :=
  {y | (toCube y.1, y.2) ∈ T}

/-- The bases of a family read in the box. -/
def boxFrame (f : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ → Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2)))
    (y : Space × ℝ) (j : Fin 2) : Space :=
  boxVec (f (toCube y.1, y.2) j)

theorem isFramedAt_box {y : Space × ℝ} (h : IsFramedAt T f (toCube y.1, y.2)) :
    IsFramedAt (boxSet T) (boxFrame f) y := by
  let Ψ : Space × ℝ → Space := fun y => toCube y.1
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_toCube.comp contDiff_fst
  have hd : ∀ y w, fderiv ℝ Ψ y (w, 0) = !₂[-(w 1) / 2, w 0, w 2] := fun y w => by
    have h1 : HasDerivAt (fun t : ℝ => (y.1 + t • w, y.2)) (w, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y.1
    have h2 : HasDerivAt (fun t : ℝ => Ψ (y.1 + t • w, y.2)) (fderiv ℝ Ψ y (w, 0)) 0 := by
      have := (hΨ.differentiable (by simp) (y.1 + (0 : ℝ) • w, y.2)).hasFDerivAt.comp_hasDerivAt 0
        h1
      simpa [Function.comp_def] using this
    refine h2.unique ?_
    have h3 : (fun t : ℝ => Ψ (y.1 + t • w, y.2)) = fun t =>
      Ψ y + t • !₂[-(w 1) / 2, w 0, w 2] := by
      funext t
      ext i
      fin_cases i <;> simp [Ψ, toCube]
      ring
    rw [h3]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const !₂[-(w 1) / 2, w 0, w 2]).const_add (Ψ y)
  have h1 := IsFramedAt.preimage (E := Space) (T := T) (f := f) (y := y) hΨ contDiff_id h fun w =>
    ⟨!₂[w 1, -2 * w 0, w 2], 0, fun d F _ => by rw [Prod.mk_zero_zero, map_zero], ?_⟩
  · refine h1.congr isOpen_univ trivial rfl fun z _ => funext fun j => ext_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change _ = ⟪fderiv ℝ Ψ z (w, 0), f (toCube z.1, z.2) j⟫
    rw [hd]
    simp only [boxFrame, boxVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    simp
    ring
  · rw [hd]
    ext i
    fin_cases i <;> simp

theorem boxVec_signFrame (s : Bool) : boxVec (signFrame s 0) = !₂[0, -1 / 2, 0] ∧
    boxVec (signFrame s 1) = !₂[bif s then 1 else -1, 0, 0] := by
  have h0 : (signFrame s 0 : EuclideanSpace ℝ (Fin (1 + 2))) = EuclideanSpace.single 0 1 :=
    signFrame_depth s 0
  have h1 : (signFrame s 1 : EuclideanSpace ℝ (Fin (1 + 2))) =
    (bif s then 1 else -1 : ℝ) • EuclideanSpace.single 1 1 := signFrame_row s
  rw [h0, h1]
  constructor <;> ext i <;> fin_cases i <;> simp [boxVec]

/-- The tangent field of a family in the box. -/
def boxTangent
    (f : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ → Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2)))
    (y : Space × ℝ) : Space :=
  (-2 : ℝ) • cross (boxFrame f y 0) (boxFrame f y 1)

/-- The framing field of a family in the box. -/
def boxFraming
    (f : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ → Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2)))
    (y : Space × ℝ) : Space :=
  (2 : ℝ) • boxFrame f y 0

theorem box_of_signFrame {y : Space × ℝ} {s : Bool} (h : f (toCube y.1, y.2) = signFrame s) :
    boxTangent f y = !₂[0, 0, bif s then -1 else 1] ∧ boxFraming f y = endVector := by
  obtain ⟨h0, h1⟩ := boxVec_signFrame s
  have e0 : boxFrame f y 0 = !₂[0, -1 / 2, 0] := by rw [boxFrame, h, ← h0]
  have e1 : boxFrame f y 1 = !₂[bif s then 1 else -1, 0, 0] := by rw [boxFrame, h, ← h1]
  constructor
  · rw [boxTangent, e0, e1, cross]
    ext i
    fin_cases i <;> simp [cross_apply]
    cases s <;> norm_num
  · rw [boxFraming, e0]
    refine toBox.injective ?_
    rw [HigherFusion.Ribbon.toBox_endVector, map_smul]
    change (2 : ℝ) • ((0 : ℝ), (-1 / 2 : ℝ), (0 : ℝ)) = _
    norm_num

/-- The part of a family with heights between `-1` and `2`, read in the box. -/
def boxPart (T : Set (EuclideanSpace ℝ (Fin (1 + 2)) × ℝ)) : Set (Space × ℝ) :=
  boxSet T ∩ {y | HigherFusion.Ribbon.height y.1 ∈ Ioo (-1 : ℝ) 2}

theorem isFramedAt_boxPart (h : IsFamily a b T f) {y : Space × ℝ} (hy : y ∈ boxPart T) :
    IsFramedAt (boxPart T) (boxFrame f) y := by
  refine (isFramedAt_box (h.framed _ hy.1)).congr
    (W := {y | HigherFusion.Ribbon.height y.1 ∈ Ioo (-1 : ℝ) 2})
    (isOpen_Ioo.preimage (HigherFusion.Ribbon.height.continuous.comp continuous_fst)) hy.2 ?_
    fun _ _ => rfl
  rw [boxPart, inter_assoc, inter_self]

/-- At the faces the curves of a family are vertical. -/
theorem IsFamily.exists_signFrame (h : IsFamily a b T f) {y : Space × ℝ} (hy : y ∈ boxSet T)
    (hh : HigherFusion.Ribbon.height y.1 ∉ Ioo (0 : ℝ) 1) :
    y.1 1 = 0 ∧ ∃ s, f (toCube y.1, y.2) = signFrame s := by
  have key : ∀ {s : Set ℝ} {w : List Bool},
    IsStandard {x | (x, y.2) ∈ T} (fun x => f (x, y.2)) s w →
      toCube y.1 FramedCurves.height ∈ s → y.1 1 = 0 ∧ ∃ s, f (toCube y.1, y.2) = signFrame s := by
    rintro s w ⟨l, -, -, hl⟩ hs
    obtain ⟨p, hp, e⟩ := (hl _ hs).1.1 hy
    refine ⟨?_, _, (hl _ hs).2 p hp e⟩
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x (depth 0)) e
    simp only [toCube_depth, place_depth] at this
    linarith
  rcases not_and_or.1 hh with h0 | h0
  · exact key (h.bottom y.2) (not_lt.1 h0)
  · exact key (h.top y.2) (not_lt.1 h0)

theorem finrank_space : Fintype.card (Fin 2) + 1 = Module.finrank ℝ Space := by simp

theorem isTangent_boxPart_iff (h : IsFamily a b T f) {y : Space × ℝ} (hy : y ∈ boxPart T)
    {e : Space} :
    IsTangent (boxPart T) y (e, 0) ↔ ⟪boxFrame f y 0, e⟫ = 0 ∧ ⟪boxFrame f y 1, e⟫ = 0 := by
  rw [(isFramedAt_boxPart h hy).isTangent_iff finrank_space]
  exact Fin.forall_fin_two

theorem linearIndependent_boxFrame (h : IsFamily a b T f) {y : Space × ℝ} (hy : y ∈ boxPart T) :
    LinearIndependent ℝ ![boxFrame f y 0, boxFrame f y 1] := by
  have e : ![boxFrame f y 0, boxFrame f y 1] = boxFrame f y := by
    funext i
    fin_cases i <;> rfl
  exact e ▸ (isFramedAt_boxPart h hy).linearIndependent

theorem isFibreField_box (h : IsFamily a b T f) : IsFibreField (boxPart T) (boxTangent f) := by
  refine ⟨fun y hy => ?_, fun y hy => ⟨smul_ne_zero (by norm_num)
    (cross_ne_zero (linearIndependent_boxFrame h hy)), (isTangent_boxPart_iff h hy).2 ⟨?_, ?_⟩⟩⟩
  · have h1 := continuousWithinAt_pi.1 (isFramedAt_boxPart h hy).continuousWithinAt
    exact (continuous_cross.continuousAt.comp_continuousWithinAt ((h1 0).prodMk (h1 1))).const_smul
      (-2 : ℝ)
  · rw [boxTangent, real_inner_smul_right, inner_left_cross, mul_zero]
  · rw [boxTangent, real_inner_smul_right, inner_right_cross, mul_zero]

theorem boxFraming_ne_smul (h : IsFamily a b T f) {y : Space × ℝ} (hy : y ∈ boxPart T) (t : ℝ) :
    boxFraming f y ≠ t • boxTangent f y := fun e => by
  have h1 : ⟪boxFrame f y 0, boxFraming f y⟫ = 0 := by
    rw [e, boxTangent, real_inner_smul_right, real_inner_smul_right, inner_left_cross, mul_zero,
      mul_zero]
  rw [boxFraming, real_inner_smul_right, mul_eq_zero, inner_self_eq_zero] at h1
  have h2 := (linearIndependent_boxFrame h hy).ne_zero 0
  exact h2 (h1.resolve_left two_ne_zero)

theorem isFramingField_box (h : IsFamily a b T f) :
    IsFramingField (boxPart T) 1 (boxTangent f) (boxFraming f) where
  continuousOn y hy :=
    (continuousWithinAt_pi.1 (isFramedAt_boxPart h hy).continuousWithinAt 0).const_smul (2 : ℝ)
  normal y hy _ t := boxFraming_ne_smul h hy t
  at_faces y hy hh := by
    obtain ⟨-, s, hs⟩ := h.exists_signFrame hy.1 (by rcases hh with e | e <;> simp [e])
    exact (box_of_signFrame hs).2

theorem mem_Ioo_of_boxSet (h : IsFamily a b T f) {y : Space × ℝ} (hy : y ∈ boxSet T) :
    y.1 0 ∈ Ioo (0 : ℝ) 1 ∧ y.1 1 ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : toCube y.1 (depth 0) ∈ Ioo (0 : ℝ) 1 := h.mem_Ioo _ hy 0
  have h1 : toCube y.1 row ∈ Ioo (0 : ℝ) 1 := h.mem_Ioo _ hy 1
  rw [toCube_depth] at h0
  exact ⟨h1, by linarith [h0.2], by linarith [h0.1]⟩

theorem isBoxFamily_box (h : IsFamily a b T f) : IsBoxFamily (boxPart T) 1 1 (-1) 2 where
  lt_left := by norm_num
  lt := zero_lt_one
  lt_right := by norm_num
  mem_range y hy := hy.2
  submersion y hy := (isFramedAt_boxPart h hy).submersive
  proper c' d' p q hc hd := by
    have hcl : IsClosed (boxSet T) := h.isClosed.preimage
      ((contDiff_toCube.continuous.comp continuous_fst).prodMk continuous_snd)
    have e : boxPart T ∩ (HigherFusion.Ribbon.height ⁻¹' Icc c' d') ×ˢ Icc p q =
        boxSet T ∩ (HigherFusion.Ribbon.height ⁻¹' Icc c' d') ×ˢ Icc p q := by
      ext y
      refine ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, ?_⟩, hy.2⟩⟩
      exact ⟨hc.trans_le hy.2.1.1, hy.2.1.2.trans_lt hd⟩
    rw [e]
    have hK : IsCompact ((WithLp.toLp 2 '' univ.pi fun _ : Fin 3 => Icc (min (-1) c') (max 1 d')) ×ˢ
        Icc p q : Set (Space × ℝ)) :=
      ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)).prod
      isCompact_Icc
    refine hK.of_isClosed_subset (hcl.inter
      ((isClosed_Icc.preimage HigherFusion.Ribbon.height.continuous).prod isClosed_Icc)) fun y hy =>
        ⟨⟨y.1.ofLp, fun i _ => ?_, rfl⟩, hy.2.2⟩
    obtain ⟨h0, h1⟩ := mem_Ioo_of_boxSet h hy.1
    have h2 : y.1 2 ∈ Icc c' d' := hy.2.1
    fin_cases i
    · exact ⟨(min_le_left _ _).trans (le_trans (by norm_num) h0.1.le), le_max_of_le_left h0.2.le⟩
    · exact ⟨(min_le_left _ _).trans h1.1.le, le_max_of_le_left h1.2.le⟩
    · exact ⟨min_le_of_right_le h2.1, le_max_of_le_right h2.2⟩
  regular y hy hh := by
    obtain ⟨-, s, hs⟩ := h.exists_signFrame hy.1 hh
    obtain ⟨-, k, F, hk, hF, -, honto⟩ := (isFramedAt_boxPart h hy).submersive
    refine ⟨hy, k, F, hk, hF, fun _ _ => trivial, fun t _ => ?_⟩
    obtain ⟨e, he, he2⟩ := honto t.2 trivial
    have h1 : IsTangent (boxPart T) y (!₂[0, 0, t.1 - HigherFusion.Ribbon.height e.1], 0) := by
      obtain ⟨h0, h1⟩ := boxVec_signFrame s
      rw [isTangent_boxPart_iff h hy, boxFrame, boxFrame, hs, h0, h1]
      constructor <;> simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    refine ⟨e + (!₂[0, 0, t.1 - HigherFusion.Ribbon.height e.1], 0), by
      rw [map_add, he, h1 k F hF, add_zero], Prod.ext ?_ ?_⟩
    · change e.1 2 + (t.1 - e.1 2) = t.1
      ring
    · change e.2 + 0 = t.2
      rw [add_zero]
      exact he2
  width_pos := one_pos
  inside y hy _ := mem_Ioo_of_boxSet h hy.1
  on_line y hy hh := (h.exists_signFrame hy.1 (by rcases hh with e | e <;> simp [e])).1

theorem faceSigns_box {u t : ℝ} {s : Set ℝ} {w : List Bool} {p : Fin w.length → ℝ}
    (hp : StrictMono p)
    (h : Runs {x | (x, u) ∈ T} (fun x => f (x, u)) s w p) (ht : t ∈ s) (ht' : t ∈ Ioo (-1 : ℝ) 2) :
    HigherFusion.Ribbon.faceSigns (slice (boxPart T) u) (fun x => boxTangent f (x, u)) t = w := by
  have hplace : ∀ {x : Space} {r : ℝ}, toCube x = place r (toCube x FramedCurves.height) ↔
      x = !₂[r, 0, x 2] := fun {x r} => by
    constructor
    · intro e
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x (depth 0)) e
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x row) e
      simp only [toCube_depth, place_depth, toCube_row, place_row] at h0 h1
      ext i
      fin_cases i
      · exact h1
      · change x 1 = 0
        linarith
      · rfl
    · intro e
      refine ext_coords (by simp) ?_ fun j => ?_
      · rw [place_row, toCube_row, e]
        rfl
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [place_depth, toCube_depth, e]
        change (1 - (0 : ℝ)) / 2 = 1 / 2
        norm_num
  refine HigherFusion.Ribbon.faceSigns_eq_of_strictMono (x := fun i => !₂[p i, 0, t]) ?_ hp fun i =>
    ?_
  · ext x
    constructor
    · rintro ⟨hx, hxt⟩
      have hx2 : x 2 = t := hxt
      obtain ⟨i, hi⟩ := (h (toCube x) (by rw [toCube_height, hx2]; exact ht)).1.1 hx.1
      exact ⟨i, ((hplace.1 hi).trans (by rw [hx2])).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(h _ ht).1.2 ⟨i, hplace.2 rfl⟩, ht'⟩, rfl⟩
  · have h1 := (h (toCube !₂[p i, 0, t]) ht).2 i (hplace.2 rfl)
    rw [(box_of_signFrame (y := (!₂[p i, 0, t], u)) h1).1]
    change decide ((bif w.get i then -1 else 1 : ℝ) < 0) = _
    cases w.get i <;> norm_num

/-- The class of framed tangles of a framed tangle in the cube. -/
def HasClass (M : FramedCurves 1 a b) (g : TangleB.FramedHom a b) : Prop :=
  HigherFusion.Ribbon.IsCurveClass (slice (boxPart M.still) 0) 1 1
    (fun x => boxTangent (fun y => M.frameAt y.1) (x, 0))
    (fun x => boxFraming (fun y => M.frameAt y.1) (x, 0)) g

variable {M N : FramedCurves 1 a b} {g g' : TangleB.FramedHom a b} {u : ℝ}

theorem Has.isCurveClass_iff (hM : Has T f u M) :
    HigherFusion.Ribbon.IsCurveClass (slice (boxPart T) u) 1 1 (fun x => boxTangent f (x, u))
      (fun x => boxFraming f (x, u)) g ↔ M.HasClass g := by
  have hS : slice (boxPart T) u = slice (boxPart M.still) 0 := by
    ext x
    exact and_congr_left fun _ => hM.1 _
  have hf : ∀ x ∈ slice (boxPart T) u, f (toCube x, u) = M.frameAt (toCube x) := fun x hx => by
    have h1 := (hM.1 _).1 hx.1
    rw [hM.2 _ h1, M.frameAt_eq h1]
  have hv : ∀ x ∈ slice (boxPart T) u, boxTangent f (x, u) =
      boxTangent (fun y => M.frameAt y.1) (x, 0) ∧ boxFraming f (x, u) =
      boxFraming (fun y => M.frameAt y.1) (x, 0) := fun x hx => by
    simp only [boxTangent, boxFraming, boxFrame, hf x hx, and_self]
  constructor <;> intro h
  · exact h.congr (by rw [hS]) (fun x hx _ => (hv x hx).1) fun x hx _ => (hv x hx).2
  · exact h.congr (by rw [hS]) (fun x hx _ => (hv x (hS ▸ hx)).1.symm) fun x hx _ =>
      (hv x (hS ▸ hx)).2.symm

theorem exists_hasClass (M : FramedCurves 1 a b) : ∃ g, M.HasClass g := by
  have h := M.isFamily_still
  obtain ⟨p, hp, h0⟩ := (h.bottom 0).exists_runs
  obtain ⟨q, hq, h1⟩ := (h.top 0).exists_runs
  have e0 := faceSigns_box (f := fun y => M.frameAt y.1) hp h0 (t := 0) self_mem_Iic (by norm_num)
  have e1 := faceSigns_box (f := fun y => M.frameAt y.1) hq h1 (t := 1) self_mem_Ici (by norm_num)
  obtain ⟨g, hg⟩ := HigherFusion.Ribbon.exists_isCurveClass (isBoxFamily_box h) (isFibreField_box h)
    (isFramingField_box h) (u := 0) (by simp)
  revert g
  rw [e0, e1]
  exact fun g hg => ⟨g, hg⟩

theorem HasClass.unique (h : M.HasClass g) (h' : M.HasClass g') : g = g' :=
  HigherFusion.Ribbon.IsCurveClass.unique ((isBoxFamily_box M.isFamily_still).isFramedCurve
    (isFibreField_box M.isFamily_still) (isFramingField_box M.isFamily_still) 0) h h'

/-- Isotopic tangles have the same class. -/
theorem HasClass.of_isIsotopic (h : M.HasClass g) (hMN : M.IsIsotopic N) : N.HasClass g := by
  obtain ⟨T, f, hT, hM, hN⟩ := hMN.exists_isFamily
  exact hN.isCurveClass_iff.1 (HigherFusion.Ribbon.IsCurveClass.of_family (isBoxFamily_box hT)
    (isFibreField_box hT) (isFramingField_box hT) (hM.isCurveClass_iff.2 h))

end FramedCurves

end FurtherTheorems
