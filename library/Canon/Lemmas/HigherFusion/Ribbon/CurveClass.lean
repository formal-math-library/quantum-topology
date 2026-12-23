import Canon.Lemmas.HigherFusion.Ribbon.PresentationUnique
import Canon.Lemmas.Tangle.FramedClass
import Canon.Lemmas.Tangle.Ribbon.StackingComp

/-!
# The class of a framed curve in a box

A normally framed oriented curve that crosses the two faces of a box on their middle lines has one
class of framed tangles, that of any parametrisation.  Its words are read off the curve, a
deformation of the curve keeps the class, and so does a rescaling of the box.

## Main definitions

* `HigherFusion.Ribbon.IsFramedCurve`: the curves in question.
* `HigherFusion.Ribbon.IsCurveClass`: the class of such a curve.
* `HigherFusion.Ribbon.faceSigns`: the word on a face.

## Main results

* `HigherFusion.Ribbon.IsCurveClass.unique`, `HigherFusion.Ribbon.IsCurveClass.of_family`,
  `HigherFusion.Ribbon.IsCurveClass.rescale`.
-/

open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- A curve with a tangent field and a normal field, the latter with the standard value on the
faces, where the curve crosses them. -/
structure IsFramedCurve (S : Set EuclideanThree) (H : ℝ) (v ν : EuclideanThree → EuclideanThree) :
    Prop where
  tangent : IsTangentField S v
  continuous : ContinuousOn ν S
  normal : ∀ x ∈ S, height x ∈ Icc 0 H → ∀ t : ℝ, ν x ≠ t • v x
  at_faces : ∀ x ∈ S, height x = 0 ∨ height x = H → ν x = endVector ∧ height (v x) ≠ 0

/-- The class `f` is the class of the framed curve. -/
def IsCurveClass (S : Set EuclideanThree) (W H : ℝ) (v ν : EuclideanThree → EuclideanThree)
    {a b : List Bool} (f : FramedHom a b) : Prop :=
  ∃ (m n : ℕ) (T : FramedTangleB m n), IsPresentation T S W H v ν ∧ f.IsClassOf T

/-- The signs of the points of a curve at a height, from left to right; downwards is `true`. -/
def faceSigns (S : Set EuclideanThree) (v : EuclideanThree → EuclideanThree) (h : ℝ) :
    List Bool :=
  open Classical in
  if hf : (S ∩ {x | height x = h}).Finite then
    ((hf.toFinset.image fun x => toLex ((toBox x).1, decide (height (v x) < 0))).sort).map
      fun p => (ofLex p).2
  else []

/-- A derivative at a point that a function attains as a minimum to the right is not negative. -/
theorem HasDerivAt.nonneg_of_le_right {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a)
    (h : ∀ᶠ t in 𝓝[>] a, f a ≤ f t) : 0 ≤ f' := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE a)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht hta
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 (le_of_lt hta))

/-- A derivative at a point that a function attains as a minimum to the left is not positive. -/
theorem HasDerivAt.nonpos_of_le_left {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a)
    (h : ∀ᶠ t in 𝓝[<] a, f a ≤ f t) : f' ≤ 0 := by
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsLT_le_nhdsNE a)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht hta
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht) (sub_nonpos.2 (le_of_lt hta))

variable {S S' : Set EuclideanThree} {W H : ℝ} {v ν v' ν' : EuclideanThree → EuclideanThree}
  {a b a' b' : List Bool}

namespace IsPresentation

variable {m n : ℕ} {T : FramedTangleB m n}

/-- The end points on a face are the points of the curve there. -/
theorem exists_endPoint_eq (h : IsPresentation T S W H v ν) {x : EuclideanThree} (hx : x ∈ S)
    (hh : height x = 0 ∨ height x = H) : ∃ e, T.endPoint e = toBox x := by
  have hm : toBox x ∈ T.carrier := by
    rw [h.carrier_eq]
    refine mem_image_of_mem _ ⟨hx, ?_⟩
    have := h.height_eq ▸ T.height_pos
    rcases hh with hh | hh <;> rw [mem_preimage, hh] <;> constructor <;> linarith
  have hnot : toBox x ∉ openBox T.width T.height := fun hb => by
    obtain ⟨-, -, -, -, h1, h2⟩ := hb
    rw [toBox_snd_snd] at h1 h2
    rcases hh with hh | hh <;> rw [hh] at h1 h2
    · exact lt_irrefl 0 h1
    · exact lt_irrefl H (h.height_eq ▸ h2)
  rcases hm with hm | hm
  · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hm
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨(i, false), by rw [← e, ← h0]; rfl⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact ⟨(i, true), by rw [← e, h1]; rfl⟩
    exact absurd (e ▸ T.arc_mem_openBox i t ⟨h0, h1⟩) hnot
  · obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
    exact absurd (e ▸ T.circle_mem_openBox j t) hnot

/-- An end point lies on the curve, on a face. -/
theorem endPoint_mem (h : IsPresentation T S W H v ν) (e : Fin m × Bool) :
    toBox.symm (T.endPoint e) ∈ S ∧ (height (toBox.symm (T.endPoint e)) = 0 ∨
      height (toBox.symm (T.endPoint e)) = H) := by
  refine ⟨(h.arc_mem e.1 (by cases e.2 <;> simp)).1, ?_⟩
  obtain ⟨-, -, -, he⟩ := T.endPoint_mem_endLines e
  rwa [← toBox_snd_snd, toBox.apply_symm_apply, ← h.height_eq]

/-- The sign of an end point is that of the height of the tangent vector. -/
theorem endSign_eq (h : IsPresentation T S W H v ν) (hS : IsFramedCurve S H v ν)
    (e : Fin m × Bool) :
    T.endSign e = decide (height (v (toBox.symm (T.endPoint e))) < 0) := by
  classical
  obtain ⟨i, s⟩ := e
  set t₀ : ℝ := if s then 1 else 0
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by cases s <;> simp [t₀]
  obtain ⟨r, hr, hd⟩ := h.arc_velocity hS.tangent i ht₀
  set z := height (v (toBox.symm (T.arc i t₀)))
  have hz : z ≠ 0 := (hS.at_faces _ (h.endPoint_mem (i, s)).1 (h.endPoint_mem (i, s)).2).2
  have hdz : HasDerivAt (fun t => (T.arc i t).2.2) (r * z) t₀ := by
    have hd' : HasDerivAt (T.arc i) (r • toBox (v (toBox.symm (T.arc i t₀)))) t₀ :=
      hd ▸ ((T.arc_contDiff i).differentiable (by simp) t₀).hasDerivAt
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t₀ hd').congr_deriv
      (by simp [z, toBox_snd_snd])
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (T.arc i t).2.2 ∧ (T.arc i t).2.2 < T.height := fun t ht =>
    (T.arc_mem_openBox i t ht).2.2.2.2
  have hev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hev1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  show xor s (decide (T.IsTopEnd (i, s))) = decide (z < 0)
  by_cases htop : T.IsTopEnd (i, s)
  · have hend : (T.arc i t₀).2.2 = T.height := htop
    cases s
    · have h1 := HasDerivAt.nonneg_of_le_right hdz.neg (hev0.mono fun t ht => by
        show -(T.arc i t₀).2.2 ≤ -(T.arc i t).2.2
        linarith [(hin t ht).2])
      simp [htop, show z < 0 from lt_of_le_of_ne (by nlinarith) hz]
    · have h1 := HasDerivAt.nonpos_of_le_left hdz.neg (hev1.mono fun t ht => by
        show -(T.arc i t₀).2.2 ≤ -(T.arc i t).2.2
        linarith [(hin t ht).2])
      simp [htop, show ¬ z < 0 from not_lt.2 (by nlinarith)]
  · have hend : (T.arc i t₀).2.2 = 0 := (T.not_isTopEnd_iff _).1 htop
    cases s
    · have h1 := HasDerivAt.nonneg_of_le_right hdz (hev0.mono fun t ht => by
        show (T.arc i t₀).2.2 ≤ _
        linarith [(hin t ht).1])
      simp [htop, show ¬ z < 0 from not_lt.2 (by nlinarith)]
    · have h1 := HasDerivAt.nonpos_of_le_left hdz (hev1.mono fun t ht => by
        show (T.arc i t₀).2.2 ≤ _
        linarith [(hin t ht).1])
      simp [htop, show z < 0 from lt_of_le_of_ne (by nlinarith) hz]

/-- The words of a presentation are those of the curve. -/
theorem hasEnds (h : IsPresentation T S W H v ν) (hS : IsFramedCurve S H v ν) :
    T.HasEnds (faceSigns S v 0) (faceSigns S v H) := by
  classical
  have hH : 0 < H := h.height_eq ▸ T.height_pos
  have key : ∀ top : Bool, T.faceWord top = faceSigns S v (if top then H else 0) := by
    intro top
    have hface : ∀ x, x ∈ S ∩ {x | height x = if top then H else 0} ↔
        ∃ e, (T.IsTopEnd e ↔ top = true) ∧ toBox.symm (T.endPoint e) = x := by
      have hiff : ∀ e, height (toBox.symm (T.endPoint e)) = H ↔ T.IsTopEnd e := fun e => by
        rw [← toBox_snd_snd, toBox.apply_symm_apply, ← h.height_eq]
        rfl
      refine fun x => ⟨?_, ?_⟩
      · rintro ⟨hx, hxh⟩
        have hxh' : height x = 0 ∨ height x = H := by
          cases top
          · exact .inl hxh
          · exact .inr hxh
        obtain ⟨e, he⟩ := h.exists_endPoint_eq hx hxh'
        have he' : toBox.symm (T.endPoint e) = x := by rw [he, toBox.symm_apply_apply]
        refine ⟨e, ?_, he'⟩
        rw [← hiff, he', show height x = _ from hxh]
        cases top <;> simp [hH.ne]
      · rintro ⟨e, he, rfl⟩
        refine ⟨(h.endPoint_mem e).1, ?_⟩
        show height _ = _
        rcases (h.endPoint_mem e).2 with h0 | h1
        · cases top
          · exact h0
          · exact absurd (((hiff e).2 (he.2 rfl)).symm.trans h0) hH.ne'
        · cases top
          · exact absurd (he.1 ((hiff e).1 h1)) (by simp)
          · exact h1
    have hfin : (S ∩ {x | height x = if top then H else 0}).Finite :=
      (Set.finite_range fun e => toBox.symm (T.endPoint e)).subset fun x hx => by
        obtain ⟨e, -, rfl⟩ := (hface x).1 hx
        exact mem_range_self e
    rw [faceSigns, dif_pos hfin]
    refine congrArg (fun s : Finset (Lex (ℝ × Bool)) => s.sort.map fun p => (ofLex p).2) ?_
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨_, (hface _).2 ⟨e, he, rfl⟩, by rw [toBox.apply_symm_apply, ← h.endSign_eq hS]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, he, rfl⟩ := (hface x).1 hx
      exact ⟨e, he, by rw [toBox.apply_symm_apply, ← h.endSign_eq hS]⟩
  exact ⟨key false, key true⟩

/-- Every presentation is a member of the class of the curve. -/
theorem isClassOf (h : IsPresentation T S W H v ν) (hS : IsFramedCurve S H v ν)
    {f : FramedHom a b} (hf : IsCurveClass S W H v ν f) : f.IsClassOf T := by
  obtain ⟨m', n', T', h', hT'⟩ := hf
  obtain ⟨rfl, rfl⟩ := h'.counts_eq h
  exact hT'.of_freeEndIsotopic (h'.fixedEndIsotopic h hS.tangent hS.continuous
    fun x hx hf => (hS.at_faces x hx hf).1).isotopic.freeEndIsotopic

/-- A presentation depends only on the part of the curve and the fields in the slab. -/
theorem congr (h : IsPresentation T S W H v ν)
    (hS : S ∩ height ⁻¹' Icc 0 H = S' ∩ height ⁻¹' Icc 0 H)
    (hv : ∀ x ∈ S, height x ∈ Icc 0 H → v x = v' x)
    (hν : ∀ x ∈ S, height x ∈ Icc 0 H → ν x = ν' x) : IsPresentation T S' W H v' ν' where
  width_eq := h.width_eq
  height_eq := h.height_eq
  carrier_eq := hS ▸ h.carrier_eq
  arc_forward i t ht := by
    rw [← hv _ (h.arc_mem i ht).1 (h.arc_mem i ht).2]
    exact h.arc_forward i t ht
  circle_forward j t := by
    rw [← hv _ (h.circle_mem j t).1 (h.circle_mem j t).2]
    exact h.circle_forward j t
  arc_frame i t ht := by
    rw [← hν _ (h.arc_mem i ht).1 (h.arc_mem i ht).2]
    exact h.arc_frame i t ht
  circle_frame j t := by
    rw [← hν _ (h.circle_mem j t).1 (h.circle_mem j t).2]
    exact h.circle_frame j t

end IsPresentation

namespace IsCurveClass

/-- A framed curve has one class. -/
theorem unique (hS : IsFramedCurve S H v ν) {f f' : FramedHom a b}
    (hf : IsCurveClass S W H v ν f) (hf' : IsCurveClass S W H v ν f') : f = f' := by
  obtain ⟨m, n, T, h, hT⟩ := hf
  exact hT.eq (h.isClassOf hS hf')

/-- The words of the class are those of the curve. -/
theorem words (hS : IsFramedCurve S H v ν) {f : FramedHom a b}
    (hf : IsCurveClass S W H v ν f) : a = faceSigns S v 0 ∧ b = faceSigns S v H := by
  obtain ⟨m, n, T, h, ⟨hT, -⟩⟩ := hf
  exact ⟨hT.1.symm.trans (h.hasEnds hS).1, hT.2.symm.trans (h.hasEnds hS).2⟩

/-- The class depends only on the part of the curve and the fields in the slab. -/
theorem congr {f : FramedHom a b} (hf : IsCurveClass S W H v ν f)
    (hS : S ∩ height ⁻¹' Icc 0 H = S' ∩ height ⁻¹' Icc 0 H)
    (hv : ∀ x ∈ S, height x ∈ Icc 0 H → v x = v' x)
    (hν : ∀ x ∈ S, height x ∈ Icc 0 H → ν x = ν' x) : IsCurveClass S' W H v' ν' f := by
  obtain ⟨m, n, T, h, hT⟩ := hf
  exact ⟨m, n, T, h.congr hS hv hν, hT⟩

end IsCurveClass

section Family

variable {M : Set (EuclideanThree × ℝ)} {c d : ℝ} {w μ : EuclideanThree × ℝ → EuclideanThree}

/-- The members of a family of framed curves in a box are framed curves. -/
theorem IsBoxFamily.isFramedCurve (hM : IsBoxFamily M W H c d) (hw : IsFibreField M w)
    (hμ : IsFramingField M H w μ) (u : ℝ) :
    IsFramedCurve (slice M u) H (fun x => w (x, u)) fun x => μ (x, u) := by
  have hv := hM.toIsCurveFamily.isTangentField_slice hw u
  refine ⟨hv, hμ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx => hx, fun x hx hh => hμ.normal _ hx hh, fun x hx hh => ⟨hμ.at_faces _ hx hh, ?_⟩⟩
  intro h0
  have hout : height x ∉ Ioo 0 H := by
    rcases hh with e | e <;> rw [e] <;> simp
  obtain ⟨-, k, F, hk, hF, -, honto⟩ := hM.toIsCurveFamily.slice_regular hx hout
  obtain ⟨hv0, k', F', hk', hF', hFv⟩ := hv.2 x hx
  obtain ⟨e, he, he'⟩ := honto 1 trivial
  have hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ F x).toLinearMap) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F x).toLinearMap
    rw [LinearMap.range_eq_top.2 hF.2.1, finrank_top, Module.finrank_fin_fun] at h1
    omega
  have hk : w (x, u) ∈ LinearMap.ker (fderiv ℝ F x).toLinearMap :=
    (hF'.ker_fderiv_eq hF hx).le (LinearMap.mem_ker.2 hFv)
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (x := (⟨w (x, u), hk⟩ : LinearMap.ker (fderiv ℝ F x).toLinearMap))
    (fun e => hv0 (congrArg Subtype.val e)) ⟨e, LinearMap.mem_ker.2 he⟩
  have hre : height e = r * height (w (x, u)) := by
    rw [← show r • w (x, u) = e from congrArg Subtype.val hr, map_smul, smul_eq_mul]
  have h1 : height e = 1 := he'
  rw [hre, h0, mul_zero] at h1
  exact zero_ne_one h1

variable (hM : IsBoxFamily M W H c d) (hw : IsFibreField M w) (hμ : IsFramingField M H w μ)
include hM hw hμ

/-- Every member over `[0, 1]` has a class. -/
theorem exists_isCurveClass {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ f : FramedHom (faceSigns (slice M u) (fun x => w (x, u)) 0)
      (faceSigns (slice M u) (fun x => w (x, u)) H),
      IsCurveClass (slice M u) W H (fun x => w (x, u)) (fun x => μ (x, u)) f := by
  obtain ⟨m, n, F, -, hP⟩ := exists_framedTangle_family hM hw hμ
  obtain ⟨s, -, rfl⟩ := intermediate_value_Icc zero_le_one
    (Real.smoothTransition.continuous.continuousOn) (by simpa using hu)
  exact ⟨FramedHom.mk (F s) ((hP s).hasEnds (hM.isFramedCurve hw hμ _)), m, n, F s, hP s,
    FramedHom.isClassOf_mk _ _⟩

/-- **Deformation invariance.**  The class of the member over `0` is that of the member over
`1`. -/
theorem IsCurveClass.of_family {f : FramedHom a b}
    (hf : IsCurveClass (slice M 0) W H (fun x => w (x, 0)) (fun x => μ (x, 0)) f) :
    IsCurveClass (slice M 1) W H (fun x => w (x, 1)) (fun x => μ (x, 1)) f := by
  obtain ⟨m, n, F, hF, hP⟩ := exists_framedTangle_family hM hw hμ
  have h0 := hP 0
  have h1 := hP 1
  rw [Real.smoothTransition.zero] at h0
  rw [Real.smoothTransition.one] at h1
  exact ⟨m, n, F 1, h1, (h0.isClassOf (hM.isFramedCurve hw hμ 0) hf).of_freeEndIsotopic
    ⟨F 0, .refl _, F, hF, .refl _, .refl _⟩⟩

end Family

/-- Scaling the width and the height. -/
def boxScale (α γ : ℝ) : EuclideanThree →L[ℝ] EuclideanThree :=
  (toBox.symm : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanThree).comp
    (((α • ContinuousLinearMap.id ℝ ℝ).prodMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (γ • ContinuousLinearMap.id ℝ ℝ))).comp
        (toBox : EuclideanThree →L[ℝ] ℝ × ℝ × ℝ))

/-- Scaling read in the box. -/
theorem toBox_boxScale (α γ : ℝ) (x : EuclideanThree) :
    toBox (boxScale α γ x) = (α * (toBox x).1, (toBox x).2.1, γ * (toBox x).2.2) := by
  simp [boxScale, Prod.map]

/-- Scalings compose. -/
theorem boxScale_boxScale (α γ α' γ' : ℝ) (x : EuclideanThree) :
    boxScale α γ (boxScale α' γ' x) = boxScale (α * α') (γ * γ') x := by
  refine toBox.injective ?_
  simp [toBox_boxScale, mul_assoc]

/-- Scaling by one changes nothing. -/
theorem boxScale_one_one (x : EuclideanThree) : boxScale 1 1 x = x :=
  toBox.injective (by simp [toBox_boxScale])

/-- **Rescaling invariance.**  A curve and its scaled image have the same class. -/
theorem IsCurveClass.rescale {f : FramedHom a b} (hf : IsCurveClass S W H v ν f)
    (hv : IsTangentField S v) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    IsCurveClass (boxScale α⁻¹ γ⁻¹ ⁻¹' S) (α * W) (γ * H)
      (fun x => boxScale α γ (v (boxScale α⁻¹ γ⁻¹ x)))
      (fun x => boxScale α γ (ν (boxScale α⁻¹ γ⁻¹ x))) f := by
  obtain ⟨m, n, T, h, hT⟩ := hf
  have hmul : ∀ {α : ℝ}, 0 < α → IsIncrDiffeo fun t : ℝ => α * t := fun {α} hα =>
    ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hα,
      fun y => ⟨y / α, mul_div_cancel₀ y hα.ne'⟩⟩
  set T₁ := T.rescale (fun t => α * t) (fun t => γ * t) (hmul hα) (hmul hγ) (mul_zero α)
    (mul_zero γ)
  have hdmul : ∀ a t : ℝ, deriv (fun t : ℝ => a * t) t = a := fun a t => by simp
  have hinv : ∀ x, boxScale α⁻¹ γ⁻¹ (boxScale α γ x) = x := fun x => by
    rw [boxScale_boxScale, inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hγ.ne', boxScale_one_one]
  have hinv' : ∀ x, boxScale α γ (boxScale α⁻¹ γ⁻¹ x) = x := fun x => by
    rw [boxScale_boxScale, mul_inv_cancel₀ hα.ne', mul_inv_cancel₀ hγ.ne', boxScale_one_one]
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (toBox : EuclideanThree →L[ℝ] ℝ × ℝ × ℝ).comp
      ((boxScale α γ).comp (toBox.symm : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanThree))
  have hL : ∀ p, L p = (α * p.1, p.2.1, γ * p.2.2) := fun p => by
    simp [L, toBox_boxScale]
  have hpt : ∀ p, boxScale α⁻¹ γ⁻¹ (toBox.symm (L p)) = toBox.symm p := fun p => by
    simp [L, hinv]
  have hLi : Injective L := fun p q e => toBox.symm.injective (by rw [← hpt, e, hpt])
  have hcarr : T₁.carrier = L '' T.carrier := by
    show (⋃ i, T₁.arc i '' _) ∪ (⋃ j, range (T₁.circle j)) = L '' (_ ∪ _)
    rw [image_union, image_iUnion, image_iUnion]
    simp only [← image_comp, ← range_comp, comp_def, hL]
    rfl
  have hdL : ∀ (γc : ℝ → ℝ × ℝ × ℝ) (t : ℝ), DifferentiableAt ℝ γc t →
      deriv (fun u => L (γc u)) t = L (deriv γc t) := fun γc t hd =>
    (L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  have hforward : ∀ (γc : ℝ → ℝ × ℝ × ℝ) (t r : ℝ), DifferentiableAt ℝ γc t → 0 < r →
      deriv γc t = r • toBox (v (toBox.symm (γc t))) → v (toBox.symm (γc t)) ≠ 0 →
      0 < ⟪toBox.symm (deriv (fun u => L (γc u)) t),
        boxScale α γ (v (boxScale α⁻¹ γ⁻¹ (toBox.symm (L (γc t)))))⟫ := by
    intro γc t r hd hr he hne
    rw [hdL γc t hd, he, hpt]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_smul,
      toBox.symm_apply_apply, real_inner_smul_left]
    refine mul_pos hr (real_inner_self_pos.2 fun e => hne ?_)
    rw [← hinv (v _), e, map_zero]
  have hframe : ∀ (γc : ℝ → ℝ × ℝ × ℝ) (η : ℝ × ℝ × ℝ) (t : ℝ), DifferentiableAt ℝ γc t →
      (∀ u ∈ segment ℝ (toBox (ν (toBox.symm (γc t)))) η, ∀ r : ℝ, u ≠ r • deriv γc t) →
      ∀ u ∈ segment ℝ
        (toBox (boxScale α γ (ν (boxScale α⁻¹ γ⁻¹ (toBox.symm (L (γc t))))))) (L η),
        ∀ r : ℝ, u ≠ r • deriv (fun u => L (γc u)) t := by
    intro γc η t hd hs u hu r
    rw [hpt, show toBox (boxScale α γ (ν (toBox.symm (γc t)))) =
      L (toBox (ν (toBox.symm (γc t)))) by simp [L]] at hu
    obtain ⟨p, hp, rfl⟩ :=
      (image_segment ℝ (L : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ).toAffineMap _ _).symm.subset hu
    rw [hdL γc t hd]
    exact fun e => hs p hp r (hLi (e.trans (map_smul L r _).symm))
  have harc : ∀ i, T₁.arc i = fun t => L (T.arc i t) := fun i => funext fun t => (hL _).symm
  have hcirc : ∀ j, T₁.circle j = fun t => L (T.circle j t) := fun j => funext fun t => (hL _).symm
  refine ⟨m, n, T₁, ⟨congrArg (α * ·) h.width_eq, congrArg (γ * ·) h.height_eq, ?_, fun i t ht =>
      ?_,
    fun j t => ?_, fun i t ht => ?_, fun j t => ?_⟩,
    hT.of_freeEndIsotopic (FramedTangleB.isRescaling_rescale T _ _ _ _).isotopic.freeEndIsotopic⟩
  · rw [hcarr, h.carrier_eq, ← image_comp]
    ext p
    constructor
    · rintro ⟨x, ⟨hx, hh⟩, rfl⟩
      refine ⟨boxScale α γ x, ⟨by rw [mem_preimage, hinv]; exact hx, ?_⟩, by simp [L]⟩
      rw [mem_preimage, ← toBox_snd_snd, toBox_boxScale, toBox_snd_snd]
      exact ⟨mul_nonneg hγ.le hh.1, mul_le_mul_of_nonneg_left hh.2 hγ.le⟩
    · rintro ⟨y, ⟨hy, hh⟩, rfl⟩
      refine ⟨boxScale α⁻¹ γ⁻¹ y, ⟨hy, ?_⟩, by simp [L, hinv']⟩
      rw [mem_preimage, ← toBox_snd_snd, toBox_boxScale, toBox_snd_snd]
      exact ⟨mul_nonneg (inv_pos.2 hγ).le hh.1, by
        rw [inv_mul_le_iff₀ hγ]
        exact hh.2⟩
  · obtain ⟨r, hr, e⟩ := h.arc_velocity hv i ht
    simp only [harc]
    exact hforward _ t r ((T.arc_contDiff i).differentiable (by simp) t) hr e
      (hv.2 _ (h.arc_mem i ht).1).1
  · obtain ⟨r, hr, e⟩ := h.circle_velocity hv j t
    simp only [hcirc]
    exact hforward _ t r ((T.circle_contDiff j).differentiable (by simp) t) hr e
      (hv.2 _ (h.circle_mem j t).1).1
  · rw [show T₁.arcFrame i t = L (T.arcFrame i t) by simp [T₁, FramedTangleB.rescale, hL, hdmul]]
    simp only [harc]
    exact hframe _ _ t ((T.arc_contDiff i).differentiable (by simp) t) (h.arc_frame i t ht)
  · rw [show T₁.circleFrame j t = L (T.circleFrame j t) by
      simp [T₁, FramedTangleB.rescale, hL, hdmul]]
    simp only [hcirc]
    exact hframe _ _ t ((T.circle_contDiff j).differentiable (by simp) t) (h.circle_frame j t)

end HigherFusion.Ribbon
