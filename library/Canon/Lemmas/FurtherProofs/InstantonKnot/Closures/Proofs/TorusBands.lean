/-
Bands about two meridians of a torus are carried to one another by an isotopy.
-/
import Canon.Bridge.Proofs.Export.CGP.SpaceShear
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingNormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Bridge.Proofs.Surface.DehnLickorish.MonotoneReparametrisation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Two meridional bands of a torus

The complement of two meridians of a torus has two parts.  Two disjoint bands about two meridians,
whose upper sides lie in one part and whose lower sides lie in the other, are carried to any other
such pair by a map isotopic to the identity, up to a reflection of the meridians.

## Main definitions and results

* `InstantonKnot.IsMeridianPair c a P Q`: bands about two meridians.
* `InstantonKnot.IsMeridianPair.exists_match`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open Canon (IsAnnularBand IsIsotopicToIdIn)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### Squeezing a band -/

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The part of a band up to the height one is squeezed to any smaller height. -/
theorem exists_squeeze {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ g, IsIsotopicToIdIn I (range e) g ∧
      ∀ q : ℝ × ℝ, |q.2| ≤ 1 → g (e q) = e (q.1, δ * q.2) := by
  obtain ⟨h, hs, h0, hr, hb, hd⟩ := Canon.exists_thin_linear_profile one_pos one_pos
  obtain ⟨l, hl, hl0⟩ := Metric.eventually_nhds_iff.1 h0
  simp only [Real.dist_eq, sub_zero] at hl0
  set w : ℝ × ℝ → ℝ := fun q => -(1 - δ) * (h (l / 2 * q.2) / (l / 2)) with hw
  have hl2 : 0 < l / 2 := half_pos hl
  have hws : ContDiff ℝ ∞ w :=
    contDiff_const.mul ((hs.comp (contDiff_const.mul contDiff_snd)).div_const _)
  have hwd : ∀ q : ℝ × ℝ, fderiv ℝ w q (0, 1) = -(1 - δ) * deriv h (l / 2 * q.2) := fun q => by
    have h1 : HasDerivAt (fun s : ℝ => w (q + s • (0, 1)))
        (-(1 - δ) * deriv h (l / 2 * q.2)) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => l / 2 * (q + s • ((0, 1) : ℝ × ℝ)).2) (l / 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add q.2).const_mul (l / 2)
      have h3 := (((hs.differentiable (by simp)
        (l / 2 * (q + (0 : ℝ) • ((0, 1) : ℝ × ℝ)).2)).hasDerivAt.comp (0 : ℝ) h2).div_const
          (l / 2)).const_mul (-(1 - δ))
      refine h3.congr_deriv ?_
      field_simp
      simp
    have h4 : HasDerivAt (fun s : ℝ => w (q + s • (0, 1))) (fderiv ℝ w q (0, 1)) 0 := by
      have h5 : HasFDerivAt w (fderiv ℝ w q) (q + (0 : ℝ) • ((0, 1) : ℝ × ℝ)) := by
        simpa using (hws.differentiable (by simp) q).hasFDerivAt
      have h6 : HasDerivAt (fun s : ℝ => q + s • ((0, 1) : ℝ × ℝ)) (0, 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 1) : ℝ × ℝ)).const_add q
      exact h5.comp_hasDerivAt (0 : ℝ) h6
    exact h4.unique h1
  have hfar : ∀ q : ℝ × ℝ, 1 / (l / 2) ≤ |q.2| → w q • ((0, 1) : ℝ × ℝ) = 0 := fun q hq => by
    rw [div_le_iff₀ hl2] at hq
    simp [hw, hr (l / 2 * q.2) (by rw [abs_mul, abs_of_pos hl2]; linarith)]
  have hbd : ∀ q, |w q| ≤ 1 * (1 / (l / 2)) := fun q => by
    simp only [hw]
    rw [abs_mul, abs_div, abs_of_pos hl2, abs_neg, abs_of_nonneg
        (sub_nonneg.2 hδ1 : (0 : ℝ) ≤ 1 - δ)]
    gcongr
    · exact sub_le_self _ hδ.le
    · exact hb _
  obtain ⟨g, hg, hge⟩ := he.exists_isIsotopicToIdIn_apply_eq_add
    (X := fun q => w q • ((0, 1) : ℝ × ℝ)) (fun q => by simp [hw]) hfar
    (Canon.exists_isotopy_along hws hbd (0, 1) fun q => by
      rw [hwd]
      nlinarith [(hd (l / 2 * q.2)).2])
    (V := range e) fun x s _ => mem_range_self _
  refine ⟨g, hg, fun q hq => ?_⟩
  rw [hge]
  congr 1
  have h1 : h (l / 2 * q.2) = l / 2 * q.2 := hl0 (by
    rw [abs_mul, abs_of_pos hl2]
    nlinarith)
  ext
  · simp
  · simp only [hw, h1, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    field_simp
    ring

end Squeeze

/-! ### Isotopies of the torus -/

/-- An isotopy of the circle gives one of the torus. -/
theorem isIsotopicToIdIn_prodMap {f : Circle → Circle} {U : Set Circle}
    (hf : IsIsotopicToIdIn (𝓡 1) U f) :
    IsIsotopicToIdIn (ModelWithCorners.prod (𝓡 1) (𝓡 1)) univ
      (Prod.map f (id : Circle → Circle)) := by
  obtain ⟨Φ, h1, h2, h3, h4, -⟩ := hf
  refine ⟨fun t => (Φ t).prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞), ?_, ?_, fun x => ?_, ?_, univ,
    isCompact_univ, subset_rfl, fun _ _ h => absurd (mem_univ _) h⟩
  · exact (h1.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  · exact (h2.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  · exact Prod.ext (h3 x.1) rfl
  · rw [← h4]
    rfl

/-- The half turn of the circle is isotopic to the identity. -/
theorem isIsotopicToIdIn_halfTurn :
    IsIsotopicToIdIn (𝓡 1) univ fun z : Circle => Circle.exp Real.pi * z := by
  have h (r : ℝ) : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞
      fun p : ℝ × Circle => Circle.exp (r * p.1) * p.2 :=
    (contMDiff_circleExp.comp
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).mul contMDiff_snd
  have h' (r : ℝ) (t : ℝ) : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => Circle.exp (r * t) * z :=
    (h r).comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun t => ⟨⟨fun z => Circle.exp (Real.pi * t) * z, fun z => Circle.exp (-Real.pi * t) * z,
    fun z => ?_, fun z => ?_⟩, h' _ _, h' _ _⟩, h _, h _, fun x => ?_, ?_, univ, isCompact_univ,
    subset_rfl, fun _ _ h => absurd (mem_univ _) h⟩
  · simp [← mul_assoc]
  · simp [← mul_assoc]
  · show Circle.exp (Real.pi * 0) * x = x
    simp
  · funext z
    show Circle.exp (Real.pi * 1) * z = _
    rw [mul_one]

/-! ### Two meridional bands -/

/-- The maps `c` are disjoint bands about the meridians of the torus over the points `a`, with upper
sides in the part `P` of the complement of these meridians and lower sides in the part `Q`. -/
structure IsMeridianPair (c : Fin 2 → ℝ × ℝ → Circle × Circle) (a : Fin 2 → Circle)
    (P Q : Set (Circle × Circle)) : Prop where
  isAnnularBand : ∀ i, IsAnnularBand (ModelWithCorners.prod (𝓡 1) (𝓡 1)) (c i)
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (c i)) (range (c j))
  range_core : ∀ i, range (fun x => c i (x, 0)) = {a i} ×ˢ univ
  isOpen_left : IsOpen P
  isOpen_right : IsOpen Q
  disjoint : Disjoint P Q
  union_eq : P ∪ Q = {p | ∀ i, p.1 ≠ a i}
  mem_left : ∀ i x s, 0 < s → c i (x, s) ∈ P
  mem_right : ∀ i x s, s < 0 → c i (x, s) ∈ Q

/-- Two disjoint non-empty open sets that make up two connected sets are these sets. -/
theorem eq_or_eq_of_union_eq {X : Type*} [TopologicalSpace X] {A B P Q : Set X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAB : Disjoint A B) (hP : IsOpen P)
    (hQ : IsOpen Q) (hPQ : Disjoint P Q) (hPn : P.Nonempty) (hQn : Q.Nonempty)
    (h : P ∪ Q = A ∪ B) : (P = A ∧ Q = B) ∨ (P = B ∧ Q = A) := by
  have key : ∀ {S T : Set X}, Disjoint P Q → P ∪ Q = S ∪ T → Disjoint S T → S ⊆ P → T ⊆ Q →
      P = S ∧ Q = T := fun {S T} hd hu hST h1 h2 => by
    refine ⟨subset_antisymm (fun x hx => ?_) h1, subset_antisymm (fun x hx => ?_) h2⟩
    · exact (hu.subset (Or.inl hx)).resolve_right fun hT => disjoint_left.1 hd hx (h2 hT)
    · exact (hu.subset (Or.inr hx)).resolve_left fun hS => disjoint_left.1 hd (h1 hS) hx
  rcases hA.subset_or_subset hP hQ hPQ (h ▸ subset_union_left) with hA' | hA' <;>
    rcases hB.subset_or_subset hP hQ hPQ (h ▸ subset_union_right) with hB' | hB'
  · obtain ⟨x, hx⟩ := hQn
    exact absurd hx (disjoint_left.1 hPQ ((h.subset (Or.inr hx)).elim (hA' ·) (hB' ·)))
  · exact Or.inl (key hPQ h hAB hA' hB')
  · exact Or.inr (key hPQ (h.trans (union_comm A B)) hAB.symm hB' hA')
  · obtain ⟨x, hx⟩ := hPn
    exact absurd ((h.subset (Or.inl hx)).elim (hA' ·) (hB' ·)) (disjoint_left.1 hPQ hx)

/-- The part of the torus over the upper half of the circle. -/
def upperPart : Set (Circle × Circle) := {p | 0 < (p.1 : ℂ).im}

/-- The part of the torus over the lower half of the circle. -/
def lowerPart : Set (Circle × Circle) := {p | (p.1 : ℂ).im < 0}

/-- The ends of the upper half of the circle. -/
def halfPoint : Fin 2 → Circle := ![1, Circle.exp Real.pi]

theorem im_eq_zero_iff (z : Circle) : (z : ℂ).im = 0 ↔ ∃ i, z = halfPoint i := by
  constructor
  · intro h
    have h1 := Complex.sq_norm_sub_sq_re (z : ℂ)
    rw [Circle.norm_coe, h, one_pow, zero_pow two_ne_zero, sub_eq_zero, eq_comm,
      sq_eq_one_iff] at h1
    rcases h1 with h1 | h1
    · exact ⟨0, Circle.ext (Complex.ext (by simp [halfPoint, h1]) (by simp [halfPoint, h]))⟩
    · exact ⟨1, Circle.ext (Complex.ext (by simp [halfPoint, h1]) (by simp [halfPoint, h]))⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · simp [halfPoint]
    · simp [halfPoint]

theorem upperPart_union_lowerPart : upperPart ∪ lowerPart = {p | ∀ i, p.1 ≠ halfPoint i} := by
  ext p
  have h := (im_eq_zero_iff p.1).not
  push Not at h
  rw [mem_ofPred_eq, ← h]
  exact ⟨fun h => h.elim (fun h => ne_of_gt h) fun h => ne_of_lt h, fun h => h.lt_or_gt.symm⟩

theorem disjoint_upperPart_lowerPart : Disjoint upperPart lowerPart :=
  disjoint_left.2 fun _ h h' => lt_asymm (a := (0 : ℝ)) h h'

theorem continuous_im_fst : Continuous fun p : Circle × Circle => (p.1 : ℂ).im :=
  Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)

theorem isOpen_upperPart : IsOpen upperPart :=
  isOpen_lt continuous_const continuous_im_fst

theorem isOpen_lowerPart : IsOpen lowerPart :=
  isOpen_lt continuous_im_fst continuous_const

/-- The part of the torus over an interval of angles is connected. -/
theorem isPreconnected_image_exp (a b : ℝ) : IsPreconnected
    ((fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2)) '' (Ioo a b ×ˢ univ)) :=
  (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

theorem isPreconnected_upperPart : IsPreconnected upperPart := by
  convert isPreconnected_image_exp 0 Real.pi using 1
  ext p
  constructor
  · intro hp
    have h0 : 0 < Complex.arg (p.1 : ℂ) :=
      (Complex.arg_nonneg_iff.2 (le_of_lt hp)).lt_of_ne fun h =>
        (ne_of_gt hp) (Complex.arg_eq_zero_iff.1 h.symm).2
    have h1 : Complex.arg (p.1 : ℂ) < Real.pi := (Complex.arg_le_pi _).lt_of_ne fun h =>
      (ne_of_gt hp) (Complex.arg_eq_pi_iff.1 h).2
    exact ⟨(Complex.arg p.1, Complex.arg p.2), ⟨⟨h0, h1⟩, trivial⟩,
      Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    show 0 < ((Circle.exp q.1 : Circle) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_mem_Ioo hq

theorem isPreconnected_lowerPart : IsPreconnected lowerPart := by
  convert isPreconnected_image_exp (-Real.pi) 0 using 1
  ext p
  constructor
  · intro hp
    exact ⟨(Complex.arg p.1, Complex.arg p.2), ⟨⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 hp⟩,
      trivial⟩, Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    show ((Circle.exp q.1 : Circle) : ℂ).im < 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_neg_of_neg_of_neg_pi_lt hq.2 hq.1

/-- The circle without a point is connected. -/
theorem isPreconnected_compl_one : IsPreconnected ({1}ᶜ : Set Circle) := by
  have h : ({1}ᶜ : Set Circle) = Circle.exp '' Ioo 0 (2 * Real.pi) := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), Circle.exp t = z := by
        obtain ⟨t, ht, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z)
        exact ⟨t, ht, by rw [← he, Circle.exp_arg]⟩
      exact ⟨t, ⟨ht.1.lt_of_ne fun h => hz (by simp [← h]), ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩ h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((mem_singleton_iff.1 h).trans Circle.exp_zero.symm)
      rw [zero_add] at hm
      have h1 : (0 : ℝ) < m := by
        by_contra h'
        nlinarith [ht.1, Real.two_pi_pos]
      have h2 : (m : ℝ) < 1 := by
        by_contra h'
        nlinarith [ht.2, Real.two_pi_pos]
      have h3 : (0 : ℤ) < m := by exact_mod_cast h1
      have h4 : m < (1 : ℤ) := by exact_mod_cast h2
      omega
  rw [h]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

namespace IsMeridianPair

variable {c c' : Fin 2 → ℝ × ℝ → Circle × Circle} {a a' : Fin 2 → Circle}
  {P Q P' Q' : Set (Circle × Circle)}

theorem comp_equiv (h : IsMeridianPair c a P Q) (e : Equiv.Perm (Fin 2)) :
    IsMeridianPair (fun i => c (e i)) (a ∘ e) P Q where
  isAnnularBand i := h.isAnnularBand (e i)
  pairwise_disjoint _ _ hij := h.pairwise_disjoint (e.injective.ne hij)
  range_core i := h.range_core (e i)
  isOpen_left := h.isOpen_left
  isOpen_right := h.isOpen_right
  disjoint := h.disjoint
  union_eq := by
    rw [h.union_eq]
    ext p
    exact (e.forall_congr_right (q := fun i => p.1 ≠ a i)).symm
  mem_left i := h.mem_left (e i)
  mem_right i := h.mem_right (e i)

theorem map (h : IsMeridianPair c a P Q) {f : Circle → Circle} {U : Set Circle}
    (hf : IsIsotopicToIdIn (𝓡 1) U f) :
    IsMeridianPair (fun i => Prod.map f id ∘ c i) (f ∘ a) (Prod.map f id '' P)
      (Prod.map f id '' Q) := by
  obtain ⟨φ, hφ⟩ := (isIsotopicToIdIn_prodMap hf).exists_diffeomorph
  have hb := (isIsotopicToIdIn_prodMap hf).bijective
  have ho := φ.toHomeomorph.isOpenMap
  rw [show ⇑φ.toHomeomorph = Prod.map f id from hφ] at ho
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, ho _ h.isOpen_left, ho _ h.isOpen_right,
    (disjoint_image_iff hb.1).2 h.disjoint, ?_,
    fun i x s hs => mem_image_of_mem _ (h.mem_left i x s hs),
    fun i x s hs => mem_image_of_mem _ (h.mem_right i x s hs)⟩
  · rw [← hφ]
    exact (h.isAnnularBand i).diffeomorph_comp φ
  · show Disjoint (range (Prod.map f id ∘ c i)) (range (Prod.map f id ∘ c j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hb.1).2 (h.pairwise_disjoint hij)
  · have h1 := congrArg (image (Prod.map f (id : Circle → Circle))) (h.range_core i)
    rw [← range_comp, prodMap_image_prod, image_singleton, image_id] at h1
    exact h1
  · rw [← image_union, h.union_eq]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩ i hi
      exact hq i (hf.bijective.1 hi)
    · intro hp
      obtain ⟨q, rfl⟩ := hb.2 p
      exact ⟨q, fun i hi => hp i (congrArg f hi), rfl⟩

theorem left_nonempty (h : IsMeridianPair c a P Q) : P.Nonempty :=
  ⟨_, h.mem_left 0 0 1 one_pos⟩

theorem right_nonempty (h : IsMeridianPair c a P Q) : Q.Nonempty :=
  ⟨_, h.mem_right 0 0 (-1) (by norm_num)⟩

theorem ne (h : IsMeridianPair c a P Q) : a 0 ≠ a 1 := fun e => by
  obtain ⟨x, hx⟩ := (h.range_core 0).symm.subset (show (a 0, (1 : Circle)) ∈ _ from ⟨rfl, trivial⟩)
  obtain ⟨y, hy⟩ := (h.range_core 1).symm.subset (show (a 0, (1 : Circle)) ∈ _ from ⟨e, trivial⟩)
  exact disjoint_left.1 (h.pairwise_disjoint zero_ne_one) ⟨_, hx⟩ ⟨_, hy⟩

/-- Two meridional bands are moved over the ends of the upper half of the circle, with their upper
sides in the upper part. -/
theorem exists_standard (h : IsMeridianPair c a P Q) :
    ∃ g, IsIsotopicToIdIn (ModelWithCorners.prod (𝓡 1) (𝓡 1)) univ g ∧ g '' P = upperPart ∧
      g '' Q = lowerPart ∧
      ∃ e : Equiv.Perm (Fin 2),
        IsMeridianPair (fun i => g ∘ c (e i)) halfPoint upperPart lowerPart := by
  obtain ⟨f₁, hf₁, h₁⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 1) isOpen_univ
    isPreconnected_univ (mem_univ (a 0)) (mem_univ 1)
  obtain ⟨f₂, hf₂, h₂⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 1) isOpen_compl_singleton
    isPreconnected_compl_one (x := f₁ (a 1)) (y := Circle.exp Real.pi)
    (fun e => h.ne (hf₁.bijective.1 (h₁.trans e.symm))) (fun e => by
      have := congrArg (fun z : Circle => (z : ℂ).re) e
      simp at this
      norm_num at this)
  have hf := (hf₂.mono (subset_univ _)).comp hf₁
  have ha : (f₂ ∘ f₁) ∘ a = halfPoint := by
    funext i
    fin_cases i
    · show f₂ (f₁ (a 0)) = 1
      rw [h₁, hf₂.apply_of_notMem (by simp)]
    · exact h₂
  have h1 := h.map hf
  rw [ha] at h1
  rcases eq_or_eq_of_union_eq isPreconnected_upperPart isPreconnected_lowerPart
    disjoint_upperPart_lowerPart h1.isOpen_left h1.isOpen_right h1.disjoint h1.left_nonempty
    h1.right_nonempty (h1.union_eq.trans upperPart_union_lowerPart.symm) with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rw [hP, hQ] at h1
    exact ⟨_, isIsotopicToIdIn_prodMap hf, hP, hQ, 1, h1⟩
  · rw [hP, hQ] at h1
    have h2 := (h1.map isIsotopicToIdIn_halfTurn).comp_equiv (Equiv.swap 0 1)
    have hinv : Involutive (Prod.map (fun z : Circle => Circle.exp Real.pi * z)
        (id : Circle → Circle)) := fun p => Prod.ext (Circle.ext (by simp)) rfl
    have h3 : Prod.map (fun z : Circle => Circle.exp Real.pi * z) id '' lowerPart = upperPart := by
      rw [hinv.image_eq_preimage_symm]
      ext p
      simp [lowerPart, upperPart]
    have h4 : Prod.map (fun z : Circle => Circle.exp Real.pi * z) id '' upperPart = lowerPart := by
      rw [hinv.image_eq_preimage_symm]
      ext p
      simp [lowerPart, upperPart]
    have h5 : ((fun z : Circle => Circle.exp Real.pi * z) ∘ halfPoint) ∘ Equiv.swap 0 1 =
        halfPoint := by
      funext i
      fin_cases i
      · exact Circle.ext (by simp [halfPoint])
      · exact Circle.ext (by simp [halfPoint])
    rw [h3, h4, h5] at h2
    exact ⟨_, (isIsotopicToIdIn_prodMap isIsotopicToIdIn_halfTurn).comp
      (isIsotopicToIdIn_prodMap hf), by rw [image_comp, hP, h3], by rw [image_comp, hQ, h4],
      Equiv.swap 0 1, h2⟩

/-- Both bands are squeezed at once. -/
theorem exists_squeeze (h : IsMeridianPair c a P Q) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ g, IsIsotopicToIdIn (ModelWithCorners.prod (𝓡 1) (𝓡 1)) univ g ∧
      ∀ i (q : ℝ × ℝ), |q.2| ≤ 1 → g (c i q) = c i (q.1, δ * q.2) := by
  obtain ⟨g₀, hg₀, h₀⟩ := InstantonKnot.exists_squeeze (h.isAnnularBand 0) hδ hδ1
  obtain ⟨g₁, hg₁, h₁⟩ := InstantonKnot.exists_squeeze (h.isAnnularBand 1) hδ hδ1
  have hd := h.pairwise_disjoint (zero_ne_one (α := Fin 2))
  refine ⟨g₀ ∘ g₁, (hg₀.mono (subset_univ _)).comp (hg₁.mono (subset_univ _)), fun i q hq => ?_⟩
  fin_cases i
  · show g₀ (g₁ (c 0 q)) = _
    rw [hg₁.apply_of_notMem (disjoint_left.1 hd ⟨q, rfl⟩), h₀ q hq]
    rfl
  · show g₀ (g₁ (c 1 q)) = _
    rw [h₁ q hq, hg₀.apply_of_notMem (disjoint_right.1 hd ⟨_, rfl⟩)]
    rfl

/-- A map isotopic to the identity that carries the cores to the cores and some point of the upper
part into it keeps the upper part. -/
theorem image_upperPart {g : Circle × Circle → Circle × Circle}
    (hg : IsIsotopicToIdIn (ModelWithCorners.prod (𝓡 1) (𝓡 1)) univ g)
    (h : g '' (upperPart ∪ lowerPart) = upperPart ∪ lowerPart) {p : Circle × Circle}
    (hp : p ∈ upperPart) (hgp : g p ∈ upperPart) : g '' upperPart = upperPart ∧
      g '' lowerPart = lowerPart := by
  obtain ⟨φ, hφ⟩ := hg.exists_diffeomorph
  have ho := φ.toHomeomorph.isOpenMap
  rw [show ⇑φ.toHomeomorph = g from hφ] at ho
  have hl : lowerPart.Nonempty := ⟨(Circle.exp (-(Real.pi / 2)), 1), by
    show ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ).im < 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    simp⟩
  exact (eq_or_eq_of_union_eq isPreconnected_upperPart isPreconnected_lowerPart
    disjoint_upperPart_lowerPart (ho _ isOpen_upperPart) (ho _ isOpen_lowerPart)
    ((disjoint_image_iff hg.bijective.1).2 disjoint_upperPart_lowerPart) ⟨_, mem_image_of_mem g hp⟩
    (hl.image g) ((image_union _ _ _).symm.trans h)).resolve_right fun h' =>
      disjoint_left.1 disjoint_upperPart_lowerPart hgp (h'.1 ▸ mem_image_of_mem g hp)

theorem union_eq_compl (h : IsMeridianPair c a P Q) :
    P ∪ Q = (⋃ i, range fun x => c i (x, 0))ᶜ := by
  rw [h.union_eq]
  ext p
  simp only [h.range_core, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_prod, mem_singleton_iff,
    mem_univ, and_true, not_exists]

/-- A map that carries the cores to the cores keeps the complement. -/
theorem image_union (h : IsMeridianPair c a P Q) (h' : IsMeridianPair c' a P Q)
    {g : Circle × Circle → Circle × Circle} (hg : Bijective g) {σ : Fin 2 → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ i x, g (c i (x, 0)) = c' i (σ i * x, 0)) :
    g '' (P ∪ Q) = P ∪ Q := by
  conv_lhs => rw [h.union_eq_compl]
  rw [image_compl_eq hg, h'.union_eq_compl, image_iUnion]
  congr 2
  funext i
  rw [← range_comp]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨σ i * x, (hc i x).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨σ i * x, (hc i _).trans ?_⟩
    rw [← mul_assoc, show σ i * σ i = 1 by rcases hσ i with e | e <;> simp [e], one_mul]

/-- Two pairs of bands over the ends of the upper half of the circle are matched. -/
theorem exists_match_standard (h : IsMeridianPair c halfPoint upperPart lowerPart)
    (h' : IsMeridianPair c' halfPoint upperPart lowerPart) :
    ∃ g, IsIsotopicToIdIn (ModelWithCorners.prod (𝓡 1) (𝓡 1)) univ g ∧
      (g '' upperPart = upperPart ∧ g '' lowerPart = lowerPart) ∧
      ∃ σ : Fin 2 → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
        ∀ i (q : ℝ × ℝ), |q.2| ≤ 1 → g (c i q) = c' i (σ i * q.1, q.2) := by
  have hp : ((Circle.exp (Real.pi / 2), 1) : Circle × Circle) ∈ upperPart := by
    show 0 < ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    simp
  have hcore (i : Fin 2) : range (fun x : ℝ => c' i (x, 0)) ⊆ range (c' i) :=
    range_comp_subset_range (fun x : ℝ => (x, (0 : ℝ))) (c' i)
  obtain ⟨g₁, hg₁, ε, hε, hlin⟩ := Canon.exists_isIsotopicToIdIn_linear
    (V := {(Circle.exp (Real.pi / 2), 1)}ᶜ) h.isAnnularBand h'.isAnnularBand
    (fun i => (h.range_core i).trans (h'.range_core i).symm)
    (fun i j hij => (h'.pairwise_disjoint hij).mono (hcore i) (hcore j)) isOpen_compl_singleton
    fun i x e => h'.union_eq_compl.subset (Or.inl hp) (mem_iUnion.2 ⟨i, x, e⟩)
  choose σ τ hσ hτ hst using hlin
  have hfix : g₁ (Circle.exp (Real.pi / 2), 1) = (Circle.exp (Real.pi / 2), 1) :=
    hg₁.apply_of_notMem (by simp)
  have hup := image_upperPart (hg₁.mono (subset_univ _))
    (h.image_union h' hg₁.bijective hσ fun i x => by
      rw [hst i (x, 0) (by simpa using hε), mul_zero]) hp (by rwa [hfix])
  have hτ1 : ∀ i, τ i = 1 := fun i => (hτ i).resolve_right fun e => by
    have h1 : g₁ (c i (0, ε / 2)) ∈ upperPart :=
      hup.1 ▸ mem_image_of_mem g₁ (h.mem_left i 0 (ε / 2) (half_pos hε))
    rw [hst i (0, ε / 2) (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε), e] at h1
    exact disjoint_left.1 disjoint_upperPart_lowerPart h1 (h'.mem_right i _ _
        (mul_neg_of_neg_of_pos (by norm_num) (div_pos hε zero_lt_two)))
  -- the bands are squeezed before and after
  set δ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  obtain ⟨s, hs, hsc⟩ := h.exists_squeeze hδ0 (min_le_right _ _)
  obtain ⟨s', hs', hsc'⟩ := h'.exists_squeeze hδ0 (min_le_right _ _)
  obtain ⟨r, hr, hrs, -⟩ := hs'.exists_inverse
  have key (i) (q : ℝ × ℝ) (hq : |q.2| ≤ 1) : (r ∘ g₁ ∘ s) (c i q) = c' i (σ i * q.1, q.2) := by
    have h1 : |δ * q.2| < ε := by
      rw [abs_mul, abs_of_pos hδ0]
      nlinarith [min_le_left (ε / 2) 1, abs_nonneg q.2]
    rw [comp_apply, comp_apply, hsc i q hq, hst i _ h1, hτ1, one_mul,
      ← hsc' i (σ i * q.1, q.2) hq, hrs]
  have hg := hr.comp ((hg₁.mono (subset_univ _)).comp hs)
  refine ⟨_, hg, image_upperPart hg (h.image_union h' hg.bijective hσ fun i x =>
    key i (x, 0) (by simp)) (h.mem_left 0 0 1 one_pos) ?_, σ, hσ, key⟩
  rw [key 0 (0, 1) (by simp)]
  exact h'.mem_left 0 _ 1 one_pos

/-- **Two pairs of meridional bands of a torus are matched by an isotopy**, up to the order of the
bands and reflections of the meridians. -/
theorem exists_match (h : IsMeridianPair c a P Q) (h' : IsMeridianPair c' a' P' Q') :
    ∃ g, IsIsotopicToIdIn (ModelWithCorners.prod (𝓡 1) (𝓡 1)) univ g ∧ g '' P = P' ∧ g '' Q = Q' ∧
      ∃ (e : Equiv.Perm (Fin 2)) (σ : Fin 2 → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) ∧
        ∀ i (q : ℝ × ℝ), |q.2| ≤ 1 → g (c i q) = c' (e i) (σ i * q.1, q.2) := by
  obtain ⟨f, hf, hfP, hfQ, e, hfe⟩ := h.exists_standard
  obtain ⟨f', hf', hfP', hfQ', e', hfe'⟩ := h'.exists_standard
  obtain ⟨g, hg, hgu, σ, hσ, hgc⟩ := hfe.exists_match_standard hfe'
  obtain ⟨r, hr, hrf, -⟩ := hf'.exists_inverse
  refine ⟨r ∘ g ∘ f, hr.comp (hg.comp hf), ?_, ?_, e.symm.trans e', σ ∘ e.symm, fun i => hσ _,
    fun i q hq => ?_⟩
  · rw [image_comp, image_comp, hfP, hgu.1, ← hfP', ← image_comp, hrf.comp_eq_id, image_id]
  · rw [image_comp, image_comp, hfQ, hgu.2, ← hfQ', ← image_comp, hrf.comp_eq_id, image_id]
  · have h1 := hgc (e.symm i) q hq
    rw [e.apply_symm_apply] at h1
    exact (congrArg r h1).trans (hrf _)

end IsMeridianPair

end FurtherProofs.InstantonKnot
