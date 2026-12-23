import Canon.Lemmas.Tangle.CircleNumbering
import Canon.Lemmas.Tangle.DepthIsotopy
import Canon.Lemmas.Tangle.FramedLinking

/-!
# Closed tangles and their links

Framed tangles without arcs are isotopic when the framed links that they form are: an isotopy of
links of space is bounded, so it runs in a large box.

## Main definitions and results

* `FurtherTheory.affineImage`: a framed link moved by an affine map.
* `FurtherTheory.freeEndIsotopic_of_equivalent`: closed tangles are isotopic when their links are,
  up to the order of the components.
-/

open Set
open scoped ContDiff

namespace FurtherTheory

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {n c : ℕ}

/-- The image of a framed link under the affine map `q ↦ e q + b`. -/
noncomputable def affineImage (K : Knot.FramedLink F n) (e : F ≃L[ℝ] G) (b : G) :
    Knot.FramedLink G n :=
  have hd : ∀ i t, deriv (fun s => e (K.toFun i s) + b) t = e (deriv (K.toFun i) t) := fun i t =>
    ((e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((K.toLink.contDiff i).differentiable (by simp) t).hasDerivAt).add_const b).deriv
  Knot.FramedLink.ofContDiff (fun i t => e (K.toFun i t) + b) (fun i t => e (K.framing i t))
    (fun i => (e.contDiff.comp (K.toLink.contDiff i)).add contDiff_const)
    (fun i t => congrArg (fun q => e q + b) (K.toLink.periodic i t))
    (fun i t h => K.toLink.deriv_ne_zero i t (by rwa [hd, e.map_eq_zero_iff] at h))
    (fun _ _ _ _ h => K.toLink.injective (e.injective (add_right_cancel h)))
    (fun i => e.contDiff.comp (K.contDiff_framing i))
    (fun i t => congrArg e (K.periodic_framing i t)) fun i t c h =>
      K.not_tangent i t c (e.injective (by rw [map_smul, ← hd]; exact h))

/-- The linear map `(x, y, z) ↦ (a x, b y, c z)` for positive `a`, `b` and `c`. -/
noncomputable def boxScale (v : ℝ × ℝ × ℝ) (hv : 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 v.1 hv.1.ne')).prodCongr
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 v.2.1 hv.2.1.ne')).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 v.2.2 hv.2.2.ne')))

/-- Scaling by a smooth family of factors is smooth. -/
theorem contDiff_boxScale {v q : ℝ × ℝ → ℝ × ℝ × ℝ} (hv : ContDiff ℝ ∞ v)
    (hpos : ∀ p, 0 < (v p).1 ∧ 0 < (v p).2.1 ∧ 0 < (v p).2.2) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun p => boxScale (v p) (hpos p) (q p) :=
  (hv.fst.mul hq.fst).prodMk ((hv.snd.fst.mul hq.snd.fst).prodMk (hv.snd.snd.mul hq.snd.snd))

/-- A tangle without arcs is isotopic to its framed link, moved into the middle of a large box. -/
theorem freeEndIsotopic_ofFramedLink (T : FramedTangleB 0 c) {M : ℝ} (hM : 0 < M)
    (hv : 0 < ((1, M⁻¹, 1) : ℝ × ℝ × ℝ).1 ∧ 0 < ((1, M⁻¹, 1) : ℝ × ℝ × ℝ).2.1 ∧
      0 < ((1, M⁻¹, 1) : ℝ × ℝ × ℝ).2.2)
    (h : ∀ j t, (affineImage T.circleFramedLink (boxScale _ hv) (M, 0, M)).toFun j t ∈
      TangleB.openBox (2 * M) (2 * M)) :
    T.FreeEndIsotopic
      (FramedTangleB.ofFramedLink (2 * M) (2 * M) (by linarith) (by linarith) _ h) := by
  have hw := T.width_pos
  have hh := T.height_pos
  have ha : 0 < 2 * M / T.width := by positivity
  have hc : 0 < 2 * M / T.height := by positivity
  let v : ℝ → ℝ × ℝ × ℝ := fun u =>
    (1 - u) • (2 * M / T.width, 1, 2 * M / T.height) + u • (1, M⁻¹, 1)
  have hρ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * a + u * b :=
    fun ha hb u hu => (convex_Ioi (0 : ℝ)) ha hb (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hv' : ∀ u, 0 < (v (Real.smoothTransition u)).1 ∧ 0 < (v (Real.smoothTransition u)).2.1 ∧
      0 < (v (Real.smoothTransition u)).2.2 := fun u =>
    ⟨hpos ha one_pos _ (hρ u), hpos one_pos (inv_pos.2 hM) _ (hρ u), hpos hc one_pos _ (hρ u)⟩
  have comb : ∀ u (q : ℝ × ℝ × ℝ), (1 - Real.smoothTransition u) •
      (2 * M / T.width * q.1, q.2.1, 2 * M / T.height * q.2.2) +
        Real.smoothTransition u • (boxScale _ hv q + (M, 0, M)) =
      boxScale _ (hv' u) q + Real.smoothTransition u • (M, 0, M) := by
    intro u q
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - _) * (_ * _) + _ * (1 * _ + M) = ((1 - _) * _ + _ * 1) * _ + _ * M
      ring
    · show (1 - _) * _ + _ * (M⁻¹ * _ + 0) = ((1 - _) * 1 + _ * M⁻¹) * _ + _ * (0 : ℝ)
      ring
    · show (1 - _) * (_ * _) + _ * (1 * _ + M) = ((1 - _) * _ + _ * 1) * _ + _ * M
      ring
  let G : ℝ → Knot.FramedLink (ℝ × ℝ × ℝ) c := fun u =>
    affineImage T.circleFramedLink (boxScale _ (hv' u)) (Real.smoothTransition u • (M, 0, M))
  have hG : ∀ u j t, (G u).toFun j t ∈ TangleB.openBox (2 * M) (2 * M) := by
    intro u j t
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.circle_mem_openBox j (t / (2 * Real.pi))
    exact (comb u _).subst (motive := (· ∈ TangleB.openBox (2 * M) (2 * M)))
      (TangleB.combo_mem_openBox (hρ u) ⟨mul_pos ha h1,
        (mul_lt_mul_of_pos_left h2 ha).trans_eq (div_mul_cancel₀ _ hw.ne'), h3, h4, mul_pos hc h5,
        (mul_lt_mul_of_pos_left h6 hc).trans_eq (div_mul_cancel₀ _ hh.ne')⟩ (h j t))
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hvs : ContDiff ℝ ∞ fun p : ℝ × ℝ => v (Real.smoothTransition p.1) :=
    ((contDiff_const.sub hs).smul contDiff_const).add (hs.smul contDiff_const)
  have key := FramedTangleB.fixedEndIsotopic_ofFramedLink_of_family (by linarith) (by linarith) G
    (fun j => (contDiff_boxScale hvs (fun p => hv' p.1)
      ((T.circleFramedLink.toLink.contDiff j).comp contDiff_snd)).add (hs.smul contDiff_const))
    (fun j => contDiff_boxScale hvs (fun p => hv' p.1)
      ((T.circleFramedLink.contDiff_framing j).comp contDiff_snd)) hG
  refine (FramedTangleB.isotopic_rescale T (FramedTangleB.isIncrDiffeo_const_mul ha)
    (FramedTangleB.isIncrDiffeo_const_mul hc) (mul_zero _) (mul_zero _)).freeEndIsotopic.trans ?_
  have e0 : v (Real.smoothTransition 0) = (2 * M / T.width, 1, 2 * M / T.height) := by
    simp [v, Real.smoothTransition.zero]
  have e1 : v (Real.smoothTransition 1) = (1, M⁻¹, 1) := by simp [v, Real.smoothTransition.one]
  have hs0 : ∀ q, boxScale _ (hv' 0) q = (2 * M / T.width * q.1, q.2.1, 2 * M / T.height * q.2.2) :=
    fun q => by
      show ((v _).1 * _, (v _).2.1 * _, (v _).2.2 * _) = _
      rw [e0, one_mul]
  have hs1 : ∀ q, boxScale _ (hv' 1) q = boxScale _ hv q := fun q => by
    show ((v _).1 * _, (v _).2.1 * _, (v _).2.2 * _) = _
    rw [e1]
    rfl
  have hπ : ∀ t : ℝ, 2 * Real.pi * t / (2 * Real.pi) = t := fun t =>
    mul_div_cancel_left₀ t (by positivity)
  have ht : ∀ j t, T.circleFramedLink.toFun j (2 * Real.pi * t) = T.circle j t := fun j t =>
    congrArg (T.circle j) (hπ t)
  have ht' : ∀ j t, T.circleFramedLink.framing j (2 * Real.pi * t) = T.circleFrame j t := fun j t =>
    congrArg (T.circleFrame j) (hπ t)
  have E0 : FramedTangleB.ofFramedLink (2 * M) (2 * M) (by linarith) (by linarith) (G 0) (hG 0) =
      T.rescale _ _ (FramedTangleB.isIncrDiffeo_const_mul ha)
        (FramedTangleB.isIncrDiffeo_const_mul hc) (mul_zero _) (mul_zero _) := by
    refine FramedTangleB.ext_of (TangleB.ext_of (div_mul_cancel₀ _ hw.ne').symm
      (div_mul_cancel₀ _ hh.ne').symm (fun i => i.elim0) fun j t => ?_) (fun i => i.elim0)
      fun j t => ?_
    · refine (congrArg₂ (· + ·) (hs0 _) (by rw [Real.smoothTransition.zero, zero_smul])).trans
        ((add_zero _).trans ?_)
      rw [ht]
      rfl
    · refine (hs0 _).trans ?_
      rw [ht']
      exact Prod.ext (congrArg (· * _) (by simp)) (Prod.ext rfl (congrArg (· * _) (by simp)))
  have E1 : FramedTangleB.ofFramedLink (2 * M) (2 * M) (by linarith) (by linarith) (G 1) (hG 1) =
      FramedTangleB.ofFramedLink (2 * M) (2 * M) (by linarith) (by linarith) _ h :=
    FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i => i.elim0) fun j t =>
      congrArg₂ (· + ·) (hs1 _) (by rw [Real.smoothTransition.one, one_smul]))
      (fun i => i.elim0) fun j t => hs1 _
  rw [← E0, ← E1]
  exact key.isotopic.freeEndIsotopic

/-- An isotopy of framed links is bounded. -/
theorem exists_forall_norm_lt {G : ℝ → Knot.FramedLink F n}
    (hG : Knot.FramedLink.IsSmoothFamily G) :
    ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, ‖(G u).toFun j t‖ < M := by
  choose C hC using fun j => (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (0 + 2 * Real.pi))).exists_bound_of_continuousOn
      (hG.1 j).continuous.continuousOn
  obtain ⟨M, hM⟩ := (finite_range C).bddAbove
  refine ⟨max M 0 + 1, by positivity, fun u hu j t => ?_⟩
  obtain ⟨s, hs, e⟩ := ((G u).toLink.periodic j).exists_mem_Ico (by positivity) t 0
  rw [e]
  exact ((hC j (u, s) ⟨hu, Ico_subset_Icc_self hs⟩).trans
    ((hM (mem_range_self j)).trans (le_max_left _ _))).trans_lt (lt_add_one _)

/-- **Tangles without arcs are isotopic when the framed links that they form are.** -/
theorem freeEndIsotopic_of_isotopicB {T T' : FramedTangleB 0 c}
    (h : T.circleFramedLink.IsotopicB T'.circleFramedLink) : T.FreeEndIsotopic T' := by
  obtain ⟨G, hG, h0, h1⟩ := Knot.FramedLink.isotopic_iff.1 h
  obtain ⟨M, hM, hb⟩ := exists_forall_norm_lt hG
  have hv : 0 < ((1, M⁻¹, 1) : ℝ × ℝ × ℝ).1 ∧ 0 < ((1, M⁻¹, 1) : ℝ × ℝ × ℝ).2.1 ∧
      0 < ((1, M⁻¹, 1) : ℝ × ℝ × ℝ).2.2 := ⟨one_pos, inv_pos.2 hM, one_pos⟩
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t,
      (affineImage (G u) (boxScale _ hv) (M, 0, M)).toFun j t ∈
        TangleB.openBox (2 * M) (2 * M) := by
    intro u hu j t
    obtain ⟨hx, hyz⟩ := max_lt_iff.1 (hb u hu j t)
    obtain ⟨hy, hz⟩ := max_lt_iff.1 hyz
    rw [Real.norm_eq_abs, abs_lt] at hx hy hz
    have hi := inv_pos.2 hM
    have e : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 0 < 1 * _ + M
      linarith
    · show 1 * _ + M < _
      linarith
    · show -1 < M⁻¹ * _ + (0 : ℝ)
      nlinarith [mul_lt_mul_of_pos_left hy.1 hi]
    · show M⁻¹ * _ + (0 : ℝ) < 1
      nlinarith [mul_lt_mul_of_pos_left hy.2 hi]
    · show 0 < 1 * _ + M
      linarith
    · show 1 * _ + M < _
      linarith
  have hρ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have key := FramedTangleB.fixedEndIsotopic_ofFramedLink_of_family (by linarith) (by linarith)
    (fun u => affineImage (G (Real.smoothTransition u)) (boxScale _ hv) (M, 0, M))
    (fun j => ((boxScale _ hv).contDiff.comp ((hG.1 j).comp hs)).add contDiff_const)
    (fun j => (boxScale _ hv).contDiff.comp ((hG.2 j).comp hs)) fun u => hbox _ (hρ u)
  have e0 : G (Real.smoothTransition 0) = T.circleFramedLink := by
    rw [Real.smoothTransition.zero, h0]
  have e1 : G (Real.smoothTransition 1) = T'.circleFramedLink := by
    rw [Real.smoothTransition.one, h1]
  have k := key.isotopic.freeEndIsotopic
  simp only [e0, e1] at k
  exact (freeEndIsotopic_ofFramedLink T hM hv _).trans
    (k.trans (freeEndIsotopic_ofFramedLink T' hM hv _).symm)

/-- Tangles without arcs are isotopic when the framed links that they form are, whatever the
numbering of the components. -/
theorem freeEndIsotopic_of_equivalent {T T' : FramedTangleB 0 c}
    (h : T.circleFramedLink.Equivalent T'.circleFramedLink) : T.FreeEndIsotopic T' := by
  obtain ⟨σ, hσ⟩ := Knot.FramedLink.equivalent_iff.1 h
  have e : T.IsReparam (T.renumberCircles σ) :=
    ⟨Equiv.refl _, σ.symm, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall rfl rfl
      (fun i => i.elim0) fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t =>
        congrArg (T.circle · t) (σ.apply_symm_apply j)⟩, fun i => i.elim0, fun j t =>
        congrArg (T.circleFrame · t) (σ.apply_symm_apply j)⟩
  exact e.fixedEndIsotopic.isotopic.freeEndIsotopic.trans (freeEndIsotopic_of_isotopicB hσ)

end FurtherTheory
