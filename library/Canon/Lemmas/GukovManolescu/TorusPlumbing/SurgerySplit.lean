import Canon.Lemmas.GukovManolescu.TorusPlumbing.DiscShift
import Canon.Lemmas.GukovManolescu.TorusPlumbing.MeridianSplit
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The slam-dunk for surgery maps

If a surgery map has the coefficient `p / q` on the component `j`, then with the meridian of `j`
appended the same manifold is the surgery with the coefficient `0` on `j`, along the tube twisted
`k` times, and `q / (k q - p)` on the meridian.  The map is changed only inside the tube of `j`.

## Main results

* `Manifold3.IsSurgeryMap.exists_split`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Manifold3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q : Fin n → ℤ} {g : Y → M}

/-- A surgery map is smooth and preserves orientation at the points off the link. -/
theorem IsSurgeryMap.contMDiffAt_preservesAt (hg : IsSurgeryMap oY T p q oM g) {x : Y}
    (hx : x ∈ L.complement) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x ∧ oY.PreservesAt oM g x := by
  obtain ⟨-, -, h, r, s, -, hgs, ⟨oU, hv, hg'⟩, -⟩ := hg
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x :=
    contMDiffAt_subtype_iff.1 (hgs (⟨x, hx⟩ : L.complement))
  exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
    (hv (⟨x, hx⟩ : L.complement)) (hg' ⟨x, hx⟩) (h1.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩

omit [T2Space Y] in
/-- A map smooth, orientation preserving and injective on an open set, read on that set, is an
open smooth embedding that preserves orientation. -/
theorem isOpenEmbedding_of_preservesAt {U : TopologicalSpace.Opens Y} {f : Y → M}
    (hs : ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x) (ho : ∀ x ∈ U, oY.PreservesAt oM f x)
    (hinj : InjOn f U) :
    Topology.IsOpenEmbedding (fun y : U => f y) ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => f y) ∧
      ∃ oU : Manifold.Orientation (𝓡 3) U,
        oU.Preserves oY Subtype.val ∧ oU.Preserves oM (fun y : U => f y) := by
  have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => f y) := fun y =>
    contMDiffAt_subtype_iff.2 (hs y y.2)
  have h2 : (oY.restrictOpens U).Preserves oM (fun y : U => f y) := fun y =>
    (ho y y.2).comp (g := f) (f := Subtype.val) (oY.restrictOpens_preserves U y)
      ((hs y y.2).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  refine ⟨.of_continuous_injective_isOpenMap h1.continuous
    (fun a b e => Subtype.ext (hinj a.2 b.2 e)) ?_, h1, _, oY.restrictOpens_preserves U, h2⟩
  exact Manifold.isOpenMap_of_bijective_mfderiv (h1.of_le (by simp)) fun y =>
    SurgeryData.bijective_mfderiv_of_preservesAt (h2 y)

open Knot (quarterShrink norm_quarterShrink_lt)

/-- **The slam-dunk.**  Splitting the coefficient `p j / q j` into `k` and `q j / (k q j - p j)`:
some change of the surgery map inside the tube of `j` is a surgery map along the tube of the link
with the meridian appended. -/
theorem IsSurgeryMap.exists_split (hg : IsSurgeryMap oY T p q oM g) (j : Fin n) (k : ℤ) :
    ∃ g' : Y → M,
      (∀ (L' : Knot.Link (𝓡 3) Y (n + 1)) (T' : Knot.Tube L'),
        (∀ a x, T' (Fin.castSucc a) x = T.splitBase j k a x) →
        (∀ x, T' (Fin.last n) x = T.meridianTubeMap j k x) →
        T'.PreservesOrientation oY →
        IsSurgeryMap oY T' (Fin.snoc (Function.update p j 0) (q j))
          (Fin.snoc (Function.update q j 1) (k * q j - p j)) oM g') ∧
      ∀ x : Y, (∀ z, T j z ≠ x) → g' x = g x := by
  obtain ⟨φ, R, hφs, hφb, hφd, hφ2, hφR⟩ := GukovManolescu.exists_discShift
  have hφ0 : φ 0 = -1 := by rw [hφ2 0 (by simp), zero_sub]
  have hφ1 : φ 1 = 0 := by rw [hφ2 1 (by simp), sub_self]
  have hφeq : ∀ {w}, φ w = 0 → w = 1 := fun e => hφb.1 (e.trans hφ1.symm)
  have hsmooth := fun {x} (hx : x ∈ L.complement) => hg.contMDiffAt_preservesAt hx
  have hgi := hg.injOn
  obtain ⟨hT2, hT, h, r, s, -, -, -, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  set H := T.shiftMap j k φ with hH
  refine ⟨g ∘ H, fun L' T' hT' hU hT'o => ?_, fun x hx => congrArg g
    (T.shiftMap_of_forall_ne j k fun z => hx _)⟩
  -- the complement of the longer link
  have hlast : ∀ t, L' (Fin.last n) t = T.puncture j k (-t, 0) := fun t => by
    rw [← T'.core, hU, Knot.Tube.meridianTubeMap]
    simp
  have hold : ∀ a t, L' (Fin.castSucc a) t = L a t := fun a t => by
    rw [← T'.core, hT', (T.splitBase j k).core]
  have hdom : (L'.complement : Set Y) = T.shiftDomain j k φ := by
    ext x
    simp only [SetLike.mem_coe, Knot.Link.mem_complement, Fin.forall_fin_succ', hold, hlast]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(L.mem_complement x).2 h1, fun z hz h0 => h2 (-z.1) ?_⟩
      rw [← hz]
      exact (T.puncture_eq_iff j k).2 ⟨by simp [hφeq h0], 0, by simp⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(L.mem_complement x).1 h1, fun t e => h2 _ e (by simpa using hφ1)⟩
  have hHmem : ∀ x ∈ L'.complement, H x ∈ L.complement := fun x hx =>
    T.shiftMap_mem_complement j k ((hdom ▸ hx : x ∈ T.shiftDomain j k φ)).1
  have himg : ∀ x ∈ L'.complement, g (H x) ∈ range (fun y : L.complement => g y) := fun x hx =>
    ⟨⟨_, hHmem x hx⟩, rfl⟩
  obtain ⟨hemb, hgs', hor⟩ := isOpenEmbedding_of_preservesAt (oY := oY) (oM := oM)
    (U := L'.complement) (f := g ∘ H)
    (fun x hx => (hsmooth (hHmem x hx)).1.comp x
      (T.contMDiffAt_shiftMap j k hT hφs hφd hφR (hdom ▸ hx)))
    (fun x hx => (hsmooth (hHmem x hx)).2.comp (T.preservesAt_shiftMap j k hT hφs hφd hφR (hdom ▸ hx))
      ((hsmooth (hHmem x hx)).1.mdifferentiableAt (by simp))
      ((T.contMDiffAt_shiftMap j k hT hφs hφd hφR (hdom ▸ hx)).mdifferentiableAt (by simp)))
    (hdom ▸ fun x hx y hy e => T.injOn_shiftMap j k hφb.1 hx hy
      (hgi (T.shiftMap_mem_complement j k hx.1) (T.shiftMap_mem_complement j k hy.1) e))
  -- the new solid tori
  set G : ℝ × ℂ → Y := fun x =>
    T.puncture j k (x.1, Complex.log (1 - quarterShrink x.2) + Real.pi * Complex.I) with hGdef
  set S : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, quarterShrink x.2)
  set A := angleChange (-1) 0 0 (-1)
  set h₀ : Fin n → ℝ × ℂ → M := Function.update h j (g ∘ G)
  set h₁ : ℝ × ℂ → M := h j ∘ S ∘ A
  have hh₁ : ∀ t z, h₁ (t, z) = h j (-t, quarterShrink (starRingEnd ℂ z)) := fun t z => by
    simp only [h₁, Function.comp_apply, A, angleChange_neg_one_neg_one, S]
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G :=
    (T.contMDiff_puncture j k).comp (contDiff_fst.prodMk
      (Knot.contDiff_log_quarterShrink_sub_one.comp contDiff_snd)).contMDiff
  have hGm : ∀ x, G x ∈ L.complement := fun x => T.puncture_mem_complement j k _
  have hGo : ∀ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      oY G x := fun x => by
    refine (T.preservesAt_puncture j k hT _).comp
      (Knot.preservesAt_discLift (ψ := fun w => quarterShrink w - 1)
        Knot.contDiff_log_quarterShrink_sub_one.contDiffAt ?_
        (.of_forall Knot.exp_log_quarterShrink_sub_one))
      ((T.contMDiff_puncture j k).mdifferentiableAt (by simp))
      ((contDiff_fst.prodMk (Knot.contDiff_log_quarterShrink_sub_one.comp
        contDiff_snd)).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    rw [fderiv_sub_const]
    exact Knot.det_fderiv_quarterShrink_pos _
  have hS : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ S :=
    (contDiff_fst.prodMk (Knot.contDiff_quarterShrink.comp contDiff_snd)).contMDiff
  have hSo : ∀ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) S x := fun x => by
    have hd : HasFDerivAt S ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (fderiv ℝ quarterShrink x.2)) x :=
      (hasFDerivAt_id x.1).prodMap x
        ((Knot.contDiff_quarterShrink.differentiable (by simp)) _).hasFDerivAt
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hd.fderiv]
    change 0 < LinearMap.det _
    rw [ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_prodMap,
      LinearMap.det_id, one_mul]
    exact Knot.det_fderiv_quarterShrink_pos _
  -- a point of an old solid torus off its core
  have hpoint : ∀ (b : Fin n) (t : ℝ) (w : ℂ), w ≠ 0 → ∃ τ φ' : ℝ,
      h b (t, w) = g (T b (τ, Complex.exp ((Real.log ‖w‖ : ℂ) + (φ' : ℂ) * Complex.I))) := by
    intro b t w hw
    refine ⟨q b * w.arg + s b * t, p b * w.arg + r b * t, ?_⟩
    have e : Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
        Complex.norm_mul_exp_arg_mul_I]
    exact ((hglue b ⟨_, T.mem_complement b _ (Complex.exp_ne_zero _)⟩ t (Real.log ‖w‖) w.arg
      rfl).trans (by rw [e])).symm
  have hGfar : ∀ z x, ‖(x : ℂ)‖ < 1 / 4 → x ≠ 0 → ∀ τ φ' : ℝ,
      G z ≠ T j (τ, Complex.exp ((Real.log ‖x‖ : ℂ) + (φ' : ℂ) * Complex.I)) := by
    intro z x hx hx0 τ φ' e
    rw [hGdef, T.apply_exp_eq_puncture j k] at e
    have h1 := congrArg norm ((T.puncture_eq_iff j k).1 e).1
    rw [Knot.exp_log_quarterShrink_sub_one, Complex.norm_exp] at h1
    simp [Real.exp_log (norm_pos_iff.2 hx0)] at h1
    have h2 := norm_sub_norm_le (1 : ℂ) (quarterShrink z.2)
    rw [norm_sub_rev, norm_one] at h2
    linarith [norm_quarterShrink_lt z.2]
  refine ⟨hT2, hT'o, Fin.snoc h₀ h₁, Fin.snoc (Function.update r j (-1)) (s j),
    Fin.snoc (Function.update s j 0) (k * s j - r j), hemb, hgs', hor, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ fun a => ?_
    · rw [Fin.snoc_last]
      exact (hhs j).comp (hS.comp A.contMDiff)
    · rw [Fin.snoc_castSucc]
      rcases eq_or_ne a j with rfl | ha
      · simp only [h₀, Function.update_self]
        exact fun x => (hsmooth (hGm x)).1.comp x (hG x)
      · simp only [h₀, Function.update_of_ne ha]
        exact hhs a
  · refine Fin.lastCases ?_ fun a => ?_
    · rw [Fin.snoc_last]
      exact fun x => (hho j _).comp ((hSo _).comp (preservesAt_angleChange (by norm_num) x)
          (hS.mdifferentiableAt (by simp)) A.differentiableAt.mdifferentiableAt)
        ((hhs j).mdifferentiableAt (by simp))
        ((hS.mdifferentiableAt (by simp)).comp x A.differentiableAt.mdifferentiableAt)
    · rw [Fin.snoc_castSucc]
      rcases eq_or_ne a j with rfl | ha
      · simp only [h₀, Function.update_self]
        exact fun x => (hsmooth (hGm x)).2.comp (hGo x)
          ((hsmooth (hGm x)).1.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
      · simp only [h₀, Function.update_of_ne ha]
        exact hho a
  · -- covering
    refine eq_univ_of_forall fun x => ?_
    have hrg : ∀ y ∈ L.complement, g y ∈ range (fun y : L'.complement => (g ∘ H) y) ∪
        ⋃ i, range (Fin.snoc (α := fun _ => ℝ × ℂ → M) h₀ h₁ i) := by
      intro y hy
      by_cases hy' : ∀ z, T.puncture j k z = y → Complex.exp z.2 ≠ φ 0
      · obtain ⟨x', hx', rfl⟩ : y ∈ H '' T.shiftDomain j k φ := by
          rw [hH, T.image_shiftMap j k hφb]; exact ⟨hy, hy'⟩
        exact Or.inl ⟨⟨x', (hdom.symm ▸ hx' : x' ∈ (L'.complement : Set Y))⟩, rfl⟩
      · push Not at hy'
        obtain ⟨z, rfl, hz⟩ := hy'
        refine Or.inr (mem_iUnion.2 ⟨j.castSucc, (z.1, 0), ?_⟩)
        rw [Fin.snoc_castSucc]
        simp only [h₀, Function.update_self, Function.comp_apply, G]
        refine congrArg g ((T.puncture_eq_iff j k).2 ⟨?_, 0, by simp⟩)
        rw [Knot.exp_log_quarterShrink_sub_one, hz, hφ0]
        simp [quarterShrink]
    rcases (hcov ▸ mem_univ x : x ∈ _) with ⟨y, rfl⟩ | hx
    · exact hrg y y.2
    · obtain ⟨a, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_ne a j with rfl | ha
      · rcases eq_or_ne w 0 with rfl | hw
        · refine Or.inr (mem_iUnion.2 ⟨Fin.last n, (-t, 0), ?_⟩)
          rw [Fin.snoc_last, hh₁]
          simp [quarterShrink]
        · obtain ⟨τ, φ', e⟩ := hpoint a t w hw
          rw [e]
          exact hrg _ (T.mem_complement a _ (Complex.exp_ne_zero _))
      · exact Or.inr (mem_iUnion.2 ⟨a.castSucc, (t, w), by
          rw [Fin.snoc_castSucc]; simp only [h₀, Function.update_of_ne ha]⟩)
  · refine Fin.lastCases ?_ fun a => ?_
    · simp only [Fin.snoc_last]
      linear_combination hdet j
    · simp only [Fin.snoc_castSucc]
      rcases eq_or_ne a j with rfl | ha
      · simp only [Function.update_self]; norm_num
      · simp only [Function.update_of_ne ha]; exact hdet a
  · -- gluing
    refine Fin.lastCases ?_ fun a => ?_
    · intro y t u θ hy
      simp only [Fin.snoc_last, Int.cast_sub, Int.cast_mul] at hy ⊢
      obtain ⟨ρ, hρ⟩ := Knot.exists_quarterShrink_exp u
      set a' : ℝ := ((k : ℝ) * q j - p j) * θ + ((k : ℝ) * s j - r j) * t
      set φ' : ℝ := (q j : ℝ) * θ + (s j : ℝ) * t
      have hc : ∀ x : ℝ, starRingEnd ℂ (Complex.exp ((u : ℂ) + (x : ℂ) * Complex.I)) =
          Complex.exp ((u : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) := fun x => by
        rw [← Complex.exp_conj]
        simp
      rw [hU, Knot.Tube.meridianTubeMap, hc, hρ] at hy
      have hn : ‖(1 : ℂ) + Complex.exp ((ρ : ℂ) + ((-φ' : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
        rw [← hρ]
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        linarith [norm_quarterShrink_lt (Complex.exp ((u : ℂ) + ((-φ' : ℝ) : ℂ) * Complex.I))]
      have hne := Complex.slitPlane_ne_zero (Knot.one_add_quarterShrink_mem_slitPlane
        (Complex.exp ((u : ℂ) + ((-φ' : ℝ) : ℂ) * Complex.I)))
      rw [hρ] at hne
      have h1 : H y = T.puncture j k (-a', (ρ : ℂ) + ((-φ' : ℝ) : ℂ) * Complex.I) := by
        rw [hH, hy]
        refine T.shiftMap_puncture j k ?_
        rw [Complex.exp_log hne, hφ2 _ hn, add_sub_cancel_left]
      change g (H y) = _
      rw [hh₁, hc, hρ]
      refine hglue j ⟨_, hHmem _ y.2⟩ (-t) ρ (-θ) (h1.trans ?_)
      rw [Knot.Tube.puncture_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_add, add_zero]
      refine congrArg (T j) (Prod.ext (by simp only [φ']; ring) (congrArg Complex.exp ?_))
      simp only [a', φ']
      push_cast
      ring
    · intro y t u θ hy
      simp only [Fin.snoc_castSucc, hT'] at hy ⊢
      rcases eq_or_ne a j with rfl | ha
      · simp only [h₀, Function.update_self, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul,
          zero_mul, add_zero, zero_add, neg_mul, Knot.Tube.splitBase_self] at hy ⊢
        obtain ⟨ρ, hρ⟩ := Knot.exists_quarterShrink_exp u
        have hy' : (y : Y) = T.puncture a k (t, (ρ : ℂ) + (θ : ℂ) * Complex.I) := by
          rw [hy, hρ, ← Complex.exp_add, Knot.Tube.puncture_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_zero, zero_add, add_zero]
          refine congrArg (T a) (Prod.ext rfl (congrArg Complex.exp ?_))
          push_cast
          ring
        refine congrArg g (?_ : H y = G _)
        rw [hH, hy']
        refine T.shiftMap_puncture a k ?_
        rw [Knot.exp_log_quarterShrink_sub_one, ← hρ, hφ2]
        linarith [norm_quarterShrink_lt (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))]
      · simp only [h₀, Function.update_of_ne ha, Knot.Tube.splitBase_of_ne _ _ _ ha] at hy ⊢
        have hm : (y : Y) ∈ L.complement := hy ▸ T.mem_complement a _ (Complex.exp_ne_zero _)
        change g (H y) = _
        rw [show H y = (y : Y) by rw [hH, hy]; exact T.shiftMap_apply_of_ne j k ha _]
        exact hglue a ⟨y, hm⟩ t u θ hy
  · -- the new solid tori are embedded
    have hjb : ∀ (b : Fin n) (z : ℝ × ℂ) (t : ℝ) (w : ℂ),
        (b = j → ‖w‖ < 1 / 4) → g (G z) ≠ h b (t, w) := by
      intro b z t w hb e
      rcases eq_or_ne w 0 with rfl | hw
      · exact hcore b t ⟨⟨_, hGm z⟩, e⟩
      · obtain ⟨τ, φ', e'⟩ := hpoint b t w hw
        have e'' := hgi (hGm z) (T.mem_complement b _ (Complex.exp_ne_zero _)) (e.trans e')
        rcases eq_or_ne b j with rfl | hbj
        · exact hGfar z w (hb rfl) hw τ φ' e''
        · exact T.puncture_ne j k hbj _ _ e''
    intro i l t t' w w' e
    induction i using Fin.lastCases <;> induction l using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, hh₁] at e
    · obtain ⟨-, hw, m, hm⟩ := hinj j j _ _ _ _ e
      exact ⟨rfl, (starRingEnd ℂ).injective (Knot.radialShrink_injective (by norm_num) hw),
        -m, by push_cast; linarith⟩
    · rename_i b
      rcases eq_or_ne b j with rfl | hb
      · simp only [h₀, Function.update_self] at e
        exact absurd e.symm (hjb _ _ _ _ fun _ => norm_quarterShrink_lt _)
      · simp only [h₀, Function.update_of_ne hb] at e
        exact absurd (hinj _ _ _ _ _ _ e).1 hb.symm
    · rename_i a
      rcases eq_or_ne a j with rfl | ha
      · simp only [h₀, Function.update_self] at e
        exact absurd e (hjb _ _ _ _ fun _ => norm_quarterShrink_lt _)
      · simp only [h₀, Function.update_of_ne ha] at e
        exact absurd (hinj _ _ _ _ _ _ e).1 ha
    · rename_i a b
      rcases eq_or_ne a j with ha | ha <;> rcases eq_or_ne b j with hb | hb
      · rw [ha, hb] at e ⊢
        simp only [h₀, Function.update_self, Function.comp_apply] at e
        have e' := hgi (hGm _) (hGm _) e
        simp only [hGdef, Knot.Tube.puncture_eq_iff, Knot.exp_log_quarterShrink_sub_one,
          sub_left_inj] at e'
        exact ⟨rfl, Knot.radialShrink_injective (by norm_num) e'.1, e'.2⟩
      · rw [ha] at e
        simp only [h₀, Function.update_self, Function.update_of_ne hb, Function.comp_apply] at e
        exact absurd e (hjb _ _ _ _ fun hh => absurd hh hb)
      · rw [hb] at e
        simp only [h₀, Function.update_self, Function.update_of_ne ha, Function.comp_apply] at e
        exact absurd e.symm (hjb _ _ _ _ fun hh => absurd hh ha)
      · simp only [h₀, Function.update_of_ne ha, Function.update_of_ne hb] at e
        obtain ⟨hab, hw⟩ := hinj _ _ _ _ _ _ e
        exact ⟨congrArg _ hab, hw⟩
  · -- the new cores
    refine Fin.lastCases ?_ fun a => ?_ <;> intro t ⟨y, hy⟩
    · simp only [Fin.snoc_last, hh₁] at hy
      refine hcore j (-t) ⟨⟨_, hHmem _ y.2⟩, hy.trans ?_⟩
      simp [quarterShrink]
    · simp only [Fin.snoc_castSucc] at hy
      rcases eq_or_ne a j with rfl | ha
      · simp only [h₀, Function.update_self] at hy
        have e : H y = G (t, 0) := hgi (hHmem _ y.2) (hGm _) hy
        have hy2 : H y ∈ H '' T.shiftDomain a k φ :=
          ⟨y, (hdom ▸ y.2 : (y : Y) ∈ T.shiftDomain a k φ), rfl⟩
        rw [hH, T.image_shiftMap a k hφb] at hy2
        refine hy2.2 _ e.symm ?_
        rw [Knot.exp_log_quarterShrink_sub_one, hφ0]
        simp [quarterShrink]
      · simp only [h₀, Function.update_of_ne ha] at hy
        exact hcore a t ⟨⟨_, hHmem _ y.2⟩, hy⟩

end Manifold3

end
