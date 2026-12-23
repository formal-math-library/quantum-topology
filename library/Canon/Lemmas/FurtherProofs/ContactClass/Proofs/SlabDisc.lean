/-
Overtwisted discs with boundary in a slab about a page of an open book.
-/
import Canon.Lemmas.Manifold3.GrayStability
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.NormalContact
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PagePreserving
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.Push
import Canon.Lemmas.FurtherProofs.ContactClass.SkeletonPages
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold.DeRhamHomotopy

/-!
# Overtwisted discs with boundary in a slab

If an open book supports an overtwisted contact structure, there is an overtwisted disc whose
boundary lies in a thin slab about a given page, in general position with respect to the Liouville
field of the page.  The boundary is pushed from the opposite page, which it crosses off the
skeleton.

## Main results

* `ContactClass.BandedPlane.IsSlabChart.pullback`: slab charts are pulled back.
* `ContactClass.IsBookPage.exists_isDisc`: the overtwisted disc.
-/

open Set Filter Function Module Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

/-- Two numbers with one angle that differ by less than a full turn are equal. -/
theorem eq_of_neg_exp_eq {s t : ℝ} (h : -Complex.exp (s * Complex.I) = -Complex.exp (t * Complex.I))
    (hst : |s - t| < 2 * Real.pi) : s = t := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (neg_injective h)
  have h1 : s = t + m * (2 * Real.pi) := by
    have h2 : ((s : ℂ) - (t + m * (2 * Real.pi))) * Complex.I = 0 := by
      rw [sub_mul, hm]
      ring
    exact sub_eq_zero.1 (by exact_mod_cast (mul_eq_zero.1 h2).resolve_right Complex.I_ne_zero)
  rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_left Real.two_pi_pos] at hst
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
  rw [h1, hm0]
  simp

/-- The angle measured from the seam `-i`. -/
theorem seamAngle_neg_I_mem (z : ℂ) :
    seamAngle (-Complex.I) z ∈ Ioc (-(3 * Real.pi / 2)) (Real.pi / 2) := by
  have h := Complex.arg_mem_Ioc (-Complex.I * z)
  rw [seamAngle, neg_neg, Complex.arg_I]
  constructor <;> linarith [h.1, h.2]

/-- The angle measured from the seam `-i` is determined by the point of the circle. -/
theorem seamAngle_neg_I_eq {z : ℂ} {s : ℝ} (h : -Complex.exp (s * Complex.I) = z)
    (hs : s ∈ Ioc (-(3 * Real.pi / 2)) (Real.pi / 2)) : seamAngle (-Complex.I) z = s := by
  have h1 := seamAngle_neg_I_mem z
  refine eq_of_neg_exp_eq ((neg_exp_seamAngle (by simp) ?_).trans h.symm) (abs_lt.2 ⟨?_, ?_⟩)
  · rw [← h, norm_neg, Complex.norm_exp_ofReal_mul_I]
  · linarith [h1.1, hs.2, Real.pi_pos]
  · linarith [h1.2, hs.1, Real.pi_pos]

/-- The angle measured from the seam `-1` is determined by the point of the circle. -/
theorem seamAngle_neg_one_eq {z : ℂ} {s : ℝ} (h : -Complex.exp (s * Complex.I) = z)
    (hs : s ∈ Ioc (-Real.pi) Real.pi) : seamAngle (-1) z = s := by
  rw [seamAngle, neg_neg, Complex.arg_one, sub_zero, ← h, neg_one_mul, neg_neg,
    Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos |>.2]
  exact ⟨hs.1, hs.2.trans_eq (by ring)⟩

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- A slab chart is pulled back by an injective map, up to a shift of the height. -/
theorem BandedPlane.IsSlabChart.pullback {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M} {τ : M → ℝ}
    {q : M → Y} (hW : B.IsSlabChart lam α C W τ q) {ψ : M → M}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hinj : Injective ψ) {W' : Set M} (hW' : IsOpen W')
    {τ' : M → ℝ} {q' : M → Y} {c : ℝ}
    (h : ∀ x ∈ W', ψ x ∈ W ∧ τ' x = τ (ψ x) - c ∧ q' x = q (ψ x)) :
    B.IsSlabChart lam (Manifold.pullback (𝓡 3) (𝓡 3) ψ α) C W' τ' q' := by
  have hτ : ∀ x ∈ W', τ' =ᶠ[𝓝 x] fun y => τ (ψ y) - c := fun x hx => by
    filter_upwards [hW'.mem_nhds hx] with y hy using (h y hy).2.1
  have hq : ∀ x ∈ W', q' =ᶠ[𝓝 x] q ∘ ψ := fun x hx => by
    filter_upwards [hW'.mem_nhds hx] with y hy using (h y hy).2.2
  have h1 : ∀ x ∈ W', ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (τ ∘ ψ) x := fun x hx =>
    (hW.contMDiffOn_fst.contMDiffAt (hW.isOpen.mem_nhds (h x hx).1)).comp x (hψ x)
  have h2 : ∀ x ∈ W', ContMDiffAt (𝓡 3) (𝓡 2) ∞ (q ∘ ψ) x := fun x hx =>
    (hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds (h x hx).1)).comp x (hψ x)
  refine ⟨hW', fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => hinj ?_, fun x hx => ?_,
    hW.pos, fun x hx v => ?_⟩
  · exact (((h1 x hx).sub contMDiffAt_const).congr_of_eventuallyEq (hτ x hx)).contMDiffWithinAt
  · exact ((h2 x hx).congr_of_eventuallyEq (hq x hx)).contMDiffWithinAt
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hxy
    refine hW.injOn (h x hx).1 (h y hy).1 (Prod.ext ?_ ?_)
    · have h5 := (h x hx).2.1.symm.trans (h3.trans (h y hy).2.1)
      exact sub_left_inj.1 h5
    · exact (h x hx).2.2.symm.trans (h4.trans (h y hy).2.2)
  · rw [(h x hx).2.2]
    exact hW.height_pos _ (h x hx).1
  · have hpoint : ∀ {y y' : Y}, y = y' → ∀ w : EuclideanSpace ℝ (Fin 2),
        lam y ![w] = lam y' ![w] := by
      rintro y _ rfl w
      rfl
    have hn := hW.isOpen.mem_nhds (h x hx).1
    have hψx := hψ.mdifferentiableAt (x := x) (by simp)
    have h3 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ' x v) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x v)) := by
      have h4 := mfderiv_comp_apply x (g := fun r : ℝ => r - c)
        (differentiableAt_id.sub_const c).mdifferentiableAt
        ((h1 x hx).mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id] at h4
      rw [(hτ x hx).mfderiv_eq]
      exact h4.trans (mfderiv_comp_apply x ((hW.contMDiffOn_fst.contMDiffAt hn).mdifferentiableAt
        (by simp)) hψx v)
    have h5 : mfderiv (𝓡 3) (𝓡 2) q' x v =
        (show EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 3) (𝓡 2) q (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x v)) := by
      rw [(hq x hx).mfderiv_eq]
      exact mfderiv_comp_apply x ((hW.contMDiffOn_snd.contMDiffAt hn).mdifferentiableAt
        (by simp)) hψx v
    have h6 := hW.apply_eq (ψ x) (h x hx).1 (mfderiv (𝓡 3) (𝓡 3) ψ x v)
    rw [Manifold.pullback_apply, h3, h5, hpoint (h x hx).2.2, ← h6]
    exact congrArg _ (funext fun i => by fin_cases i; rfl)

variable [IsManifold (𝓡 2) ∞ Y] {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] {H : ℝ → M → M} {j : P → M} {φ : P → Y}

/-- Where the book function has norm one it is the angle, away from the thin tubes. -/
theorem IsBookPage.notMem_of_norm_eq_one (h : IsBookPage o π T H j B lam φ) {x : M}
    (hx : ‖bookFunction π T x‖ = 1) : x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      x ∉ ⋃ i, range (L i) ∧ bookFunction π T x = π x := by
  have h1 : x ∉ (T.scale (1 / 2) (by norm_num)).closedTube := fun hc => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hc
    rw [mem_closedBall_zero_iff] at hw
    have h2 : ‖((1 / 2 : ℝ) : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg one_half_pos.le]
      linarith
    rw [Knot.Tube.scale_apply, bookFunction_apply, radialMap_of_le h2] at hx
    linarith
  have h2 : x ∉ ⋃ i, range (L i) := fun hb => h1 (by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨i, (s, 0), ⟨mem_univ _, by simp⟩, (T.scale _ _).core i s⟩)
  refine ⟨h1, h2, ?_⟩
  rw [(bookFunction_eq_norm_mul (fun x hx => (h.isOpenBook.1 x hx).2.1) h.angle_tube h2).1, hx]
  simp

/-- Pages with an angle near `0` or `π` lie in the domain of the coordinates. -/
theorem IsBookPage.mem_of_bookFunction_eq (h : IsBookPage o π T H j B lam φ) {x : M} {s : ℝ}
    (hx : bookFunction π T x = -Complex.exp (s * Complex.I)) (hs : Real.sin s < 1 / 2)
    (hs' : s ∈ Ioc (-(3 * Real.pi / 2)) (Real.pi / 2)) :
    (x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im) ∧
      seamAngle (-Complex.I) (π x) = s := by
  obtain ⟨h1, -, h3⟩ := h.notMem_of_norm_eq_one
    (by rw [hx, norm_neg, Complex.norm_exp_ofReal_mul_I] : ‖bookFunction π T x‖ = 1)
  refine ⟨⟨h1, ?_⟩, seamAngle_neg_I_eq (hx.symm.trans h3) hs'⟩
  rw [← h3, hx, Complex.neg_im, Complex.exp_ofReal_mul_I_im]
  linarith

/-- The turn keeps the complement of the thin tubes. -/
theorem IsBookPage.turn_notMem_closedTube (h : IsBookPage o π T H j B lam φ) {x : M}
    (hx : x ∉ (T.scale (1 / 2) (by norm_num)).closedTube) (c : ℝ) :
    H c x ∉ (T.scale (1 / 2) (by norm_num)).closedTube := fun hc => hx (by
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, h1⟩ := mem_iUnion.1 hc
  rw [mem_closedBall_zero_iff] at hw
  have h2 : x = H (-c) (H c x) := by rw [← h.turn_add, neg_add_cancel, h.turn_zero]
  have h3 : ‖((1 / 2 : ℝ) : ℂ) * w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg one_half_pos.le]
    linarith
  rw [Knot.Tube.scale_apply] at h1
  rw [h2, ← h1, h.turn_tube i (t, _) h3]
  refine mem_iUnion.2 ⟨i, (t, Complex.exp ((-c : ℝ) * Complex.I) * w), ⟨mem_univ _, ?_⟩, ?_⟩
  · rwa [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [Knot.Tube.scale_apply]
    exact congrArg (fun w => T i (t, w)) (by ring))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The binding lies in the thin tubes. -/
theorem notMem_binding {x : M} (hx : x ∉ (T.scale (1 / 2) (by norm_num)).closedTube) :
    x ∉ ⋃ i, range (L i) := fun hb => hx (by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hb
  exact mem_iUnion.2 ⟨i, (s, 0), ⟨mem_univ _, by simp⟩, (T.scale _ _).core i s⟩)

/-- On a page the imaginary part of the derivative of the book function is the derivative of the
angle. -/
theorem IsBookPage.im_mul_dC_bookFunction [T2Space M] (h : IsBookPage o π T H j B lam φ) {x : M}
    (hx : x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im) {u : ℂ}
    (hu : ‖u‖ = 1) (hux : u * bookFunction π T x = 1) (v : TangentSpace (𝓡 3) x) :
    (u * dC (bookFunction π T) x v).im =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => seamAngle (-Complex.I) (π x)) x v) := by
  have h1 : ‖bookFunction π T x‖ = 1 := by
    rw [← norm_one (α := ℂ), ← hux, norm_mul, hu, one_mul]
  obtain ⟨-, hxL, h2⟩ := h.notMem_of_norm_eq_one h1
  have h3 := h.isOpenBook.1 x hxL
  rw [h2] at hux
  have h4 : conj (π x) * π x = 1 := by rw [Complex.conj_mul', h3.2.1]; simp
  have h5 : u = conj (π x) :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hux) (hux.trans h4.symm)
  obtain ⟨r, hr⟩ := exists_dC_bookFunction_eq_add h.isOpenBook h.angle_tube hxL v
  rw [mfderiv_seamAngle h3.1 h3.2.1 (neg_I_mul_mem_slitPlane_of_lt h3.2.1 hx.2) v, hr, h1, one_smul,
    h5, mul_add, mul_smul_comm, h4]
  simp

/-- The two pages of angles near `0` and `π` that a factor turns to `1` and `-1`. -/
theorem IsBookPage.mem_of_mul_bookFunction_eq (h : IsBookPage o π T H j B lam φ) {c : ℝ}
    (hc : c ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) (x : M) :
    (Complex.exp (-c * Complex.I) * bookFunction π T x = 1 →
      (x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im) ∧
        seamAngle (-Complex.I) (π x) = c - Real.pi) ∧
    (Complex.exp (-c * Complex.I) * bookFunction π T x = -1 →
      (x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im) ∧
        seamAngle (-Complex.I) (π x) = c) := by
  have hsin : |Real.sin c| < 1 / 4 := Real.abs_sin_le_abs.trans_lt (abs_lt.2 hc)
  have hπ := Real.pi_gt_three
  have he : Complex.exp ((c - Real.pi : ℝ) * Complex.I) = -Complex.exp (c * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hu : ∀ {z w : ℂ}, Complex.exp (-c * Complex.I) * z = w →
      z = Complex.exp (c * Complex.I) * w := fun {z w} hz => by
    rw [← hz, ← mul_assoc, ← Complex.exp_add]
    simp
  refine ⟨fun hx => h.mem_of_bookFunction_eq (by rw [he, neg_neg, hu hx, mul_one]) ?_ ⟨?_, ?_⟩,
    fun hx => h.mem_of_bookFunction_eq (by rw [hu hx, mul_neg_one]) ?_ ⟨?_, ?_⟩⟩
  · rw [Real.sin_sub_pi]
    linarith [(abs_lt.1 hsin).1]
  · linarith [hc.1]
  · linarith [hc.2]
  · linarith [(abs_lt.1 hsin).2]
  · linarith [hc.1]
  · linarith [hc.2]

/-- Points near a page lie in a thin slab about it. -/
theorem IsBookPage.exists_slab [T2Space M] [CompactSpace M]
    (h : IsBookPage o π T H j B lam φ)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {q : M → Y}
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}
      (fun x => seamAngle (-Complex.I) (π x)) q)
    {c : ℝ} (hc : c ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ⊆ {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}, IsOpen N ∧
      (∀ x ∈ N, |seamAngle (-Complex.I) (π x) - c| < ε) ∧
      ∃ η > 0, ∀ x, ‖Complex.exp (-c * Complex.I) * bookFunction π T x + 1‖ < η → x ∈ N := by
  let N : Set M := {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im} ∩
    (fun x => seamAngle (-Complex.I) (π x)) ⁻¹' {t | |t - c| < ε}
  have hN : IsOpen N := hW.contMDiffOn_fst.continuousOn.isOpen_inter_preimage hW.isOpen
    (isOpen_lt (by fun_prop) continuous_const)
  have hF := ContactClass.contMDiff_bookFunction (fun x hx => (h.isOpenBook.1 x hx).1) h.angle_tube
  obtain ⟨η, hη, hηN⟩ := hN.isClosed_compl.isCompact.exists_forall_le' (a := 0)
    (f := fun x => ‖Complex.exp (-c * Complex.I) * bookFunction π T x + 1‖)
    (by have := hF.continuous; fun_prop) fun x hx => norm_pos_iff.2 fun h0 => hx (by
      obtain ⟨h3, h4⟩ := (h.mem_of_mul_bookFunction_eq hc x).2 (eq_neg_of_add_eq_zero_left h0)
      exact ⟨h3, by simpa [h4] using hε⟩)
  exact ⟨N, inter_subset_left, hN, fun x hx => hx.2, η, hη, fun x hx => by
    by_contra h1
    exact (hηN x h1).not_gt hx⟩

variable [Nonempty P]

/-- The turn shifts the height and keeps the coordinates of the page. -/
theorem IsBookPage.pageCoord_turn (h : IsBookPage o π T H j B lam φ) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) {c s : ℝ} (hs : -Complex.exp (s * Complex.I) = π x)
    (hs1 : s ∈ Ioc (-Real.pi) Real.pi) (hs2 : s + c ∈ Ioc (-(3 * Real.pi / 2)) (Real.pi / 2)) :
    seamAngle (-1) (π x) = s ∧ seamAngle (-Complex.I) (π (H c x)) = s + c ∧
      pageCoord π H j φ (-1) x = pageCoord π H j φ (-Complex.I) (H c x) := by
  have h1 := seamAngle_neg_one_eq hs hs1
  have h2 : seamAngle (-Complex.I) (π (H c x)) = s + c := by
    refine seamAngle_neg_I_eq ?_ hs2
    rw [h.angle_turn c x hx, ← hs, mul_neg, ← Complex.exp_add]
    push_cast
    ring_nf
  refine ⟨h1, h2, ?_⟩
  rw [pageCoord, pageCoord, h1, h2, ← h.turn_add]
  ring_nf

variable [T2Space M]

/-- The slab chart about a page is turned to one about the page of angle `π`. -/
theorem IsBookPage.isSlabChart_turn (h : IsBookPage o π T H j B lam φ)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ}
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}
      (fun x => seamAngle (-Complex.I) (π x)) (pageCoord π H j φ (-Complex.I)))
    {c : ℝ} (hc : c ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    B.IsSlabChart lam (Manifold.pullback (𝓡 3) (𝓡 3) (H c) α) C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π x)| < 1 / 4}
      (fun x => seamAngle (-1) (π x)) (pageCoord π H j φ (-1)) := by
  have hπ := Real.pi_gt_three
  refine hW.pullback (ψ := H c) (h.contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id))
    (fun x y hxy => ?_) ?_ (c := c) fun x hx => ?_
  · rw [← h.turn_zero x, ← h.turn_zero y, ← neg_add_cancel c, h.turn_add, h.turn_add, hxy]
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h1 := h.isOpenBook.1 x (notMem_binding hx.1)
    have h2 : -1 * π x ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h3 => ?_, fun h3 => ?_⟩
      · have h4 : |Complex.arg (-1 * π x) - Complex.arg (- -1)| < 1 / 4 := hx.2
        rw [h3, neg_neg, Complex.arg_one, sub_zero, abs_of_pos Real.pi_pos] at h4
        linarith
      · have h4 := h1.2.1
        rw [(mul_eq_zero.1 h3).resolve_left (by norm_num), norm_zero] at h4
        exact zero_ne_one h4
    have h3 := ((contDiffAt_seamAngle h2).continuousAt.comp h1.1.continuousAt).abs
    filter_upwards [(T.scale _ _).isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx.1,
      h3.eventually_lt_const hx.2] with y hy hy' using ⟨hy, hy'⟩
  · have h1 := notMem_binding hx.1
    have h2 := neg_exp_seamAngle (c := -1) (by simp) (h.isOpenBook.1 x h1).2.1
    have h3 := abs_lt.1 hx.2
    obtain ⟨h4, h5, h6⟩ := h.pageCoord_turn h1 (c := c) h2 ⟨by linarith [h3.1],
      by linarith [h3.2]⟩ ⟨by linarith [h3.1, hc.1], by linarith [h3.2, hc.2]⟩
    refine ⟨⟨h.turn_notMem_closedTube hx.1 c, ?_⟩, ?_, h6⟩
    · have h7 : |seamAngle (-1) (π x) + c| < 1 / 2 :=
        (abs_add_le _ _).trans_lt (by linarith [hx.2, abs_lt.2 hc])
      have h8 := (abs_lt.1 (Real.abs_sin_le_abs.trans_lt h7)).2
      rw [h.angle_turn c x h1]
      nth_rw 1 [← h2]
      rw [mul_neg, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_comm c, Complex.neg_im,
        Complex.exp_ofReal_mul_I_im]
      linarith
    · show _ = seamAngle (-Complex.I) (π (H c x)) - c
      rw [h5, add_sub_cancel_right]

variable [CompactSpace M]

/-- **A disc with boundary in a slab about some page.** -/
theorem IsBookPage.exists_isDisc_slab (h : IsBookPage o π T H j B lam φ)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} (hα : IsContactForm o α)
    (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ -1 / 2 < (π x).im}
      (fun x => seamAngle (-Complex.I) (π x)) (pageCoord π H j φ (-Complex.I)))
    {D : ℂ → M} (hD : IsOvertwisted.IsDisc α D) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Ioo (-(1 / 4) : ℝ) (1 / 4), ∃ D' : ℂ → M, IsOvertwisted.IsDisc α D' ∧
      (∀ z, ‖z‖ = 1 → (D' z ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
        -1 / 2 < (π (D' z)).im) ∧ |seamAngle (-Complex.I) (π (D' z)) - c| < ε) ∧
      {u ∈ Icc 0 (2 * Real.pi) | deriv (fun u : ℝ =>
        seamAngle (-Complex.I) (π (D' (Complex.exp (u * Complex.I))))) u = 0}.Finite ∧
      ∀ u, deriv (fun u : ℝ =>
        seamAngle (-Complex.I) (π (D' (Complex.exp (u * Complex.I))))) u = 0 →
        pageCoord π H j φ (-Complex.I) (D' (Complex.exp (u * Complex.I))) ∉
          B.skeleton ∪ B.cocores := by
  have hγ := isLegendrianCurve_of_isDisc hD
  obtain ⟨c', hc', hcs⟩ := hW.exists_notMem_skeleton h.isLiouville hγ.contMDiff hγ.apply_eq_zero
    (show -Real.pi - 1 / 4 < -Real.pi + 1 / 4 by linarith)
  obtain ⟨c, rfl⟩ : ∃ c, c' = c - Real.pi := ⟨c' + Real.pi, by ring⟩
  have hc : c ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
  have h1 := fun x => (h.mem_of_mul_bookFunction_eq hc x).1
  have hu1 : ‖Complex.exp (-c * Complex.I)‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I (-c)
  obtain ⟨N, hNW, hN, hNε, η, hη, hηN⟩ := h.exists_slab hW hc hε
  have hK : ∀ x ∈ D '' Metric.sphere 0 1,
      Complex.exp (-c * Complex.I) * bookFunction π T x = 1 →
        pageCoord π H j φ (-Complex.I) x ∉ B.skeleton := by
    rintro _ ⟨z, hz, rfl⟩ hx
    have h3 := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h3
    have h4 := hcs z.arg
    rw [h3] at h4
    exact h4 (h1 _ hx).1 (h1 _ hx).2
  obtain ⟨Φ, hΦ, hΦK⟩ := hW.exists_push h.isLiouville h.isOpenBook hα hα' h.preservesOrientation
    h.angle_tube hpos hrot hu1 (fun x hx => (h1 x hx).1)
    (fun x hx => h.im_mul_dC_bookFunction (h1 x hx).1 hu1 hx)
    ((isCompact_sphere (0 : ℂ) 1).image hD.1.continuous) hK hη
  obtain ⟨D', hD', hD'N, hfin, hcrit⟩ := hW.exists_isDisc hα h.isLiouville
    (isDisc_comp Φ (fun x => (hΦ x).imp fun r hr => ⟨hr.1.ne', hr.2⟩) hD) hN hNW
    fun z hz => hηN _ (hΦK _ ⟨z, by simpa using hz, rfl⟩)
  exact ⟨c, hc, D', hD', fun z hz => ⟨hNW (hD'N z hz), hNε _ (hD'N z hz)⟩, hfin, hcrit⟩

/-- **An overtwisted disc with boundary in a slab.**  A contact structure supported by an open book
with an explicit page is that of an adapted contact form which is a multiple of the angle added to
the Liouville form of the page near the page of angle `π`.  If it is overtwisted, there is an
overtwisted disc whose boundary lies as near to this page as one likes; the height of the boundary
has finitely many critical points, none over the skeleton or the middle of a band. -/
theorem IsBookPage.exists_isDisc (h : IsBookPage o π T H j B lam φ)
    {α₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα₀ : IsSupportingOpenBook o α₀ L π)
    (ho : IsOvertwisted α₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (C : ℝ) (D : ℂ → M),
      IsContactForm o α ∧ IsSupportingOpenBook.IsAdapted o L π α ∧
      B.IsSlabChart lam α C
        {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π x)| < 1 / 4}
        (fun x => seamAngle (-1) (π x)) (pageCoord π H j φ (-1)) ∧
      IsOvertwisted.IsDisc α D ∧
      (∀ z, ‖z‖ = 1 → D z ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
        |seamAngle (-1) (π (D z))| < min ε (1 / 4)) ∧
      {u ∈ Icc 0 (2 * Real.pi) | deriv (fun u : ℝ =>
        seamAngle (-1) (π (D (Complex.exp (u * Complex.I))))) u = 0}.Finite ∧
      ∀ u, deriv (fun u : ℝ => seamAngle (-1) (π (D (Complex.exp (u * Complex.I))))) u = 0 →
        pageCoord π H j φ (-1) (D (Complex.exp (u * Complex.I))) ∉ B.skeleton ∪ B.cocores := by
  obtain ⟨α, C, hα, hα', hpos, hrot, hW⟩ := h.exists_isSlabChart
  obtain ⟨-, -, β, hβ, hβ'⟩ := hα₀
  have hβc : IsContactForm o β := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := hβ
    exact h1 ▸ hA 1
  obtain ⟨D, hD⟩ := (isOvertwisted_iff_of_isContactIsotopic
    (isContactIsotopic_of_isAdapted h.isOpenBook hβc hβ' hα hα')).1
      ((isOvertwisted_iff_of_isContactIsotopic hβ).1 ho)
  obtain ⟨c, hc, D', hD', hDW, hfin, hcrit⟩ := h.exists_isDisc_slab hα hα' hpos hrot hW hD
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))
  have hπ := Real.pi_gt_three
  have hL : ∀ x ∉ (T.scale (1 / 2) (by norm_num)).closedTube, x ∉ ⋃ i, range (L i) :=
    fun x hx => notMem_binding hx
  have hHs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (H t) := fun t =>
    h.contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := ⟨⟨H (-c), H c, fun x => by rw [← h.turn_add, add_neg_cancel,
    h.turn_zero], fun x => by rw [← h.turn_add, neg_add_cancel, h.turn_zero]⟩, hHs _, hHs _⟩
  -- the boundary of the disc after the turn
  have hbd : ∀ z, ‖z‖ = 1 → H (-c) (D' z) ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      seamAngle (-1) (π (H (-c) (D' z))) = seamAngle (-Complex.I) (π (D' z)) - c ∧
      pageCoord π H j φ (-1) (H (-c) (D' z)) = pageCoord π H j φ (-Complex.I) (D' z) := by
    intro z hz
    obtain ⟨⟨h1, -⟩, h2⟩ := hDW z hz
    have h3 := h.turn_notMem_closedTube h1 (-c)
    have h4 := abs_lt.1 (h2.trans_le (min_le_right _ _))
    obtain ⟨h5, -, h6⟩ := h.pageCoord_turn (hL _ h3) (c := c)
      (s := seamAngle (-Complex.I) (π (D' z)) - c) (by
        rw [h.angle_turn _ _ (hL _ h1)]
        nth_rw 2 [← neg_exp_seamAngle (c := -Complex.I) (by simp)
          (h.isOpenBook.1 _ (hL _ h1)).2.1]
        rw [mul_neg, ← Complex.exp_add]
        push_cast
        ring_nf) ⟨by linarith [h4.1], by linarith [h4.2]⟩
      (by rw [sub_add_cancel]; exact seamAngle_neg_I_mem _)
    refine ⟨h3, h5, h6.trans ?_⟩
    rw [← h.turn_add, add_neg_cancel, h.turn_zero]
  have hfun : ∀ u : ℝ, deriv (fun u : ℝ =>
      seamAngle (-1) (π (H (-c) (D' (Complex.exp (u * Complex.I)))))) u =
        deriv (fun u : ℝ => seamAngle (-Complex.I) (π (D' (Complex.exp (u * Complex.I))))) u :=
    fun u => (congrArg (deriv · u)
      (funext fun u => (hbd _ (Complex.norm_exp_ofReal_mul_I u)).2.1)).trans (deriv_sub_const c)
  refine ⟨Manifold.pullback (𝓡 3) (𝓡 3) (H c) α, C, H (-c) ∘ D',
    isContactForm_pullback hα (hHs c) (h.preserves_turn c), ?_, h.isSlabChart_turn hW hc, ?_,
    fun z hz => ?_, ?_, ?_⟩
  · exact isAdapted_pullback_of_turn h.isOpenBook (hHs c) (h.preserves_turn c)
      (fun i t => h.turn_binding c _ (mem_iUnion.2 ⟨i, mem_range_self t⟩))
      (Complex.norm_exp_ofReal_mul_I c)
      (fun x hx => ⟨h.turn_notMem c hx, h.angle_turn c x hx⟩) hα.1 hα'
  · refine isDisc_comp Φ (fun x => ⟨1, one_ne_zero, fun v => ?_⟩) hD'
    have h1 := Manifold.pullback_comp' ((hHs c).mdifferentiable (by simp))
      ((hHs (-c)).mdifferentiable (by simp)) α
    have h2 : H c ∘ H (-c) = id := funext fun y => h.turn_neg c y
    rw [h2, Manifold.pullback_id'] at h1
    rw [one_mul]
    nth_rw 2 [h1]
    rw [Manifold.pullback_apply _ _ x]
    exact congrArg _ (funext fun i => by fin_cases i; rfl)
  · rw [comp_apply, (hbd z hz).2.1]
    exact ⟨(hbd z hz).1, (hDW z hz).2⟩
  · simpa only [comp_apply, hfun] using hfin
  · intro u hu
    simp only [comp_apply, hfun] at hu
    rw [comp_apply, (hbd _ (Complex.norm_exp_ofReal_mul_I u)).2.2]
    exact hcrit u hu

end ContactClass
