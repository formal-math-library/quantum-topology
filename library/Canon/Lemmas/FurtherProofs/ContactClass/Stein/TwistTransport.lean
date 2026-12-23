/-
The transport of the pages through a cut of an open book.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutTrivialisation
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TwistCoordinate

/-!
# The transport through a cut

The transport of the pages to the page of angle `π` along a cut trivialisation of an open book is
not continuous at the cuts.  Near one cut it becomes smooth when it is twisted back behind the cut.

## Main definition

* `FurtherProofs.ContactClass.twistTransport`: the smooth transport through a cut.

## Main results

* `FurtherProofs.ContactClass.IsCutTrivialisation.contMDiffAt_twistTransport`: it is smooth.
* `FurtherProofs.ContactClass.IsCutTrivialisation.annulusTwist_twistTransport`: behind the cut it
  differs from the given transport by the twist.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function

noncomputable section

namespace FurtherProofs.ContactClass

/-- The transport `τ`, changed in the solid torus `U`, where it has the coordinate `σ` of the
annulus `A`. -/
def twistTransport {M : Type*} (U : ℝ × ℂ → M) (A : ℂ → M) (r : ℝ) (σ : ℝ × ℂ → ℂ) (τ : M → M)
    (x : M) : M :=
  open scoped Classical in
  if h : ∃ q : ℝ × ℂ, q.2 ∈ twistBox r ∧ U q = x then A (σ h.choose) else τ x

/-- Angles between `-π` and `π` are equal if they give the same point of the circle. -/
theorem eq_of_exp_eq {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| < Real.pi)
    (h : (Circle.exp x : ℂ) = Circle.exp y) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext h)
  have h1 : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos,
      ← sub_eq_of_eq_add' hm]
    exact (abs_sub x y).trans_lt (by linarith)
  have h2 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  rw [hm, Int.abs_lt_one_iff.1 h2, Int.cast_zero, zero_mul, add_zero]

/-- Smooth maps of the product of the line and the plane are smooth maps of the vector space. -/
theorem contMDiffAt_prodSelf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℂ → F}
    {q : ℝ × ℂ} (hf : ContDiffAt ℝ ∞ f q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, F) ∞ f q := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hf.contMDiffAt

/-- The differential of a map of the product of the line and the plane is its derivative. -/
theorem mfderiv_prodSelf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℂ → F}
    {q : ℝ × ℂ} : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, F) f q = fderiv ℝ f q := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {κ : Type*} {o : Manifold.Orientation (𝓡 3) M}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {c δ : ℝ} {θ : κ → ℝ}
  {U : κ → ℝ × ℂ → M} {A : κ → ℂ → M} {γ : κ → ℝ × ℂ → ℂ} {τ : M → M}
  {v : (x : M) → TangentSpace (𝓡 3) x}

namespace IsCutTrivialisation

variable (h : IsCutTrivialisation o L π T c δ θ U A γ τ v)
include h

/-- The coordinates of the solid tori are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_torus (p : κ) (a : ℝ) {ζ : ℂ} (hζ : ζ ∈ cutBox δ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (U p) (a, ζ) := by
  have hO : IsOpen (univ ×ˢ cutBox δ : Set (ℝ × ℂ)) := isOpen_univ.prod (isOpen_cutBox δ)
  have hinj := h.injective_mfderiv_torus p (a, ζ) ⟨trivial, hζ⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ⟨hinj, ?_⟩
  · filter_upwards [hO.mem_nhds ⟨trivial, hζ⟩] with q hq
    exact (h.contMDiffOn_torus p).contMDiffAt (hO.mem_nhds hq)
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U p) (a, ζ)).toLinearMap))
      (by simp [Complex.finrank_real_complex])).1 hinj

/-- The solid tori miss the binding. -/
theorem torus_notMem_carrier (p : κ) (a : ℝ) {ζ : ℂ} (hζ : ζ ∈ cutBox δ) :
    U p (a, ζ) ∉ L.carrier := fun h' => h.torus_notMem p a ζ hζ (by
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 h'
  exact mem_iUnion.2 ⟨j, (s, 0), ⟨trivial, by simp⟩, (T.core j s).trans hs⟩)

/-- The angles of the solid tori lie between `-π` and `π`. -/
theorem abs_add_mul_lt (p : κ) {s : ℝ} (hs : |s| < δ) : |θ p + c * s| < Real.pi :=
  (abs_add_le _ _).trans_lt ((add_lt_add_right (by
    rw [abs_mul, abs_of_pos h.speed_pos]
    exact mul_lt_mul_of_pos_left hs h.speed_pos) _).trans (h.abs_add_lt p))

/-- The angle of a page determines the real part of the coordinate. -/
theorem eq_of_angle_eq (p : κ) {s s' : ℝ} (hs : |s| < δ) (hs' : |s'| < δ)
    (he : (Circle.exp (θ p + c * s) : ℂ) = Circle.exp (θ p + c * s')) : s = s' :=
  mul_left_cancel₀ h.speed_pos.ne' (add_left_cancel
    (eq_of_exp_eq (h.abs_add_mul_lt p hs).le (h.abs_add_mul_lt p hs') he))

/-- The solid tori lie over disjoint intervals of angles. -/
theorem eq_of_angle_eq' {p q : κ} {s s' : ℝ} (hs : |s| < δ) (hs' : |s'| < δ)
    (he : (Circle.exp (θ p + c * s) : ℂ) = Circle.exp (θ q + c * s')) : p = q := by
  by_contra hne
  have h1 := eq_of_exp_eq (h.abs_add_mul_lt p hs).le (h.abs_add_mul_lt q hs') he
  have h2 : 2 * (c * δ) ≤ |θ p - θ q| := h.le_abs_sub hne
  have h3 : θ p - θ q = c * (s' - s) := by linarith
  rw [h3, abs_mul, abs_of_pos h.speed_pos, mul_left_comm] at h2
  have h4 := le_of_mul_le_mul_left h2 h.speed_pos
  linarith [abs_sub s' s]

/-- On the pages near the page of angle `θ p + c s` the real part of the coordinate is near `s`. -/
theorem eventually_abs_sub_lt {x : M} (hx : ContinuousAt π x) (p : κ) {s : ℝ} (hs : |s| < δ)
    (hxs : π x = Circle.exp (θ p + c * s)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ s', |s'| < δ → π y = Circle.exp (θ p + c * s') → |s' - s| < ε := by
  have harg : ∀ s', |s'| < δ → (Circle.exp (θ p + c * s') : ℂ).arg = θ p + c * s' := fun s' hs' =>
    Circle.arg_exp (abs_lt.1 (h.abs_add_mul_lt p hs')).1 (abs_lt.1 (h.abs_add_mul_lt p hs')).2.le
  have h1 : ContinuousAt (fun y => (π y).arg) x := by
    refine ContinuousAt.comp (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ?_)) hx
    rw [hxs, harg s hs]
    exact ⟨(abs_lt.1 (h.abs_add_mul_lt p hs)).2.ne, Circle.coe_ne_zero _⟩
  filter_upwards [Metric.continuousAt_iff'.1 h1 (c * ε) (mul_pos h.speed_pos hε)]
    with y hy s' hs' hys
  rw [hys, hxs, harg s hs, harg s' hs', Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos h.speed_pos] at hy
  exact lt_of_mul_lt_mul_left hy h.speed_pos.le

/-- Only the points of one core lie on the cuts and on the pages near it. -/
theorem exists_core_eq {x : M} (hx : x ∈ cuts U) {p : κ} {s : ℝ} (hs : |s| < δ)
    (hxs : π x = Circle.exp (θ p + c * s)) : ∃ a, U p (a, 0) = x := by
  obtain ⟨q, a, rfl⟩ := hx
  have h0 : (0 : ℂ) ∈ cutBox δ := ⟨by simpa using h.width_pos, by simp⟩
  rw [h.angle_torus q a 0 h0] at hxs
  obtain rfl := h.eq_of_angle_eq' (by simpa using h.width_pos) hs hxs
  exact ⟨a, rfl⟩

/-- Compact parts of the solid tori are closed. -/
theorem isClosed_image_torus [T2Space M] (p : κ) {K : Set ℂ} (hK : IsCompact K)
    (hKδ : K ⊆ cutBox δ) : IsClosed (U p '' (univ ×ˢ K)) := by
  have he : U p '' (univ ×ˢ K) = U p '' (Icc 0 (2 * Real.pi) ×ˢ K) := by
    refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨a, ζ⟩, ⟨-, hζ⟩, rfl⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos a 0
    exact ⟨(a + k • (2 * Real.pi), ζ), ⟨⟨hk.1, (hk.2.trans_eq (zero_add _)).le⟩, hζ⟩,
      ((h.torus_eq_iff p _ _ _ (hKδ hζ) _ (hKδ hζ)).2 ⟨rfl, k, by rw [zsmul_eq_mul]⟩).symm⟩
  rw [he]
  exact ((isCompact_Icc.prod hK).image_of_continuousOn ((h.contMDiffOn_torus p).continuousOn.mono
    (prod_mono (subset_univ _) hKδ))).isClosed

/-- The differential of a map that reads in the annulus as `g`. -/
theorem mfderiv_torus_eq_zero_iff {p : κ} {a : ℝ} {ζ : ℂ} (hζ : ζ ∈ cutBox δ) {f : M → M}
    {g : ℝ × ℂ → ℂ} (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (U p (a, ζ)))
    (hg : ContDiffAt ℝ ∞ g (a, ζ)) (hn : 1 / 2 < ‖g (a, ζ)‖ ∧ ‖g (a, ζ)‖ < 3)
    (he : f ∘ U p =ᶠ[𝓝 (a, ζ)] A p ∘ g) (e : ℝ × ℂ) :
    mfderiv (𝓡 3) (𝓡 3) f (U p (a, ζ))
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U p) (a, ζ) e) = 0 ↔ fderiv ℝ g (a, ζ) e = 0 := by
  have hO : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h1 := mfderiv_comp_apply (a, ζ) hf
    ((h.isLocalDiffeomorphAt_torus p a hζ).contMDiffAt.mdifferentiableAt (by simp)) e
  have h2 := mfderiv_comp_apply (a, ζ) (((h.isTwistAnnulus p).contMDiffOn.contMDiffAt
    (hO.mem_nhds hn)).mdifferentiableAt (by simp))
      ((contMDiffAt_prodSelf hg).mdifferentiableAt (by simp)) e
  rw [mfderiv_prodSelf] at h2
  rw [← h1, he.mfderiv_eq]
  refine (iff_of_eq (congrArg (· = (0 : EuclideanSpace ℝ (Fin 3))) h2)).trans ?_
  exact map_eq_zero_iff _ ((h.isTwistAnnulus p).injective_mfderiv _ hn.1 hn.2)

variable {r : ℝ} {σ : ℝ × ℂ → ℂ} {p : κ} (hr : r ≤ δ) (hσ : IsTwistCoordinate (γ p) r σ)
include hr hσ

/-- The transport in the solid torus. -/
theorem twistTransport_torus (a : ℝ) {ζ : ℂ} (hζ : ζ ∈ twistBox r) :
    twistTransport (U p) (A p) r σ τ (U p (a, ζ)) = A p (σ (a, ζ)) := by
  have h0 : ∃ q : ℝ × ℂ, q.2 ∈ twistBox r ∧ U p q = U p (a, ζ) := ⟨(a, ζ), hζ, rfl⟩
  rw [twistTransport, dif_pos h0]
  obtain ⟨h1, h2⟩ := h0.choose_spec
  generalize h0.choose = q at h1 h2 ⊢
  obtain ⟨b, ζ'⟩ := q
  obtain ⟨rfl, k, rfl⟩ := (h.torus_eq_iff p _ _ _ (twistBox_subset hr h1) _
    (twistBox_subset hr hζ)).1 h2
  exact congrArg (A p) ((show Periodic (fun a => σ (a, ζ')) (2 * Real.pi) from
    fun a => hσ.apply_add a _).int_mul k b).symm

/-- The transport is changed only in the middle part of the solid torus and behind the cut. -/
theorem twistTransport_eventuallyEq [T2Space M] {x : M} (hx : ContinuousAt π x) {s : ℝ}
    (hs : |s| < r) (hxs : π x = Circle.exp (θ p + c * s))
    (hU : ∀ a ζ, -(r / 2) ≤ ζ.re → |ζ.re| < r → |ζ.im| ≤ 3 / 4 → U p (a, ζ) ≠ x) :
    twistTransport (U p) (A p) r σ τ =ᶠ[𝓝 x] τ := by
  obtain ⟨s₁, hs1, hs1'⟩ := exists_between hs
  have hs0 := abs_nonneg s
  let K : Set ℂ := Icc (-(r / 2)) s₁ ×ℂ Icc (-(3 / 4)) (3 / 4)
  have hKr : ∀ ζ ∈ K, |ζ.re| < r := fun ζ hζ =>
    abs_lt.2 ⟨by linarith [hζ.1.1], hζ.1.2.trans_lt hs1'⟩
  have hKb : ∀ ζ ∈ K, ζ ∈ twistBox r := fun ζ hζ =>
    ⟨hKr ζ hζ, (abs_le.2 hζ.2).trans_lt (by norm_num)⟩
  have hC : IsClosed (U p '' (univ ×ˢ K)) := h.isClosed_image_torus p
    (isCompact_Icc.reProdIm isCompact_Icc) fun ζ hζ => twistBox_subset hr (hKb ζ hζ)
  have hxC : x ∉ U p '' (univ ×ˢ K) := by
    rintro ⟨⟨a, ζ⟩, ⟨-, hζ⟩, rfl⟩
    exact hU a ζ hζ.1.1 (hKr ζ hζ) (abs_le.2 hζ.2) rfl
  filter_upwards [hC.isOpen_compl.mem_nhds hxC, h.eventually_abs_sub_lt hx p (hs.trans_le hr) hxs
    (sub_pos.2 hs1)] with y hy hys
  by_cases h0 : ∃ q : ℝ × ℂ, q.2 ∈ twistBox r ∧ U p q = y
  · obtain ⟨⟨a, ζ⟩, hζ, rfl⟩ := h0
    have hζ' := twistBox_subset hr hζ
    have h1 : ζ.re < -(r / 2) ∨ 3 / 4 < |ζ.im| := by
      by_contra! h1
      have h2 := hys ζ.re (hζ.1.trans_le hr) (h.angle_torus p a ζ hζ')
      exact hy ⟨(a, ζ), ⟨trivial, ⟨h1.1, by linarith [(abs_lt.1 h2).2, le_abs_self s]⟩,
        abs_le.1 h1.2⟩, rfl⟩
    rw [h.twistTransport_torus hr hσ a hζ, hσ.eq_coord a ζ hζ (h1.imp le_of_lt le_of_lt),
      h.transport_torus p a ζ hζ']
    rintro rfl
    rcases h1 with h1 | h1
    · simp only [Complex.zero_re] at h1
      linarith
    · norm_num at h1
  · exact dif_neg h0

/-- In the solid torus the transport reads as the coordinate `σ`. -/
theorem twistTransport_comp_eventuallyEq (a : ℝ) {ζ : ℂ} (hζ : ζ ∈ twistBox r) :
    twistTransport (U p) (A p) r σ τ ∘ U p =ᶠ[𝓝 (a, ζ)] A p ∘ σ := by
  filter_upwards [(isOpen_univ.prod (isOpen_twistBox r)).mem_nhds ⟨trivial, hζ⟩] with q hq
  exact h.twistTransport_torus hr hσ q.1 hq.2

/-- The transport through the cut is smooth. -/
theorem contMDiffAt_twistTransport [T2Space M] {x : M} (hx : ContinuousAt π x)
    (hxL : x ∉ L.carrier) {s : ℝ} (hs : |s| < r) (hxs : π x = Circle.exp (θ p + c * s)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (twistTransport (U p) (A p) r σ τ) x := by
  by_cases h0 : ∃ a, ∃ ζ ∈ twistBox r, U p (a, ζ) = x
  · obtain ⟨a, ζ, hζ, rfl⟩ := h0
    have hO : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} := (isOpen_lt continuous_const
      continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    refine (h.isLocalDiffeomorphAt_torus p a (twistBox_subset hr hζ)).contMDiffAt_comp_iff.1 ?_
    exact (((h.isTwistAnnulus p).contMDiffOn.contMDiffAt (hO.mem_nhds (hσ.norm_mem a ζ hζ))).comp
      (a, ζ) (contMDiffAt_prodSelf (hσ.contDiffOn.contDiffAt ((isOpen_univ.prod
        (isOpen_twistBox r)).mem_nhds ⟨trivial, hζ⟩)))).congr_of_eventuallyEq
          (h.twistTransport_comp_eventuallyEq hr hσ a hζ)
  · push Not at h0
    refine (h.contMDiffAt_transport x (not_or.2 ⟨hxL, fun hx' => ?_⟩)).congr_of_eventuallyEq
      (h.twistTransport_eventuallyEq hr hσ hx hs hxs fun a ζ _ h1 h2 =>
        h0 a ζ ⟨h1, h2.trans_lt (by norm_num)⟩)
    obtain ⟨a, ha⟩ := h.exists_core_eq hx' (hs.trans_le hr) hxs
    exact h0 a 0 ⟨by simpa using (abs_nonneg s).trans_lt hs, by norm_num⟩ ha

/-- Away from the core the transport through the cut is constant along the field of the cut
trivialisation. -/
theorem mfderiv_twistTransport_field [T2Space M] {x : M} (hx : ContinuousAt π x)
    (hxL : x ∉ L.carrier) {s : ℝ} (hs : |s| < r) (hxs : π x = Circle.exp (θ p + c * s))
    (hU : ∀ a ζ, |ζ.re| ≤ r / 2 → |ζ.im| ≤ 3 / 4 → U p (a, ζ) ≠ x) :
    mfderiv (𝓡 3) (𝓡 3) (twistTransport (U p) (A p) r σ τ) x (v x) = 0 := by
  have hr0 : 0 < r := (abs_nonneg s).trans_lt hs
  have hxc : x ∉ L.carrier ∪ cuts U := not_or.2 ⟨hxL, fun hx' => by
    obtain ⟨a, ha⟩ := h.exists_core_eq hx' (hs.trans_le hr) hxs
    exact hU a 0 (by simpa using (half_pos hr0).le) (by norm_num) ha⟩
  by_cases h0 : ∃ a, ∃ ζ ∈ twistBox r, r / 2 < ζ.re ∧ U p (a, ζ) = x
  · obtain ⟨a, ζ, hζ, hζr, rfl⟩ := h0
    have hζ' := twistBox_subset hr hζ
    have hre : 0 < ζ.re := (half_pos hr0).trans hζr
    have hO : IsOpen (univ ×ˢ cutBox δ : Set (ℝ × ℂ)) := isOpen_univ.prod (isOpen_cutBox δ)
    have hO' : IsOpen {q : ℝ × ℂ | r / 2 < q.2.re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
    let g : ℝ × ℂ → ℂ := fun q => γ p (q.1 + q.2.arg, q.2)
    let w : ℂ → ℂ := fun z => conj (planeTwist (conj z))
    have hg : ContDiffAt ℝ ∞ g (a, ζ) :=
      ((h.contDiffOn_coord p).contDiffAt (hO.mem_nhds ⟨trivial, hζ'⟩)).comp (a, ζ)
        ((contDiffAt_fst.add ((Manifold.contDiffAt_arg (Or.inl hre)).comp (a, ζ)
          contDiffAt_snd)).prodMk contDiffAt_snd)
    have hgn := h.norm_coord p (a + ζ.arg) ζ hζ' hζ.2.le
    have hw : ContDiffAt ℝ ∞ w (g (a, ζ)) :=
      Complex.conjCLE.contDiff.contDiffAt.comp _ ((contDiffAt_planeTwist (by
        rw [← norm_pos_iff, RCLike.norm_conj]
        exact one_half_pos.trans hgn.1)).comp _ Complex.conjCLE.contDiff.contDiffAt)
    have h1 : τ ∘ U p =ᶠ[𝓝 (a, ζ)] A p ∘ g := by
      filter_upwards [hO.mem_nhds ⟨trivial, hζ'⟩, hO'.mem_nhds hζr] with q hq hq'
      refine h.transport_torus p q.1 q.2 hq.2 fun h0 => ?_
      change r / 2 < q.2.re at hq'
      rw [h0, Complex.zero_re] at hq'
      linarith
    have h2 : twistTransport (U p) (A p) r σ τ ∘ U p =ᶠ[𝓝 (a, ζ)] A p ∘ (w ∘ g) := by
      filter_upwards [(isOpen_univ.prod (isOpen_twistBox r)).mem_nhds ⟨trivial, hζ⟩,
        hO'.mem_nhds hζr] with q hq hq'
      exact (h.twistTransport_torus hr hσ q.1 hq.2).trans
        (congrArg (A p) (hσ.eq_twist q.1 q.2 hq.2 (le_of_lt hq')))
    obtain ⟨e, he⟩ : ∃ e : ℝ × ℂ, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U p) (a, ζ) e =
        v (U p (a, ζ)) :=
      ((h.isLocalDiffeomorphAt_torus p a hζ').mfderivToContinuousLinearEquiv (by simp)).surjective _
    have h3 := h.mfderiv_transport _ hxc
    rw [← he] at h3 ⊢
    have h4 := (h.mfderiv_torus_eq_zero_iff hζ' ((h.contMDiffAt_transport _ hxc).mdifferentiableAt
      (by simp)) hg hgn h1 _).1 h3
    refine (h.mfderiv_torus_eq_zero_iff hζ' ((h.contMDiffAt_twistTransport hr hσ hx hxL hs
      hxs).mdifferentiableAt (by simp)) (hw.comp _ hg) ?_ h2 _).2 ?_
    · simpa only [comp_apply, w, RCLike.norm_conj, norm_planeTwist] using hgn
    · rw [fderiv_comp _ (hw.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, h4, map_zero]
  · rw [(h.twistTransport_eventuallyEq hr hσ hx hs hxs fun a ζ h1 h2 h3 h4 => ?_).mfderiv_eq]
    · exact h.mfderiv_transport x hxc
    · refine h0 ⟨a, ζ, ⟨h2, h3.trans_lt (by norm_num)⟩, ?_, h4⟩
      by_contra! h5
      exact hU a ζ (abs_le.2 ⟨h1, h5⟩) h3 h4

/-- Before the cut the transport through the cut is the given one. -/
theorem twistTransport_of_le {x : M} {s : ℝ} (hs : |s| < r)
    (hxs : π x = Circle.exp (θ p + c * s)) (hs' : s ≤ -(r / 2)) :
    twistTransport (U p) (A p) r σ τ x = τ x := by
  by_cases h0 : ∃ q : ℝ × ℂ, q.2 ∈ twistBox r ∧ U p q = x
  · obtain ⟨⟨a, ζ⟩, hζ, rfl⟩ := h0
    have hζ' := twistBox_subset hr hζ
    have h1 : ζ.re = s := h.eq_of_angle_eq p hζ'.1 (hs.trans_le hr)
      ((h.angle_torus p a ζ hζ').symm.trans hxs)
    rw [h.twistTransport_torus hr hσ a hζ, hσ.eq_coord a ζ hζ (Or.inl (h1.trans_le hs')),
      h.transport_torus p a ζ hζ']
    rintro rfl
    rw [Complex.zero_re] at h1
    linarith [abs_nonneg s]
  · exact dif_neg h0

/-- Behind the cut the transport through the cut differs from the given one by the twist. -/
theorem annulusTwist_twistTransport {x : M} (hxL : x ∉ L.carrier) {s : ℝ} (hs : |s| < r)
    (hxs : π x = Circle.exp (θ p + c * s)) (hs' : r / 2 ≤ s) :
    annulusTwist (A p) (twistTransport (U p) (A p) r σ τ x) = τ x := by
  by_cases h0 : ∃ q : ℝ × ℂ, q.2 ∈ twistBox r ∧ U p q = x
  · obtain ⟨⟨a, ζ⟩, hζ, rfl⟩ := h0
    have hζ' := twistBox_subset hr hζ
    have h1 : ζ.re = s := h.eq_of_angle_eq p hζ'.1 (hs.trans_le hr)
      ((h.angle_torus p a ζ hζ').symm.trans hxs)
    rw [h.twistTransport_torus hr hσ a hζ, annulusTwist_apply (h.isTwistAnnulus p).injOn
      (hσ.norm_mem a ζ hζ).1 (hσ.norm_mem a ζ hζ).2, hσ.eq_twist a ζ hζ (hs'.trans_eq h1.symm),
      planeTwist_conj_planeTwist, Complex.conj_conj, h.transport_torus p a ζ hζ']
    rintro rfl
    rw [Complex.zero_re] at h1
    linarith [abs_nonneg s]
  · have h1 : twistTransport (U p) (A p) r σ τ x = τ x := dif_neg h0
    have hxc : x ∉ L.carrier ∪ cuts U := not_or.2 ⟨hxL, fun hx' => by
      obtain ⟨a, ha⟩ := h.exists_core_eq hx' (hs.trans_le hr) hxs
      exact h0 ⟨(a, 0), ⟨by simpa using (abs_nonneg s).trans_lt hs, by norm_num⟩, ha⟩⟩
    rw [h1]
    refine annulusTwist_eq_self fun z hz hz' hzx => ?_
    obtain ⟨a, ζ, hζ, hi, rfl⟩ := h.exists_torus_eq p x hxc s (hs.trans_le hr) hxs z hz hz' hzx.symm
    have h1 : ζ.re = s := h.eq_of_angle_eq p hζ.1 (hs.trans_le hr)
      ((h.angle_torus p a ζ hζ).symm.trans hxs)
    exact h0 ⟨(a, ζ), ⟨by rwa [h1], hi.trans_lt (by norm_num)⟩, rfl⟩

end IsCutTrivialisation

end FurtherProofs.ContactClass
