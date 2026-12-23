import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.PuncturedPlane
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Separation.Lemmas

/-!
# Maps to the circle dual to a domain

Let `θ` be a map to the circle dual to the domain `φ` (`HeegaardFloer.HasChernPairing.IsDual`).
On the surface off the circles `φ` is the difference of two lifts of `θ`, one continuous off the
lower circles and the other off the upper circles.  So `φ` is constant on the regions and obeys
the corner rule at every crossing.  If the data form a pointed Heegaard diagram, two maps dual
to `φ` differ by the exponential of a real function: their quotient lifts on the surface, the
finitely many crossings included, and a lift on the surface extends over either handlebody,
which is swept out from the bottom of its boundary.  So the pairing with the first Chern class
has one value on every pointed Heegaard diagram.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.isPeriodicDomain_of_isDual`: a domain
  with a dual map is periodic.
* `FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.exists_lift_of_isHeegaardSplitting`:
  lifts from the surface.
* `FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.exists_lift_of_isDual`: two dual maps
  differ by an exponential.
* `FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.hasChernPairing_unique`: the value of the
  pairing is unique. -/

open scoped Manifold ContDiff Topology Real unitInterval

open Set Filter Manifold Metric

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible

open FurtherProofs.DInvariant

open _root_.HeegaardFloer _root_.HeegaardFloer.HasChernPairing
  FurtherProofs.DInvariant.HeegaardFloer.HasChernPairing Manifold3

/-- Two real numbers with one image on the unit circle differ by an integer. -/
theorem exists_int_of_exp_eq {a b : ℝ}
    (h : (Circle.exp (2 * π * a) : ℂ) = Circle.exp (2 * π * b)) : ∃ m : ℤ, a - b = m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h)
  exact ⟨m, mul_left_cancel₀ (a := 2 * π) (by positivity) (by linarith)⟩

/-- A continuous function with integer values is constant on a preconnected set. -/
theorem eq_of_isPreconnected_of_intValued {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s)
    (hint : ∀ x ∈ s, ∃ m : ℤ, f x = m) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hsub : f '' s ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, hm⟩ := hint z hz
    exact ⟨m, hm.symm⟩
  have hcnt : (f '' s).Countable := (Set.countable_range _).mono hsub
  exact Set.Countable.isTotallyDisconnected hcnt (f '' s) subset_rfl (hs.image f hf)
    (mem_image_of_mem f hx) (mem_image_of_mem f hy)

/-- Near every point a map to the unit circle has a continuous real lift. -/
theorem exists_local_lift {X : Type*} [TopologicalSpace X] {θ : X → ℂ} (hθ : Continuous θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ f : X → ℝ, ContinuousOn f U ∧
      ∀ q ∈ U, θ q = (Circle.exp (2 * π * f q) : ℂ) := by
  have hp : θ p ≠ 0 := fun h => by simpa [h] using hθ1 p
  have hc : Continuous fun q => θ q / θ p := hθ.div_const _
  refine ⟨_, Complex.isOpen_slitPlane.preimage hc, ?_,
    fun q => (Complex.arg (θ q / θ p) + Complex.arg (θ p)) / (2 * π), ?_, fun q _ => ?_⟩
  · simp [div_self hp, Complex.one_mem_slitPlane]
  · exact fun q hq => ((((Complex.continuousAt_arg hq).comp (f := fun q => θ q / θ p)
      hc.continuousAt).add continuousAt_const).div_const _).continuousWithinAt
  · have h1 : ‖θ q / θ p‖ = 1 := by rw [norm_div, hθ1, hθ1, div_one]
    have h2 := Complex.norm_mul_exp_arg_mul_I (θ q / θ p)
    have h3 := Complex.norm_mul_exp_arg_mul_I (θ p)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    rw [hθ1, Complex.ofReal_one, one_mul] at h3
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.coe_mul, Circle.coe_exp,
      Circle.coe_exp, h2, h3, div_mul_cancel₀ _ hp]

variable {M : Type} [TopologicalSpace M]

/-- A point of the surface off the circles of a disc system is off the discs. -/
theorem notMem_range_of_isDiscSystem {g : ℕ} {H H' : Set M} {c : Fin g → Circle → M}
    {F : Fin g → closedBall (0 : ℂ) 1 → M} (hF : IsDiscSystem H H' c F) {q : M} (hq : q ∈ H')
    (hc : q ∉ circleSet c) : q ∉ ⋃ i, range (F i) := by
  intro h
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
  have hz := ((hF.1 i).2.2.1 z).1 hq
  exact hc (mem_circleSet.2 ⟨i, ⟨_, mem_sphere_zero_iff_norm.2 hz⟩,
    ((hF.1 i).2.2.2 z ⟨_, mem_sphere_zero_iff_norm.2 hz⟩ rfl).symm⟩)

/-- A crossing chart has a ball about its centre whose image lies in a given neighbourhood of
the crossing. -/
theorem exists_ball_mapsTo {S A B : Set M} {p : M} {c : OpenPartialHomeomorph S ℂ}
    (hc : IsCrossingChart S A B p c) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ r > 0, r ≤ 1 ∧ ContinuousOn (fun z => ((c.symm z : S) : M)) (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, ((c.symm z : S) : M) ∈ U := by
  have hcont : ContinuousOn (fun z => ((c.symm z : S) : M)) (ball 0 1) :=
    continuous_subtype_val.comp_continuousOn (hc.target_eq ▸ c.continuousOn_symm)
  have hev : (fun z => ((c.symm z : S) : M)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (hcont.continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds
      (hU.mem_nhds (by simpa only [hc.symm_zero] using hp))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hev
  exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _,
    hcont.mono (ball_subset_ball (min_le_right _ _)),
    fun z hz => hrU (ball_subset_ball (min_le_left _ _) hz)⟩

variable {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {φ : M → ℤ} {θ : M → ℂ}

/-- A domain with a continuous dual map to the circle is periodic: it is constant on the regions
and at every crossing opposite quarters have one sum. -/
theorem isPeriodicDomain_of_isDual (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (h : IsDual H₁ H₂ α β φ θ) {b : Set M} (hb : ∀ y ∈ b, φ y = 0) :
    IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) b φ := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, ej⟩ := h
  have hcφ : ContinuousOn (fun y => f₁ y - f₂ y)
      ((H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) :=
    (hc₁.mono fun q hq => ⟨hq.1.1, notMem_range_of_isDiscSystem hF₁ hq.1.2 fun h =>
      hq.2 (Or.inl h)⟩).sub
    (hc₂.mono fun q hq => ⟨hq.1.2, notMem_range_of_isDiscSystem hF₂ hq.1.1 fun h =>
      hq.2 (Or.inr h)⟩)
  have hconst : ∀ s : Set M, IsPreconnected s →
      s ⊆ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β) → ∀ x ∈ s, ∀ y ∈ s, φ y = φ x := by
    intro s hs hsub x hx y hy
    have := eq_of_isPreconnected_of_intValued hs (hcφ.mono hsub)
      (fun z hz => ⟨φ z, ej z (hsub hz)⟩) hy hx
    rw [ej y (hsub hy), ej x (hsub hx)] at this
    exact_mod_cast this
  refine ⟨fun x hx y hy => hconst _ isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) x (mem_connectedComponentIn hx) y hy, hb,
    fun p _ c hc q hq => ?_⟩
  obtain ⟨U, hUo, hpU, l, hl, hlθ⟩ := exists_local_lift hθ hθ1 p
  obtain ⟨r, hr, hr1, hcont, hmapU⟩ := exists_ball_mapsTo hc hUo hpU
  let ψ : ℂ → M := fun z => ((c.symm z : ↥(H₁ ∩ H₂)) : M)
  have hψS : ∀ z, ψ z ∈ H₁ ∩ H₂ := fun z => (c.symm z).2
  have hz1 : ∀ z ∈ ball (0 : ℂ) r, z ∈ ball (0 : ℂ) 1 := fun z hz => ball_subset_ball hr1 hz
  -- the two differences with the local lift, constant on half balls
  have hhalf : ∀ {H : Set M} {K : Set M} {f : M → ℝ} {W : Set ℂ}, ContinuousOn f (H \ K) →
      (∀ y ∈ H \ K, θ y = Circle.exp (2 * π * f y)) → Convex ℝ W →
      MapsTo ψ (ball 0 r ∩ W) (H \ K) → ∀ z ∈ ball (0 : ℂ) r ∩ W, ∀ z' ∈ ball (0 : ℂ) r ∩ W,
        f (ψ z) - l (ψ z) = f (ψ z') - l (ψ z') := by
    intro H K f W hf hfθ hW hmap z hz z' hz'
    refine eq_of_isPreconnected_of_intValued ((convex_ball _ _).inter hW).isPreconnected
      ((hf.comp (hcont.mono inter_subset_left) hmap).sub
        (hl.comp (hcont.mono inter_subset_left) fun w hw => hmapU w hw.1)) (fun w hw => ?_) hz hz'
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq
      ((hfθ _ (hmap hw)).symm.trans (hlθ _ (hmapU w hw.1)))
    exact ⟨m, hm⟩
  have hoff₁ : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → ψ z ∈ H₁ \ ⋃ i, range (F₁ i) := fun z hz h =>
    ⟨(hψS z).1, notMem_range_of_isDiscSystem hF₁ (hψS z).2 fun h' =>
      h ((hc.mem_lower_iff (hz1 z hz)).1 h')⟩
  have hoff₂ : ∀ z ∈ ball (0 : ℂ) r, z.re ≠ 0 → ψ z ∈ H₂ \ ⋃ i, range (F₂ i) := fun z hz h =>
    ⟨(hψS z).2, notMem_range_of_isDiscSystem hF₂ (hψS z).1 fun h' =>
      h ((hc.mem_upper_iff (hz1 z hz)).1 h')⟩
  have key : ∀ j, ∃ z, ‖z‖ < r ∧ 0 < (z * (-Complex.I) ^ (j : ZMod 4).val).re ∧
      0 < (z * (-Complex.I) ^ j.val).im ∧ φ (q j) = φ (ψ z) := by
    intro j
    obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball j hr
    exact ⟨z, mem_ball_zero_iff.1 hzr, hz.2.1, hz.2.2,
      hconst _ (hc.isPreconnected_cornerSet j) (hc.cornerSet_subset j) _ (mem_image_of_mem _ hz)
        _ (hq j)⟩
  obtain ⟨z₀, h₀r, h₀re, h₀im, h₀⟩ := key 0
  obtain ⟨z₁, h₁r, h₁re, h₁im, h₁⟩ := key 1
  obtain ⟨z₂, h₂r, h₂re, h₂im, h₂⟩ := key 2
  obtain ⟨z₃, h₃r, h₃re, h₃im, h₃⟩ := key 3
  rw [show (0 : ZMod 4).val = 0 from rfl] at h₀re h₀im
  rw [show (1 : ZMod 4).val = 1 from rfl] at h₁re h₁im
  rw [show (2 : ZMod 4).val = 2 from rfl] at h₂re h₂im
  rw [show (3 : ZMod 4).val = 3 from rfl] at h₃re h₃im
  simp [pow_succ] at h₀re h₀im h₁re h₁im h₂re h₂im h₃re h₃im
  have hb : ∀ {z : ℂ}, ‖z‖ < r → z ∈ ball (0 : ℂ) r := fun h => mem_ball_zero_iff.2 h
  have a := hhalf hc₁ e₁ (convex_halfSpace_im_gt 0) (fun z hz => hoff₁ z hz.1 (ne_of_gt hz.2))
    z₀ ⟨hb h₀r, h₀im⟩ z₁ ⟨hb h₁r, h₁re⟩
  have b := hhalf hc₁ e₁ (convex_halfSpace_im_lt 0) (fun z hz => hoff₁ z hz.1 (ne_of_lt hz.2))
    z₂ ⟨hb h₂r, h₂im⟩ z₃ ⟨hb h₃r, h₃re⟩
  have c' := hhalf hc₂ e₂ (convex_halfSpace_re_gt 0) (fun z hz => hoff₂ z hz.1 (ne_of_gt hz.2))
    z₀ ⟨hb h₀r, h₀re⟩ z₃ ⟨hb h₃r, h₃im⟩
  have d := hhalf hc₂ e₂ (convex_halfSpace_re_lt 0) (fun z hz => hoff₂ z hz.1 (ne_of_lt hz.2))
    z₁ ⟨hb h₁r, h₁im⟩ z₂ ⟨hb h₂r, h₂re⟩
  have hmem : ∀ z, ‖z‖ < r → z.re ≠ 0 → z.im ≠ 0 →
      (φ (ψ z) : ℝ) = f₁ (ψ z) - f₂ (ψ z) := fun z hz hre him =>
    (ej _ ⟨hψS z, fun h => h.elim (fun h' => him ((hc.mem_lower_iff (hz1 z (hb hz))).1 h'))
      fun h' => hre ((hc.mem_upper_iff (hz1 z (hb hz))).1 h')⟩).symm
  have p₀ := hmem z₀ h₀r h₀re.ne' h₀im.ne'
  have p₁ := hmem z₁ h₁r h₁im.ne h₁re.ne'
  have p₂ := hmem z₂ h₂r h₂re.ne h₂im.ne
  have p₃ := hmem z₃ h₃r h₃im.ne' h₃re.ne
  have hsum : ((φ (q 0) - φ (q 1) + φ (q 2) - φ (q 3) : ℤ) : ℝ) = 0 := by
    rw [h₀, h₁, h₂, h₃]
    push_cast
    rw [p₀, p₁, p₂, p₃]
    linarith
  rw [Fintype.sum_congr _ (fun j : ZMod 4 => (-1) ^ j.val * φ (q j)) fun j => rfl]
  change ∑ j : Fin 4, (-1) ^ (j : ℕ) * φ (q j) = 0
  rw [Fin.sum_univ_four]
  have hsum' : φ (q 0) - φ (q 1) + φ (q 2) - φ (q 3) = 0 := by exact_mod_cast hsum
  show (-1 : ℤ) ^ (0 : ℕ) * φ (q (0 : ZMod 4)) + (-1) ^ (1 : ℕ) * φ (q (1 : ZMod 4)) +
    (-1) ^ (2 : ℕ) * φ (q (2 : ZMod 4)) + (-1) ^ (3 : ℕ) * φ (q (3 : ZMod 4)) = 0
  linarith

/-- A lift of a map to the circle on the boundary of a handlebody extends over it. -/
theorem exists_lift_of_handlebody {H H' : Set M} (e : H ≃ₜ handlebody g)
    (he : ∀ x : H, (x : M) ∈ H' ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)) (G : C(M, Circle))
    {f : M → ℝ} (hf : ContinuousOn f (H ∩ H')) (hG : ∀ q ∈ H ∩ H', G q = Circle.exp (f q)) :
    ∃ L : M → ℝ, ContinuousOn L H ∧ (∀ q ∈ H, G q = Circle.exp (L q)) ∧
      ∀ q ∈ H ∩ H', L q = f q := by
  classical
  let D := discWithHoles g
  let pt : I × D → handlebody g := fun p => ⟨((p.2 : ℂ), (p.1 : ℝ)), p.2.2, p.1.2⟩
  have hpt : Continuous pt := Continuous.subtype_mk (by fun_prop) _
  let Hm : C(I × D, Circle) := ⟨fun p => G (e.symm (pt p)),
    G.continuous.comp (continuous_subtype_val.comp (e.symm.continuous.comp hpt))⟩
  let u : handlebody g → M := fun x => (e.symm x : M)
  have hu : Continuous u := continuous_subtype_val.comp e.symm.continuous
  have hfr : ∀ x : handlebody g, (x : ℂ × ℝ) ∈ frontier (handlebody g) → u x ∈ H ∩ H' := fun x hx =>
    ⟨(e.symm x).2, (he _).2 (by rwa [e.apply_symm_apply])⟩
  have hfs := frontier_handlebody g
  have h0 : ∀ a : D, u (pt (0, a)) ∈ H ∩ H' := fun a =>
    hfr _ (hfs.symm ▸ Or.inl ⟨a.2, Or.inl rfl⟩)
  let f₀ : C(D, ℝ) := ⟨fun a => f (u (pt (0, a))),
    hf.comp_continuous (hu.comp (hpt.comp (continuous_const.prodMk continuous_id))) h0⟩
  have hH0 : ∀ a, Hm (0, a) = Circle.exp (f₀ a) := fun a => hG _ (h0 a)
  obtain ⟨L₀, hL₀, hL₀bot⟩ : ∃ L₀ : C(I × D, ℝ), (∀ p, Circle.exp (L₀ p) = Hm p) ∧
      ∀ a, L₀ (0, a) = f (u (pt (0, a))) :=
    ⟨Circle.isCoveringMap_exp.liftHomotopy Hm f₀ hH0,
      fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts Hm f₀ hH0) p,
      fun a => Circle.isCoveringMap_exp.liftHomotopy_zero Hm f₀ hH0 a⟩
  let split : handlebody g → I × D := fun x => (⟨x.1.2, x.2.2⟩, ⟨x.1.1, x.2.1⟩)
  have hsplit : Continuous split := by fun_prop
  let L : M → ℝ := fun q => if hq : q ∈ H then L₀ (split (e ⟨q, hq⟩)) else 0
  have hLu : ∀ p, L (u (pt p)) = L₀ p := fun p => by
    simp only [L, dif_pos (e.symm (pt p)).2, u]
    rw [e.apply_symm_apply]
  refine ⟨L, continuousOn_iff_continuous_domRestrict.2 ?_, fun q hq => ?_, ?_⟩
  · refine (L₀.continuous.comp (hsplit.comp e.continuous)).congr fun q => ?_
    simp [L, q.2]
  · simp only [L, dif_pos hq, hL₀]
    show G q = G (e.symm (pt (split (e ⟨q, hq⟩))))
    rw [show pt (split (e ⟨q, hq⟩)) = e ⟨q, hq⟩ from rfl, e.symm_apply_apply]
  -- the two lifts on the boundary differ by a locally constant function, zero on the bottom
  have hu' : ∀ s : Set (I × D), (∀ p ∈ s, u (pt p) ∈ H ∩ H') → IsPreconnected s →
      ∀ p ∈ s, ∀ p' ∈ s, (L₀ p - f (u (pt p))) / (2 * π) = (L₀ p' - f (u (pt p'))) / (2 * π) := by
    intro s hs hpre p hp p' hp'
    refine eq_of_isPreconnected_of_intValued hpre ((L₀.continuous.continuousOn.sub
      (hf.comp (hu.comp hpt).continuousOn hs)).div_const _) (fun x hx => ?_) hp hp'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hL₀ x).trans (hG _ (hs x hx)))
    exact ⟨m, by simp only [Pi.sub_apply, Function.comp_apply]; rw [hm]; field_simp; ring⟩
  have hbot : ∀ a : D, (L₀ (0, a) - f (u (pt (0, a)))) / (2 * π) = 0 := fun a => by
    rw [hL₀bot, sub_self, zero_div]
  have hwall : ∀ a : D, (a : ℂ) ∈ frontier D → ∀ t : I,
      (L₀ (t, a) - f (u (pt (t, a)))) / (2 * π) = 0 := fun a ha t =>
    (hu' (range fun t : I => (t, a))
      (by rintro _ ⟨t, rfl⟩; exact hfr _ (hfs.symm ▸ Or.inr ⟨ha, t.2⟩))
      (isPreconnected_range (by fun_prop)) _ (mem_range_self t) _ (mem_range_self 0)).trans
      (hbot a)
  have : PreconnectedSpace D :=
    isPreconnected_iff_preconnectedSpace.1 (isPathConnected_discWithHoles g).isConnected.isPreconnected
  have htop : ∀ a : D, (L₀ (1, a) - f (u (pt (1, a)))) / (2 * π) = 0 := by
    obtain ⟨⟨z, t⟩, hzt⟩ := frontier_handlebody_nonempty g
    have hne : (frontier D).Nonempty := by
      refine nonempty_iff_ne_empty.2 fun h => ?_
      rcases frontier_eq_empty_iff.1 h with h' | h'
      · exact (isPathConnected_discWithHoles g).nonempty.ne_empty h'
      · exact NormedSpace.unbounded_univ ℝ ℂ (h' ▸ (isCompact_discWithHoles g).isBounded)
    obtain ⟨a₀, ha₀⟩ := hne
    have ha₀D : a₀ ∈ D := (isClosed_discWithHoles g).frontier_subset ha₀
    intro a
    exact (hu' (range fun a : D => ((1 : I), a))
      (by rintro _ ⟨b, rfl⟩; exact hfr _ (hfs.symm ▸ Or.inl ⟨b.2, Or.inr rfl⟩))
      (isPreconnected_range (by fun_prop)) _ (mem_range_self a) _
      (mem_range_self ⟨a₀, ha₀D⟩)).trans (hwall ⟨a₀, ha₀D⟩ ha₀ 1)
  rintro q ⟨hq, hq'⟩
  have hx := (he ⟨q, hq⟩).1 hq'
  set p := split (e ⟨q, hq⟩) with hp
  have hqp : u (pt p) = q := by
    show (e.symm (pt (split (e ⟨q, hq⟩))) : M) = q
    rw [show pt (split (e ⟨q, hq⟩)) = e ⟨q, hq⟩ from rfl, e.symm_apply_apply]
  have hd : (L₀ p - f (u (pt p))) / (2 * π) = 0 := by
    rw [hfs] at hx
    rcases hx with ⟨hxD, hx0 | hx1⟩ | ⟨hxD, hxI⟩
    · rw [show p = ((0 : I), p.2) from Prod.ext (Subtype.ext hx0) rfl]
      exact hbot _
    · rw [show p = ((1 : I), p.2) from Prod.ext (Subtype.ext hx1) rfl]
      exact htop _
    · exact hwall p.2 hxD p.1
  rw [← hqp, hLu]
  have := (div_eq_zero_iff.1 hd).resolve_right (by positivity)
  linarith

/-- A map to the circle that lifts on a surface off the crossings of two families of circles
lifts on the whole surface. -/
theorem exists_lift_of_crossings {S A B : Set M}
    (hX : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart S A B p c) (hθ : Continuous θ)
    (hθ1 : ∀ x, ‖θ x‖ = 1) {f : M → ℝ} (hf : ContinuousOn f (S \ (A ∩ B)))
    (hfθ : ∀ q ∈ S \ (A ∩ B), θ q = Circle.exp (2 * π * f q)) :
    ∃ F : M → ℝ, ContinuousOn F S ∧ ∀ q ∈ S, θ q = Circle.exp (2 * π * F q) := by
  have key : ∀ p ∈ A ∩ B, p ∈ closure (S \ (A ∩ B)) ∧
      ∃ v : ℝ, Tendsto f (𝓝[S \ (A ∩ B)] p) (𝓝 v) ∧ θ p = Circle.exp (2 * π * v) := by
    intro p hp
    obtain ⟨c, hc⟩ := hX p hp
    obtain ⟨U, hUo, hpU, l, hl, hlθ⟩ := exists_local_lift hθ hθ1 p
    obtain ⟨r, hr, hr1, hcont, hmapU⟩ := exists_ball_mapsTo hc hUo hpU
    let ψ : ℂ → M := fun z => ((c.symm z : S) : M)
    let P : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ < r}
    have hPb : P ⊆ ball 0 r := fun z hz => mem_ball_zero_iff.2 hz.2
    have hPpre : IsPreconnected P := by
      have : P = (fun z : ℂ => (r : ℂ) * z) '' {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
        ext z
        constructor
        · intro hz
          refine ⟨z / r, ⟨?_, ?_⟩, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')⟩
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
            exact div_pos hz.1 hr
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
            exact hz.2
        · rintro ⟨w, hw, rfl⟩
          simp only [P, mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
          exact ⟨mul_pos hr hw.1, by nlinarith [hw.2]⟩
      rw [this]
      exact Surface.PuncturedPlane.isPreconnected_punctured_ball.image _ (by fun_prop)
    have hPm : MapsTo ψ P (S \ (A ∩ B)) := fun z hz => ⟨(c.symm z).2, fun h => by
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1 (hPb hz)
      have hz0 : z = 0 := Complex.ext ((hc.mem_upper_iff hz1).1 h.2)
        ((hc.mem_lower_iff hz1).1 h.1)
      exact hz.1.ne' (by simp [hz0])⟩
    have hz₀ : ((r / 2 : ℝ) : ℂ) ∈ P := by
      simp only [P, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      constructor <;> linarith
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq
      ((hfθ _ (hPm hz₀)).symm.trans (hlθ _ (hmapU _ (hPb hz₀))))
    have hconst : ∀ z ∈ P, f (ψ z) = m + l (ψ z) := by
      intro z hz
      have := eq_of_isPreconnected_of_intValued (f := fun z => f (ψ z) - l (ψ z)) hPpre
        ((hf.comp (hcont.mono hPb) hPm).sub (hl.comp (hcont.mono hPb) fun w hw => hmapU w (hPb hw)))
        (fun w hw => exists_int_of_exp_eq
          ((hfθ _ (hPm hw)).symm.trans (hlθ _ (hmapU _ (hPb hw))))) hz hz₀
      linarith
    refine ⟨?_, m + l p, ?_, ?_⟩
    · have hclos : (0 : ℂ) ∈ closure P := by
        refine Metric.mem_closure_iff.2 fun ε hε => ⟨((min ε r / 2 : ℝ) : ℂ), ?_, ?_⟩
        · simp only [P, mem_ofPred_eq, Complex.norm_real,
            Real.norm_of_nonneg (half_pos (lt_min hε hr)).le]
          constructor <;> linarith [lt_min hε hr, min_le_right ε r]
        · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (half_pos (lt_min hε hr)).le]
          linarith [lt_min hε hr, min_le_left ε r]
      have := ((hcont.continuousAt (ball_mem_nhds 0 hr)).continuousWithinAt).mem_closure
        hclos hPm
      simpa only [ψ, hc.symm_zero] using this
    · refine (((hl.continuousAt (hUo.mem_nhds hpU)).mono_left nhdsWithin_le_nhds).const_add
        (m : ℝ)).congr' ?_
      have hp0 : (c.symm 0 : S) ∈ c.source := c.map_target (by simp [hc.target_eq])
      obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1
        (c.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := r)))
      have hpO : p ∈ O := by
        have : (c.symm 0 : S) ∈ c.source ∩ c ⁻¹' ball 0 r := ⟨hp0, by
          rw [mem_preimage, c.right_inv (by simp [hc.target_eq])]
          exact mem_ball_self hr⟩
        rw [← hOV, mem_preimage, hc.symm_zero] at this
        exact this
      filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds hpO)] with y hy
      have hyV : (⟨y, hy.1.1⟩ : S) ∈ c.source ∩ c ⁻¹' ball 0 r := hOV ▸ hy.2
      have hinv : c.symm (c ⟨y, hy.1.1⟩) = (⟨y, hy.1.1⟩ : S) := c.left_inv hyV.1
      have hyP : c ⟨y, hy.1.1⟩ ∈ P := by
        refine ⟨norm_pos_iff.2 fun h0 => hy.1.2 ?_, mem_ball_zero_iff.1 hyV.2⟩
        rw [h0] at hinv
        have hpy : p = y := hc.symm_zero ▸ congrArg Subtype.val hinv
        exact hpy ▸ hp
      have := hconst _ hyP
      simp only [ψ, hinv] at this
      exact this.symm
    · rw [hlθ p hpU, mul_add, Circle.exp_add, Circle.coe_mul,
        show Circle.exp (2 * π * m) = 1 from Circle.exp_eq_one.2 ⟨m, by ring⟩, Circle.coe_one,
        one_mul]
  have hf' : ∀ x ∈ S, ∃ y, Tendsto f (𝓝[S \ (A ∩ B)] x) (𝓝 y) := fun x hx => by
    by_cases h : x ∈ A ∩ B
    · obtain ⟨-, v, hv, -⟩ := key x h
      exact ⟨v, hv⟩
    · exact ⟨f x, hf x ⟨hx, h⟩⟩
  have hS : S ⊆ closure (S \ (A ∩ B)) := fun x hx => by
    by_cases h : x ∈ A ∩ B
    · exact (key x h).1
    · exact subset_closure ⟨hx, h⟩
  refine ⟨extendFrom (S \ (A ∩ B)) f, continuousOn_extendFrom hS hf', fun q hq => ?_⟩
  by_cases h : q ∈ A ∩ B
  · obtain ⟨hcl, v, hv, hθv⟩ := key q h
    rw [extendFrom_eq hcl hv, hθv]
  · have hm : q ∈ S \ (A ∩ B) := ⟨hq, h⟩
    rw [extendFrom_eq (subset_closure hm) (hf q hm), hfθ q hm]

/-- A dual map has on the surface a lift off the lower circles and one off the upper circles
with the domain as their difference. -/
theorem exists_surface_lifts {g : ℕ} {α β : Fin g → Circle → M} (h : IsDual H₁ H₂ α β φ θ) :
    ∃ f₁ f₂ : M → ℝ, ContinuousOn f₁ ((H₁ ∩ H₂) \ circleSet α) ∧
      ContinuousOn f₂ ((H₁ ∩ H₂) \ circleSet β) ∧
      (∀ q ∈ (H₁ ∩ H₂) \ circleSet α, θ q = Circle.exp (2 * π * f₁ q)) ∧
      (∀ q ∈ (H₁ ∩ H₂) \ circleSet β, θ q = Circle.exp (2 * π * f₂ q)) ∧
      ∀ q ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), f₁ q - f₂ q = φ q := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, ej⟩ := h
  have hA : (H₁ ∩ H₂) \ circleSet α ⊆ H₁ \ ⋃ i, range (F₁ i) := fun q hq =>
    ⟨hq.1.1, notMem_range_of_isDiscSystem hF₁ hq.1.2 hq.2⟩
  have hB : (H₁ ∩ H₂) \ circleSet β ⊆ H₂ \ ⋃ i, range (F₂ i) := fun q hq =>
    ⟨hq.1.2, notMem_range_of_isDiscSystem hF₂ hq.1.1 hq.2⟩
  exact ⟨f₁, f₂, hc₁.mono hA, hc₂.mono hB, fun q hq => e₁ q (hA hq), fun q hq => e₂ q (hB hq), ej⟩

/-- On a Heegaard splitting a map to the circle which lifts on the surface lifts everywhere. -/
theorem exists_lift_of_isHeegaardSplitting [T2Space M] {n : ℕ}
    (h : IsHeegaardSplitting n H₁ H₂) (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {F : M → ℝ}
    (hF : ContinuousOn F (H₁ ∩ H₂)) (hFθ : ∀ q ∈ H₁ ∩ H₂, θ q = Circle.exp (2 * π * F q)) :
    ∃ f : M → ℝ, Continuous f ∧ ∀ x, θ x = Complex.exp (2 * π * f x * Complex.I) := by
  classical
  let G : C(M, Circle) := ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ1 x)⟩,
    hθ.subtype_mk _⟩
  have hG : ∀ q ∈ H₁ ∩ H₂, G q = Circle.exp (2 * π * F q) := fun q hq => Circle.ext (hFθ q hq)
  obtain ⟨k₁, hk₁⟩ := h.exists_homeomorph_fst
  obtain ⟨k₂, hk₂⟩ := h.exists_homeomorph_snd
  obtain ⟨L₁, hL₁, hG₁, hLS₁⟩ := exists_lift_of_handlebody k₁ hk₁ G
    (f := fun q => 2 * π * F q) (continuousOn_const.mul hF) hG
  obtain ⟨L₂, hL₂, hG₂, hLS₂⟩ := exists_lift_of_handlebody k₂ hk₂ G
    (f := fun q => 2 * π * F q) ((continuousOn_const.mul hF).mono (inter_comm H₁ H₂).ge)
    fun q hq => hG q ⟨hq.2, hq.1⟩
  have hHc : ∀ {H : Set M}, (H ≃ₜ handlebody n) → IsClosed H := fun {H} e => by
    have : CompactSpace (handlebody n) := isCompact_iff_compactSpace.1 (isCompact_handlebody n)
    have := e.symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  refine ⟨fun q => (if q ∈ H₁ then L₁ q else L₂ q) / (2 * π), ?_, fun q => ?_⟩
  · refine Continuous.div_const ?_ _
    refine continuousOn_univ.1 (h.union_eq_univ ▸ ?_)
    refine ContinuousOn.union_of_isClosed (hL₁.congr fun y hy => if_pos hy)
      (hL₂.congr fun y hy => ?_) (hHc k₁) (hHc k₂)
    by_cases hy1 : y ∈ H₁
    · rw [if_pos hy1, hLS₁ y ⟨hy1, hy⟩, hLS₂ y ⟨hy, hy1⟩]
    · exact if_neg hy1
  · have key : G q = Circle.exp (if q ∈ H₁ then L₁ q else L₂ q) := by
      by_cases hq : q ∈ H₁
      · rw [if_pos hq, hG₁ q hq]
      · rw [if_neg hq, hG₂ q ((h.union_eq_univ.symm ▸ mem_univ q :
          q ∈ H₁ ∪ H₂).resolve_left hq)]
    have key' : θ q = Circle.exp (if q ∈ H₁ then L₁ q else L₂ q) :=
      congrArg Subtype.val key
    rw [Circle.coe_exp] at key'
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), ← key']

/-- On a pointed Heegaard diagram two maps to the circle differ by the exponential of a real
function when their quotient has real lifts on the surface off the lower and off the upper
circles that agree off both. -/
theorem exists_lift_of_surface_lifts [T2Space M] {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : IsPointedHeegaardDiagram n k H₁ H₂ α β w) {θ' : M → ℂ}
    (hθ : Continuous θ) (hθ' : Continuous θ') (hθ1 : ∀ x, ‖θ x‖ = 1) (hθ'1 : ∀ x, ‖θ' x‖ = 1)
    {d₁ d₂ : M → ℝ} (hd₁ : ContinuousOn d₁ ((H₁ ∩ H₂) \ circleSet α))
    (hd₂ : ContinuousOn d₂ ((H₁ ∩ H₂) \ circleSet β))
    (hagree : ∀ q ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), d₁ q = d₂ q)
    (e₁ : ∀ q ∈ (H₁ ∩ H₂) \ circleSet α, θ q / θ' q = Circle.exp (2 * π * d₁ q))
    (e₂ : ∀ q ∈ (H₁ ∩ H₂) \ circleSet β, θ q / θ' q = Circle.exp (2 * π * d₂ q)) :
    ∃ f : M → ℝ, Continuous f ∧ ∀ x, θ x = θ' x * Complex.exp (2 * π * f x * Complex.I) := by
  classical
  have hne : ∀ x, θ' x ≠ 0 := fun x h => by simpa [h] using hθ'1 x
  have hG1 : ∀ x, ‖θ x / θ' x‖ = 1 := fun x => by rw [norm_div, hθ1, hθ'1, div_one]
  let S := H₁ ∩ H₂
  let A := circleSet α
  let B := circleSet β
  have hclosed : ∀ c : Fin (n + k - 1) → Circle → M, (∀ i, Topology.IsEmbedding (c i)) →
      IsClosed (circleSet c) := fun c hc =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc i).continuous).isClosed
  have hA : IsClosed A := hclosed α hD.lower_isEmbedding
  have hB : IsClosed B := hclosed β hD.upper_isEmbedding
  let d : M → ℝ := fun q => if q ∈ A then d₂ q else d₁ q
  have hd : ContinuousOn d (S \ (A ∩ B)) := by
    intro q hq
    by_cases hqA : q ∈ A
    · have hqB : q ∉ B := fun h => hq.2 ⟨hqA, h⟩
      refine (continuousWithinAt_inter (hB.isOpen_compl.mem_nhds hqB)).1 ?_
      refine ((hd₂ q ⟨hq.1, hqB⟩).mono fun y hy => ⟨hy.1.1, hy.2⟩).congr (fun y hy => ?_)
        (if_pos hqA)
      by_cases hyA : y ∈ A
      · exact if_pos hyA
      · exact (if_neg hyA).trans (hagree y ⟨hy.1.1, fun h => h.elim hyA hy.2⟩)
    · refine (continuousWithinAt_inter (hA.isOpen_compl.mem_nhds hqA)).1 ?_
      exact ((hd₁ q ⟨hq.1, hqA⟩).mono fun y hy => ⟨hy.1.1, hy.2⟩).congr
        (fun y hy => if_neg hy.2) (if_neg hqA)
  have hdG : ∀ q ∈ S \ (A ∩ B), θ q / θ' q = Circle.exp (2 * π * d q) := by
    intro q hq
    by_cases hqA : q ∈ A
    · simpa only [d, if_pos hqA] using e₂ q ⟨hq.1, fun h => hq.2 ⟨hqA, h⟩⟩
    · simpa only [d, if_neg hqA] using e₁ q ⟨hq.1, hqA⟩
  obtain ⟨F, hF, hFG⟩ := exists_lift_of_crossings hD.transverse (hθ.div₀ hθ' hne) hG1 hd hdG
  obtain ⟨f, hf, hfG⟩ := exists_lift_of_isHeegaardSplitting hD.isHeegaardSplitting
    (hθ.div₀ hθ' hne) hG1 hF hFG
  exact ⟨f, hf, fun x => by rw [← hfG x, mul_div_cancel₀ _ (hne x)]⟩

/-- On a pointed Heegaard diagram two maps dual to one domain differ by the exponential of a
real function, whatever discs and lifts show the duality. -/
theorem exists_lift_of_isDual [T2Space M] {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : IsPointedHeegaardDiagram n k H₁ H₂ α β w) {θ' : M → ℂ}
    (hθ : Continuous θ) (hθ' : Continuous θ') (hθ1 : ∀ x, ‖θ x‖ = 1) (hθ'1 : ∀ x, ‖θ' x‖ = 1)
    (h : IsDual H₁ H₂ α β φ θ) (h' : IsDual H₁ H₂ α β φ θ') :
    ∃ f : M → ℝ, Continuous f ∧ ∀ x, θ x = θ' x * Complex.exp (2 * π * f x * Complex.I) := by
  obtain ⟨f₁, f₂, hc₁, hc₂, e₁, e₂, ej⟩ := exists_surface_lifts h
  obtain ⟨f₁', f₂', hc₁', hc₂', e₁', e₂', ej'⟩ := exists_surface_lifts h'
  refine exists_lift_of_surface_lifts hD hθ hθ' hθ1 hθ'1 (hc₁.sub hc₁') (hc₂.sub hc₂')
    (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
  · show f₁ q - f₁' q = f₂ q - f₂' q
    linarith [ej q hq, ej' q hq]
  · rw [e₁ q hq, e₁' q hq, Pi.sub_apply, mul_sub, Circle.exp_sub, Circle.coe_div]
  · rw [e₂ q hq, e₂' q hq, Pi.sub_apply, mul_sub, Circle.exp_sub, Circle.coe_div]

/-- On every pointed Heegaard diagram, of any genus and number of basepoints, a domain has one
pairing with each class, whatever frame, field, dual map, discs and lifts compute it. -/
theorem hasChernPairing_unique [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n k : ℕ} {α β : Fin (n + k - 1) → Circle → M}
    {w : Fin k → M} (hD : IsPointedHeegaardDiagram n k H₁ H₂ α β w)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {a a' : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s a) (h' : HasChernPairing o H₁ H₂ α β φ s a') :
    a = a' :=
  h.eq_of_lift h' fun _ _ hθ hθ' hθ1 hθ'1 hd hd' =>
    exists_lift_of_isDual hD hθ hθ' hθ1 hθ'1 hd hd'

end FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible
