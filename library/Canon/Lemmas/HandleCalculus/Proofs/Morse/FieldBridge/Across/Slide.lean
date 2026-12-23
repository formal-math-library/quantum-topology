/-
The members of a twisted family on the two sides of the crossing are one slide apart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.SlideBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.SlideMap

/-!
# The slide step

The members of a twisted family in which the moved circle of the end lies below and above the axis
of the start have nodes which differ by one slide, and in the members between them the points
which run to the zeros of index two lie on the cores of these tubes or in the region of the slide.

## Main results

* `HandleCalculus.Cerf.IsTwist.exists_slideRegion`: the tube of the start holds a region for the
  slide;
* `HandleCalculus.Cerf.IsTwist.isFieldStep_slide`: the step.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : Fin m → ℂ × ℂ → M} {l k : Fin m}
  {v v' : ℝ} {D : TwistData M}

namespace IsTwist

variable (T : IsTwist g a b X φ c l k v v' D)
include T

omit [T2Space M] [CompactSpace M] in
/-- Nodes of the two members which differ by a slide, with a compact part of its region catching
the points which run to the zeros of index two in between, give the step. -/
theorem isFieldStep_of_slide {d : Fin m → ℂ × ℂ → M} {Φ : ℂ × ℝ → M}
    (hnode : ∀ σ : ℝ, σ = 0 ∨ σ = 1 → IsFieldNode (D.field ![1, 1, σ, 1]) (D.flow ![1, 1, σ, 1])
      ⟨fun x => g x - a, m, fun i => sideTube (D.flow ![1, 1, σ, 1]) (fun x => g x - a) (d i)⟩)
    (hslide : Node.IsSlideAlong
      ⟨fun x => g x - a, m, fun i => sideTube (D.flow ![1, 1, 0, 1]) (fun x => g x - a) (d i)⟩
      ⟨fun x => g x - a, m, fun i => sideTube (D.flow ![1, 1, 1, 1]) (fun x => g x - a) (d i)⟩
      (Equiv.refl (Fin m)) k l Φ)
    (hcore : ∀ σ ∈ Icc (0 : ℝ) 1,
      twoSet (D.field ![1, 1, σ, 1]) (D.flow ![1, 1, σ, 1]) (fun x => g x - a) ⊆
        (⋃ i, sideTube (D.flow ![1, 1, 0, 1]) (fun x => g x - a) (d i) ''
          (univ ×ˢ closedBall (0 : ℂ) 0)) ∪ Φ '' slideCore) :
    IsFieldStep (D.field ![1, 1, 0, 1]) (D.field ![1, 1, 1, 1]) := by
  set P : ℝ → Fin 4 → ℝ := fun σ => ![1, 1, σ, 1]
  set N : ℝ → Node M := fun σ => ⟨fun x => g x - a, m,
    fun i => sideTube (D.flow (P σ)) (fun x => g x - a) (d i)⟩
  set S1 := Real.smoothTransition
  have hS0 : S1 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hS1 : S1 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hcd : ContDiff ℝ ∞ fun u : ℝ => P (S1 u) := contDiff_pi.2 fun i => by
    fin_cases i <;> simp [P, S1] <;>
      first | exact contDiff_const | exact Real.smoothTransition.contDiff
  have G := T.family.comp hcd
  have hgen : ∀ σ : ℝ, σ = 0 ∨ σ = 1 → IsGenericField (D.field (P σ)) := fun σ hσ =>
    ⟨⟨g, T.family.isMorse, T.family.pseudo _⟩, _, _, hnode σ hσ⟩
  refine ⟨hgen 0 (.inl rfl), hgen 1 (.inr rfl), .inr (.inl
    ⟨fun u => D.field (P (S1 u)), ?_, by simp [hS0, P], by simp [hS1, P]⟩)⟩
  refine ⟨fun u => D.flow (P (S1 u)), fun x => g x - a, fun x => g x - b,
    contMDiff_family_field G.smooth, G.isFlow, fun u _ => ?_, N 0, N 1, Equiv.refl (Fin m),
    by simpa only [hS0] using hnode 0 (.inl rfl), by simpa only [hS1] using hnode 1 (.inr rfl), rfl,
    rfl,
    .inr ⟨k, l, Φ, slideCore, 0, hslide, isCompact_slideCore, slideCore_subset, one_pos,
      fun u _ => hcore _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩⟩⟩
  refine ⟨⟨g, T.family.isMorse, G.pseudo u⟩, G.isFlowCut u,
    isFlowCut_sub_const T.family.isMorse.1 (G.pseudo u) (fun _ => T.family.ne_right),
    G.isLinearZero u, fun p i => ⟨?_, fun hp => G.neg_iff hp⟩⟩
  constructor <;> intro hp
  · exact hp.congr ((G.eventuallyEq p ((G.pseudo u).eq_zero_iff.1 hp.field_eq_zero)).mono
      fun x hx => (hx u).symm)
  · exact hp.congr ((G.eventuallyEq p ((G.pseudo 0).eq_zero_iff.1 hp.field_eq_zero)).mono
      fun x hx => hx u)

omit [CompactSpace M] in
/-- **The region of the slide**: a radius in which the tube of the start avoids the tubes of the
end and the other cores, and in the narrow boxes radii keeping their sides out of the region. -/
theorem exists_slideRegion {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hlk : l ≠ k)
    (hT₀ : IsTubeSystem {x | g x - a = 0} fun i => sideTube (D.flow ![1, 1, 0, 1])
      (fun x => g x - a) fun p => c i (p.1, δ₀ • p.2))
    (hnar : ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ₀ →
      c i q ∈ IsFlowCut.crossed φ (fun x => g x - a) ∧
      ∀ p, c i q ∈ IsFlowCut.crossed (D.flow p) (fun x => g x - a) ∧
        crossPoint (D.flow p) (fun x => g x - a) (c i q) =
          crossPoint φ (fun x => g x - a) (c i q)) :
    ∃ δ > 0, δ ≤ 1 ∧
      (∀ s w, ‖w‖ < δ → D.axisTube φ (fun x => g x - a) (c l) (s, w) ∉
        D.endSide (fun x => g x - a) (c k) 0 ∪ D.endSide (fun x => g x - a) (c k) 1) ∧
      ∃ r : Fin m → ℝ, ∀ i, 0 < r i ∧ r i ≤ δ₀ ∧ (i ≠ k → i ≠ l → ∀ (s : ℝ) (w : ℂ), ‖w‖ < 1 →
        crossPoint φ (fun x => g x - a) (c i ((Circle.exp s : ℂ), r i • w)) ∉
            D.endSide (fun x => g x - a) (c k) 0 ∪ D.endSide (fun x => g x - a) (c k) 1 ∧
        (∀ t z, ‖z‖ ≤ δ / 2 → crossPoint φ (fun x => g x - a) (c i ((Circle.exp s : ℂ), r i • w)) ≠
          D.axisTube φ (fun x => g x - a) (c l) (t, z)) ∧
        ∀ u : ℂ × ℝ, u.1 ≠ 0 → ‖u.1‖ ≤ 12 → |u.2| ≤ 1 →
          crossPoint φ (fun x => g x - a) (c i ((Circle.exp s : ℂ), r i • w)) ≠
            D.meridian φ (fun x => g x - a) (c l) u) := by
  set h : M → ℝ := fun x => g x - a
  set A : ℝ × ℂ → M := D.axisTube φ h (c l)
  have hA : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => A := T.isTubeSystem_axisTube
  set K : Set M := D.endSide h (c k) 0 ∪ D.endSide h (c k) 1
  have hK : IsCompact K :=
    (T.isCompact_endSide (.inl rfl)).union (T.isCompact_endSide (.inr rfl))
  set T₀ : Fin m → ℝ × ℂ → M :=
    fun i => sideTube (D.flow ![1, 1, 0, 1]) h fun p => c i (p.1, δ₀ • p.2)
  have hcore : ∀ i, i ≠ k → ∀ s : ℝ, crossPoint φ h (c i ((Circle.exp s : ℂ), 0)) = T₀ i (s, 0) ∧
      T₀ i (s, 0) ∉ K := fun i hi s => by
    obtain ⟨-, hall⟩ := hnar i hi ((Circle.exp s : ℂ), 0) (Circle.norm_coe _) (by simpa)
    have e : T₀ i (s, 0) = crossPoint φ h (c i ((Circle.exp s : ℂ), 0)) := by
      simpa [T₀, sideTube, boxSide] using (hall _).2
    refine ⟨e.symm, ?_⟩
    rintro (hk | hk)
    · exact T.crossPoint_notMem_endSide hi (.inl rfl) (Circle.norm_coe _) (hall _).1
        (by rw [(hall _).2, ← e]; exact hk)
    · exact T.crossPoint_notMem_endSide hi (.inr rfl) (Circle.norm_coe _) (hall _).1
        (by rw [(hall _).2, ← e]; exact hk)
  have hA0 : ∀ s, A (s, 0) = T₀ l (s, 0) := fun s => by
    rw [← (hcore l hlk s).1]
    simp [A, TwistData.axisTube, sideTube, boxSide]
  obtain ⟨δ, hδ, hδ1, hav⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ s w, ‖w‖ < δ →
      A (s, w) ∉ K ∪ ⋃ i ∈ {i | i ≠ l}, T₀ i '' (univ ×ˢ closedBall (0 : ℂ) 0) := by
    obtain ⟨r, hr, H⟩ := hA.exists_radius_notMem
      (L := K ∪ ⋃ i ∈ {i | i ≠ l}, T₀ i '' (univ ×ˢ closedBall (0 : ℂ) 0))
      (hK.union ((toFinite _).isCompact_biUnion fun i _ => hT₀.isCompact_tube_image i 0)).isClosed
      fun _ s => by
        show A (s, 0) ∉ _
        rw [hA0]
        rintro (hk | hk)
        · exact (hcore l hlk s).2 hk
        · simp only [mem_iUnion] at hk
          obtain ⟨i, hi, ⟨t, w⟩, -, eq⟩ := hk
          exact hi (hT₀.injective _ _ _ _ _ _ eq).1
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _,
      fun s w hw => H 0 s w (hw.trans_le (min_le_left _ _))⟩
  set C : ℝ := D.scale * D.gain / D.radius
  set μ : ℝ := D.scale * D.stretch
  set S : Set M := (fun t : ℝ × ℝ × ℝ =>
      A (0 + 1 * t.1, (C : ℂ) * ((t.2.1 : ℂ) * Complex.exp ((μ * t.2.2 : ℝ) * Complex.I)))) ''
    (Icc (-Real.pi) Real.pi ×ˢ (Icc (0 : ℝ) 12 ×ˢ Icc (-1 : ℝ) 1))
  have hmem : ∀ u : ℂ × ℝ, ‖u.1‖ ≤ 12 → |u.2| ≤ 1 → D.meridian φ h (c l) u ∈ S := fun u h1 h2 =>
    ⟨(u.1.arg, ‖u.1‖, u.2), ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
      ⟨norm_nonneg _, h1⟩, abs_le.1 h2⟩, rfl⟩
  set L : Set M := K ∪ S ∪ A '' (univ ×ˢ closedBall (0 : ℂ) (δ / 2))
  have hL : IsClosed L := by
    refine (hK.union ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      ((hA.contMDiff 0).continuous.comp ?_))).isClosed.union
        (hA.isCompact_tube_image 0 _).isClosed
    fun_prop
  have hcoreL : ∀ i, i ≠ k → i ≠ l → ∀ s : ℝ, T₀ i (s, 0) ∉ L := by
    intro i hik hil s
    have hax : ∀ t w, ‖w‖ < δ → T₀ i (s, 0) ≠ A (t, w) := fun t w hw eq =>
      hav t w hw (.inr (mem_biUnion hil ⟨(s, 0), ⟨mem_univ _, by simp⟩, eq⟩))
    rintro ((hh | hh) | hh)
    · exact (hcore i hik s).2 hh
    · obtain ⟨⟨t, ρ, τ⟩, ⟨ht, hρ, hτ⟩, eq⟩ := hh
      rcases hρ.1.eq_or_lt with rfl | hρ0
      · exact hax (0 + 1 * t) _ (by simpa using hδ) eq.symm
      set u : ℂ × ℝ := ((ρ : ℂ) * Complex.exp (t * Complex.I), τ)
      have hun : ‖u.1‖ = ρ := by
        simp [u, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0]
      have hmer : D.meridian φ h (c l) u = T₀ i (s, 0) := by
        rw [← eq]
        have hang : Circle.exp u.1.arg = Circle.exp t := by
          refine Circle.ext ?_
          rw [circleExp_arg (norm_pos_iff.1 (hun ▸ hρ0)), hun, Circle.coe_exp]
          simp [u, hρ0.ne']
        show meridianMap A 0 1 _ _ _ = _
        simp only [meridianMap, hun]
        exact apply_add_sign_mul (hA.periodic 0) (.inl rfl) hang
      refine T.crossPoint_ne_meridian hik (Circle.norm_coe _)
        (hnar i hik ((Circle.exp s : ℂ), 0) (Circle.norm_coe _) (by simpa)).1
        (norm_pos_iff.1 (hun ▸ hρ0)) (hun.trans_le hρ.2) ((abs_le.2 hτ).trans one_le_two) ?_
      rw [hmer]
      exact (hcore i hik s).1
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, eq⟩ := hh
      exact hax t w ((mem_closedBall_zero_iff.1 hw).trans_lt (half_lt_self hδ)) eq.symm
  have hrad : ∀ i, ∃ r, 0 < r ∧ r ≤ δ₀ ∧ (i ≠ k → i ≠ l → ∀ (s : ℝ) (w : ℂ), ‖w‖ < 1 →
      crossPoint φ h (c i ((Circle.exp s : ℂ), r • w)) ∉ L) := fun i => by
    by_cases hi : i ≠ k ∧ i ≠ l
    swap
    · exact ⟨δ₀, hδ₀, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
    obtain ⟨r, hr, hr', H⟩ := exists_scale_notMem hδ₀ hT₀ hL i fun s => by
      simpa [T₀, sideTube, boxSide] using hcoreL i hi.1 hi.2 s
    refine ⟨r, hr, hr', fun _ _ s w hw => ?_⟩
    have hz : ‖r • w‖ < δ₀ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_lt_of_lt_one_right hr hw).trans_le hr'
    rw [← ((hnar i hi.1 ((Circle.exp s : ℂ), r • w) (Circle.norm_coe _) hz).2
      ![1, 1, 0, 1]).2]
    exact H s w hw
  choose r hr hr' hrL using hrad
  refine ⟨δ, hδ, hδ1, fun s w hw hk => hav s w hw (.inl hk),
    r, fun i => ⟨hr i, hr' i, fun h1 h2 s w hw => ?_⟩⟩
  have hL' := hrL i h1 h2 s w hw
  exact ⟨fun hk => hL' (.inl (.inl hk)),
    fun t z hz e => hL' (.inr ⟨(t, z), ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩, e.symm⟩),
    fun u _ hu hu2 e => hL' (.inl (.inr (e ▸ hmem u hu hu2)))⟩

omit [T2Space M] [CompactSpace M] in
/-- **The slide**: boxes of which that of the start has the planar tube of the region, and the
others keep out of it, give tubes which differ by the slide. -/
theorem isSlideAlong_boxes (hlk : l ≠ k) {d : Fin m → ℂ × ℂ → M} (hdk : d k = D.endBox (c k))
    (hd : ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ∀ p,
      crossPoint (D.flow p) (fun x => g x - a) (d i q) =
        crossPoint φ (fun x => g x - a) (d i q))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηC : 8 * η * (D.scale * D.gain / D.radius) ≤ δ / 2) {κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ}
    (hκ : IsPlanarMove κ)
    (hav : ∀ s w, ‖w‖ < δ → D.axisTube φ (fun x => g x - a) (c l) (s, w) ∉
      D.endSide (fun x => g x - a) (c k) 0 ∪ D.endSide (fun x => g x - a) (c k) 1)
    (hother : ∀ i, i ≠ k → i ≠ l → ∀ (s : ℝ) (w : ℂ),
      (∀ t z, ‖z‖ ≤ δ / 2 → crossPoint φ (fun x => g x - a) (d i (boxSide (s, w))) ≠
        D.axisTube φ (fun x => g x - a) (c l) (t, z)) ∧
      ∀ u : ℂ × ℝ, u.1 ≠ 0 → ‖u.1‖ ≤ 12 → |u.2| ≤ 1 →
        crossPoint φ (fun x => g x - a) (d i (boxSide (s, w))) ≠
          D.meridian φ (fun x => g x - a) (c l) u)
    (hplanar : ∀ s w, ‖w‖ ≤ 1 → crossPoint φ (fun x => g x - a) (d l (boxSide (s, w))) =
      slideMap (D.axisTube φ (fun x => g x - a) (c l)) (D.scale * D.gain / D.radius) η
        (D.scale * D.stretch) κ (planarTube s w)) :
    Node.IsSlideAlong
      ⟨fun x => g x - a, m, fun i => sideTube (D.flow ![1, 1, 0, 1]) (fun x => g x - a) (d i)⟩
      ⟨fun x => g x - a, m, fun i => sideTube (D.flow ![1, 1, 1, 1]) (fun x => g x - a) (d i)⟩
      (Equiv.refl (Fin m)) k l (slideMap (D.axisTube φ (fun x => g x - a) (c l))
        (D.scale * D.gain / D.radius) η (D.scale * D.stretch) κ) := by
  set h : M → ℝ := fun x => g x - a
  set A : ℝ × ℂ → M := D.axisTube φ h (c l)
  set C : ℝ := D.scale * D.gain / D.radius
  have hC : 0 < C := div_pos (mul_pos T.scale_pos T.gain_pos) T.radius_mem.1
  set μ : ℝ := D.scale * D.stretch
  have hμ0 : 0 < μ := mul_pos T.scale_pos T.stretch_pos
  have hμ1 : |μ| ≤ 1 := by rw [abs_of_pos hμ0]; exact T.angle_le
  set Φ : ℂ × ℝ → M := slideMap A C η μ κ
  have hval : ∀ p ∈ slideDomain, (∃ t z, ‖z‖ < δ / 2 ∧ Φ p = A (t, z)) ∨
      ∃ u : ℂ × ℝ, |u.1.re| < 8 ∧ |u.1.im| < 8 ∧ |u.2| < 1 ∧ u.1 ≠ 0 ∧ ‖u.1‖ < 12 ∧
        Φ p = D.meridian φ h (c l) u :=
    fun p hp => slideMap_near_or_meridian A hC hη hη1 hηC hμ1 hμ0.ne' hκ hp
  obtain ⟨hΦs, hΦi, hΦd, hΦm⟩ :=
    slideMap_embedding (show IsTubeSystem {x | h x = 0} fun _ : Fin 1 => A from
      T.isTubeSystem_axisTube) hC hη hη1 hμ1 hμ0.ne' hκ
  have hfar : ∀ σ : ℝ, σ = 0 ∨ σ = 1 → ∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 → ∀ G,
      twistGraph ![1, 1, σ, 1] x = G → |G| ≤ 3 → 9 / 5 ≤ ‖(⟨x, G + w.re / 8⟩ : ℂ)‖ →
      sideTube (D.flow ![1, 1, σ, 1]) h (d k) (x / 16, w) = Φ (⟨x, G + w.re / 8⟩, w.im / 8) := by
    intro σ hσ x w hx hw G hG hG3 hnorm
    rw [hdk]
    exact (T.endTube_eq_meridian hσ hx hw hG hG3 fun h0 => by
      rw [h0, norm_zero] at hnorm; linarith).trans (slideMap_of_far A C η μ hκ hnorm).symm
  refine ⟨hlk.symm, hΦs, hΦi, hΦd, hΦm,
    fun i hik hil => ?_, fun i hi => funext fun q => ?_, fun s w hw => ?_,
    fun s w hw hmem => ?_, fun x w hx hw => ?_, fun s w hw hs => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨⟨s, w⟩, -, eq⟩
    have e : crossPoint (D.flow ![1, 1, 0, 1]) h (d i (boxSide (s, w))) =
        crossPoint φ h (d i (boxSide (s, w))) :=
      hd i hik (boxSide (s, w)) (norm_boxSide_fst _) (norm_squash_lt_one w) ![1, 1, 0, 1]
    obtain ⟨h1, h2⟩ := hother i hik hil s w
    rcases hval p hp with ⟨t, z, hz, e'⟩ | ⟨u, -, -, hu2, hu0, hu12, e'⟩
    · exact h1 t z hz.le (e.symm.trans (eq.trans e'))
    · exact h2 u hu0 hu12.le hu2.le (e.symm.trans (eq.trans e'))
  · exact (hd i hi (boxSide q) (norm_boxSide_fst q) (norm_squash_lt_one q.2) ![1, 1, 1, 1]).trans
      (hd i hi (boxSide q) (norm_boxSide_fst q) (norm_squash_lt_one q.2) ![1, 1, 0, 1]).symm
  · exact (hd l hlk (boxSide (s, w)) (norm_boxSide_fst _) (norm_squash_lt_one w)
      ![1, 1, 0, 1]).trans (hplanar s w hw)
  · obtain ⟨p, hp, eq⟩ := hmem
    replace eq : Φ p = D.endTube h (c k) 0 (s, w) := by
      rw [eq]
      show sideTube _ h (d k) (s, w) = _
      rw [hdk]
      rfl
    rcases hval p hp with ⟨t, z, hz, e'⟩ | ⟨u, hu1, hu1', hu2, hu0, -, e'⟩
    · refine absurd (.inl ?_) (hav t z (hz.trans (half_lt_self hδ)))
      rw [← e', eq]
      exact D.endTube_mem h (c k) 0 (s, w)
    · exact T.exists_of_endTube_eq_meridian hu1 hu1' hu2 hu0 (eq.symm.trans e')
  · have hx14 : |x| ≤ 14 := by linarith
    have hsT0 := Real.smoothTransition.nonneg ((9 - x ^ 2) / 5)
    have hsT1 := Real.smoothTransition.le_one ((9 - x ^ 2) / 5)
    have hwr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    refine ⟨hfar 0 (.inl rfl) x w hx hw (-3) (by rw [twistGraph_slide 0 hx14]; ring)
        (by norm_num) ?_,
      hfar 1 (.inr rfl) x w hx hw (slideGraph x)
        (by rw [twistGraph_slide 1 hx14, slideGraph]; ring)
        (by rw [slideGraph, abs_le]; constructor <;> linarith) ?_⟩
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      show 9 / 5 ≤ |-3 + w.re / 8|
      rw [le_abs]; right; linarith
    · rcases le_or_gt 2 |x| with hx2 | hx2
      · exact le_trans (by linarith) ((Complex.abs_re_le_norm _).trans' hx2)
      · refine le_trans ?_ (Complex.abs_im_le_norm _)
        show 9 / 5 ≤ |slideGraph x + w.re / 8|
        have : (1 : ℝ) ≤ (9 - x ^ 2) / 5 := by nlinarith [sq_abs x, abs_nonneg x]
        rw [slideGraph, Real.smoothTransition.one_of_one_le this, le_abs]
        left; linarith
  · show sideTube _ h (d k) (s, w) = sideTube _ h (d k) (s, w)
    rw [hdk]
    exact T.endTube_far hw hs

omit [CompactSpace M] in
/-- The points which run to the zeros of index two in the members between lie on the cores of
the first member or in the middle plane of the region of the slide. -/
theorem twoSet_subset_slide {d : Fin m → ℂ × ℂ → M} (hd0 : ∀ i (u : ℂ), d i (u, 0) = c i (u, 0))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hnar : ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ₀ →
      c i q ∈ IsFlowCut.crossed φ (fun x => g x - a) ∧
      ∀ p, c i q ∈ IsFlowCut.crossed (D.flow p) (fun x => g x - a) ∧
        crossPoint (D.flow p) (fun x => g x - a) (c i q) =
          crossPoint φ (fun x => g x - a) (c i q))
    {C η μ : ℝ} {κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ} (hκ : IsPlanarMove κ)
    (hC : C = D.scale * D.gain / D.radius) (hμ : μ = D.scale * D.stretch) :
    ∀ σ ∈ Icc (0 : ℝ) 1,
      twoSet (D.field ![1, 1, σ, 1]) (D.flow ![1, 1, σ, 1]) (fun x => g x - a) ⊆
        (⋃ i, sideTube (D.flow ![1, 1, 0, 1]) (fun x => g x - a) (d i) ''
          (univ ×ˢ closedBall (0 : ℂ) 0)) ∪
          slideMap (D.axisTube φ (fun x => g x - a) (c l)) C η μ κ '' slideCore := by
  subst hC hμ
  have F := T.family
  set h : M → ℝ := fun x => g x - a
  rintro σ hσ x ⟨hx, z, hz, hlim⟩
  obtain ⟨i, rfl⟩ := (F.centre' _ z).1 hz
  obtain ⟨t, w, hw, ht⟩ := exists_flow_eq_core (F.isFlowBox _ i) (F.isFlow _)
    (fun t => F.flow_centre _ i t)
    (fun eq : x = c i 0 => by
      have := (F.middle i).1
      rw [← eq, sub_eq_zero.1 hx] at this
      exact lt_irrefl _ this) hlim
  obtain ⟨hcs, hcp⟩ := crossPoint_eq_of_flow_eq (F.isFlowCut ![1, 1, σ, 1])
    (F.isFlow ![1, 1, σ, 1]) (t := -t) (x := c i (w, 0)) (y := x)
    (by rw [← ht, (F.isFlow _).neg_apply]) hx
  have hmem : crossPoint (D.flow ![1, 1, 0, 1]) h (c i (w, 0)) ∈
      sideTube (D.flow ![1, 1, 0, 1]) h (d i) '' (univ ×ˢ closedBall (0 : ℂ) 0) := by
    refine ⟨(w.arg, 0), ⟨mem_univ _, by simp⟩, ?_⟩
    show crossPoint _ h (d i (boxSide (w.arg, 0))) = _
    rw [show boxSide (w.arg, (0 : ℂ)) = (w, 0) by
      simp [boxSide, circleExp_arg (norm_pos_iff.1 (hw ▸ one_pos)), hw], hd0]
  rw [← hcp]
  rcases eq_or_ne i k with rfl | hi
  · rcases T.endCore_cases hσ hw hcs with e | ⟨u, hu0, hu6, hu2, e⟩
    · exact .inl (mem_iUnion.2 ⟨i, e ▸ hmem⟩)
    · obtain ⟨p, hp, hpe⟩ :=
        exists_slideMap_eq_meridianMap (c := D.scale * D.gain / D.radius) (η := η)
          (μ := D.scale * D.stretch) (D.axisTube φ h (c l)) hκ hu0 hu6 hu2
      exact .inr ⟨p, hp, hpe.trans e.symm⟩
  · obtain ⟨-, hall⟩ := hnar i hi (w, 0) hw (by simpa)
    rw [(hall _).2, ← (hall ![1, 1, 0, 1]).2]
    exact .inl (mem_iUnion.2 ⟨i, hmem⟩)


/-- **The slide step.**  The members with the circle of the end moved below and above the axis of
the start are one step apart. -/
theorem isFieldStep_slide : IsFieldStep (D.field ![1, 1, 0, 1]) (D.field ![1, 1, 1, 1]) := by
  have F := T.family
  set h : M → ℝ := fun x => g x - a
  have hlk : l ≠ k := fun eq => by
    linarith [T.below, T.lt', T.lt_centre, congrArg (fun i => g (c i 0)) eq]
  obtain ⟨δ₀, hδ₀, hδ₀1, hT₀, honce, hnar⟩ := T.exists_narrow
  obtain ⟨δ, hδ, hδ1, hav, r, hr⟩ := T.exists_slideRegion hδ₀ hlk hT₀ hnar
  set A : ℝ × ℂ → M := D.axisTube φ h (c l)
  set C : ℝ := D.scale * D.gain / D.radius
  have hC : 0 < C := div_pos (mul_pos T.scale_pos T.gain_pos) T.radius_mem.1
  set μ : ℝ := D.scale * D.stretch
  have hμ0 : 0 < μ := mul_pos T.scale_pos T.stretch_pos
  have hμ1 : |μ| ≤ 1 := by rw [abs_of_pos hμ0]; exact T.angle_le
  obtain ⟨η, hη, hη1, hηC, hηl⟩ : ∃ η > 0, η ≤ 1 ∧ 8 * η * C ≤ δ / 2 ∧
      D.radius * (C * η) ≤ δ₀ := by
    refine ⟨min 1 (min (δ / (16 * C)) (δ₀ / (D.radius * C))),
      lt_min one_pos (lt_min (by positivity) (div_pos hδ₀ (mul_pos T.radius_mem.1 hC))),
      min_le_left _ _, ?_, ?_⟩
    · have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * C)).1
        ((min_le_right 1 _).trans (min_le_left (δ / (16 * C)) (δ₀ / (D.radius * C))))
      linarith
    · have := (le_div_iff₀ (mul_pos T.radius_mem.1 hC)).1
        ((min_le_right 1 _).trans (min_le_right (δ / (16 * C)) (δ₀ / (D.radius * C))))
      linarith
  obtain ⟨κ, l₀, hκ, hl₀, hl₀1, hplanar⟩ := exists_slideMap_planarTube hC hη hμ0.ne'
  set lam : ℝ := C * η * (l₀ / 8)
  have hlam : 0 < lam := by positivity
  have hlam8 : 8 * lam ≤ C * η := by
    simp only [lam]
    nlinarith [mul_pos hC hη]
  have hlamr : D.radius * lam ≤ δ₀ := by nlinarith [T.radius_mem.1]
  set bb : Fin m → ℝ × ℝ := fun i =>
    if i = k then (D.scale / 8, D.scale * (D.normal * D.stretch) / 8)
    else if i = l then (D.radius * lam, D.radius * lam * (μ / 2)) else (r i, r i) with hbbdef
  have hbb : ∀ i, i ≠ k → 0 < (bb i).1 ∧ 0 < (bb i).2 ∧ (bb i).1 ≤ δ₀ ∧ (bb i).2 ≤ δ₀ := by
    intro i hik
    by_cases hil : i = l
    · subst hil
      simp only [bb, if_neg hik]
      have h5 : 0 < D.radius * lam := mul_pos T.radius_mem.1 hlam
      exact ⟨h5, mul_pos h5 (half_pos hμ0), hlamr,
        (mul_le_of_le_one_right h5.le (by linarith [T.angle_le])).trans hlamr⟩
    · simp only [bb, if_neg hik, if_neg hil]
      exact ⟨(hr i).1, (hr i).1, (hr i).2.1, (hr i).2.1⟩
  set d : Fin m → ℂ × ℂ → M := fun i => scaleBox (c i) (bb i).1 (bb i).2
  have hdk : d k = D.endBox (c k) := by simp [d, bb, TwistData.endBox]
  have hd : ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ∀ p,
      crossPoint (D.flow p) h (d i q) = crossPoint φ h (d i q) := fun i hi q h1 h2 p =>
    ((hnar i hi (q.1, ⟨(bb i).1 * q.2.re, (bb i).2 * q.2.im⟩) h1 ((norm_axes_le
      ((abs_of_pos (hbb i hi).1).trans_le (hbb i hi).2.2.1)
      ((abs_of_pos (hbb i hi).2.1).trans_le (hbb i hi).2.2.2) q.2).trans_lt
      (mul_lt_of_lt_one_right hδ₀ h2))).2 p).2
  have hdi : ∀ i, i ≠ k → i ≠ l → ∀ u z, d i (u, z) = c i (u, r i • z) := fun i hik hil u z =>
    congrArg (c i) (Prod.ext rfl (Complex.ext (by simp [bb, hik, hil]) (by simp [bb, hik, hil])))
  have hlams : ∀ z : ℂ, ‖z‖ < 1 → ‖lam • collarScale μ z‖ ≤ lam := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_of_le_one_right hlam.le ((norm_collarScale_le hμ1 z).trans hz.le)
  have hdl : ∀ (s : ℝ) (z : ℂ), ‖z‖ < 1 → crossPoint φ h (d l ((Circle.exp s : ℂ), z)) =
      A (s, unsquash (lam • collarScale μ z)) := fun s z hz => by
    show crossPoint φ h (c l _) = crossPoint φ h (c l _)
    congr 3
    simp only [boxSide, squash_unsquash ((hlams z hz).trans_lt (by nlinarith))]
    refine Complex.ext ?_ ?_ <;> simp [bb, hlk, collarScale] <;> ring
  -- the nodes
  have hmiss : ∀ σ : ℝ, σ = 0 ∨ σ = 1 → ∀ j, j ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 →
      crossPoint φ h (d j q) ∉ D.endSide h (c k) σ := by
    intro σ hσ j hj q h1 h2 hk
    have harg : q = ((Circle.exp q.1.arg : ℂ), q.2) := Prod.ext (by
      rw [circleExp_arg (norm_pos_iff.1 (h1 ▸ one_pos)), h1, Complex.ofReal_one, div_one]) rfl
    have hk' : crossPoint φ h (d j q) ∈ D.endSide h (c k) 0 ∪ D.endSide h (c k) 1 := by
      rcases hσ with rfl | rfl
      · exact .inl hk
      · exact .inr hk
    rw [harg] at hk'
    rcases eq_or_ne j l with rfl | hjl
    · rw [hdl _ _ h2] at hk'
      refine hav _ _ ?_ hk'
      refine ((norm_unsquash_le ((hlams _ h2).trans (by nlinarith))).trans
        (mul_le_mul_of_nonneg_left (hlams _ h2) two_pos.le)).trans_lt (by nlinarith)
    · rw [hdi j hj hjl] at hk'
      exact ((hr j).2.2 hj hjl q.1.arg q.2 h2).1 hk'
  have hnode : ∀ σ : ℝ, σ = 0 ∨ σ = 1 → IsFieldNode (D.field ![1, 1, σ, 1])
      (D.flow ![1, 1, σ, 1]) ⟨h, m, fun i => sideTube (D.flow ![1, 1, σ, 1]) h (d i)⟩ :=
    fun σ hσ => T.isFieldNode_slide hσ hδ₀ hδ₀1 honce hnar (by simp [bb]) hbb (hmiss σ hσ)
  refine T.isFieldStep_of_slide hnode (T.isSlideAlong_boxes hlk hdk hd hδ hη hη1 hηC hκ hav
    (fun i hik hil s w => ?_) fun s w hw => ?_)
    (T.twoSet_subset_slide (fun i u => scaleBox_zero (c i) _ _ u) hδ₀ hnar hκ rfl rfl)
  · rw [show d i (boxSide (s, w)) = c i ((Circle.exp s : ℂ), r i • squash w) from hdi i hik hil _ _]
    exact ((hr i).2.2 hik hil s (squash w) (norm_squash_lt_one w)).2
  · exact (hdl s (squash w) (norm_squash_lt_one w)).trans
      (hplanar A ((T.isTubeSystem_axisTube).periodic 0) s w hw).symm

end IsTwist

end HandleCalculus.Cerf

end
