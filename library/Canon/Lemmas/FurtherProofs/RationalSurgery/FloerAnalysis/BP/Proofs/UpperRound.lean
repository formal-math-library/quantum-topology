/-
The upper circle of a pair is exchanged for a round one and the pair is split off.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerSlide
import Canon.Lemmas.FloerAnalysis.BP.PieceTools
import Canon.Lemmas.FloerAnalysis.BP.RemovePair
import Canon.Lemmas.FloerAnalysis.BP.RoundFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.LowerExchange

/-!
# The upper circle of a pair made round

In a half round frame the right round circle bounds a closed disc in the upper piece of the
basepoint, next to the piece of the left further point along the upper line.  This line's circle is
exchanged for the round circle, and then the pair of round circles is a free stabilisation.

## Main results

* `FloerAnalysis.BP.IsHalfRoundFrame.exists_isFreeDisc`: the free stabilisation.
-/

open Set Function Metric Topology Relation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP

/-- The image of a convex set that misses `Γ` lies in the component off `Γ` of each of its
points. -/
theorem image_subset_component_of_convex {S : Type*} [TopologicalSpace S] {f : ℂ → S}
    {K : Set ℂ} (hK : Convex ℝ K) (hf : ContinuousOn f K) {Γ : Set S}
    (hoff : ∀ z ∈ K, f z ∉ Γ) {z₀ : ℂ} (hz₀ : z₀ ∈ K) :
    f '' K ⊆ connectedComponentIn Γᶜ (f z₀) :=
  (hK.isPreconnected.image f hf).subset_connectedComponentIn (mem_image_of_mem f hz₀)
    (by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz)

variable {D : PointedDiagram} {Z : Set D.Surface} {i l : Fin D.d} {m : Fin D.k}
  {u v : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ} {x₀ : ℝ}

/-- **The last stage of splitting off a pair.**  In a half round frame on three marked points,
with one further point in each upper piece, moves lead to the free stabilisation of a diagram
with one basepoint fewer. -/
theorem IsHalfRoundFrame.exists_isFreeDisc (h : IsHalfRoundFrame D Z i l u (D.w m) v ψ O x₀)
    (hZ : IsFurtherPoints D Z) (hu : u ∈ Z) (hv : v ∈ Z) (hupper : HasPointEach D.upper Z)
    (hd : 2 ≤ D.d) :
    ∃ (E : PointedDiagram) (Z' : Set E.Surface) (q : E.Surface) (χ : ℂ → E.Surface) (O' : Set ℂ)
      (h' : IsFreeDisc E Z' q χ O'), q ∈ Z' ∧ IsFurtherPoints E Z' ∧ E.k + 1 = D.k ∧
        ReflTransGen PlainStep ⟨D, Z⟩ ⟨h'.stabilised, newPoints χ Z' q⟩ := by
  set Γ : Set D.Surface := ⋃ j, range (D.upper j) with hΓ
  have hcont : ContinuousOn ψ (closedBall 0 2) := h.isDisc.contMDiffOn.continuousOn.mono h.subset
  have hline := h.line_mem
  have hoff : ∀ z ∈ closedBall (0 : ℂ) 2, z.re ≠ x₀ → ψ z ∉ Γ := fun z hz hne hmem =>
    hne (h.upper_only z hz hmem).1
  have hne1 : ψ (-1) ≠ ψ 1 := fun e => by
    have := congrArg Complex.re (h.isDisc.injOn (h.subset (by simp)) (h.subset (by simp)) e)
    norm_num at this
  have hwZ : ∀ n, D.w n ∉ Z := fun n hn => disjoint_left.1 hZ.disjoint hn (Or.inr ⟨n, rfl⟩)
  -- the right closed disc
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 + z ∈ closedBall (0 : ℂ) 2 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    exact (norm_add_le _ _).trans (by norm_num; linarith)
  set Θ : ℂ → D.Surface := fun z => ψ (1 / 2 + z) with hΘdef
  have hΘ : IsDisc Θ ((fun z => 1 / 2 + z) ⁻¹' O) := h.isDisc.comp_add _
  have hΘO : closedBall (0 : ℂ) 1 ⊆ (fun z => 1 / 2 + z) ⁻¹' O := fun z hz =>
    h.subset (hball z hz)
  have hm0 : Θ (-(1 / 2)) = D.w m := by simp [hΘdef, h.centre]
  have hhalf : (-(1 / 2) : ℂ) ∈ closedBall (0 : ℂ) 1 := by norm_num
  have hsub : Θ '' closedBall 0 1 ⊆ connectedComponentIn Γᶜ (D.w m) := hm0 ▸
    image_subset_component_of_convex (convex_closedBall _ _)
      (hΘ.contMDiffOn.continuousOn.mono hΘO) (fun z hz => hoff _ (hball z hz) (by
        have h1 := (abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))).1
        intro h2
        simp only [Complex.add_re] at h2
        norm_num at h2
        linarith [hline.2])) hhalf
  have hvΘ : v = Θ (1 / 2) := by rw [hΘdef, ← h.right]; norm_num
  have hvP : v ∈ connectedComponentIn Γᶜ (D.w m) := hvΘ ▸ hsub ⟨1 / 2, by norm_num, rfl⟩
  -- the piece of the left further point
  have huΓ : u ∉ Γ := fun hm => disjoint_left.1 hZ.disjoint hu (Or.inl (Or.inr hm))
  obtain ⟨m', hm', -⟩ := D.upper_component u huΓ
  have hpu : connectedComponentIn Γᶜ u = connectedComponentIn Γᶜ (D.w m') :=
    connectedComponentIn_eq hm'
  have hmm : m ≠ m' := by
    rintro rfl
    refine hne1 ?_
    rw [h.left, h.right]
    exact hupper.eq_of_mem hu hv (hpu ▸ mem_connectedComponentIn huΓ) hvP
  -- both pieces reach the point of the line
  have hclos : ∀ a b : ℝ, a ∈ Icc (-2 : ℝ) 2 → b ∈ Icc (-2 : ℝ) 2 → a < b →
      (∀ x ∈ Ioo a b, x ≠ x₀) → ∀ c ∈ Icc a b, c ≠ x₀ →
      ψ '' ((fun x : ℝ => (x : ℂ)) '' Icc a b) ⊆ closure (connectedComponentIn Γᶜ (ψ c)) := by
    intro a b ha hb hab hne c hc hcx
    have hmem : ∀ x ∈ Icc a b, (x : ℂ) ∈ closedBall (0 : ℂ) 2 := fun x hx => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    have hf : ContinuousOn (fun x : ℝ => ψ x) (Icc a b) :=
      hcont.comp Complex.continuous_ofReal.continuousOn hmem
    set K : Set ℝ := Ioo a b ∪ {c}
    have hK : IsPreconnected K := (isPreconnected_Ioo.subset_closure subset_union_left (by
      rw [closure_Ioo hab.ne]
      exact union_subset Ioo_subset_Icc_self (singleton_subset_iff.2 hc)))
    have hKI : K ⊆ Icc a b := union_subset Ioo_subset_Icc_self (singleton_subset_iff.2 hc)
    have hsubK : (fun x : ℝ => ψ x) '' K ⊆ connectedComponentIn Γᶜ (ψ c) :=
      (hK.image _ (hf.mono hKI)).subset_connectedComponentIn
        ⟨c, Or.inr rfl, rfl⟩ (by
          rintro _ ⟨x, hx, rfl⟩
          refine hoff _ (hmem x (hKI hx)) ?_
          rw [Complex.ofReal_re]
          rcases hx with hx | rfl
          exacts [hne x hx, hcx])
    rw [image_image, ← closure_Ioo hab.ne]
    refine ((hf.mono (closure_Ioo hab.ne).le).image_closure).trans (closure_mono ?_)
    exact (image_mono subset_union_left).trans hsubK
  have hxm : ψ x₀ ∈ closure (connectedComponentIn Γᶜ (D.w m)) := by
    have := hclos x₀ 1 ⟨by linarith [hline.1], by linarith [hline.2]⟩ (by norm_num)
      (by linarith [hline.2]) (fun x hx => hx.1.ne') 0 ⟨by linarith [hline.2], zero_le_one⟩
      (by linarith [hline.2])
      (mem_image_of_mem ψ ⟨x₀, ⟨le_rfl, by linarith [hline.2]⟩, rfl⟩)
    rwa [Complex.ofReal_zero, h.centre] at this
  have hxm' : ψ x₀ ∈ closure (connectedComponentIn Γᶜ (D.w m')) := by
    have := hclos (-1) x₀ (by norm_num) ⟨by linarith [hline.1], by linarith [hline.2]⟩
      hline.1 (fun x hx => hx.2.ne) (-1) ⟨le_rfl, hline.1.le⟩ hline.1.ne
      (mem_image_of_mem ψ ⟨x₀, ⟨hline.1.le, le_rfl⟩, rfl⟩)
    rwa [Complex.ofReal_neg, Complex.ofReal_one, h.left, hpu] at this
  have hZm : Z ∩ connectedComponentIn Γᶜ (D.w m) ⊆ Θ '' ball 0 1 := fun y hy =>
    ⟨1 / 2, by norm_num, hvΘ ▸ hupper.eq_of_mem hv hy.1 hvP hy.2⟩
  have hcircle : discCircle Θ 0 = discCircle ψ (1 / 2) := funext fun s => by
    simp [discCircle, hΘdef]
  have hs : sphere (1 / 2 : ℂ) 1 ⊆ closedBall 0 2 := fun z hz => by
    simpa using hball (z - 1 / 2) (mem_closedBall_zero_iff.2 (by
      rw [← dist_eq_norm]; exact (mem_sphere.1 hz).le))
  have hcross : ∀ j (s t : Circle), discCircle Θ 0 s = (BP.swap D).upper j t →
      signedArea (HeegaardFloer.velocity (discCircle Θ 0) s)
        (HeegaardFloer.velocity ((BP.swap D).upper j) t) ≠ 0 := by
    intro j s t hst
    rw [hcircle] at hst ⊢
    show signedArea _ (HeegaardFloer.velocity (D.lower j) t) ≠ 0
    by_cases hj : j = l
    · subst hj
      have hst' : discCircle ψ (1 / 2) s = discCircle ψ (-(1 / 2)) t :=
        hst.trans (congrFun h.circle t)
      rw [h.circle, signedArea_eq_im]
      refine h.isDisc.transverse_discCircle (hs.trans h.subset) ?_ (by norm_num) hst'
      refine fun z hz => h.subset (mem_closedBall_zero_iff.2 ?_)
      rw [mem_sphere, dist_eq_norm, sub_neg_eq_add] at hz
      calc ‖z‖ = ‖(z + 1 / 2) - 1 / 2‖ := by ring_nf
        _ ≤ ‖z + 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [hz]; norm_num
    · refine absurd ⟨t, hst.symm⟩ (h.lower_only _ (hs ?_) j hj)
      simp [Circle.norm_coe]
  -- the exchange
  obtain ⟨hc, hZc, -, hchain⟩ := exists_plainSteps_exchange (D := BP.swap D) (Z := Z) (i := i)
    ⟨hZ.finite, hZ.disjoint.mono_right (le_of_eq (by rw [union_comm (⋃ i, range (D.upper i))]))⟩
    hmm h.line_upper hxm hxm' hΘ hΘO hsub ⟨-(1 / 2), by norm_num, hm0⟩ hZm hcross
  set c : Fin D.d → Circle → D.Surface := update D.upper i (discCircle Θ 0)
  set D' : PointedDiagram := BP.swap (withLower (BP.swap D) c hc)
  have hsteps : ReflTransGen PlainStep ⟨D, Z⟩ ⟨D', Z⟩ := plainSteps_swap hchain
  have hci : range (c i) = ψ '' sphere (1 / 2) 1 := by
    rw [show c i = discCircle Θ 0 from update_self .., hcircle, range_discCircle]
  have hZ' : IsFurtherPoints D' Z := ⟨hZ.finite, disjoint_left.2 fun y hy hy' => by
    rcases hy' with (hy' | hy') | hy'
    · exact disjoint_left.1 hZ.disjoint hy (Or.inl (Or.inl hy'))
    · exact disjoint_left.1 hZc hy hy'
    · exact disjoint_left.1 hZ.disjoint hy (Or.inr hy')⟩
  have hfree : Disjoint (ψ '' closedBall (0 : ℂ) 2)
      ((⋃ j ∈ ({l}ᶜ : Set (Fin D.d)), range (D.lower j)) ∪
        (⋃ j ∈ ({i}ᶜ : Set (Fin D.d)), range (c j)) ∪ (range D.w \ {ψ 0}) ∪
          (Z \ {ψ 1, ψ (-1)})) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ (((hm | hm) | hm) | hm)
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
      exact h.lower_only z hz j hj hm
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
      rw [show c j = D.upper j from update_of_ne hj ..] at hm
      exact disjoint_left.1 (D.upper_disjoint hj) hm
        (h.upper_only z hz (mem_iUnion.2 ⟨j, hm⟩)).2
    · rcases h.marked z hz (Or.inl hm.1) with rfl | rfl | rfl
      · obtain ⟨n, hn⟩ := hm.1
        exact hwZ n (hn.symm ▸ h.left.symm ▸ hu)
      · exact hm.2 rfl
      · obtain ⟨n, hn⟩ := hm.1
        exact hwZ n (hn.symm ▸ h.right.symm ▸ hv)
    · rcases h.marked z hz (Or.inr hm.1) with rfl | rfl | rfl
      · exact hm.2 (Or.inr rfl)
      · exact hwZ m (h.centre ▸ hm.1)
      · exact hm.2 (Or.inl rfl)
  obtain ⟨E, Z', q, χ, O', h', hq, hE, hk, hstep⟩ := exists_isFreeDisc_of_pair (D := D') hZ' hd
    (i := l) (j := i) (m := m) h.isDisc h.subset h.centre (h.right.symm ▸ hv) (h.left.symm ▸ hu)
    (show range (D.lower l) = _ by rw [h.circle, range_discCircle]) hci hfree
  exact ⟨E, Z', q, χ, O', h', hq, hE, hk, hsteps.tail hstep⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
