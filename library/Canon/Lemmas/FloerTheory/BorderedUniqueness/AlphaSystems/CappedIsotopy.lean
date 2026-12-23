/-
Systems with the same circles whose arcs are isotopic in the capped surface are joined by moves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Crossing

/-!
# Isotopies of arcs through the centres

An isotopy of the capped surface which stays near the puncture and carries the arcs of one system
to those of another with the same circles joins the two by moves.  For a time and a small shift of
the centres the moved arcs avoid the centres; about each time any two such pairs give joined
systems, and the time interval is connected.

## Main results

* `FloerTheory.BorderedUniqueness.alphaJoined_of_cappedIsotopy`: the systems are joined.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {A : AlphaSystem H}

/-- A point off the centres and the puncture has a disc in any neighbourhood which meets at most
one arc, and that one along the real diameter. -/
theorem exists_arcChart (C : Capping A.2.alpha) {x : C.Surface}
    (hxp : x ≠ C.incl H.puncture) {U : Set C.Surface} (hU : U ∈ 𝓝 x) :
    ∃ h : ℂ → C.Surface, IsBallChart h 1 ∧ h 0 = x ∧ h '' ball 0 1 ⊆ U ∧
      ((∀ i, Disjoint (h '' ball 0 1) (capArc C i)) ∨
        ∃ i, capArc C i ∩ h '' ball 0 1 = h '' (ball 0 1 ∩ {z | z.im = 0}) ∧
          ∀ i', i' ≠ i → Disjoint (h '' ball 0 1) (capArc C i')) := by
  classical
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := SmoothEmbedding.isManifold_real H.Surface
  have hcont : ∀ i, Continuous fun s => C.incl (A.2.arc i s) := fun i =>
    C.contMDiffOn_incl.continuousOn.comp_continuous (A.2.arc_spec.1 i).1.continuous
      (A.arc_notMem_circles i)
  have hclosed : ∀ i, IsClosed (capArc C i) := fun i => by
    rw [capArc, ← range_comp]
    exact (isCompact_range (hcont i)).isClosed
  by_cases h : ∃ i, x ∈ capArc C i
  · obtain ⟨i, _, ⟨s, rfl⟩, rfl⟩ := h
    have honly : ∀ i', i' ≠ i → C.incl (A.2.arc i s) ∉ capArc C i' := by
      rintro i' hne ⟨_, ⟨t, rfl⟩, ht⟩
      have he := C.injOn_incl (A.arc_notMem_circles i' t) (A.arc_notMem_circles i s) ht
      exact hxp (congrArg C.incl ((A.2.arc_spec.2 i i' hne.symm).subset
        ⟨mem_range_self s, t, he⟩))
    have hs1 : s ≠ 1 := fun h => hxp (by rw [h, (A.2.arc_spec.1 i).2.1])
    have hsmooth : ∀ u ≠ (1 : Circle), ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C.incl ∘ A.2.arc i) u :=
      fun u hu => ContMDiffAt.comp (g := C.incl) u (C.contMDiffOn_incl.contMDiffAt
        (C.isClosed_circles.isOpen_compl.mem_nhds (A.arc_notMem_circles i u)))
        ((A.2.arc_spec.1 i).2.2.1 u hu).1
    have hv : HeegaardFloer.velocity (C.incl ∘ A.2.arc i) s ≠ 0 := by
      obtain ⟨hcs, hcv⟩ := (A.2.arc_spec.1 i).2.2.1 s hs1
      have hi := A.arc_notMem_circles i s
      have hci : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl (A.2.arc i s) :=
        (C.contMDiffOn_incl.contMDiffAt
          (C.isClosed_circles.isOpen_compl.mem_nhds hi)).mdifferentiableAt (by simp)
      have hzero : s * Circle.exp 0 = s := by rw [Circle.exp_zero, mul_one]
      have hang : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {c : Circle → Y},
          ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s →
          MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 := fun {Y} _ _ {c} hc => by
        refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
        exact ContMDiffAt.comp (g := c) 0 (by rw [hzero]; exact hc)
          ((contMDiff_const.mul contMDiff_circleExp) 0)
      rw [MOV.velocity_eq_mfderiv (hang hcs)] at hcv
      rw [MOV.velocity_eq_mfderiv (hang (hsmooth s hs1))]
      intro h0
      refine hcv (?_ : _ = (0 : ℂ))
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (0 : ℝ) (g := C.incl)
        (f := fun θ => A.2.arc i (s * Circle.exp θ)) (by simp only [hzero]; exact hci) (hang hcs)
      have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.incl (A.2.arc i (s * Circle.exp 0))) := by
        rw [hzero]; exact C.injective_mfderiv_incl _ hi
      exact hinj (((congrArg (fun L => L (1 : ℝ)) h1).symm.trans h0).trans (map_zero _).symm)
    have hU' : U ∩ ⋂ i', ⋂ (_ : i' ≠ i), (capArc C i')ᶜ ∈ 𝓝 (C.incl (A.2.arc i s)) :=
      inter_mem hU (iInter_mem.2 fun i' => iInter_mem.2 fun hne =>
        (hclosed i').isOpen_compl.mem_nhds (honly i' hne))
    obtain ⟨h, hh, h0, hsub, heq⟩ := exists_lineChart (c := C.incl ∘ A.2.arc i) (hcont i)
      (fun u v huv => (A.2.arc_spec.1 i).1.injective
        (C.injOn_incl (A.arc_notMem_circles i u) (A.arc_notMem_circles i v) huv))
      ((isOpen_ne.eventually_mem hs1).mono hsmooth) hv hU'
    refine ⟨h, hh, h0, hsub.trans inter_subset_left, Or.inr ⟨i, ?_, fun i' hne => ?_⟩⟩
    · rw [capArc, ← range_comp]; exact heq
    · exact disjoint_left.2 fun z hz => by simpa using mem_iInter₂.1 (hsub hz).2 i' hne
  · push Not at h
    obtain ⟨g, hg, hg0, hsub⟩ := exists_ballChart x (inter_mem hU
      ((isClosed_iUnion_of_finite hclosed).isOpen_compl.mem_nhds
        (mem_compl (show x ∉ ⋃ i, capArc C i by simpa using h))))
    exact ⟨g, hg, hg0, hsub.trans inter_subset_left, Or.inl fun i =>
      disjoint_left.2 fun z hz hzi => (hsub hz).2 (mem_iUnion.2 ⟨i, hzi⟩)⟩

/-- **Isotopies through the centres.**  An isotopy of the capped surface fixing a neighbourhood
of the puncture which carries the arcs of a system to those of a system with the same circles
joins the systems. -/
theorem alphaJoined_of_cappedIsotopy (A A' : AlphaSystem H)
    (hc : ∃ σ : Fin H.alphaCount ≃ Fin H.alphaCount,
      ∀ i, range (A.2.alpha i) = range (A'.2.alpha (σ i)))
    (C : Capping A.2.alpha) {N : Set C.Surface} (hN : N ∈ 𝓝 (C.incl H.puncture))
    (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N)
    (hΨ : ∀ i, Ψ.map 1 '' (C.incl '' range (A.2.arc i)) = C.incl '' range (A'.2.arc i)) :
    AlphaJoined A A' := by
  classical
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := SmoothEmbedding.isManifold_real H.Surface
  have hp' : C.incl H.puncture ∉ range C.centre := incl_notMem_centres C A.puncture_notMem_circles
  obtain ⟨ρ, hρ, N₁, hN₁, τ, hτ, hτ0, hτN, hτcap⟩ := exists_capShifts C hp'
  -- the positions, and when they keep the arcs off the centres
  let Pos : ℝ → (Fin H.alphaCount × Bool → ℂ) → C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface :=
    fun s v => (Ψ.map s).trans (τ v)
  let Good : ℝ → (Fin H.alphaCount × Bool → ℂ) → Prop := fun s v => ∀ p, ‖v p‖ ≤ ρ ∧
    ∀ i, (Ψ.map s).symm (C.cap p (-(v p))) ∉ capArc C i
  have hPosN : ∀ s v, ∀ z ∈ N ∩ N₁, Pos s v z = z := fun s v z hz =>
    (congrArg (τ v) (Ψ.map_eq_self s z hz.1)).trans (hτN v z hz.2)
  have hPosC : ∀ s v p, ‖v p‖ ≤ ρ → Pos s v ((Ψ.map s).symm (C.cap p (-(v p)))) = C.centre p :=
    fun s v p h => by
      show τ v (Ψ.map s ((Ψ.map s).symm _)) = _
      rw [(Ψ.map s).apply_symm_apply, hτcap v p _ (by rwa [norm_neg]) h, neg_add_cancel]
      rfl
  have hPos : ∀ s v, Good s v → IsPosition C (Pos s v) := fun s v h => by
    refine ⟨⟨_, inter_mem hN hN₁, hPosN s v⟩, fun i => disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨p, hp⟩
    rw [← hPosC s v p (h p).1] at hp
    exact (h p).2 i ((Pos s v).injective hp ▸ hx)
  -- about each time any two small good positions give joined systems
  have local_ : ∀ t₀, ∃ δ > 0, (∀ s ∈ ball t₀ δ, ∀ s' ∈ ball t₀ δ, ∀ v v',
      (∀ p, ‖v p‖ < δ) → (∀ p, ‖v' p‖ < δ) → Good s v → Good s' v' →
      MovesJoined C (Pos s v) (Pos s' v')) ∧
      ∀ s ∈ ball t₀ δ, ∀ ε > 0, ∃ v, Good s v ∧ ∀ p, ‖v p‖ < ε := by
    intro t₀
    set x₀ : Fin H.alphaCount × Bool → C.Surface := fun p => (Ψ.map t₀).symm (C.centre p)
    have hx₀inj : Injective x₀ := fun p q h => C.centre_injective ((Ψ.map t₀).symm.injective h)
    have hx₀p : ∀ p, x₀ p ≠ C.incl H.puncture := fun p h => hp' ⟨p, by
      rw [← Ψ.map_eq_self t₀ _ (mem_of_mem_nhds hN), ← h]
      exact ((Ψ.map t₀).apply_symm_apply _).symm⟩
    obtain ⟨O, hO, hOd⟩ :=
      ((finite_range x₀).insert (C.incl H.puncture)).t2_separation
    have hW : ∀ p, ∀ᶠ y in 𝓝 t₀ ×ˢ 𝓝 (x₀ p), Ψ.map y.1 y.2 ∈ C.cap p '' ball 0 ρ := fun p => by
      rw [← nhds_prod_eq]
      exact Ψ.contMDiff_map.continuous.continuousAt.eventually_mem
        (((isOpenEmbedding_cap C p).1.isOpenMap _ isOpen_ball).mem_nhds (by
          show Ψ.map t₀ ((Ψ.map t₀).symm (C.centre p)) ∈ _
          rw [(Ψ.map t₀).apply_symm_apply]
          exact mem_image_of_mem _ (mem_ball_self hρ)))
    choose T hT W hW' hTW using fun p => Filter.eventually_prod_iff.1 (hW p)
    choose h hh h0 hsub harcs using fun p => exists_arcChart C (hx₀p p)
      (U := O (x₀ p) ∩ {y | W p y}) (inter_mem ((hO _).2.mem_nhds (hO _).1) (hW' p))
    have hne : ∀ p, C.incl H.puncture ≠ x₀ p := fun p => (hx₀p p).symm
    have hdisj : Pairwise fun p q => Disjoint (h p '' ball 0 1) (h q '' ball 0 1) := fun p q hpq =>
      (hOd (mem_insert_of_mem _ (mem_range_self p)) (mem_insert_of_mem _ (mem_range_self q))
        (hx₀inj.ne hpq)).mono ((hsub p).trans inter_subset_left) ((hsub q).trans inter_subset_left)
    have hstill : ∀ p, Disjoint (h p '' ball 0 1)
        (N ∩ N₁ ∩ O (C.incl H.puncture)) := fun p =>
      (hOd (mem_insert_of_mem _ (mem_range_self p)) (mem_insert _ _) (hx₀p p)).mono
        ((hsub p).trans inter_subset_left) inter_subset_right
    let q : Fin H.alphaCount × Bool → ℝ → C.Surface → ℂ :=
      fun p s y => -invFun (C.cap p) (Ψ.map s y)
    have hinv : ∀ p z, invFun (C.cap p) (C.cap p z) = z := fun p z =>
      leftInverse_invFun (C.injective_cap p) z
    -- the shift which carries a point of a disc to its centre
    have hq : ∀ p s, T p s → ∀ z ∈ ball (0 : ℂ) 1, ‖q p s (h p z)‖ ≤ ρ ∧
        C.cap p (-(q p s (h p z))) = Ψ.map s (h p z) := fun p s hs z hz => by
      obtain ⟨w, hw, hwe⟩ := hTW p hs (hsub p (mem_image_of_mem _ hz)).2
      simp only [q, neg_neg, norm_neg, ← hwe, hinv]
      exact ⟨(mem_ball_zero_iff.1 hw).le, trivial⟩
    obtain ⟨δ₀, hδ₀, hTball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hT)
    let P : ℝ → (Fin H.alphaCount × Bool → ℂ) → C.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C.Surface :=
      fun s z => Pos s fun p => q p s (h p (z p))
    have hPd : ∀ s ∈ ball t₀ δ₀, ∀ z : Fin H.alphaCount × Bool → ℂ,
        (∀ p, z p ∈ ball (0 : ℂ) 1) → ∀ p, P s z (h p (z p)) = C.centre p := fun s hs z hz p => by
      obtain ⟨h1, h2⟩ := hq p s (hTball s hs p) (z p) (hz p)
      have := hPosC s (fun p => q p s (h p (z p))) p h1
      rwa [h2, (Ψ.map s).symm_apply_apply] at this
    have hPsm : ∀ (σ : ℝ → ℝ) (c : ℝ → Fin H.alphaCount × Bool → ℂ), ContDiff ℝ ∞ σ →
        ContDiff ℝ ∞ c → (∀ r, σ r ∈ ball t₀ δ₀) → (∀ r p, c r p ∈ ball (0 : ℂ) 1) →
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun y : ℝ × C.Surface => P (σ y.1) (c y.1) y.2 := by
      intro σ c hσ hcs hσb hcb
      have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin H.alphaCount × Bool → ℂ) ∞
          fun r p => q p (σ r) (h p (c r p)) := by
        refine ContDiff.contMDiff (contDiff_pi.2 fun p => ContDiff.neg (ContMDiff.contDiff ?_))
        intro r
        obtain ⟨w, -, hwe⟩ := hTW p (hTball _ (hσb r) p) (hsub p (mem_image_of_mem _ (hcb r p))).2
        refine ContMDiffAt.comp (g := invFun (C.cap p)) r
          ((Manifold.contMDiffOn_invFun_of_isOpenEmbedding (isOpenEmbedding_cap C p).1
            (C.contMDiff_cap p) (isOpenEmbedding_cap C p).2).contMDiffAt
            ((isOpenEmbedding_cap C p).1.isOpen_range.mem_nhds ⟨w, hwe⟩)) ?_
        exact (Ψ.contMDiff_map _).comp (f := fun r => (σ r, h p (c r p))) r
          ((hσ.contMDiff r).prodMk (((hh p).1.contMDiffAt (isOpen_ball.mem_nhds (hcb r p))).comp r
            ((contDiff_pi.1 hcs p).contMDiff r)))
      exact hτ.comp (f := fun y : ℝ × C.Surface =>
          ((fun p => q p (σ y.1) (h p (c y.1 p))), Ψ.map (σ y.1) y.2))
        ((hv.comp contMDiff_fst).prodMk (Ψ.contMDiff_map.comp
          (f := fun y : ℝ × C.Surface => (σ y.1, y.2))
          ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
    let D : DiscPositions C :=
      { disc := h
        isBallChart := hh
        disjoint := hdisj
        still := N ∩ N₁ ∩ O (C.incl H.puncture)
        still_mem := inter_mem (inter_mem hN hN₁) ((hO _).2.mem_nhds (hO _).1)
        disjoint_still := hstill
        arcs := harcs
        pos := P t₀
        contMDiff_pos := fun c hc hcb =>
          hPsm (fun _ => t₀) c contDiff_const hc (fun _ => mem_ball_self hδ₀) hcb
        pos_still := fun _ z hz => hPosN _ _ z hz.1
        pos_disc := hPd t₀ (mem_ball_self hδ₀) }
    have htime : ∀ s ∈ ball t₀ δ₀, ∀ z : Fin H.alphaCount × Bool → ℂ,
        (∀ p, z p ∈ ball (0 : ℂ) 1) → MovesJoined C (P s z) (P t₀ z) := fun s hs z hz => by
      set σ : ℝ → ℝ := fun r => s + Real.smoothTransition r * (t₀ - s)
      have hσb : ∀ r, σ r ∈ ball t₀ δ₀ := fun r => by
        rw [mem_ball, Real.dist_eq] at hs ⊢
        rw [show σ r - t₀ = (1 - Real.smoothTransition r) * (s - t₀) by simp only [σ]; ring, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one r))]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
          (by linarith [Real.smoothTransition.nonneg r])) hs
      have := movesJoined_of_family (F := fun r => P (σ r) z)
        (hPsm σ (fun _ => z) (contDiff_const.add
          (Real.smoothTransition.contDiff.mul contDiff_const)) contDiff_const hσb fun _ => hz)
        D.still_mem (fun r y hy => hPosN _ _ y hy.1) (a := fun p => h p (z p))
        fun r p => hPd _ (hσb r) z hz p
      simpa [σ] using this
    -- small positions are read in the discs
    have hread : ∀ p, ∀ᶠ y in 𝓝 (t₀, (0 : ℂ)),
        (Ψ.map y.1).symm (C.cap p (-y.2)) ∈ h p '' ball 0 1 := fun p => by
      refine (Ψ.contMDiff_symm.continuous.comp (continuous_fst.prodMk
        ((C.contMDiff_cap p).continuous.comp continuous_snd.neg))).continuousAt.eventually_mem
        (((hh p).isOpen_image isOpen_ball subset_rfl).mem_nhds ?_)
      show (Ψ.map t₀).symm (C.cap p (-0)) ∈ _
      rw [neg_zero]
      exact ⟨0, mem_ball_self one_pos, h0 p⟩
    obtain ⟨δ₁, hδ₁, hreadδ⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_all.2 fun p => hread p)
    have hrepr : ∀ s ∈ ball t₀ (min δ₀ δ₁), ∀ v, (∀ p, ‖v p‖ < min δ₀ δ₁) → Good s v →
        ∃ z, D.IsGood z ∧ P s z = Pos s v := fun s hs v hv hg => by
      have hy : ∀ p, ∃ z ∈ ball (0 : ℂ) 1, h p z = (Ψ.map s).symm (C.cap p (-(v p))) := fun p => by
        refine hreadδ (s, v p) ?_ p
        rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
        exact ⟨(mem_ball.1 hs).trans_le (min_le_right _ _), (hv p).trans_le (min_le_right _ _)⟩
      choose z hz hzy using hy
      refine ⟨z, fun p => ⟨hz p, fun i => by
        show h p (z p) ∉ _
        rw [hzy p]; exact (hg p).2 i⟩, congrArg (Pos s) (funext fun p => ?_)⟩
      show -invFun (C.cap p) (Ψ.map s (h p (z p))) = v p
      rw [hzy, (Ψ.map s).apply_symm_apply, hinv, neg_neg]
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun s hs s' hs' v v' hv hv' hg hg' => ?_, fun s hs ε hε => ?_⟩
    · obtain ⟨z, hz, hze⟩ := hrepr s hs v hv hg
      obtain ⟨z', hz', hze'⟩ := hrepr s' hs' v' hv' hg'
      have hs₀ := ball_subset_ball (min_le_left δ₀ δ₁) hs
      have hs₀' := ball_subset_ball (min_le_left δ₀ δ₁) hs'
      rw [← hze, ← hze']
      exact ((htime s hs₀ z fun p => (hz p).1).trans (D.isPosition hz) (D.movesJoined hz hz')).trans
        (D.isPosition hz') (htime s' hs₀' z' fun p => (hz' p).1).symm
    · have hT' : ∀ p, T p s := hTball s (ball_subset_ball (min_le_left δ₀ δ₁) hs)
      have hz : ∀ p, ∃ z ∈ ball (0 : ℂ) 1, (∀ i, h p z ∉ capArc C i) ∧ ‖q p s (h p z)‖ < ε := by
        intro p
        obtain ⟨z₁, hz₁, hz₁e⟩ := hreadδ (s, 0) (by
          rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
          exact ⟨(mem_ball.1 hs).trans_le (min_le_right _ _), hδ₁⟩) p
        have hcv : ContinuousAt (fun z => ‖q p s (h p z)‖) z₁ := by
          obtain ⟨w, -, hwe⟩ := hTW p (hT' p) (hsub p (mem_image_of_mem _ hz₁)).2
          refine (ContinuousAt.neg (ContinuousAt.comp (g := invFun (C.cap p)) ?_ ?_)).norm
          · exact ((Manifold.contMDiffOn_invFun_of_isOpenEmbedding (isOpenEmbedding_cap C p).1
              (C.contMDiff_cap p) (isOpenEmbedding_cap C p).2).continuousOn.continuousAt
              ((isOpenEmbedding_cap C p).1.isOpen_range.mem_nhds ⟨w, hwe⟩))
          · exact ((Ψ.map s).continuous.continuousAt).comp
              ((hh p).1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₁))
        have hv0 : ‖q p s (h p z₁)‖ < ε := by
          simp only [q]
          rw [hz₁e]
          show ‖-invFun (C.cap p) (Ψ.map s ((Ψ.map s).symm (C.cap p (-0))))‖ < ε
          rw [(Ψ.map s).apply_symm_apply, hinv]
          simpa using hε
        obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff_ball.1
          ((isOpen_ball.eventually_mem hz₁).and (hcv.eventually_lt continuousAt_const hv0))
        obtain ⟨z₂, hz₂, him⟩ : ∃ z₂ ∈ ball z₁ η, z₂.im ≠ 0 := by
          by_cases h : z₁.im = 0
          · refine ⟨z₁ + (η / 2 : ℝ) * Complex.I, ?_, by simp [h, hη.ne']⟩
            simp [mem_ball, dist_eq_norm, abs_of_pos hη]
            linarith
          · exact ⟨z₁, mem_ball_self hη, h⟩
        refine ⟨z₂, (hηs z₂ hz₂).1, fun i hi => ?_, (hηs z₂ hz₂).2⟩
        rcases harcs p with hfree | ⟨j, hj, hj'⟩
        · exact disjoint_left.1 (hfree i) (mem_image_of_mem _ (hηs z₂ hz₂).1) hi
        · rcases eq_or_ne i j with rfl | hne
          · obtain ⟨w, ⟨hw, hw0⟩, hwe⟩ := hj.subset ⟨hi, mem_image_of_mem _ (hηs z₂ hz₂).1⟩
            exact him ((hh p).2.1 hw (hηs z₂ hz₂).1 hwe ▸ hw0)
          · exact disjoint_left.1 (hj' i hne) (mem_image_of_mem _ (hηs z₂ hz₂).1) hi
      choose z hzb hzK hzε using hz
      refine ⟨fun p => q p s (h p (z p)), fun p => ?_, hzε⟩
      obtain ⟨h1, h2⟩ := hq p s (hT' p) (z p) (hzb p)
      refine ⟨h1, fun i => ?_⟩
      show (Ψ.map s).symm (C.cap p (-(q p s (h p (z p))))) ∉ _
      rw [h2, (Ψ.map s).symm_apply_apply]
      exact hzK p i
  -- the times at which small shifts give systems joined with the first
  have hsymm0 : ∀ x, (Ψ.map 0).symm x = x := fun x => by
    conv_lhs => rw [← Ψ.map_zero x]
    exact (Ψ.map 0).symm_apply_apply x
  have hPos0 : ∀ x, Pos 0 0 x = x := fun x => (congrArg (τ 0) (Ψ.map_zero x)).trans (hτ0 x)
  have hgood0 : Good 0 0 := fun p => ⟨by simpa using hρ.le, fun i => by
    rintro ⟨_, ⟨s, rfl⟩, hs⟩
    rw [hsymm0, Pi.zero_apply, neg_zero] at hs
    exact incl_notMem_centres C (A.arc_notMem_circles i s) ⟨p, hs.symm⟩⟩
  let Reach : ℝ → Prop := fun t => ∀ ε > 0, ∃ v, Good t v ∧ (∀ p, ‖v p‖ < ε) ∧
    MovesJoined C (Pos 0 0) (Pos t v)
  have hreach0 : Reach 0 := fun ε hε => ⟨0, hgood0, fun p => by simpa using hε,
    movesJoined_of_family (F := fun _ => Pos 0 0) ((Pos 0 0).contMDiff.comp contMDiff_snd)
      (inter_mem hN hN₁) (fun _ => hPosN 0 0) (a := C.centre) fun _ p => hPos0 _⟩
  have hreach1 : Reach 1 := by
    refine (isPreconnected_univ.induction₂ (fun s s' => Reach s ↔ Reach s') (fun t₀ _ => ?_)
      (fun a b c _ _ _ h h' => h.trans h') (fun a b _ _ h => h.symm)
      (mem_univ 0) (mem_univ 1)).1 hreach0
    obtain ⟨δ, hδ, hjoin, hex⟩ := local_ t₀
    have hstep : ∀ s ∈ ball t₀ δ, ∀ s' ∈ ball t₀ δ, Reach s → Reach s' := by
      intro s hs s' hs' h ε hε
      obtain ⟨v', hg', hv'⟩ := hex s' hs' (min ε δ) (lt_min hε hδ)
      obtain ⟨v, hg, hv, hj⟩ := h δ hδ
      exact ⟨v', hg', fun p => (hv' p).trans_le (min_le_left _ _),
        hj.trans (hPos s v hg) (hjoin s hs s' hs' v v' hv
          (fun p => (hv' p).trans_le (min_le_right _ _)) hg hg')⟩
    rw [nhdsWithin_univ]
    filter_upwards [ball_mem_nhds t₀ hδ] with s hs
    exact ⟨hstep t₀ (mem_ball_self hδ) s hs, hstep s hs t₀ (mem_ball_self hδ)⟩
  obtain ⟨σ, hσ⟩ := hc
  have hU : (⋃ i, range (A'.2.alpha i)) = ⋃ i, range (A.2.alpha i) := by
    rw [iUnion_congr hσ]
    exact (σ.surjective.iUnion_comp fun i => range (A'.2.alpha i)).symm
  have hgood1 : Good 1 0 := fun p => ⟨by simpa using hρ.le, fun i hi => by
    rw [Pi.zero_apply, neg_zero] at hi
    have := mem_image_of_mem (Ψ.map 1) hi
    rw [(Ψ.map 1).apply_symm_apply, capArc, hΨ i] at this
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := this
    exact incl_notMem_centres C (hU ▸ A'.arc_notMem_circles i s) ⟨p, hs.symm⟩⟩
  obtain ⟨δ, hδ, hjoin, -⟩ := local_ 1
  obtain ⟨v, hg, hv, hj⟩ := hreach1 δ hδ
  have hend : MovesJoined C (Pos 0 0) (Pos 1 0) := hj.trans (hPos 1 v hg)
    (hjoin 1 (mem_ball_self hδ) 1 (mem_ball_self hδ) v 0 hv (fun p => by simpa using hδ) hg hgood1)
  obtain ⟨A₂, hA₂⟩ := (hPos 1 0 hgood1).exists_isMovedBy
  refine (hend A A₂ ⟨rfl, fun i => ?_⟩ hA₂).tail (Or.inl (Or.inl ?_))
  · exact ((image_congr fun x _ => hPos0 x).trans (image_id _)).symm
  · refine isTurnIsotopic_of_capped C (by rw [hA₂.1]) ⟨σ, fun i => hA₂.1.symm ▸ hσ i⟩
      (G := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) C.Surface ∞) contMDiff_snd (fun _ => rfl)
      (fun _ _ _ => rfl) hN (fun _ _ _ => rfl) fun i => ?_
    rw [Diffeomorph.coe_refl, image_id, hA₂.2, ← hΨ i]
    exact image_congr fun x _ => hτ0 _

end FloerTheory.BorderedUniqueness

end
