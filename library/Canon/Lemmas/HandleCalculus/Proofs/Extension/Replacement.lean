/-
Replacing a sphere by one which misses a given sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.InnermostCut
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Moves
import Canon.Lemmas.HandleCalculus.Proofs.Extension.SphereSystem

/-!
# Replacing a sphere

Let `𝒪` be a family of non-separating spheres of a connected oriented 3-manifold which holds,
with a sphere, every non-separating sphere disjoint from it.  Then for every sphere `X` some
member of `𝒪` misses a parallel level of `X`: two parallel copies of a member form a system, the
system is cut along innermost discs of the level, and at each cut one of the two caps lies on a
non-separating sphere.

## Main results

* `HandleCalculus.exists_replacement`
-/

open Set Metric Filter Function Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Two parallel levels of a collared sphere are a sphere system. -/
private theorem exists_system_of_levels [T2Space N] {c : S2 × ℝ → N}
    (hc : IsSphereChart c) :
    ∃ h : N → ℝ, KneserMilnor.IsSphereSystem h ∧ ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ v,
      h (c (v, s)) = 0 ∧ connectedComponentIn {y | h y = 0} (c (v, s)) =
        range fun w => c (w, s) := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩
  let g : ℝ → ℝ := fun t => b t * (1 - t ^ 2) - (1 - b t)
  have hg : ContDiff ℝ ∞ g :=
    (b.contDiff.mul (contDiff_const.sub (contDiff_id.pow 2))).sub (contDiff_const.sub b.contDiff)
  have hg1 : ∀ t : ℝ, |t| ≤ 2 → g t = 1 - t ^ 2 := fun t ht => by
    simp [g, b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ht)]
  have hg3 : ∀ t : ℝ, 3 ≤ |t| → g t = -1 := fun t ht => by
    simp [g, b.zero_of_le_dist (x := t) (by rwa [Real.dist_eq, sub_zero])]
  have hg0 : ∀ t : ℝ, g t = 0 → t = 1 ∨ t = -1 := fun t ht => by
    rcases le_or_gt |t| 2 with h | h
    · rw [hg1 t h] at ht
      exact sq_eq_one_iff.1 (by linarith)
    · exfalso
      have h4 : 4 < t ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have hb0 := b.nonneg (x := t)
      have hb1 := b.le_one (x := t)
      simp only [g] at ht
      nlinarith
  let κ := hc.isOpenEmbedding.toOpenPartialHomeomorph c
  have hκ : ∀ p, κ.symm (c p) = p := fun p => hc.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  let h : N → ℝ := fun x => if x ∈ range c then g (κ.symm x).2 else -1
  have hval : ∀ p, h (c p) = g p.2 := fun p => by
    simp only [h, if_pos (mem_range_self p), hκ]
  have hout : ∀ y, y ∉ range c → h y = -1 := fun y hy => if_neg hy
  have hzero : ∀ y, h y = 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ v, c (v, s) = y := fun y hy => by
    by_cases hr : y ∈ range c
    · obtain ⟨⟨v, s⟩, rfl⟩ := hr
      exact ⟨s, hg0 s (hval (v, s) ▸ hy), v, rfl⟩
    · rw [hout y hr] at hy
      norm_num at hy
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      have hd := hc.isLocalDiffeomorph p
      refine ((hg.contMDiff.comp contMDiff_snd).contMDiffAt.comp _
        hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
      conv_lhs => rw [← show c (hd.localInverse y) = y from hy, hval]
      rfl
    · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hc.isCompact_band (-3) 3).isClosed.isOpen_compl.mem_nhds
        (fun hx' => hx (image_subset_range _ _ hx'))] with y hy
      by_cases hr : y ∈ range c
      · obtain ⟨⟨v, s⟩, rfl⟩ := hr
        rw [hval]
        exact hg3 s (not_lt.1 fun hs => hy ⟨(v, s), ⟨mem_univ _, abs_le.1 hs.le⟩, rfl⟩)
      · exact hout y hr
  have hz : {y | h y = 0} = (range fun v => c (v, (1 : ℝ))) ∪ range fun v => c (v, (-1 : ℝ)) := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
    · obtain ⟨s, rfl | rfl, v, rfl⟩ := hzero y hy
      exacts [.inl ⟨v, rfl⟩, .inr ⟨v, rfl⟩]
    all_goals
      rintro _ ⟨v, rfl⟩
      show h (c (v, _)) = 0
      rw [hval, hg1 _ (by norm_num)]
      norm_num
  have hcl : ∀ s : ℝ, IsCompact (range fun v => c (v, s)) := fun s =>
    isCompact_range (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  have hcomp : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ v,
      h (c (v, s)) = 0 ∧ connectedComponentIn {y | h y = 0} (c (v, s)) =
        range fun w => c (w, s) := by
    intro s hs v
    have hsub : (range fun w => c (w, s)) ⊆ {y | h y = 0} := hz ▸ by
      rcases hs with rfl | rfl
      exacts [subset_union_left, subset_union_right]
    refine ⟨hsub ⟨v, rfl⟩, Subset.antisymm (fun y hy => ?_)
      ((isConnected_range (hc.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const))).isPreconnected.subset_connectedComponentIn
        ⟨v, rfl⟩ hsub)⟩
    by_contra hy'
    have hs' : (-s = 1 ∨ -s = -1) := hs.symm.imp (fun h => by rw [h, neg_neg]) (fun h => by rw [h])
    obtain ⟨z, -, ⟨w, hw⟩, ⟨w', hw'⟩⟩ := isPreconnected_closed_iff.1
      isPreconnected_connectedComponentIn _ _ (hcl s).isClosed (hcl (-s)).isClosed
      (fun z hz' => by
        obtain ⟨r, hr, u, rfl⟩ := hzero z (connectedComponentIn_subset {y | h y = 0} _ hz')
        rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp)
      ⟨_, mem_connectedComponentIn (hsub ⟨v, rfl⟩), ⟨v, rfl⟩⟩
      ⟨y, hy, by
        obtain ⟨r, hr, u, rfl⟩ := hzero y (connectedComponentIn_subset {y | h y = 0} _ hy)
        rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> first
          | exact absurd ⟨u, rfl⟩ hy'
          | exact ⟨u, by simp⟩⟩
    have := (Prod.mk.inj (hc.injective (hw.trans hw'.symm))).2
    rcases hs with rfl | rfl <;> norm_num at this
  refine ⟨h, ⟨hsmooth, fun x hx h0 => ?_, hz ▸ (hcl 1).union (hcl (-1)), fun x hx => ?_⟩, hcomp⟩
  · obtain ⟨s, hs, v, rfl⟩ := hzero x hx
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun r => (v, r)) s _ :=
      (hasMFDerivAt_const v s).prodMk (hasMFDerivAt_id s)
    have hd := ((hc.isLocalDiffeomorph (v, s)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((hsmooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hd.comp s h1)).mfderiv
    simp only [Function.comp_apply] at h2
    rw [h0, ContinuousLinearMap.zero_comp] at h2
    have h3 : (h ∘ c ∘ fun r => (v, r)) =ᶠ[𝓝 s] fun r => 1 - r ^ 2 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |s| < 2 by rcases hs with rfl | rfl <;> norm_num)] with r hr
      simp [hval, hg1 r (le_of_lt hr)]
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv] at h2
    have h4 : fderiv ℝ (fun r : ℝ => 1 - r ^ 2) s 1 = 0 := DFunLike.congr_fun h2 (1 : ℝ)
    rw [((hasDerivAt_pow 2 s).const_sub 1).hasFDerivAt.fderiv] at h4
    rcases hs with rfl | rfl <;> simp at h4
  · obtain ⟨s, hs, v, rfl⟩ := hzero x hx
    rw [(hcomp s hs v).2]
    exact ⟨((hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft s)).toHomeomorph).symm⟩

/-- A level of a collared sphere in a family closed under disjoint replacement is in the family. -/
private theorem level_mem [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] {𝒪 : Set (Set N)}
    (hclosed : ∀ c c' : S2 × ℝ → N, IsSphereChart c → IsSphereChart c' → core c ∈ 𝒪 →
      Disjoint (core c) (core c') → IsPreconnected (core c')ᶜ → core c' ∈ 𝒪)
    (hnonsep : ∀ c : S2 × ℝ → N, IsSphereChart c → core c ∈ 𝒪 → IsPreconnected (core c)ᶜ)
    {c : S2 × ℝ → N} (hc : IsSphereChart c) (hc𝒪 : core c ∈ 𝒪) {b : ℝ} (hb : b ≠ 0) :
    (range fun v => c (v, b)) ∈ 𝒪 := by
  obtain ⟨c', hc', h0, -, -⟩ := hc.exists_squeeze b one_pos
  have hcore : core c' = range fun v => c (v, b) := congrArg range (funext h0)
  obtain ⟨h, ⟨Φ, -, -, -, hΦ, -⟩, hhe⟩ := hc.exists_isIsotopicToIdIn_level b
  rw [← hcore]
  refine hclosed c c' hc hc' hc𝒪 (disjoint_left.2 ?_) ?_
  · rintro _ ⟨v, rfl⟩ hv
    obtain ⟨w, hw⟩ : c (v, 0) ∈ range fun w => c (w, b) := hcore ▸ hv
    exact hb (Prod.mk.inj (hc.injective hw)).2
  · have himg : core c' = Φ 1 '' core c := by
      rw [hcore, core, ← range_comp, hΦ]
      exact congrArg range (funext fun v => (hhe v).symm)
    rw [himg, ← image_compl_eq (f := ⇑(Φ 1)) (Φ 1).bijective]
    exact (hnonsep c hc hc𝒪).image _ (Φ 1).continuous.continuousOn

section Cut

variable {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ τ' : ℝ}

/-- Above the cut the region over the disc is on the positive side of a separating cap, the region
round the cylinder on the negative one. -/
private theorem subset_sides (hc : IsHandleCut h e τ h₁) (hττ' : τ < τ')
    (hsrc : slab τ' ⊆ e.source) {c : S2 × ℝ → N} (hcc : IsSphereChart c)
    (hcap : e (0, handleHeight τ 0) ∈ core c) (hcz : ∀ y ∈ core c, h₁ y = 0)
    (hsign : ∀ v t, (0 < h₁ (c (v, t)) ↔ 0 < t) ∧ (h₁ (c (v, t)) = 0 ↔ t = 0))
    {P Q : Set N} (hP : IsOpen P) (hQ : IsOpen Q) (hd : Disjoint P Q)
    (hu : P ∪ Q = (core c)ᶜ) (hp : ∀ v t, 0 < t → c (v, t) ∈ P)
    (hq : ∀ v t, t < 0 → c (v, t) ∈ Q) :
    (∀ p : ℂ × ℝ, ‖p.1‖ < 1 → p.2 ∈ Ioc τ τ' → e p ∈ P) ∧
      ∀ p ∈ slab τ', 1 < ‖p.1‖ → e p ∈ Q := by
  have hτ := hc.pos
  obtain ⟨hσ0, hσ1⟩ := handleHeight_mem hτ (show ‖(0 : ℂ)‖ ≤ 1 by simp)
  set σ := handleHeight τ 0
  have hsl : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 + τ' → |s| ≤ τ' → (w, s) ∈ slab τ' :=
    fun w s hw hs => ⟨mem_closedBall_zero_iff.2 hw, abs_le.1 hs⟩
  have hneg : ∀ p ∈ slab τ', handleModel τ p < 0 → h₁ (e p) < 0 := fun p hp hm => by
    have h1 := hc.pos_iff_chart p (hsrc hp)
    have h2 := hc.eq_zero_iff_chart p (hsrc hp)
    rcases lt_trichotomy (h₁ (e p)) 0 with h | h | h
    exacts [h, absurd (h2.1 h) hm.ne, absurd (h1.1 h) hm.not_gt]
  -- a connected set off the sphere which touches it lies on the side of its sign there
  have key : ∀ (A : Set (ℂ × ℝ)) (B : Set (ℂ × ℝ)), A ⊆ slab τ' → B ⊆ slab τ' → B ⊆ A →
      IsPreconnected A → (0, σ) ∈ closure B → (∀ p ∈ A, h₁ (e p) ≠ 0) →
      ((∀ p ∈ B, 0 < h₁ (e p)) → e '' A ⊆ P) ∧ ((∀ p ∈ B, h₁ (e p) < 0) → e '' A ⊆ Q) := by
    intro A B hA hB hBA hAc hcl hA0
    have hoff : e '' A ⊆ P ∪ Q := by
      rintro _ ⟨p, hpA, rfl⟩
      exact hu.symm ▸ fun hmem => hA0 p hpA (hcz _ hmem)
    have himg : IsPreconnected (e '' A) := hAc.image e (e.continuousOn.mono (hA.trans hsrc))
    obtain ⟨p, hpB, v, s, hs⟩ : ∃ p ∈ B, ∃ v s, c (v, s) = e p := by
      have h0 : (0, σ) ∈ e.source := hsrc (hsl 0 σ (by simp; linarith) (by
        rw [abs_of_pos hσ0]; linarith))
      obtain ⟨p, hp', hpB⟩ := mem_closure_iff.1 hcl (e.source ∩ e ⁻¹' range c)
        (e.isOpen_inter_preimage hcc.isOpenEmbedding.isOpen_range)
        ⟨h0, by obtain ⟨w, hw⟩ := hcap; exact ⟨(w, 0), hw⟩⟩
      obtain ⟨⟨v, s⟩, hs⟩ := hp'.2
      exact ⟨p, hpB, v, s, hs⟩
    constructor <;> intro hB'
    · have hs0 : 0 < s := (hsign v s).1.1 (hs ▸ hB' p hpB)
      exact himg.subset_left_of_subset_union hP hQ hd hoff
        ⟨e p, ⟨p, hBA hpB, rfl⟩, hs ▸ hp v s hs0⟩
    · have hs0 : s < 0 := by
        rcases lt_trichotomy s 0 with h | h | h
        · exact h
        · exact absurd (hs ▸ (hsign v s).2.2 h : h₁ (e p) = 0) (hB' p hpB).ne
        · exact absurd (hs ▸ (hsign v s).1.2 h : 0 < h₁ (e p)) (hB' p hpB).not_gt
      exact himg.subset_right_of_subset_union hP hQ hd hoff
        ⟨e p, ⟨p, hBA hpB, rfl⟩, hs ▸ hq v s hs0⟩
  have haxis : ∀ s, |s| ≤ τ' → (|s| < σ → handleModel τ (0, s) < 0) ∧
      (σ < |s| → 0 < handleModel τ (0, s)) := fun s hs => by
    have h0 := handleModel_nonneg_iff hτ (p := (0, s)) (by simp)
    have h1 := KneserMilnor.handleModel_eq_zero_iff hτ (p := ((0 : ℂ), s)) (by simp)
    refine ⟨fun h => not_le.1 fun h' => h.not_ge (h0.1 h'),
      fun h => (h0.2 h.le).lt_of_ne fun h' => ?_⟩
    rcases h1.1 h'.symm with h2 | ⟨h2, -⟩
    · exact h.ne' h2
    · simp at h2
  constructor
  · let B : Set (ℂ × ℝ) := {0} ×ˢ Ioc σ τ'
    let D : Set (ℂ × ℝ) := ball 0 1 ×ˢ Ioc τ τ'
    have hB : B ⊆ slab τ' := fun p ⟨h1, h2⟩ => hsl p.1 p.2 (by
      rw [show p.1 = 0 from h1]; simp; linarith) (by rw [abs_of_pos (hσ0.trans h2.1)]; exact h2.2)
    have hD : D ⊆ slab τ' := fun p ⟨h1, h2⟩ => hsl p.1 p.2
      (by linarith [mem_ball_zero_iff.1 h1]) (by rw [abs_of_pos (hτ.trans h2.1)]; exact h2.2)
    have hpos : ∀ p ∈ B ∪ D, 0 < h₁ (e p) := by
      rintro p (hp | hp) <;> refine (hc.pos_iff_chart p ?_).2 ?_
      · exact hsrc (hB hp)
      · obtain ⟨h1, h2⟩ := hp
        have h3 : |p.2| = p.2 := abs_of_pos (hσ0.trans h2.1)
        rw [show p = (0, p.2) from Prod.ext h1 rfl]
        exact (haxis p.2 (h3.trans_le h2.2)).2 (h3.symm ▸ h2.1)
      · exact hsrc (hD hp)
      · obtain ⟨h1, h2⟩ := hp
        rw [handleModel_of_le hτ (h2.1.le.trans (le_abs_self _))]
        nlinarith [mem_ball_zero_iff.1 h1, norm_nonneg p.1]
    have hAc : IsPreconnected (B ∪ D) :=
      (isPreconnected_singleton.prod isPreconnected_Ioc).union' (show (B ∩ D).Nonempty from
        ⟨(0, τ'), ⟨rfl, by linarith, le_rfl⟩, mem_ball_self one_pos, hττ', le_rfl⟩)
        ((convex_ball _ _).isPreconnected.prod isPreconnected_Ioc)
    have hsub := (key (B ∪ D) B (union_subset hB hD) hB subset_union_left hAc (by
      rw [closure_prod_eq, closure_singleton, closure_Ioc (by linarith)]
      exact ⟨rfl, le_rfl, by linarith⟩)
      fun p hp => (hpos p hp).ne').1 fun p hp => hpos p (.inl hp)
    exact fun p h1 h2 => hsub ⟨p, .inr ⟨mem_ball_zero_iff.2 h1, h2⟩, rfl⟩
  · let B : Set (ℂ × ℝ) := {0} ×ˢ Ioo (-σ) σ
    let A : Set (ℂ × ℝ) := B ∪ {p ∈ slab τ' | p.2 = 0 ∨ 1 < ‖p.1‖}
    have hB : B ⊆ slab τ' := fun p ⟨h1, h2⟩ => hsl p.1 p.2
      (by rw [show p.1 = 0 from h1]; simp; linarith) (by linarith [abs_lt.2 h2])
    have hA : A ⊆ slab τ' := union_subset hB (sep_subset _ _)
    have hlt : ∀ p ∈ A, handleModel τ p < 0 := by
      rintro ⟨w, s⟩ (⟨h1, h2⟩ | ⟨-, h1 | h1⟩)
      · obtain rfl : w = 0 := h1
        exact (haxis s (by linarith [abs_lt.2 h2])).1 (abs_lt.2 h2)
      · obtain rfl : s = 0 := h1
        exact handleModel_neg w
      · exact (handleModel_le τ _).trans_lt (by nlinarith [show 1 < ‖w‖ from h1])
    have hplane : IsPreconnected (closedBall (0 : ℂ) (1 + τ') ×ˢ ({0} : Set ℝ)) :=
      (convex_closedBall _ _).isPreconnected.prod isPreconnected_singleton
    have hpl : closedBall (0 : ℂ) (1 + τ') ×ˢ ({0} : Set ℝ) ⊆ A := fun p ⟨h1, h2⟩ =>
      .inr ⟨⟨h1, by rw [show p.2 = 0 from h2]; exact ⟨by linarith, by linarith⟩⟩, .inl h2⟩
    have hAc : IsPreconnected A := isPreconnected_of_forall (0, 0) fun p hp => by
      have h00 : ((0 : ℂ), (0 : ℝ)) ∈ closedBall (0 : ℂ) (1 + τ') ×ˢ ({0} : Set ℝ) :=
        ⟨mem_closedBall_self (by linarith), rfl⟩
      rcases hp with hp | ⟨hp, hp' | hp'⟩
      · exact ⟨B, subset_union_left, ⟨rfl, by linarith, hσ0⟩, hp,
          isPreconnected_singleton.prod isPreconnected_Ioo⟩
      · exact ⟨_, hpl, h00, ⟨hp.1, hp'⟩, hplane⟩
      · refine ⟨_ ∪ {p.1} ×ˢ Icc (-τ') τ', union_subset hpl fun q ⟨h1, h2⟩ => .inr
          ⟨⟨h1 ▸ hp.1, h2⟩, .inr (by rw [show q.1 = p.1 from h1]; exact hp')⟩, .inl h00,
          .inr ⟨rfl, hp.2⟩, hplane.union' ?_ (isPreconnected_singleton.prod isPreconnected_Icc)⟩
        exact ⟨(p.1, 0), ⟨hp.1, rfl⟩, rfl, by linarith, by linarith⟩
    have hsub := (key A B hA hB subset_union_left hAc (by
      rw [closure_prod_eq, closure_singleton, closure_Ioo (by linarith)]
      exact ⟨rfl, by linarith, le_rfl⟩)
      fun p hp => (hneg p (hA hp) (hlt p hp)).ne).2
        fun p hp => hneg p (hB hp) (hlt p (.inl hp))
    exact fun p h1 h2 => hsub ⟨p, .inr ⟨h1, .inr h2⟩, rfl⟩

/-- A cut of a sphere which does not separate has a cap which does not separate. -/
private theorem false_of_separating_caps [T2Space N] [PreconnectedSpace N]
    (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁)
    (hR : IsPreconnected (connectedComponentIn {y | h y = 0} (e (1, 0)))ᶜ)
    (hpersist : ∀ x, h x = 0 → h₁ x = 0 → x ∉ e '' slab τ →
      x ∉ connectedComponentIn {y | h y = 0} (e (1, 0)) →
      Disjoint (connectedComponentIn {y | h₁ y = 0} x) (e '' slab τ))
    {cp cm : S2 × ℝ → N} (hcp : IsSphereChart cp) (hcm : IsSphereChart cm)
    (hcpC : core cp = connectedComponentIn {y | h₁ y = 0} (e (0, handleHeight τ 0)))
    (hcmC : core cm = connectedComponentIn {y | h₁ y = 0} (e (0, -handleHeight τ 0)))
    (hsp : ∀ v t, (0 < h₁ (cp (v, t)) ↔ 0 < t) ∧ (h₁ (cp (v, t)) = 0 ↔ t = 0))
    (hsm : ∀ v t, (0 < h₁ (cm (v, t)) ↔ 0 < t) ∧ (h₁ (cm (v, t)) = 0 ↔ t = 0))
    (hp : ¬IsPreconnected (core cp)ᶜ) (hm : ¬IsPreconnected (core cm)ᶜ) : False := by
  have hτ := hc.pos
  obtain ⟨τ', hττ', hsrc⟩ := KneserMilnor.exists_larger_slab hc.slab_subset hτ
  obtain ⟨hσ0, hσ1⟩ := handleHeight_mem hτ (show ‖(0 : ℂ)‖ ≤ 1 by simp)
  set σ := handleHeight τ 0
  set R := connectedComponentIn {y | h y = 0} (e (1, 0))
  have hts : ∀ p ∈ slab τ, p ∈ slab τ' := fun p hp =>
    KneserMilnor.openSlab_subset _ (KneserMilnor.slab_subset_openSlab hττ' hp)
  have h0 : ∀ s : ℝ, |s| = σ → h₁ (e (0, s)) = 0 ∧ ((0 : ℂ), s) ∈ slab τ := fun s hs => by
    have hmem : ((0 : ℂ), s) ∈ slab τ :=
      ⟨mem_closedBall_self (by linarith), abs_le.1 (hs.trans_le hσ1)⟩
    exact ⟨(hc.eq_zero_iff_chart _ (hc.slab_subset hmem)).2
      ((KneserMilnor.handleModel_eq_zero_iff hτ (by simp)).2 (.inl hs)), hmem⟩
  obtain ⟨hp0, hpmem⟩ := h0 σ (abs_of_pos hσ0)
  obtain ⟨hm0, hmmem⟩ := h0 (-σ) (by rw [abs_neg, abs_of_pos hσ0])
  obtain ⟨P, Q, hP, hQ, hPQ, hPQu, -, -, hPc, hQc⟩ := hcp.exists_sides hp
  obtain ⟨P', Q', hP', hQ', hPQ', hPQu', -, -, hPc', hQc'⟩ := hcm.exists_sides hm
  obtain ⟨htop, hout⟩ := subset_sides hc hττ' hsrc hcp
    (hcpC ▸ mem_connectedComponentIn hp0)
    (fun y hy => connectedComponentIn_subset {y | h₁ y = 0} _ (hcpC ▸ hy)) hsp hP hQ hPQ hPQu
    hPc hQc
  obtain ⟨hbot, hout'⟩ := subset_sides (KneserMilnor.isHandleCut_flipChart hc) hττ'
    (fun p hp => KneserMilnor.mem_flipChart_source.2 (hsrc (KneserMilnor.neg_mem_slab.2 hp))) hcm
    (by rw [KneserMilnor.flipChart_apply, hcmC]; exact mem_connectedComponentIn hm0)
    (fun y hy => connectedComponentIn_subset {y | h₁ y = 0} _ (hcmC ▸ hy)) hsm hP' hQ' hPQ' hPQu'
    hPc' hQc'
  have hout'' : ∀ p ∈ slab τ', 1 < ‖p.1‖ → e p ∈ Q ∩ Q' := fun p hp h1 => ⟨hout p hp h1, by
    simpa [KneserMilnor.flipChart_apply] using
      hout' (p.1, -p.2) (KneserMilnor.neg_mem_slab.2 hp) h1⟩
  -- the band of the rim
  have hband : ∀ p ∈ slab τ', ‖p.1‖ = 1 → e p ∈ R := fun p hp h1 => by
    have hsub : sphere (0 : ℂ) 1 ×ˢ Icc (-τ') τ' ⊆ slab τ' :=
      prod_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        Subset.rfl
    refine ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).prod
      isPreconnected_Icc).image e (e.continuousOn.mono (hsub.trans hsrc))
      |>.subset_connectedComponentIn ⟨(1, 0), ⟨by simp, by linarith, by linarith⟩, rfl⟩ ?_
        ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1, hp.2⟩, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (he.eq_zero_iff q (hsrc (hsub hq))).2 (mem_sphere_zero_iff_norm.1 hq.1)
  set K := e '' slab τ
  have hK : IsClosed K :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset)).isClosed
  have hoff : ∀ x ∈ Rᶜ, x ∉ K → x ∈ P ∪ P' ∨ x ∈ Q ∩ Q' := fun x hxR hxK => by
    have hnot : ∀ q ∈ slab τ, x ∉ connectedComponentIn {y | h₁ y = 0} (e q) := fun q hq hmem => by
      have hx1 : h₁ x = 0 := connectedComponentIn_subset {y | h₁ y = 0} _ hmem
      have hd := hpersist x ((hc.eq_zero_iff x hxK).1 hx1) hx1 hxK hxR
      rw [← connectedComponentIn_eq hmem] at hd
      refine disjoint_left.1 hd (mem_connectedComponentIn ?_) (mem_image_of_mem e hq)
      exact connectedComponentIn_nonempty_iff.1 ⟨x, hmem⟩
    have h1 : x ∈ P ∪ Q := hPQu.symm ▸ fun h' => hnot _ hpmem (hcpC ▸ h')
    have h2 : x ∈ P' ∪ Q' := hPQu'.symm ▸ fun h' => hnot _ hmmem (hcmC ▸ h')
    rcases h1 with h1 | h1
    · exact .inl (.inl h1)
    rcases h2 with h2 | h2
    exacts [.inl (.inr h2), .inr ⟨h1, h2⟩]
  have hIn : IsOpen (ball (0 : ℂ) 1 ×ˢ Ioo (-τ') τ') := isOpen_ball.prod isOpen_Ioo
  have hOut : IsOpen ({p : ℂ × ℝ | 1 < ‖p.1‖} ∩ KneserMilnor.openSlab τ') :=
    (isOpen_lt continuous_const continuous_fst.norm).inter (KneserMilnor.isOpen_openSlab _)
  have hIns : ball (0 : ℂ) 1 ×ˢ Ioo (-τ') τ' ⊆ slab τ' := fun p hp =>
    ⟨closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hp.1),
      Ioo_subset_Icc_self hp.2⟩
  have hOuts : {p : ℂ × ℝ | 1 < ‖p.1‖} ∩ KneserMilnor.openSlab τ' ⊆ slab τ' := fun p hp =>
    KneserMilnor.openSlab_subset _ hp.2
  set U₁ := Kᶜ ∩ (P ∪ P') ∪ e '' ball (0 : ℂ) 1 ×ˢ Ioo (-τ') τ'
  set U₀ := Kᶜ ∩ (Q ∩ Q') ∪ e '' ({p : ℂ × ℝ | 1 < ‖p.1‖} ∩ KneserMilnor.openSlab τ')
  have hU₁ : IsOpen U₁ := (hK.isOpen_compl.inter (hP.union hP')).union
    (e.isOpen_image_of_subset_source hIn (hIns.trans hsrc))
  have hU₀ : IsOpen U₀ := (hK.isOpen_compl.inter (hQ.inter hQ')).union
    (e.isOpen_image_of_subset_source hOut (hOuts.trans hsrc))
  have hne : ∀ p ∈ slab τ, ‖p.1‖ ≠ 1 → e p ∈ Rᶜ := fun p hp h1 h' =>
    h1 ((he.eq_zero_iff p (hc.slab_subset hp)).1 (connectedComponentIn_subset {y | h y = 0} _ h'))
  obtain ⟨x, hxR, hx₁, hx₀⟩ := hR U₁ U₀ hU₁ hU₀ (fun x hx => by
    by_cases hxK : x ∈ K
    · obtain ⟨p, hp, rfl⟩ := hxK
      have ho := KneserMilnor.slab_subset_openSlab hττ' hp
      rcases lt_trichotomy ‖p.1‖ 1 with h1 | h1 | h1
      · exact .inl (.inr ⟨p, ⟨mem_ball_zero_iff.2 h1, ho.2⟩, rfl⟩)
      · exact absurd (hband p (hts p hp) h1) hx
      · exact .inr (.inr ⟨p, ⟨h1, ho⟩, rfl⟩)
    · exact (hoff x hx hxK).imp (fun h => .inl ⟨hxK, h⟩) fun h => .inl ⟨hxK, h⟩)
    ⟨e (0, 0), hne _ ⟨mem_closedBall_self (by linarith), by linarith, by linarith⟩ (by simp),
      .inr ⟨(0, 0), ⟨mem_ball_self one_pos, by linarith, by linarith⟩, rfl⟩⟩
    ⟨e (((1 + τ / 2 : ℝ) : ℂ), 0), hne _ ⟨mem_closedBall_zero_iff.2 (by
        rw [Complex.norm_real, Real.norm_of_nonneg] <;> linarith), by linarith, by linarith⟩ (by
        rw [Complex.norm_real, Real.norm_of_nonneg] <;> linarith),
      .inr ⟨(((1 + τ / 2 : ℝ) : ℂ), 0), ⟨by
        show 1 < ‖((1 + τ / 2 : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg] <;> linarith, mem_ball_zero_iff.2 (by
        rw [Complex.norm_real, Real.norm_of_nonneg] <;> linarith), by linarith, by linarith⟩, rfl⟩⟩
  rcases hx₁ with ⟨hxK, hxP⟩ | ⟨p, hp, rfl⟩ <;> rcases hx₀ with ⟨hxK', hxQ⟩ | ⟨q, hq, hqp⟩
  · exact hxP.elim (fun h => disjoint_left.1 hPQ h hxQ.1)
      fun h => disjoint_left.1 hPQ' h hxQ.2
  · subst hqp
    obtain ⟨h1, h2⟩ := hout'' q (hOuts hq) hq.1
    exact hxP.elim (fun h => disjoint_left.1 hPQ h h1) fun h => disjoint_left.1 hPQ' h h2
  · have h1 : ‖p.1‖ < 1 := mem_ball_zero_iff.1 hp.1
    have h2 : τ < |p.2| := not_le.1 fun h2 => hxK'
      ⟨p, ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 h2⟩, rfl⟩
    rcases lt_abs.1 h2 with h3 | h3
    · exact disjoint_left.1 hPQ (htop p h1 ⟨h3, hp.2.2.le⟩) hxQ.1
    · refine disjoint_left.1 hPQ' ?_ hxQ.2
      simpa [KneserMilnor.flipChart_apply] using
        hbot (p.1, -p.2) h1 ⟨h3, show -p.2 ≤ τ' by linarith [hp.2.1]⟩
  · obtain rfl := e.injOn (hsrc (hOuts hq)) (hsrc (hIns hp)) hqp
    exact (mem_ball_zero_iff.1 hp.1).not_gt hq.1

end Cut

/-- **Replacing a sphere.** In a family of non-separating spheres which holds with a sphere
every non-separating sphere disjoint from it, some member misses a parallel level of a given
collared sphere. -/
theorem exists_replacement [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    [PreconnectedSpace N] (o : Canon.ManifoldOrientation (𝓡 3) N) {𝒪 : Set (Set N)}
    (hclosed : ∀ c c' : S2 × ℝ → N, IsSphereChart c → IsSphereChart c' → core c ∈ 𝒪 →
      Disjoint (core c) (core c') → IsPreconnected (core c')ᶜ → core c' ∈ 𝒪)
    (hnonsep : ∀ c : S2 × ℝ → N, IsSphereChart c → core c ∈ 𝒪 → IsPreconnected (core c)ᶜ)
    {cY : S2 × ℝ → N} (hY : IsSphereChart cY) (hY𝒪 : core cY ∈ 𝒪)
    {cX : S2 × ℝ → N} (hX : IsSphereChart cX) :
    ∃ (t : ℝ) (c : S2 × ℝ → N), |t| < 1 ∧ IsSphereChart c ∧ core c ∈ 𝒪 ∧
      ∀ v, cX (v, t) ∉ core c := by
  obtain ⟨v₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨h₀, hh₀, hlev⟩ := exists_system_of_levels hY
  have hab : ∃ a b, h₀ a = 0 ∧ h₀ b = 0 ∧
      connectedComponentIn {y | h₀ y = 0} a ≠ connectedComponentIn {y | h₀ y = 0} b ∧
      connectedComponentIn {y | h₀ y = 0} a ∈ 𝒪 ∧ connectedComponentIn {y | h₀ y = 0} b ∈ 𝒪 := by
    obtain ⟨ha, haC⟩ := hlev 1 (.inl rfl) v₀
    obtain ⟨hb, hbC⟩ := hlev (-1) (.inr rfl) v₀
    refine ⟨_, _, ha, hb, fun h => ?_, haC ▸ level_mem hclosed hnonsep hY hY𝒪 one_ne_zero,
      hbC ▸ level_mem hclosed hnonsep hY hY𝒪 (neg_ne_zero.2 one_ne_zero)⟩
    have hmem : cY (v₀, (1 : ℝ)) ∈ range fun w => cY (w, (-1 : ℝ)) :=
      hbC ▸ h ▸ mem_connectedComponentIn ha
    obtain ⟨w, hw⟩ := hmem
    have := (Prod.mk.inj (hY.injective hw)).2
    norm_num at this
  have hc1 : ∀ j : Fin 1, IsOpenEmbedding ((fun _ => cX) j) := fun _ => hX.isOpenEmbedding
  have hd1 : ∀ (j : Fin 1) (p : S2 × ℝ), |p.2| ≤ 2 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ((fun _ => cX) j) p :=
    fun _ p _ => hX.isLocalDiffeomorph p
  obtain ⟨t, ht, htr⟩ := KneserMilnor.exists_transverseLevels hh₀ hc1 hd1
  have hdis : Pairwise fun i j : Fin 1 =>
      Disjoint (range ((fun _ => cX) i)) (range ((fun _ => cX) j)) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨n, hn⟩ := KneserMilnor.exists_hasCircleCover hh₀ hc1 hdis hd1 ht htr
  refine ⟨t 0, ?_⟩
  clear hlev
  induction n using Nat.strong_induction_on generalizing h₀ with
  | _ n ih =>
    obtain ⟨a, b, ha, hb, hne, ha𝒪, hb𝒪⟩ := hab
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain ⟨C, -, -, hCu⟩ := hn
      obtain ⟨c, hc, hcC, -⟩ := exists_sphereChart_of_isSphereSystem o hh₀ ha
      refine ⟨c, ht 0, hc, hcC ▸ ha𝒪, fun v hv => ?_⟩
      have hmem : cX (v, t 0) ∈ KneserMilnor.levelTrace h₀ (fun _ => cX) t :=
        ⟨connectedComponentIn_subset {y | h₀ y = 0} _ (hcC ▸ hv), mem_iUnion.2 ⟨0, v, rfl⟩⟩
      rw [← hCu] at hmem
      exact (mem_iUnion.1 hmem).elim fun k => k.elim0
    obtain ⟨σ, hσ, e, τ, h₁, he, hcut, -, htr₁, n', hn', hcov⟩ :=
      KneserMilnor.exists_innermost_cut hh₀ hc1 hdis hd1 ht htr hn hn0
    obtain ⟨hs, hz⟩ : KneserMilnor.IsSphereSystem (fun x => σ * h₀ x) ∧
        {y | σ * h₀ y = 0} = {y | h₀ y = 0} := by
      rcases hσ with rfl | rfl
      · simp [hh₀]
      · simp only [neg_mul, one_mul]
        exact ⟨hh₀.neg, by simp⟩
    generalize hhs : (fun x => σ * h₀ x) = hS at he hcut hs
    have hz' : {y | hS y = 0} = {y | h₀ y = 0} := hhs ▸ hz
    rw [← hz'] at hne ha𝒪 hb𝒪
    replace ha : hS a = 0 := (Set.ext_iff.1 hz' a).2 ha
    replace hb : hS b = 0 := (Set.ext_iff.1 hz' b).2 hb
    have hh₁ := hs.handleCut he hcut
    clear hz hz' hhs hh₀ htr hn
    set R := connectedComponentIn {y | hS y = 0} (e (1, 0))
    by_cases hkeep : connectedComponentIn {y | hS y = 0} a ≠ R ∧
        connectedComponentIn {y | hS y = 0} b ≠ R
    · obtain ⟨ha1, haC, -⟩ := connectedComponentIn_cut_eq hs he hcut ha hkeep.1
      obtain ⟨hb1, hbC, -⟩ := connectedComponentIn_cut_eq hs he hcut hb hkeep.2
      exact ih n' hn' h₁ hh₁ ⟨a, b, ha1, hb1, by rw [haC, hbC]; exact hne, haC ▸ ha𝒪,
        hbC ▸ hb𝒪⟩ htr₁ hcov
    wlog haR : connectedComponentIn {y | hS y = 0} a = R generalizing a b
    · exact this b a ha𝒪 hb𝒪 hne.symm hb ha (fun h => hkeep h.symm)
        (not_not.1 fun h => hkeep ⟨haR, h⟩)
    have hbR : connectedComponentIn {y | hS y = 0} b ≠ R := haR ▸ hne.symm
    obtain ⟨hb1, hbC, hbd⟩ := connectedComponentIn_cut_eq hs he hcut hb hbR
    obtain ⟨cb, hcb, hcbC, -⟩ := exists_sphereChart_of_isSphereSystem o hh₁ hb1
    obtain ⟨hσ0, hσ1⟩ := handleHeight_mem hcut.pos (show ‖(0 : ℂ)‖ ≤ 1 by simp)
    have hcap : ∀ s : ℝ, |s| = handleHeight τ 0 → h₁ (e (0, s)) = 0 ∧
        Disjoint (core cb) (connectedComponentIn {y | h₁ y = 0} (e (0, s))) := fun s hs' => by
      have hmem : ((0 : ℂ), s) ∈ slab τ :=
        ⟨mem_closedBall_self (by linarith [hcut.pos]), abs_le.1 (hs'.trans_le hσ1)⟩
      refine ⟨(hcut.eq_zero_iff_chart _ (hcut.slab_subset hmem)).2
        ((KneserMilnor.handleModel_eq_zero_iff hcut.pos (by simp)).2 (.inl hs')),
        disjoint_left.2 fun y hy hy' => ?_⟩
      rw [hcbC, hbC] at hy
      have h1 : h₁ (e (0, s)) = 0 :=
        (connectedComponentIn_nonempty_iff (F := {z | h₁ z = 0})).1 ⟨y, hy'⟩
      have h2 : connectedComponentIn {y | h₁ y = 0} (e (0, s)) =
          connectedComponentIn {y | hS y = 0} b := by
        exact ((connectedComponentIn_eq hy').trans (connectedComponentIn_eq (hbC.symm ▸ hy : y ∈
          connectedComponentIn {z | h₁ z = 0} b)).symm).trans hbC
      exact disjoint_left.1 hbd (h2 ▸ mem_connectedComponentIn h1) ⟨_, hmem, rfl⟩
    obtain ⟨hp0, hpd⟩ := hcap _ (abs_of_pos hσ0)
    obtain ⟨hm0, hmd⟩ := hcap _ (by rw [abs_neg, abs_of_pos hσ0] : |-handleHeight τ 0| = _)
    obtain ⟨cp, hcp, hcpC, hsp⟩ := exists_sphereChart_of_isSphereSystem o hh₁ hp0
    obtain ⟨cm, hcm, hcmC, hsm⟩ := exists_sphereChart_of_isSphereSystem o hh₁ hm0
    have hb𝒪' : core cb ∈ 𝒪 := hcbC ▸ hbC.symm ▸ hb𝒪
    have hdb : ∀ y ∈ connectedComponentIn {y | h₁ y = 0} b,
        y ∈ core cb := fun y hy => hcbC.symm ▸ hy
    by_cases hp : IsPreconnected (core cp)ᶜ
    · exact ih n' hn' h₁ hh₁ ⟨_, b, hp0, hb1, fun h => disjoint_left.1 hpd
        (hdb _ (h ▸ mem_connectedComponentIn hp0)) (mem_connectedComponentIn hp0),
        hcpC ▸ hclosed cb cp hcb hcp hb𝒪' (hcpC.symm ▸ hpd) hp, hbC.symm ▸ hb𝒪⟩ htr₁ hcov
    by_cases hm : IsPreconnected (core cm)ᶜ
    · exact ih n' hn' h₁ hh₁ ⟨_, b, hm0, hb1, fun h => disjoint_left.1 hmd
        (hdb _ (h ▸ mem_connectedComponentIn hm0)) (mem_connectedComponentIn hm0),
        hcmC ▸ hclosed cb cm hcb hcm hb𝒪' (hcmC.symm ▸ hmd) hm, hbC.symm ▸ hb𝒪⟩ htr₁ hcov
    obtain ⟨ca, hca, hcaC, -⟩ := exists_sphereChart_of_isSphereSystem o hs ha
    have hcaR : core ca = R := hcaC.trans haR
    refine (false_of_separating_caps he hcut ?_ ?_ hcp hcm hcpC hcmC hsp hsm hp hm).elim
    · show IsPreconnected Rᶜ
      rw [← hcaR]
      exact hnonsep ca hca (hcaC.symm ▸ ha𝒪)
    · intro x hx _ _ hxR
      obtain ⟨-, hxC, hxd⟩ := connectedComponentIn_cut_eq hs he hcut hx fun h =>
        hxR (h ▸ mem_connectedComponentIn hx)
      exact hxC.symm ▸ hxd

end HandleCalculus
