/-
Loops dual to the strips of a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LegSystem
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageDisc

/-!
# Dual loops exist

Strips that cut a page into a disc have dual loops at each point off them.  The page off bands about
their middles is a smooth disc with the point as centre.  Its radii to the sides of the bands,
made straight at their ends, are the legs of the loops.

## Main results

* `FurtherProofs.ContactClass.exists_isPageLegs`: the legs.
* `ContactClass.exists_isDualLoops`: the loops.
-/

open Set Function Metric Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **The legs of a disc.**  A smooth disc that is the page off the bands of strips has legs, in the
directions of the middles of the sides of the bands. -/
theorem exists_isPageLegs (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {κ : Type*} [Finite κ]
    {F : κ → ℝ × ℝ → M} {δ : ℝ} (hF : IsStripSystem π T δ F) {G : ℂ → M}
    (hGc : ContinuousOn G (closedBall 0 1)) (hGi : InjOn G (closedBall 0 1))
    (hGK : G '' closedBall 0 1 = ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)))
    (hGb : G '' ball 0 1 = ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
      ((⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))))
    (hG : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ G z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z)) :
    ∃ a h, IsPageLegs π L F G a h ∧
      ∀ i, G (a (i, false)) = F i (1 / 2, -(1 / 2)) ∧ G (a (i, true)) = F i (1 / 2, 1 / 2) := by
  -- the halves of the strips
  let σ : Bool → ℝ := fun b => cond b 1 (-1)
  have hσ : ∀ b, |σ b| = 1 := fun b => by cases b <;> simp [σ]
  have hσ0 : ∀ b, σ b ≠ 0 := fun b => by cases b <;> simp [σ]
  let P : κ × Bool → ℝ × ℝ → M := fun p q => F p.1 (q.1, σ p.2 * q.2)
  have hbox : ∀ b, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (q.1, σ b * q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun b q hq =>
    ⟨hq.1, abs_le.1 (by rw [abs_mul, hσ, one_mul]; exact abs_le.2 hq.2)⟩
  have hbox' : ∀ b, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      (q.1, σ b * q.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun b q hq =>
    ⟨hq.1, abs_lt.1 (by rw [abs_mul, hσ, one_mul]; exact abs_lt.2 hq.2)⟩
  have hPP : ∀ p q, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      P p x = P q y → p.1 = q.1 ∧ x.1 = y.1 ∧ σ p.2 * x.2 = σ q.2 * y.2 := by
    intro p q x hx y hy he
    obtain ⟨h1, h2⟩ := hF.eq_of_apply_eq (hbox p.2 x hx) (hbox q.2 y hy) he
    exact ⟨h1, (Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩
  have hPp : ∀ p q, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      P p x = P q y → p = q := fun p q x hx y hy he => by
    obtain ⟨h1, -, h2⟩ := hPP p q x ⟨hx.1, le_trans (by norm_num) hx.2.1.le, hx.2.2⟩ y
      ⟨hy.1, le_trans (by norm_num) hy.2.1.le, hy.2.2⟩ he
    refine Prod.ext h1 ?_
    have h3 := hx.2.1
    have h4 := hy.2.1
    cases hb : p.2 <;> cases hc : q.2 <;> simp only [hb, hc, σ, cond_true, cond_false] at h2
    exacts [rfl, by exfalso; linarith, by exfalso; linarith, rfl]
  have hPs : ∀ p, ∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (P p) x ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (P p) x) := fun p x hx => by
    have h1 := hbox' p.2 x hx
    refine immersed_comp (A := fun q => (q.1, σ p.2 * q.2)) ((hF.contMDiffOn p.1).contMDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h1)) (hF.mfderiv_injective p.1 _ h1) (by fun_prop)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (σ p.2))) fun v w he => ?_
    obtain ⟨h2, h3⟩ := Prod.mk.inj he
    exact Prod.ext h2 (mul_left_cancel₀ (hσ0 p.2) h3)
  have hband : ∀ b, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2),
      (q.1, σ b * q.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := fun b q hq =>
    ⟨hq.1, abs_le.1 (by rw [abs_mul, hσ, one_mul]; exact abs_le.2 hq.2)⟩
  -- the ends of the legs
  have hq : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  have ha : ∀ p, ∃ a ∈ closedBall (0 : ℂ) 1, G a = P p (1 / 2, 1 / 2) := fun p => by
    refine hGK.ge ((strip_mem_sdiff_iff hF p.1 ⟨by norm_num, ?_⟩).2 ?_)
    · exact (hbox p.2 _ ⟨hq.1, by norm_num⟩).2
    · rw [abs_mul, hσ, one_mul]
      exact le_abs_self _
  choose a haK ha using ha
  have hanorm : ∀ p, ‖a p‖ = 1 := fun p => by
    refine (mem_closedBall_zero_iff.1 (haK p)).eq_of_not_lt fun h => ?_
    refine (hGb.le (mem_image_of_mem G (mem_ball_zero_iff.2 h))).2 (Or.inr (mem_iUnion.2
      ⟨p.1, _, hband p.2 _ ⟨hq.1, by norm_num⟩, (ha p).symm⟩))
  have hai : Injective a := fun p q h => hPp p q _ hq _ hq (by rw [← ha p, ← ha q, h])
  have hnorm : ∀ p (s : ℝ), ‖s • a p‖ = |s| := fun p s => by
    rw [norm_smul, hanorm, mul_one, Real.norm_eq_abs]
  have hK : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, s • a p ∈ closedBall (0 : ℂ) 1 := fun p s hs => by
    rw [mem_closedBall_zero_iff, hnorm, abs_of_nonneg hs.1]
    exact hs.2
  have hb : ∀ p, ∀ s ∈ Ioo (-1 : ℝ) 1, s • a p ∈ ball (0 : ℂ) 1 := fun p s hs => by
    rw [mem_ball_zero_iff, hnorm]
    exact abs_lt.2 hs
  have hβc : ∀ p, ContinuousOn (fun s : ℝ => G (s • a p)) (Icc 0 1) := fun p =>
    hGc.comp (by fun_prop) (hK p)
  have hone : ∀ p, G ((1 : ℝ) • a p) = P p (1 / 2, 1 / 2) := fun p => by rw [one_smul, ha]
  have hray : ∀ p q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G (s • a p) = G (t • a q) →
      s = t ∧ (s = 0 ∨ p = q) := fun p q s hs t ht he => by
    have h1 := hGi (hK p s hs) (hK q t ht) he
    have h2 : s = t := by
      have h2 := congrArg norm h1
      rwa [hnorm, hnorm, abs_of_nonneg hs.1, abs_of_nonneg ht.1] at h2
    subst h2
    exact ⟨rfl, or_iff_not_imp_left.2 fun h2 => hai (smul_right_injective ℂ h2 h1)⟩
  -- the other radii
  let O : κ × Bool → Set M := fun p => ⋃ q, ⋃ _ : q ≠ p, (fun s : ℝ => G (s • a q)) '' Icc 0 1
  have hO : ∀ p, IsClosed (O p) := fun p => isClosed_iUnion_of_finite fun q =>
    isClosed_iUnion_of_finite fun _ => (isCompact_Icc.image_of_continuousOn (hβc q)).isClosed
  have hO1 : ∀ p, G ((1 : ℝ) • a p) ∉ O p := fun p h => by
    obtain ⟨q, hqp, s, hs, he⟩ := mem_iUnion₂.1 h
    obtain ⟨rfl, h1 | h1⟩ := hray q p s hs 1 ⟨zero_le_one, le_rfl⟩ he
    exacts [one_ne_zero h1, hqp h1]
  have hnear : ∀ p, ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), G (s • a p) ∈ P p '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
      fun p => by
    obtain ⟨V, hV, hVF⟩ := exists_isOpen_strip_of_isStripSystem o hsm hπ hF p.1
    have h1 : G ((1 : ℝ) • a p) ∈ V := by
      rw [hone]
      refine (hVF.ge (mem_image_of_mem (F p.1) (x := (1 / 2, σ p.2 * (1 / 2))) ⟨hq.1, ?_⟩)).1
      exact abs_lt.1 (by rw [abs_mul, hσ, one_mul]; norm_num [abs_of_pos])
    filter_upwards [(hβc p 1 ⟨zero_le_one, le_rfl⟩).eventually_mem (hV.mem_nhds h1),
      self_mem_nhdsWithin] with s hs hs'
    obtain ⟨x, hx, he⟩ := hVF.le ⟨hs, (hGK.le (mem_image_of_mem G (hK p s hs'))).1⟩
    refine ⟨(x.1, σ p.2 * x.2), hbox p.2 x ⟨hx.1, Ioo_subset_Icc_self hx.2⟩, ?_⟩
    show F p.1 (x.1, σ p.2 * (σ p.2 * x.2)) = _
    rw [← mul_assoc, ← abs_mul_abs_self, hσ, one_mul, one_mul, he]
  have hleg := fun p => exists_straight_leg (β := fun s : ℝ => G (s • a p)) (P := P p) (hβc p)
    (fun s hs t ht he => (hray p p s hs t ht he).1)
    (fun s hs => immersed_curve (γ := fun s : ℝ => s • a p) (hG _ (hb p s hs)).1
      (hG _ (hb p s hs)).2 (by fun_prop) ((hasDerivAt_id s).smul_const (a p)) (by
        rw [one_smul, ← norm_ne_zero_iff, hanorm]
        exact one_ne_zero))
    ((hF.continuousOn p.1).comp (by fun_prop) (hbox p.2))
    (fun x hx y hy he => Prod.ext (hPP p p x hx y hy he).2.1
      (mul_left_cancel₀ (hσ0 p.2) (hPP p p x hx y hy he).2.2)) (hPs p) (hone p) (hnear p)
    (fun s hs => by
      rintro ⟨x, hx, he⟩
      have h1 := hGb.le (mem_image_of_mem G (hb p s ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2⟩))
      exact h1.2 (Or.inr (mem_iUnion.2 ⟨p.1, _, hband p.2 x hx, he⟩))) (hO p) (hO1 p)
  choose h h1 h2 h3 h4 h5 using hleg
  have h0 : ∀ p, h p 0 = G 0 := fun p => by rw [h2 p 0 (by norm_num), zero_div, zero_smul]
  have h6 : ∀ p, ∀ u ∈ Icc (0 : ℝ) (1 / 4), (∃ s ∈ Icc (0 : ℝ) 1, h p u = G (s • a p)) ∨
      h p u ∉ O p ∧ ∃ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (1 / 2 : ℝ) 1, h p u = P p x := fun p u hu => by
    rcases hu.2.eq_or_lt with rfl | h7
    · refine Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [h3 p _ le_rfl, hone]
      norm_num
    · exact (h5 p u ⟨hu.1, h7⟩).imp_left fun ⟨s, hs, he⟩ => ⟨s, Ico_subset_Icc_self hs, he⟩
  have h7 : ∀ p, ∀ u ∈ Icc (0 : ℝ) (1 / 4), ∀ s : ℝ, s = 0 → h p u = G (s • a p) → u = 0 :=
    fun p u hu s hs he => h4 p hu ⟨le_rfl, by norm_num⟩ (by rw [he, h0, hs, zero_smul])
  refine ⟨a, h, ⟨hGc, hGi, hGK, hGb, hG, hanorm, hai, h1, h2, fun i u hu => ?_, fun i u hu => ?_,
    h4, fun p u hu => ?_, fun p q hpq u hu v hv he => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [h3 _ u hu]
    show F i (1 / 2, -1 * (1 - 2 * u)) = _
    rw [neg_one_mul, neg_sub]
  · rw [h3 _ u hu]
    show F i (1 / 2, 1 * (1 - 2 * u)) = _
    rw [one_mul]
  · rcases h5 p u hu with ⟨s, hs, he⟩ | ⟨-, x, hx, he⟩
    · exact he ▸ mem_image_of_mem G (hb p s ⟨lt_of_lt_of_le (by norm_num) hs.1, hs.2⟩)
    · have hx' : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨Ioo_subset_Icc_self hx.1, le_trans (by norm_num) hx.2.1.le, hx.2.2.le⟩
      obtain ⟨h8, h9⟩ := hF.mem_page p.1 (x.1, σ p.2 * x.2) ⟨hx.1, (hbox p.2 x hx').2⟩
      rw [he, hGb]
      refine ⟨Or.inr h8, not_or.2 ⟨h9, fun h10 => ?_⟩⟩
      obtain ⟨k, y, hy, he'⟩ := mem_iUnion.1 h10
      obtain ⟨-, rfl⟩ := hF.eq_of_apply_eq (i := k) (j := p.1)
        ⟨hy.1, le_trans (by norm_num) hy.2.1, hy.2.2.trans (by norm_num)⟩ (hbox p.2 x hx') he'
      have h11 := abs_le.2 hy.2
      rw [abs_mul, hσ, one_mul] at h11
      exact (le_abs_self _).trans h11 |>.not_gt hx.2.1
  · rcases h6 p u hu with ⟨s, hs, h8⟩ | ⟨h8, x, hx, h9⟩ <;>
      rcases h6 q v hv with ⟨t, ht, h10⟩ | ⟨h10, y, hy, h11⟩
    · obtain ⟨rfl, h11 | h11⟩ := hray p q s hs t ht (h8.symm.trans (he.trans h10))
      · exact ⟨h7 p u hu s h11 h8, h7 q v hv s h11 h10⟩
      · exact absurd h11 hpq
    · exact (h10 (mem_iUnion₂.2 ⟨p, hpq, s, hs, h8.symm.trans he⟩)).elim
    · exact (h8 (mem_iUnion₂.2 ⟨q, hpq.symm, t, ht, h10.symm.trans he.symm⟩)).elim
    · refine absurd (hPp p q x ⟨Ioo_subset_Icc_self hx.1, ?_⟩ y ⟨Ioo_subset_Icc_self hy.1, ?_⟩
        (h9.symm.trans (he.trans h11))) hpq
      · exact ⟨lt_of_le_of_lt (by norm_num) hx.2.1, hx.2.2.le⟩
      · exact ⟨lt_of_le_of_lt (by norm_num) hy.2.1, hy.2.2.le⟩
  · rw [ha]
    show F i (1 / 2, -1 * (1 / 2)) = _
    rw [neg_one_mul]
  · rw [ha]
    show F i (1 / 2, 1 * (1 / 2)) = _
    rw [one_mul]

end FurtherProofs.ContactClass

namespace ContactClass

open FurtherProofs.ContactClass in
/-- **Dual loops.**  Strips that cut a page into a disc have dual loops at a point off them. -/
theorem exists_isDualLoops {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T : Knot.Tube L} (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} {δ : ℝ} (hF : IsStripSystem π T δ F) {Q : ℂ → M}
    {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) {w : M}
    (hw : w ∈ ({q | π q = -1} \ ⋃ j, range (L j)) \
      ⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ g : Fin d → ℝ → M, IsDualLoops π L F w g := by
  obtain ⟨x, hx⟩ : (⋃ i, range (L i)).Nonempty := by
    rcases isEmpty_or_nonempty (Fin d) with h | ⟨⟨i⟩⟩
    · exact ⟨Q 1, (hQ.mem_iff (by simp)).2 ⟨norm_one, fun p => h.elim p.1⟩⟩
    · exact ⟨_, apply_side_mem_of_isPageCut hQ i (Or.inl rfl)⟩
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  obtain ⟨G, hGc, hGi, hGK, hGb, hG, rfl⟩ := exists_pageDisc o i.pos hB.1 hπ hF hQ (η := 1 / 2)
    (by constructor <;> norm_num) hw.1.1 (not_or.2 ⟨hw.1.2, fun h => hw.2 (iUnion_mono (fun i =>
      image_mono (Set.prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)))) h)⟩)
  obtain ⟨a', h, H, -⟩ := exists_isPageLegs o hB.1 hπ hF hGc hGi hGK hGb hG
  exact ⟨_, H.isDualLoops hF⟩

end ContactClass
