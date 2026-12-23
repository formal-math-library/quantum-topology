/-
The embedding of a page into a disc with bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.Proofs.PageFrame
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.StripGerm
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.StripRim
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.DiscExtension
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageDisc

/-!
# The embedding of a page into a disc with bands

A page cut and the strips across its arcs cut a page into a disc.  So the double of the page has a
map to a disc with bands that embeds the page and carries the strips into the bands.

## Main results

* `FurtherProofs.ContactClass.IsDoublePage.exists_pageEmbedding`: the map.
-/

open Set Function Filter Metric FarFloer.Contact FarFloer.Contact.BandedDisc ContactClass
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {X : Type} [TopologicalSpace X]
  [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [Nonempty X]
  {ι : X → M} {d : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {S : Fin d → ℂ → X}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space X]
  [IsManifold (𝓡 2) ∞ X] [Nonempty X] in
/-- Parts of the strips on the surface and in the manifold. -/
theorem IsDoublePage.mem_strip_iff (hι : IsDoublePage L π ι)
    (hS : ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, ι (S i w) = F i (w.re, w.im)) {A : Set ℝ}
    (hA : A ⊆ Icc (-1) 1) {i : Fin d} {x : X} :
    x ∈ S i '' (Icc (0 : ℝ) 1 ×ℂ A) ↔ ι x ∈ F i '' (Icc 0 1 ×ˢ A) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(w.re, w.im), hw, (hS i w ⟨hw.1, hA hw.2⟩).symm⟩
  · rintro ⟨q, hq, hqx⟩
    exact ⟨⟨q.1, q.2⟩, hq, hι.isEmbedding.injective ((hS i _ ⟨hq.1, hA hq.2⟩).trans hqx)⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space X]
  [IsManifold (𝓡 2) ∞ X] in
/-- The binding on the surface. -/
theorem IsDoublePage.exists_pageCollar_eq_iff (hι : IsDoublePage L π ι)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : X} :
    (∃ (j : Fin n) (t : ℝ), pageCollar T ι j t = x) ↔ ι x ∈ ⋃ i, range (L i) := by
  simp only [mem_iUnion, mem_range, ← hι.isEmbedding.injective.eq_iff, hι.apply_pageCollar hπ,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, Complex.ofReal_zero, T.core]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space X]
  [IsManifold (𝓡 2) ∞ X] in
/-- The rim of the page off the strips, on the surface. -/
theorem IsDoublePage.mem_stripRim_iff (hι : IsDoublePage L π ι)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hF : IsStripSystem π T δ F)
    (hS : ∀ i, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1, ι (S i w) = F i (w.re, w.im)) {x : X} :
    x ∈ stripRim (pageCollar T ι) S ↔
      ((ι x ∈ ⋃ i, range (L i)) ∨ ι x ∈ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))) ∧
        ι x ∉ ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-(3 / 4)) (3 / 4)) := by
  have hcore := hι.exists_pageCollar_eq_iff hπ (x := x)
  have hopen : ((∀ i, x ∉ S i '' (Icc (0 : ℝ) 1 ×ℂ Ioo (-(3 / 4) : ℝ) (3 / 4))) ↔
      ι x ∉ ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-(3 / 4)) (3 / 4))) := by
    rw [mem_iUnion, not_exists]
    exact forall_congr' fun i => not_congr (hι.mem_strip_iff hS fun t ht =>
        ⟨le_trans (by norm_num) ht.1.le,
      ht.2.le.trans (by norm_num)⟩)
  constructor
  · rintro (⟨h1, h2⟩ | h1)
    · exact ⟨Or.inl (hcore.1 h1), hopen.1 h2⟩
    · obtain ⟨p, s, hs, rfl⟩ := mem_iUnion.1 h1
      have hm : stripTurn p.2 ⟨s, 3 / 4⟩ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4) :=
        stripTurn_mem ⟨hs, by norm_num⟩
      have hm' : stripTurn p.2 ⟨s, 3 / 4⟩ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 :=
        stripTurn_mem ⟨hs, by norm_num⟩
      refine ⟨Or.inr (mem_iUnion.2 ⟨p.1, _, hm, (hS _ _ hm').symm⟩), fun h2 => ?_⟩
      obtain ⟨i, q, hq, hqx⟩ := mem_iUnion.1 h2
      rw [hS _ _ hm'] at hqx
      have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hq.1, le_trans (by norm_num) hq.2.1.le, hq.2.2.le.trans (by norm_num)⟩
      obtain ⟨-, rfl⟩ := hF.eq_of_apply_eq hq' hm' hqx
      have h3 := hq.2
      cases hp : p.2 <;> simp [stripTurn, hp] at h3
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨hcore.2 h1, hopen.2 h2⟩
    · obtain ⟨i, ⟨s, u⟩, ⟨hs, hu⟩, hx⟩ := mem_iUnion.1 h1
      have hxS : x = S i ⟨s, u⟩ := hι.isEmbedding.injective (hx.symm.trans
        (hS i ⟨s, u⟩ ⟨hs, le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩).symm)
      refine Or.inr (mem_iUnion.2 ?_)
      rcases hu.1.eq_or_lt with h3 | h3
      · refine ⟨(i, false), 1 - s, ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, ?_⟩
        rw [hxS]
        exact congrArg (S i) (Complex.ext (by simp [stripTurn]) (by simpa [stripTurn] using h3))
      · rcases hu.2.eq_or_lt with h4 | h4
        · exact ⟨(i, true), s, hs, by rw [hxS, show u = 3 / 4 from h4]; rfl⟩
        · exact (h2 (mem_iUnion.2 ⟨i, (s, u), ⟨hs, h3, h4⟩, hx⟩)).elim

/-- **The page embeds into a disc with bands**, the strips in the bands. -/
theorem IsDoublePage.exists_pageEmbedding (hι : IsDoublePage L π ι) (hd : 0 < d)
    (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hF : IsStripSystem π T δ F)
    {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) {w : M}
    (hw : π w = -1)
    (hwF : w ∉ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))) :
    ∃ (e : Fin d × Bool → Fin (2 * d)) (Y : Type) (_ : TopologicalSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y) (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y)
      (B : BandedPlane e Y) (φ : X → Y), Injective e ∧
      (∀ x, ι x ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} →
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x) ∧
      InjOn φ (ι ⁻¹' ((⋃ i, range (L i)) ∪ {q | π q = -1})) ∧
      φ '' (ι ⁻¹' ⋃ i, range (L i)) = {y | B.height y = 0} ∧
      ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4), ∀ x, ι x = F i p →
        φ x = B.strip i (stripCoord d p) := by
  by_contra hgoal
  obtain ⟨S, J, m, c, k, h, hS⟩ := hι.exists_isStripFrame hπ hF
  obtain ⟨G, hG, hGi, hGK, hGb, hGs, -⟩ :=
    exists_pageDisc o hn hsm hπ hF hQ (η := 3 / 4) (by norm_num) hw hwF
  have hclosed : (⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))) ⊆
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := iUnion_mono fun i => image_mono
    (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hpage : (⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ⊆ (⋃ i, range (L i)) ∪ {q | π q = -1} := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨p, hp, rfl⟩
    by_cases h1 : p.1 = 0 ∨ p.1 = 1
    · exact Or.inl ((strip_mem_binding_iff hF i hp).2 h1)
    · push Not at h1
      exact Or.inr (hF.mem_page i p ⟨⟨hp.1.1.lt_of_ne' h1.1, hp.1.2.lt_of_ne h1.2⟩, hp.2⟩).1
  -- the disc on the surface
  let g : ℂ → X := fun z => invFun ι (G z)
  have hg : ∀ z ∈ closedBall (0 : ℂ) 1, ι (g z) = G z := fun z hz => invFun_eq <| by
    refine hι.range_eq.superset ?_
    exact (hGK.subset (mem_image_of_mem G hz)).1.imp_right Or.inr
  have hgc : ContinuousOn g (closedBall 0 1) := hι.isEmbedding.continuousOn_iff.2 (hG.congr hg)
  have hgi : InjOn g (closedBall 0 1) := fun z hz z' hz' hzz => hGi hz hz' (by
    rw [← hg z hz, ← hg z' hz', hzz])
  have hgs : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g z := fun z hz => by
    have h1 : ∀ y ∈ ball (0 : ℂ) 1, (ι ∘ g) y = G y := fun y hy => hg y (ball_subset_closedBall hy)
    refine hι.isLocalDiffeomorphAt isOpen_ball (fun y hy =>
      ((hGs y hy).1.contMDiffWithinAt).congr_of_mem h1 hy) hz ?_
    have h2 : ι ∘ g =ᶠ[𝓝 z] G := eventually_of_mem (isOpen_ball.mem_nhds hz) h1
    rw [h2.mfderiv_eq]
    exact (hGs z hz).2
  have himg : ∀ {A}, A ⊆ closedBall (0 : ℂ) 1 → ∀ x, x ∈ g '' A ↔ ι x ∈ G '' A := by
    intro A hA x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hg z (hA hz)).symm⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, hι.isEmbedding.injective ((hg z (hA hz)).trans hzx)⟩
  have hrim : g '' sphere 0 1 = stripRim (pageCollar T ι) S := by
    ext x
    rw [hι.mem_stripRim_iff hπ hF hS, himg sphere_subset_closedBall, ← closedBall_sdiff_ball,
      hGi.image_sdiff, inter_eq_right.2 ball_subset_closedBall, hGK, hGb]
    have h1 : ι x ∈ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) →
        ι x ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} := fun h1 => hpage (hclosed h1)
    have h2 : ι x ∈ ⋃ i, range (L i) → ι x ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} := Or.inl
    simp only [Set.mem_sdiff, mem_union (ι x) (⋃ i, range (L i)) (⋃ i, F i '' _)]
    tauto
  have hpre : IsPreconnected (stripRim (pageCollar T ι) S) := by
    rw [← hrim]
    refine IsPreconnected.image ?_ g (hgc.mono sphere_subset_closedBall)
    exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
  obtain ⟨ν, r, e, hν, he, heν, hends⟩ := h.exists_pairedEnds hd hpre
  obtain ⟨Y, _, _, _, _, ⟨B⟩⟩ := exists_nonempty_bandedPlane he
  obtain ⟨O, f, hO, hf, hfi, hfS, hfC, hcov⟩ := h.exists_germ hν hd he heν B
  -- the binding and the strips
  let box := Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4)
  let N : Set X := ι ⁻¹' (⋃ i, range (L i)) ∪ ⋃ i, S i '' box
  have hbox : Icc (-(3 / 4) : ℝ) (3 / 4) ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hrN : stripRim (pageCollar T ι) S ⊆ N := fun x hx =>
    ((hι.mem_stripRim_iff hπ hF hS).1 hx).1.imp_right fun h1 => by
      obtain ⟨i, h1⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨i, (hι.mem_strip_iff hS hbox).2 h1⟩
  have hNr : ∀ x ∈ N, x ∈ stripRim (pageCollar T ι) S ∨ ∃ i, x ∈ S i '' box := by
    rintro x (hx | hx)
    · by_cases h1 : ι x ∈ ⋃ i, F i '' (Icc 0 1 ×ˢ Ioo (-(3 / 4)) (3 / 4))
      · obtain ⟨i, h1⟩ := mem_iUnion.1 h1
        exact Or.inr ⟨i, (hι.mem_strip_iff hS hbox).2
          (image_mono (prod_mono_right Ioo_subset_Icc_self) h1)⟩
      · exact Or.inl ((hι.mem_stripRim_iff hπ hF hS).2 ⟨Or.inl hx, h1⟩)
    · exact Or.inr (mem_iUnion.1 hx)
  have hedge : ∀ i, S i ⟨0, 3 / 4⟩ ∈ stripRim (pageCollar T ι) S ∩ S i '' box := fun i =>
    ⟨Or.inr (mem_iUnion.2 ⟨(i, true), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩), _,
      ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩, rfl⟩
  have hSpre : ∀ i, IsPreconnected (S i '' box) := fun i => by
    refine IsPreconnected.image ?_ (S i) fun z hz => ?_
    · exact (Convex.inter ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm)
        ((convex_Icc (-(3 / 4) : ℝ) (3 / 4)).linear_preimage Complex.imLm)).isPreconnected
    · exact (h.isLocalDiffeomorphAt_strip i z ⟨hz.1, lt_of_lt_of_le (by norm_num) hz.2.1,
        hz.2.2.trans_lt (by norm_num)⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hNc : IsConnected N := by
    refine ⟨⟨_, hrN (hedge ⟨0, hd⟩).1⟩,
      isPreconnected_of_forall (S ⟨0, hd⟩ ⟨0, 3 / 4⟩) fun x hx => ?_⟩
    rcases hNr x hx with h1 | ⟨i, h1⟩
    · exact ⟨_, hrN, (hedge _).1, h1, hpre⟩
    · exact ⟨_, union_subset hrN fun y hy => Or.inr (mem_iUnion.2 ⟨i, hy⟩), Or.inl (hedge _).1,
        Or.inr h1, hpre.union _ (hedge i).1 (hedge i).2 (hSpre i)⟩
  -- the rim goes into the disc
  have h5 : ball (0 : ℂ) √5 = {ζ | Complex.normSq ζ < 5} := by
    ext ζ
    rw [mem_ball_zero_iff, mem_ofPred_eq, Complex.normSq_eq_norm_sq, Real.lt_sqrt (norm_nonneg ζ)]
  have hrO : ∀ x ∈ stripRim (pageCollar T ι) S, x ∈ O ∧ f x ∈ B.disc '' ball 0 √5 := by
    intro x hx
    rw [h5]
    rcases h.exists_mem_of_mem_stripRim hν hx with ⟨p, ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩⟩ | ⟨j, hj, -⟩
    · have h1 : stripTurn p.2 ⟨s, 3 / 4⟩ ∈ box := stripTurn_mem ⟨hs, by norm_num⟩
      obtain ⟨h2, h3⟩ := hfS p.1 _ h1
      refine ⟨h2, ?_⟩
      have h4 := (stripCoord_mem hd (p := ((stripTurn p.2 ⟨s, 3 / 4⟩).re,
        (stripTurn p.2 ⟨s, 3 / 4⟩).im)) h1.1 (abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) h1.2.1,
          h1.2.2.trans_lt (by norm_num)⟩)).1
      have h6 : (stripCoord d ((stripTurn p.2 ⟨s, 3 / 4⟩).re,
          (stripTurn p.2 ⟨s, 3 / 4⟩).im)).im ≠ 0 := by
        rw [stripCoord_im]
        cases p.2 <;> norm_num [stripTurn]
      exact ⟨_, normSq_gluePoint_lt e p.1 h4 h6, ((B.disc_eq_strip_iff _
        (normSq_gluePoint_lt e p.1 h4 h6) p.1 _ h4).2 ⟨h6, rfl⟩).trans h3.symm⟩
    · obtain ⟨h1, ζ, h2, -, h3⟩ := hfC p t ht
      exact ⟨h1, ζ, h2, h3.symm⟩
    · obtain ⟨p, hp⟩ := hends j
      exact absurd hp (hj p)
  have hNO : N ⊆ O := fun x hx => (hNr x hx).elim (fun h1 => (hrO x h1).1) fun ⟨i, w, hw, hwx⟩ =>
    hwx ▸ (hfS i w hw).1
  have hU : IsOpen (B.disc '' ball 0 √5) := isOpen_iff_mem_nhds.2 fun y ⟨ζ, hζ, hζy⟩ => by
    rw [← hζy, ← (B.isLocalDiffeomorphAt_disc ζ (h5.subset hζ)).map_nhds_eq']
    exact image_mem_map (isOpen_ball.mem_nhds hζ)
  have hin : ∀ᶠ z in 𝓝ˢ (sphere (0 : ℂ) 1), z ∈ ball 0 1 → f (g z) ∈ B.disc '' ball 0 √5 := by
    refine eventually_nhdsSet_iff_forall.2 fun z hz => ?_
    obtain ⟨h1, h2⟩ := hrO (g z) (hrim.subset (mem_image_of_mem g hz))
    have h3 : ContinuousWithinAt (fun z => f (g z)) (closedBall 0 1) z :=
      (hf _ h1).contMDiffAt.continuousAt.comp_continuousWithinAt
        (hgc z (sphere_subset_closedBall hz))
    filter_upwards [eventually_nhdsWithin_iff.1 (h3 (hU.mem_nhds h2))] with y hy hy'
    exact hy (ball_subset_closedBall hy')
  have hout : ¬ f '' N ⊆ B.disc '' ball 0 √5 := fun h1 => by
    have h2 : (⟨0, 0⟩ : ℂ) ∈ box := ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩
    obtain ⟨ζ, h3, h4⟩ := h1 (mem_image_of_mem f (Or.inr (mem_iUnion.2 ⟨⟨0, hd⟩, _, h2, rfl⟩)))
    rw [(hfS _ _ h2).2] at h4
    refine ((B.disc_eq_strip_iff ζ (h5.subset h3) _ _ (stripCoord_mem hd (p := (0, 0))
      ⟨le_rfl, zero_le_one⟩ (by norm_num)).1).1 h4).1 ?_
    rw [stripCoord_im, zero_div]
  obtain ⟨φ, hφ, hφi, hφf⟩ := FurtherProofs.exists_extension_over_disc hO hf hfi hNc hNO hgc hgi
    hgs (disjoint_left.2 fun x hx hx' => by
      rw [himg ball_subset_closedBall, hGb] at hx'
      refine hx'.2 (hx.imp_right fun h1 => ?_)
      obtain ⟨i, h1⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨i, (hι.mem_strip_iff hS hbox).1 h1⟩) (hrim.subset.trans hrN)
    (fun ζ hζ => B.isLocalDiffeomorphAt_disc ζ (h5.subset hζ)) (h5 ▸ B.injOn_disc) hin hout
  have hφN : ∀ x ∈ N, φ x = f x := fun x hx => hφf.self_of_nhdsSet x hx
  have hall : ∀ x, ι x ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} → x ∈ N ∪ g '' ball 0 1 := by
    intro x hx
    by_cases h1 : ι x ∈ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))
    · refine Or.inl (h1.imp_right fun h1 => ?_)
      obtain ⟨i, h1⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨i, (hι.mem_strip_iff hS hbox).2 h1⟩
    · exact Or.inr ((himg ball_subset_closedBall x).2 (hGb.superset ⟨hx, h1⟩))
  refine hgoal ⟨e, Y, _, _, ‹_›, ‹_›, B, φ, he, fun x hx => hφ x (hall x hx), hφi.mono hall,
    Subset.antisymm ?_ fun y hy => ?_, fun i p hp x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxN : x ∈ N := Or.inl hx
    obtain ⟨j, t, hjt⟩ := (hι.exists_pageCollar_eq_iff hπ).2 hx
    have hz : ∀ i, ∀ w ∈ box, S i w = x → B.height (φ x) = 0 := by
      rintro i w hw rfl
      obtain ⟨h1, -, -, h2⟩ := stripCoord_mem hd (p := (w.re, w.im)) hw.1
        (abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hw.2.1, hw.2.2.trans_lt (by norm_num)⟩)
      rw [hφN _ hxN, (hfS i w hw).2, B.height_strip i _ h1, h2]
      exact h.re_eq i w ⟨hw.1, hbox hw.2⟩ j t hjt.symm
    rcases hNr x hxN with h1 | ⟨i, w, hw, hwx⟩
    · rcases h.exists_mem_of_mem_stripRim hν h1 with ⟨p, ⟨s, hs, hsx⟩ | ⟨t, ht, rfl⟩⟩ | ⟨j, hj, -⟩
      · exact hz p.1 _ (stripTurn_mem ⟨hs, by norm_num⟩) hsx
      · obtain ⟨-, ζ, h2, h3, h4⟩ := hfC p t ht
        show B.height (φ _) = 0
        rw [hφN _ hxN, h4, B.height_disc ζ h2, h3]
      · obtain ⟨p, hp⟩ := hends j
        exact absurd hp (hj p)
    · exact hz i w hw hwx
  · obtain ⟨j, t, h1, h2⟩ := hcov y hy
    have h3 := (hι.exists_pageCollar_eq_iff hπ).1 ⟨j, t, rfl⟩
    exact ⟨_, h3, (hφN _ (Or.inl h3)).trans h2⟩
  · have hp' : (⟨p.1, p.2⟩ : ℂ) ∈ box := hp
    obtain rfl : x = S i ⟨p.1, p.2⟩ :=
      hι.isEmbedding.injective (hx.trans (hS i ⟨p.1, p.2⟩ ⟨hp.1, hbox hp.2⟩).symm)
    exact (hφN _ (Or.inr (mem_iUnion.2 ⟨i, _, hp', rfl⟩))).trans (hfS i _ hp').2

end FurtherProofs.ContactClass
