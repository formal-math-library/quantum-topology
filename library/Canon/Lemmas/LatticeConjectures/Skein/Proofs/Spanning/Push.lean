/-
Pushing loose data into the trimmed core of a thickened graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Band
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Profiles
import Canon.Lemmas.Manifold.GermExtension

/-!
# Pushing into the trimmed core

At each vertex the points of loose data of the core that lie between two legs stay away from the
level `5 / 4`; pushing them down along the legs moves the data into the trimmed core.

## Main definitions

* `LatticeConjectures.Skein.vertexCoreBox`: the box of the core of a vertex with its boundary.

## Main results

* `LatticeConjectures.Skein.IsSpaceShape.exists_pushed`: the push.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function Filter RibbonGraphB
open RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- A point of the core of an edge in the chart of a vertex may be moved along the leg. -/
theorem ThickGraph.exists_bandMap_eq_shift (G : ThickGraph Γ) {e : E} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ bandCoreDom) {v : V} {p : ℝ × ℝ × ℝ} (hp : p ∈ vertexDom)
    (h : G.bandMap e q = G.vertexMap v p) :
    1 < p.2.1 ∧ p.1 ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) ∧ p.2.2 = q.2.2 ∧
      ∀ y ∈ Ioo (1 : ℝ) 2, ∃ q' ∈ bandCoreDom, G.bandMap e q' = G.vertexMap v (p.1, y, p.2.2) := by
  have hqd := bandCoreDom_subset hq
  rcases G.overlap e q hqd v p hp h with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
  · have hl := legPosition_mem Γ G.base (G.tail e)
    obtain ⟨hu0, hu1⟩ := hq.2.1
    have hmem : ((legPosition Γ G.base (G.tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2) : ℝ × ℝ × ℝ) ∈
        vertexDom :=
      ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith [hq.1.1], by linarith⟩,
        ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩⟩
    obtain rfl := (G.vertexMap_positive _).injOn hp hmem (h.symm.trans (G.bandMap_start e q hqd ht))
    refine ⟨by simp only; linarith [hq.1.1], ⟨by simp only; linarith [hl.1],
      by simp only; linarith [hl.2]⟩, rfl, fun y hy => ⟨((y - 1) / 4, q.2), ⟨⟨?_, ?_⟩, hq.2⟩, ?_⟩⟩
    · simp only; linarith [hy.1]
    · simp only; linarith [hy.2]
    · rw [G.bandMap_start e ((y - 1) / 4, q.2) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
        hqd.2⟩ (by linarith [hy.2])]
      congr 2
      exact Prod.ext (by ring) rfl
  · have hl := legPosition_mem Γ G.base (Γ.flip (G.tail e))
    obtain ⟨hu0, hu1⟩ := hq.2.1
    have hmem : ((legPosition Γ G.base (Γ.flip (G.tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2) :
        ℝ × ℝ × ℝ) ∈ vertexDom :=
      ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith [hq.1.2], by linarith⟩,
        ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩⟩
    obtain rfl := (G.vertexMap_positive _).injOn hp hmem (h.symm.trans (G.bandMap_end e q hqd ht))
    refine ⟨by simp only; linarith [hq.1.2], ⟨by simp only; linarith [hl.1],
      by simp only; linarith [hl.2]⟩, rfl,
      fun y hy => ⟨(1 - (y - 1) / 4, q.2), ⟨⟨?_, ?_⟩, hq.2⟩, ?_⟩⟩
    · simp only; linarith [hy.2]
    · simp only; linarith [hy.1]
    · rw [G.bandMap_end e (1 - (y - 1) / 4, q.2) ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩,
        hqd.2⟩ (by linarith [hy.2])]
      congr 2
      exact Prod.ext (by ring) rfl

/-- A point of data of the core in the chart of a vertex lies in the core of that vertex or on
the core of an edge. -/
theorem ThickGraph.mem_vertexCoreDom_or_band (G : ThickGraph Γ) {v : V} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ vertexDom) (h : G.vertexMap v p ∈ G.core) :
    p ∈ vertexCoreDom ∨ ∃ e, ∃ q ∈ bandCoreDom, G.bandMap e q = G.vertexMap v p := by
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨w, p', hp', he⟩ := h
    obtain rfl : w = v := by
      by_contra hne
      exact disjoint_left.1 (G.vertexMap_disjoint hne)
        (mem_image_of_mem _ (vertexCoreDom_subset hp')) (he ▸ mem_image_of_mem _ hp)
    exact Or.inl ((G.vertexMap_positive w).injOn (vertexCoreDom_subset hp') hp he ▸ hp')
  · exact Or.inr h

/-- The box of the core of a vertex with its boundary. -/
def vertexCoreBox : Set (ℝ × ℝ × ℝ) :=
  Icc (-(3 / 2)) (3 / 2) ×ˢ Icc (-(1 / 2)) (5 / 4) ×ˢ Icc (-(1 / 4)) (1 / 4)

/-- The box lies in the chart. -/
theorem vertexCoreBox_subset : vertexCoreBox ⊆ vertexDom :=
  prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
    (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num)))

/-- The box is compact. -/
theorem isCompact_vertexCoreBox : IsCompact vertexCoreBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The data between the legs of a vertex stay below a level less than `5 / 4`. -/
theorem exists_gapLevel (G : ThickGraph Γ) {S : Shape C} (hS : S.IsLoose)
    (hsub : shapePoints S ⊆ G.core) (v : V) :
    ∃ c ∈ Ico (9 / 8 : ℝ) (5 / 4), ∀ p ∈ vertexCoreBox, G.vertexMap v p ∈ shapePoints S →
      (∀ e, ∀ q ∈ bandCoreDom, G.bandMap e q ≠ G.vertexMap v p) → p.2.1 ≤ c := by
  set bands : Set (ℝ × ℝ × ℝ) := ⋃ e, G.bandMap e '' bandCoreDom with hbands
  have hbo : IsOpen bands := isOpen_iUnion fun e =>
    (G.bandMap_positive e).isOpen_image isOpen_bandDom isOpen_bandCoreDom bandCoreDom_subset
  have hgap : IsCompact (vertexCoreBox ∩ G.vertexMap v ⁻¹' (shapePoints S \ bands)) :=
    isCompact_vertexCoreBox.of_isClosed_subset
      (((G.vertexMap_positive v).contDiffOn.continuousOn.mono
        vertexCoreBox_subset).preimage_isClosed_of_isClosed isCompact_vertexCoreBox.isClosed
        (((isCompact_shapePoints hS).diff hbo).isClosed)) inter_subset_left
  have hout : ∀ p, G.vertexMap v p ∈ bands → ∃ e, ∃ q ∈ bandCoreDom,
      G.bandMap e q = G.vertexMap v p := fun p hp => by
    simpa only [hbands, mem_iUnion, mem_image] using hp
  suffices ∃ c ∈ Ico (9 / 8 : ℝ) (5 / 4),
      ∀ p ∈ vertexCoreBox ∩ G.vertexMap v ⁻¹' (shapePoints S \ bands), p.2.1 ≤ c by
    obtain ⟨c, hc, h⟩ := this
    exact ⟨c, hc, fun p hp hx hne => h p ⟨hp, hx, fun hb => by
      obtain ⟨e, q, hq, he⟩ := hout p hb
      exact hne e q hq he⟩⟩
  rcases (vertexCoreBox ∩ G.vertexMap v ⁻¹' (shapePoints S \ bands)).eq_empty_or_nonempty
    with h | h
  · exact ⟨9 / 8, ⟨le_rfl, by norm_num⟩, fun p hp => absurd hp (h ▸ notMem_empty p)⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hgap.exists_isMaxOn h continuous_snd.fst.continuousOn
  refine ⟨max (9 / 8) p₀.2.1, ⟨le_max_left _ _, max_lt (by norm_num) ?_⟩,
    fun p hp => (hmax hp).trans (le_max_right _ _)⟩
  obtain hcore | ⟨e, q, hq, he⟩ :=
    G.mem_vertexCoreDom_or_band (vertexCoreBox_subset hp₀.1) (hsub hp₀.2.1)
  · exact hcore.2.1.2
  · exact absurd (show G.vertexMap v p₀ ∈ bands from mem_iUnion.2 ⟨e, q, hq, he⟩) hp₀.2.2

/-- A profile that pushes the heights up to `c` below `17 / 16` and keeps those outside the
window from `1` to the middle of `c` and `5 / 4`. -/
theorem exists_pushProfile {c : ℝ} (hc : c ∈ Ico (9 / 8 : ℝ) (5 / 4)) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry φ) ∧ (∀ t, φ 0 t = t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, StrictMono (φ s) ∧ ∀ t, 0 < deriv (φ s) t) ∧
      (∀ s t, t ∉ Ioo 1 ((c + 5 / 4) / 2) → φ s t = t) ∧
      (∀ y ≤ c, φ 1 y < 17 / 16) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (1 : ℝ) ((c + 5 / 4) / 2),
        φ s y ∈ Icc (1 : ℝ) ((c + 5 / 4) / 2) := by
  obtain ⟨φ, hφ, hφ0, hφm, hφout, hφ1⟩ := exists_profile (l := 1) (l' := 41 / 40) (r' := c)
    (r := (c + 5 / 4) / 2) (by norm_num) (by linarith [hc.2]) (contDiff_const (c := (33 / 32 : ℝ)))
    monotone_const (fun t ht => by linarith [ht.2]) (fun t ht => by linarith [ht.1, hc.1])
    (κ := 1 / 100) ⟨by norm_num, by norm_num⟩
  have hlow : ∀ y ≤ c, φ 1 y < 17 / 16 := by
    intro y hy
    have hle := (hφm 1 (right_mem_Icc.2 zero_le_one)).1.monotone
      (show y ≤ max y (41 / 40) from le_max_left _ _)
    rw [hφ1 _ ⟨le_max_right _ _, max_le hy (by linarith [hc.1])⟩] at hle
    have : max y (41 / 40) ≤ 5 / 4 := max_le (by linarith [hc.2]) (by norm_num)
    linarith
  have hrange : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (1 : ℝ) ((c + 5 / 4) / 2),
      φ s y ∈ Icc (1 : ℝ) ((c + 5 / 4) / 2) := fun s hs y hy => by
    refine ⟨?_, ?_⟩
    · rw [← hφout s 1 (fun h => lt_irrefl _ h.1)]
      exact (hφm s hs).1.monotone hy.1
    · rw [← hφout s ((c + 5 / 4) / 2) (fun h => lt_irrefl _ h.2)]
      exact (hφm s hs).1.monotone hy.2
  exact ⟨φ, hφ, hφ0, hφm, hφout, hlow, hrange⟩

/-- A change of the height with positive derivative has bijective differential. -/
theorem bijective_fderiv_moveHeight {φ : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p.2.1)
    (h : 0 < deriv φ p.2.1) :
    Function.Bijective (fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, φ q.2.1, q.2.2)) p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1, φ q.2.1, q.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((deriv φ p.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
    refine hasFDerivAt_fst.prodMk (HasFDerivAt.prodMk ?_ (hasFDerivAt_snd.comp p hasFDerivAt_snd))
    exact hφ.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  rw [hd.fderiv]
  refine bijective_iff_has_inverse.2 ⟨fun w => (w.1, w.2.1 / deriv φ p.2.1, w.2.2),
    fun w => ?_, fun w => ?_⟩
  · simp [h.ne']
  · simp [h.ne', mul_div_cancel₀]

/-- A point of the pushed box goes into the trimmed core, if it lies on the core of an edge or
at most at the level `c` of the gaps. -/
theorem ThickGraph.pushed_mem_trimmedCore (G : ThickGraph Γ) {v : V} {c : ℝ}
    (hc : c ∈ Ico (9 / 8 : ℝ) (5 / 4)) {φ : ℝ → ℝ} (hm : StrictMono φ)
    (hout : ∀ t, t ∉ Ioo 1 ((c + 5 / 4) / 2) → φ t = t) (hlow : ∀ y ≤ c, φ y < 17 / 16)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ Ioo (-(3 / 2)) (3 / 2) ×ˢ Ioo (15 / 16) ((c + 15 / 4) / 4) ×ˢ
      Ioo (-(1 / 4) : ℝ) (1 / 4))
    (hgc : (∀ e, ∀ q ∈ bandCoreDom, G.bandMap e q ≠ G.vertexMap v p) → p.2.1 ≤ c) :
    G.vertexMap v (p.1, φ p.2.1, p.2.2) ∈ G.trimmedCore := by
  obtain ⟨hpx, ⟨hy0, hy1⟩, hpz⟩ := hp
  by_cases hb : ∃ e, ∃ q ∈ bandCoreDom, G.bandMap e q = G.vertexMap v p
  · obtain ⟨e, q, hq, he⟩ := hb
    have hpd : p ∈ vertexDom :=
      ⟨⟨by linarith [hpx.1], by linarith [hpx.2]⟩, ⟨by linarith, by linarith [hc.2]⟩,
        ⟨by linarith [hpz.1], by linarith [hpz.2]⟩⟩
    obtain ⟨h1, -, -, hshift⟩ := G.exists_bandMap_eq_shift hq hpd he
    have hy : p.2.1 ≤ 5 / 4 := by linarith [hc.2]
    have hlt : φ 1 < φ p.2.1 := hm h1
    have hle : φ p.2.1 ≤ φ (5 / 4) := hm.monotone hy
    rw [hout 1 fun h => lt_irrefl _ h.1] at hlt
    rw [hout (5 / 4) fun h => by linarith [h.2, hc.2]] at hle
    obtain ⟨q', hq', he'⟩ := hshift (φ p.2.1) ⟨hlt, by linarith⟩
    exact he' ▸ G.bandMap_mem_trimmedCore hq'
  · have hyc : p.2.1 ≤ c := hgc fun e q hq he => hb ⟨e, q, hq, he⟩
    refine Or.inl (mem_iUnion.2 ⟨v, (p.1, φ p.2.1, p.2.2),
      ⟨⟨hpx, ⟨?_, ?_⟩, hpz⟩, hlow _ hyc⟩, rfl⟩)
    · change -(1 / 2) < φ p.2.1
      rcases le_or_gt p.2.1 1 with h1 | h1
      · rw [hout _ fun h => absurd h.1 (not_lt.2 h1)]
        linarith
      · have := hm h1
        rw [hout 1 fun h => lt_irrefl _ h.1] at this
        linarith
    · change φ p.2.1 < 5 / 4
      linarith [hlow _ hyc]

/-- **The push at one vertex**: a family supported in its chart after which the points of the
data there lie in the trimmed core. -/
theorem exists_vertexPush (G : ThickGraph Γ) {S : Shape C} (hS : S.IsLoose)
    (hsub : shapePoints S ⊆ G.core) (v : V) :
    ∃ R, Manifold.IsSupportedFamily (G.vertexMap v '' vertexCoreDom) R ∧
      ∀ x ∈ shapePoints S, x ∈ G.vertexMap v '' vertexDom → R 1 x ∈ G.trimmedCore := by
  set B : Set (ℝ × ℝ × ℝ) := vertexCoreBox with hB
  have hBd : B ⊆ vertexDom := vertexCoreBox_subset
  have hBc : IsCompact B := isCompact_vertexCoreBox
  have hV := G.vertexMap_positive v
  have hcont : ContinuousOn (G.vertexMap v) B := hV.contDiffOn.continuousOn.mono hBd
  have hcase : ∀ p ∈ vertexDom, G.vertexMap v p ∈ shapePoints S →
      p ∈ vertexCoreDom ∨ ∃ e, ∃ q ∈ bandCoreDom, G.bandMap e q = G.vertexMap v p :=
    fun p hp hx => G.mem_vertexCoreDom_or_band hp (hsub hx)
  obtain ⟨c, hc, hgc⟩ := exists_gapLevel G hS hsub v
  obtain ⟨φ, hφ, hφ0, hφm, hφout, hlow, hrange⟩ := exists_pushProfile hc
  set O : Set (ℝ × ℝ × ℝ) := Ioo (-(3 / 2)) (3 / 2) ×ˢ Ioo (15 / 16) ((c + 15 / 4) / 4) ×ˢ
    Ioo (-(1 / 4)) (1 / 4) with hO
  have hOo : IsOpen O := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hOc : O ⊆ vertexCoreDom :=
    prod_mono Subset.rfl (prod_mono (Ioo_subset_Ioo (by norm_num) (by linarith [hc.2])) Subset.rfl)
  set K : Set (ℝ × ℝ × ℝ) := (B ∩ G.vertexMap v ⁻¹' shapePoints S) ∩
    {p | p.2.1 ∈ Icc (15 / 16) ((c + 15 / 4) / 4)} with hK
  have hKc : IsCompact K :=
    (hBc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hBc.isClosed
      (isCompact_shapePoints hS).isClosed) inter_subset_left).inter_right
      (isClosed_Icc.preimage continuous_snd.fst)
  set f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p => (p.1, φ s p.2.1, p.2.2) with hf
  have hfc : ContDiff ℝ ∞ (uncurry f) :=
    (contDiff_snd.fst).prodMk ((hφ.comp (contDiff_fst.prodMk contDiff_snd.snd.fst)).prodMk
      contDiff_snd.snd.snd)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (O := O) (V := {p | p.2.1 < 1} ∪ {p | (c + 5 / 4) / 2 < p.2.1}) hKc isOpen_univ
    (subset_univ _) (f := f) hfc.contDiffOn (fun p _ => by simp [hf, hφ0]) hOo
    ((isOpen_lt continuous_snd.fst continuous_const).union
      (isOpen_lt continuous_const continuous_snd.fst))
    (fun s p hp => by
      have : φ s p.2.1 = p.2.1 := hφout s _ fun h =>
        hp.1.elim (fun h' => (lt_asymm h.1 h').elim) fun h' => (lt_asymm h.2 h').elim
      simp [hf, this])
    (fun s hs p _ p' _ e => by
      simp only [hf, Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext ((hφm s hs).1.injective e.2.1) e.2.2))
    (fun s hs p _ => bijective_fderiv_moveHeight
      ((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2.1)
      ((hφm s hs).2 p.2.1))
    (fun s hs p hp => by
      by_cases hy : p.2.1 ∈ Icc (1 : ℝ) ((c + 5 / 4) / 2)
      · left
        have hp5 : p.2.1 < 5 / 4 := by linarith [hy.2, hc.2]
        have hxz : p.1 ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) ∧ p.2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
          rcases hcase p (hBd hp.1.1) hp.1.2 with h | ⟨e, q, hq, he⟩
          · exact ⟨h.1, h.2.2⟩
          · obtain ⟨-, hx, hz, -⟩ := G.exists_bandMap_eq_shift hq (hBd hp.1.1) he
            exact ⟨hx, hz ▸ hq.2.2⟩
        obtain ⟨h1, h2⟩ := hrange s hs _ hy
        exact ⟨hxz.1, ⟨show (15 / 16 : ℝ) < φ s p.2.1 by linarith,
          show φ s p.2.1 < (c + 15 / 4) / 4 by linarith [hc.2]⟩, hxz.2⟩
      · right
        rcases not_and_or.1 hy with h | h
        exacts [Or.inl (not_le.1 h), Or.inr (not_le.1 h)])
  obtain ⟨R, hR, hRf⟩ := hΘ.exists_conj hOo
    (hV.contDiffOn.mono (hOc.trans vertexCoreDom_subset))
    (hV.injOn.mono (hOc.trans vertexCoreDom_subset))
    (fun p hp => bijective_fderiv_of_det3_pos (hV.det_pos p (vertexCoreDom_subset (hOc hp))))
  refine ⟨R, hR.mono (image_mono hOc), ?_⟩
  rintro x hx ⟨p, hp, rfl⟩
  by_cases hpO : p ∈ O
  · rw [hRf 1 p hpO]
    have hpB : p ∈ B := by
      obtain ⟨hpx, ⟨hy0, hy1⟩, hpz⟩ := hpO
      exact ⟨Ioo_subset_Icc_self hpx, ⟨by linarith, by linarith [hc.2]⟩, Ioo_subset_Icc_self hpz⟩
    have hpK : p ∈ K := ⟨⟨hpB, hx⟩, Ioo_subset_Icc_self hpO.2.1⟩
    rw [hev.self_of_nhdsSet p hpK 1, hτ1]
    exact G.pushed_mem_trimmedCore hc (hφm 1 (right_mem_Icc.2 zero_le_one)).1 (hφout 1) hlow hpO
      (hgc p hpB hx)
  · rw [hR.eq_of_notMem 1 fun ⟨p', hp', he⟩ =>
      hpO (hV.injOn (vertexCoreDom_subset (hOc hp')) hp he ▸ hp')]
    rcases hcase p hp hx with h | ⟨e, q, hq, he⟩
    · by_cases hb : ∃ e, ∃ q ∈ bandCoreDom, G.bandMap e q = G.vertexMap v p
      · obtain ⟨e, q, hq, he⟩ := hb
        exact he ▸ G.bandMap_mem_trimmedCore hq
      refine Or.inl (mem_iUnion.2 ⟨v, p, ⟨h, show p.2.1 < 17 / 16 from ?_⟩, rfl⟩)
      by_contra hy
      have hyc := hgc p ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1,
        Ioo_subset_Icc_self h.2.2⟩ hx fun e q hq he => hb ⟨e, q, hq, he⟩
      exact hpO ⟨h.1, ⟨by linarith, by linarith [hc.2]⟩, h.2.2⟩
    · exact he ▸ G.bandMap_mem_trimmedCore hq

variable {G : ThickGraph Γ}
  {T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)}
  {S : Shape C}

/-- **The push into the trimmed core.** -/
theorem IsSpaceShape.exists_pushed (h : IsSpaceShape G.core T S) :
    ∃ T' S', IsLooseIsotopic G.core T T' ∧ IsSpaceShape G.trimmedCore T' S' := by
  classical
  have : Finite V := Finite.of_surjective _ Γ.vert_surjective
  have := Fintype.ofFinite V
  suffices key : ∀ s : Finset V, ∃ T' S', IsLooseIsotopic G.core T T' ∧
      IsSpaceShape G.core T' S' ∧
      ∀ v ∈ s, ∀ x ∈ shapePoints S', x ∈ G.vertexMap v '' vertexDom → x ∈ G.trimmedCore by
    obtain ⟨T', S', hT, hS', hv⟩ := key Finset.univ
    refine ⟨T', S', hT, hS'.isLoose, fun x hx => ?_, hS'.figure_eq⟩
    rcases hS'.subset hx with h | h
    · obtain ⟨v, hxv⟩ := mem_iUnion.1 h
      exact hv v (Finset.mem_univ v) x hx (image_mono vertexCoreDom_subset hxv)
    · exact Or.inr h
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨T, S, .refl _, h, by simp⟩
  | insert a s ha ih =>
    obtain ⟨T₁, S₁, hT₁, hS₁, hdone⟩ := ih
    obtain ⟨R, hR, hRa⟩ := exists_vertexPush G hS₁.isLoose hS₁.subset a
    obtain ⟨T₂, hT₂, hS₂⟩ := hS₁.exists_movedFamily hR
      ((subset_iUnion (fun v => G.vertexMap v '' vertexCoreDom) a).trans subset_union_left)
    refine ⟨T₂, _, hT₁.trans _ _ _ hT₂, hS₂, fun v hv x hx hxv => ?_⟩
    rw [shapePoints_move] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hya : y ∈ G.vertexMap a '' vertexDom
    · exact hRa y hy hya
    · have hfix : R 1 y = y :=
        hR.eq_of_notMem 1 fun hm => hya (image_mono vertexCoreDom_subset hm)
      rw [hfix] at hxv ⊢
      rcases Finset.mem_insert.1 hv with rfl | hv
      exacts [absurd hxv hya, hdone v hv y hy hxv]

end LatticeConjectures.Skein
