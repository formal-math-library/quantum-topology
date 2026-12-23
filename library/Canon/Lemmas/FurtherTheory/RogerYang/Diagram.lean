/-
Generalized framed links with vertical framing over curves of the surface.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.HeightArcs
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Links over curves of a surface

Immersed closed curves and arcs of a surface, the arcs from puncture to puncture, carry links with
vertical framing: one for each choice of heights that keep the strands apart over every double
point.  Two choices with the same order over each double point give isotopic links.

## Main definitions and results

* `FurtherTheory.RogerYang.IsShadow V K`: the curves.
* `FurtherTheory.RogerYang.IsLift K H r`: heights `H` for bands of half-width `r`.
* `FurtherTheory.RogerYang.IsLift.link`: the link.
* `FurtherTheory.RogerYang.IsLift.mk_eq_of_order`: its class depends on the orders alone.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel Skein.RogerYang Skein.RogerYang.Poisson

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} {H H' : Fin n ⊕ Fin m → ℝ → ℝ}
  {r r' : ℝ}

/-- Smooth immersed curves of the surface: closed ones of period `1` that miss the punctures, and
arcs over `[0, 1]` that meet the punctures exactly at their ends. -/
structure IsShadow (V : Set Sbar) (K : Fin n ⊕ Fin m → ℝ → Sbar) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (K (.inl i))
  periodic : ∀ i, Function.Periodic (K (.inl i)) 1
  mfderiv_ne : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (K (.inl i)) t ≠ 0
  notMem : ∀ i t, K (.inl i) t ∉ V
  arcs : IsArcSystem V fun j => K (.inr j)

/-- Heights over curves for which the vertical bands of half-width `r` do not meet. -/
structure IsLift (K : Fin n ⊕ Fin m → ℝ → Sbar) (H : Fin n ⊕ Fin m → ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  contDiff : ∀ i, ContDiff ℝ ∞ (H (.inl i))
  periodic : ∀ i, Function.Periodic (H (.inl i)) 1
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (H (.inr j)) (Icc 0 1)
  separated : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
    K κ t = K κ' t' → ¬SameParam κ κ' t t' → 2 * r < |H κ t - H κ' t'|

/-- The annuli over the closed curves. -/
def loopBands (K : Fin n ⊕ Fin m → ℝ → Sbar) (H : Fin n ⊕ Fin m → ℝ → ℝ) (r : ℝ) (i : Fin n) :
    ℝ × ℝ → Sbar × ℝ :=
  verticalBand (K (.inl i)) (H (.inl i)) r

/-- The rectangles over the arcs. -/
def arcBands (K : Fin n ⊕ Fin m → ℝ → Sbar) (H : Fin n ⊕ Fin m → ℝ → ℝ) (r : ℝ) (j : Fin m) :
    ℝ × ℝ → Sbar × ℝ :=
  verticalBand (K (.inr j)) (H (.inr j)) r

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- Heights over arcs, as heights of bands. -/
theorem IsLift.isHeights (h : IsLift K H r) :
    IsHeights (fun j => K (.inr j)) fun j q => H (.inr j) q.1 + r * q.2 := by
  have hc : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => H (.inr j) q.1 + r * q.2) bandRect := fun j =>
    ((h.contDiffOn j).comp contDiff_fst.contDiffOn fun q hq => hq.1).add
      (contDiff_const.mul contDiff_snd).contDiffOn
  refine ⟨hc, fun j q hq => ?_, fun j j' t ht t' ht' e hne => ?_⟩
  · have h1 : HasDerivWithinAt (fun s => H (.inr j) q.1 + r * s)
        (fderivWithin ℝ (fun q : ℝ × ℝ => H (.inr j) q.1 + r * q.2) bandRect (q.1, q.2) (0, 1))
        (Icc (-1) 1) q.2 :=
      ((hc j).differentiableOn (by simp) (q.1, q.2) hq).hasFDerivWithinAt.comp_hasDerivWithinAt q.2
        ((hasDerivWithinAt_const q.2 _ q.1).prodMk (hasDerivWithinAt_id q.2 _))
        fun _ hx => ⟨hq.1, hx⟩
    have h2 : HasDerivWithinAt (fun s => H (.inr j) q.1 + r * s) r (Icc (-1) 1) q.2 := by
      simpa using (((hasDerivAt_id q.2).const_mul r).const_add (H (.inr j) q.1)).hasDerivWithinAt
    have h3 := (uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) q.2 hq.2).eq_deriv _ h1 h2
    exact lt_of_lt_of_eq h.pos h3.symm
  · have := h.separated (.inr j) (.inr j') t ht t' ht' e fun hs => hne (by
      obtain ⟨h1, h2 | ⟨h2, -⟩⟩ := hs
      · exact Prod.ext (Sum.inr_injective h1) h2
      · simp at h2)
    rcases lt_abs.1 this with h1 | h1
    · exact .inr (by linarith)
    · exact .inl (by linarith)

/-- **Vertical bands over curves form a link.** -/
theorem IsLift.isLinkParam [IsManifold (𝓡 2) ∞ Sbar] (hK : IsShadow V K) (h : IsLift K H r) :
    IsLinkParam V (loopBands K H r) (arcBands K H r) := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩ := h.isHeights.isLinkParam hK.arcs
  refine ⟨isBandFamily_verticalBand (r := fun _ => r) (fun _ => h.pos) hK.contMDiff h.contDiff
    hK.periodic h.periodic hK.mfderiv_ne (fun i j t t' e => ?_)
    fun i t => BoundarylessManifold.isInteriorPoint, ?_, h3, h4, h5, h6, h7, h8, ?_⟩
  · by_cases hs : SameParam (n := n) (m := m) (.inl i) (.inl j) t t'
    · obtain ⟨h1, rfl | ⟨-, z, hz⟩⟩ := hs
      · exact .inl ⟨Sum.inl_injective h1, 0, by simp⟩
      · exact .inl ⟨Sum.inl_injective h1, z, hz⟩
    · refine .inr ?_
      have := h.separated (.inl i) (.inl j) t trivial t' trivial e hs
      linarith
  · rintro _ ⟨i, t, s, -, rfl⟩
    exact hK.notMem i t
  · refine disjoint_left.2 ?_
    rintro _ ⟨i, t, s, hs, rfl⟩ hmem
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hmem
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [arcBands, loopBands, verticalBand] at e1 e2
    have := h.separated (.inl i) (.inr j) t trivial q.1 hq.1 e1.symm fun hs => by
      simp [SameParam] at hs
    have h9 := h.pos
    rw [abs_le] at hs
    rcases lt_abs.1 this with h1 | h1 <;> nlinarith [hq.2.1, hq.2.2, hs.1, hs.2]

/-- The link with vertical framing over the curves `K` at the heights `H`. -/
def IsLift.link [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (h : IsLift K H r) (hK : IsShadow V K) :
    Link V :=
  ⟨bandSystemSet (loopBands K H r) (arcBands K H r), n, m, _, _, h.isLinkParam hK, rfl⟩

/-- The points of the link. -/
theorem IsLift.mem_link [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (h : IsLift K H r)
    (hK : IsShadow V K) {p : Sbar × ℝ} :
    p ∈ (h.link hK).1 ↔ ∃ κ, ∃ t ∈ coreDom (n := n) (m := m) κ, ∃ y ∈ Icc (-1 : ℝ) 1,
      p = (K κ t, H κ t + r * y) := by
  constructor
  · rintro (⟨i, t, y, hy, rfl⟩ | hp)
    · exact ⟨.inl i, t, trivial, y, abs_le.1 hy, rfl⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact ⟨.inr j, q.1, hq.1, q.2, hq.2, rfl⟩
  · rintro ⟨i | j, t, ht, y, hy, rfl⟩
    · exact .inl ⟨i, t, y, abs_le.2 hy, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨j, (t, y), ⟨ht, hy⟩, rfl⟩)

/-- **Heights of one order give isotopic links.** -/
theorem IsLift.mk_eq_of_order [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hK : IsShadow V K)
    (h : IsLift K H r) (h' : IsLift K H' r')
    (hord : ∀ κ κ', ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ t' ∈ coreDom (n := n) (m := m) κ',
      K κ t = K κ' t' → ¬SameParam κ κ' t t' → H κ t < H κ' t' → H' κ t < H' κ' t') :
    LinkClass.mk (h.link hK) = LinkClass.mk (h'.link hK) := by
  let A : ℝ → Fin n ⊕ Fin m → ℝ → ℝ := fun u κ t => (1 - u) * H κ t + u * H' κ t
  let ρ : ℝ → ℝ := fun u => (1 - u) * r + u * r'
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := by
    intro u hu a b ha hb
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using ha
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) ha.le, mul_pos h0 hb]
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, IsLift K (A u) (ρ u) := fun u hu => by
    refine ⟨hpos u hu h.pos h'.pos, fun i => (contDiff_const.mul (h.contDiff i)).add
      (contDiff_const.mul (h'.contDiff i)), fun i t => ?_, fun j => ((h.contDiffOn j).const_smul
      (1 - u)).add ((h'.contDiffOn j).const_smul u), fun κ κ' t ht t' ht' e hne => ?_⟩
    · simp only [A, h.periodic i t, h'.periodic i t]
    · have h1 := h.separated κ κ' t ht t' ht' e hne
      have h2 := h'.separated κ κ' t ht t' ht' e hne
      have h3 := h.pos
      have h4 := h'.pos
      rcases lt_abs.1 h1 with h1 | h1
      · have h5 := hord κ' κ t' ht' t ht e.symm (fun hs => hne hs.symm) (by linarith)
        rw [abs_of_pos (by linarith)] at h2
        have := hpos u hu (sub_pos.2 h1) (sub_pos.2 h2)
        exact lt_abs.2 (.inl (by simp only [A, ρ]; linarith))
      · have h5 := hord κ κ' t ht t' ht' e hne (by linarith)
        rw [abs_of_neg (by linarith)] at h2
        have := hpos u hu (sub_pos.2 h1) (sub_pos.2 h2)
        exact lt_abs.2 (.inr (by simp only [A, ρ]; linarith))
  refine Quot.sound ⟨n, m, fun u => loopBands K (A u) (ρ u), fun u => arcBands K (A u) (ρ u),
    ⟨fun i => ?_, fun j => ?_⟩, fun u hu => (hA u hu).isLinkParam hK, by simp [A, ρ, IsLift.link],
    by simp [A, ρ, IsLift.link]⟩
  · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => K (.inl i) q.2)
      ((hK.contMDiff i).comp (contMDiff_iff_contDiff.2 contDiff_snd))
      (h := fun q : ℝ × ℝ => A q.1 (.inl i) q.2)
      (((contDiff_const.sub contDiff_fst).mul ((h.contDiff i).comp contDiff_snd)).add
        (contDiff_fst.mul ((h'.contDiff i).comp contDiff_snd)))
      (r := ρ) (by fun_prop)
  · have h1 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g (Icc 0 1) →
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => g p.2.1) (univ ×ˢ bandRect) := fun hg =>
      hg.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.2.1
    refine ((hK.arcs.contMDiffOn j).comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
      fun p hp => hp.2.1).prodMk (ContDiffOn.contMDiffOn ?_)
    exact (((contDiff_const.sub contDiff_fst).contDiffOn.mul (h1 (h.contDiffOn j))).add
      (contDiff_fst.contDiffOn.mul (h1 (h'.contDiffOn j)))).add
        (ContDiff.contDiffOn (by fun_prop))

end FurtherTheory.RogerYang
