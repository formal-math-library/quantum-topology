/-
The turns of a sheet whose boundary is made of copies of the upper part of the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedRim

/-!
# The turns of copies of `R₊`

A map that is minus one times the exponential of copies of `R₊` turns `n` times along each fibre of
the band about the sutures, always upwards.  So the edge is joined along the fibres to its parts off
the band, where the turns are constant, without rising and without falling.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_turns_of_copies`
-/

noncomputable section

open Set Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff Real unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P Q : Piece N} {e : N × ℝ → N} {o u : N → ℝ} {a b : ℝ → ℝ} {δ : ℝ} {n : ℕ}

/-- Along the fibres of the band the turns rise. -/
private theorem monotoneOn_fibre (hδ : 0 ≤ δ) (he : Q.IsBandChart δ e) (ho : Q.IsSideChoice δ o)
    (ha : IsProfile δ n a) (hb : IsProfile δ n b)
    (hue : ∀ x ∈ Q.edge, u x = (1 - o x) * a (Q.sign x) + o x * b (Q.sign x + δ)) {x : N}
    (hx : x ∈ Q.sutures) : MonotoneOn (fun r => u (e (x, r))) (Icc (-δ) δ) := by
  intro r hr s hs hrs
  have h : ∀ r ∈ Icc (-δ) δ, u (e (x, r)) = (1 - o x) * a r + o x * b (r + δ) := fun r hr => by
    rw [hue _ (he.bijOn.mapsTo ⟨hx, hr⟩).1, he.sign x hx r hr,
      sideChoice_apply_band hδ he ho hx (mem_connectedComponentIn hx) hr]
  have h0 := ho.mem_Icc x
  simp only [h r hr, h s hs]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha.monotone hrs) (by linarith [h0.2]))
    (mul_le_mul_of_nonneg_left (hb.monotone (by linarith)) h0.1)

/-- Two points of a fibre of the band are joined in the part of it between them. -/
private theorem joinedIn_fibre (he : Q.IsBandChart δ e) {x : N} (hx : x ∈ Q.sutures) {r s : ℝ}
    (hr : r ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ) :
    JoinedIn ((fun v => e (x, v)) '' uIcc r s) (e (x, r)) (e (x, s)) := by
  have hmem : ∀ v ∈ I, r + v * (s - r) ∈ uIcc r s := fun v hv => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - v, v, by linarith [hv.2], hv.1, by ring, by simp only [smul_eq_mul]; ring⟩
  refine JoinedIn.ofLine (f := fun v => e (x, r + v * (s - r))) ?_ (by simp) (by simp) ?_
  · exact he.continuousOn.comp (by fun_prop) fun v hv => ⟨hx, uIcc_subset_Icc hr hs (hmem v hv)⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hmem v hv, rfl⟩

variable [T2Space N] [SigmaCompactSpace N]

/-- **The turns of copies of `R₊`.**  They are continuous and constant on the parts of the edge off
the band, which are reached along `R₋` without rising and along `R₊` without falling. -/
theorem exists_turns_of_copies (hPQ : P.HasSameSets Q) (hδ : 0 < δ) (he : Q.IsBandChart δ e)
    (ho : Q.IsSideChoice δ o) (ha : IsProfile δ n a) (hb : IsProfile δ n b)
    (hu : ContinuousOn u P.side)
    (hue : ∀ x ∈ P.edge, u x = (1 - o x) * a (Q.sign x) + o x * b (Q.sign x + δ)) :
    ∃ t : N → ℝ, Continuous t ∧ (∀ x ∈ P.side, t x = u x + 1 / 2) ∧
      (∀ x ∈ outerPart Q δ false, t x = 1 / 2) ∧ (∀ x ∈ outerPart Q δ true, t x = n + 1 / 2) ∧
      (∀ y ∈ P.edge, P.sign y < 0 → ∃ w ∈ outerPart Q δ false,
        JoinedIn {z | z ∈ P.edge ∧ P.sign z < 0 ∧ t z ≤ t y} y w) ∧
      ∀ y ∈ P.edge, 0 < P.sign y → ∃ w ∈ outerPart Q δ true,
        JoinedIn {z | z ∈ P.edge ∧ 0 < P.sign z ∧ t y ≤ t z} y w := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq P.isCompactSide.isCompact.isClosed
    (⟨P.side.domRestrict u, hu.domRestrict⟩ : C(P.side, ℝ))
  have hgu : ∀ x ∈ P.side, g x = u x := fun x hx => DFunLike.congr_fun hg ⟨x, hx⟩
  have hedge : Q.edge = P.edge := hPQ.edge_eq
  have hes : Q.edge ⊆ P.side := fun x hx => (hedge ▸ hx : x ∈ P.edge).ge
  have hmono : ∀ x ∈ Q.sutures, MonotoneOn (fun r => u (e (x, r))) (Icc (-δ) δ) := fun x hx =>
    monotoneOn_fibre hδ.le he ho ha hb (hedge ▸ hue) hx
  -- the constants
  have h0 : ∀ x ∈ outerPart Q δ false, u x = 0 := fun x hx => by
    have h1 : δ ≤ -Q.sign x := by simpa [Piece.sideSign] using hx.2
    rw [hue x (hedge ▸ hx.1), ha.eq_zero _ (by linarith), hb.eq_zero _ (by linarith), mul_zero,
      mul_zero, add_zero]
  have hn : ∀ x ∈ outerPart Q δ true, u x = n := fun x hx => by
    have h1 : δ ≤ Q.sign x := by simpa [Piece.sideSign] using hx.2
    rw [hue x (hedge ▸ hx.1), ha.eq_natCast _ h1, hb.eq_natCast _ (by linarith)]
    ring
  have hneg : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hpos : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hem : ∀ x ∈ Q.sutures, e (x, -δ) ∈ outerPart Q δ false := fun x hx =>
    ⟨(he.bijOn.mapsTo ⟨hx, hneg⟩).1, by simp [Piece.sideSign, he.sign x hx _ hneg]⟩
  have hep : ∀ x ∈ Q.sutures, e (x, δ) ∈ outerPart Q δ true := fun x hx =>
    ⟨(he.bijOn.mapsTo ⟨hx, hpos⟩).1, by simp [Piece.sideSign, he.sign x hx _ hpos]⟩
  have hfib : ∀ x ∈ Q.sutures, ∀ r ∈ Icc (-δ) δ, e (x, r) ∈ P.side := fun x hx r hr =>
    hes (he.bijOn.mapsTo ⟨hx, hr⟩).1
  refine ⟨fun x => g x + 1 / 2, by fun_prop, fun x hx => by simp only [hgu x hx], fun x hx => ?_,
    fun x hx => ?_, fun y hy hys => ?_, fun y hy hys => ?_⟩
  · simp only [hgu x (hes hx.1), h0 x hx, zero_add]
  · simp only [hgu x (hes hx.1), hn x hx]
  · have hyQ : Q.sign y < 0 := (hPQ.sign_neg_iff hy).2 hys
    rcases le_or_gt (Q.sign y) (-δ) with h | h
    · exact ⟨y, ⟨hedge ▸ hy, by simpa [Piece.sideSign] using (le_neg.1 h : δ ≤ -Q.sign y)⟩,
        JoinedIn.refl ⟨hy, hys, le_rfl⟩⟩
    obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := he.bijOn.surjOn
      (show y ∈ {x | x ∈ Q.edge ∧ |Q.sign x| ≤ δ} from ⟨hedge ▸ hy, abs_le.2 ⟨h.le, by linarith⟩⟩)
    refine ⟨_, hem x hx, (joinedIn_fibre he hx hr hneg).mono ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [uIcc_of_ge hr.1] at hs
    have hs' : s ∈ Icc (-δ) δ := ⟨hs.1, hs.2.trans hr.2⟩
    have hse : e (x, s) ∈ P.edge := hedge ▸ (he.bijOn.mapsTo (mk_mem_prod hx hs')).1
    rw [he.sign x hx r hr] at hyQ
    refine ⟨hse, (hPQ.sign_neg_iff hse).1 ?_, ?_⟩
    · rw [he.sign x hx s hs']
      exact hs.2.trans_lt hyQ
    simp only [hgu _ (hfib x hx s hs'), hgu _ (hfib x hx r hr)]
    linarith [hmono x hx hs' hr hs.2]
  · have hyQ : 0 < Q.sign y := (hPQ.sign_pos_iff hy).2 hys
    rcases le_or_gt δ (Q.sign y) with h | h
    · exact ⟨y, ⟨hedge ▸ hy, by simpa [Piece.sideSign] using h⟩, JoinedIn.refl ⟨hy, hys, le_rfl⟩⟩
    obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := he.bijOn.surjOn
      (show y ∈ {x | x ∈ Q.edge ∧ |Q.sign x| ≤ δ} from ⟨hedge ▸ hy, abs_le.2 ⟨by linarith, h.le⟩⟩)
    refine ⟨_, hep x hx, (joinedIn_fibre he hx hr hpos).mono ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [uIcc_of_le hr.2] at hs
    have hs' : s ∈ Icc (-δ) δ := ⟨hr.1.trans hs.1, hs.2⟩
    have hse : e (x, s) ∈ P.edge := hedge ▸ (he.bijOn.mapsTo (mk_mem_prod hx hs')).1
    rw [he.sign x hx r hr] at hyQ
    refine ⟨hse, (hPQ.sign_pos_iff hse).1 ?_, ?_⟩
    · rw [he.sign x hx s hs']
      exact hyQ.trans_le hs.1
    simp only [hgu _ (hfib x hx s hs'), hgu _ (hfib x hx r hr)]
    linarith [hmono x hx hr hs' hs.1]

end FurtherTheorems.ZeroSurgery

end
