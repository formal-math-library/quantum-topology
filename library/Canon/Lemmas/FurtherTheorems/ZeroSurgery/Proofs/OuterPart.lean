/-
The parts of the edge off the bands, and open sets that are onto in a piece.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedRim
import Canon.Sutured.Floer.Proofs.Product.GermParts

/-!
# Parts of the edge off the bands and the open side

A part of the edge is pushed off the band along its fibres, so what is left of it off the band is
equivalent to it on fundamental groupoids.  A piece is pushed off its edge by a family of maps that
raise the height at once; pushing less near the ends of a path, a path and its homotopies are moved
into the open side with their ends fixed.  So an open set that is onto in the piece is onto in the
open side too.

## Main results

* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_outerPart`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_open_of_side`
-/

noncomputable section

open Set Topology Function Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N}

/-- A part of the edge is pushed off the band along its fibres, so what is left of it is equivalent
to it on fundamental groupoids. -/
theorem isGroupoidEquiv_outerPart {δ r : ℝ} {e : N × ℝ → N} (he : P.IsBandChart δ e) (hr : 0 ≤ r)
    (hrδ : r ≤ δ) (b : Bool) : IsGroupoidEquiv (outerPart P r b) (outerPart P 0 b) := by
  classical
  have hsub : outerPart P r b ⊆ outerPart P 0 b := fun x hx => ⟨hx.1, hr.trans hx.2⟩
  set ν := Piece.sideSign b
  have hνν : ν * ν = 1 := by cases b <;> simp [ν, Piece.sideSign]
  have hνa (t : ℝ) : |ν * t| = |t| := by cases b <;> simp [ν, Piece.sideSign]
  set A := {x | x ∈ P.edge ∧ ν * P.sign x ∈ Icc 0 r}
  have hA : IsClosed A := P.isCompact_edge.isClosed.inter
    (isClosed_Icc.preimage (continuous_const.mul P.continuous_sign))
  have hcov : outerPart P 0 b = A ∪ outerPart P r b := Set.ext fun x =>
    ⟨fun hx => (le_total (ν * P.sign x) r).imp (fun h => ⟨hx.1, hx.2, h⟩) fun h => ⟨hx.1, h⟩,
      fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) fun h => hsub h⟩
  rcases A.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hcov, hemp, empty_union]
    exact .refl _
  have : Nonempty N := ⟨x₀⟩
  have hband : A ⊆ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} := fun x hx => ⟨hx.1, by
    rw [← hνa, abs_of_nonneg hx.2.1]
    exact hx.2.2.trans hrδ⟩
  set q := invFunOn e (P.sutures ×ˢ Icc (-δ) δ)
  have hq : ContinuousOn q A := (continuousOn_invFunOn (P.isCompact_sutures.prod isCompact_Icc)
    he.continuousOn he.bijOn.injOn).mono (hband.trans he.bijOn.surjOn)
  have hqm (x) (hx : x ∈ A) : (q x).1 ∈ P.sutures ∧ (q x).2 ∈ Icc (-δ) δ ∧ e (q x) = x :=
    have h := invFunOn_mem (he.bijOn.surjOn (hband hx))
    ⟨h.1, h.2, invFunOn_eq (he.bijOn.surjOn (hband hx))⟩
  let g : I × N → ℝ := fun p => ν * max (ν * P.sign p.2) (p.1 * r)
  have hg : Continuous g := continuous_const.mul ((continuous_const.mul
    (P.continuous_sign.comp continuous_snd)).max
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  have hur (u : I) : (u : ℝ) * r ≤ r := mul_le_of_le_one_left hr u.2.2
  have hgm {p : I × N} (hp : p.2 ∈ A) : g p ∈ Icc (-δ) δ := abs_le.1 (by
    rw [hνa, abs_of_nonneg (le_max_of_le_left hp.2.1)]
    exact (max_le hp.2.2 (hur p.1)).trans hrδ)
  let Φ : I × N → N := fun p => if p.2 ∈ A then e ((q p.2).1, g p) else p.2
  have hfix {p : I × N} (hp : p.1 * r ≤ ν * P.sign p.2) : Φ p = p.2 := by
    by_cases h : p.2 ∈ A
    · obtain ⟨h1, h2, h3⟩ := hqm _ h
      rw [show Φ p = _ from if_pos h, show g p = P.sign p.2 by
        rw [show g p = ν * _ from congrArg (ν * ·) (max_eq_left hp), ← mul_assoc, hνν, one_mul]]
      conv_rhs => rw [← h3]
      exact congrArg e (Prod.ext rfl ((congrArg P.sign h3).symm.trans (he.sign _ h1 _ h2)))
    · exact if_neg h
  have hsign {p : I × N} (hp : p.2 ∈ outerPart P 0 b) :
      Φ p ∈ P.edge ∧ ν * P.sign (Φ p) = max (ν * P.sign p.2) (p.1 * r) := by
    by_cases h : p.2 ∈ A
    · obtain ⟨h1, h2, h3⟩ := hqm _ h
      rw [show Φ p = _ from if_pos h, he.sign _ h1 _ (hgm h), ← mul_assoc, hνν, one_mul]
      exact ⟨(he.bijOn.mapsTo (mk_mem_prod h1 (hgm h))).1, rfl⟩
    · have h' := ((hcov.le hp).resolve_left h).2
      rw [hfix ((hur p.1).trans h'), max_eq_left ((hur p.1).trans h')]
      exact ⟨hp.1, rfl⟩
  refine .of_push hsub Φ ?_ (fun x hx => hfix (p := (0, x)) (by simpa using hx.2))
    (fun u x hx => ?_) (fun u x hx => ?_) fun x hx => ?_
  · rw [hcov, prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hA)
      (isClosed_univ.prod (isClosed_outerPart r b))
    · exact (he.continuousOn.comp ((continuous_fst.comp_continuousOn
        (hq.comp continuousOn_snd fun p hp => hp.2)).prodMk hg.continuousOn)
          fun p hp => ⟨(hqm _ hp.2).1, hgm hp.2⟩).congr fun p hp => if_pos hp.2
    · exact continuousOn_snd.congr fun p hp => hfix ((hur p.1).trans hp.2.2)
  · obtain ⟨h1, h2⟩ := hsign (p := (u, x)) hx
    exact ⟨h1, h2.ge.trans' (le_max_of_le_left hx.2)⟩
  · rw [hfix (p := (u, x)) ((hur u).trans hx.2)]
    exact hx
  · obtain ⟨h1, h2⟩ := hsign (p := (1, x)) hx
    exact ⟨h1, h2.ge.trans' (le_max_of_le_right (by simp))⟩

variable [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A piece is moved within itself so that at the time `u` the height is at least a fixed multiple
of `u`. -/
theorem exists_raise (P : Piece N) :
    ∃ m : ℝ, 0 < m ∧ ∃ Φ : I × N → N, ContinuousOn Φ (univ ×ˢ P.side) ∧
      (∀ x ∈ P.side, Φ (0, x) = x) ∧
      ∀ u : I, ∀ x ∈ P.side, P.height (Φ (u, x)) = max (P.height x) (u * m) := by
  classical
  obtain ⟨ε, r, c, U, hε, hU, hEU, hr, hrE, -, hc, -, hch, hcr⟩ := exists_collar P
  obtain ⟨δ, hδ, hδU⟩ := P.isCompactSide.exists_pos_sub hU hEU
  obtain ⟨m, hm, hmδ⟩ := exists_between (lt_min hδ hε)
  obtain ⟨hmδ, hmε⟩ := lt_min_iff.1 hmδ
  have hmU {x : N} (hx : x ∈ P.side) (hxm : P.height x ≤ m) : x ∈ U :=
    (hδU m hm.le hmδ.le).2 ⟨hx, hxm⟩
  let g : I × N → ℝ := fun p => max (P.height p.2) (p.1 * m)
  have hg : Continuous g := (P.continuous_height.comp continuous_snd).max
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hum (u : I) : (u : ℝ) * m ≤ m := mul_le_of_le_one_left hm.le u.2.2
  have hgm {p : I × N} (hp : p.2 ∈ P.side) (hpm : P.height p.2 ≤ m) : g p ∈ Ioo (-ε) ε :=
    ⟨(neg_lt_zero.2 hε).trans_le (le_max_of_le_left hp), (max_le hpm (hum p.1)).trans_lt hmε⟩
  let Φ : I × N → N := fun p => if P.height p.2 ≤ m then c (r p.2, g p) else p.2
  have hhigh {p : I × N} (hp : p.2 ∈ P.side) (hpm : p.1 * m ≤ P.height p.2) : Φ p = p.2 := by
    by_cases h : P.height p.2 ≤ m
    · rw [show Φ p = _ from if_pos h, show g p = P.height p.2 from max_eq_left hpm]
      exact (hcr _ (hmU hp h)).2
    · exact if_neg h
  refine ⟨m, hm, Φ, ?_, fun x hx =>
    hhigh (p := (0, x)) hx (by simpa using (show 0 ≤ P.height x from hx)), fun u x hx => ?_⟩
  · have hcl := P.isCompact_side.isClosed
    have hsplit : (univ : Set I) ×ˢ P.side =
        univ ×ˢ (P.side ∩ {x | P.height x ≤ m}) ∪ univ ×ˢ (P.side ∩ {x | m ≤ P.height x}) := by
      rw [← prod_union, ← inter_union_distrib_left]
      exact congrArg _ (inter_eq_left.2 fun x _ => le_total (P.height x) m).symm
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (hcl.inter (isClosed_le P.continuous_height continuous_const)))
      (isClosed_univ.prod (hcl.inter (isClosed_le continuous_const P.continuous_height)))
    · exact (hc.comp ((hr.comp continuousOn_snd fun p hp => hmU hp.2.1 hp.2.2).prodMk
        hg.continuousOn) fun p hp => ⟨hrE (hmU hp.2.1 hp.2.2), hgm hp.2.1 hp.2.2⟩).congr
          fun p hp => if_pos hp.2.2
    · exact continuousOn_snd.congr fun p hp => hhigh hp.2.1 ((hum p.1).trans hp.2.2)
  · rcases le_total (P.height x) m with h | h
    · rw [show Φ (u, x) = _ from if_pos h]
      exact (hch _ (hrE (hmU hx h)) _ (hgm (p := (u, x)) hx h)).1
    · rw [hhigh (p := (u, x)) hx ((hum u).trans h), max_eq_left ((hum u).trans h)]

/-- An open set that is onto in a piece on fundamental groupoids is onto in its open side. -/
theorem isGroupoidOnto_open_of_side (P : Piece N) {W : Set N} (hW : IsOpen W)
    (h : IsGroupoidOnto (P.side ∩ W) P.side) :
    IsGroupoidOnto ({x | 0 < P.height x} ∩ W) {x | 0 < P.height x} := by
  obtain ⟨m, hm, Φ, hΦ, hΦ0, hΦh⟩ := exists_raise P
  have hside {x : N} (hx : 0 < P.height x) : x ∈ P.side := hx.le
  have hpos {u : I} {x : N} (hx : x ∈ P.side) (h : 0 < u ∨ 0 < P.height x) :
      0 < P.height (Φ (u, x)) := by
    rw [hΦh u x hx]
    exact h.elim (fun h => lt_max_of_lt_right (mul_pos h hm)) lt_max_of_lt_left
  have hsmall {a b : N} (q : Path a b) (hq : ∀ t, q t ∈ P.side ∩ W) :
      ∃ u₀ : I, 0 < u₀ ∧ ∀ u ≤ u₀, ∀ t, Φ (u, q t) ∈ W := by
    have hc : Continuous fun z : I × I => Φ (z.1, q z.2) :=
      hΦ.comp_continuous (by fun_prop) fun z => ⟨mem_univ _, (hq z.2).1⟩
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : I)) (K := univ)
      (P := fun u t => Φ (u, q t) ∈ W) fun t _ => (hW.preimage hc).mem_nhds
        (show Φ (0, q t) ∈ W by rw [hΦ0 _ (hq t).1]; exact (hq t).2)
    obtain ⟨u₀, hu₀, h'⟩ := nhds_bot_basis_Iic.eventually_iff.1 this
    exact ⟨u₀, hu₀, fun u hu t => h' hu t trivial⟩
  refine ⟨inter_subset_left, fun b hb => ?_, fun {a a'} ha ha' p hp => ?_⟩
  · obtain ⟨a, ha, η, hη⟩ := h.joined b (hside hb)
    obtain ⟨u₀, hu₀, hu⟩ := hsmall (Path.refl a) fun _ => ha
    refine ⟨Φ (u₀, a), ⟨hpos ha.1 (.inl hu₀), hu u₀ le_rfl 0⟩,
      { toFun := fun t => Φ (u₀ * t, η t)
        continuous_toFun := hΦ.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, hη t⟩
        source' := by simp [hΦ0 b (hside hb)]
        target' := by simp }, fun t => hpos (hη t) ?_⟩
    rcases eq_or_ne t 0 with rfl | ht
    · exact .inr (by simpa using hb)
    · exact .inl (mul_pos (show (0 : ℝ) < u₀ from hu₀) (unitInterval.pos_iff_ne_zero.2 ht))
  · obtain ⟨q, hq, hpq⟩ := h.onto ⟨hside ha.1, ha.2⟩ ⟨hside ha'.1, ha'.2⟩ p fun t => hside (hp t)
    obtain ⟨u₀, hu₀, hu⟩ := hsmall q hq
    obtain ⟨F, hF⟩ := hpq.exists_homotopy
    -- the homotopy is moved by a time that vanishes on its sides and on `p` only
    have hst {s t : I} (hs : 0 < s) (h0 : t ≠ 0) (h1 : t ≠ 1) :
        0 < s * (u₀ * (t * σ t)) :=
      mul_pos (show (0 : ℝ) < s from hs) (mul_pos (show (0 : ℝ) < u₀ from hu₀)
        (mul_pos (show (0 : ℝ) < t from unitInterval.pos_iff_ne_zero.2 h0)
          (show (0 : ℝ) < 1 - t from sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 h1))))
    let q' : Path a a' :=
      { toFun := fun t => Φ (u₀ * (t * σ t), q t)
        continuous_toFun := hΦ.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, (hq t).1⟩
        source' := by simp [hΦ0 a (hside ha.1)]
        target' := by simp [hΦ0 a' (hside ha'.1)] }
    let G : p.Homotopy q' :=
      { toFun := fun z => Φ (z.1 * (u₀ * (z.2 * σ z.2)), F z)
        continuous_toFun := hΦ.comp_continuous (by fun_prop) fun z => ⟨mem_univ _, hF z⟩
        map_zero_left := fun t => by simp [hΦ0 _ (hside (hp t))]
        map_one_left := fun t => by simp [q']
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · simp [hΦ0 a (hside ha.1)]
          · simp [hΦ0 a' (hside ha'.1)] }
    have hG (z) : 0 < P.height (G z) := by
      obtain ⟨s, t⟩ := z
      refine hpos (hF _) (or_iff_not_imp_right.2 fun hneg => hst ?_ ?_ ?_)
      · refine unitInterval.pos_iff_ne_zero.2 ?_
        rintro rfl
        exact hneg (by simpa using hp t)
      · rintro rfl
        exact hneg (by simpa using ha.1)
      · rintro rfl
        exact hneg (by simpa using ha'.1)
    exact ⟨q', fun t => ⟨by simpa using hG (1, t), hu _ unitInterval.mul_le_left t⟩,
      .of_homotopy G hG⟩

end FurtherTheorems.ZeroSurgery
