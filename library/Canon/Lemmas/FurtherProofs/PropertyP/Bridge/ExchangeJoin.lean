/-
Necks which are exchanged are joined in another way.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces

/-!
# Exchanged necks

Two necks are cut and joined crosswise.  This is a case of necks which are joined in another way.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsExchange.isJoin`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open scoped Classical in
/-- **Necks which are exchanged are joined** in another way. -/
theorem SurfaceNeck.IsExchange.isJoin {K : SurfaceNeck} {P : Piece (Fin 2 → ℤˣ) pairTwist}
    {G : P → K.piece} (hG : Piece.IsPart G) (hG' : Surjective G) {τ : P → ℝ}
    (hτ : ∀ x, (τ x < 0 ↔ ‖K.plane (G x)‖ < 1) ∧ (0 < τ x ↔ 1 < ‖K.plane (G x)‖))
    {X Y : TwistedSpace} {κ : Bool → K.piece → X.toPiece}
    (hκ : Pairwise (Disjoint on fun j => range (κ j))) {ν : Type} {a b : ν → K.piece → X.toPiece}
    {c : ν → K.piece → Y.toPiece} {V : Opens X.toPiece}
    {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : X.toPiece.restrict V hV → Y.toPiece} {i : ν}
    (ha : a i = κ false) (hb : b i = κ true) (hab : ∀ j ≠ i, a j = κ true ∧ b j = κ false)
    (hc : K.IsCut a b V) (h : K.IsExchange a b c ι) :
    Piece.IsJoin τ (fun j => κ j ∘ G) (fun p : ν × Bool => if p.1 = i then p.2 else !p.2)
      (fun j => c j ∘ G) ι := by
  have h0 (x) : τ x = 0 ↔ ‖K.plane (G x)‖ = 1 := by
    rw [← not_iff_not, ← ne_eq, ← ne_eq, ne_iff_lt_or_gt, ne_iff_lt_or_gt]
    exact or_congr (hτ x).1 (hτ x).2
  have h1 (j) :
      κ (if j = i then false else !false) = a j ∧ κ (if j = i then true else !true) = b j := by
    split_ifs with hj
    · subst hj
      exact ⟨ha.symm, hb.symm⟩
    · exact ⟨(hab j hj).1.symm, (hab j hj).2.symm⟩
  have h2 (j) : Piece.IsPart (κ j) := by
    cases j
    exacts [ha ▸ hc.isPart_left i, hb ▸ hc.isPart_right i]
  have h3 {j j'} {x : K.piece} (hj : κ j = κ j') : j = j' := by
    by_contra h4
    exact disjoint_left.1 (hκ h4) ⟨x, rfl⟩ ⟨x, congrFun hj.symm x⟩
  refine ⟨fun s j j' hj => ?_, fun j => (h2 j).comp hG, fun j j' hj => (hκ hj).mono
    (range_comp_subset_range _ _) (range_comp_subset_range _ _), fun j x => ⟨fun hx => ?_, ?_⟩, ?_,
    h.isPart, fun j => (h.isIn j).isPart.comp hG, fun j j' hj => (h.disjoint hj).mono
    (range_comp_subset_range _ _) (range_comp_subset_range _ _), ?_, fun y => ⟨?_, fun h4 => ?_⟩⟩
  · by_contra hjj
    have hj' : j ≠ i ∧ j' ≠ i := by
      by_cases h4 : j = i <;> by_cases h5 : j' = i <;> simp_all
    obtain ⟨x, hx⟩ := exists_plane_eq (K := K) (r := Real.exp (-1 / 2))
      ⟨Real.exp_lt_exp.2 (by norm_num), Real.exp_lt_exp.2 (by norm_num)⟩
    have hx1 : ‖K.plane x‖ < 1 := by
      rw [hx, Complex.norm_real, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_lt_one_iff]
      norm_num
    refine disjoint_left.1 (h.disjoint hjj) ⟨x, (h.apply_left j x (hc.left_mem j hx1) hx1).symm⟩
      ⟨x, (h.apply_left j' x (hc.left_mem j' hx1) hx1).symm.trans (congrArg ι (Subtype.ext
        (congrFun ((hab j' hj'.2).1.trans (hab j hj'.1).1.symm) x)))⟩
  · have h4 : ‖K.plane (G x)‖ ≠ 1 := fun h4 => by
      cases j
      exacts [(hc.notMem i h4).1 (ha ▸ hx), (hc.notMem i h4).2 (hb ▸ hx)]
    rcases lt_or_gt_of_ne h4 with h4 | h4 <;> cases j
    · exact ⟨(i, false), by simp, (hτ x).1.2 h4⟩
    · obtain ⟨j, hj⟩ := (hc.right_or i).resolve_right fun h5 => h5 _ h4 (hb ▸ hx)
      exact ⟨(j, false), h3 (x := G x) ((h1 j).1.trans (hj.trans hb)), (hτ x).1.2 h4⟩
    · obtain ⟨j, hj⟩ := (hc.left_or i).resolve_right fun h5 => h5 _ h4 (ha ▸ hx)
      exact ⟨(j, true), h3 (x := G x) ((h1 j).2.trans (hj.trans ha)), (hτ x).2.2 h4⟩
    · exact ⟨(i, true), by simp, (hτ x).2.2 h4⟩
  · rintro ⟨⟨j', s⟩, rfl, hx⟩
    cases s
    · exact ((congrFun (h1 j').1 _).symm ▸ hc.left_mem j' ((hτ x).1.1 hx) : κ _ (G x) ∈ V)
    · exact ((congrFun (h1 j').2 _).symm ▸ hc.right_mem j' ((hτ x).2.1 hx) : κ _ (G x) ∈ V)
  · convert isClosed_closure (s := (V : Set X.toPiece)).isOpen_compl.inter
      ((K.outside (h2 false)).isOpen.inter (K.outside (h2 true)).isOpen) using 1
    ext y
    refine ⟨fun ⟨h4, h5⟩ => ?_, fun ⟨h4, h5⟩ => ?_⟩
    · have h6 (j x) (hx : ‖K.plane x‖ = 1) : κ j x ≠ y := by
        obtain ⟨x, rfl⟩ := hG' x
        exact h5 j x ((h0 x).2 hx)
      refine ⟨fun h7 => (hc.mem_or h7).elim h4 ?_, fun ⟨x, hx, hxy⟩ => h6 false x hx hxy,
        fun ⟨x, hx, hxy⟩ => h6 true x hx hxy⟩
      rintro ⟨j, x, hx, h7 | h7⟩
      exacts [h6 _ x hx ((congrFun (h1 j).1 x).trans h7),
        h6 _ x hx ((congrFun (h1 j).2 x).trans h7)]
    · refine ⟨fun hy => h4 (subset_closure hy), fun j x hx hxy => ?_⟩
      cases j
      exacts [h5.1 ⟨G x, (h0 x).1 hx, hxy⟩, h5.2 ⟨G x, (h0 x).1 hx, hxy⟩]
  · rintro ⟨j, s⟩ x hx hxs
    cases s
    · exact (congrArg ι (Subtype.ext (congrFun (h1 j).1 _))).trans
        (h.apply_left j (G x) (hc.left_mem j ((hτ x).1.1 hxs)) ((hτ x).1.1 hxs))
    · exact (congrArg ι (Subtype.ext (congrFun (h1 j).2 _))).trans
        (h.apply_right j (G x) (hc.right_mem j ((hτ x).2.1 hxs)) ((hτ x).2.1 hxs))
  · rintro hy j x hx rfl
    exact h.notMem j ((h0 x).1 hx) hy
  · refine (h.mem_or y).resolve_right fun ⟨j, x, hx, hxy⟩ => ?_
    obtain ⟨x, rfl⟩ := hG' x
    exact h4 j x ((h0 x).2 hx) hxy

end FurtherProofs.PropertyP
