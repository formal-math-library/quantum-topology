import Canon.Lemmas.Checks.CodeMoves.BigonMoves
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.Links3.Khovanov.IsotopyNaturality
import Canon.Lemmas.Links3.Proofs.Khovanov.BigonMove
import Canon.Lemmas.Links3.Proofs.Khovanov.StandardPositions

/-!
# Every official Reidemeister move in standard position is one of the proofs

The official Reidemeister moves in standard position come with relations between chains of the two
diagrams, and so do the moves of the proofs.  Here every official move is obtained from a positive
curl, a bigon or a triangle of the proofs by isotopies of the two diagrams, which carry the one
relation to the other.

## Main definitions

* `Published3.Links.StandardPositions.Agree`: two relations agree up to isotopies.

## Main results

* `Published3.Links.StandardPositions.exists_agree`: the moves in standard position.
-/

noncomputable section

namespace Published3.Links.StandardPositions

open Diagram Diagram.PD Canon.LinkHomology MarkedMoves OrderedMoves OrientedMoves
open Canon (LinkDiagram)
open Published3.Khovanov (CodeIsotopy IsBigon IsStandardMove IsTriangle bigonMap
  bijective_isotopyMap curlMap exists_bigonMap_isotopyMap exists_curlMap_isotopyMap isotopyMap
  isotopyMap_symm isotopyMap_trans triangleMap triangleMap_isotopyMap_iff)

universe u

variable {R : Type u} [CommRing R]

/-- The relation `C` between chains of two diagrams of the proofs is the relation `ρ` between chains
of the official diagrams `X` and `Y`, up to isotopies that carry the directions of the strands. -/
def Agree {D D' : LinkDiagram} (C : (KhovanovGenerator D.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.toUnorientedDiagram → R) → Prop) (X Y : Σ D : PD, D.Orientation)
    (ρ : (KhovanovB.EnhancedState X.1 → R) → (KhovanovB.EnhancedState Y.1 → R) → Prop) : Prop :=
  ∃ (hD : D.IsPlanar) (hD' : D'.IsPlanar) (α : CodeIsotopy (ofPlanar D hD).1 X.1)
    (β : CodeIsotopy (ofPlanar D' hD').1 Y.1),
    (∀ c i, X.2.out (α.crossing c, i + α.turn c) = D.isOutgoing (c, i)) ∧
    (∀ c i, Y.2.out (β.crossing c, i + β.turn c) = D'.isOutgoing (c, i)) ∧
    ∀ v w, ρ (isotopyMap R α (Khovanov.chainsEquiv R D hD v))
      (isotopyMap R β (Khovanov.chainsEquiv R D' hD' w)) ↔ C v w

/-- **A positive curl.** -/
theorem exists_curl {P : PD} {d : P.Dart} (hd : P.edge d = P.rot d) (hu : P.isOver d = false)
    {o : (P.resolve d.1 true).Orientation} {o' : P.Orientation}
    (ho : ∀ k i, o'.out (skip d.1 k, i) = o.out (k, i)) :
    ∃ (D D' : LinkDiagram) (M : ReidemeisterOneData D D'), (M.s : ℕ) % 2 = 0 ∧
      Agree (M.Corresponds R) ⟨_, o⟩ ⟨_, o'⟩ fun z w => w = curlMap R hd hu z := by
  have hcurl : P.ErasesVia [d.1] (P.resolve d.1 true) (skip d.1) fun _ => 0 := by
    have h := P.erasesVia_resolve_curl hd
    rwa [hu] at h
  have hout : ∀ x i, o'.out (skip d.1 x, i + 0) = o.out (x, i) := fun x i =>
    (congrArg (fun j => o'.out (_, j)) (add_zero i)).trans (ho x i)
  have he := isErasure_of_erasesVia (List.nodup_singleton d.1) hcurl hout
  have hk : (P.toLinkDiagram o').IsKink d.1 ((P.slotDart o').symm d).2 :=
    (edge_symm_slotDart P o' d).trans ((congrArg _ hd).trans (symm_slotDart_rot P o' d))
  have hp := isPositiveAt_relabel hcurl.2.2.2.2 hout
  obtain ⟨σ, M, hs, hσ⟩ := exists_renumber_of_isKink hk he hp
  have hs' : (M.s : ℕ) % 2 = 0 := by rw [hs, symm_slotDart_mod_two, hu, if_neg Bool.false_ne_true]
  have hD := (P.resolve d.1 true).toLinkDiagram_isPlanar o
  have hD' := isPlanar_numbered P o' σ
  have hdart : (slotIsotopy P o' σ).isIsoVia.dartEquiv (M.crossing, M.s) = d := by
    refine (mk_eq_strandEnd P o' σ M.crossing M.s).trans ((P.slotDart o').eq_symm_apply.1 ?_)
    exact Prod.ext (σ.symm_apply_eq.2 hσ.symm) hs
  obtain ⟨α, hα, hmap⟩ := exists_curlMap_isotopyMap (slotIsotopy P o' σ)
    (CurlMap.edge_curl M hD') (CurlMap.isOver_curl M hD' hs') hd hu hdart
    (CurlMap.resolve_crossing M hD hD' hs')
  refine ⟨_, _, M, hs', hD, hD', α, slotIsotopy P o' σ, fun c i => ?_, out_slotIsotopy P o' σ,
    fun v w => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hα (Fin.cast (CurlMap.numCrossings_sub_one M).symm c) c rfl
    have h : skip M.crossing (Fin.cast (CurlMap.numCrossings_sub_one M).symm c) = M.old c :=
      Fin.ext ((skip_val _ _).trans (if_pos c.isLt))
    refine (ho _ _).symm.trans ((congrArg₂ (fun k j => o'.out (k, i + j)) h₁ h₂).trans ?_)
    refine (out_slotIsotopy P o' σ _ i).trans
      ((congrArg (fun k => (numbered P o' σ).isOutgoing (k, i)) h).trans ?_)
    exact (StandardMoves.isOutgoing_congr (M.isPositive_eq c) i).symm
  · show _ = curlMap R hd hu _ ↔ _
    rw [hmap, (bijective_isotopyMap _).1.eq_iff]
    exact (CurlMap.corresponds_iff M hD hD' R hs' v w).symm

/-- **A bigon.** -/
theorem exists_bigon {P : PD} {a b : P.Dart} {a' : (P.resolve b.1 true).Crossing}
    (h : IsBigon P a b a') {o : ((P.resolve b.1 true).resolve a' false).Orientation}
    {o' : P.Orientation} (ho : ∀ k i, o'.out (skip b.1 (skip a' k), i) = o.out (k, i)) :
    ∃ (D D' : LinkDiagram) (M : ReidemeisterTwoData D D'),
      Agree (M.Corresponds R) ⟨_, o⟩ ⟨_, o'⟩ fun z w => w = bigonMap R h o z := by
  have hab : a.1 ≠ b.1 := fun e => by
    have := h.val_left
    rw [e, h.val_right] at this
    exact zero_ne_one this
  obtain ⟨W, f, hf⟩ := Checks.CodeMoves.exists_erasesVia_bigon hab h.edge_rot_left h.edge_rot_right
  obtain ⟨oW, hW⟩ := hf.exists_orientation o'
  have he := isErasure_of_erasesVia (by simpa using hab) hf hW
  have hp := isPositiveAt_relabel hf.2.2.2.2 hW
  have hs := symm_slotDart_rot P o'
  have hm := symm_slotDart_mod_two P o'
  have hra : P.isOver (P.rot a) = false :=
    (P.isOver_rot a.1 a.2).trans (congrArg (!·) h.isOver_left)
  have hb : (P.toLinkDiagram o').IsBigon a.1 b.1 ((P.slotDart o').symm (P.rot a)).2
      ((P.slotDart o').symm b).2 := by
    refine ⟨hab, (edge_symm_slotDart P o' (P.rot a)).trans (congrArg _ h.edge_rot_left), ?_, ?_⟩
    · refine (congrArg _ (symm_slotDart_eq P o' a)).trans ((edge_symm_slotDart P o' a).trans ?_)
      rw [← h.edge_rot_right, P.edge_edge]
      exact hs b
    · rw [hm, hm, hra, h.isOver_right]
  obtain ⟨σ, M, hMs, hMt, hσa, hσb⟩ := exists_renumber_of_isBigon hb
    (List.toFinset_cons (a := a.1) (l := [b.1]) ▸ he) hp
      (by rw [hm, hra, if_neg Bool.false_ne_true])
  have hD := W.toLinkDiagram_isPlanar oW
  have hD' := isPlanar_numbered P o' σ
  let φ := reversedIsotopy P o' σ
  have ha₀ : φ.isIsoVia.dartEquiv (BigonMap.dartA M hD') = a := by
    refine (dartEquiv_reversedIsotopy P o' σ _ _).trans ((P.slotDart o').eq_symm_apply.1 ?_)
    rw [← symm_slotDart_eq, ← hMs]
    exact Prod.ext (σ.symm_apply_eq.2 hσa.symm) rfl
  have hb₀ : φ.isIsoVia.dartEquiv (BigonMap.dartB M hD') = b := by
    refine (dartEquiv_reversedIsotopy P o' σ _ _).trans ((P.slotDart o').eq_symm_apply.1 ?_)
    exact Prod.ext (σ.symm_apply_eq.2 hσb.symm) hMt
  obtain ⟨ψ, h₁, h₂, hmap⟩ := exists_bigonMap_isotopyMap φ (BigonMap.isBigon M hD') h ha₀ hb₀
  have hψ : ∀ c i, o.out (ψ.crossing c, i + ψ.turn c) =
      (BigonMove.directions M hD').out (c, i) := fun c i => by
    refine (ho _ _).symm.trans ((congrArg₂ (fun k j => o'.out (k, i + j)) (h₁ c) (h₂ c)).trans ?_)
    refine (congrArg (fun k => o'.out (φ.isIsoVia.dartEquiv (k, i)))
      (BigonIsotopy.skip_skip M hD' c)).trans ?_
    refine (congrArg o'.out (dartEquiv_reversedIsotopy P o' σ (M.old _) i)).trans ?_
    refine (P.out_slotDart o' _).trans ?_
    exact (StandardMoves.isOutgoing_congr (M.isPositive_eq _) i).symm
  refine ⟨_, _, M, hD, hD', (BigonIsotopy.isotopy M hD' hD).symm.trans ψ, slotIsotopy P o' σ,
    fun c i => ?_, out_slotIsotopy P o' σ, fun v w => ?_⟩
  · obtain ⟨c, rfl⟩ := (BigonIsotopy.crossing M hD').surjective c
    have h : ∀ k, k = c → o.out (ψ.crossing k, i + (-0 + ψ.turn k)) =
        (BigonMove.directions M hD').out (c, i) := by
      rintro _ rfl
      rw [neg_zero, zero_add]
      exact hψ _ i
    exact h _ ((BigonIsotopy.crossing M hD').symm_apply_apply c)
  · show _ = bigonMap R h o _ ↔ _
    rw [isotopyMap_trans, ← BigonMove.isotopyMap_smallGenerators M hD hD', isotopyMap_symm,
      hmap R _ _ hψ, ← BigonMove.isotopyMap_generators hD', ← isotopyMap_trans]
    refine (bijective_isotopyMap φ).1.eq_iff.trans ?_
    exact (BigonMap.corresponds_iff _ (BigonMove.card_sign_directions M hD hD') v w).symm

/-- **A triangle.** -/
theorem exists_triangle {P P' : PD} {a b c : P.Crossing} {x y z : P.Dart}
    {e : P.Crossing ≃ P'.Crossing} {r : P.Crossing → ZMod 4} {Ψ : P.Dart → P'.Dart}
    (h : IsTriangle P P' a b c x y z e r Ψ) {o : P.Orientation} {o' : P'.Orientation}
    (ho : ∀ k i, o'.out (e k, i + r k) = o.out (k, i)) :
    ∃ (D D' : LinkDiagram) (M : ReidemeisterThreeData D D'),
      Agree (M.Corresponds R) ⟨_, o⟩ ⟨_, o'⟩ fun v w => ∃ hv, w = triangleMap R h ⟨v, hv⟩ := by
  obtain ⟨M, hM⟩ := exists_reidemeisterThreeData h ho
  have hD := isPlanar_numbered P o (.refl _)
  have hD' := isPlanar_numbered P' o' (.refl _)
  obtain ⟨x₀, y₀, z₀, h₀, hx₀, hR⟩ := TriangleMap.exists_corresponds_iff M hD hD'
  let α := slotIsotopy P o (.refl _)
  let β := slotIsotopy P' o' (.refl _)
  have hx : α.isIsoVia.dartEquiv x₀ = x := by
    refine (mk_eq_strandEnd P o (.refl _) x₀.1 x₀.2).trans ((P.slotDart o).eq_symm_apply.1 ?_)
    exact (hx₀.trans hM :)
  obtain ⟨-, -, -, k₁, k₂, -⟩ := h₀.isOmega3At
  obtain ⟨-, -, -, l₁, l₂, -, -, hover, -⟩ := h.isOmega3At
  have hstep : ∀ {u v u' v'}, PD.edge _ (PD.rot _ u) = v → P.edge (P.rot u') = v' →
      α.isIsoVia.dartEquiv u = u' → α.isIsoVia.dartEquiv v = v' := by
    rintro u _ _ _ rfl rfl rfl
    rw [α.isIsoVia.rot_dartEquiv, α.isIsoVia.edge_dartEquiv]
  have hy := hstep k₁ l₁ hx
  have hz := hstep k₂ l₂ hy
  have ha : α.crossing M.crossingA = a :=
    Fin.ext (Nat.add_right_cancel (h₀.val_a.trans h.val_a.symm))
  have hb : α.crossing M.crossingB = b :=
    Fin.ext (Nat.add_right_cancel (h₀.val_b.trans h.val_b.symm))
  have hc : α.crossing M.crossingC = c :=
    Fin.ext (Nat.add_right_cancel (h₀.val_c.trans h.val_c.symm))
  have he : ∀ k, β.crossing (TriangleMap.crossingEquiv M hD hD' k) = e (α.crossing k) :=
    fun k => Fin.ext ((h₀.val_apply k).trans ((h.val_apply (α.crossing k)).trans (by
      subst ha hb
      rfl)).symm)
  have hr : ∀ k, 0 + β.turn (TriangleMap.crossingEquiv M hD hD' k) =
      α.turn k + r (α.crossing k) := fun k => by
    have hk : P.underInPos o k + r k = P'.underInPos o' (e k) := by
      simpa [slotDart] using
        congrArg Prod.snd (slotDart_relabel (fun k i => hover (k, i)) ho (k, 0))
    exact (zero_add _).trans ((congrArg (P'.underInPos o') (he k)).trans hk.symm)
  refine ⟨_, _, M, hD, hD', α, β, out_slotIsotopy P o _, out_slotIsotopy P' o' _, fun v w => ?_⟩
  exact (triangleMap_isotopyMap_iff (α := α) (β := β) MirrorPairing.reorderSign_refl
    MirrorPairing.reorderSign_refl (fun _ _ => Iff.rfl) h₀ h ha hb hc hx hy hz he hr _ _).trans
      ((exists_congr fun _ => eq_comm).trans (hR R v w).symm)

/-- **The moves in standard position.**  Up to isotopies of the two diagrams, an official move in
standard position is a positive curl, a bigon or a triangle of the proofs, with the same relation
between chains. -/
theorem exists_agree {X Y : Σ D : PD, D.Orientation} {ρ} (h : IsStandardMove R X Y ρ) :
    ∃ D D' : LinkDiagram,
      (∃ M : ReidemeisterOneData D D', (M.s : ℕ) % 2 = 0 ∧ Agree (M.Corresponds R) X Y ρ) ∨
      (∃ M : ReidemeisterTwoData D D', Agree (M.Corresponds R) X Y ρ) ∨
        ∃ M : ReidemeisterThreeData D D', Agree (M.Corresponds R) X Y ρ := by
  cases h with
  | curl hd hu o o' ho =>
    obtain ⟨D, D', M, hM⟩ := exists_curl (R := R) hd hu ho
    exact ⟨D, D', .inl ⟨M, hM⟩⟩
  | bigon h o o' ho =>
    obtain ⟨D, D', M, hM⟩ := exists_bigon (R := R) h ho
    exact ⟨D, D', .inr (.inl ⟨M, hM⟩)⟩
  | triangle h o o' ho =>
    obtain ⟨D, D', M, hM⟩ := exists_triangle (R := R) h ho
    exact ⟨D, D', .inr (.inr ⟨M, hM⟩)⟩

end Published3.Links.StandardPositions
