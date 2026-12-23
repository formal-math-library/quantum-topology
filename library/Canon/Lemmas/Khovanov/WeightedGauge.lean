/-
Changes of gauge and renamings of weighted codes keep the weighted cube.
-/
import Canon.Lemmas.Khovanov.WeightedCodeCube
import Canon.Lemmas.Khovanov.IsoInvariance
import Canon.Lemmas.Diagram.CircleWinding

/-!
# Changes of gauge and renamings

A change of gauge of a weighted code adds to the weights the coboundary of a function on the
crossings, read in directions that alternate at every crossing, so it adds nothing to the weight
of any circle of any state.  A renaming of the crossings relabels the cube.  Both are renamings
in the sense of `Reidemeister.WeightedCode.IsRenaming`, which give equivalent homologies.

## Main results

* `Reidemeister.WeightedCode.circleWeight_coboundary`
* `Reidemeister.WeightedCode.isRenaming_gauge`, `Reidemeister.WeightedCode.isRenaming_map`
-/

namespace Reidemeister

namespace WeightedCode

open KhovanovB KhovanovB.CircleWeight KhovanovB.WeightedCube Diagram

variable {n : ℕ}

/-- The coboundary of a function on the crossings, in directions that alternate at every
crossing, gives every circle of every state the weight zero. -/
theorem circleWeight_coboundary (G : GaussCode (Fin n)) [G.Planar] (φ : Fin n → ℤ)
    (t : Fin n × Bool → Bool) (hnxt : ∀ q, t (G.nxt q) = !t q)
    (hflip : ∀ c b, t (c, !b) = !t (c, b)) (s : G.toPD.State) (C : G.toPD.Circle s) :
    circleWeight (G.toPD.circleOf s) (G.toPD.arcWeight G.dartOut (fun d =>
      let q := GaussCode.dartPassage d
      if t q then φ (G.nxt q).1 - φ q.1 else φ q.1 - φ (G.nxt q).1) fun _ => 0) C = 0 := by
  refine (G.toPD.sum_arcWeight _ _ _ s C).trans ?_
  simp only [ite_self, Finset.sum_const_zero, add_zero, PD.crossingNumber]
  let F : G.toPD.Dart → ℤ := fun d => if G.toPD.dartCircle s d = C then
    (if t (GaussCode.dartPassage d) then -φ d.1 else φ d.1) else 0
  have hsplit : ∀ d : G.toPD.Dart, G.dartOut d = true →
      (if G.toPD.dartCircle s d = C then
        (let q := GaussCode.dartPassage d
          if t q then φ (G.nxt q).1 - φ q.1 else φ q.1 - φ (G.nxt q).1) else 0) =
        F d + F (G.edge d) := by
    intro d hd
    have hcirc : G.toPD.dartCircle s (G.edge d) = G.toPD.dartCircle s d :=
      G.toPD.dartCircle_edge s d
    have hp : GaussCode.dartPassage (G.edge d) = G.nxt (GaussCode.dartPassage d) := by
      conv_lhs => rw [← G.outDart_dartPassage d hd, GaussCode.edge_outDart]
      exact G.dartPassage_inDart _
    have h1 : (G.edge d).1 = (G.nxt (GaussCode.dartPassage d)).1 := congrArg Prod.fst hp
    simp only [F, hcirc, hp, hnxt, h1]
    by_cases hC : G.toPD.dartCircle s d = C
    · cases t (GaussCode.dartPassage d) <;> simp [hC, GaussCode.dartPassage] <;> ring
    · simp [hC]
  have hzero : ∀ d, F (G.toPD.smooth s d) = -F d := by
    intro d
    have h1 : (G.toPD.smooth s d).1 = d.1 := G.toPD.smooth_fst s d
    have hov : ∀ i : ZMod 4, GaussCode.slotUpper (i + 1) = !GaussCode.slotUpper i := by decide
    have hp : GaussCode.dartPassage (G.toPD.smooth s d) =
        ((GaussCode.dartPassage d).1, !(GaussCode.dartPassage d).2) := by
      refine Prod.ext h1 ?_
      rcases G.toPD.smooth_eq_rot_or s d with h | h
      · rw [h]
        exact hov d.2
      · have h' := hov (G.toPD.smooth s d).2
        have e : d.2 = (G.toPD.smooth s d).2 + 1 := (congrArg Prod.snd h).symm
        show GaussCode.slotUpper (G.toPD.smooth s d).2 = !GaussCode.slotUpper d.2
        rw [e, h', Bool.not_not]
    simp only [F, G.toPD.dartCircle_smooth, hp, hflip, h1]
    split_ifs <;> simp_all
  have hF : ∑ d, F d = 0 := by
    have h := Equiv.sum_comp (G.toPD.smoothPerm s) F
    simp only [show ∀ d, G.toPD.smoothPerm s d = G.toPD.smooth s d from fun _ => rfl, hzero,
      Finset.sum_neg_distrib] at h
    linarith
  have e1 : ∀ d : G.toPD.Dart, (if G.toPD.dartCircle s d = C ∧ G.dartOut d = true then
      (let q := GaussCode.dartPassage d
        if t q then φ (G.nxt q).1 - φ q.1 else φ q.1 - φ (G.nxt q).1) else 0) =
      (if G.dartOut d = true then F d else 0) +
        if G.dartOut d = true then F (G.edge d) else 0 := by
    intro d
    by_cases hd : G.dartOut d = true
    · rw [if_pos hd, if_pos hd, ← hsplit d hd]
      simp [hd]
    · simp [hd]
  refine (Finset.sum_congr rfl fun d _ => e1 d).trans ?_
  rw [Finset.sum_add_distrib]
  have e2 : (∑ d : G.toPD.Dart, if G.dartOut d = true then F (G.edge d) else 0) =
      ∑ d : G.toPD.Dart, if G.dartOut d = true then 0 else F d := by
    rw [← Equiv.sum_comp G.toPD.edgePerm]
    refine Finset.sum_congr rfl fun d _ => ?_
    show (if G.dartOut (G.edge d) = true then F (G.edge (G.edge d)) else 0) = _
    rw [G.edge_edge, G.dartOut_edge]
    cases G.dartOut d <;> simp
  rw [e2, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hF
  split_ifs <;> simp

/-- **A change of gauge** is a renaming: it changes no weight of a circle. -/
theorem isRenaming_gauge (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → ℤ)
    (L : Multiset ℤ) (hL : L.card = G.loops) (φ : Fin n → ℤ) (t : Fin n × Bool → Bool)
    (hnxt : ∀ q, t (G.nxt q) = !t q) (hflip : ∀ c b, t (c, !b) = !t (c, b)) :
    IsRenaming ⟨n, G, hG, fun q => ω q +
      if t q then φ (G.nxt q).1 - φ q.1 else φ q.1 - φ (G.nxt q).1, L, hL⟩
      ⟨n, G, hG, ω, L, hL⟩ (Equiv.refl _) := by
  refine ⟨rfl, rfl, fun w w' hw hw' => ?_⟩
  obtain ⟨ξ, hξd, hker, hcw⟩ := exists_loops_renumbering G.toPD
    (fun s C => circleWeight_coboundary G φ t hnxt hflip s C) (fun _ => rfl)
    (eq_of_eq_outDart (W := ⟨n, G, hG, ω, L, hL⟩) (f := w)
      (g := fun z => w' z + G.toPD.arcWeight G.dartOut (fun d =>
        let q := GaussCode.dartPassage d
        if t q then φ (G.nxt q).1 - φ q.1 else φ q.1 - φ (G.nxt q).1) (fun _ => 0) z) fun q => by
      show w (G.toPD.edgeOf (G.outDart q)) = w' (G.toPD.edgeOf (G.outDart q)) +
        G.toPD.arcWeight G.dartOut _ _ (G.toPD.edgeOf (G.outDart q))
      rw [G.toPD.arcWeight_edgeOf G.dartOut_edge, G.dartOut_outDart, if_pos rfl, hw.1 q,
        hw'.1 q]
      simp only [GaussCode.dartPassage_outDart])
    (hw'.2.trans hw.2.symm)
  refine ⟨ξ, ξ.surjective, hker, fun s c => Or.inl ?_, hcw⟩
  simp only [hξd]
  exact ⟨rfl, rfl⟩

/-- The arcs of a relabelled diagram correspond one to one. -/
theorem edgeMap_injective {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) : Function.Injective h.edgeMap := by
  rintro (a | i) (b | j) hab
  · induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    refine congrArg Sum.inl (Quotient.sound ?_)
    rcases (Quotient.exact (Sum.inl_injective hab) : _ ∨ _) with e1 | e1
    · exact Or.inl (h.dartEquiv.injective e1)
    · exact Or.inr (h.dartEquiv.injective (e1.trans (h.edge_dartEquiv x)))
  · exact absurd hab Sum.inl_ne_inr
  · exact absurd hab Sum.inr_ne_inl
  · exact congrArg Sum.inr (Fin.cast_injective _ (Sum.inr_injective hab))

/-- **A renaming of the crossings** is a renaming of the weighted cube. -/
theorem isRenaming_map {n' : ℕ} (G : GaussCode (Fin n)) (hG : G.Planar)
    (ω : Fin n × Bool → ℤ) (L : Multiset ℤ) (hL : L.card = G.loops) (e : Fin n ≃ Fin n')
    (hG' : (G.map e).Planar) (hL' : L.card = (G.map e).loops) :
    IsRenaming ⟨n', G.map e, hG', fun q => ω (e.symm q.1, q.2), L, hL'⟩
      ⟨n, G, hG, ω, L, hL⟩ e := by
  have hiso : G.toPD.IsIsoVia (G.map e).toPD e fun _ => 0 := by
    refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
    · show (G.map e).edge (e c, i + 0) = (e (G.edge (c, i)).1, (G.edge (c, i)).2 + 0)
      have hout : (G.map e).dartOut (e c, i) = G.dartOut (c, i) := by
        simp [GaussCode.dartOut]
      simp only [add_zero, GaussCode.edge, hout]
      cases G.dartOut (c, i) <;> simp [GaussCode.dartPassage, GaussCode.inDart, GaussCode.outDart]
    · rw [add_zero]
      exact ((G.map e).toPD_isOver (e c, i)).trans (G.toPD_isOver (c, i)).symm
  have hneg : ∀ b, ((Finset.univ.filter fun c => G.sgn c = b).card : ℤ) =
      (Finset.univ.filter fun c => (G.map e).sgn c = b).card := fun b => by
    congr 1
    refine Finset.card_equiv e fun c => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [GaussCode.map]
  refine ⟨(hneg false).symm, (hneg true).symm, fun w w' hw hw' => ?_⟩
  let ξ₁ : G.toPD.Edge ≃ (G.map e).toPD.Edge :=
    Equiv.ofBijective hiso.edgeMap ⟨edgeMap_injective hiso, hiso.edgeMap_surjective⟩
  have hu : IsEdgeWeight ⟨n, G, hG, ω, L, hL⟩ (w ∘ ξ₁) := by
    refine ⟨fun q => ?_, ?_⟩
    · show w (hiso.edgeMap (G.toPD.edgeOf (G.outDart q))) = ω q
      rw [hiso.edgeMap_edgeOf]
      have := hw.1 (e q.1, q.2)
      simp only [Equiv.symm_apply_apply] at this
      refine Eq.trans (congrArg w (congrArg _ ?_)) this
      simp [PD.IsIsoVia.dartEquiv_apply, GaussCode.outDart]
    · exact hw.2
  obtain ⟨ξ, hξd, hker, hcw⟩ := exists_loops_renumbering G.toPD (δ := fun _ => 0)
    (fun s C => by simp [circleWeight]) (fun _ => rfl)
    (fun d => (hu.apply_inl hw' d).trans (add_zero _).symm) (hw'.2.trans hu.2.symm)
  refine ⟨hiso.edgeMap ∘ ξ, hiso.edgeMap_surjective.comp ξ.surjective,
    fun s z₁ z₂ => (hker s z₁ z₂).trans (hiso.circleOf_edgeMap_eq_iff s _ _), fun s c => ?_,
    fun s z => ?_⟩
  · simp only [Function.comp_apply, hξd]
    exact hiso.circleOf_marked_cases s c
  · exact (circleWeight_equiv ξ₁ _ _ w (fun x y => hiso.circleOf_edgeMap_eq_iff s x y) (ξ z)).trans
      (hcw s z)

end WeightedCode

end Reidemeister
