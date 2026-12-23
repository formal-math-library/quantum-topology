import Canon.Lemmas.Links2.Proofs.Diagram.Erasure
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterI

/-!
# Curls put on a diagram

The proofs about Khovanov homology put a curl on a diagram by `Canon.UnorientedDiagram.IsSplitKink`:
the loop of the curl joins an even slot to the next one, and the new crossing is numbered last.
Officially a curl is added by `Diagram.PD.AddsCurl`, whatever the numbering. Up to the numbering of
the crossings, the first relation is the addition of a positive curl.

## Main results

* `Published2.Links.Diagram.isErasure_of_isIso`: crossings may be erased in an isomorphic code.
* `Published2.Links.Diagram.addsCurl_true_iff`: a positive curl is added exactly when some
  renumbered codes are related by `IsSplitKink`.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open Canon (UnorientedDiagram)

/-- If a code is isomorphic to `L` by a renumbering `σ` of the crossings and half turns `ρ`, then
the crossings erased in `L` can be erased in it, and the result is isomorphic to the old one. -/
theorem isErasure_of_isIso {L L₁ K : UnorientedDiagram} {S : Finset (Fin L.numCrossings)}
    {f : Fin K.numCrossings → Fin L.numCrossings} (h : L.IsErasure S K f)
    (hl : L.numFreeCircles = L₁.numFreeCircles) (σ : Fin L.numCrossings ≃ Fin L₁.numCrossings)
    (ρ : Fin L.numCrossings → Bool)
    (hσ : ∀ x : Fin L.numCrossings × Fin 4,
      (σ (L.edge x).1, (L.edge x).2 + if ρ (L.edge x).1 then 2 else 0) =
        L₁.edge (σ x.1, x.2 + if ρ x.1 then 2 else 0)) :
    L₁.IsErasure (S.map σ.toEmbedding) (K.rotate fun c => if ρ (f c) then 2 else 0) (σ ∘ f) := by
  classical
  have hiso : L.IsIso L₁ := ⟨hl, σ, ρ, hσ⟩
  set k : Fin K.numCrossings → Fin 4 := fun c => if ρ (f c) then 2 else 0 with hk
  refine ⟨σ.injective.comp h.injective, fun c => ?_, fun x => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    have h1 : (∃ y, f y = c) ↔ c ∉ S := h.mem_range c
    show (∃ y, σ (f y) = σ c) ↔ _
    simpa using h1
  · refine (UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 ?_
    let φ : Fin L.numCrossings × Fin 4 → Fin L₁.numCrossings × Fin 4 :=
      fun x => (σ x.1, x.2 + if ρ x.1 then 2 else 0)
    have hφ : ∀ x : Fin K.numCrossings × Fin 4,
        φ (Prod.map f id (K.rotateSlots k x)) = Prod.map (σ ∘ f) id x := fun x => by
      refine Prod.ext rfl ?_
      show x.2 + k x.1 + k x.1 = x.2
      have key : ∀ (s : Fin 4) (b : Bool),
        s + (if b then 2 else 0) + (if b then 2 else 0) = s := by decide
      exact key _ _
    have h1 := Canon.generatedSetoid_map (f' := L₁.edge)
      (g' := L₁.passThrough (S.map σ.toEmbedding)) φ (fun x => .rel _ _ (Or.inl (hσ x).symm))
      (fun x => .rel _ _ (Or.inr ?_)) (h.rel (K.rotateSlots k x))
    · refine (congrArg₂ (L₁.throughSetoid (S.map σ.toEmbedding)) (hφ x) ?_).mp h1
      refine (congrArg (fun z => φ (Prod.map f id z)) ?_).trans (hφ _)
      exact (Equiv.apply_symm_apply (K.rotateSlots k) _).symm
    · have hmem : (φ x).1 ∈ S.map σ.toEmbedding ↔ x.1 ∈ S := by simp [φ]
      by_cases hx : x.1 ∈ S
      · simp only [UnorientedDiagram.passThrough, hx, hmem.2 hx, if_true]
        exact Prod.ext rfl (add_right_comm _ _ _)
      · simp only [UnorientedDiagram.passThrough, hx, mt hmem.1 hx, if_false]
  · rw [UnorientedDiagram.numComponents_rotate, h.numComponents_eq, hiso.numComponents_eq]

/-- A code with its crossings listed in another order: the crossing `c` gets the number `σ c`. -/
def renumber (D : UnorientedDiagram) (σ : Equiv.Perm (Fin D.numCrossings)) : UnorientedDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := (σ.prodCongr (Equiv.refl _)).symm.trans (D.edge.trans (σ.prodCongr (Equiv.refl _)))
  edge_edge x := by simp only [Equiv.trans_apply, Equiv.symm_apply_apply, D.edge_edge,
    Equiv.apply_symm_apply]
  edge_ne x h := D.edge_ne ((σ.prodCongr (Equiv.refl _)).symm x)
    ((Equiv.eq_symm_apply (σ.prodCongr (Equiv.refl (Fin 4)))).2 h)

/-- The edges of the renumbered code. -/
theorem edge_renumber (D : UnorientedDiagram) (σ : Equiv.Perm (Fin D.numCrossings))
    (x : Fin D.numCrossings × Fin 4) :
    (renumber D σ).edge (σ x.1, x.2) = (σ (D.edge x).1, (D.edge x).2) := by
  show σ.prodCongr (Equiv.refl _) (D.edge ((σ.prodCongr (Equiv.refl _)).symm
    (σ.prodCongr (Equiv.refl _) x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- A positive curl can be numbered last, the other crossings keeping their order. -/
theorem exists_isSplitKink {L K : UnorientedDiagram} {a : Fin L.numCrossings} {s : Fin 4}
    (h : L.IsKink a s) (hs : s = 0 ∨ s = 2) {f : Fin K.numCrossings → Fin L.numCrossings}
    (he : L.IsErasure {a} K f) :
    ∃ E E' : UnorientedDiagram, E.IsIso K ∧ E'.IsIso L ∧ ∃ e b, E'.IsSplitKink E e b s := by
  have hn : K.numCrossings + 1 = L.numCrossings := he.numCrossings_add
  have hfa : ∀ c, f c ≠ a := fun c hc => he.apply_not_mem c (Finset.mem_singleton.2 hc)
  let g : Fin L.numCrossings → Fin L.numCrossings :=
    fun i => if hi : (i : ℕ) < K.numCrossings then f ⟨i, hi⟩ else a
  have hg : Function.Injective g := fun i j hij => by
    simp only [g] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (Fin.mk.inj_iff.1 (he.injective hij))
    · exact absurd hij (hfa _)
    · exact absurd hij.symm (hfa _)
    · exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin L.numCrossings) :=
    (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)).symm
  have hσf : ∀ c, (σ (f c) : ℕ) = c := fun c => by
    have : σ (f c) = ⟨c, by omega⟩ := (Equiv.symm_apply_eq _).2 (by simp [g])
    rw [this]
  have hσa : (σ a : ℕ) = K.numCrossings := by
    have : σ a = ⟨K.numCrossings, by omega⟩ := (Equiv.symm_apply_eq _).2 (by simp [g])
    rw [this]
  have hE : ∀ x : Fin L.numCrossings × Fin 4,
      (σ (L.edge x).1, (L.edge x).2 + if false = true then 2 else 0) =
        (renumber L σ).edge (σ x.1, x.2 + if false = true then 2 else 0) := fun x => by
    simp only [Bool.false_eq_true, if_false, add_zero]
    exact (edge_renumber L σ x).symm
  have h1 := isErasure_of_isIso he (L₁ := renumber L σ) rfl σ (fun _ => false) hE
  rw [Finset.map_singleton] at h1
  refine ⟨_, renumber L σ, (isIso_rotate_of_even K fun _ => Or.inl rfl).symm,
    UnorientedDiagram.IsIso.symm ⟨rfl, σ, fun _ => false, hE⟩, σ ∘ f, σ a, ?_, hs, h1,
    fun c d hcd => ?_, fun c => ?_⟩
  · refine (edge_renumber L σ (a, s)).trans ?_
    rw [show L.edge (a, s) = (a, s + 1) from h]
    rfl
  · exact Fin.lt_def.2 ((hσf c).trans_lt ((Fin.lt_def.1 hcd).trans_eq (hσf d).symm))
  · exact Fin.lt_def.2 ((hσf c).trans_lt (c.isLt.trans_eq hσa.symm))

/-- **Positive curls.** A diagram is another one with a positive curl added exactly when, for some
numbering of the crossings, it is the other one with a curl put in at the last crossing whose loop
joins an even slot to the next one. -/
theorem addsCurl_true_iff {D D' : UnorientedDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    AddsCurl true (ofUnoriented D hD) (ofUnoriented D' hD') ↔
      ∃ E E' : UnorientedDiagram, E.IsIso D ∧ E'.IsIso D' ∧ ∃ e a s, E'.IsSplitKink E e a s := by
  constructor
  · rintro ⟨⟨a, s⟩, hk, ho, he⟩
    obtain ⟨K, f, hK, he⟩ := (erases_iff hD' hD (List.nodup_singleton a)).1 he
    have hs : s = 0 ∨ s = 2 := by
      have key : ∀ s : ZMod 4, decide (s = 1 ∨ s = 3) = !true → s = 0 ∨ s = 2 := by decide
      exact key s ((isOver_ofUnoriented D' hD' (a, s)).symm.trans ho)
    have hS : ([a] : List (Fin D'.numCrossings)).toFinset = {a} := rfl
    obtain ⟨E, E', hE, hE', e, b, h⟩ := exists_isSplitKink hk hs (hS ▸ he)
    exact ⟨E, E', hE.trans hK, hE', e, b, s, h⟩
  · rintro ⟨E, E', hE, ⟨hl, σ, ρ, hσ⟩, e, a, s, hk, hs, he, -, -⟩
    have h1 := isErasure_of_isIso he hl σ ρ hσ
    rw [Finset.map_singleton] at h1
    have hr : (E.rotate fun c => if ρ (e c) then 2 else 0).IsIso D :=
      (isIso_rotate_of_even E fun c => by cases ρ (e c) <;> simp).symm.trans hE
    let d : Fin D'.numCrossings × Fin 4 := (σ a, s + if ρ a then 2 else 0)
    have hd : D'.edge d = D'.turn d := by
      have h2 := hσ (a, s)
      simp only [show E'.edge (a, s) = (a, s + 1) from hk] at h2
      exact h2.symm.trans (Prod.ext rfl (add_right_comm _ _ _))
    refine ⟨d, hd, ?_, (erases_iff hD' hD (List.nodup_singleton (σ a))).2 ⟨_, _, hr, h1⟩⟩
    refine (isOver_ofUnoriented D' hD' _).trans ?_
    have key : ∀ (s : Fin 4) (b : Bool), s = 0 ∨ s = 2 →
      decide (s + (if b then 2 else 0) = 1 ∨ s + (if b then 2 else 0) = 3) = !true := by decide
    exact key s (ρ a) hs

end Published2.Links.Diagram
