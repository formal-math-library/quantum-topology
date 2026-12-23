/-
Disjoint unions of bordisms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed

/-!
# Bordisms which consist of two parts

A bordism which consists of two disjoint parts is a composite without necks.

## Main result

* `FurtherProofs.Orbifold.Bordism.exists_isComposite`
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {𝒮 : Type*} [SliceType 𝒮] {ι₁ ι₂ κ₁ κ₂ : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁]
  [Finite κ₂] {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮}

/-- **A bordism which consists of two disjoint parts** is a composite without necks. -/
theorem Bordism.exists_isComposite (Q : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
    {U V : Set Q.Space} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) (hUV : U ∪ V = univ)
    (hU' : U.Nonempty) (hV' : V.Nonempty) (h₁ : ∀ i, (Q.incoming (.inl i)).target ⊆ U)
    (h₂ : ∀ i, (Q.incoming (.inr i)).target ⊆ V) (h₁' : ∀ k, (Q.outgoing (.inl k)).target ⊆ U)
    (h₂' : ∀ k, (Q.outgoing (.inr k)).target ⊆ V) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' noSlice))
      (R : Bordism (Sum.elim N₂ noSlice) (Sum.elim N₂' noSlice)) (c : _) (c' : _) (a : _) (a₁ : _)
      (a₂ : _) (S : _) (S₁ : _) (S₂ : _),
      X.IsComposite L R (a₁.trans a.symm) (a₂.trans a.symm) c c' ∧
        X.IsPart Q.bundle univ (fun i => Q.incoming i) (fun k => Q.outgoing k)
          (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a S ∧
        L.IsPart Q.bundle U (Sum.rec (fun i => Q.incoming (.inl i)) fun k => k.elim)
          (Sum.rec (fun k => Q.outgoing (.inl k)) fun k => k.elim)
          (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a₁ S₁ ∧
        R.IsPart Q.bundle V (Sum.rec (fun i => Q.incoming (.inr i)) fun k => k.elim)
          (Sum.rec (fun k => Q.outgoing (.inr k)) fun k => k.elim)
          (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a₂ S₂ := by
  have hQ : IsMarkedCut (K := noSlice) Q.bundle Q.incoming Q.outgoing (fun _ _ => .refl ℝ ℍ[ℝ])
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun k => k.elim) (fun k => k.elim) U V := {
    hasIndexStep := Q.hasIndexStep
    source_incoming := Q.source_incoming
    source_outgoing := Q.source_outgoing
    isMark_incoming := fun i => ⟨(Q.agreesAlong_incoming i).isPositive, fun _ _ _ => rfl,
      (Q.agreesAlong_incoming i).isCovered⟩
    isMark_outgoing := fun k => ⟨(Q.agreesAlong_outgoing k).isPositive, fun _ _ _ => rfl,
      (Q.agreesAlong_outgoing k).isCovered⟩
    isClosed_incoming := Q.isClosed_incoming
    isClosed_outgoing := Q.isClosed_outgoing
    disjoint := Q.disjoint
    isCompact := Q.isCompact
    exists_mem_target := Q.exists_mem_target
    isCut := ⟨hU, hV, hd, by simp [hUV], fun k => k.elim, fun k => k.elim, fun k => k.elim,
      fun k => k.elim, fun k => k.elim, fun k => k.elim⟩
    nonempty_left := hU'
    nonempty_right := hV'
    isMark := fun k => k.elim
    disjoint_neck := by
      rintro (j | j) (j' | j') hne
      · exact j.elim
      · exact j.elim
      · exact j'.elim
      · exact Q.disjoint (Sum.inr_injective.ne_iff.1 hne)
    incoming_inl := h₁
    incoming_inr := h₂
    outgoing_inl := h₁'
    outgoing_inr := h₂' }
  obtain ⟨X, L, R, c, c', a, a₁, a₂, S, hX, h3, h4, h5⟩ := hQ.exists_isComposite_trans
  exact ⟨X, L, R, c, c', a, a₁, a₂, _, _, _, hX, h3,
    h4.congr rfl (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ _ _ => rfl) fun k => k.elim) (Sum.rec (fun _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ _ => rfl) fun k => k.elim),
    h5.congr rfl (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ _ _ => rfl) fun k => k.elim) (Sum.rec (fun _ _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ _ => rfl) fun k => k.elim)⟩

end FurtherProofs.Orbifold
