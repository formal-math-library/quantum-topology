/-
The moves on gluings with marked vertices.
-/
import Canon.Lemmas.Links2.Proofs.GluingMoves.FourMoves
import Canon.Lemmas.Links2.Proofs.GluingPatch.BipyramidReplacement
import Canon.Lemmas.Topology.TetrahedralGluing.ConeArching
import Canon.Lemmas.Topology.TetrahedralGluing.IteratedArching
import Canon.Lemmas.Topology.TetrahedralGluing.RootedMoves

/-!
# The moves on gluings with marked vertices

The proofs carry a set of marked vertices along the moves on gluings of tetrahedra, and they make
1–4 moves only next to another tetrahedron.  Apart from the marked vertices the steps are the
official four moves and isomorphisms.  Without marked vertices two gluings of several tetrahedra are
equivalent in the proofs exactly when they are officially, although an official sequence of moves
may pass through a single tetrahedron.

## Main statements

* `Published2.Links.GluingMoves.exists_rootedStep_iff`: the steps.
* `Published2.Links.GluingMoves.rootedEquivalent_iff`: the equivalence.
-/

open Equiv TetrahedralGluing Published2.GluingMoves

namespace Published2.Links.GluingMoves

variable {σ σ' σ'' : Type} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'}
  {N : TetrahedralGluing σ''}

/-! ### The steps -/

/-- A tetrahedron among several has surroundings. -/
theorem nonempty_of_isIso [Nontrivial σ] {τ : Type} {C : Context τ (Fin 4)}
    (h : K.IsIso (Patch.tetrahedron.assemble C)) : Nonempty τ := by
  have := h.choose.symm.nontrivial
  by_contra hτ
  have := not_nonempty_iff.1 hτ
  exact not_subsingleton _ (Equiv.emptySum τ (Fin 1)).subsingleton

/-- **The steps of the proofs.**  Two gluings of several tetrahedra are, up to isomorphism, the two
sides of a step of gluings with marked vertices exactly when they are isomorphic or differ by one of
the official four moves. -/
theorem exists_rootedStep_iff [Nontrivial σ] [Nontrivial σ'] :
    (∃ X Y : Rooted, (RootedStep X Y ∨ RootedStep Y X) ∧ K.IsIso X.2.1 ∧ L.IsIso Y.2.1) ↔
      K.IsIso L ∨ IsBistellarMove K L := by
  simp only [IsBistellarMove, ← isOneFourMove_iff, GluingPatch.isTwoThreeMove_iff_assemble]
  constructor
  · rintro ⟨X, Y, h | h, hK, hL⟩
    · cases h with
      | relabel K' S e π => exact .inl (hK.trans ((isIso_relabel K' e π).trans hL.symm))
      | move C S => exact .inr (.inr (.inr (.inl ⟨_, C, hK, hL⟩)))
      | cone C S => exact .inr (.inl ⟨_, C, hK, hL⟩)
    · cases h with
      | relabel K' S e π => exact .inl (hK.trans ((isIso_relabel K' e π).symm.trans hL.symm))
      | move C S => exact .inr (.inr (.inr (.inr ⟨_, C, hL, hK⟩)))
      | cone C S => exact .inr (.inr (.inl ⟨_, C, hL, hK⟩))
  · rintro (h | ⟨τ, C, hK, hL⟩ | ⟨τ, C, hL, hK⟩ | ⟨τ, C, hK, hL⟩ | ⟨τ, C, hL, hK⟩)
    · obtain ⟨e, π, rfl⟩ := h.exists_relabel_eq
      exact ⟨_, _, .inl (.relabel K ∅ e π), .refl _, .refl _⟩
    · have := nonempty_of_isIso hK
      exact ⟨_, _, .inl (.cone C ∅), hK, hL⟩
    · have := nonempty_of_isIso hL
      exact ⟨_, _, .inr (.cone C ∅), hK, hL⟩
    · exact ⟨_, _, .inl (.move C ∅), hK, hL⟩
    · exact ⟨_, _, .inr (.move C ∅), hK, hL⟩

/-! ### The equivalence -/

/-- Isomorphic gluings without marked vertices are equivalent in the proofs. -/
theorem rootedEquivalent_of_isIso (h : K.IsIso L) : RootedEquivalent ⟨σ, K, ∅⟩ ⟨σ', L, ∅⟩ := by
  obtain ⟨e, π, rfl⟩ := h.exists_relabel_eq
  exact .rel _ _ (by simpa using RootedStep.relabel K ∅ e π)

/-- Gluings without marked vertices that differ by a 2–3 move are equivalent in the proofs. -/
theorem rootedEquivalent_of_isTwoThreeMove (h : K.IsTwoThreeMove L) :
    RootedEquivalent ⟨σ, K, ∅⟩ ⟨σ', L, ∅⟩ := by
  obtain ⟨τ, C, hK, hL⟩ := (GluingPatch.isTwoThreeMove_iff_assemble K L).1 h
  exact .trans _ _ _ (rootedEquivalent_of_isIso hK) (.trans _ _ _
    (.rel _ _ (by simpa using RootedStep.move C ∅)) (.symm _ _ (rootedEquivalent_of_isIso hL)))

/-- Gluings without marked vertices that differ by a 1–4 move at one of several tetrahedra are
equivalent in the proofs. -/
theorem rootedEquivalent_of_isOneFourMove [Nontrivial σ] (h : K.IsOneFourMove L) :
    RootedEquivalent ⟨σ, K, ∅⟩ ⟨σ', L, ∅⟩ := by
  obtain ⟨τ, C, hK, hL⟩ := h
  have := nonempty_of_isIso hK
  exact .trans _ _ _ (rootedEquivalent_of_isIso hK) (.trans _ _ _
    (.rel _ _ (by simpa using RootedStep.cone C ∅)) (.symm _ _ (rootedEquivalent_of_isIso hL)))

/-- The gluings that arise from a single tetrahedron by a 1–4 move are isomorphic. -/
theorem isIso_of_isOneFourMove [Subsingleton σ] (h : K.IsOneFourMove L) (h' : K.IsOneFourMove N) :
    L.IsIso N := by
  obtain ⟨τ, C, hK, hL⟩ := h
  obtain ⟨τ', C', hK', hN⟩ := h'
  refine hL.trans (IsIso.trans ?_ hN.symm)
  obtain ⟨e, π, he⟩ := (hK.symm.trans hK').exists_relabel_eq
  have hτ : Subsingleton (τ ⊕ Fin 1) := hK.choose.symm.subsingleton
  have hτ' : Subsingleton (τ' ⊕ Fin 1) := hK'.choose.symm.subsingleton
  have : IsEmpty τ := ⟨fun t => Sum.inl_ne_inr (hτ.elim (.inl t) (.inr 0))⟩
  have : IsEmpty τ' := ⟨fun t => Sum.inl_ne_inr (hτ'.elim (.inl t) (.inr 0))⟩
  let g : τ ≃ τ' := equivOfIsEmpty τ τ'
  let s : Perm (Fin 4) := π (.inr 0)
  have hs : π = Sum.elim (fun _ => 1) fun _ => s := funext fun x => by
    rcases x with t | i
    exacts [isEmptyElim t, congrArg π (Subsingleton.elim _ _)]
  have h := (Patch.isCarriedTo_tetrahedron s).relabel_assemble (Patch.cornerFrame_three s) C g
    fun _ => 1
  rw [← hs, Subsingleton.elim (g.sumCongr (.refl (Fin 1))) e, he] at h
  rw [Patch.tetrahedron.assemble_injective h]
  exact (Patch.isCarriedTo_coneTetrahedra s).isIso_assemble (Patch.cornerFrame_three s) C g
    fun _ => 1

/-- Both gluings of a 2–3 move have several tetrahedra. -/
theorem nontrivial_of_isTwoThreeMove (h : K.IsTwoThreeMove L) : Nontrivial σ ∧ Nontrivial σ' := by
  obtain ⟨τ, C, ⟨e, -⟩, ⟨f, -⟩⟩ := (GluingPatch.isTwoThreeMove_iff_assemble K L).1 h
  have : Nontrivial (τ ⊕ Fin 2) := Sum.inr_injective.nontrivial
  have : Nontrivial (τ ⊕ Fin 3) := Sum.inr_injective.nontrivial
  exact ⟨e.nontrivial, f.nontrivial⟩

/-- After a 1–4 move there are several tetrahedra. -/
theorem nontrivial_of_isOneFourMove (h : K.IsOneFourMove L) : Nontrivial σ' := by
  obtain ⟨τ, C, -, ⟨f, -⟩⟩ := h
  have : Nontrivial (τ ⊕ Fin 4) := Sum.inr_injective.nontrivial
  exact f.nontrivial

/-- The official equivalence implies that of the proofs.  Where the moves pass through a single
tetrahedron, the gluings before and after it are isomorphic. -/
theorem rootedEquivalent_of_fourMoveEquivalent [Nontrivial σ] [Nontrivial σ']
    (h : K.FourMoveEquivalent L) : RootedEquivalent ⟨σ, K, ∅⟩ ⟨σ', L, ∅⟩ := by
  suffices key : ∀ Y : Σ ρ : Type, TetrahedralGluing ρ,
      Relation.ReflTransGen FourMoveStep ⟨σ, K⟩ Y → ∀ (ρ : Type) [Nontrivial ρ]
        (N : TetrahedralGluing ρ), N.IsIso Y.2 ∨ Y.2.IsOneFourMove N →
          RootedEquivalent ⟨σ, K, ∅⟩ ⟨ρ, N, ∅⟩ from key ⟨σ', L⟩ h σ' L (.inl (.refl L))
  intro Y hY
  induction hY with
  | refl =>
    rintro ρ _ N (h | h)
    exacts [rootedEquivalent_of_isIso h.symm, rootedEquivalent_of_isOneFourMove h]
  | @tail X Y _ hXY ih =>
    intro ρ _ N hN
    rcases subsingleton_or_nontrivial Y.1 with hY | hY
    · have hN : Y.2.IsOneFourMove N :=
        hN.resolve_left fun ⟨e, _⟩ => not_subsingleton ρ e.subsingleton
      rcases hXY with (h | h | h) | h | h
      · exact absurd hY (not_subsingleton_iff_nontrivial.2 (nontrivial_of_isTwoThreeMove h).2)
      · exact absurd hY (not_subsingleton_iff_nontrivial.2 (nontrivial_of_isTwoThreeMove h).1)
      · obtain ⟨τ, C, hK, hL⟩ := hN
        exact ih ρ N (.inr ⟨τ, C, h.trans hK, hL⟩)
      · exact absurd hY (not_subsingleton_iff_nontrivial.2 (nontrivial_of_isOneFourMove h))
      · exact ih ρ N (.inl (isIso_of_isOneFourMove hN h))
    · have h : RootedEquivalent ⟨σ, K, ∅⟩ ⟨Y.1, Y.2, ∅⟩ := by
        rcases hXY with (h | h | h) | h | h
        · have := (nontrivial_of_isTwoThreeMove h).1
          exact .trans _ _ _ (ih X.1 X.2 (.inl (.refl _))) (rootedEquivalent_of_isTwoThreeMove h)
        · have := (nontrivial_of_isTwoThreeMove h).2
          exact .trans _ _ _ (ih X.1 X.2 (.inl (.refl _)))
            (.symm _ _ (rootedEquivalent_of_isTwoThreeMove h))
        · exact ih Y.1 Y.2 (.inl h.symm)
        · exact ih Y.1 Y.2 (.inr h)
        · have := nontrivial_of_isOneFourMove h
          exact .trans _ _ _ (ih X.1 X.2 (.inl (.refl _)))
            (.symm _ _ (rootedEquivalent_of_isOneFourMove h))
      exact .trans _ _ _ h (hN.elim (fun h => rootedEquivalent_of_isIso h.symm)
        rootedEquivalent_of_isOneFourMove)

/-- Gluings with marked vertices that are equivalent in the proofs are officially equivalent. -/
theorem isBistellarEquivalent_of_rootedEquivalent {X Y : Rooted} (h : RootedEquivalent X Y) :
    IsBistellarEquivalent X.2.1 Y.2.1 := by
  rw [← fourMoveEquivalent_iff]
  induction h with
  | rel X Y h =>
    cases h with
    | relabel K S e π => exact .of_isIso (isIso_relabel K e π)
    | move C S =>
      exact .of_move ((GluingPatch.isTwoThreeMove_iff_assemble _ _).2 ⟨_, C, .refl _, .refl _⟩)
    | cone C S => exact .of_oneFour ⟨_, C, .refl _, .refl _⟩
  | refl X => exact .refl _
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

/-- **The equivalence of the proofs.**  Two gluings of several tetrahedra without marked vertices
are equivalent in the proofs exactly when the official four moves and isomorphisms join them. -/
theorem rootedEquivalent_iff [Nontrivial σ] [Nontrivial σ'] :
    RootedEquivalent ⟨σ, K, ∅⟩ ⟨σ', L, ∅⟩ ↔ IsBistellarEquivalent K L :=
  ⟨isBistellarEquivalent_of_rootedEquivalent,
    fun h => rootedEquivalent_of_fourMoveEquivalent (fourMoveEquivalent_iff.2 h)⟩

end Published2.Links.GluingMoves
