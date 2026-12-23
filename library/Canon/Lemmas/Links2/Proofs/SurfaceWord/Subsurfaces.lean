/-
Mapping classes of a part of a bordered surface, in the proofs and officially.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Window
import Canon.Lemmas.Links2.Proofs.SurfaceWord.Stabilizer

/-!
# Subsurfaces and the twists about bounding curves

The homomorphisms of the proofs that let a mapping class act on some neighbouring handles of a
larger surface, the others fixed, are the official maps of a subsurface, and the twists about the
curves round some handles are the official ones.

## Main results

* `Published2.Links.SurfaceWord.stabilizerEquiv_window`: any block of handles.
* `Published2.Links.SurfaceWord.stabilizerEquiv_addHandles`: the first handles.
* `Published2.Links.SurfaceWord.stabilizerEquiv_blockTwist`,
  `Published2.Links.SurfaceWord.blockTwistAut_eq`: the twists round some handles.
* `Published2.Links.SurfaceWord.stabilizerEquiv_handleTwist`: the twists round the first handles.
-/

open FiniteTypeFoundations
open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.JohnsonKernel (window place placeHandle window_gen_place window_eq)

namespace Published2.Links.SurfaceWord

open Published2.SurfaceWord

variable {p k g n : ℕ}

private theorem handles_eq_place (h : p + k ≤ g) : ⇑(handles h) = place h := by
  funext a
  rcases a with i | i <;> rfl

/-- **Subsurfaces.**  For every block of neighbouring handles the action of the mapping classes on
the block, with the other handles fixed, is the official map of the subsurface. -/
theorem stabilizerEquiv_window (h : p + k ≤ g) (α : wordStabilizer k) :
    stabilizerEquiv g (window h α) = subsurface h (stabilizerEquiv k α) := by
  have key (b : Fin g ⊕ Fin g) : (window h α).1 (FreeGroup.of b) =
      (subsurface h (stabilizerEquiv k α)).1 (FreeGroup.of b) := by
    by_cases hb : ∃ a, place h a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [window_gen_place, ← handles_eq_place, subsurface_of]
      rfl
    · refine Eq.trans ?_ (extendAut_of (handles h) α.1 ?_).symm
      · exact (JohnsonKernel.windowAut_of h _ _).trans
          (JohnsonKernel.windowImages_of_ne h _ fun a e => hb ⟨a, e⟩)
      · rwa [handles_eq_place]
  exact stabilizer_ext (fun j => key (.inl j)) fun j => key (.inr j)

/-- **Adding handles** is the official map of the subsurface of the first handles. -/
theorem stabilizerEquiv_addHandles (α : wordStabilizer g) :
    stabilizerEquiv (g + n) (MoritaCore.addHandles g n α) =
      subsurface (p := 0) (by omega) (stabilizerEquiv g α) := by
  rw [← stabilizerEquiv_window]
  have e : place (p := 0) (by omega : 0 + g ≤ g + n) = MoritaCore.inclusion g n :=
    funext fun a => by
      rcases a with i | i <;> simp [place, placeHandle, MoritaCore.inclusion] <;> rfl
  refine congrArg _ (window_eq _ (fun a => ?_) fun b hb => ?_).symm
  · rw [e, MoritaCore.coe_addHandles, MoritaCore.addHandlesAut_of]
    rcases a with i | i <;> simp [MoritaCore.addImages, MoritaCore.inclusion]
  · rw [e] at hb
    rw [MoritaCore.coe_addHandles, MoritaCore.addHandlesAut_of]
    rcases b with j | j <;> induction j using Fin.addCases with
    | left i => first | exact absurd rfl (hb (.inl i)) | exact absurd rfl (hb (.inr i))
    | right i => simp [MoritaCore.addImages]

/-- **The twists round some handles** are the official ones. -/
theorem stabilizerEquiv_blockTwist (h : p + k ≤ g) :
    stabilizerEquiv g (MoritaCore.blockTwist p k h) = boundingTwist h := by
  have e := JohnsonKernel.window_blockTwist h (q := 0) (r := k) (zero_add k).le
  simp only [add_zero] at e
  rw [← e, stabilizerEquiv_window]
  have key (a : Fin k ⊕ Fin k) : MoritaCore.blockTwistAut k 0 k (FreeGroup.of a) =
      MulAut.conj (SurfaceGroup.relator k) (FreeGroup.of a) := by
    have ha : 0 ≤ MoritaCore.handle a ∧ MoritaCore.handle a < 0 + k :=
      ⟨Nat.zero_le _, by rcases a with j | j <;> simp [MoritaCore.handle]⟩
    rw [MoritaCore.blockTwistAut_of, MoritaCore.blockImages, if_pos ha, MoritaCore.blockWord_self,
      MulAut.conj_apply]
    rfl
  exact congrArg (subsurface h) (stabilizer_ext (fun j => key (.inl j)) fun j => key (.inr j))

/-- **The twists round some handles**, as automorphisms of the free group, are the official ones. -/
theorem blockTwistAut_eq (h : p + k ≤ g) :
    MoritaCore.blockTwistAut g p k = (boundingTwist h).1 :=
  congrArg Subtype.val (stabilizerEquiv_blockTwist h)

/-- **The twists round the first handles** are the official ones. -/
theorem stabilizerEquiv_handleTwist :
    stabilizerEquiv (g + n) (MoritaCore.handleTwist g n) =
      boundingTwist (p := 0) (k := g) (by omega) := by
  rw [MoritaCore.handleTwist_eq_blockTwist, stabilizerEquiv_blockTwist]

end Published2.Links.SurfaceWord
