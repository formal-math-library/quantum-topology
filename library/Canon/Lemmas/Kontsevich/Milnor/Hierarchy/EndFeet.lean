/-
Chord diagrams with located feet and no foot on the extra strand.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Keyed
import Canon.Lemmas.Kontsevich.Milnor.WordFeet

/-!
# Located chords without a foot on the extra strand

A chord diagram on `m` strands and the extra strand `*` whose feet all lie on the strands is the
image of a chord diagram on the `m` strands.  For the classes of the diagrams given by lists of
feet (`Kontsevich.Milnor.legsClass`) and by keys (`Kontsevich.Milnor.keyedClass`) this reads:

* `legsClass_eq_emb_ofFeet`: if the lists of the strands are the lists `W` of a feet code, up to
  a renaming of the chords, and the list of `*` is empty, the class is the image of the class of
  the diagram of `W`;
* `keyedClass_eq_emb_ofFeet`: the same for a located family of chords;
* `keyedClass_eq_emb_ofFeet_wordFeet`: if the feet of a located family of chords are the feet of
  a word of pairs of different edges of a string picture, on the strands of their edges, and
  the keys order the feet of each strand as they are met along the strand, the class is the
  image of the class of the diagram of the word.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi TangleDiagram stringLinkIntegral

variable {m d : ℕ} {ι K : Type} [Fintype ι] [DecidableEq ι] [LinearOrder K]

/-- A chord diagram given by lists of feet on `m` strands and the extra strand `*`, with no foot
on `*`, whose lists on the strands are those of a feet code `W` after a renaming `g` of the
feet that respects the chords: its class is the image of the class of the diagram of `W`. -/
theorem legsClass_eq_emb_ofFeet (g : ι × Bool ≃ Fin d × Bool)
    (hg : ∀ x, g (otherFoot x) = otherFoot (g x)) {site : ι × Bool → Fin m ⊕ Unit}
    {ls : Fin m ⊕ Unit → List (ι × Bool)} (h : IsLegsOf site ls)
    {W : Fin m → List (Fin d × Bool)} (hW : ∀ i, (ls (Sum.inl i)).map g = W i)
    (hstar : ls (Sum.inr ()) = []) :
    legsClass ℂ (Forest.starKinds m) ls = Forest.emb ℂ m (ofFeet W) := by
  have hmemW : ∀ i f, f ∈ W i ↔ site (g.symm f) = Sum.inl i := by
    intro i f
    rw [← hW i, List.mem_map, ← h.mem]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [Equiv.symm_apply_apply]
    · intro hx
      exact ⟨g.symm f, hx, Equiv.apply_symm_apply _ _⟩
  have hcode : IsFeetCode W := by
    refine ⟨fun i => ?_, fun i i' hii' => ?_, fun f => ?_⟩
    · rw [← hW i]
      exact (h.nodup _).map g.injective
    · rw [List.disjoint_left]
      intro f hf hf'
      exact hii' (Sum.inl_injective (((hmemW i f).mp hf).symm.trans ((hmemW i' f).mp hf')))
    · rcases hs : site (g.symm f) with i | u
      · exact ⟨i, (hmemW i f).mpr hs⟩
      · have : g.symm f ∈ ls (Sum.inr ()) := (h.mem _ _).mpr hs
        rw [hstar] at this
        simp at this
  unfold ofFeet
  rw [dif_pos hcode, Forest.emb_of, legsClass_eq _ h]
  refine TangleSpace.of_iso (Iso.of_pair (D := (feetDiagram W hcode).addStar) (E := legsDiagram h)
    (Equiv.refl (Fin 0)) g.symm ?_ fun s => ?_)
  · rintro (⟨v, _⟩ | (f : Fin d × Bool))
    · exact v.elim0
    · have hf : otherFoot (g.symm f) = g.symm (otherFoot f) := by
        rw [Equiv.eq_symm_apply, hg, Equiv.apply_symm_apply]
      exact congrArg Sum.inr hf
  · refine SiteKind.SameLegs.of_eq _ ?_
    rcases s with i | u
    · change ls (Sum.inl i) = ((feetDiagram W hcode).addStar.legs (Sum.inl i)).map g.symm
      rw [addStar_legs_inl]
      change ls (Sum.inl i) = (W i).map g.symm
      rw [← hW i, List.map_map, Equiv.symm_comp_self, List.map_id]
    · change ls (Sum.inr u) = ((feetDiagram W hcode).addStar.legs (Sum.inr u)).map g.symm
      rw [addStar_legs_inr]
      exact hstar

/-- A located family of chords on `m` strands and the extra strand `*`, with no foot on `*`,
whose feet on the strands, by increasing key, are the lists of a feet code `W` after a renaming
`g` of the feet that respects the chords: its class is the image of the class of the diagram of
`W`. -/
theorem keyedClass_eq_emb_ofFeet (g : ι × Bool ≃ Fin d × Bool)
    (hg : ∀ x, g (otherFoot x) = otherFoot (g x)) {site : ι × Bool → Fin m ⊕ Unit}
    {key : ι × Bool → K} {W : Fin m → List (Fin d × Bool)}
    (hW : ∀ i, (keyedLegs site key (Sum.inl i)).map g = W i)
    (hstar : ∀ x, site x ≠ Sum.inr ()) :
    keyedClass ℂ (Forest.starKinds m) site key = Forest.emb ℂ m (ofFeet W) := by
  refine legsClass_eq_emb_ofFeet g hg (isLegsOf_keyedLegs site key) hW ?_
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  exact hstar x (mem_keyedLegs.mp hx)

/-- A located family of chords whose feet are the feet of a word `w` of pairs of different edges
of a string picture, each on the strand of its edge, with keys that order the feet of each
strand as they are met along the strand: its class is the image of the class of the chord
diagram of the word. -/
theorem keyedClass_eq_emb_ofFeet_wordFeet (M : StringPicture m)
    {w : Fin d → Fin M.c × Fin M.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    (g : ι × Bool ≃ Fin d × Bool) (hg : ∀ x, g (otherFoot x) = otherFoot (g x))
    {site : ι × Bool → Fin m ⊕ Unit} {key : ι × Bool → K} (hkey : KeyInj site key)
    (hsite : ∀ x, site x = Sum.inl (M.strand (M.footEdge w (g x))))
    (hord : ∀ x y, site x = site y → key x < key y → M.FootLT w (g x) (g y)) :
    keyedClass ℂ (Forest.starKinds m) site key = Forest.emb ℂ m (ofFeet (M.wordFeet w)) := by
  refine keyedClass_eq_emb_ofFeet g hg (fun i => ?_) fun x hx => ?_
  · refine congrFun (StringPicture.eq_wordFeet hw
      (W := fun i => (keyedLegs site key (Sum.inl i)).map g) (fun i f => ?_) fun i => ?_) i
    · rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Sum.inl_injective ((hsite x).symm.trans (mem_keyedLegs.mp hx))
      · intro hf
        refine ⟨g.symm f, mem_keyedLegs.mpr ?_, Equiv.apply_symm_apply _ _⟩
        rw [hsite, Equiv.apply_symm_apply, hf]
    · rw [List.pairwise_map]
      exact (pairwise_lt_keyedLegs hkey (Sum.inl i)).imp_of_mem fun {x y} hx hy hxy =>
        hord x y ((mem_keyedLegs.mp hx).trans (mem_keyedLegs.mp hy).symm) hxy
  · rw [hsite] at hx
    exact Sum.inl_ne_inr hx

end Milnor

end Kontsevich

end
