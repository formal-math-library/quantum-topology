/-
Homomorphisms from the group of a knot to a dihedral group and Fox colourings.
-/
import Canon.Knot.HomCount
import Canon.Diagram.FoxColouring
import Canon.Diagram.Presents
import Canon.Lemmas.Braid.ArtinDihedral
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.FoxColouring
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.GroupTheory.DihedralThree
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.ClosedBraidPresentation
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Homomorphisms from a knot group to a dihedral group and Fox colourings

The group of a knot of the 3-sphere has `p` homomorphisms to the dihedral group `D_p` that send
the meridians to a rotation, and one homomorphism that sends the meridians to reflections for
each Fox colouring modulo `p` of a diagram of the knot.

By Alexander's theorem the knot is a closed braid, and after one stabilisation the word of the
braid is not empty.  The group of the knot is then presented by the Artin relators of the word,
the homomorphisms from this group to `D_p` are counted by the vectors that the Burau matrix of
the braid at `t = -1` fixes, and these vectors are the Fox colourings of the closure diagram of
the word.  All diagrams of one knot have the same number of Fox colourings, by Reidemeister's
theorem.

* `Knot.Link.exists_isClosedBraid_of_isDiagramOfSphere`: a knot of the 3-sphere with a diagram
  `P` is a closed braid of a nonempty word whose closure diagram has as many Fox colourings as
  `P`.
* `Knot.Link.homCount_dihedralGroup`: the number of homomorphisms to `D_p` is the number of Fox
  colourings modulo `p` plus `p`.
* `Knot.Link.homCount_perm_three`: the number of homomorphisms to the symmetric group on three
  letters is the number of Fox colourings modulo `3` plus `3`.
-/

open scoped Manifold

namespace Knot

open Diagram Metric

/-- A knot of the 3-sphere with a diagram `P` is isotopic to the image of a closed braid of a
nonempty word, and the closure diagram of the word has as many Fox colourings as `P`, for every
modulus.  (Alexander's theorem, one stabilisation, and Reidemeister's theorem.) -/
theorem Link.exists_isClosedBraid_of_isDiagramOfSphere
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      w ≠ [] ∧ Braid.IsClosedBraid w L ∧ K.IsotopicB L.toSphere ∧
        ∀ p : ℕ, (Braid.closureDiagram w).numFoxColourings p = P.numFoxColourings p := by
  obtain ⟨L, hKL, hPL⟩ := hP
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, w₀, L₀, -, hL₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- one more strand and one more crossing: the word is not empty
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1 + 1 - 1), i = Fin.last n := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂, hiso₂⟩ := hL₀.exists_isotopic_stabilised i (by simp [hi]) true
  have hiso : L₂.IsotopicB L := hiso₂.symm.trans (hiso₀.trans h01.symm)
  refine ⟨n + 1 + 1, _, L₂, by simp, hL₂,
    hKL.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm, fun p => ?_⟩
  obtain ⟨D, hD, L', h1, h2⟩ := hL₂.isDiagramOf
  have hd : (Braid.closureDiagram (w₀.map Braid.liftLetter ++ [(i, true)])).IsDiagramOf
      (Braid.closureOrientation _) L := ⟨D, hD, L', hiso.symm.trans h1, h2⟩
  exact (hd.reidemeisterEquivalent hPL).numFoxColourings_eq p

/-- The number of homomorphisms from the group of a knot of the 3-sphere to the dihedral group
`D_p` is `p` plus the number of Fox colourings modulo `p` of any diagram of the knot: `p`
homomorphisms send the meridians to a rotation, and the others send them to reflections whose
indices form a Fox colouring. -/
theorem Link.homCount_dihedralGroup (p : ℕ) [NeZero p]
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    K.homCount x (DihedralGroup p) = P.numFoxColourings p + p := by
  obtain ⟨n, w, L, hw, hL, hKL, hfox⟩ := Link.exists_isClosedBraid_of_isDiagramOfSphere hP
  obtain ⟨e⟩ := hL.nonempty_mulEquiv_presentedGroup_complement hw hKL x
  obtain ⟨f, hf, -⟩ := hL
  have hcyc : ∀ k, (Braid.strandPerm w).SameCycle (f 0) k := fun k => by
    obtain ⟨c, hc, -⟩ := hf k
    rwa [Subsingleton.elim c 0] at hc
  rw [← hfox p, Braid.numFoxColourings_closureDiagram, add_comm,
    ← Braid.card_monoidHom_artinPresented_dihedralGroup p w (f 0) hcyc]
  exact Nat.card_congr e.monoidHomCongrLeftEquiv.symm

/-- The number of homomorphisms from the group of a knot of the 3-sphere to the symmetric group
on three letters, which is the dihedral group `D₃`, is `3` plus the number of Fox colourings
modulo `3` of any diagram of the knot. -/
theorem Link.homCount_perm_three
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    K.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 := by
  obtain ⟨e⟩ := DihedralGroup.nonempty_mulEquiv_perm_three
  rw [← Link.homCount_dihedralGroup 3 K x hP]
  exact Nat.card_congr e.monoidHomCongrRightEquiv.symm

end Knot
