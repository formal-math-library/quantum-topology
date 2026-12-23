/-
Certificates for and against the link homotopy of two polygonal links.
-/
import Canon.Lemmas.LinkHomotopy.Decide.ClosureCode
import Canon.Lemmas.LinkHomotopy.Decide.CodeGrid
import Canon.Lemmas.LinkHomotopy.Decide.GroupTable
import Canon.Lemmas.LinkHomotopy.Decide.MoveBridge
import Canon.Lemmas.LinkHomotopy.Markov.Invariance
import Canon.Lemmas.LinkHomotopy.Markov.Surjective
import Canon.Lemmas.LinkHomotopy.Markov.Systems

/-!
# The two certificates

A link homotopy of polygonal links is certified on the grid.  Its absence is certified by two
words, grid link homotopies of the links to the closures of the words, and tables that separate
the two words.  For any input one of the two exists, or the input is no pair of links.

## Main definitions and results

* `LinkHomotopy.Homotopes`, `LinkHomotopy.Refutes`.
* `LinkHomotopy.Refutes.not_linkHomotopic`, `LinkHomotopy.exists_refutes`.
-/

open Set Function
open Knot (RationalVertexList)
open Knot.PolygonCode (components)
open DiscStringLink (openDisc centres HomotopyClass)

noncomputable section

namespace LinkHomotopy

/-- The certificate shows a link homotopy of the links of two lists of codes. -/
def Homotopes (z : Certificate) (L L' : List RationalVertexList) : Prop :=
  Certifies z (toGrid (L ++ L') L) (toGrid (L ++ L') L')

/-- The data against a link homotopy: two words, two grid certificates and tables. -/
abbrev Refutation : Type := (List Letter × Certificate) × (List Letter × Certificate) × Table

/-- The data refute a link homotopy of `n` components. -/
def Refutes (n : ℕ) (L L' : List RationalVertexList) (c : Refutation) : Prop :=
  ValidWord n c.1.1 ∧ ValidWord n c.2.1.1 ∧ Homotopes c.1.2 L (closureCode n c.1.1) ∧
    Homotopes c.2.1.2 L' (closureCode n c.2.1.1) ∧ c.2.2.Separates n c.1.1 c.2.1.1

variable {n : ℕ}

/-- Disjoint polygonal components are link-homotopic to themselves. -/
theorem linkHomotopic_components_self {L : List RationalVertexList}
    (h : ∀ i j, i ≠ j → ∀ s t, components n L i s ≠ components n L j t) :
    Knot.LinkHomotopic (components n L) (components n L) := by
  refine Knot.LinkHomotopic.refl (fun i => ?_) (fun i θ => ?_) h
  · rw [components, curve_eq_closedPoly]
    exact continuous_closedPoly _
  · rw [components, curve_eq_closedPoly]
    exact closedPoly_add_two_pi _ θ

/-- The closing codes of a word are pairwise disjoint. -/
theorem linkHomotopic_closureCode_self {w : List Letter} (hw : ValidWord (n + 1) w) :
    Knot.LinkHomotopic (components (n + 1) (closureCode (n + 1) w))
      (components (n + 1) (closureCode (n + 1) w)) := by
  obtain ⟨γ, -, h⟩ := linkHomotopic_closureCode hw
  exact linkHomotopic_components_self fun i j hij s t e =>
    h.left_props.2.2 i j hij s t (congrArg spaceToSphere e)

/-- String links with one class have link-homotopic closures. -/
theorem linkHomotopic_closure_of_classEquiv {p : Fin n ↪ openDisc} {γ δ : DiscStringLink p}
    (h : classEquiv p (.mk γ) = classEquiv p (.mk δ)) :
    Knot.LinkHomotopic γ.closure δ.closure := by
  rw [classEquiv_mk, classEquiv_mk, ConfigClass.mk_eq_mk_iff] at h
  simpa only [Config.closure_ofDisc] using Config.linkHomotopic_closure h

/-- Closures over the rational points are link-homotopic exactly when a move carries one class to
the other. -/
theorem linkHomotopic_closure_iff_moveGroup (γ γ' : DiscStringLink (stdPoints (n + 1))) :
    Knot.LinkHomotopic γ.closure γ'.closure ↔ ∃ π ∈ moveGroup (onCircle_stdPoints (n + 1)),
      π (classEquiv _ (.mk γ)) = classEquiv _ (.mk γ') := by
  have hα := fun i => (onCircle_stdPoints (n + 1)).isEscapeArc_radialArc i
  rw [← reflTransGen_isMove_iff]
  constructor
  · intro h
    have h' := Star.moves_of_linkHomotopic hα (c := Config.ofDisc γ) (c' := Config.ofDisc γ')
      (by rwa [Config.closure_ofDisc, Config.closure_ofDisc])
    simpa [Moves, ← classEquiv_mk] using h'
  · intro h
    generalize hy : HomotopyClass.mk γ' = y at h
    induction h generalizing γ' with
    | refl => exact linkHomotopic_closure_of_classEquiv (congrArg (classEquiv _) hy.symm)
    | @tail z y _ hmove ih =>
      subst hy
      obtain ⟨δ, rfl⟩ := z.exists_mk_eq
      exact (ih δ rfl).trans (linkHomotopic_closure_of_isMove hα hmove)

/-- **A refutation is correct.** -/
theorem Refutes.not_linkHomotopic {L L' : List RationalVertexList} {c : Refutation}
    (h : Refutes (n + 1) L L' c) (hL : L.length = n + 1) (hL' : L'.length = n + 1) :
    ¬ Knot.LinkHomotopic (components (n + 1) L) (components (n + 1) L') := by
  obtain ⟨hw, hw', hz, hz', hT⟩ := h
  intro hLL
  obtain ⟨γ, hγ, hC⟩ := linkHomotopic_closureCode hw
  obtain ⟨γ', hγ', hC'⟩ := linkHomotopic_closureCode hw'
  have e := (linkHomotopic_components_iff hL (length_closureCode _ _)).2 ⟨_, hz⟩
  have e' := (linkHomotopic_components_iff hL' (length_closureCode _ _)).2 ⟨_, hz'⟩
  have hCC := ((e.symm.trans hLL).trans e').map continuous_spaceToSphere spaceToSphere_injective
  obtain ⟨π, hπ, hππ⟩ :=
    (linkHomotopic_closure_iff_moveGroup γ γ').1 ((hC.symm.trans hCC).trans hC')
  exact hT.sound hw hw' hπ (by rw [← hγ, hππ, hγ'])

/-- A link is link-homotopic to the closure of a word, by a certificate. -/
theorem exists_word {L : List RationalVertexList} (hL : L.length = n + 1)
    (hd : ∀ i j, i ≠ j → ∀ s t, components (n + 1) L i s ≠ components (n + 1) L j t) :
    ∃ w, ValidWord (n + 1) w ∧
      Knot.LinkHomotopic (components (n + 1) L) (components (n + 1) (closureCode (n + 1) w)) ∧
        ∃ z, Homotopes z L (closureCode (n + 1) w) := by
  have hs := linkHomotopic_components_self hd
  obtain ⟨hc, hp, hdd⟩ := (hs.map continuous_spaceToSphere spaceToSphere_injective).left_props
  obtain ⟨γ, hγ⟩ := exists_closure_linkHomotopic (stdPoints (n + 1)) _ hc hp hdd
  obtain ⟨w, hw, hval⟩ :=
    exists_validWord (onCircle_stdPoints (n + 1)) (classEquiv _ (HomotopyClass.mk γ))
  obtain ⟨δ, hδ, hC⟩ := linkHomotopic_closureCode hw
  have h : Knot.LinkHomotopic (components (n + 1) L)
      (components (n + 1) (closureCode (n + 1) w)) :=
    (linkHomotopic_spaceToSphere_iff hs (linkHomotopic_closureCode_self hw)).1
      ((hγ.trans (linkHomotopic_closure_of_classEquiv (hval.symm.trans hδ.symm))).trans hC.symm)
  exact ⟨w, hw, h, (linkHomotopic_components_iff hL (length_closureCode _ _)).1 h⟩

/-- **Refutations exist.**  Two links that are not link-homotopic are refuted. -/
theorem exists_refutes {L L' : List RationalVertexList} (hL : L.length = n + 1) (hL' : L'.length = n + 1)
    (hd : ∀ i j, i ≠ j → ∀ s t, components (n + 1) L i s ≠ components (n + 1) L j t)
    (hd' : ∀ i j, i ≠ j → ∀ s t, components (n + 1) L' i s ≠ components (n + 1) L' j t)
    (h : ¬ Knot.LinkHomotopic (components (n + 1) L) (components (n + 1) L')) :
    ∃ c, Refutes (n + 1) L L' c := by
  obtain ⟨w, hw, hLC, z, hz⟩ := exists_word hL hd
  obtain ⟨w', hw', hLC', z', hz'⟩ := exists_word hL' hd'
  have hsep : ∀ π ∈ moveGroup (onCircle_stdPoints (n + 1)),
      π (wordValue (gen (stdPoints (n + 1))) w) ≠ wordValue (gen (stdPoints (n + 1))) w' := by
    intro π hπ e
    obtain ⟨γ, hγ, hC⟩ := linkHomotopic_closureCode hw
    obtain ⟨γ', hγ', hC'⟩ := linkHomotopic_closureCode hw'
    have hcl := (linkHomotopic_closure_iff_moveGroup γ γ').2 ⟨π, hπ, by rw [hγ, hγ', e]⟩
    have hCC := (linkHomotopic_spaceToSphere_iff (linkHomotopic_closureCode_self hw)
      (linkHomotopic_closureCode_self hw')).1 ((hC.trans hcl).trans hC'.symm)
    exact h ((hLC.trans hCC).trans hLC'.symm)
  obtain ⟨T, hT⟩ := exists_table_separates hw hw' hsep
  exact ⟨((w, z), (w', z'), T), hw, hw', hz, hz', hT⟩

end LinkHomotopy

end
