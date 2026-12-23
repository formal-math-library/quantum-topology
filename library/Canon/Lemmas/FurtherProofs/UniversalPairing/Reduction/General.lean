/-
From connected manifolds to all manifolds bounded by a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Additive
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Closed
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.ComponentNumber
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Decides

/-!
# Connected manifolds suffice

A chain of additive functions which decides connected manifolds with the same kernel decides all
manifolds with the same kernel, with the number of components before it and the pairs of components
which are the reverse of each other after it.

## Main definitions and results

* `UniversalPairing.IsAdditive`: additive functions which do not see the orientation.
* `UniversalPairing.decides_of_sameKernel`.
-/

open Set BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

/-- The function is additive for disjoint unions and does not see the orientation. -/
structure IsAdditive {n : ℕ} (c : DiffeoClass n → ℝ) : Prop where
  /-- Values of disjoint unions. -/
  disjointUnion : ∀ P Q, c (P.disjointUnion Q) = c P + c Q
  /-- Values of reversed manifolds. -/
  reverse : ∀ P, c P.reverse = c P

/-- Sums over the components. -/
theorem isAdditive_componentSum {n : ℕ} {g : DiffeoClass n → ℝ} (hg : ∀ P, g P.reverse = g P) :
    IsAdditive (componentSum g) :=
  ⟨componentSum_disjointUnion g, componentSum_reverse hg⟩

/-- The number of components. -/
theorem isAdditive_componentNumber {n : ℕ} : IsAdditive fun P : DiffeoClass n =>
    (componentNumber P : ℝ) := by
  rw [← funext (componentSum_one (n := n))]
  exact isAdditive_componentSum fun _ => rfl

section

variable {ι : Type*} {n : ℕ} {f : DiffeoClass n → ℝ} {c : ι → DiffeoClass n → ℝ}

/-- A longer chain. -/
theorem isAdditive_prepend (hf : IsAdditive f) (hc : ∀ i, IsAdditive (c i)) :
    ∀ i, IsAdditive (prepend f c i)
  | ⊥ => hf
  | (i : ι) => hc i

/-- A longer chain. -/
theorem isAdditive_append (hc : ∀ i, IsAdditive (c i)) (hf : IsAdditive f) :
    ∀ i, IsAdditive (append c f i)
  | ⊤ => hf
  | (i : ι) => hc i

end

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S} {ι : Type*} [LinearOrder ι]
  [WellFoundedLT ι] {c : ι → DiffeoClass (m + 1) → ℝ}

/-- The chain for manifolds without closed components. -/
theorem decides_of_exists_mem (hc : ∀ i, IsAdditive (c i))
    (H : ∀ {S : ClosedOrientedManifold m} {A B : SigmaManifold S} [Nonempty S.carrier]
      [ConnectedSpace A.carrier] [ConnectedSpace B.carrier], SameKernel A B → Decides c A B)
    (hA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (hB : ∀ y, ∃ p, B.boundaryMap p ∈ connectedComponent y) (h : SameKernel A B) :
    Decides (prepend (fun P => (componentNumber P : ℝ)) c) A B := by
  obtain ⟨h1, h2⟩ := defect_componentNumber hA hB
  refine decides_prepend h1 fun h0 => ?_
  obtain ⟨a, b, s, ha, hb, hs, hka, hkb⟩ := exists_connected_parts (h2 h0) hA hB
  refine decides_of_part ha hb (fun i => additive_empty (hc i).disjointUnion)
    (fun i => (hc i).disjointUnion) fun k => ?_
  have : Nonempty (closedPart S s k).carrier := (hs k).elim fun p hp => ⟨⟨p, hp⟩⟩
  have : ConnectedSpace (part A a s ha k).carrier := isConnected_iff_connectedSpace.1 (hka k)
  have : ConnectedSpace (part B b s hb k).carrier := isConnected_iff_connectedSpace.1 (hkb k)
  exact H (h.part ha hb k)

/-- **Connected manifolds suffice.** -/
theorem decides_of_sameKernel (hc : ∀ i, IsAdditive (c i))
    (H : ∀ {S : ClosedOrientedManifold m} {A B : SigmaManifold S} [Nonempty S.carrier]
      [ConnectedSpace A.carrier] [ConnectedSpace B.carrier], SameKernel A B → Decides c A B)
    (h : SameKernel A B) :
    Decides (append (prepend (fun P => (componentNumber P : ℝ)) c) componentProduct) A B := by
  have H' := decides_of_exists_mem hc H (exists_mem_connectedComponent_seamPart A)
    (exists_mem_connectedComponent_seamPart B) h.seamPart
  have hd : ∀ i, defect (prepend (fun P => (componentNumber P : ℝ)) c i) (.mk A) (.mk B) =
      defect (prepend (fun P => (componentNumber P : ℝ)) c i) (.mk (seamPart A))
        (.mk (seamPart B)) := fun i =>
    have hi := isAdditive_prepend isAdditive_componentNumber hc i
    defect_seamPart (additive_empty hi.disjointUnion) hi.disjointUnion hi.reverse
  refine decides_append ?_ fun h0 =>
    defect_componentProduct (H'.2 fun i => (hd i).symm.trans (h0 i))
  simp only [hd]
  exact H'.1

end UniversalPairing
