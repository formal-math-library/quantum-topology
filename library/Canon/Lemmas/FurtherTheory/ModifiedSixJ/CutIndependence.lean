/-
Modified 6j-symbols with at least one colour in the set of the modified dimension.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TetrahedralRotations

/-!
# Modified 6j-symbols with one colour in `I₀`

Let `d` be a function on a class `I₀` of colours such that any two cuts of the graph of a labelled
tetrahedron at colours in `I₀` give the same number, as for the trivalent-ambidextrous pairs of
Geer, Patureau-Mirand and Turaev. If at least one of the six colours is in `I₀`, then the modified
6j-symbol is the number of every such cut
(`TetrahedralLabelling.IsSymmetrized.cutValue_eq_modifiedSixJ`), in particular at each edge with
its colour in `I₀`, and it has the symmetries of the oriented tetrahedron.

For a pairwise ambidextrous family the assumption on the cuts holds when the six colours are
stable, so for every colour when the family has shifts.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  {I₀ : ObjectProperty C} {d : C → k} {L : TetrahedralLabelling C}

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Category.{v} C] in
/-- Every edge is carried from the one between `2` and `0` by one of the six rotations. -/
private theorem exists_mem_cutRotations (a b : Fin 4) (h : a ≠ b) :
    ∃ σ ∈ cutRotations, (σ.1 2 = a ∧ σ.1 0 = b) ∨ (σ.1 2 = b ∧ σ.1 0 = a) := by
  revert a b
  decide

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] in
/-- The edge that is cut has its colour in `I₀` when some edge has. -/
theorem edgeEnd_cutRotation (hI : ∃ a b h, I₀ (L.edgeEnd a b h).1) :
    I₀ ((L.relabel (L.cutRotation I₀)).edgeEnd 2 0 (vertex_ne rfl)).1 := by
  classical
  obtain ⟨a, b, h, hI⟩ := hI
  obtain ⟨σ, hσ, hab⟩ := exists_mem_cutRotations a b h
  obtain ⟨τ, hτ⟩ : ∃ τ, cutRotations.find? (fun σ => decide
      (I₀ (L.edgeEnd (σ.1 2) (σ.1 0) (σ.1.injective.ne (vertex_ne rfl))).1)) = some τ := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨σ, hσ, decide_eq_true ?_⟩)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hab
    · exact hI
    · rwa [L.edgeEnd_symm _ _ h]
  have hcut : L.cutRotation I₀ = τ := by simp [cutRotation, hτ]
  rw [hcut]
  exact of_decide_eq_true (List.find?_some hτ :)

variable {x : ∀ τ, L.multiplicitySpace τ}

/-- If any two cuts of the graph of a labelled tetrahedron at colours in `I₀` give the same number
and some edge has its colour in `I₀`, then each of these numbers is the modified 6j-symbol. -/
theorem IsSymmetrized.cutValue_eq_modifiedSixJ (hx : L.IsSymmetrized x)
    (hd : ∀ P P' : MarkedDrawing C, (L.tetrahedralGraph x).SameGraph P →
      (L.tetrahedralGraph x).SameGraph P' → I₀ P.edge.1 → I₀ P'.edge.1 →
        P.cutValue k d = P'.cutValue k d)
    (hI : ∃ a b h, I₀ (L.edgeEnd a b h).1) {P : MarkedDrawing C}
    (hP : (L.tetrahedralGraph x).SameGraph P) (hP₀ : I₀ P.edge.1) :
    P.cutValue k d = L.modifiedSixJ k I₀ d x :=
  hd _ _ hP (hx.sameGraph_relabel (L.cutRotation I₀)) hP₀ (edgeEnd_cutRotation hI)

/-- The modified 6j-symbol may be computed at any edge with its colour in `I₀`. -/
theorem IsSymmetrized.cutValue_relabel (hx : L.IsSymmetrized x)
    (hd : ∀ P P' : MarkedDrawing C, (L.tetrahedralGraph x).SameGraph P →
      (L.tetrahedralGraph x).SameGraph P' → I₀ P.edge.1 → I₀ P'.edge.1 →
        P.cutValue k d = P'.cutValue k d)
    (σ : alternatingGroup (Fin 4))
    (hσ : I₀ (L.edgeEnd (σ.1 2) (σ.1 0) (σ.1.injective.ne (vertex_ne rfl))).1) :
    ((L.relabel σ).tetrahedralGraph fun τ => x (σ * τ)).cutValue k d = L.modifiedSixJ k I₀ d x :=
  hx.cutValue_eq_modifiedSixJ hd ⟨_, _, _, hσ⟩ (hx.sameGraph_relabel σ) hσ

/-- The modified 6j-symbol of a labelling with at least one colour in `I₀` is invariant under the
rotations of the tetrahedron. -/
theorem IsSymmetrized.modifiedSixJ_relabel (hx : L.IsSymmetrized x)
    (hd : ∀ P P' : MarkedDrawing C, (L.tetrahedralGraph x).SameGraph P →
      (L.tetrahedralGraph x).SameGraph P' → I₀ P.edge.1 → I₀ P'.edge.1 →
        P.cutValue k d = P'.cutValue k d)
    (hI : ∃ a b h, I₀ (L.edgeEnd a b h).1) (σ : alternatingGroup (Fin 4)) :
    (L.relabel σ).modifiedSixJ k I₀ d (fun τ => x (σ * τ)) = L.modifiedSixJ k I₀ d x := by
  have hσ : (L.relabel σ).IsSymmetrized fun τ => x (σ * τ) := fun τ => hx (σ * τ)
  have hI' : ∃ a b h, I₀ ((L.relabel σ).edgeEnd a b h).1 := by
    obtain ⟨a, b, h, hab⟩ := hI
    refine ⟨σ.1.symm a, σ.1.symm b, σ.1.symm.injective.ne h, ?_⟩
    change I₀ (L.edgeEnd (σ.1 (σ.1.symm a)) (σ.1 (σ.1.symm b)) _).1
    simpa only [Equiv.apply_symm_apply] using hab
  exact hx.cutValue_eq_modifiedSixJ hd hI ((hx.sameGraph_relabel σ).trans
    (hσ.sameGraph_relabel ((L.relabel σ).cutRotation I₀))) (edgeEnd_cutRotation hI')

attribute [local instance] leftDualPairing edgePairing

omit [PivotalCategoryB C] [Preadditive C] [Linear k C] [Field k] in
private theorem apply_reverseIf {e : C × Bool} (hd : d e.1ᘁ = d e.1) (r : Bool) :
    d (reverseIf r e).1 = d e.1 := by
  cases r
  · rfl
  · exact hd

/-- The reversal of an edge keeps the number of a cut at a colour with the value of `d` at its
dual. -/
theorem cutValue_relabel_reverse (s : Sym2 (Fin 4)) (x : ∀ τ, L.multiplicitySpace τ)
    (ρ : alternatingGroup (Fin 4))
    (hd : d (L.edgeEnd (ρ.1 2) (ρ.1 0) (ρ.1.injective.ne (vertex_ne rfl))).1ᘁ =
      d (L.edgeEnd (ρ.1 2) (ρ.1 0) (ρ.1.injective.ne (vertex_ne rfl))).1) :
    (((L.reverse s).relabel ρ).tetrahedralGraph
        fun τ => L.reverseVectors s x (ρ * τ)).cutValue k d =
      ((L.relabel ρ).tetrahedralGraph fun τ => x (ρ * τ)).cutValue k d := by
  refine congrArg₂ (· * ·) (apply_reverseIf hd _) ?_
  refine (congrArg (TensorCat.endScalar k) (cutEnd_tetrahedralGraph _ _)).trans
    (Eq.trans ?_ (congrArg (TensorCat.endScalar k) (cutEnd_tetrahedralGraph _ _)).symm)
  exact (TensorCat.endScalar_eq_of_iso k
    (L.reverseEndIso s (ρ.1 2) (ρ.1 0) (ρ.1.injective.ne (vertex_ne rfl)))
    ((L.relabel ρ).tetraEnd_naturality ((L.reverse s).relabel ρ)
      (fun a b h => (L.reverseEndIso s (ρ.1 a) (ρ.1 b) (ρ.1.injective.ne h)).hom)
      (fun a b h => L.reverseEndIso_comp_evaluation s (ρ.1 a) (ρ.1 b) (ρ.1.injective.ne h))
      (x (ρ * frame 2)) (x (ρ * frame 1)) (x (ρ * frame 0)) (x (ρ * frame 3)))).symm

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling

namespace ModifiedTrace

open PivotalCategoryB TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  {A : ObjectProperty C} {d : C → k} {L : TetrahedralLabelling C} {x : ∀ τ, L.multiplicitySpace τ}
  [MonoidalPreadditive C] [MonoidalLinear k C] (h : IsPairwiseAmbidextrous k A d) (hA : HasShifts A)
  (hI : ∃ a b hab, A (L.edgeEnd a b hab).1) (hx : L.IsSymmetrized x)

include h hA hI hx

/-- For a pairwise ambidextrous family with shifts, every cut of the graph of a labelled
tetrahedron at a colour in the family gives the modified 6j-symbol, when at least one of the six
colours is in the family. -/
theorem IsPairwiseAmbidextrous.cutValue_eq_modifiedSixJ_of_exists {P : MarkedDrawing C}
    (hP : A P.edge.1) (hG : (L.tetrahedralGraph x).SameGraph P) :
    P.cutValue k d = L.modifiedSixJ k A d x :=
  hx.cutValue_eq_modifiedSixJ (fun _ _ hP hP' h₁ h₂ =>
    h.cutValue_eq_of_sameGraph hA h₁ h₂ (hP.symm.trans hP')) hI hG hP

/-- For a pairwise ambidextrous family with shifts, the modified 6j-symbol is invariant under the
rotations of the tetrahedron when at least one of the six colours is in the family. -/
theorem IsPairwiseAmbidextrous.modifiedSixJ_relabel_of_exists (σ : alternatingGroup (Fin 4)) :
    (L.relabel σ).modifiedSixJ k A d (fun τ => x (σ * τ)) = L.modifiedSixJ k A d x :=
  hx.modifiedSixJ_relabel (fun _ _ hP hP' h₁ h₂ =>
    h.cutValue_eq_of_sameGraph hA h₁ h₂ (hP.symm.trans hP')) hI σ

/-- For a pairwise ambidextrous family with shifts, the reversal of an edge with the dual colour
keeps the modified 6j-symbol when at least one of the six colours is in the family. -/
theorem IsPairwiseAmbidextrous.modifiedSixJ_reverse_of_exists (s : Sym2 (Fin 4)) :
    (L.reverse s).modifiedSixJ k A d (L.reverseVectors s x) = L.modifiedSixJ k A d x := by
  have hρ := edgeEnd_cutRotation hI
  have hr : ∀ (r : Bool) (e : C × Bool), A e.1 → A (reverseIf r e).1 := by
    rintro (_ | _) e he
    · exact he
    · exact h.dual_mem he
  exact ((TetrahedralLabelling.IsSymmetrized.reverseVectors L hx s).cutValue_relabel
    (fun _ _ hP hP' h₁ h₂ => h.cutValue_eq_of_sameGraph hA h₁ h₂ (hP.symm.trans hP'))
    (L.cutRotation A) (hr _ _ hρ)).symm.trans
      (cutValue_relabel_reverse s x (L.cutRotation A) (h.apply_dual hρ))

end ModifiedTrace
