/-
The tetrahedral graph on the sphere and its rotations.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.GraphMoves
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TetrahedralParts

/-!
# The rotations of the tetrahedral graph

The tetrahedral graph of a labelled tetrahedron with symmetrised vectors at its vertices and the
graph of the labelling transported by a rotation of the tetrahedron are one graph on the sphere
(`TetrahedralLabelling.IsSymmetrized.sameGraph_relabel`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

/-- A vertex lowered at its middle leg, after two rotations and on the other side. -/
theorem Pivotal.lower_splitLast_of_three {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {P Q R : C} (P' Q' R' : C) [ExactPairing P P'] [ExactPairing P' P] [ExactPairing Q Q']
    [ExactPairing Q' Q] [ExactPairing R R'] [ExactPairing R' R] {y : 𝟙_ C ⟶ P ⊗ (Q ⊗ R)}
    (hy : rotateFirst R' (rotateFirst Q' (rotateFirst P' y)) = y) :
    (tensorLeftHomEquiv Q' R R' P).symm
        (splitLast Q' (rotateFirst Q' (rotateFirst P' y))) =
      (tensorRightHomEquiv R' Q' Q P).symm (splitLast R' y) := by
  rw [lower_splitLast R' Q', hy]

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

open GraphParts ModifiedTrace

namespace TetrahedralLabelling

variable {L : TetrahedralLabelling C}

attribute [local instance] endStrandPairing

/-- The two ends of an edge on the sphere. -/
theorem passesOver_endStrand (a b : Fin 4) (h : a ≠ b) :
    PassesOver (L.endStrand a b h) (L.endStrand b a h.symm) :=
  graph_rightTrace (L.edgeEnd_symm a b h) (L.edgeEnd_symm b a h.symm)

/-- A vertex with its first edge carried round. -/
abbrev carryFirst (L : TetrahedralLabelling C) {a b c d : Fin 4} {hb : a ≠ b} {hc : a ≠ c}
    {hd : a ≠ d} (φ : 𝟙_ (GraphParts (graphCoupons C)) ⟶
      L.endStrand a b hb ⊗ (L.endStrand a c hc ⊗ L.endStrand a d hd)) :
    𝟙_ (GraphParts (graphCoupons C)) ⟶
      L.endStrand a c hc ⊗ (L.endStrand a d hd ⊗ L.endStrand a b hb) :=
  Pivotal.rotateFirst (L.endStrand b a hb.symm) φ

variable
  {φ₂ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 2 0 (vertex_ne rfl) ⊗
    (L.endStrand 2 3 (vertex_ne rfl) ⊗ L.endStrand 2 1 (vertex_ne rfl))}
  {φ₁ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 1 2 (vertex_ne rfl) ⊗
    (L.endStrand 1 3 (vertex_ne rfl) ⊗ L.endStrand 1 0 (vertex_ne rfl))}
  {φ₀ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 0 1 (vertex_ne rfl) ⊗
    (L.endStrand 0 3 (vertex_ne rfl) ⊗ L.endStrand 0 2 (vertex_ne rfl))}
  {φ₃ : 𝟙_ (GraphParts (graphCoupons C)) ⟶ L.endStrand 3 0 (vertex_ne rfl) ⊗
    (L.endStrand 3 1 (vertex_ne rfl) ⊗ L.endStrand 3 2 (vertex_ne rfl))}
  (h₂ : L.carryFirst (L.carryFirst (L.carryFirst φ₂)) = φ₂)
  (h₁ : L.carryFirst (L.carryFirst (L.carryFirst φ₁)) = φ₁)
  (h₀ : L.carryFirst (L.carryFirst (L.carryFirst φ₀)) = φ₀)

include h₂ h₁ h₀ in
/-- The rotation of order three. -/
theorem graph_tetraPart_rotationThree :
    graph (Pivotal.rightTrace (L.endStrand 2 0 (vertex_ne rfl)) (L.endStrand 0 2 (vertex_ne rfl))
        (L.tetraPart φ₂ φ₁ φ₀ φ₃)) =
      graph (Pivotal.rightTrace (L.endStrand 0 3 (vertex_ne rfl)) (L.endStrand 3 0 (vertex_ne rfl))
        ((L.relabel rotationThree).tetraPart (L.carryFirst φ₀ :) (L.carryFirst (L.carryFirst φ₁) :)
          (L.carryFirst φ₃ :) (L.carryFirst φ₂ :))) := by
  refine (graph_tetraComp_rotate (e' := L.endStrand 1 0 (vertex_ne rfl))
    (j' := L.endStrand 3 1 (vertex_ne rfl)) (passesOver_endStrand 2 0 _)
    (passesOver_endStrand 0 3 _) _ _ _ _ (Pivotal.matesAgree_splitLast _ _ _ φ₀ h₀)).trans ?_
  refine congrArg graph (congrArg (Pivotal.rightTrace (L.endStrand 0 3 (vertex_ne rfl))
    (L.endStrand 3 0 (vertex_ne rfl))) ?_)
  have e₁ := Pivotal.lower_splitLast_of_three (L.endStrand 2 1 (vertex_ne rfl))
    (L.endStrand 3 1 (vertex_ne rfl)) (L.endStrand 0 1 (vertex_ne rfl)) h₁
  have e₂ := Pivotal.lower_splitLast_of_three (L.endStrand 0 2 (vertex_ne rfl))
    (L.endStrand 3 2 (vertex_ne rfl)) (L.endStrand 1 2 (vertex_ne rfl)) h₂
  have p₀ := Pivotal.lower_splitLast (L.endStrand 1 0 (vertex_ne rfl))
    (L.endStrand 2 0 (vertex_ne rfl)) φ₀
  have q₂ := Pivotal.splitLast_rotateFirst (L.endStrand 3 2 (vertex_ne rfl))
    (Pivotal.rotateFirst (L.endStrand 0 2 (vertex_ne rfl)) φ₂)
  have q₃ := Pivotal.splitLast_rotateFirst (L.endStrand 0 3 (vertex_ne rfl)) φ₃
  rw [← e₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply, p₀, ← e₂, q₂, ← q₃]
  rfl

include h₂ h₁ h₀ in
/-- The rotation of order two. -/
theorem graph_tetraPart_rotationTwo :
    graph (Pivotal.rightTrace (L.endStrand 2 0 (vertex_ne rfl)) (L.endStrand 0 2 (vertex_ne rfl))
        (L.tetraPart φ₂ φ₁ φ₀ φ₃)) =
      graph (Pivotal.rightTrace (L.endStrand 1 3 (vertex_ne rfl)) (L.endStrand 3 1 (vertex_ne rfl))
        ((L.relabel rotationTwo).tetraPart (L.carryFirst φ₁ :) (L.carryFirst (L.carryFirst φ₂) :)
          (L.carryFirst (L.carryFirst φ₃) :) (L.carryFirst φ₀ :))) := by
  refine (graph_tetraComp_flip (i' := L.endStrand 2 1 (vertex_ne rfl))
    (l' := L.endStrand 3 0 (vertex_ne rfl)) (passesOver_endStrand 0 1 _)
    (passesOver_endStrand 1 3 _) _ _ _ _ (Pivotal.matesAgree_splitLast _ _ _ φ₀ h₀)
    (Pivotal.matesAgree_splitLast _ _ _ φ₁ h₁)).trans ?_
  refine congrArg graph (congrArg (Pivotal.rightTrace (L.endStrand 1 3 (vertex_ne rfl))
    (L.endStrand 3 1 (vertex_ne rfl))) ?_)
  have e₀ := Pivotal.lower_splitLast_of_three (L.endStrand 1 0 (vertex_ne rfl))
    (L.endStrand 3 0 (vertex_ne rfl)) (L.endStrand 2 0 (vertex_ne rfl)) h₀
  have e₂ := Pivotal.lower_splitLast_of_three (L.endStrand 0 2 (vertex_ne rfl))
    (L.endStrand 3 2 (vertex_ne rfl)) (L.endStrand 1 2 (vertex_ne rfl)) h₂
  have q₀ := Pivotal.splitLast_rotateFirst (L.endStrand 3 0 (vertex_ne rfl)) (L.carryFirst φ₀)
  have q₃ := Pivotal.splitLast_rotateFirst (L.endStrand 0 3 (vertex_ne rfl)) φ₃
  have p₁ := Pivotal.lower_splitLast (L.endStrand 2 1 (vertex_ne rfl))
    (L.endStrand 0 1 (vertex_ne rfl)) φ₁
  have p₃ := Pivotal.lower_splitLast (L.endStrand 1 3 (vertex_ne rfl))
    (L.endStrand 0 3 (vertex_ne rfl)) (L.carryFirst φ₃)
  rw [← q₃, p₃, ← e₂, ← e₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply, p₁, q₀]
  rfl

variable {x : ∀ τ, L.multiplicitySpace τ}

/-- The vertices of equal first edges. -/
theorem vertexPart_congr {σ τ : alternatingGroup (Fin 4)} (h : σ = τ) :
    L.vertexPart x σ = L.vertexPart x τ ≫
      eqToHom (congrArg (fun ρ => (part (graphCoupons C)).obj (L.ends ρ)) h.symm) := by
  subst h
  exact (Category.comp_id _).symm

/-- Three turns give a vertex back. -/
theorem IsSymmetrized.carryFirst_three (hx : L.IsSymmetrized x) (τ : alternatingGroup (Fin 4)) :
    L.carryFirst (L.carryFirst (L.carryFirst (L.vertexPart x τ))) = L.vertexPart x τ := by
  refine (congrArg (fun y => L.carryFirst (L.carryFirst y)) (hx.rotateFirst_vertexPart τ)).trans ?_
  refine (congrArg (L.carryFirst (a := τ.1 0) (b := τ.1 2))
    (hx.rotateFirst_vertexPart (τ * turn))).trans ?_
  refine (hx.rotateFirst_vertexPart (τ * turn * turn)).trans ?_
  refine (vertexPart_congr (by
    rw [mul_assoc τ, mul_assoc τ, (by decide +kernel : turn * turn * turn =
      (1 : alternatingGroup (Fin 4))), mul_one] : τ * turn * turn * turn = τ)).trans ?_
  exact Category.comp_id _

/-- The tetrahedral graph after the rotation of order three. -/
theorem IsSymmetrized.sameGraph_rotationThree (hx : L.IsSymmetrized x) :
    (L.tetrahedralGraph x).SameGraph
      ((L.relabel rotationThree).tetrahedralGraph fun τ => x (rotationThree * τ)) := by
  have d₀ := (vertexPart_congr (x := x)
    (by decide : rotationThree * frame 0 = frame 3 * turn)).trans
      ((Category.comp_id _).trans (hx.rotateFirst_vertexPart (frame 3)).symm)
  have d₁ := (vertexPart_congr (x := x)
    (by decide : rotationThree * frame 1 = frame 1 * turn * turn)).trans
      ((Category.comp_id _).trans ((hx.rotateFirst_vertexPart (frame 1 * turn)).symm.trans
        (congrArg (L.carryFirst (a := 1) (b := 3) (c := 0) (d := 2))
          (hx.rotateFirst_vertexPart (frame 1)).symm)))
  have d₂ := (vertexPart_congr (x := x)
    (by decide : rotationThree * frame 2 = frame 0 * turn)).trans
      ((Category.comp_id _).trans (hx.rotateFirst_vertexPart (frame 0)).symm)
  have d₃ := (vertexPart_congr (x := x)
    (by decide : rotationThree * frame 3 = frame 2 * turn)).trans
      ((Category.comp_id _).trans (hx.rotateFirst_vertexPart (frame 2)).symm)
  refine (L.mk_tetrahedralGraph x).trans ((graph_tetraPart_rotationThree
    (hx.carryFirst_three (frame 2)) (hx.carryFirst_three (frame 1))
    (hx.carryFirst_three (frame 0))).trans ?_)
  refine Eq.trans ?_ ((L.relabel rotationThree).mk_tetrahedralGraph _).symm
  exact congrArg (fun t => graph (Pivotal.rightTrace ((L.relabel rotationThree).endStrand 2 0
    (vertex_ne rfl)) ((L.relabel rotationThree).endStrand 0 2 (vertex_ne rfl)) t))
    (congr (congr (congr (congrArg (L.relabel rotationThree).tetraPart d₂.symm) d₁.symm) d₀.symm)
      d₃.symm)

/-- The tetrahedral graph after the rotation of order two. -/
theorem IsSymmetrized.sameGraph_rotationTwo (hx : L.IsSymmetrized x) :
    (L.tetrahedralGraph x).SameGraph
      ((L.relabel rotationTwo).tetrahedralGraph fun τ => x (rotationTwo * τ)) := by
  have d₀ := (vertexPart_congr (x := x)
    (by decide : rotationTwo * frame 0 = frame 3 * turn * turn)).trans
      ((Category.comp_id _).trans ((hx.rotateFirst_vertexPart (frame 3 * turn)).symm.trans
        (congrArg (L.carryFirst (a := 3) (b := 1) (c := 2) (d := 0))
          (hx.rotateFirst_vertexPart (frame 3)).symm)))
  have d₁ := (vertexPart_congr (x := x)
    (by decide : rotationTwo * frame 1 = frame 2 * turn * turn)).trans
      ((Category.comp_id _).trans ((hx.rotateFirst_vertexPart (frame 2 * turn)).symm.trans
        (congrArg (L.carryFirst (a := 2) (b := 3) (c := 1) (d := 0))
          (hx.rotateFirst_vertexPart (frame 2)).symm)))
  have d₂ := (vertexPart_congr (x := x) (by decide : rotationTwo * frame 2 = frame 1 * turn)).trans
      ((Category.comp_id _).trans (hx.rotateFirst_vertexPart (frame 1)).symm)
  have d₃ := (vertexPart_congr (x := x) (by decide : rotationTwo * frame 3 = frame 0 * turn)).trans
      ((Category.comp_id _).trans (hx.rotateFirst_vertexPart (frame 0)).symm)
  refine (L.mk_tetrahedralGraph x).trans ((graph_tetraPart_rotationTwo
    (hx.carryFirst_three (frame 2)) (hx.carryFirst_three (frame 1))
    (hx.carryFirst_three (frame 0))).trans ?_)
  refine Eq.trans ?_ ((L.relabel rotationTwo).mk_tetrahedralGraph _).symm
  exact congrArg (fun t => graph (Pivotal.rightTrace ((L.relabel rotationTwo).endStrand 2 0
    (vertex_ne rfl)) ((L.relabel rotationTwo).endStrand 0 2 (vertex_ne rfl)) t))
    (congr (congr (congr (congrArg (L.relabel rotationTwo).tetraPart d₂.symm) d₁.symm) d₀.symm)
      d₃.symm)

/-- The tetrahedral graph of a labelling and that of the labelling transported by a rotation of the
tetrahedron are one graph on the sphere. -/
theorem IsSymmetrized.sameGraph_relabel (hx : L.IsSymmetrized x) (σ : alternatingGroup (Fin 4)) :
    (L.tetrahedralGraph x).SameGraph ((L.relabel σ).tetrahedralGraph fun τ => x (σ * τ)) := by
  have mul : ∀ {σ τ : alternatingGroup (Fin 4)},
      (∀ (L : TetrahedralLabelling C) x, L.IsSymmetrized x → (L.tetrahedralGraph x).SameGraph
        ((L.relabel σ).tetrahedralGraph fun τ => x (σ * τ))) →
      (∀ (L : TetrahedralLabelling C) x, L.IsSymmetrized x → (L.tetrahedralGraph x).SameGraph
        ((L.relabel τ).tetrahedralGraph fun ρ => x (τ * ρ))) →
      ∀ (L : TetrahedralLabelling C) x, L.IsSymmetrized x → (L.tetrahedralGraph x).SameGraph
        ((L.relabel (σ * τ)).tetrahedralGraph fun ρ => x (σ * τ * ρ)) := fun hσ hτ L x hx =>
    (hσ L x hx).trans (hτ (L.relabel _) (fun ρ => x (_ * ρ)) fun ρ => hx (_ * ρ))
  have hp : ∀ (n : ℕ) (L : TetrahedralLabelling C) x, L.IsSymmetrized x →
      (L.tetrahedralGraph x).SameGraph ((L.relabel (rotationThree ^ n)).tetrahedralGraph
        fun τ => x (rotationThree ^ n * τ)) := by
    intro n
    induction n with
    | zero => intro L x _; rfl
    | succ n ih =>
      rw [pow_succ]
      exact mul ih fun L x hx => hx.sameGraph_rotationThree
  have key : ∀ σ : alternatingGroup (Fin 4), ∃ i j : Fin 3, σ = rotationThree ^ i.1 ∨
      σ = rotationThree ^ i.1 * rotationTwo * rotationThree ^ j.1 := by decide +kernel
  obtain ⟨i, j, rfl | rfl⟩ := key σ
  · exact hp _ L x hx
  · exact mul (mul (hp _) fun L x hx => hx.sameGraph_rotationTwo) (hp _) L x hx

end TetrahedralLabelling

end CategoryTheory.PivotalCategoryB
