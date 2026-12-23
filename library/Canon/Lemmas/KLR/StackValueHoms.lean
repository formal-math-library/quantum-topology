/-
Values of stacks are the homomorphisms from the algebra of Stendhal diagrams.
-/
import Canon.Lemmas.KLR.StendhalDiagramSpan

/-!
# Values of stacks and homomorphisms

A value of stacks in an algebra `A` is the same as a homomorphism to `A` from the algebra of
Stendhal diagrams up to isotopy: the homomorphism sends a diagram to the value of its stacks.

* `KLR.WStendhalDiagram.StackValue.exists_equiv_algHom_ofDiagram`: this bijection.
-/

universe u v w

namespace KLR.WStendhalDiagram.StackValue

open StendhalDiagramAlgebra (Block ofDiagram isStack_map_inl)
open StendhalDiagram (Piece)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I} {k : Type v} [CommRing k]
  {A : Type w} [Semiring A] [Algebra k A]

/-- A value of stacks gives a homomorphism that sends each diagram to the value of its stacks. -/
theorem exists_algHom (V : StackValue (ν := ν) lam k A) :
    ∃ F : Block k lam ν →ₐ[k] A, ∀ u a b (h : IsStack (u.map Sum.inl) a b),
      F (ofDiagram k (.mk u (isStack_map_inl.1 h))) = V.val u a b h := by
  have hgen : ∀ g : StendhalAlgebra.Gen lam ν,
      StendhalDiagramAlgebra.lift k lam V.gen V.lift_eq
        (StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g)) = V.gen g := fun g =>
    (StendhalDiagramAlgebra.lift_mk _ _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨StendhalDiagramAlgebra.lift k lam V.gen V.lift_eq, fun u => ?_⟩
  induction u with
  | nil =>
    rintro a b h
    obtain rfl : a = b := h
    exact (congrArg _ (StendhalDiagramAlgebra.ofDiagram_nil k a)).trans (hgen (Sum3.in₀ a))
  | cons p u ih =>
    rintro a b ⟨hp, hb, hu⟩
    obtain rfl : p.top = b := hb
    have h₁ := hgen (p.gen hp)
    rw [← StendhalDiagramAlgebra.ofDiagram_piece k hp] at h₁
    have h₂ : V.gen (p.gen hp) = V.val [p] p.bottom p.top ⟨hp, rfl, rfl⟩ := by
      rcases p with x | x | x | x <;> rfl
    refine (congrArg _ (StendhalDiagramAlgebra.ofDiagram_mul k (Piece.isStack hp)
      (isStack_map_inl.1 hu)).symm).trans ((map_mul _ _ _).trans ?_)
    exact (congrArg₂ (· * ·) (h₁.trans h₂) (ih a p.bottom hu)).trans (V.val_mul _ _)

/-- **The values of stacks in `A` are the homomorphisms to `A`** from the algebra of Stendhal
diagrams up to isotopy: the homomorphism sends each diagram to the value of its stacks. -/
theorem exists_equiv_algHom_ofDiagram :
    ∃ e : StackValue (ν := ν) lam k A ≃ (Block k lam ν →ₐ[k] A),
      ∀ V u a b (h : IsStack (u.map Sum.inl) a b),
        e V (ofDiagram k (.mk u (isStack_map_inl.1 h))) = V.val u a b h := by
  choose F hF using exists_algHom (lam := lam) (ν := ν) (k := k) (A := A)
  refine ⟨.ofBijective F ⟨fun V W h => ?_, fun G => ⟨?_, ?_⟩⟩, hF⟩
  · have e : V.val = W.val := by
      funext u a b hu
      rw [← hF, ← hF, h]
    cases V
    cases W
    congr
  · exact
      { val := fun u a b h => G (ofDiagram k (.mk u (isStack_map_inl.1 h)))
        val_mul := fun h h' => by
          rw [← map_mul, StendhalDiagramAlgebra.ofDiagram_mul]
        val_mul_of_ne := fun h h' e => by
          rw [← map_mul, StendhalDiagramAlgebra.ofDiagram_mul_of_ne k _ _ e.symm, map_zero]
        sum_nil := by
          rw [← map_one G, ← StendhalDiagramAlgebra.sum_idem k lam, map_sum]
          exact Finset.sum_congr rfl fun a _ =>
            congrArg G (StendhalDiagramAlgebra.ofDiagram_nil k a)
        val_exchange := fun hp hq h => congrArg (fun D => G (ofDiagram k D))
          (Quot.sound ⟨[], [], _, _, h, by simp, by simp⟩) }
  · refine AlgHom.ext fun x => ?_
    obtain ⟨p, rfl⟩ := StendhalDiagramAlgebra.mk_surjective k lam x
    refine AlgHom.congr_fun (φ₁ := (F _).comp (StendhalDiagramAlgebra.mk k lam))
      (φ₂ := G.comp (StendhalDiagramAlgebra.mk k lam)) (FreeAlgebra.hom_ext (funext fun g => ?_)) p
    change F _ (StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g)) =
      G (StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g))
    rw [StendhalDiagramAlgebra.mk_ι_gen]
    exact hF _ _ _ _ (isStack_genPieces lam g)

end KLR.WStendhalDiagram.StackValue
