/-
Squares between the forgetful 1-morphisms of split monads.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence

/-!
# Squares between forgetful 1-morphisms

A linear square over a square of monads induces a square between the forgetful 1-morphisms, the
two composing to the square of monads. A modification law cancels a pasting along ends whose leg
is faithful on the left.

* `HigherFusion.Reduction.Codescent.act_ψ`: the identification with the monad is equivariant.
* `HigherFusion.Reduction.Codescent.exists_rightSquare`: the induced square.
* `CategoryTheory.Bicategory.SquareComm.cancel_sqVPaste`: cancellation.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' c' : B}

/-- A modification law pasted along ends holds on the leg. -/
theorem SquareComm.whiskerLeft_of_sqVPaste {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'}
    {x y : a ⟶ a'} {x₂ y₂ : b ⟶ b'} {x₃ y₃ : c ⟶ c'} {n : u ≫ x₂ ≅ x ≫ u'}
    {n' : u ≫ y₂ ≅ y ≫ u'} {m : v ≫ x₃ ≅ x₂ ≫ v'} {m' : v ≫ y₃ ≅ y₂ ≫ v'} {e : x ⟶ y}
    {e₂ : x₂ ⟶ y₂} {e₃ : x₃ ⟶ y₃} (h : SquareComm n n' e e₂)
    (hh : SquareComm (Bicategory.sqVPaste n m) (Bicategory.sqVPaste n' m') e e₃) :
    u ◁ (v ◁ e₃ ≫ m'.hom) = u ◁ (m.hom ≫ e₂ ▷ v') := by
  unfold SquareComm at h hh
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at hh
  rw [← cancel_mono ((α_ u y₂ v').inv ≫ n'.hom ▷ v' ≫ (α_ y u' v').hom),
    ← cancel_epi (α_ u v x₃).hom]
  calc _ = (u ≫ v) ◁ e₃ ≫ (α_ u v y₃).hom ≫ u ◁ m'.hom ≫ (α_ u y₂ v').inv ≫ n'.hom ▷ v' ≫
        (α_ y u' v').hom := by bicategory
    _ = ((α_ u v x₃).hom ≫ u ◁ m.hom ≫ (α_ u x₂ v').inv ≫ n.hom ▷ v' ≫ (α_ x u' v').hom) ≫
        e ▷ (u' ≫ v') := hh
    _ = 𝟙 _ ⊗≫ u ◁ m.hom ⊗≫ (n.hom ≫ e ▷ u') ▷ v' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

/-- A modification law cancels a pasting along ends on a faithful leg. -/
theorem SquareComm.cancel_sqVPaste {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'}
    (hu : ∀ {f g : b ⟶ c'} {i j : f ⟶ g}, u ◁ i = u ◁ j → i = j)
    {x y : a ⟶ a'} {x₂ y₂ : b ⟶ b'} {x₃ y₃ : c ⟶ c'} {n : u ≫ x₂ ≅ x ≫ u'}
    {n' : u ≫ y₂ ≅ y ≫ u'} {m : v ≫ x₃ ≅ x₂ ≫ v'} {m' : v ≫ y₃ ≅ y₂ ≫ v'} {e : x ⟶ y}
    {e₂ : x₂ ⟶ y₂} {e₃ : x₃ ⟶ y₃} (h : SquareComm n n' e e₂)
    (hh : SquareComm (Bicategory.sqVPaste n m) (Bicategory.sqVPaste n' m') e e₃) :
    SquareComm m m' e₂ e₃ :=
  hu (h.whiskerLeft_of_sqVPaste hh)

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction.Codescent

variable {D : Type u} [Bicategory.{w, v} D] {a c a' c' : D} {p : a ⟶ a} {μ : p ≫ p ⟶ p}
  {η : 𝟙 a ⟶ p} {l : a ⟶ c} (S : Codescent μ η l)

/-- The identification with the monad is equivariant. -/
theorem act_ψ : S.act ▷ S.r ≫ S.ψ.hom = (α_ p l S.r).hom ≫ p ◁ S.ψ.hom ≫ μ := by
  rw [← cancel_epi (S.ψ.hom ▷ l ▷ S.r), ← comp_whiskerRight_assoc, S.ψ_act]
  calc _ = (α_ (l ≫ S.r) l S.r).hom ≫ ((α_ l S.r (l ≫ S.r)).hom ≫ l ◁ (α_ S.r l S.r).inv ≫
        l ◁ S.ε ▷ S.r ≫ l ◁ (λ_ S.r).hom ≫ S.ψ.hom) := by bicategory
    _ = _ := by rw [S.mul_ψ]; simp

variable {p' : a' ⟶ a'} {μ' : p' ≫ p' ⟶ p'} {η' : 𝟙 a' ⟶ p'} {l' : a' ⟶ c'}
  (S' : Codescent μ' η' l') {u : a ⟶ a'} {v : c ⟶ c'} {π : p ≫ u ≅ u ≫ p'}
  {σ : l ≫ v ≅ u ≫ l'}

/-- **The square between forgetful 1-morphisms.** -/
theorem exists_rightSquare (hπ : IsMonadSquare μ η μ' η' π) (hσ : IsLinearSquare S.act S'.act π σ) :
    ∃ n : v ≫ S'.r ≅ S.r ≫ u,
      SquareComm (Bicategory.pasteNat σ.symm n) π.symm S.ψ.hom S'.ψ.hom := by
  let z : l ≫ v ≫ S'.r ≅ l ≫ S.r ≫ u :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso σ S'.r ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso u S'.ψ ≪≫ π.symm ≪≫
      whiskerRightIso S.ψ.symm u ≪≫ α_ _ _ _
  have hmul : μ ▷ u ≫ π.hom = (α_ p p u).hom ≫ p ◁ π.hom ≫ (α_ p u p').inv ≫
      π.hom ▷ p' ≫ (α_ u p' p').hom ≫ u ◁ μ' := by
    simpa [LegsComm, sqVPaste] using hπ.mul
  have hlin : S.act ▷ v ≫ σ.hom = (α_ p l v).hom ≫ p ◁ σ.hom ≫ (α_ p u l').inv ≫
      π.hom ▷ l' ≫ (α_ u p' l').hom ≫ u ◁ S'.act := by
    simpa [IsLinearSquare, LegsComm, sqVPaste] using hσ
  have heq : S.act ▷ (v ≫ S'.r) ≫ z.hom =
      (α_ p l (v ≫ S'.r)).hom ≫ p ◁ z.hom ≫ (α_ p l (S.r ≫ u)).inv ≫ S.act ▷ (S.r ≫ u) := by
    have key : S.act ▷ (S.r ≫ u) ≫ (α_ _ _ _).inv ≫ S.ψ.hom ▷ u ≫ π.hom =
        𝟙 _ ⊗≫ p ◁ (S.ψ.hom ▷ u ≫ π.hom) ⊗≫ π.hom ▷ p' ⊗≫ u ◁ μ' := by
      calc _ = 𝟙 _ ⊗≫ (S.act ▷ S.r ≫ S.ψ.hom) ▷ u ⊗≫ π.hom := by bicategory
        _ = 𝟙 _ ⊗≫ p ◁ S.ψ.hom ▷ u ⊗≫ (μ ▷ u ≫ π.hom) := by rw [S.act_ψ]; bicategory
        _ = _ := by rw [hmul]; bicategory
    rw [← cancel_mono ((α_ l S.r u).inv ≫ S.ψ.hom ▷ u ≫ π.hom)]
    simp only [Category.assoc]
    rw [key]
    simp only [z, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, inv_hom_whiskerRight_assoc,
      Category.comp_id]
    calc _ = 𝟙 _ ⊗≫ (S.act ▷ v ≫ σ.hom) ▷ S'.r ⊗≫ u ◁ S'.ψ.hom := by bicategory
      _ = 𝟙 _ ⊗≫ p ◁ σ.hom ▷ S'.r ⊗≫ π.hom ▷ (l' ≫ S'.r) ⊗≫
          u ◁ (S'.act ▷ S'.r ≫ S'.ψ.hom) := by rw [hlin]; bicategory
      _ = 𝟙 _ ⊗≫ p ◁ σ.hom ▷ S'.r ⊗≫ (π.hom ▷ (l' ≫ S'.r) ≫ (u ≫ p') ◁ S'.ψ.hom) ⊗≫
          u ◁ μ' := by rw [S'.act_ψ]; bicategory
      _ = 𝟙 _ ⊗≫ p ◁ (σ.hom ▷ S'.r ⊗≫ u ◁ S'.ψ.hom) ⊗≫ π.hom ▷ p' ⊗≫ u ◁ μ' := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ p ◁ (σ.hom ▷ S'.r ⊗≫ u ◁ S'.ψ.hom ≫ π.inv ≫ (S.ψ.inv ≫ S.ψ.hom) ▷ u ≫
          π.hom) ⊗≫ π.hom ▷ p' ⊗≫ u ◁ μ' := by simp [bicategoricalComp]
      _ = _ := by bicategory
  obtain ⟨x, hx⟩ := S.exists_whiskerLeft_eq z.hom heq
  obtain ⟨y, hy⟩ := S.exists_whiskerLeft_eq z.inv (by
    rw [← cancel_mono z.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [heq, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc, z.inv_hom_id]
    simp)
  refine ⟨⟨x, y, S.whiskerLeft_injective ?_, S.whiskerLeft_injective ?_⟩, ?_⟩
  · rw [Bicategory.whiskerLeft_comp, hx, hy, z.hom_inv_id, whiskerLeft_id]
  · rw [Bicategory.whiskerLeft_comp, hy, hx, z.inv_hom_id, whiskerLeft_id]
  · simp [SquareComm, Bicategory.pasteNat, hx, z]

end HigherFusion.Reduction.Codescent
