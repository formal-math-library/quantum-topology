/-
Squares over adjunctions and their mates.
-/
import Canon.Lemmas.Bicategory.MateEquivalence
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModificationAt
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Squares over adjunctions

For two adjunctions the square over the right adjoints is the mate of the inverse of the one over
the left adjoints exactly when the units commute with the pasted squares; then so do the counits,
and a pair of 2-cells commutes with the left squares exactly when it commutes with the right ones.
The naturality squares of a strong transformation at adjoint 1-morphisms are mates.

* `CategoryTheory.Bicategory.mate_eq_iff_legsComm`: the characterisation.
* `CategoryTheory.Bicategory.legsComm_counit_of_mate`: the counits.
* `CategoryTheory.Bicategory.squareComm_iff_of_mate`: commuting pairs.
* `CategoryTheory.Bicategory.isIso_mateEquiv_symm`: invertibility of the left square.
* `CategoryTheory.Pseudofunctor.StrongTrans.mate_naturality`: naturality squares.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {c d e f : B} {g g' : c ⟶ e} {h h' : d ⟶ f}
  {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e} {adj₁ : l₁ ⊣ r₁} {adj₂ : l₂ ⊣ r₂}

/-- The right square is the mate exactly when the units commute with the pasted squares. -/
theorem mate_eq_iff_legsComm (n : l₁ ≫ h ≅ g ≫ l₂) (m : r₁ ≫ g ≅ h ≫ r₂) :
    mateEquiv adj₁ adj₂ n.inv = m.hom ↔
      LegsComm (λ_ g ≪≫ (ρ_ g).symm) (sqVPaste n m) adj₁.unit adj₂.unit := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply]
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  constructor
  · intro hh
    rw [← cancel_epi (λ_ g).inv, reassoc_of% hh]
    simp
  · intro hh
    rw [← cancel_mono (α_ l₁ h r₂).inv, ← cancel_mono (n.hom ▷ r₂), ← cancel_mono (α_ g l₂ r₂).hom]
    simp only [Category.assoc]
    rw [hh]
    simp

/-- The counits commute with the pasted squares. -/
theorem legsComm_counit_of_mate {n : l₁ ≫ h ≅ g ≫ l₂} {m : r₁ ≫ g ≅ h ≫ r₂}
    (hm : mateEquiv adj₁ adj₂ n.inv = m.hom) :
    LegsComm (sqVPaste m n) (λ_ h ≪≫ (ρ_ h).symm) adj₁.counit adj₂.counit := by
  have key : m.hom ▷ l₂ ≫ (α_ h r₂ l₂).hom ≫ h ◁ adj₂.counit ≫ (ρ_ h).hom =
      (α_ r₁ g l₂).hom ≫ r₁ ◁ n.inv ≫ (α_ r₁ l₁ h).inv ≫ adj₁.counit ▷ h ≫ (λ_ h).hom := by
    have := adj₂.homEquiv₂.symm_apply_eq.2
      (show m.hom = adj₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ adj₁.homEquiv₁ n.inv) from ?_)
    · rw [Adjunction.homEquiv₂_symm_apply, Adjunction.homEquiv₁_apply] at this
      exact this
    rw [← hm, mateEquiv_apply', Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply]
    simp only [comp_whiskerRight]
    bicategory
  have key' : m.hom ▷ l₂ ≫ (α_ h r₂ l₂).hom ≫ h ◁ adj₂.counit =
      (α_ r₁ g l₂).hom ≫ r₁ ◁ n.inv ≫ (α_ r₁ l₁ h).inv ≫ adj₁.counit ▷ h ≫ (λ_ h).hom ≫
        (ρ_ h).inv := by
    rw [← cancel_mono (ρ_ h).hom]
    simpa using key
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [key']
  simp

/-- A pair of 2-cells commutes with the left squares exactly when it commutes with their mates. -/
theorem squareComm_iff_of_mate {n : l₁ ≫ h ≅ g ≫ l₂} {n' : l₁ ≫ h' ≅ g' ≫ l₂}
    {m : r₁ ≫ g ≅ h ≫ r₂} {m' : r₁ ≫ g' ≅ h' ≫ r₂} (hm : mateEquiv adj₁ adj₂ n.inv = m.hom)
    (hm' : mateEquiv adj₁ adj₂ n'.inv = m'.hom) (σ : g ⟶ g') (τ : h ⟶ h') :
    SquareComm n n' σ τ ↔ SquareComm m m' τ σ := by
  have e₁ : mateEquiv adj₁ adj₂ (σ ▷ l₂ ≫ n'.inv) = r₁ ◁ σ ≫ m'.hom := by
    rw [← hm', mateEquiv_apply', mateEquiv_apply']
    calc _ = 𝟙 _ ⊗≫ r₁ ◁ (g ◁ adj₂.unit ≫ σ ▷ (l₂ ≫ r₂)) ⊗≫ r₁ ◁ n'.inv ▷ r₂ ⊗≫
          adj₁.counit ▷ h' ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  have e₂ : mateEquiv adj₁ adj₂ (n.inv ≫ l₁ ◁ τ) = m.hom ≫ τ ▷ r₂ := by
    rw [← hm, mateEquiv_apply', mateEquiv_apply']
    calc _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ n.inv ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ τ ≫ adj₁.counit ▷ h') ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  unfold SquareComm
  rw [← e₁, ← e₂, (mateEquiv adj₁ adj₂).injective.eq_iff]
  constructor
  · intro hh
    rw [← cancel_epi n.hom, Iso.hom_inv_id_assoc, ← cancel_mono n'.hom]
    simpa using hh.symm
  · intro hh
    have hn := congrArg (n.hom ≫ · ≫ n'.hom) hh
    simpa using hn.symm

/-- A 2-cell whose mate is invertible is invertible, when the two vertical 1-morphisms are
equivalences. -/
theorem isIso_mateEquiv_symm (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (hg : IsEquivalence g)
    (hh : IsEquivalence h) (μ : r₁ ≫ g ⟶ h ≫ r₂) [IsIso μ] :
    IsIso ((mateEquiv adj₁ adj₂).symm μ) := by
  obtain ⟨g₀, ⟨ηg⟩, ⟨εg⟩⟩ := hg
  obtain ⟨h₀, ⟨ηh⟩, ⟨εh⟩⟩ := hh
  let Eg := Equivalence.mkOfAdjointifyCounit ηg εg
  let Eh := Equivalence.mkOfAdjointifyCounit ηh εh
  let adj₃ : g ⊣ g₀ := ⟨Eg.unit.hom, Eg.counit.hom, Eg.left_triangle_hom, Eg.right_triangle_hom⟩
  let adj₄ : h ⊣ h₀ := ⟨Eh.unit.hom, Eh.counit.hom, Eh.left_triangle_hom, Eh.right_triangle_hom⟩
  have : IsIso adj₃.unit := inferInstanceAs (IsIso ηg.hom)
  have : IsIso adj₄.counit := inferInstanceAs (IsIso Eh.counit.hom)
  have hi : IsIso (mateEquiv adj₄ adj₃ μ) := by
    rw [mateEquiv_apply']
    simp only [bicategoricalComp]
    infer_instance
  have he := iterated_mateEquiv_conjugateEquiv adj₁ adj₂ adj₃ adj₄
    ((mateEquiv adj₁ adj₂).symm μ)
  rw [Equiv.apply_symm_apply] at he
  rw [he] at hi
  exact conjugateEquiv_of_iso (adj₁.comp adj₄) (adj₃.comp adj₂) _

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  {F G : B ⥤ᵖ C} (η : StrongTrans F G) {a b : B} {f : a ⟶ b} {r : b ⟶ a}

/-- The naturality squares at adjoint 1-morphisms are mates. -/
theorem mate_naturality (adj : f ⊣ r) :
    Bicategory.mateEquiv (F.mapAdjunction adj) (G.mapAdjunction adj) (η.naturality f).inv =
      (η.naturality r).hom := by
  rw [mate_eq_iff_legsComm]
  have h := ((LegsComm.inv (F.mapId a) (G.mapId a) (η.legsComm_mapId a)).comp
    (η.naturality_naturality adj.unit)).comp (η.legsComm_mapComp f r)
  simpa using h

end CategoryTheory.Pseudofunctor.StrongTrans
