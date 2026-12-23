import Canon.Lemmas.Autonomous.ListCross
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Exchange
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Slide
import Canon.Lemmas.LatticeConjectures.WalkerWang.PassCoeff

/-!
# The passage of the waiting junction as an identity of morphisms

On an edge with the labels `U`, `X`, `W` of its segments, the moving junction below and the
waiting junction above are a sum of pictures with the two junctions in the other order, the two
strings exchanged, with the entries of `LatticeConjectures.passMatrix`.

## Main results

* `LatticeConjectures.Skein.Splittings.pass_up`: the passage along the branching.
* `LatticeConjectures.Skein.Splittings.crossing_fuse`: a crossing followed by a fusion.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open Autonomous (crossMap crossMap_naturality_right)

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossing of two objects in front of a third, by the crossing with their product. -/
theorem crossMap_whiskerRight (above : Bool) (X Y Z : C) :
    (α_ X Y Z).inv ≫ crossMap above X Y ▷ Z ≫ (α_ Y X Z).hom =
      crossMap above X (Y ⊗ Z) ≫ (α_ Y Z X).hom ≫ Y ◁ crossMap (!above) Z X := by
  cases above <;>
    simp [crossMap, BraidedCategory.braiding_tensor_right_hom,
      BraidedCategory.braiding_tensor_left_inv, ← MonoidalCategory.whiskerLeft_comp]

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  [Preadditive C] [Linear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

namespace Splittings

variable (σ : Splittings B θ S)

/-- A junction followed by a crossing. -/
theorem split_crossing (above : Bool) (a b c : M) (ψ : T.V a b c) :
    σ.split a b c ψ ≫ crossMap above (S a) (S b) =
      ∑ φ, crossingCoeff B above a b c ψ φ • σ.split b a c φ := by
  cases above
  · exact σ.split_braiding_inv a b c ψ
  · exact σ.braid a b c ψ

/-- A crossing followed by a fusion. -/
theorem crossing_fuse (above : Bool) (a b c : M) (φ : T.V b a c) :
    crossMap above (S a) (S b) ≫ σ.fuse φ =
      ∑ ψ, crossingCoeff B above a b c ψ φ • σ.fuse ψ := by
  refine σ.hom_ext fun d ω => ?_
  rw [← Category.assoc, σ.split_crossing]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  by_cases hd : d = c
  · subst hd
    simp only [σ.split_fuse, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  · rw [Finset.sum_eq_zero fun x _ => ?_, Finset.sum_eq_zero fun x _ => ?_]
    · rw [σ.hom_eq_zero hd (σ.split a b d ω ≫ σ.fuse x), smul_zero]
    · rw [σ.hom_eq_zero hd (σ.split b a d x ≫ σ.fuse φ), smul_zero]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The moving junction below the waiting one, the two strings exchanged. -/
abbrev passPicture (above : Bool) {s U X W : M} (ψ : T.V s X U) (ψ₀ : T.V s X W) :
    S s ⊗ S U ⟶ S s ⊗ S W :=
  S s ◁ σ.split s X U ψ ≫ (α_ _ _ _).inv ≫ crossMap above (S s) (S s) ▷ S X ≫
    (α_ _ _ _).hom ≫ S s ◁ σ.fuse ψ₀

/-- The picture of a passage between two trees. -/
theorem split_passPicture_fuse (above : Bool) {s U X W X' : M} (ψ : T.V s X U)
    (ψ₀ : T.V s X W) (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    σ.split s U X' ψ₀' ≫ σ.passPicture above ψ ψ₀ ≫ σ.fuse ψ' =
      passCoeff B above ψ ψ₀ ψ' ψ₀' • 𝟙 (S X') := by
  have hr : ∀ (e : M) (ξ' : T.V s s e) (η : T.V e X X'),
      σ.split e X X' η ≫ σ.split s s e ξ' ▷ S X ≫ (α_ _ _ _).hom ≫ S s ◁ σ.fuse ψ₀ ≫
          σ.fuse ψ' = T.F s s X X' ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩ • 𝟙 (S X') := fun e ξ' η => by
    rw [← Category.assoc (σ.split s s e ξ' ▷ S X), ← Category.assoc (σ.split e X X' η),
      σ.assoc s s X X' ⟨e, ξ', η⟩, Preadditive.sum_comp, Fintype.sum_eq_single ⟨W, ψ', ψ₀⟩]
    · rw [Linear.smul_comp, Category.assoc, ← whiskerLeft_comp_assoc, σ.split_fuse, if_pos rfl,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, σ.split_fuse, if_pos rfl]
    · rintro ⟨f, h, i⟩ hne
      rw [Linear.smul_comp, Category.assoc, ← whiskerLeft_comp_assoc]
      by_cases hf : f = W
      · subst hf
        rw [σ.split_fuse]
        split_ifs with hi
        · rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, σ.split_fuse,
            if_neg (fun hh => hne (by simp only at hh hi; rw [hh, hi])), smul_zero]
        · rw [MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, smul_zero]
      · rw [σ.hom_eq_zero hf (σ.split s X f i ≫ σ.fuse ψ₀),
          MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, smul_zero]
  simp only [passPicture, Category.assoc]
  rw [← Category.assoc (σ.split s U X' ψ₀'), σ.assoc_inv s s X X' ⟨U, ψ₀', ψ⟩]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← comp_whiskerRight_assoc, σ.split_crossing, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, hr, Finset.smul_sum, smul_smul, passCoeff,
    Finset.sum_smul, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A morphism between two products of two labels, from its values on the trees. -/
theorem eq_sum_fuse_split {a b c d : M} (f : S a ⊗ S b ⟶ S c ⊗ S d)
    (k : ∀ e, T.V c d e → T.V a b e → ℂ)
    (h : ∀ e (φ : T.V a b e) (ω : T.V c d e),
      σ.split a b e φ ≫ f ≫ σ.fuse ω = k e ω φ • 𝟙 (S e)) :
    f = ∑ r : Σ e, T.V c d e × T.V a b e, k r.1 r.2.1 r.2.2 •
      (σ.fuse r.2.2 ≫ σ.split c d r.1 r.2.1) := by
  refine σ.hom_ext fun e φ => ?_
  conv_lhs => rw [← Category.comp_id f, ← σ.sum_fuse_split c d]
  simp only [Preadditive.comp_sum, Linear.comp_smul, ← Category.assoc]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e, Fintype.sum_eq_single e, Fintype.sum_prod_type]
  · rw [← Fintype.sum_prod_type']
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Category.assoc, σ.split_fuse, ite_comp, zero_comp, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Category.id_comp]
    rw [← Category.assoc f, ← Category.assoc (σ.split a b e φ), h, Linear.smul_comp,
      Category.id_comp]
  · intro x hx
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [σ.hom_eq_zero (Ne.symm hx) (σ.split a b e φ ≫ σ.fuse t.2), zero_comp, smul_zero]
  · intro x hx
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [σ.hom_eq_zero (Ne.symm hx) ((σ.split a b e φ ≫ f) ≫ σ.fuse t), zero_comp]

/-- The moving end passes the waiting junction along the branching. -/
theorem pass_up (above : Bool) {s U X W : M} (ψ : T.V s X U) (ψ₀ : T.V s X W) :
    σ.passPicture above ψ ψ₀ = ∑ r : Σ X', T.V s W X' × T.V s U X',
      passCoeff B above ψ ψ₀ r.2.1 r.2.2 • (σ.fuse r.2.2 ≫ σ.split s W r.1 r.2.1) :=
  σ.eq_sum_fuse_split _ (fun _ ψ' ψ₀' => passCoeff B above ψ ψ₀ ψ' ψ₀')
    fun _ φ ω => σ.split_passPicture_fuse above ψ ψ₀ ω φ

end Splittings

end LatticeConjectures.Skein
