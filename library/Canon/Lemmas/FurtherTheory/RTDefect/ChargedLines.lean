/-
Pairs of lines with a parity in a pointed category.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.FurtherTheory.RTDefect.BraidedCompletion
import Canon.Lemmas.FurtherTheory.RTDefect.PointedMapBraided
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.PointedPivotal
import Mathlib.RingTheory.PiTensorProduct

/-!
# Lines of two charges

Two homomorphisms `c 0` and `c 1` from the group of two elements to an abelian group `G` with a
bicharacter carry lines with a parity to lines in `G`.  If their values are independent, then the
morphisms between products of two such lines are the tensors of the morphisms of the lines.

## Main results

* `FurtherTheory.RTDefect.exists_pair_homEquiv`: the morphisms between products of lines.
* `FurtherTheory.RTDefect.exists_pair_biproduct`: if the two charges generate `G`, then every object
  is a direct sum of products of lines.
* `FurtherTheory.RTDefect.twist_ne_refl`: the twist of scalars that are not all one is not trivial.
-/

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open scoped TensorProduct

noncomputable section

attribute [local instance] Mat_.instMonoidalCategory_canon Mat_.instBraidedCategory_canon
  Mat_.embeddingFunctorMonoidal Mat_.embeddingBraided TensorCat.matCompletionLinear

namespace FurtherTheory.RTDefect

/-- The group of two elements, in the universe of the objects. -/
abbrev Parity : Type 1 := ULift.{1} (ZMod 2)

/-- The lines with a parity, with trivial braiding. -/
abbrev ParityLines : Type 1 :=
  Pointed (Pointed.trivialBicharacter ℚ Parity)

/-- The sign of two odd lines of super vector spaces. -/
def superParity : Bicharacter Parity ℚ where
  toFun x y := (Pointed.superBicharacter ℚ).toFun x.down y.down
  map_add_left x y z := (Pointed.superBicharacter ℚ).map_add_left x.down y.down z.down
  map_add_right x y z := (Pointed.superBicharacter ℚ).map_add_right x.down y.down z.down

/-- The lines with a parity, with the braiding of super vector spaces. -/
abbrev SuperLines : Type 1 :=
  Pointed superParity

/-- The identity is a twist of the lines of super vector spaces. -/
theorem isTwist_superLines : IsTwist (Iso.refl (𝟭 SuperLines)) := fun X Y =>
  Pointed.hom_ext (by
    have h : ∀ x y : ZMod 2, Pointed.superSign x y * Pointed.superSign y x = 1 := by decide
    have h₁ := congrArg (fun u : ℤˣ => ((Units.map (Int.castRingHom ℚ : ℤ →* ℚ) u : ℚˣ) : ℚ))
      (h X.deg.down Y.deg.down)
    rw [map_mul, map_one, Units.val_mul, Units.val_one] at h₁
    change (1 : ℚ) = _ * (_ * (1 * 1))
    rw [mul_one, mul_one]
    exact h₁.symm)

variable {G : Type 1} [AddCommGroup G]

/-- The identity is a twist of the lines of a group with trivial braiding. -/
theorem isTwist_refl_trivial :
    IsTwist (Iso.refl (𝟭 (Pointed (Pointed.trivialBicharacter ℚ G)))) := fun _ _ =>
  Pointed.hom_ext (by
    change (1 : ℚ) = ((1 : ℚˣ) : ℚ) * (((1 : ℚˣ) : ℚ) * (1 * 1))
    norm_num)

/-- The identity is a twist of the sums of such lines. -/
theorem isTwist_refl_trivial_sums :
    IsTwist (Iso.refl (𝟭 (Mat_ (Pointed (Pointed.trivialBicharacter ℚ G))))) := by
  have h := Mat_.isTwist_twist (isTwist_refl_trivial (G := G))
  rwa [show Mat_.twist (Iso.refl (𝟭 (Pointed (Pointed.trivialBicharacter ℚ G)))) = Iso.refl _ from
    Iso.ext (NatTrans.ext (funext fun Z =>
      (Mat_.twist_hom_app _ Z).trans (Mat_.id_eq_mono Z).symm))] at h

/-- Sums of lines with trivial braiding have no monodromy. -/
theorem braiding_trivial (X Y : Mat_ (Pointed (Pointed.trivialBicharacter ℚ G))) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  simpa using (isTwist_refl_trivial_sums X Y).symm

/-- The two charges of the lines with a pair of parities. -/
def charge : Fin 2 → (Parity →+ Parity × Parity) :=
  ![AddMonoidHom.inl Parity Parity, AddMonoidHom.inr Parity Parity]

theorem charge_add (x y : Parity) : charge 0 x + charge 1 y = (x, y) :=
  Prod.ext (add_zero x) (zero_add y)

variable (b : Bicharacter G ℚ)

/-- The twist of scalars that are not all one is not trivial. -/
theorem twist_ne_refl {t : G → ℚˣ} {g : G} (h : (t g : ℚ) ≠ 1) :
    Mat_.twist (Pointed.autOfUnits (b := b) t) ≠ Iso.refl _ := fun h₁ => by
  have h₂ := (embedding_map_app (Pointed.autOfUnits (b := b) t) ⟨g⟩).trans
    (congrArg (fun τ : 𝟭 (Mat_ (Pointed b)) ≅ 𝟭 _ => τ.hom.app _) h₁)
  exact h (congrArg Pointed.scalar ((Mat_.embedding (Pointed b)).map_injective
    (h₂.trans ((Mat_.embedding (Pointed b)).map_id _).symm)))

variable (c : Fin 2 → (Parity →+ G))

/-- The lines of one charge. -/
abbrev chargedLines (i : Fin 2) : ParityLines ⥤ Mat_ (Pointed b) :=
  Pointed.mapDeg _ b (c i) ⋙ Mat_.embedding _

/-- If the lines of one charge have no braiding, their functor is braided. -/
@[instance_reducible]
def chargedLinesBraided (i : Fin 2) (h : ∀ x y, b.toFun (c i x) (c i y) = 1) :
    (chargedLines b c i).Braided :=
  let _ := Pointed.mapDegBraided (Pointed.trivialBicharacter ℚ Parity) b (c i) h
  inferInstance

/-- The twist of scalars is trivial on the lines of a charge on whose values they are one. -/
theorem twist_chargedLines {t : G → ℚˣ} (i : Fin 2) (X : ParityLines) (h : t (c i X.deg) = 1) :
    (Mat_.twist (Pointed.autOfUnits (b := b) t)).hom.app ((chargedLines b c i).obj X) =
      (chargedLines b c i).map (𝟙 X) :=
  (embedding_map_app _ _).symm.trans (congrArg (Mat_.embedding (Pointed b)).map
    (Pointed.hom_ext (congrArg Units.val h)))

/-- The product of a line of each charge. -/
abbrev pairLine (X : Fin 2 → ParityLines) : Mat_ (Pointed b) :=
  (chargedLines b c 0).obj (X 0) ⊗ ((chargedLines b c 1).obj (X 1) ⊗ 𝟙_ _)

/-- The product of a line of each charge is a line. -/
def pairLineIso (X : Fin 2 → ParityLines) :
    pairLine b c X ≅ (Mat_.embedding (Pointed b)).obj
      ((Pointed.mapDeg _ b (c 0)).obj (X 0) ⊗ (Pointed.mapDeg _ b (c 1)).obj (X 1)) :=
  whiskerLeftIso _ (ρ_ ((chargedLines b c 1).obj (X 1))) ≪≫
    Functor.Monoidal.μIso (Mat_.embedding (Pointed b)) _ _

theorem pairLineIso_naturality {X Y : Fin 2 → ParityLines} (f : ∀ i, X i ⟶ Y i) :
    ((chargedLines b c 0).map (f 0) ⊗ₘ ((chargedLines b c 1).map (f 1) ⊗ₘ 𝟙 (𝟙_ _))) ≫
        (pairLineIso b c Y).hom =
      (pairLineIso b c X).hom ≫ (Mat_.embedding (Pointed b)).map
        ((Pointed.mapDeg _ b (c 0)).map (f 0) ⊗ₘ (Pointed.mapDeg _ b (c 1)).map (f 1)) := by
  have h : ((chargedLines b c 0).map (f 0) ⊗ₘ ((chargedLines b c 1).map (f 1) ⊗ₘ 𝟙 (𝟙_ _))) ≫
      (chargedLines b c 0).obj (Y 0) ◁ (ρ_ ((chargedLines b c 1).obj (Y 1))).hom =
    (chargedLines b c 0).obj (X 0) ◁ (ρ_ ((chargedLines b c 1).obj (X 1))).hom ≫
      ((chargedLines b c 0).map (f 0) ⊗ₘ (chargedLines b c 1).map (f 1)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, tensorHom_id, rightUnitor_naturality]
  change _ ≫ (chargedLines b c 0).obj (Y 0) ◁ (ρ_ ((chargedLines b c 1).obj (Y 1))).hom ≫
      Functor.LaxMonoidal.μ (Mat_.embedding (Pointed b)) _ _ =
    ((chargedLines b c 0).obj (X 0) ◁ (ρ_ ((chargedLines b c 1).obj (X 1))).hom ≫
      Functor.LaxMonoidal.μ (Mat_.embedding (Pointed b)) _ _) ≫ _
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (Functor.LaxMonoidal.μ_natural (Mat_.embedding (Pointed b))
    ((Pointed.mapDeg _ b (c 0)).map (f 0)) ((Pointed.mapDeg _ b (c 1)).map (f 1)))

/-- If the charges are independent, the morphisms between products of lines are the tensors of the
morphisms of the lines. -/
theorem exists_pair_homEquiv
    (hc : ∀ x y x' y', c 0 x + c 1 y = c 0 x' + c 1 y' → x = x' ∧ y = y')
    (X Y : Fin 2 → ParityLines) :
    ∃ e : (⨂[ℚ] i, (X i ⟶ Y i)) ≃ₗ[ℚ] (pairLine b c X ⟶ pairLine b c Y),
      ∀ f : ∀ i, X i ⟶ Y i, e (tprod ℚ f) =
        (chargedLines b c 0).map (f 0) ⊗ₘ ((chargedLines b c 1).map (f 1) ⊗ₘ 𝟙 (𝟙_ _)) := by
  let P (Z : Fin 2 → ParityLines) : Pointed b :=
    (Pointed.mapDeg _ b (c 0)).obj (Z 0) ⊗ (Pointed.mapDeg _ b (c 1)).obj (Z 1)
  have hP (Z) : (P Z).deg = c 0 (Z 0).deg + c 1 (Z 1).deg := rfl
  let j : (P X ⟶ P Y) ≃ₗ[ℚ] (pairLine b c X ⟶ pairLine b c Y) :=
    (embeddingHomLinearEquiv ℚ _ _ _).trans
      (Linear.homCongr ℚ (pairLineIso b c X).symm (pairLineIso b c Y).symm)
  by_cases h : ∀ i, (X i).deg = (Y i).deg
  · have h' : (P X).deg = (P Y).deg := by rw [hP, hP, h, h]
    let e := (PiTensorProduct.congr fun i => Pointed.homEquiv (h i)).trans
      ((constantBaseRingEquiv (Fin 2) ℚ).toLinearEquiv.trans (Pointed.homEquiv h').symm)
    refine ⟨e.trans j, fun f => ?_⟩
    have he : e (tprod ℚ f) = (Pointed.mapDeg _ b (c 0)).map (f 0) ⊗ₘ
        (Pointed.mapDeg _ b (c 1)).map (f 1) := Pointed.hom_ext (by
      change constantBaseRingEquiv (Fin 2) ℚ (PiTensorProduct.congr _ (tprod ℚ f)) = _
      rw [congr_tprod, constantBaseRingEquiv_tprod, Fin.prod_univ_two]
      rfl)
    refine (congrArg j he).trans ((congrArg (· ≫ (pairLineIso b c Y).inv)
      (pairLineIso_naturality b c f).symm).trans ?_)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · have h' : (P X).deg ≠ (P Y).deg := fun h' => h fun i => by
      have := hc _ _ _ _ h'
      fin_cases i
      exacts [this.1, this.2]
    obtain ⟨i, hi⟩ := not_forall.1 h
    have h₀ (f : ∀ i, X i ⟶ Y i) : tprod ℚ f = 0 :=
      MultilinearMap.map_coord_zero _ i (Pointed.hom_ext (Pointed.scalar_eq_zero (f i) hi))
    have : Subsingleton (⨂[ℚ] i, (X i ⟶ Y i)) := subsingleton_of_forall_eq 0 fun t => by
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r f => rw [h₀, smul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    have : Subsingleton (P X ⟶ P Y) := ⟨fun f g => Pointed.hom_ext (by
      rw [Pointed.scalar_eq_zero f h', Pointed.scalar_eq_zero g h'])⟩
    have := j.symm.toEquiv.subsingleton
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ => Subsingleton.elim _ _⟩

/-- If the two charges generate the group, every object is a direct sum of products of lines. -/
theorem exists_pair_biproduct (hs : ∀ g, ∃ x y, c 0 x + c 1 y = g) (Z : Mat_ (Pointed b)) :
    ∃ (m : ℕ) (X : Fin m → Fin 2 → ParityLines) (B : Limits.Bicone fun a => pairLine b c (X a)),
      Nonempty B.IsBilimit ∧ Nonempty (B.pt ≅ Z) := by
  obtain ⟨m, a, B, ⟨hB⟩, hZ⟩ := exists_bicone_embedding Z
  choose x y hxy using hs
  let X (l : Fin m) (i : Fin 2) : ParityLines := ⟨![x (a l).deg, y (a l).deg] i⟩
  let s (l : Fin m) : (Mat_.embedding (Pointed b)).obj (a l) ≅ pairLine b c (X l) :=
    (Mat_.embedding (Pointed b)).mapIso (Pointed.isoOfUnit 1 (hxy _).symm) ≪≫
      (pairLineIso b c (X l)).symm
  refine ⟨m, X,
    { pt := B.pt
      π := fun l => B.π l ≫ (s l).hom
      ι := fun l => (s l).inv ≫ B.ι l
      ι_π := fun l l' => ?_ }, ⟨Limits.isBilimitOfTotal _ ?_⟩, hZ⟩
  · rw [Category.assoc, ← Category.assoc (B.ι l), B.ι_π]
    split_ifs with h
    · subst h; simp
    · simp
  · simpa using Limits.IsBilimit.total hB

end FurtherTheory.RTDefect

end
