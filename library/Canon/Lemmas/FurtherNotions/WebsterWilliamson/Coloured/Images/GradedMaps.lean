import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Correspondences

/-!
# Maps to the direct images of all twists

The maps from an object to the direct images of the twists of the constant sheaf form a group, for
all twists together. It has inverse images and products with the powers of Chern classes. For a
correspondence, the inverse image of a family of maps has coefficients with respect to these powers.

## Main definitions

* `FurtherNotions.WebsterWilliamson.ClosedOver.Maps F ℓ X P`: the maps for all twists.
* `FurtherNotions.WebsterWilliamson.ClosedOver.Hom.pullMaps f`: the inverse images.
* `FurtherNotions.WebsterWilliamson.ClosedOver.mulMaps c χ i`: the products with a power.

## Main results

* `FurtherNotions.WebsterWilliamson.Correspondence.exists_coefficients`: the coefficients.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- For every integer, let there be maps to members of families of objects. Then there are families
of maps with these members. -/
theorem exists_hom_family {C ι : Type*} [Category* C] {X : C} {Y : ι → ℤ → C} (d : ι → ℤ)
    {p : ∀ b, (∀ i, X ⟶ Y i (b - d i)) → Prop} (h : ∀ b, ∃ w, p b w) :
    ∃ v : ∀ i b, X ⟶ Y i b, ∀ b, p b fun i ↦ v i (b - d i) := by
  choose w hw using h
  have key (i : ι) (b b' : ℤ) (h : b' = b) :
      w b' i ≫ eqToHom (congrArg (Y i) (congrArg (· - d i) h)) = w b i := by
    subst h
    exact Category.comp_id _
  refine ⟨fun i b ↦ w (b + d i) i ≫ eqToHom (congrArg (Y i) (add_sub_cancel_right b (d i))),
    fun b ↦ ?_⟩
  exact (congrArg (p b) (funext fun i ↦ key i b _ (sub_add_cancel b (d i)))).mpr (hw b)

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S : QuotientStack k}

namespace ClosedOver

variable (F ℓ) in
/-- The maps from an object to the direct images of all twists. -/
abbrev Maps (X : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))) (P : ClosedOver S) :
    Type _ :=
  ∀ b : ℤ, X ⟶ P.image F ℓ b

variable {P Q Q' : ClosedOver S} {X : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}

/-- The inverse images of maps to direct images. -/
def Hom.pullMaps (f : P.Hom Q) : Maps F ℓ X Q →+ Maps F ℓ X P :=
  .mk' (fun u b ↦ u b ≫ f.pull F ℓ b) fun _ _ ↦ funext fun _ ↦ Preadditive.add_comp ..

/-- The inverse images for a composite of two maps. -/
theorem Hom.pullMaps_pullMaps (f : P.Hom Q) (g : Q.Hom Q') {e : P.Hom Q'}
    (h : g.toMap.comp f.toMap = e.toMap) (u : Maps F ℓ X Q') :
    f.pullMaps (g.pullMaps u) = e.pullMaps u :=
  funext fun b ↦ (Category.assoc _ _ _).trans (congrArg (u b ≫ ·) (g.pull_comp_pull f e h b))

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

/-- The products with a power of a Chern class. -/
def mulMaps (χ : Character P.source) (i : ℕ) : Maps F ℓ X P →+ Maps F ℓ X P :=
  .mk' (fun u b ↦ u (b - i) ≫ mulPow c χ (sub_add_cancel b i)) fun _ _ ↦
    funext fun _ ↦ Preadditive.add_comp ..

theorem mulMaps_apply (χ : Character P.source) {i : ℕ} (u : Maps F ℓ X P) {b b' : ℤ}
    (h : b + i = b') : mulMaps c χ i u b' = u b ≫ mulPow c χ h := by
  obtain rfl : b = b' - i := eq_sub_of_add_eq h
  rfl

/-- The inverse images of products with powers of a Chern class. -/
theorem Hom.pullMaps_mulMaps (f : P.Hom Q) {χ : Character Q.source} {χ' : Character P.source}
    (hχ : χ.pullback f.toMap = χ') (i : ℕ) (u : Maps F ℓ X Q) :
    f.pullMaps (mulMaps c χ i u) = mulMaps c χ' i (f.pullMaps u) :=
  funext fun _ ↦ (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (f.mulPow_comp_pull c hχ _)).trans
    (Category.assoc _ _ _).symm)

end ClosedOver

namespace Correspondence

open ClosedOver

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ} {Q Q' : ClosedOver S} {K : Correspondence Q Q'} {n : ℕ}
  (hK : K.right.IsSplit c K.character n)
  {X : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}

/-- The coefficients of the inverse images of maps to the direct images. The last one is the
composite with the map that the correspondence gives. -/
theorem exists_coefficients (u : Maps F ℓ X Q) : ∃ a : Fin (n + 1) → Maps F ℓ X Q',
    K.left.pullMaps u = ∑ i : Fin (n + 1), mulMaps c K.character i (K.right.pullMaps (a i)) ∧
      ∀ {b b' : ℤ} (h : b' + n = b), a (Fin.last n) b' = u b ≫ arrow hK h := by
  have ht (b : ℤ) (i : Fin (n + 1)) : b - (i : ℕ) + (i : ℕ) = b := sub_add_cancel b _
  obtain ⟨a, ha⟩ := exists_hom_family (X := X) (Y := fun _ : Fin (n + 1) ↦ Q'.image F ℓ)
    (fun i ↦ ((i : ℕ) : ℤ)) (p := fun b w ↦ ∀ i, w i =
      u b ≫ (hK b (fun i ↦ b - (i : ℕ)) (ht b)).coefficient (K.left.pull F ℓ b) i)
    fun _ ↦ ⟨_, fun _ ↦ rfl⟩
  refine ⟨a, funext fun b ↦ ?_, fun {b b'} h ↦ ?_⟩
  · rw [Finset.sum_apply]
    refine (congrArg (u b ≫ ·) ((hK b _ (ht b)).sum_coefficient (K.left.pull F ℓ b))).symm.trans
      ((Preadditive.comp_sum ..).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [mulMaps_apply c K.character _ (ht b i)]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (ha b i).symm).trans (Category.assoc _ _ _).symm
  · obtain rfl : b' = b - ((Fin.last n : Fin (n + 1)) : ℕ) := eq_sub_of_add_eq h
    exact (ha b (Fin.last n)).trans (congrArg (u b ≫ ·) (arrow_eq hK (ht b)).symm)

end Correspondence

end FurtherNotions.WebsterWilliamson
