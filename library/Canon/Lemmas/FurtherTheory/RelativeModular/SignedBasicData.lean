/-
The existence of basic data with signs.
-/
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.Indicator
import Canon.RelativeModular.Spherical.SignedBasicData

/-!
# The existence of basic data with signs

The two pairings of a simple object with itself that an isomorphism with its dual gives differ by a
sign, the second Frobenius–Schur indicator of the object. Hence a family of simple objects `V i` of
a pivotal category, with no non-zero morphism between two different ones, has basic data with signs
for every map `i ↦ i*` of the indices such that `V i` is isomorphic to the dual of `V i*`.

## Main results

* `FurtherTheory.BasicData.signed`: basic data are basic data with signs.
* `FurtherTheory.SignedBasicData.unsigned`: and conversely, when the signs are `1`.
* `FurtherTheory.sign_eq_indicator`: the sign of an object isomorphic to its own dual.
* `FurtherTheory.nonempty_signedBasicData`: basic data with signs for a given map of the indices.
* `FurtherTheory.exists_signedBasicData`: the existence of basic data with signs.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A sign acts on the morphisms of a linear category through its image in the ring. -/
theorem units_smul_eq_cast_smul (k : Type w) [Ring k] [Linear k C] (s : ℤˣ) {X Y : C} (f : X ⟶ Y) :
    s • f = ((s : ℤ) : k) • f := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

variable [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The pairings of two isomorphisms differ by a sign when one isomorphism is, with this sign, the
dual of the other one after the pivotal isomorphism. -/
theorem signedFamilyIso_iff {V W : C} (w : V ≅ (Wᘁ : C)) (w' : W ≅ (Vᘁ : C)) (s : ℤˣ) :
    w'.hom ▷ V ≫ ε_ V (Vᘁ : C) =
        s • (W ◁ w.hom ≫ (PivotalCategoryB.pivotalIso W).hom ▷ (Wᘁ : C) ≫
          ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C)) ↔
      w'.hom = s • ((PivotalCategoryB.pivotalIso W).hom ≫ rightAdjointMate w.hom) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using familyIso_iff w w'
  · have hn : (-w'.hom) ▷ V = -(w'.hom ▷ V) := (tensorRight V).map_neg
    have h := familyIso_iff w (-w')
    rw [Preadditive.neg_iso_hom, hn, Preadditive.neg_comp, neg_eq_iff_eq_neg,
      neg_eq_iff_eq_neg] at h
    simpa using h

/-- The relation of two isomorphisms whose pairings differ by a sign is symmetric. -/
theorem signedFamilyIso_symm {V W : C} {w : V ≅ (Wᘁ : C)} {w' : W ≅ (Vᘁ : C)} {s : ℤˣ}
    (h : w'.hom ▷ V ≫ ε_ V (Vᘁ : C) =
      s • (W ◁ w.hom ≫ (PivotalCategoryB.pivotalIso W).hom ▷ (Wᘁ : C) ≫
        ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C))) :
    w.hom ▷ W ≫ ε_ W (Wᘁ : C) =
      s • (V ◁ w'.hom ≫ (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫
        ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using familyIso_symm (by simpa using h)
  · have hR : (-w'.hom) ▷ V = -(w'.hom ▷ V) := (tensorRight V).map_neg
    have hL : V ◁ (-w'.hom) = -(V ◁ w'.hom) := (tensorLeft V).map_neg
    simpa [hL] using familyIso_symm (w := w) (w' := -w') (by simp [hR, h])

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] {I : Type*} {V : I → C}

/-- The two pairings of `V` with itself that an isomorphism with its dual gives differ by a sign
when the endomorphisms of `V` are the scalars. -/
theorem exists_sign_pairing_eq {V : C} (hV : ModifiedTrace.IsSimple k V) (u : V ≅ (Vᘁ : C)) :
    ∃ s : ℤˣ, u.hom ▷ V ≫ ε_ V (Vᘁ : C) =
      s • (V ◁ u.hom ≫ (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫
        ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) := by
  obtain ⟨w, hw, -⟩ := existsUnique_familyIso u
  obtain ⟨c, hc⟩ := hV.2 (w.hom ≫ u.inv)
  have hwu : w.hom = c • u.hom := by
    rw [← Category.comp_id w.hom, ← u.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  have hw' := (familyIso_iff _ _).1 (familyIso_symm hw)
  rw [hwu, show rightAdjointMate (c • u.hom) = c • rightAdjointMate u.hom by
    simp [rightAdjointMate], Linear.comp_smul, ← (familyIso_iff _ _).1 hw, hwu, smul_smul] at hw'
  have hcc : c * c = 1 := hV.1 (by
    change (c * c) • 𝟙 V = (1 : k) • 𝟙 V
    rw [← u.hom_inv_id, ← Linear.smul_comp, ← hw', one_smul])
  rw [hwu, MonoidalLinear.smul_whiskerRight, Linear.smul_comp] at hw
  rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
  · exact ⟨1, by rw [← hw, one_smul, one_smul]⟩
  · exact ⟨-1, by rw [← hw, neg_smul, one_smul, Units.neg_smul, one_smul, neg_neg]⟩

/-- The sign by which the two pairings of `V` with itself differ is the second Frobenius–Schur
indicator of `V`. -/
theorem sign_eq_indicator {V : C} (hV : ModifiedTrace.IsSimple k V) {u : V ≅ (Vᘁ : C)} {s : ℤˣ}
    (h : u.hom ▷ V ≫ ε_ V (Vᘁ : C) =
      s • (V ◁ u.hom ≫ (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫
        ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C))) : ((s : ℤ) : k) = FrobeniusSchur.indicator k 2 V := by
  have hiff := FurtherTheorems.RelativeSpherical.pairing_eq_iff_indicator hV u
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [hiff.1 (by rw [h, one_smul])]
    simp
  rcases mul_self_eq_one_iff.1 (FurtherTheorems.RelativeSpherical.indicator_two_mul_self hV u) with
    h1 | h1
  · have h2 := (signedFamilyIso_iff _ _ _).1 h
    rw [← (familyIso_iff _ _).1 (hiff.2 h1), units_smul_eq_cast_smul k] at h2
    refine hV.1 ?_
    change _ • 𝟙 V = _ • 𝟙 V
    rw [h1, one_smul, ← u.hom_inv_id, ← Linear.smul_comp, ← h2]
  · rw [h1]
    simp

/-- The sign of a simple object isomorphic to its own dual is its second Frobenius–Schur
indicator. -/
theorem cast_indicatorSign {V : C} (hV : ModifiedTrace.IsSimple k V) (u : V ≅ (Vᘁ : C)) :
    ((indicatorSign k V : ℤ) : k) = FrobeniusSchur.indicator k 2 V := by
  have h := FurtherTheorems.RelativeSpherical.indicator_two_mul_self hV u
  rw [indicatorSign]
  split_ifs with h'
  · rcases h' with h0 | h1
    · simp [h0] at h
    · simp [h1]
  · simp [(mul_self_eq_one_iff.1 h).resolve_left fun h1 => h' (.inr h1)]

/-- The sign of an object is `1` when there is no non-zero morphism from its dual. -/
theorem indicatorSign_eq_one {V : C} (hV : ∀ f : (Vᘁ : C) ⟶ V, f = 0) : indicatorSign k V = 1 :=
  if_pos (.inl (FurtherTheorems.RelativeSpherical.indicator_two_eq_zero hV))

/-- The objects of basic data have the sign `1`. -/
theorem BasicData.indicatorSign_eq_one (D : BasicData k V) (i : I) : indicatorSign k (V i) = 1 :=
  if_pos ((FurtherTheorems.RelativeSpherical.nonempty_basicData_iff D.isSimple D.hom_eq_zero
    fun i => ⟨_, ⟨D.iso i _ rfl⟩⟩).1 ⟨D⟩ i)

/-- Basic data are basic data with signs, all of them `1`. -/
def BasicData.signed (D : BasicData k V) : SignedBasicData k V D.star where
  star_star := D.star_star
  isSimple := D.isSimple
  hom_eq_zero := D.hom_eq_zero
  iso := D.iso
  pairing_eq i j h h' := by
    rw [D.indicatorSign_eq_one i, one_smul]
    exact D.pairing_eq i j h h'

/-- Basic data with signs are basic data when all the signs are `1`. -/
def SignedBasicData.unsigned {star : I → I} (D : SignedBasicData k V star)
    (h : ∀ i, indicatorSign k (V i) = 1) : BasicData k V where
  star := star
  star_star := D.star_star
  isSimple := D.isSimple
  hom_eq_zero := D.hom_eq_zero
  iso := D.iso
  pairing_eq i j hij hji := by rw [D.pairing_eq i j hij hji, h i, one_smul]

/-- Simple objects `V i` without non-zero morphisms between different ones have basic data with
signs for every map `i ↦ i*` of the indices such that `V i` is isomorphic to the dual of `V i*`. -/
theorem nonempty_signedBasicData {star : I → I} (hs : ∀ i, ModifiedTrace.IsSimple k (V i))
    (h0 : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0)
    (hd : ∀ i, Nonempty (V i ≅ ((V (star i))ᘁ : C))) : Nonempty (SignedBasicData k V star) := by
  have hinv : ∀ i, star (star i) = i := fun i => by
    obtain ⟨w, -⟩ := existsUnique_familyIso (hd (star i)).some
    exact BasicData.index_eq_of_iso hs h0 (w ≪≫ (hd i).some.symm)
  have hone {i j : I} (e : V i ≅ ((V j)ᘁ : C)) (hij : i ≠ j) : indicatorSign k (V j) = 1 :=
    indicatorSign_eq_one fun f => by
      rw [← cancel_epi e.hom, h0 i j hij (e.hom ≫ f), Limits.comp_zero]
  have hsign {i j : I} (e : V i ≅ ((V j)ᘁ : C)) :
      indicatorSign k (V j) = indicatorSign k (V i) := by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    · rw [hone e hij, hone (existsUnique_familyIso e).choose hij.symm]
  obtain ⟨f, hf⟩ := exists_symmetric_choice (r := fun i j => star i = j)
    (T := fun i j => V i ≅ ((V j)ᘁ : C)) (fun i j w w' => w'.hom ▷ V i ≫ ε_ (V i) ((V i)ᘁ : C) =
      indicatorSign k (V i) • (V j ◁ w.hom ≫
        (PivotalCategoryB.pivotalIso (V j)).hom ▷ ((V j)ᘁ : C) ≫
          ε_ ((V j)ᘁ : C) (((V j)ᘁ : C)ᘁ : C)))
    (fun i j w w' h => by
      rw [hsign w]
      exact signedFamilyIso_symm h) fun i j h => by
      subst h
      obtain ⟨w, hw, -⟩ := existsUnique_familyIso (hd i).some
      refine ⟨(hd i).some, indicatorSign k (V i) • w, (signedFamilyIso_iff _ _ _).2 ?_⟩
      rw [Preadditive.smul_iso_hom, (familyIso_iff _ _).1 hw]
  refine ⟨⟨hinv, hs, h0, f, fun i j h h' => hf i j h h' fun hij => ?_⟩⟩
  subst hij
  obtain ⟨s, hu⟩ := exists_sign_pairing_eq (hs i) (f i i h)
  refine ⟨f i i h, ?_⟩
  rw [hu, units_smul_eq_cast_smul k, units_smul_eq_cast_smul k, sign_eq_indicator (hs i) hu,
    cast_indicatorSign (hs i) (f i i h)]

/-- Simple objects without non-zero morphisms between different ones have basic data with signs when
the dual of every one of them is isomorphic to one of them. -/
theorem exists_signedBasicData (hs : ∀ i, ModifiedTrace.IsSimple k (V i))
    (h0 : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0)
    (hd : ∀ i, ∃ j, Nonempty (V i ≅ ((V j)ᘁ : C))) :
    ∃ star : I → I, Nonempty (SignedBasicData k V star) := by
  choose star hstar using hd
  exact ⟨star, nonempty_signedBasicData hs h0 hstar⟩

end FurtherTheory
