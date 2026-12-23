/-
Pseudofunctors between completions of graded bicategories.
-/
import Canon.Bicategory.Shifted
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Pseudofunctors on shifted 1-morphisms and on formal sums

A pseudofunctor that is additive on 2-morphisms extends to the formal direct sums of
1-morphisms, entry by entry.  If it also preserves degrees and its constraints have degree zero
it extends to the shifted 1-morphisms, keeping the shift.

* `FoamCat.matDiag`: an invertible diagonal matrix.
* `FoamCat.formalSumsPseudofunctor`: the extension to formal direct sums.
* `FoamCat.shiftedPseudofunctor`: the extension to shifted 1-morphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory Bicategory

namespace FoamCat

section Diagonal

variable {C : Type u₁} [Category.{w₁} C] [Preadditive C] {ι : Type} [Fintype ι] {X Y Z : ι → C}

open scoped Classical in
/-- The matrix with the morphisms `φ i` on the diagonal and zeros elsewhere. -/
def matDiag (φ : ∀ i, X i ⟶ Y i) : (⟨ι, X⟩ : Mat_ C) ⟶ ⟨ι, Y⟩ :=
  fun i j => if h : i = j then φ i ≫ eqToHom (congrArg Y h) else 0

/-- Composition with a diagonal matrix on the left acts on each row. -/
theorem matDiag_comp_apply {N : Mat_ C} (φ : ∀ i, X i ⟶ Y i) (g : (⟨ι, Y⟩ : Mat_ C) ⟶ N)
    (i : ι) (j : N.ι) : (matDiag φ ≫ g) i j = φ i ≫ g i j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single i]
  · simp [matDiag]
  · intro l _ hl
    simp [matDiag, Ne.symm hl]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Composition with a diagonal matrix on the right acts on each column. -/
theorem comp_matDiag_apply {M : Mat_ C} (g : M ⟶ (⟨ι, X⟩ : Mat_ C)) (φ : ∀ i, X i ⟶ Y i)
    (i : M.ι) (j : ι) : (g ≫ matDiag φ) i j = g i j ≫ φ j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single j]
  · simp [matDiag]
  · intro l _ hl
    simp [matDiag, hl]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- The diagonal matrix of identities is the identity. -/
theorem matDiag_id : matDiag (fun i => 𝟙 (X i)) = 𝟙 _ := by
  classical
  ext i j
  simp [matDiag, Mat_.id_apply]

/-- Diagonal matrices compose entry by entry. -/
theorem matDiag_comp (φ : ∀ i, X i ⟶ Y i) (ψ : ∀ i, Y i ⟶ Z i) :
    matDiag φ ≫ matDiag ψ = matDiag fun i => φ i ≫ ψ i := by
  ext i j
  rw [matDiag_comp_apply]
  unfold matDiag
  split_ifs <;> simp

/-- An isomorphism on every entry gives an isomorphism of formal direct sums. -/
@[simps]
def matDiagIso (e : ∀ i, X i ≅ Y i) : (⟨ι, X⟩ : Mat_ C) ≅ ⟨ι, Y⟩ where
  hom := matDiag fun i => (e i).hom
  inv := matDiag fun i => (e i).inv
  hom_inv_id := by simp [matDiag_comp, matDiag_id]
  inv_hom_id := by simp [matDiag_comp, matDiag_id]

end Diagonal

section FormalSums

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudofunctor takes a horizontal composite to the conjugate of the horizontal
composite. -/
theorem map₂_hcomp₂B (F : Pseudofunctor B C) {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    F.map₂ (hcomp₂B η θ) =
      (F.mapComp f g).hom ≫ hcomp₂B (F.map₂ η) (F.map₂ θ) ≫ (F.mapComp f' g').inv := by
  simp [hcomp₂B]

/-- A pseudofunctor on an associator preceded by three 2-morphisms side by side. -/
theorem map₂_hcomp₂B_associator (F : Pseudofunctor B C) {a b c d : B} {f f' : a ⟶ b}
    {g g' : b ⟶ c} {h h' : c ⟶ d} (η : f ⟶ f') (θ : g ⟶ g') (κ : h ⟶ h') :
    F.map₂ (hcomp₂B (hcomp₂B η θ) κ ≫ (α_ f' g' h').hom) =
      (F.mapComp (f ≫ g) h).hom ≫ (F.mapComp f g).hom ▷ F.map h ≫
        (hcomp₂B (hcomp₂B (F.map₂ η) (F.map₂ θ)) (F.map₂ κ) ≫ (α_ _ _ _).hom) ≫
          F.map f' ◁ (F.mapComp g' h').inv ≫ (F.mapComp f' (g' ≫ h')).inv := by
  simp [hcomp₂B]

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  [∀ a b : C, Preadditive (a ⟶ b)] [LocallyPreadditive C]

omit [LocallyPreadditive B] [LocallyPreadditive C] in
/-- An additive pseudofunctor takes the entries of an identity matrix to those of an identity
matrix. -/
theorem map₂_mat_id_apply (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ) {a b : B} (M : Mat_ (a ⟶ b)) (i j : M.ι) :
    F.map₂ ((𝟙 M : M ⟶ M) i j) =
      (𝟙 (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b)) :
        (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b)) ⟶ _) i j := by
  classical
  by_cases h : i = j
  · subst h
    simp
  · simpa [Mat_.id_apply_of_ne, h] using
      (AddMonoidHom.mk' (fun η : M.X i ⟶ M.X j => F.map₂ η) hadd).map_zero

omit [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] in
/-- A diagonal matrix whiskered on the right by a formal direct sum is diagonal. -/
theorem matCompMap_matDiag_id {a b c : C} {ι : Type} [Fintype ι] {X Y : ι → (a ⟶ b)}
    (φ : ∀ i, X i ⟶ Y i) (N : Mat_ (b ⟶ c)) :
    matCompMap (matDiag φ) (𝟙 N) = matDiag fun p : ι × N.ι => φ p.1 ▷ N.X p.2 := by
  classical
  refine Mat_.hom_ext _ _ fun p q => ?_
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only [matCompMap]
  by_cases h₁ : p₁ = q₁
  · subst h₁
    by_cases h₂ : p₂ = q₂
    · subst h₂
      simp [matDiag, hcomp₂B]
    · simp [matDiag, hcomp₂_zero_right, h₂]
  · simp [matDiag, hcomp₂_zero_left, h₁]

omit [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] in
/-- A diagonal matrix whiskered on the left by a formal direct sum is diagonal. -/
theorem matCompMap_id_matDiag {a b c : C} {ι : Type} [Fintype ι] {X Y : ι → (b ⟶ c)}
    (M : Mat_ (a ⟶ b)) (φ : ∀ i, X i ⟶ Y i) :
    matCompMap (𝟙 M) (matDiag φ) = matDiag fun p : M.ι × ι => M.X p.1 ◁ φ p.2 := by
  classical
  refine Mat_.hom_ext _ _ fun p q => ?_
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only [matCompMap]
  by_cases h₁ : p₁ = q₁
  · subst h₁
    by_cases h₂ : p₂ = q₂
    · subst h₂
      simp [matDiag, hcomp₂B]
    · simp [matDiag, hcomp₂_zero_right, h₂]
  · simp [matDiag, hcomp₂_zero_left, h₁]

omit [LocallyPreadditive B] in
/-- The associator of formal direct sums under an additive pseudofunctor. -/
theorem map₂_matAssocMap (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ) {a b c d : B} (M : Mat_ (a ⟶ b))
    (N : Mat_ (b ⟶ c)) (K : Mat_ (c ⟶ d)) :
    (fun x y => F.map₂ (matAssocMap (𝟙 M) (𝟙 N) (𝟙 K) x y) :
      (⟨(M.ι × N.ι) × K.ι, fun x => F.map ((M.X x.1.1 ≫ N.X x.1.2) ≫ K.X x.2)⟩ :
        Mat_ (F.obj a ⟶ F.obj d)) ⟶
        ⟨M.ι × (N.ι × K.ι), fun y => F.map (M.X y.1 ≫ N.X y.2.1 ≫ K.X y.2.2)⟩) =
      matDiag (fun x : (M.ι × N.ι) × K.ι => (F.mapComp (M.X x.1.1 ≫ N.X x.1.2) (K.X x.2)).hom) ≫
        matCompMap (matDiag fun x : M.ι × N.ι => (F.mapComp (M.X x.1) (N.X x.2)).hom)
          (𝟙 (⟨K.ι, fun i => F.map (K.X i)⟩ : Mat_ (F.obj c ⟶ F.obj d))) ≫
        matAssocMap (𝟙 (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b)))
          (𝟙 (⟨N.ι, fun i => F.map (N.X i)⟩ : Mat_ (F.obj b ⟶ F.obj c)))
          (𝟙 (⟨K.ι, fun i => F.map (K.X i)⟩ : Mat_ (F.obj c ⟶ F.obj d))) ≫
        matCompMap (𝟙 (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b)))
          (matDiag fun y : N.ι × K.ι => (F.mapComp (N.X y.1) (K.X y.2)).inv) ≫
        matDiag fun y : M.ι × (N.ι × K.ι) => (F.mapComp (M.X y.1) (N.X y.2.1 ≫ K.X y.2.2)).inv := by
  refine Mat_.hom_ext _ _ fun x y => ?_
  rw [matCompMap_matDiag_id, matCompMap_id_matDiag, matDiag_comp_apply, matDiag_comp_apply,
    matDiag_comp, comp_matDiag_apply]
  simp only [matAssocMap, map₂_hcomp₂B_associator, map₂_mat_id_apply F hadd, Category.assoc]

omit [LocallyPreadditive B] in
/-- The left unitor of formal direct sums under an additive pseudofunctor. -/
theorem map₂_matLeftUnitMap (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ) {a b : B} (M : Mat_ (a ⟶ b)) :
    (fun x y => F.map₂ (matLeftUnitMap (𝟙 M) x y) :
      (⟨(matOne a).ι × M.ι, fun x => F.map (𝟙 a ≫ M.X x.2)⟩ : Mat_ (F.obj a ⟶ F.obj b)) ⟶
        ⟨M.ι, fun i => F.map (M.X i)⟩) =
      matDiag (fun x : (matOne a).ι × M.ι => (F.mapComp (𝟙 a) (M.X x.2)).hom) ≫
        matCompMap (matDiag fun _ : (matOne a).ι => (F.mapId a).hom)
          (𝟙 (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b))) ≫
        matLeftUnitMap (𝟙 (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b))) := by
  refine Mat_.hom_ext _ _ fun x y => ?_
  rw [matCompMap_matDiag_id, matDiag_comp_apply, matDiag_comp_apply]
  simp [matLeftUnitMap, map₂_mat_id_apply F hadd]

omit [LocallyPreadditive B] in
/-- The right unitor of formal direct sums under an additive pseudofunctor. -/
theorem map₂_matRightUnitMap (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ) {a b : B} (M : Mat_ (a ⟶ b)) :
    (fun x y => F.map₂ (matRightUnitMap (𝟙 M) x y) :
      (⟨M.ι × (matOne b).ι, fun x => F.map (M.X x.1 ≫ 𝟙 b)⟩ : Mat_ (F.obj a ⟶ F.obj b)) ⟶
        ⟨M.ι, fun i => F.map (M.X i)⟩) =
      matDiag (fun x : M.ι × (matOne b).ι => (F.mapComp (M.X x.1) (𝟙 b)).hom) ≫
        matCompMap (𝟙 (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b)))
          (matDiag fun _ : (matOne b).ι => (F.mapId b).hom) ≫
        matRightUnitMap (𝟙 (⟨M.ι, fun i => F.map (M.X i)⟩ : Mat_ (F.obj a ⟶ F.obj b))) := by
  refine Mat_.hom_ext _ _ fun x y => ?_
  rw [matCompMap_id_matDiag, matDiag_comp_apply, matDiag_comp_apply]
  simp [matRightUnitMap, map₂_mat_id_apply F hadd]

attribute [local instance] FormalSums.bicategory

/-- The extension to formal direct sums of a pseudofunctor that is additive on 2-morphisms: it
takes a sum to the sum of the images and a matrix to the matrix of the images. -/
def formalSumsPseudofunctor (F : Pseudofunctor B C)
    (hadd : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g),
      F.map₂ (η + θ) = F.map₂ η + F.map₂ θ) :
    Pseudofunctor (FormalSums B) (FormalSums C) where
  obj a := FormalSums.of (F.obj a.as)
  map M := ⟨M.ι, fun i => F.map (M.X i)⟩
  map₂ φ := fun i j => F.map₂ (φ i j)
  map₂_id {a b} M := Mat_.hom_ext _ _ (map₂_mat_id_apply F hadd M)
  map₂_comp {a b M N K} φ ψ := by
    refine Mat_.hom_ext _ _ fun i j => ?_
    exact (map_sum (AddMonoidHom.mk' (fun η : M.X i ⟶ K.X j => F.map₂ η) hadd)
      (fun l => φ i l ≫ ψ l j) Finset.univ).trans
        (Finset.sum_congr rfl fun l _ => F.map₂_comp (φ i l) (ψ l j))
  mapId a := matDiagIso fun _ => F.mapId a.as
  mapComp M N := matDiagIso fun p => F.mapComp (M.X p.1) (N.X p.2)
  map₂_whisker_left {a b c} M {N N'} ψ := by
    refine Mat_.hom_ext _ _ fun p q => ?_
    show F.map₂ (hcomp₂B ((𝟙 (M : Mat_ _) : (M : Mat_ _) ⟶ M) p.1 q.1) (ψ p.2 q.2)) = _
    rw [map₂_hcomp₂B]
    erw [matDiag_comp_apply, comp_matDiag_apply, map₂_mat_id_apply F hadd M p.1 q.1]
    rfl
  map₂_whisker_right {a b c M M'} φ N := by
    refine Mat_.hom_ext _ _ fun p q => ?_
    show F.map₂ (hcomp₂B (φ p.1 q.1) ((𝟙 (N : Mat_ _) : (N : Mat_ _) ⟶ N) p.2 q.2)) = _
    rw [map₂_hcomp₂B]
    erw [matDiag_comp_apply, comp_matDiag_apply, map₂_mat_id_apply F hadd N p.2 q.2]
    rfl
  map₂_associator M N K := map₂_matAssocMap F hadd M N K
  map₂_left_unitor M := map₂_matLeftUnitMap F hadd M
  map₂_right_unitor M := map₂_matRightUnitMap F hadd M

end FormalSums

section Shifted

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]

open Grading

/-- The extension to shifted 1-morphisms of a pseudofunctor that preserves degrees and whose
constraints have degree zero: it takes `f{t}` to the image of `f` shifted by `t`. -/
def shiftedPseudofunctor (F : Pseudofunctor B C)
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g},
      η ∈ deg f g n → F.map₂ η ∈ deg (F.map f) (F.map g) n)
    (hid : ∀ a : B, (F.mapId a).hom ∈ deg (F.map (𝟙 a)) (𝟙 (F.obj a)) 0)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (F.mapComp f g).hom ∈ deg (F.map (f ≫ g)) (F.map f ≫ F.map g) 0) :
    Pseudofunctor (Shifted B) (Shifted C) where
  obj a := ⟨F.obj a.as⟩
  map f := Shifted.Hom.mk (F.map f.1) f.2
  map₂ η := ⟨F.map₂ η.1, hdeg η.2⟩
  map₂_id _ := Subtype.ext (F.map₂_id _)
  map₂_comp _ _ := Subtype.ext (F.map₂_comp _ _)
  mapId a :=
    { hom := ⟨(F.mapId a.as).hom, hid a.as⟩
      inv := ⟨(F.mapId a.as).inv, inv_mem _ (hid a.as)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  mapComp f g :=
    { hom := ⟨(F.mapComp f.1 g.1).hom, mem_of_eq (sub_self (f.2 + g.2)).symm (hcomp f.1 g.1)⟩
      inv := ⟨(F.mapComp f.1 g.1).inv,
        mem_of_eq (sub_self (f.2 + g.2)).symm (inv_mem _ (hcomp f.1 g.1))⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  map₂_whisker_left _ _ _ _ := Subtype.ext (F.map₂_whisker_left _ _)
  map₂_whisker_right _ _ := Subtype.ext (F.map₂_whisker_right _ _)
  map₂_associator _ _ _ := Subtype.ext (F.map₂_associator _ _ _)
  map₂_left_unitor _ := Subtype.ext (F.map₂_left_unitor _)
  map₂_right_unitor _ := Subtype.ext (F.map₂_right_unitor _)

end Shifted

end FoamCat
