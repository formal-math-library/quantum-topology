/-
The linear bicategory of augmented objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransMonad

/-!
# Linearity of the bicategory of augmented objects

When the pseudofunctor is additive on 2-morphisms, zero 1-morphisms and sums of compatible
1-morphisms are compatible and an augmentation descends along a family of retractions.

## Main definitions and results

* `HigherFusion.Reduction.TransMonad.mem_of_sum`, `HigherFusion.Reduction.TransMonad.mem_of_isZero`:
  closure under sums.
* `HigherFusion.Reduction.TransMonad.ofFamily`: the augmented object of a family of retractions.
* `HigherFusion.Reduction.TransMonad.hasFiniteDirectSums`: direct sums of augmented objects.
* `HigherFusion.Reduction.TransMonad.isFiniteSemisimple_hom`: the categories of 1-morphisms are
  finite semisimple.
-/

universe w₀ w w₁ v v₁ u u₁

open CategoryTheory Bicategory Limits

namespace HigherFusion.Reduction.TransMonad

variable {k : Type w₀} [Field k] {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] {P : C ⥤ᵖ D} {T : TransMonad P}

instance homPreadditive (a b : T.Alg) : Preadditive (a ⟶ b) where
  homGroup f g := inferInstanceAs (AddCommGroup (f.1 ⟶ g.1))
  add_comp f g h η θ ζ := Preadditive.add_comp f.1 g.1 h.1 η θ ζ
  comp_add f g h η θ ζ := Preadditive.comp_add f.1 g.1 h.1 η θ ζ

instance homLinear [∀ a b : C, Linear k (a ⟶ b)] (a b : T.Alg) : Linear k (a ⟶ b) where
  homModule f g := inferInstanceAs (Module k (f.1 ⟶ g.1))
  smul_comp f g h r η θ := Linear.smul_comp f.1 g.1 h.1 r η θ
  comp_smul f g h η r θ := Linear.comp_smul f.1 g.1 h.1 η r θ

instance (a b : T.Alg) : (homVal a b).Additive where

instance [∀ a b : C, Linear k (a ⟶ b)] (a b : T.Alg) : (homVal a b).Linear k where

instance locallyLinear [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C] :
    LocallyLinear k T.Alg where
  homFinite a b := ⟨fun f g => (LocallyLinear.homFinite a.obj b.obj).finiteDimensional_hom f.1 g.1⟩
  whiskerLeft_add f _ _ η θ := LocallyLinear.whiskerLeft_add (k := k) f.1 η θ
  whiskerLeft_smul f _ _ r η := LocallyLinear.whiskerLeft_smul (k := k) (B := C) f.1 r η
  add_whiskerRight η θ h :=
    LocallyLinear.add_whiskerRight (k := k) (B := C) η θ h.1
  smul_whiskerRight r η h := LocallyLinear.smul_whiskerRight (k := k) (B := C) r η h.1

variable [hP : ∀ a b : C, (P.mapFunctor a b).Additive]

/-- Images of sums of 2-morphisms. -/
theorem map₂_sum {a b : C} {f g : a ⟶ b} {ι : Type} [Fintype ι] (η : ι → (f ⟶ g)) :
    P.map₂ (∑ i, η i) = ∑ i, P.map₂ (η i) :=
  (P.mapFunctor a b).map_sum η _

/-- A zero 1-morphism is compatible. -/
theorem mem_of_isZero {a b : T.Alg} {f : a.obj ⟶ b.obj} (h : IsZero f) : T.Mem a b f :=
  ((P.mapFunctor a.obj b.obj).map_isZero h).eq_of_tgt _ _

/-- A 1-morphism covered by compatible ones is compatible. -/
theorem mem_of_sum {a b : T.Alg} {f : a.obj ⟶ b.obj} {ι : Type} [Fintype ι]
    {g : ι → (a.obj ⟶ b.obj)} (i : ∀ j, f ⟶ g j) (p : ∀ j, g j ⟶ f)
    (h : ∑ j, i j ≫ p j = 𝟙 f) (hg : ∀ j, T.Mem a b (g j)) : T.Mem a b f := by
  have e : ∀ j, (P.map f ◁ b.aug ≫ (ρ_ (P.map f)).hom) ≫ P.map₂ (i j) =
      ((T.t.naturality f).hom ≫ a.aug ▷ P.map f ≫ (λ_ (P.map f)).hom) ≫ P.map₂ (i j) :=
    fun j => (((T.isNatural_map₂ (i j)).sides (εX := a.aug) (εY := b.aug)).1.trans
      (congrArg (P.map₂ (i j) ▷ T.t.app b.obj ≫ ·) (hg j))).trans
      ((T.isNatural_map₂ (i j)).sides (εX := a.aug) (εY := b.aug)).2.symm
  have h' : 𝟙 (P.map f) = ∑ j, P.map₂ (i j) ≫ P.map₂ (p j) := by
    rw [← P.map₂_id, ← h, map₂_sum]
    simp only [P.map₂_comp]
  unfold Mem Compat
  rw [← Category.comp_id (P.map f ◁ b.aug ≫ (ρ_ (P.map f)).hom),
    ← Category.comp_id ((T.t.naturality f).hom ≫ a.aug ▷ P.map f ≫ (λ_ (P.map f)).hom), h',
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Category.assoc, e j, Category.assoc]

section Family

variable [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {Z : C} {ι : Type} [Fintype ι]
  (a : ι → T.Alg) (f : ∀ i, (a i).obj ⟶ Z) (g : ∀ i, Z ⟶ (a i).obj)
  (s : ∀ i, 𝟙 Z ⟶ g i ≫ f i) (r : ∀ i, g i ≫ f i ⟶ 𝟙 Z)
  (h : ∑ i, s i ≫ r i = 𝟙 _) (hc : ∀ i j, T.Mem (a i) (a j) (f i ≫ g j))

omit [∀ a b : C, Preadditive (a ⟶ b)] hP [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] [Fintype ι] in
/-- The composites of the images of a family are compatible. -/
theorem compat_map_family (hc : ∀ i j, T.Mem (a i) (a j) (f i ≫ g j)) (i j : ι) :
    Compat (a i).aug (a j).aug
      (pasteSquare (T.t.naturality (f i)) (T.t.naturality (g j))) :=
  Compat.of_iso (P.mapComp (f i) (g j)).symm (T.isNatural_mapComp (f i) (g j)).inv (hc i j)

/-- The image of a section. -/
def mapSection (i : ι) : 𝟙 (P.obj Z) ⟶ P.map (g i) ≫ P.map (f i) :=
  (P.mapId Z).inv ≫ P.map₂ (s i) ≫ (P.mapComp (g i) (f i)).hom

/-- The image of a retraction. -/
def mapRetraction (i : ι) : P.map (g i) ≫ P.map (f i) ⟶ 𝟙 (P.obj Z) :=
  (P.mapComp (g i) (f i)).inv ≫ P.map₂ (r i) ≫ (P.mapId Z).hom

omit [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] in
/-- The images of a family of retractions cover the identity. -/
theorem sum_mapSection (h : ∑ i, s i ≫ r i = 𝟙 _) :
    ∑ i, mapSection a f g s i ≫ mapRetraction a f g r i = 𝟙 (𝟙 (P.obj Z)) := by
  simp only [mapSection, mapRetraction, Category.assoc, Iso.hom_inv_id_assoc,
    ← P.map₂_comp_assoc]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← map₂_sum, h, P.map₂_id]
  simp

include k h hc in
/-- An object covered by augmented objects is augmented. -/
noncomputable def ofFamily : T.Alg where
  obj := Z
  aug := retractAug (fun i => P.map (f i)) (fun i => P.map (g i)) (mapSection a f g s)
    (mapRetraction a f g r) (fun i => (a i).aug) (fun i => T.t.naturality (g i))
  isAlgebra :=
    IsAlgebra.of_family k (fun i => P.map (f i)) (fun i => P.map (g i)) (mapSection a f g s)
      (mapRetraction a f g r) (fun i => (a i).aug) (fun i => T.t.naturality (f i))
      (sum_mapSection a f g s r h) (fun i => T.natural (f i)) (fun i => (a i).isAlgebra)
      (compat_retractAug_left k _ _ _ _ _ _ _ (compat_map_family a f g hc)
        (sum_mapSection a f g s r h))

/-- The inclusions into the covered object are compatible. -/
theorem mem_ofFamily_left (j : ι) :
    T.Mem (a j) (ofFamily (k := k) a f g s r h hc) (f j) :=
  compat_retractAug_left k (fun i => P.map (f i)) _ _ _ _ (fun i => T.t.naturality (f i))
    (fun i => T.t.naturality (g i)) (compat_map_family a f g hc) (sum_mapSection a f g s r h) j

/-- The projections of the covered object are compatible. -/
theorem mem_ofFamily_right (j : ι) :
    T.Mem (ofFamily (k := k) a f g s r h hc) (a j) (g j) :=
  compat_retractAug_right k (fun i => P.map (f i)) _ _ _ _ (fun i => T.t.naturality (f i))
    (fun i => T.t.naturality (g i)) (compat_map_family a f g hc)
    (fun i => (T.isNatural_mapId Z).inv.comp
      ((T.isNatural_map₂ (s i)).comp (T.isNatural_mapComp (g i) (f i))))
    (sum_mapSection a f g s r h) j

end Family

variable [∀ a b : C, Linear k (a ⟶ b)]

omit [∀ a b : C, Linear k (a ⟶ b)] in
/-- Biproducts of compatible 1-morphisms. -/
theorem hasFiniteBiproducts_hom [∀ a b : C, HasFiniteBiproducts (a ⟶ b)] (a b : T.Alg) :
    HasFiniteBiproducts (a ⟶ b) :=
  HasFiniteBiproducts.mk fun n => ⟨fun F => by
    have hm : T.Mem a b (⨁ fun i => (F i).1) :=
      mem_of_sum (fun j => biproduct.π _ j) (fun j => biproduct.ι (fun i => (F i).1) j)
        (biproduct.total (f := fun i => (F i).1))
        fun j => (F j).2
    let c : Bicone F :=
      { pt := ⟨_, hm⟩
        π := fun j => biproduct.π (fun i => (F i).1) j
        ι := fun j => biproduct.ι (fun i => (F i).1) j
        ι_π := fun i j => by
          by_cases hij : i = j
          · subst hij; exact (biproduct.ι_π_self (fun i => (F i).1) i).trans (by simp; rfl)
          · exact (biproduct.ι_π_ne (fun i => (F i).1) hij).trans (by simp [hij]) }
    exact HasBiproduct.mk ⟨c, isBilimitOfTotal c ((homVal a b).map_injective
      (((homVal a b).map_sum _ _).trans biproduct.total))⟩⟩

/-- The categories of compatible 1-morphisms are finite semisimple. -/
theorem isFiniteSemisimple_hom (a b : T.Alg)
    (h : Linear.IsFiniteSemisimple k (a.obj ⟶ b.obj)) :
    Linear.IsFiniteSemisimple k (a ⟶ b) := by
  have := h.1
  refine isFiniteSemisimple_of_closed (homVal a b)
    (fun f g r => ⟨⟨g, mem_of_retract r.i r.r r.retract f.2⟩, ⟨Iso.refl _⟩⟩) ?_ h
  intro n F
  refine ⟨⟨⨁ fun i => (F i).1, mem_of_sum (fun j => biproduct.π _ j)
    (fun j => biproduct.ι (fun i => (F i).1) j) (biproduct.total (f := fun i => (F i).1))
      fun j => (F j).2⟩,
    biproduct.bicone fun i => (F i).1, ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩

omit hP [∀ a b : D, Preadditive (a ⟶ b)] in
/-- An identity of augmented objects is simple exactly when that of the object is. -/
theorem simple_id_iff (a : T.Alg) [IsPresemisimple (a.obj ⟶ a.obj)] :
    Simple (𝟙 a) ↔ Simple (𝟙 a.obj) :=
  (simple_iff_of_closed (homVal a a)
    (fun f g r => ⟨⟨g, mem_of_retract r.i r.r r.retract f.2⟩, ⟨Iso.refl _⟩⟩) (𝟙 a)).symm

variable [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] [LocallyLinear k C]

include k in
/-- Augmented objects have a zero object and direct sums. -/
theorem hasFiniteDirectSums [HasFiniteDirectSums C] : HasFiniteDirectSums T.Alg := by
  classical
  refine { homBiproducts := hasFiniteBiproducts_hom, whiskerLeft_add := ?_,
           add_whiskerRight := ?_, exists_isZero := ?_, nonempty_binaryDirectSum := ?_ }
  · intro a b c f g h η θ
    exact LocallyLinear.whiskerLeft_add (k := k) f η θ
  · exact fun η θ h => LocallyLinear.add_whiskerRight (k := k) η θ h
  · obtain ⟨Z, hZ⟩ := HasFiniteDirectSums.exists_isZero (B := C)
    refine ⟨ofFamily (k := k) (Z := Z) (ι := Empty) (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (hZ.eq_of_src _ _)
      (fun i => i.elim), ?_⟩
    exact (IsZero.iff_id_eq_zero _).2 (hZ.eq_of_src _ _)
  · intro a b
    obtain ⟨S⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum a.obj b.obj
    let fam : Bool → T.Alg := fun i => i.rec b a
    let f : ∀ i, (fam i).obj ⟶ S.pt := fun i => match i with
      | true => S.ι₁
      | false => S.ι₂
    let g : ∀ i, S.pt ⟶ (fam i).obj := fun i => match i with
      | true => S.π₁
      | false => S.π₂
    let s : ∀ i, 𝟙 S.pt ⟶ g i ≫ f i := fun i => match i with
      | true => S.biconeIso.inv ≫ S.bicone.fst
      | false => S.biconeIso.inv ≫ S.bicone.snd
    let r : ∀ i, g i ≫ f i ⟶ 𝟙 S.pt := fun i => match i with
      | true => S.bicone.inl ≫ S.biconeIso.hom
      | false => S.bicone.inr ≫ S.biconeIso.hom
    have ht : S.bicone.fst ≫ S.bicone.inl + S.bicone.snd ≫ S.bicone.inr = 𝟙 S.bicone.pt :=
      IsBilimit.binary_total S.isBilimit
    have h : ∑ i, s i ≫ r i = 𝟙 _ := by
      have := congrArg (fun m => S.biconeIso.inv ≫ m ≫ S.biconeIso.hom) ht
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        Iso.inv_hom_id, Category.assoc] at this
      simpa [s, r] using this
    have hc : ∀ i j, T.Mem (fam i) (fam j) (f i ≫ g j) := fun i j => match i, j with
      | true, true => mem_of_iso S.ιπ₁ (mem_id a)
      | true, false => mem_of_isZero S.isZero_ι₁_π₂
      | false, true => mem_of_isZero S.isZero_ι₂_π₁
      | false, false => mem_of_iso S.ιπ₂ (mem_id b)
    refine ⟨{
      pt := ofFamily (k := k) fam f g s r h hc
      ι₁ := ⟨S.ι₁, mem_ofFamily_left (k := k) fam f g s r h hc true⟩
      ι₂ := ⟨S.ι₂, mem_ofFamily_left (k := k) fam f g s r h hc false⟩
      π₁ := ⟨S.π₁, mem_ofFamily_right (k := k) fam f g s r h hc true⟩
      π₂ := ⟨S.π₂, mem_ofFamily_right (k := k) fam f g s r h hc false⟩
      ιπ₁ := isoMk S.ιπ₁
      ιπ₂ := isoMk S.ιπ₂
      isZero_ι₁_π₂ := (IsZero.iff_id_eq_zero _).2 (S.isZero_ι₁_π₂.eq_of_src _ _)
      isZero_ι₂_π₁ := (IsZero.iff_id_eq_zero _).2 (S.isZero_ι₂_π₁.eq_of_src _ _)
      bicone := { pt := ⟨S.bicone.pt, mem_of_iso S.biconeIso (mem_id _)⟩
                  fst := S.bicone.fst
                  snd := S.bicone.snd
                  inl := S.bicone.inl
                  inr := S.bicone.inr
                  inl_fst := S.bicone.inl_fst
                  inl_snd := S.bicone.inl_snd
                  inr_fst := S.bicone.inr_fst
                  inr_snd := S.bicone.inr_snd }
      isBilimit := isBinaryBilimitOfTotal _ ht
      biconeIso := isoMk S.biconeIso }⟩

end HigherFusion.Reduction.TransMonad
