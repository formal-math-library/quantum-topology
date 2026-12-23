/-
The composite of two half-braided endofunctors is their tensor product.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Braided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorBraidingReading

/-!
# Composites of half-braided endofunctors

Half-braided endofunctors `X` and `Y` of a module 2-category are module 2-functors over the
endofunctors. Their composite, first `X` and then `Y`, has the same values as their tensor product.
The composite half-braiding compares the exchange of both with the endofunctors, so the identity is
a transformation of module 2-functors from the composite to the tensor product.

* `FurtherProofs.EmergentFermions.mergeComparison`: the comparison.
* `FurtherProofs.EmergentFermions.mergeComparison_natural`,
  `FurtherProofs.EmergentFermions.mergeComparison_assoc`: it is natural and associative.
* `FurtherProofs.EmergentFermions.sharpMerge`: the transformation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}

/-- The splitting of a composite merges the middle factors. -/
theorem core_splitComposite_merge {p q p₁ : D} {o o₁ o₂ : E} {x : p ⟶ q} {h' : p ⟶ p₁}
    {g' : p₁ ⟶ q} (y : x ≅ h' ≫ g') {c : o ⟶ F.obj p} {h : o ⟶ o₁} {g : o₁ ⟶ F.obj p}
    (z : c ≅ h ≫ g) {k : o₁ ⟶ o₂} {g₁ : o₂ ⟶ F.obj p₁} (ν : k ≫ g₁ ≅ g ≫ F.map h')
    {l : o ⟶ o₂} (κ : l ≅ h ≫ k) :
    splitComposite y z ν κ.symm ≪≫ whiskerRightIso κ (g₁ ≫ F.map g') =
      readComp z (F.map₂Iso y ≪≫ F.mapComp h' g') ≪≫ mergeIso ν.symm (Iso.refl _) := by
  ext
  simp [splitComposite, readComp, mergeIso]

variable {a b c : E}

/-- A further reading of the first factor cancels. -/
theorem core_readFurther_cancel {q : a ⟶ c} {f f₁ f₂ : a ⟶ b} {g g₁ : b ⟶ c} {s : q ≅ f ≫ g}
    {i : f ≅ f₁} {κ : f₁ ≅ f₂} {j : g ≅ g₁} {t : q ≅ f₁ ≫ g₁}
    (h : s ≪≫ readComp (i ≪≫ κ) j = t ≪≫ whiskerRightIso κ g₁) : s ≪≫ readComp i j = t := by
  have e : readComp (i ≪≫ κ) j = readComp i j ≪≫ whiskerRightIso κ g₁ := by
    ext
    simp [readComp, whisker_exchange]
  rw [e] at h
  exact Iso.ext ((cancel_mono (whiskerRightIso κ g₁).hom).1
    ((Category.assoc _ _ _).trans (congrArg Iso.hom h)))

/-- An isomorphism of 1-morphisms as a square with trivial sides. -/
def squareOfIso {q r : a ⟶ b} {u : a ⟶ a} (i : u ≅ 𝟙 a) (e : q ≅ r) : u ≫ q ≅ r ≫ 𝟙 b :=
  whiskerRightIso i q ≪≫ λ_ q ≪≫ e ≪≫ (ρ_ r).symm

/-- Naturality of an isomorphism as naturality of its square. -/
theorem core_squareComm_squareOfIso {a' b' : E} {q r : a ⟶ b} {q' r' : a' ⟶ b'} {u : a ⟶ a}
    {u' : a' ⟶ a'} {i : u ≅ 𝟙 a} {i' : u' ≅ 𝟙 a'} {e : q ≅ r} {e' : q' ≅ r'} {x : a ⟶ a'}
    {y : b ⟶ b'} {m : x ≫ u' ≅ u ≫ x} {n : x ≫ q' ≅ q ≫ y} {n' : x ≫ r' ≅ r ≫ y}
    (hm : SquareComm m (idNat x) i.hom i'.hom) (h : SquareComm n n' e.hom e'.hom) :
    SquareComm (pasteNat m n) (pasteNat n' (idNat y)) (squareOfIso i e).hom
      (squareOfIso i' e').hom :=
  (hm.whiskerRight n).comp ((SquareComm.leftUnitor_hom n).comp
    (h.comp (SquareComm.rightUnitor_inv n')))

end Plain

section Image

variable {E : Type u₁} [Bicategory.{w₁, v₁} E] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : D ⥤ᵖ E)

/-- The image of an isomorphism as a square. -/
theorem core_mapSquare_squareOfIso {a b : D} {q r : a ⟶ b} {u : a ⟶ a} (i : u ≅ 𝟙 a) (e : q ≅ r) :
    F.mapSquare (squareOfIso i e) = squareOfIso (F.map₂Iso i ≪≫ F.mapId a) (F.map₂Iso e) ≪≫
      whiskerLeftIso _ (F.mapId b).symm := by
  ext
  simp only [Pseudofunctor.mapSquare, squareOfIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, F.map₂_comp, F.map₂_whisker_right,
    F.map₂_left_unitor, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]
  have h : F.map₂ (ρ_ r).inv ≫ (F.mapComp r (𝟙 b)).hom = (ρ_ (F.map r)).inv ≫
      F.map r ◁ (F.mapId b).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ r).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
      Category.id_comp, F.map₂_right_unitor]
    simp
  rw [h]

/-- Splittings compatible with isomorphisms are compatible with their squares. -/
theorem core_split_squareOfIso {a b : D} {c : E} {q r : a ⟶ b} {u : a ⟶ a} {i : u ≅ 𝟙 a}
    {e : q ≅ r} {q₁ r₁ : F.obj b ⟶ c} {e₁ : q₁ ≅ r₁}
    {q₂ r₂ : F.obj a ⟶ c} {e₂ : q₂ ≅ r₂} {i₂ : F.map u ≅ 𝟙 (F.obj a)}
    (hi : i₂ = F.map₂Iso i ≪≫ F.mapId a) {s : q₂ ≅ F.map q ≫ q₁} {t : r₂ ≅ F.map r ≫ r₁}
    (h : s ≪≫ readComp (F.map₂Iso e) e₁ = e₂ ≪≫ t) :
    SquareComm (squareOfIso i₂ e₂)
      (pasteNat (F.mapSquare (squareOfIso i e)) (squareOfIso (F.mapId b) e₁)) t.hom s.hom := by
  subst hi
  have h' := congrArg Iso.hom h
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h'
  unfold SquareComm
  rw [core_mapSquare_squareOfIso]
  generalize F.map₂Iso i ≪≫ F.mapId a = j
  simp only [pasteNat, squareOfIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  calc
    _ = F.map u ◁ s.hom ⊗≫ j.hom ▷ (F.map q ≫ q₁) ⊗≫ F.map₂ e.hom ▷ q₁ ⊗≫
          F.map r ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ▷ q₁ ⊗≫ F.map r ◁ e₁.hom ⊗≫ 𝟙 _ := by
      rw [PrelaxFunctor.map₂Iso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (F.map u ◁ s.hom ≫ j.hom ▷ (F.map q ≫ q₁)) ⊗≫
          (F.map₂ e.hom ▷ q₁ ≫ F.map r ◁ e₁.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ j.hom ▷ q₂ ⊗≫ (s.hom ≫ F.map₂ e.hom ▷ q₁ ≫ F.map r ◁ e₁.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ j.hom ▷ q₂ ⊗≫ (e₂.hom ≫ t.hom) ⊗≫ 𝟙 _ := by
      rw [← PrelaxFunctor.map₂Iso_hom, h']
    _ = _ := by bicategory

end Image

section Comparison

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The square of a comparison of two 1-morphisms over identities. -/
theorem core_unitComparison {a b : Q} {q r : a ⟶ b} {u : a ⟶ a} (i : u ≅ 𝟙 a) (e : q ≅ r) :
    whiskerRightIso (ρ_ u).symm q ≪≫
        (ρ_ r ≪≫ e.symm ≪≫ (λ_ q).symm ≪≫ whiskerRightIso (ρ_ u ≪≫ i).symm q).symm =
      squareOfIso i e := by
  ext
  simp [squareOfIso]

/-- A transformation at an identity, as a square between identities. -/
theorem core_squareComm_naturality_id {D : Type u₁} [Bicategory.{w₁, v₁} D] {F G : D ⥤ᵖ Q}
    (θ : F ⟶ G) (m : D) : SquareComm (θ.naturality (𝟙 m)).symm (idNat (θ.app m)) (F.mapId m).hom
      (G.mapId m).hom := by
  unfold SquareComm
  rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Pseudofunctor.StrongTrans.naturality_id]
  simp [idNat]

/-- The parts of the splitting of a composite can be replaced by equal ones. -/
theorem core_splitComposite_congr {D : Type u₁} [Bicategory.{w₁, v₁} D] {F : D ⥤ᵖ Q} {p q p₁ : D}
    {o o₁ o₂ : Q} {x : p ⟶ q} {h' : p ⟶ p₁} {g' : p₁ ⟶ q} {y y' : x ≅ h' ≫ g'} {c : o ⟶ F.obj p}
    {h : o ⟶ o₁} {g : o₁ ⟶ F.obj p} {z z' : c ≅ h ≫ g} {k : o₁ ⟶ o₂} {g₁ : o₂ ⟶ F.obj p₁}
    {ν ν' : k ≫ g₁ ≅ g ≫ F.map h'} {l : o ⟶ o₂} {κ : h ≫ k ≅ l} (hy : y = y') (hz : z = z')
    (hν : ν = ν') : splitComposite y z ν κ = splitComposite y' z' ν' κ := by
  subst hy hz hν
  rfl

/-- A splitting that merges the middle factors is the splitting of a composite. -/
theorem core_splitTensor {D : Type u₁} [Bicategory.{w₁, v₁} D] (F : D ⥤ᵖ Q) {p q p₁ : D}
    {o o₁ o₂ : Q} {x : p ⟶ q} {h' : p ⟶ p₁} {g' : p₁ ⟶ q} (y : x ≅ h' ≫ g') {c : o ⟶ F.obj p}
    {h : o ⟶ o₁} {g : o₁ ⟶ F.obj p} (z : c ≅ h ≫ g) {k : o₁ ⟶ o₂} {g₁ : o₂ ⟶ F.obj p₁}
    (ν : k ≫ g₁ ≅ g ≫ F.map h') {f l : o ⟶ o₂} (i : f ≅ l) (κ : l ≅ h ≫ k) {j₀ : o₂ ⟶ F.obj q}
    (j : j₀ ≅ g₁ ≫ F.map g') {s₀ : o ⟶ F.obj q} (s : s₀ ≅ f ≫ j₀) (r : s₀ ≅ c ≫ F.map x)
    (e : s ≪≫ readComp (i ≪≫ κ) j =
      r ≪≫ readComp z (F.map₂Iso y ≪≫ F.mapComp h' g') ≪≫ mergeIso ν.symm (Iso.refl _)) :
    s ≪≫ readComp i j = r ≪≫ splitComposite y z ν κ.symm := by
  refine core_readFurther_cancel (e.trans ?_)
  rw [← core_splitComposite_merge, Iso.trans_assoc]

/-- The parts of two splittings compared along readings can be replaced by equal ones. -/
theorem core_splitReplace {a b c : Q} {q q₁ : a ⟶ c} {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {s : q ≅ f ≫ g}
    {i i' : f ≅ f₁} {j j' : g ≅ g₁} {t t' : q ≅ q₁} {e e' : q₁ ≅ f₁ ≫ g₁} (hi : i = i')
    (hj : j = j') (ht : t = t') (he : e = e') (h : s ≪≫ readComp i' j' = t' ≪≫ e') :
    s ≪≫ readComp i j = t ≪≫ e := by
  subst hi hj ht he
  exact h

end Comparison

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y : HalfBraided (LinearModuleEnd.monoidal k A)) {G G' : LinearModuleEnd k A}

/-- The composite half-braiding is natural in the object. -/
theorem squareComm_readTensorBraiding (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm ((tensorFamily X.braiding.app Y.braiding.app G).hom.trans.naturality x)
      (pasteNat ((Y.braiding.app G).hom.trans.naturality (X.obj.1.map x))
        (Y.obj.1.toPseudofunctor.mapSquare ((X.braiding.app G).hom.trans.naturality x)))
      (readTensorBraiding X Y G m).hom (readTensorBraiding X Y G m').hom := by
  rw [readTensorBraiding_eq, readTensorBraiding_eq]
  exact squareComm_readEndFamily k A X.braiding.app Y.braiding.app G x

/-- The naturality squares of a half-braiding at an object. -/
theorem reads_sharpSquare (θ : G ⟶ G') (m : M) :
    Reads (cellApp k A (X.braiding.squares θ).hom m)
      (readComp (OppEnd.readRight k A θ X.obj m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readLeft k A X.obj θ m)) (sharpSquare X θ m).hom :=
  core_readsSquare (Q := M) _ _ (cellIso k A (X.braiding.squares θ) m)

/-- The composite half-braiding is natural in the endofunctor. -/
theorem squareComm_tensorSquare (θ : G ⟶ G') (m : M) :
    SquareComm (sharpSquare (L.tensor.obj (X, Y)) θ m)
      (pasteNat (sharpSquare Y θ (X.obj.1.obj m))
        (Y.obj.1.toPseudofunctor.mapSquare (sharpSquare X θ m)))
      (readTensorBraiding X Y G m).hom (readTensorBraiding X Y G' m).hom := by
  rw [readTensorBraiding_eq, readTensorBraiding_eq]
  exact core_squareComm_of_reads (Q := M) (reads_sharpSquare (L.tensor.obj (X, Y)) θ m)
    (reads_endFamilySquares k A X.braiding.squares Y.braiding.squares θ m
      (reads_sharpSquare Y θ (X.obj.1.obj m)) (reads_sharpSquare X θ m))

set_option maxHeartbeats 400000 in
/-- The composite half-braiding splits at a composite of endofunctors as the factors do. -/
theorem sharpSplit_tensor (G H : LinearModuleEnd k A) (m : M) :
    sharpSplit (L.tensor.obj (X, Y)) G H m ≪≫
        readComp (H.1.toPseudofunctor.map₂Iso (readTensorBraiding X Y G m))
          (readTensorBraiding X Y H (G.1.obj m)) =
      readTensorBraiding X Y ((LinearModuleEnd.monoidal k A).tensorObj G H) m ≪≫
        exchangeSplit ((sharpFunctor X).comp (sharpFunctor Y)) H G m := by
  have h := core_readSplit_eq (Q := M) (reads_sharpSplit (L.tensor.obj (X, Y)) G H m)
    (reads_endTensorMonoidality k A X.braiding.app Y.braiding.app G H m X.braiding.monoidality
      Y.braiding.monoidality (sharpSplit X G H m) (sharpSplit Y G H (X.obj.1.obj m))
      (reads_sharpSplit X G H m) (reads_sharpSplit Y G H (X.obj.1.obj m)))
  have e := (exchangeSplit_composite (sharpFunctor X) (sharpFunctor Y) H G m).trans
    (core_splitComposite_congr (D := M) (Q := M) (F := Y.obj.1.toPseudofunctor)
      (exchangeSplit_sharpFunctor X H G m) (exchangeSplit_sharpFunctor Y H G (X.obj.1.obj m))
      (exchangeNat_sharpFunctor Y H (sharpApp X G m)))
  refine core_splitReplace (Q := M)
    (congrArg H.1.toPseudofunctor.map₂Iso (readTensorBraiding_eq X Y G m))
    (readTensorBraiding_eq X Y H (G.1.obj m)) (readTensorBraiding_eq X Y _ m) e ?_
  exact core_splitTensor (Q := M) (D := M) Y.obj.1.toPseudofunctor (sharpSplit X G H m)
    (sharpSplit Y G H (X.obj.1.obj m)) ((Y.braiding.app H).hom.trans.naturality (sharpApp X G m))
    (H.1.toPseudofunctor.map₂Iso (readEndFamily k A X.braiding.app Y.braiding.app G m))
    (H.1.mapComp (sharpApp Y G (X.obj.1.obj m)) (Y.obj.1.map (sharpApp X G m)))
    (readEndFamily k A X.braiding.app Y.braiding.app H (G.1.obj m))
    (sharpSplit (L.tensor.obj (X, Y)) G H m)
    (readEndFamily k A X.braiding.app Y.braiding.app
      ((LinearModuleEnd.monoidal k A).tensorObj G H) m) h

/-- The comparison of the composite of two half-braided endofunctors with their tensor product. -/
def mergeComparison (G : LinearModuleEnd k A) (m : M) :
    ((sharpFunctor X).comp (sharpFunctor Y)).χApp G m ≫ 𝟙 (Y.obj.1.obj (X.obj.1.obj (G.1.obj m))) ≅
      (evalModule k A).actHom (𝟙 G) (𝟙 (Y.obj.1.obj (X.obj.1.obj m))) ≫
        (sharpFunctor (L.tensor.obj (X, Y))).χApp G m :=
  ρ_ _ ≪≫ (readTensorBraiding X Y G m).symm ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso (ρ_ _ ≪≫ G.1.mapId _).symm _

/-- The square of the comparison is the composite half-braiding. -/
theorem comparisonSquare_merge (G : LinearModuleEnd k A) (m : M) :
    comparisonSquare (P := (sharpFunctor X).comp (sharpFunctor Y))
      (Q := sharpFunctor (L.tensor.obj (X, Y)))
      (t := 𝟙 (X.obj.1.toPseudofunctor.comp Y.obj.1.toPseudofunctor)) (mergeComparison L X Y) G m =
      squareOfIso (G.1.mapId _) (readTensorBraiding X Y G m) :=
  core_unitComparison (Q := M) _ _

/-- The comparison is natural. -/
theorem mergeComparison_natural : ComparisonNatural (F := (sharpFunctor X).comp (sharpFunctor Y))
    (G := sharpFunctor (L.tensor.obj (X, Y)))
    (t := 𝟙 (X.obj.1.toPseudofunctor.comp Y.obj.1.toPseudofunctor)) (mergeComparison L X Y) := by
  refine (comparisonNatural_iff (P := (sharpFunctor X).comp (sharpFunctor Y))
    (Q := sharpFunctor (L.tensor.obj (X, Y)))
    (t := 𝟙 (X.obj.1.toPseudofunctor.comp Y.obj.1.toPseudofunctor)) (mergeComparison L X Y)).2
    ⟨fun G m m' x ↦ ?_, fun {G G'} θ m ↦ ?_⟩
  · rw [exchangeNat_sharpFunctor, exchangeNat_composite, exchangeNat_sharpFunctor,
      exchangeNat_sharpFunctor, comparisonSquare_merge, comparisonSquare_merge]
    exact core_squareComm_squareOfIso (E := M)
      (SquareComm.mapId_hom (C := M) (D := M) G.1.toPseudofunctor _)
      (squareComm_readTensorBraiding X Y G x)
  · rw [exchangeSquare_sharpFunctor, exchangeSquare_composite, exchangeSquare_sharpFunctor,
      exchangeSquare_sharpFunctor, comparisonSquare_merge, comparisonSquare_merge]
    exact core_squareComm_squareOfIso (E := M)
      (core_squareComm_naturality_id (Q := M) θ.hom.trans _) (squareComm_tensorSquare L X Y θ m)

/-- The comparison is compatible with composites of endofunctors. -/
theorem mergeComparison_assoc : ComparisonAssoc (F := (sharpFunctor X).comp (sharpFunctor Y))
    (G := sharpFunctor (L.tensor.obj (X, Y)))
    (t := 𝟙 (X.obj.1.toPseudofunctor.comp Y.obj.1.toPseudofunctor)) (mergeComparison L X Y) := by
  refine (comparisonAssoc_iff (P := (sharpFunctor X).comp (sharpFunctor Y))
    (Q := sharpFunctor (L.tensor.obj (X, Y)))
    (t := 𝟙 (X.obj.1.toPseudofunctor.comp Y.obj.1.toPseudofunctor)) (mergeComparison L X Y)).2
    fun G H m ↦ ?_
  rw [exchangeSplit_sharpFunctor, comparisonSquare_merge, comparisonSquare_merge,
    comparisonSquare_merge]
  exact core_split_squareOfIso (D := M) (E := M) G.1.toPseudofunctor rfl
    (sharpSplit_tensor L X Y H G m)

/-- The composite of two half-braided endofunctors is the tensor product in the other order. -/
def sharpMerge : (OppEnd.monoidal k (evalModule k A)).tensorObj (sharpObj Y) (sharpObj X) ⟶
    sharpObj (L.tensor.obj (X, Y)) :=
  InducedBicategory.mkHom (transformationOfComparison
    (F := (sharpFunctor X).comp (sharpFunctor Y)) (G := sharpFunctor (L.tensor.obj (X, Y)))
    (𝟙 (X.obj.1.toPseudofunctor.comp Y.obj.1.toPseudofunctor)) (mergeComparison L X Y)
    (mergeComparison_natural L X Y) (mergeComparison_assoc L X Y))

end FurtherProofs.EmergentFermions

end
