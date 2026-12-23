/-
The A∞ categories and modules of blob complexes exist if single embeddings act trivially.
-/
import Canon.Lemmas.FurtherNotions.BlobComplex.ActsThrough
import Canon.Lemmas.FurtherNotions.BlobComplex.Evaluation
import Canon.Lemmas.FurtherProofs.BlobGluing.StrictLaws
import Canon.Lemmas.StatementNotions.AInfinityCategory.Existence
import Canon.Lemmas.StatementNotions.AInfinityCategory.SingleEmbeddings

/-!
# Existence of the A∞ categories and modules of blob complexes

The blob complexes of cylinders and of manifolds with collars satisfy all strict laws of an
A∞ `1`-category and of its modules.  So they form one as soon as the chains on homeomorphisms act on
them and every single embedding of the unit interval acts by a map homotopic to the identity.  For
the category this is also necessary.

## Main results

* `PLBlob.LocalRelations.nonempty_blobCategory`, `PLBlob.LocalRelations.nonempty_rightModule`,
  `PLBlob.LocalRelations.nonempty_leftModule`.
* `PLBlob.LocalRelations.nonempty_blobCategory_iff`.
-/

open Set Function PLTopology CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields OneBall FurtherNotions.BlobComplex

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} (U : LocalRelations S K)
  {Y : Manifold n} (d : S.Field Y.bdry)

/-- The morphisms `u J` are given by the product fields of `x`. -/
def IsProductMorphism (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d})
    (u : ∀ J, 𝟙_ _ ⟶ (U.cylinderComplex d x x).obj J) : Prop :=
  ∀ J, ∃ e, S.Restricts (Y.cylinderProj J) x.1 e ∧ u J = U.ofField _ e

/-- The maps `m` glue adjacent cylinders. -/
def IsCylinderGluing {x y z : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
    (m : GluingMap (U.cylinderComplex d x y) (U.cylinderComplex d y z) (U.cylinderComplex d x z)) :
    Prop :=
  ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c), U.IsGluingMap (Y.cylinderIncl (subset_left hab hbc))
    (Y.cylinderIncl (subset_right hab hbc)) (m hab hbc)

/-- The chains on the homeomorphisms of `Y × [0, 1]` that fix the boundary act on its blob complexes
by **evaluation maps**, which extend the action of single homeomorphisms. -/
def HasEvaluationMaps : Prop :=
  ∀ x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}, ∃ e, ExtendsHomeoAction
    (X := Y.cylinder .unit) U (C := S.boundaryConditions .unit (Y.cylinderStart .unit)
      (Y.cylinderEnd .unit) (Y.cylinderSide .unit) x.1 y.1 d) e

/-- An embedding of the unit interval with image `[a, b]` moves the diagrams on `Y × [0, 1]` to
`Y × [a, b]` and glues the product fields on the rest to them.  This is **homotopic to the
identity**. -/
def EmbeddingsActTrivially : Prop :=
  ∀ (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d})
    (m : GluingMap (U.cylinderComplex d x y) (U.cylinderComplex d y y) (U.cylinderComplex d x y))
    (m' : GluingMap (U.cylinderComplex d x x) (U.cylinderComplex d x y) (U.cylinderComplex d x y))
    (u u'), U.IsCylinderGluing d m → U.IsCylinderGluing d m' → U.IsProductMorphism d y u →
      U.IsProductMorphism d x u' → ∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
        (f : OneBall.unit ⟶ .mk hab), Nonempty (Homotopy ((U.cylinderComplex d x y).map f ≫
          GluingMap.padAbove m u hab hb ≫ GluingMap.padBelow m' u' ha (hab.trans_le hb)) (𝟙 _))

variable {U d} in
/-- In an A∞ category of cylinders, the families of homeomorphisms can be made to act by
evaluation. -/
theorem exists_actsByEvaluation_families (hU : U.HasEvaluationMaps d)
    (A : AInfinityCategory (U.cylinderComplex d)) :
    ∃ B : AInfinityCategory (U.cylinderComplex d), B.comp = A.comp ∧ B.product = A.product ∧
      ∀ x y, ActsByEvaluation U (B.families x y) := by
  choose a _ ha ha' using fun x y => exists_actsByEvaluation (hU x y)
    (A.vertexChain_one_families x y) fun f φ hφ => ⟨fun u hu => ⟨_, S.restricts_map _ u,
      S.bd_map _ u ▸ Y.map_mem_boundaryConditions f hu⟩, A.vertexChain_families x y hφ⟩
  obtain ⟨B, hB, hB', rfl⟩ := A.exists_families_eq a ha
  exact ⟨B, hB, hB', ha'⟩

variable {U d} in
/-- The blob complexes of cylinders form an A∞ category if there are evaluation maps and every
single embedding of the unit interval acts by a map homotopic to the identity. -/
theorem HasEvaluationMaps.nonempty_blobCategory (hU : U.HasEvaluationMaps d)
    (h : U.EmbeddingsActTrivially d) : Nonempty (U.BlobCategory d) := by
  choose comp hcomp using fun (x y z : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (a b c : ℝ)
    (hab : a < b) (hbc : b < c) => exists_isGluingMap_cylinder U x y z hab hbc
  choose e he using fun (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (J : OneBall) =>
    S.exists_restricts_product (Nat.lt_succ_self n) (.inl (Y.isProduct_cylinderProj J)) x.1
  obtain ⟨A, hA, hA'⟩ := AInfinityCategory.exists_of_homotopy comp
    (fun x y z => isNatural_cylinder (hcomp x y z _ _ _))
    (fun x y z t _ _ _ _ hab hbc hcd => by
      apply IsGluingMap.assoc
      exacts [hcomp x y z _ _ _ hab hbc, hcomp x z t _ _ _ _ hcd, hcomp y z t _ _ _ hbc hcd,
        hcomp x y t _ _ _ hab _, rfl, rfl, rfl])
    (fun x J => U.ofField _ (e x J)) (fun x _ _ f => U.ofField_product_map (he x _) (he x _) f)
    (fun x _ _ _ hab hbc => ofField_product_comp hab hbc (hcomp x x x _ _ _ hab hbc) (he x _)
      (he x _) (he x _))
    fun x y _ _ ha hab hb f => h x y _ _ _ _ (hcomp x y y _ _ _) (hcomp x x y _ _ _)
      (fun J => ⟨_, he y J, rfl⟩) (fun J => ⟨_, he x J, rfl⟩) ha hab hb f
  obtain ⟨B, hB, hB', hB''⟩ := exists_actsByEvaluation_families hU A
  obtain rfl := hB.trans hA
  exact ⟨⟨B, fun x y z _ _ _ hab hbc => hcomp x y z _ _ _ hab hbc, fun x J => ⟨e x J, he x J, by
    rw [hB', hA']⟩, hB'', fun x y =>
      actsThrough_cylinder (hU x y) (B.vertexChain_one_families x y)⟩⟩

/-- The blob complexes of cylinders form an A∞ category if the chains on homeomorphisms act and
every single embedding of the unit interval acts by a map homotopic to the identity. -/
theorem nonempty_blobCategory
    (hU : ∀ C : Set (S.Field (Y.cylinder .unit).boundary), ∃ e, ExtendsHomeoAction U (C := C) e)
    (h : U.EmbeddingsActTrivially d) : Nonempty (U.BlobCategory d) :=
  HasEvaluationMaps.nonempty_blobCategory (fun _ _ => hU _) h

/-- **When the blob complexes of cylinders form an A∞ category**: exactly if there are evaluation
maps and every single embedding of the unit interval acts by a map homotopic to the identity. -/
theorem nonempty_blobCategory_iff :
    Nonempty (U.BlobCategory d) ↔ U.HasEvaluationMaps d ∧ U.EmbeddingsActTrivially d := by
  refine ⟨fun ⟨A⟩ => ⟨fun x y => (A.actsByEvaluation_families x y).elim fun _ h =>
    ⟨_, h.1.extendsHomeoAction⟩, fun x y m m' u u' hm hm' hu hu' a b ha hab hb f => ?_⟩,
    fun h => h.1.nonempty_blobCategory h.2⟩
  have hp {x u} (hu : U.IsProductMorphism d x u) : u = A.product x := funext fun J => by
    obtain ⟨e, he, h⟩ := hu J
    obtain ⟨e', he', h'⟩ := A.exists_product_eq x J
    rw [h, h', S.restricts_unique he he']
  obtain rfl := hp hu
  obtain rfl := hp hu'
  obtain rfl : m = A.comp x y y := by
    funext a b c hab hbc
    exact (hm hab hbc).unique (A.isGluingMap_comp x y y hab hbc)
  obtain rfl : m' = A.comp x x y := by
    funext a b c hab hbc
    exact (hm' hab hbc).unique (A.isGluingMap_comp x x y hab hbc)
  exact A.nonempty_homotopy x y ha hab hb f

section Modules

open BlobCategory

variable {U d} {M : Manifold (n + 1)} (p : BoundaryPart M Y) (r : S.Field p.rest)

/-- The maps `m` glue cylinders to a collar at the right. -/
def IsRightGluing {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
    (m : GluingMap (rightComplex U d p r x) (U.cylinderComplex d x y) (rightComplex U d p r y)) :
    Prop :=
  ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
    U.IsGluingMap (p.collarIncl (hm' := .inl rfl) (subset_left hab hbc))
      (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) (m hab hbc)

/-- The maps `m` glue cylinders to a collar at the left. -/
def IsLeftGluing {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
    (m : GluingMap (U.cylinderComplex d x y) (leftComplex U d p r y) (leftComplex U d p r x)) :
    Prop :=
  ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c),
    U.IsGluingMap (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc))
      (p.collarIncl (hm' := .inr rfl) (subset_right hab hbc)) (m hab hbc)

variable (A : U.BlobCategory d)

theorem BlobCategory.isProductMorphism (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    U.IsProductMorphism d x (A.product x) :=
  A.exists_product_eq x

theorem nonempty_rightModule
    (hU : ∀ C : Set (S.Field (p.collar .unit 0 (.inl rfl)).boundary),
      ∃ e, ExtendsHomeoAction U (C := C) e)
    (h : ∀ (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d})
    (m : GluingMap (rightComplex U d p r x) (U.cylinderComplex d x x) (rightComplex U d p r x)) (u),
      IsRightGluing p r m → U.IsProductMorphism d x u → ∀ {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
        (f : OneBall.unit ⟶ .mk hb), Nonempty (Homotopy ((rightComplex U d p r x).map f ≫
          GluingMap.padAbove m u hb hb') (𝟙 _))) : Nonempty (A.RightModule p r) := by
  choose act hact using fun (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (a b c : ℝ)
    (hab : a < b) (hbc : b < c) => exists_isGluingMap_right U x y hab hbc p r
  have assoc (x y z) {a b c e : ℝ} (hab : a < b) (hbc : b < c) (hce : c < e) :
      act x y a b c hab hbc ▷ _ ≫ act y z _ _ _ (hab.trans hbc) hce =
        (α_ _ _ _).hom ≫ _ ◁ A.comp x y z hbc hce ≫ act x z _ _ _ hab (hbc.trans hce) := by
    exact IsGluingMap.assoc (hact x y _ _ _ hab hbc) (hact y z _ _ _ (hab.trans hbc) hce)
      (A.isGluingMap_comp x y z hbc hce) (hact x z _ _ _ hab (hbc.trans hce)) rfl rfl rfl
  obtain ⟨R, rfl⟩ := A.toAInfinityCategory.exists_rightModule_of_homotopy act
    (fun x y => isNatural_right (hact x y _ _ _)) assoc
    fun x _ hb hb' f => h x _ _ (hact x x _ _ _) (A.isProductMorphism x) hb hb' f
  exact ⟨⟨R, fun x y _ _ _ hab hbc => hact x y _ _ _ hab hbc, fun x =>
    actsThrough_collar p _ (hU _) (R.vertexChain_one_families x)⟩⟩

theorem nonempty_leftModule
    (hU : ∀ C : Set (S.Field (p.collar .unit 1 (.inr rfl)).boundary),
      ∃ e, ExtendsHomeoAction U (C := C) e)
    (h : ∀ (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d})
    (m : GluingMap (U.cylinderComplex d x x) (leftComplex U d p r x) (leftComplex U d p r x)) (u),
      IsLeftGluing p r m → U.IsProductMorphism d x u → ∀ {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
        (f : OneBall.unit ⟶ .mk ha'), Nonempty (Homotopy ((leftComplex U d p r x).map f ≫
          GluingMap.padBelow m u ha ha') (𝟙 _))) : Nonempty (A.LeftModule p r) := by
  choose act hact using fun (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (a b c : ℝ)
    (hab : a < b) (hbc : b < c) => exists_isGluingMap_left U x y hab hbc p r
  have assoc (x y z) {a b c e : ℝ} (hab : a < b) (hbc : b < c) (hce : c < e) :
      A.comp x y z hab hbc ▷ _ ≫ act x z _ _ _ (hab.trans hbc) hce =
        (α_ _ _ _).hom ≫ _ ◁ act y z b c e hbc hce ≫ act x y _ _ _ hab (hbc.trans hce) := by
    exact IsGluingMap.assoc (A.isGluingMap_comp x y z hab hbc)
      (hact x z _ _ _ (hab.trans hbc) hce) (hact y z _ _ _ hbc hce)
      (hact x y _ _ _ hab (hbc.trans hce)) rfl rfl rfl
  obtain ⟨L, rfl⟩ := A.toAInfinityCategory.exists_leftModule_of_homotopy act
    (fun x y => isNatural_left (hact x y _ _ _)) assoc
    fun x _ ha ha' f => h x _ _ (hact x x _ _ _) (A.isProductMorphism x) ha ha' f
  exact ⟨⟨L, fun x y _ _ _ hab hbc => hact x y _ _ _ hab hbc, fun x =>
    actsThrough_collar p _ (hU _) (L.vertexChain_one_families x)⟩⟩

end Modules

end PLBlob.LocalRelations
