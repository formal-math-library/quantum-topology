/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyUnion
import Canon.Lemmas.HQFT.GCobordism.Proofs.Relations
import Canon.Lemmas.HQFT.GCobordism.Proofs.Value
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The symmetric monoidal functor of a homotopy quantum field theory

A homotopy quantum field theory `H` in the sense of Turaev's axioms has values on the surfaces with
a map to `X`.  A `G`-surface has only a homotopy class of maps, and the functor of `H` takes it to
the value of `H` for a chosen map.  The maps `H.map p` and `H.bimap p` of the morphisms between
surfaces and of those from a disjoint union satisfy all relations that make this a symmetric
monoidal functor.

## Main definitions and results

* `HQFT.functor E H`: the functor, with an instance `(H.functor E).Braided`.
* `HQFT.functorIso E H M`: its values on the surfaces with a map are those of `H`.
-/

open Set CategoryTheory MonoidalCategory ComplementaryLemmas FieldTheoryResults.HQFTUnique

universe v w w'

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {k : Type w'} [CommRing k] (H : HQFT.{0} X x 2 k)
  {M N L P M' N' : XManifold.{0} X x 2}

open GCob DisjointSum

/-- The map that a theory gives to a morphism between X-surfaces. -/
def map (p : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy) : H.space M ⟶ H.space N :=
  ModuleCat.ofHom (H.value p)

/-- The map of a composite. -/
theorem map_comp (p : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy)
    (q : (of N.toHomotopy : GCob E) ⟶ of L.toHomotopy) : H.map (p ≫ q) = H.map p ≫ H.map q :=
  congrArg ModuleCat.ofHom (H.value_comp p q)

/-- The map of an identity. -/
theorem map_id : H.map (𝟙 (of M.toHomotopy : GCob E)) = 𝟙 (H.space M) :=
  congrArg ModuleCat.ofHom ((H.value_cyl (.refl M)).trans
    (LinearMap.ext (act_eq_refl H (.refl M) fun _ => rfl)))

/-- The map of a mapping cylinder. -/
theorem map_cyl (f : M.XHomeomorph N) : H.map (cyl f.toHomotopy : (of M.toHomotopy : GCob E) ⟶ _) =
    ModuleCat.ofHom (H.act f).toLinearMap :=
  congrArg ModuleCat.ofHom (H.value_cyl f)

/-- The map of an X-cobordism. -/
theorem map_ofXCobordism (W : XCobordism.{0} X x 2) :
    H.map (ofXCobordism W : (of W.xBase₀.toHomotopy : GCob E) ⟶ _) = ModuleCat.ofHom (H.τ W) := by
  refine congrArg ModuleCat.ofHom ((H.value_hom (.refl W.xBase₀) (.refl W.xBase₁)).trans
    (LinearMap.ext fun y => (H.act _).symm_apply_eq.2 ?_))
  exact (congrArg (H.τ W) (act_eq_refl H _ (fun _ => rfl) y)).trans
    (act_eq_refl H _ (fun _ => rfl) _).symm

/-- The identification of the disjoint union of two X-surfaces is the identity. -/
theorem join_union (M N : XManifold.{0} X x 2) :
    (join (E := E) (union M N)).hom = 𝟙 (of (sum M N).toHomotopy : GCob E) :=
  congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply (by rintro (m | m) <;> rfl))

/-- The map that a theory gives to a morphism from a disjoint union of X-surfaces. -/
def bimap (p : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    H.space M ⊗ H.space N ⟶ H.space L :=
  (H.tensorIso (union M N)).toModuleIso.inv ≫ H.map ((join (union M N)).inv ≫ p)

/-- The map of a composite from a disjoint union. -/
theorem bimap_comp (p : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of L.toHomotopy : GCob E))
    (q : (of L.toHomotopy : GCob E) ⟶ of P.toHomotopy) :
    H.bimap (p ≫ q) = H.bimap p ≫ H.map q := by
  rw [bimap, bimap, Category.assoc, ← map_comp, Category.assoc]

/-- The map of a disjoint union of two morphisms. -/
theorem tensorHom_comp_bimap (p : (of M.toHomotopy : GCob E) ⟶ of M'.toHomotopy)
    (q : (of N.toHomotopy : GCob E) ⟶ of N'.toHomotopy)
    (r : of M'.toHomotopy ⊗ of N'.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    (H.map p ⊗ₘ H.map q) ≫ H.bimap r = H.bimap ((p ⊗ₘ q) ≫ r) := by
  let u : (of (sum M N).toHomotopy : GCob E) ⟶ of (sum M' N').toHomotopy := GCob.union p q
  have h : (join (union M N)).hom ≫ u = (p ⊗ₘ q) ≫ (join (union M' N')).hom :=
    ((congrArg (· ≫ u) (join_union M N)).trans (Category.id_comp u)).trans
      ((congrArg (u ≫ ·) (join_union M' N')).trans (Category.comp_id u)).symm
  have h' : (join (union M N)).inv ≫ (p ⊗ₘ q) ≫ r = u ≫ (join (union M' N')).inv ≫ r := by
    rw [Iso.inv_comp_eq, reassoc_of% h, Iso.hom_inv_id_assoc]
  have ht : (H.map p ⊗ₘ H.map q) ≫ (H.tensorIso (union M' N')).toModuleIso.inv =
      (H.tensorIso (union M N)).toModuleIso.inv ≫ H.map u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (congrArg ModuleCat.ofHom (H.tensorIso_comp_value p q)).symm
  rw [bimap, bimap, h', map_comp, reassoc_of% ht]

/-- The map of a disjoint union of a morphism with an identity on the right. -/
theorem whiskerRight_comp_bimap (p : (of M.toHomotopy : GCob E) ⟶ of M'.toHomotopy)
    (r : of M'.toHomotopy ⊗ of N.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    H.map p ▷ H.space N ≫ H.bimap r = H.bimap (p ▷ of N.toHomotopy ≫ r) := by
  rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_comp_bimap, map_id]

/-- The map of a disjoint union of a morphism with an identity on the left. -/
theorem whiskerLeft_comp_bimap (q : (of N.toHomotopy : GCob E) ⟶ of N'.toHomotopy)
    (r : of M.toHomotopy ⊗ of N'.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    H.space M ◁ H.map q ≫ H.bimap r = H.bimap (of M.toHomotopy ◁ q ≫ r) := by
  rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_comp_bimap, map_id]

/-- The identification of a disjoint union. -/
theorem bimap_join (D : M.DisjointUnion N L) :
    H.bimap (join (E := E) D).hom = (H.tensorIso D).toModuleIso.inv := by
  have h : (join (union M N)).inv ≫ (join D).hom =
      (cyl D.toXHomeomorph.toHomotopy : (of (sum M N).toHomotopy : GCob E) ⟶ of L.toHomotopy) :=
    (Iso.inv_comp_eq _).2 ((congrArg (· ≫ cyl D.toXHomeomorph.toHomotopy)
      (join_union M N)).trans (Category.id_comp _)).symm
  rw [bimap, h, map_cyl, Iso.inv_comp_eq, Iso.eq_comp_inv]
  refine ModuleCat.hom_ext ((H.tensorIso_natural (union M N) D (.refl M) (.refl N) D.toXHomeomorph
    (fun _ => rfl) fun _ => rfl).trans ?_)
  have hr (M : XManifold.{0} X x 2) : (H.act (.refl M)).toLinearMap = LinearMap.id :=
    LinearMap.ext (act_eq_refl H (.refl M) fun _ => rfl)
  rw [hr, hr, TensorProduct.map_id]
  rfl

/-- Morphisms from a disjoint union of two X-surfaces factor through it. -/
theorem bimap_eq (D : M.DisjointUnion N L)
    (p : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of P.toHomotopy : GCob E)) :
    H.bimap p = (H.tensorIso D).toModuleIso.inv ≫ H.map ((join D).inv ≫ p) := by
  rw [← bimap_join (E := E), ← bimap_comp, Iso.hom_inv_id_assoc]

variable {MN NP : XManifold.{0} X x 2}

/-- Associativity. -/
theorem bimap_assoc {a : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of MN.toHomotopy : GCob E)}
    {b : of MN.toHomotopy ⊗ of P.toHomotopy ⟶ of L.toHomotopy}
    {c : of N.toHomotopy ⊗ of P.toHomotopy ⟶ of NP.toHomotopy}
    {d : of M.toHomotopy ⊗ of NP.toHomotopy ⟶ of L.toHomotopy}
    (h : a ▷ _ ≫ b = (α_ _ _ _).hom ≫ _ ◁ c ≫ d) :
    H.bimap a ▷ _ ≫ H.bimap b = (α_ _ _ _).hom ≫ _ ◁ H.bimap c ≫ H.bimap d := by
  let R := regroup (union M N) (union (sum M N) P)
  have j := join_join (E := E) (union M N) (union (sum M N) P) (union N P) R
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have e : H.bimap (join (E := E) (union M N)).hom ▷ _ ≫
      H.bimap (join (E := E) (union (sum M N) P)).hom = (α_ _ _ _).hom ≫
        _ ◁ H.bimap (join (E := E) (union N P)).hom ≫ H.bimap (join (E := E) R).hom := by
    have h := congrArg Iso.inv (Iso.ext (α := (H.tensorIso (union (sum M N) P)).toModuleIso ≪≫
      whiskerRightIso (H.tensorIso (union M N)).toModuleIso _ ≪≫ α_ _ _ _)
        (β := (H.tensorIso R).toModuleIso ≪≫
          whiskerLeftIso _ (H.tensorIso (union N P)).toModuleIso)
      (congrArg ModuleCat.ofHom (H.tensorIso_assoc (union M N) (union (sum M N) P) (union N P) R
        (fun _ => rfl) (fun _ => rfl) fun _ => rfl)))
    rw [← Iso.inv_comp_eq]
    simp only [bimap_join]
    simpa using h
  have f : (join (union (sum M N) P)).inv ≫ ((join (union M N)).inv ≫ a) ▷ _ ≫ b =
      (join R).inv ≫ _ ◁ ((join (union N P)).inv ≫ c) ≫ d := by
    rw [Iso.inv_comp_eq, ← cancel_epi ((join (union M N)).hom ▷ _), reassoc_of% j]
    simp [h]
  calc
    _ = H.bimap (join (E := E) (union M N)).hom ▷ _ ≫
          H.bimap (join (E := E) (union (sum M N) P)).hom ≫
          H.map ((join (union (sum M N) P)).inv ≫ ((join (union M N)).inv ≫ a) ▷ _ ≫ b) := by
      rw [← bimap_comp, Iso.hom_inv_id_assoc, ← whiskerRight_comp_bimap,
        ← comp_whiskerRight_assoc, ← bimap_comp, Iso.hom_inv_id_assoc]
    _ = (α_ _ _ _).hom ≫ _ ◁ H.bimap (join (E := E) (union N P)).hom ≫
          H.bimap (join (E := E) R).hom ≫
          H.map ((join R).inv ≫ _ ◁ ((join (union N P)).inv ≫ c) ≫ d) := by
      rw [f, reassoc_of% e]
    _ = _ := by
      rw [← bimap_comp, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_bimap,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← bimap_comp, Iso.hom_inv_id_assoc]

/-- Symmetry. -/
theorem braiding_comp_bimap (p : of N.toHomotopy ⊗ of M.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    (β_ (H.space M) (H.space N)).hom ≫ H.bimap p = H.bimap ((β_ _ _).hom ≫ p) := by
  have e : (H.tensorIso (union M N).symm).toModuleIso.hom =
      (H.tensorIso (union M N)).toModuleIso.hom ≫ (β_ _ _).hom :=
    congrArg ModuleCat.ofHom (H.tensorIso_swap (union M N) _ (fun _ => rfl) fun _ => rfl)
  have e' : (β_ _ _).hom ≫ (H.tensorIso (union M N).symm).toModuleIso.inv =
      (H.tensorIso (union M N)).toModuleIso.inv := by
    rw [Iso.comp_inv_eq, e, Iso.inv_hom_id_assoc]
  have j : (join (union M N).symm).inv = (join (E := E) (union M N)).inv ≫ (β_ _ _).hom := by
    rw [Iso.eq_inv_comp, ← join_swap (union M N) (union M N).symm (fun _ => rfl) fun _ => rfl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [H.bimap_eq (union M N), H.bimap_eq (union M N).symm, reassoc_of% e', j, Category.assoc]

/-- The identification of the space of an empty surface with the unit. -/
def unitHom (M : XManifold.{0} X x 2) (hM : IsEmpty M.M) : 𝟙_ (ModuleCat k) ≅ H.space M :=
  (H.unitIso M hM).symm.toModuleIso

/-- The right unit. -/
theorem whiskerLeft_unitHom_comp_bimap (hN : IsEmpty N.M)
    (p : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    H.space M ◁ (H.unitHom N hN).hom ≫ H.bimap p =
      (ρ_ _).hom ≫ H.map ((ρ_ _).inv ≫ of M.toHomotopy ◁ (GCob.unitIso N hN).hom ≫ p) := by
  let D := (XManifold.DisjointUnion.ofIsEmpty N M).symm
  have e : ((H.tensorIso D).toModuleIso.hom ≫ _ ◁ (H.unitHom N hN).inv) ≫ (ρ_ _).hom = 𝟙 _ :=
    congrArg ModuleCat.ofHom ((H.tensorIso_unit_right D hN (.refl M) fun _ => rfl).trans
      (LinearMap.ext fun y => (H.act _).symm_apply_eq.2 (act_eq_refl H _ (fun _ => rfl) y).symm))
  have e' : H.space M ◁ (H.unitHom N hN).hom ≫ (H.tensorIso D).toModuleIso.inv = (ρ_ _).hom := by
    rw [← cancel_epi (H.space M ◁ (H.unitHom N hN).inv),
      ← cancel_epi (H.tensorIso D).toModuleIso.hom, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id, ← e, Category.assoc]
  have j : of M.toHomotopy ◁ (GCob.unitIso N hN).hom ≫ (join (E := E) D).hom = (ρ_ _).hom :=
    (join_unit_right (E := E) D hN (.refl M) fun _ => rfl).trans (Category.comp_id _)
  have j' : (join D).inv = (ρ_ _).inv ≫ of M.toHomotopy ◁ (GCob.unitIso (E := E) N hN).hom := by
    rw [Iso.eq_inv_comp, ← j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [H.bimap_eq D, reassoc_of% e', j', Category.assoc]

/-- The left unit. -/
theorem whiskerRight_unitHom_comp_bimap (hM : IsEmpty M.M)
    (p : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    (H.unitHom M hM).hom ▷ H.space N ≫ H.bimap p =
      (λ_ _).hom ≫ H.map ((λ_ _).inv ≫ (GCob.unitIso M hM).hom ▷ of N.toHomotopy ≫ p) := by
  let D := XManifold.DisjointUnion.ofIsEmpty M N
  have e : ((H.tensorIso D).toModuleIso.hom ≫ (H.unitHom M hM).inv ▷ _) ≫ (λ_ _).hom = 𝟙 _ :=
    congrArg ModuleCat.ofHom ((H.tensorIso_unit_left D hM (.refl N) fun _ => rfl).trans
      (LinearMap.ext fun y => (H.act _).symm_apply_eq.2 (act_eq_refl H _ (fun _ => rfl) y).symm))
  have e' : (H.unitHom M hM).hom ▷ H.space N ≫ (H.tensorIso D).toModuleIso.inv = (λ_ _).hom := by
    rw [← cancel_epi ((H.unitHom M hM).inv ▷ H.space N),
      ← cancel_epi (H.tensorIso D).toModuleIso.hom, inv_hom_whiskerRight_assoc,
      Iso.hom_inv_id, ← e, Category.assoc]
  have j : (GCob.unitIso M hM).hom ▷ of N.toHomotopy ≫ (join (E := E) D).hom = (λ_ _).hom :=
    (join_unit_left (E := E) D hM (.refl N) fun _ => rfl).trans (Category.comp_id _)
  have j' : (join D).inv = (λ_ _).inv ≫ (GCob.unitIso (E := E) M hM).hom ▷ of N.toHomotopy := by
    rw [Iso.eq_inv_comp, ← j, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [H.bimap_eq D, reassoc_of% e', j', Category.assoc]

/-- The identifications with the unit agree. -/
theorem unitHom_comp_map (hM : IsEmpty M.M) (hN : IsEmpty N.M) :
    (H.unitHom M hM).hom ≫ H.map ((GCob.unitIso (E := E) M hM).inv ≫ (GCob.unitIso N hN).hom) =
      (H.unitHom N hN).hom := by
  let p := (GCob.unitIso M hM).inv ▷ of N.toHomotopy ≫ (λ_ (of N.toHomotopy : GCob E)).hom
  have hr := H.whiskerLeft_unitHom_comp_bimap hN p
  have hl := H.whiskerRight_unitHom_comp_bimap hM p
  rw [hom_inv_whiskerRight_assoc, Iso.inv_hom_id, map_id, Category.comp_id] at hl
  have h := whisker_exchange_assoc (H.unitHom M hM).hom (H.unitHom N hN).hom (H.bimap p)
  have e : (ρ_ (of M.toHomotopy)).inv ≫ _ ◁ (GCob.unitIso (E := E) N hN).hom ≫ p =
      (GCob.unitIso M hM).inv ≫ (GCob.unitIso N hN).hom := by
    simp [p, whisker_exchange_assoc, unitors_equal]
  rw [hr, hl, e, leftUnitor_naturality, rightUnitor_naturality_assoc, unitors_equal] at h
  exact ((cancel_epi _).1 h).symm

/-- The isomorphism that a theory gives to an isomorphism of X-surfaces. -/
def mapIso (p : (of M.toHomotopy : GCob E) ≅ of N.toHomotopy) : H.space M ≅ H.space N where
  hom := H.map p.hom
  inv := H.map p.inv
  hom_inv_id := by rw [← map_comp, Iso.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, Iso.inv_hom_id, map_id]

/-- The isomorphism that a theory gives to an isomorphism from a disjoint union of X-surfaces. -/
def bimapIso (p : of M.toHomotopy ⊗ of N.toHomotopy ≅ (of L.toHomotopy : GCob E)) :
    H.space M ⊗ H.space N ≅ H.space L :=
  (H.tensorIso (union M N)).symm.toModuleIso ≪≫ H.mapIso ((join (union M N)).symm ≪≫ p)

/-- An X-surface isomorphic to a `G`-surface. -/
def _root_.HQFT.GCob.strict (S : GCob E) : XManifold.{0} X x 2 :=
  HomotopyXManifold.strict S

/-- The isomorphism of a `G`-surface with an X-surface. -/
def _root_.HQFT.GCob.strictIso (S : GCob E) : S ≅ of S.strict.toHomotopy :=
  isoMk (HomotopyXManifold.toStrict S)

variable (E) in
/-- The functor of a theory. -/
def functor : GCob E ⥤ ModuleCat k where
  obj S := H.space S.strict
  map {S T} p := H.map ((strictIso S).inv ≫ p ≫ (strictIso T).hom)
  map_id S := by simp [← map_id (E := E)]
  map_comp p q := by simp [← map_comp]

/-- The identification of an empty surface with the unit. -/
theorem _root_.HQFT.GCob.unitIso_strict (h : IsEmpty (𝟙_ (GCob E)).strict.M) :
    GCob.unitIso _ h = strictIso (𝟙_ (GCob E)) :=
  Iso.ext (congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply fun m =>
    isEmptyElim (α := (HomotopyXManifold.empty X x 2).M) m))

variable (E) in
/-- The identifications that make the functor of a theory monoidal. -/
def coreMonoidal : (H.functor E).CoreMonoidal where
  εIso := H.unitHom (𝟙_ (GCob E)).strict
    (inferInstanceAs (IsEmpty (HomotopyXManifold.empty X x 2).M))
  μIso S T := H.bimapIso (((strictIso S).symm ⊗ᵢ (strictIso T).symm) ≪≫ strictIso (S ⊗ T))
  μIso_hom_natural_left {S T} f U := by
    change H.map _ ▷ _ ≫ H.bimap _ = H.bimap _ ≫ H.map _
    rw [whiskerRight_comp_bimap, ← bimap_comp]
    refine congrArg H.bimap ?_
    simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc]
  μIso_hom_natural_right {S T} U f := by
    change _ ◁ H.map _ ≫ H.bimap _ = H.bimap _ ≫ H.map _
    rw [whiskerLeft_comp_bimap, ← bimap_comp]
    refine congrArg H.bimap ?_
    simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc]
  associativity S T U := by
    change H.bimap _ ▷ _ ≫ H.bimap _ ≫ H.map _ = _ ≫ _ ◁ H.bimap _ ≫ H.bimap _
    rw [← bimap_comp]
    refine H.bimap_assoc ?_
    simp [← tensorHom_id, ← id_tensorHom]
  left_unitality S := by
    change (λ_ (H.space _)).hom = (H.unitHom _ _).hom ▷ _ ≫ H.bimap _ ≫ H.map _
    rw [← bimap_comp, whiskerRight_unitHom_comp_bimap, unitIso_strict]
    simp [MonoidalCategory.tensorHom_def, map_id]
  right_unitality S := by
    change (ρ_ (H.space _)).hom = _ ◁ (H.unitHom _ _).hom ≫ H.bimap _ ≫ H.map _
    rw [← bimap_comp, whiskerLeft_unitHom_comp_bimap, unitIso_strict]
    simp [MonoidalCategory.tensorHom_def', map_id]

/-- The functor of a theory is monoidal. -/
instance : (H.functor E).Monoidal := (H.coreMonoidal E).toMonoidal

/-- The functor of a theory is symmetric. -/
instance : (H.functor E).Braided where
  braided S T := by
    change H.bimap _ ≫ H.map _ = (β_ (H.space _) (H.space _)).hom ≫ H.bimap _
    rw [← bimap_comp, braiding_comp_bimap]
    refine congrArg H.bimap ?_
    simp

variable (E) in
/-- The functor of a theory has the values of the theory. -/
def functorIso (M : XManifold.{0} X x 2) : (H.functor E).obj (of M.toHomotopy) ≅ H.space M :=
  H.mapIso (strictIso (of M.toHomotopy : GCob E)).symm

/-- The functor of a theory on morphisms between X-surfaces. -/
@[reassoc]
theorem functor_map_comp_functorIso (p : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy) :
    (H.functor E).map p ≫ (H.functorIso E N).hom = (H.functorIso E M).hom ≫ H.map p := by
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← map_comp, ← map_comp]
  simp

open Functor.LaxMonoidal in
/-- The functor of a theory on disjoint unions. -/
theorem μ_functor_comp_functorIso
    (p : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    μ (H.functor E) _ _ ≫ (H.functor E).map p ≫ (H.functorIso E L).hom =
      ((H.functorIso E M).hom ⊗ₘ (H.functorIso E N).hom) ≫ H.bimap p := by
  change H.bimap _ ≫ H.map _ ≫ H.map _ = (H.map _ ⊗ₘ H.map _) ≫ _
  rw [← map_comp, ← bimap_comp, tensorHom_comp_bimap]
  refine congrArg H.bimap ?_
  simp

open Functor.LaxMonoidal in
/-- The functor of a theory on empty X-surfaces. -/
theorem ε_functor_comp_functorIso (hM : IsEmpty M.M) :
    ε (H.functor E) ≫ (H.functor E).map (GCob.unitIso M hM).hom ≫ (H.functorIso E M).hom =
      (H.unitHom M hM).hom := by
  have h0 : IsEmpty (𝟙_ (GCob E)).strict.M :=
    inferInstanceAs (IsEmpty (HomotopyXManifold.empty X x 2).M)
  change (H.unitHom _ h0).hom ≫ H.map _ ≫ H.map _ = _
  rw [← map_comp, ← H.unitHom_comp_map (E := E) h0 hM, unitIso_strict]
  simp

end HQFT

end
