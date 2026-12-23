/-
Objects of a monoidal bicategory covered by labelled points.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Delooping
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Span

/-!
# Graded objects

Let the endomorphisms of the unit `I` of a linear monoidal bicategory be steps between the elements
of a monoid `K`. A graded object is covered by finitely many points labelled in `K`, the composites
of the points with the 1-morphisms back being steps between the labels. The graded objects, with the
1-morphisms that are read as steps at the points, are a restriction of the monoidal bicategory.

* `FurtherProofs.EmergentFermions.StepRelation.IsAdditive`: steps closed under sums and retracts.
* `FurtherProofs.EmergentFermions.GradedMark`: the covers by labelled points.
* `FurtherProofs.EmergentFermions.graded`: the restriction.
-/

universe w₀ w w₁ v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Steps are closed under finite sums and retracts. -/
class StepRelation.IsAdditive {E : Type u} [Category.{v} E] [Preadditive E] [MonoidalCategory E]
    {K : Type w} [Monoid K] (R : StepRelation E K) : Prop where
  of_sum {k l : K} {X : E} {J : Type} [Fintype J] {Y : J → E} (i : ∀ j, X ⟶ Y j)
    (r : ∀ j, Y j ⟶ X) : ∑ j, i j ≫ r j = 𝟙 X → (∀ j, R.IsStep k l (Y j)) → R.IsStep k l X

section Sections

variable {B : Type*} [Bicategory B] {D : Type*} [Bicategory D] {a b c : B}

/-- A 2-endomorphism through an adjunction passes the composite with an adjunction whose counit has
a section. -/
theorem exists_adjunction_comp {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) {s : 𝟙 b ⟶ g ≫ f}
    (hs : s ≫ adj.counit = 𝟙 (𝟙 b)) {f' : b ⟶ c} {g' : c ⟶ b} (adj' : f' ⊣ g')
    (s' : 𝟙 c ⟶ g' ≫ f') :
    ∃ (adj'' : f ≫ f' ⊣ g' ≫ g) (s'' : 𝟙 c ⟶ (g' ≫ g) ≫ f ≫ f'),
      s'' ≫ adj''.counit = s' ≫ adj'.counit := by
  refine ⟨adj.comp adj', s' ⊗≫ g' ◁ s ▷ f' ⊗≫ 𝟙 _, ?_⟩
  calc (s' ⊗≫ g' ◁ s ▷ f' ⊗≫ 𝟙 _) ≫ Adjunction.compCounit adj adj'
      = s' ⊗≫ g' ◁ (s ≫ adj.counit) ▷ f' ⊗≫ adj'.counit := by
        simp only [Adjunction.compCounit]
        bicategory
    _ = s' ≫ adj'.counit := by rw [hs]; bicategory

/-- The image of a 2-endomorphism through an adjunction. -/
theorem map_adjunction_counit (F : B ⥤ᵖ D) {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (s : 𝟙 b ⟶ g ≫ f) :
    ((F.mapId b).inv ≫ F.map₂ s ≫ (F.mapComp g f).hom) ≫ (F.mapAdjunction adj).counit =
      (F.mapId b).inv ≫ F.map₂ (s ≫ adj.counit) ≫ (F.mapId b).hom := by
  simp

/-- A composite through an object whose identity is a sum is a sum. -/
theorem exists_sum_through (k : Type*) [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {J : Type*} [Fintype J] {e : J → B}
    (g : ∀ j, b ⟶ e j) (p : ∀ j, e j ⟶ b) (s : ∀ j, 𝟙 b ⟶ g j ≫ p j) (r : ∀ j, g j ≫ p j ⟶ 𝟙 b)
    (h : ∑ j, s j ≫ r j = 𝟙 (𝟙 b)) (x : a ⟶ b) (y : b ⟶ c) :
    ∃ (i : ∀ j, x ≫ y ⟶ (x ≫ g j) ≫ p j ≫ y) (r' : ∀ j, (x ≫ g j) ≫ p j ≫ y ⟶ x ≫ y),
      ∑ j, i j ≫ r' j = 𝟙 (x ≫ y) := by
  have := HigherFusion.precomp_additive k c x
  have := HigherFusion.postcomp_additive k b y
  have hsum : ∑ j, x ◁ ((s j ≫ r j) ▷ y) = 𝟙 (x ≫ 𝟙 b ≫ y) :=
    ((postcomp b y ⋙ precomp c x).map_sum (fun j => s j ≫ r j) Finset.univ).symm.trans
      ((congrArg (fun t => x ◁ (t ▷ y)) h).trans ((postcomp b y ⋙ precomp c x).map_id _))
  let e (j : J) : x ≫ (g j ≫ p j) ≫ y ≅ (x ≫ g j) ≫ p j ≫ y :=
    whiskerLeftIso x (α_ _ _ _) ≪≫ (α_ _ _ _).symm
  refine ⟨fun j => x ◁ (λ_ y).inv ≫ x ◁ (s j ▷ y) ≫ (e j).hom,
    fun j => (e j).inv ≫ x ◁ (r j ▷ y) ≫ x ◁ (λ_ y).hom, ?_⟩
  have key (j : J) : (x ◁ (λ_ y).inv ≫ x ◁ (s j ▷ y) ≫ (e j).hom) ≫
      (e j).inv ≫ x ◁ (r j ▷ y) ≫ x ◁ (λ_ y).hom =
        x ◁ (λ_ y).inv ≫ x ◁ ((s j ≫ r j) ▷ y) ≫ x ◁ (λ_ y).hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight,
      Bicategory.whiskerLeft_comp]
  rw [Finset.sum_congr rfl fun j _ => key j, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hsum,
    Category.id_comp, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]

end Sections

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  [∀ a b : M, Preadditive (a ⟶ b)] {K : Type w} [Monoid K]

/-- A cover of an object by labelled points whose composites are steps between the labels. -/
structure GradedMark (R : StepRelation (EndMonoidal MC.tensorUnit.unit) K) (c : M) where
  /-- The indices. -/
  index : Type
  [fintype : Fintype index]
  /-- The labels. -/
  label (i : index) : K
  /-- The points. -/
  point (i : index) : MC.tensorUnit.unit ⟶ c
  /-- The 1-morphisms back. -/
  back (i : index) : c ⟶ MC.tensorUnit.unit
  isStep (i j : index) : R.IsStep (label i) (label j) (point i ≫ back j)
  exists_adjunctions : ∃ (adj : ∀ i, point i ⊣ back i) (s : ∀ i, 𝟙 c ⟶ back i ≫ point i),
    ∑ i, s i ≫ (adj i).counit = 𝟙 (𝟙 c)

variable {R : StepRelation (EndMonoidal MC.tensorUnit.unit) K}

instance {c : M} (s : GradedMark R c) : Fintype s.index := s.fintype

variable [R.IsAdditive]

namespace GradedMark

variable {a b c a' b' : M}

/-- Retracts of steps are steps. -/
theorem isStep_of_retract {k l : K} {p p' : EndMonoidal MC.tensorUnit.unit} (r : Retract p' p)
    (h : R.IsStep k l p) : R.IsStep k l p' :=
  StepRelation.IsAdditive.of_sum (J := Unit) (fun _ => r.i) (fun _ => r.r) (by simp) fun _ => h

/-- Whether an endomorphism of the unit is a step depends on its isomorphism class only. -/
theorem isStep_of_homMk_eq {k l : K} {p p' : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit}
    (hp : R.IsStep k l p) (h : Ho.homMk p' = Ho.homMk p) : R.IsStep k l p' := by
  obtain ⟨e⟩ := Ho.nonempty_iso_of_homMk_eq h
  exact isStep_of_retract (p := p) (p' := p') (Retract.ofIso e) hp

/-- The 1-morphisms between covered objects that are read as steps at the points. -/
def Mem (s : GradedMark R a) (t : GradedMark R b) : ObjectProperty (a ⟶ b) :=
  fun f => ∀ i j, R.IsStep (s.label i) (t.label j) (s.point i ≫ f ≫ t.back j)

/-- The identity of a covered object is read as steps. -/
theorem id_mem (s : GradedMark R a) : Mem s s (𝟙 a) := fun i j =>
  isStep_of_homMk_eq (s.isStep i j) (Ho.homMk_congr (whiskerLeftIso _ (λ_ _)))

variable {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k)

include hC

/-- An endomorphism of the unit through a covered object is a step when its composites through the
points are. -/
theorem isStep_of_cover (t : GradedMark R b) {x : MC.tensorUnit.unit ⟶ b}
    {y : b ⟶ MC.tensorUnit.unit} {l l' : K}
    (h : ∀ m, R.IsStep l l' ((x ≫ t.back m) ≫ t.point m ≫ y)) : R.IsStep l l' (x ≫ y) := by
  obtain ⟨adj, σ, hσ⟩ := t.exists_adjunctions
  have := hC.toLocallyLinear
  obtain ⟨i, r, hir⟩ := exists_sum_through k t.back t.point σ (fun m => (adj m).counit) hσ x y
  exact StepRelation.IsAdditive.of_sum i r hir h

/-- A composite is read as steps. -/
theorem comp_mem {s : GradedMark R a} {t : GradedMark R b} {r : GradedMark R c} {f : a ⟶ b}
    {g : b ⟶ c} (hf : Mem s t f) (hg : Mem t r g) : Mem s r (f ≫ g) := fun i j =>
  isStep_of_homMk_eq (p := (s.point i ≫ f) ≫ g ≫ r.back j)
    (isStep_of_cover hC t fun m => isStep_of_homMk_eq (R.comp (hf i m) (hg m j))
      (Ho.homMk_congr (whiskerRightIso (α_ _ _ _) _)))
    (Ho.homMk_congr (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm))

omit hC in
/-- The cover of a tensor product. -/
def tensor (hC : MC.IsLinear k) (s : GradedMark R a) (t : GradedMark R b) :
    GradedMark R (MC.tensorObj a b) where
  index := s.index × t.index
  label i := s.label i.1 * t.label i.2
  point i := MC.tensorUnit.leftUnitor.inv.app MC.tensorUnit.unit ≫
    MC.tensorHom (s.point i.1) (t.point i.2)
  back i := MC.tensorHom (s.back i.1) (t.back i.2) ≫ MC.tensorUnit.lApp MC.tensorUnit.unit
  isStep i j :=
    letI := Ho.monoidalCategory MC
    isStep_of_homMk_eq (R.tensor (s.isStep i.1 j.1) (t.isStep i.2 j.2))
      (pair_word (C := Ho M) (Ho.homMk (s.point i.1)) (Ho.homMk (t.point i.2))
        (Ho.homMk (s.back j.1)) (Ho.homMk (t.back j.2)))
  exists_adjunctions := by
    obtain ⟨adj, σ, hσ⟩ := s.exists_adjunctions
    obtain ⟨adj', σ', hσ'⟩ := t.exists_adjunctions
    let e := appEquivalence MC.tensorUnit.leftUnitor MC.tensorUnit.unit
    let E : Bicategory.Equivalence MC.tensorUnit.unit
        (MC.tensorObj MC.tensorUnit.unit MC.tensorUnit.unit) :=
      .mkOfAdjointifyCounit (f := e.inv) (g := e.hom) e.counit.symm e.unit.symm
    choose adj₂ s₂ h₂ using fun i : s.index × t.index => exists_adjunction_comp
      ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩ (E.counit.inv_hom_id)
      (MC.tensor.mapAdjunction (BraidedDualizability.prodAdjunction (adj i.1) (adj' i.2)))
      ((MC.tensor.mapId (a, b)).inv ≫ MC.tensor.map₂ (σ i.1 ×ₘ σ' i.2) ≫
        (MC.tensor.mapComp (s.back i.1 ×ₘ t.back i.2) (s.point i.1 ×ₘ t.point i.2)).hom)
    have h₃ (i : s.index × t.index) := (h₂ i).trans (map_adjunction_counit MC.tensor
      (BraidedDualizability.prodAdjunction (adj i.1) (adj' i.2)) (σ i.1 ×ₘ σ' i.2))
    refine ⟨adj₂, s₂, (Finset.sum_congr rfl fun i _ => h₃ i).trans ?_⟩
    have h := tensorHom₂_sum_sum hC (fun i => σ i ≫ (adj i).counit) fun j => σ' j ≫ (adj' j).counit
    rw [hσ, hσ'] at h
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp]
    exact (congrArg (fun m => _ ≫ m ≫ _) (h.trans (MC.tensor.map₂_id _))).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _))

omit hC in
/-- The unit with a label. -/
def unit (R : StepRelation (EndMonoidal MC.tensorUnit.unit) K) [R.IsAdditive] (l : K) :
    GradedMark R MC.tensorUnit.unit where
  index := Unit
  label _ := l
  point _ := 𝟙 _
  back _ := 𝟙 _
  isStep _ _ := isStep_of_homMk_eq (R.unit l) (Ho.homMk_congr (λ_ _))
  exists_adjunctions := ⟨fun _ => Bicategory.Adjunction.id _, fun _ => (ρ_ _).inv,
    (Fintype.sum_unique _).trans (ρ_ (𝟙 MC.tensorUnit.unit)).inv_hom_id⟩

/-- A tensor product is read as products. -/
theorem tensor_mem {s : GradedMark R a} {s' : GradedMark R a'} {t : GradedMark R b}
    {t' : GradedMark R b'} {f : a ⟶ a'} {g : b ⟶ b'} (hf : Mem s s' f) (hg : Mem t t' g) :
    Mem (s.tensor hC t) (s'.tensor hC t') (MC.tensorHom f g) := fun i j =>
  letI := Ho.monoidalCategory MC
  isStep_of_homMk_eq (R.tensor (hf i.1 j.1) (hg i.2 j.2)) (tensor_word (C := Ho M)
    (Ho.homMk (s.point i.1)) (Ho.homMk (t.point i.2)) (Ho.homMk f) (Ho.homMk g)
      (Ho.homMk (s'.back j.1)) (Ho.homMk (t'.back j.2)))

/-- The associator is read as products. -/
theorem assoc_mem (s : GradedMark R a) (t : GradedMark R b) (r : GradedMark R c) :
    Mem ((s.tensor hC t).tensor hC r) (s.tensor hC (t.tensor hC r)) (MC.assocApp a b c) :=
  fun i j => by
    let := Ho.monoidalCategory MC
    have h := R.tensor (s.isStep i.1.1 j.1) (R.tensor (t.isStep i.1.2 j.2.1) (r.isStep i.2 j.2.2))
    rw [← mul_assoc] at h
    exact isStep_of_homMk_eq h (assoc_word (C := Ho M) (Ho.homMk (s.point i.1.1))
      (Ho.homMk (t.point i.1.2)) (Ho.homMk (r.point i.2)) (Ho.homMk (s.back j.1))
      (Ho.homMk (t.back j.2.1)) (Ho.homMk (r.back j.2.2)))

/-- The inverse associator is read as products. -/
theorem assocInv_mem (s : GradedMark R a) (t : GradedMark R b) (r : GradedMark R c) :
    Mem (s.tensor hC (t.tensor hC r)) ((s.tensor hC t).tensor hC r) (MC.assocInvApp a b c) :=
  fun i j => by
    let := Ho.monoidalCategory MC
    have h := R.tensor (s.isStep i.1 j.1.1) (R.tensor (t.isStep i.2.1 j.1.2) (r.isStep i.2.2 j.2))
    rw [← mul_assoc (s.label j.1.1)] at h
    exact isStep_of_homMk_eq h (assocInv_word (C := Ho M) (Ho.homMk (s.point i.1))
      (Ho.homMk (t.point i.2.1)) (Ho.homMk (r.point i.2.2)) (Ho.homMk (s.back j.1.1))
      (Ho.homMk (t.back j.1.2)) (Ho.homMk (r.back j.2)))

/-- The left unitor is read as steps. -/
theorem left_mem (s : GradedMark R a) : Mem ((unit R 1).tensor hC s) s (MC.tensorUnit.lApp a) :=
  fun i j => by
    let := Ho.monoidalCategory MC
    have h := s.isStep i.2 j
    rw [← one_mul (s.label i.2)] at h
    exact isStep_of_homMk_eq h
      (left_word (C := Ho M) (Ho.homMk (s.point i.2)) (Ho.homMk (s.back j)))

/-- The inverse left unitor is read as steps. -/
theorem leftInv_mem (s : GradedMark R a) :
    Mem s ((unit R 1).tensor hC s) (MC.tensorUnit.leftUnitor.inv.app a) := fun i j => by
  let := Ho.monoidalCategory MC
  have h := s.isStep i j.2
  rw [← one_mul (s.label j.2)] at h
  exact isStep_of_homMk_eq h
    (leftInv_word (C := Ho M) (Ho.homMk (s.point i)) (Ho.homMk (s.back j.2)))

/-- The right unitor is read as steps. -/
theorem right_mem (s : GradedMark R a) : Mem (s.tensor hC (unit R 1)) s (MC.tensorUnit.rApp a) :=
  fun i j => by
    let := Ho.monoidalCategory MC
    have h := s.isStep i.1 j
    rw [← mul_one (s.label i.1)] at h
    exact isStep_of_homMk_eq h
      (right_word (C := Ho M) (Ho.homMk (s.point i.1)) (Ho.homMk (s.back j)))

/-- The inverse right unitor is read as steps. -/
theorem rightInv_mem (s : GradedMark R a) :
    Mem s (s.tensor hC (unit R 1)) (MC.tensorUnit.rightUnitor.inv.app a) := fun i j => by
  let := Ho.monoidalCategory MC
  have h := s.isStep i j.1
  rw [← mul_one (s.label j.1)] at h
  exact isStep_of_homMk_eq h
    (rightInv_word (C := Ho M) (Ho.homMk (s.point i)) (Ho.homMk (s.back j.1)))

end GradedMark

variable {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k)

variable (R) in
/-- **The graded objects**: objects covered by labelled points, with the 1-morphisms that are read
as steps between the labels. -/
def graded : Restriction MC where
  Mark := GradedMark R
  Mem := GradedMark.Mem
  id_mem := GradedMark.id_mem
  comp_mem := GradedMark.comp_mem hC
  tensorMark s t := s.tensor hC t
  tensor_mem := GradedMark.tensor_mem hC
  assoc_mem := GradedMark.assoc_mem hC
  assocInv_mem := GradedMark.assocInv_mem hC
  unitMark := GradedMark.unit R 1
  left_mem := GradedMark.left_mem hC
  leftInv_mem := GradedMark.leftInv_mem hC
  right_mem := GradedMark.right_mem hC
  rightInv_mem := GradedMark.rightInv_mem hC

end FurtherProofs.EmergentFermions
