/-
A finite semisimple 2-category has an object of which all objects are retracts.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Components

/-!
# An object generating a finite semisimple 2-category

The direct sum `R` of representatives of the simple objects of a finite semisimple 2-category
covers every object: the identity of every `c` is a retract of a composite `c ⟶ R ⟶ c`.

* `HigherFusion.Reduction.exists_objectGenerator`: the object.
-/

universe w v u w₀

open CategoryTheory Bicategory Limits

noncomputable section

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B]

/-- A point retraction from a retract of the identity by a loop. -/
theorem nonempty_pointRetraction_of_retract {p q : B} {f : p ⟶ q} {g : q ⟶ p}
    (e : Retract (𝟙 q) (g ≫ f)) : Nonempty (PointRetraction p q) :=
  ⟨⟨f, g, e.i, e.r, e.retract⟩⟩

/-- Point retractions compose. -/
theorem nonempty_pointRetraction_trans {p q s : B} (e : PointRetraction p q)
    (e' : PointRetraction q s) : Nonempty (PointRetraction p s) :=
  nonempty_pointRetraction_of_retract (f := e.point ≫ e'.point) (g := e'.back ≫ e.back)
    ((⟨e'.sec, e'.ret, e'.sec_ret⟩ : Retract (𝟙 s) (e'.back ≫ e'.point)).trans
      ((Retract.ofIso (whiskerLeftIso e'.back (λ_ e'.point).symm)).trans
        ((((⟨e.sec, e.ret, e.sec_ret⟩ : Retract (𝟙 q) (e.back ≫ e.point)).map
          (postcomp q e'.point)).map (precomp s e'.back)).trans
          (Retract.ofIso (whiskerLeftIso e'.back (α_ _ _ _) ≪≫ (α_ _ _ _).symm)))))

variable {k : Type w₀} [Field k] [IsAlgClosed k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

omit [IsAlgClosed k] in
include k in
/-- A retract of a sum of composites is a retract of the composite of the sums. -/
theorem nonempty_retract_of_sum {R c : B} [HasFiniteBiproducts (c ⟶ R)]
    [HasFiniteBiproducts (R ⟶ c)] {J : Type} [Fintype J] {f : J → (c ⟶ R)} {g : J → (R ⟶ c)}
    (s : ∀ j, 𝟙 c ⟶ f j ≫ g j) (r : ∀ j, f j ≫ g j ⟶ 𝟙 c) (h : ∑ j, s j ≫ r j = 𝟙 (𝟙 c)) :
    Nonempty (Retract (𝟙 c) ((⨁ f) ≫ ⨁ g)) := by
  classical
  let i j := biproduct.ι f j ▷ g j ≫ (⨁ f) ◁ biproduct.ι g j
  let p j := biproduct.π f j ▷ (⨁ g) ≫ f j ◁ biproduct.π g j
  have h₁ j : i j ≫ p j = 𝟙 _ := by
    simp only [i, p, Category.assoc]
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, ← comp_whiskerRight_assoc,
      biproduct.ι_π_self, biproduct.ι_π_self]
    simp
  have h₂ j l (hl : l ≠ j) : i j ≫ p l = 0 := by
    simp only [i, p, Category.assoc]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, biproduct.ι_π_ne f hl.symm]
    have := postcomp_additive k c (g j) (b := R)
    rw [show (0 : f j ⟶ f l) ▷ g j = 0 from (postcomp c (g j)).map_zero _ _, zero_comp]
  refine ⟨∑ j, s j ≫ i j, ∑ j, p j ≫ r j, ?_⟩
  rw [← h, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [Category.assoc, reassoc_of% h₁ j]
  · intro l _ hl
    rw [Category.assoc, reassoc_of% h₂ j l hl, zero_comp, comp_zero]
  · simp

omit [IsAlgClosed k] in
include k in
/-- An object covering the summands of a decomposition covers the object. -/
theorem nonempty_pointRetraction_of_summands {R c : B}
    (hR : HasFiniteBiproducts (c ⟶ R)) (hR' : HasFiniteBiproducts (R ⟶ c))
    (D : SimpleSummands c) (h : ∀ j, Nonempty (PointRetraction R (D.obj j))) :
    Nonempty (PointRetraction R c) := by
  let e := fun j => (h j).some
  let t : ∀ j, Retract (D.ρ j ≫ D.ι j) ((D.ρ j ≫ (e j).back) ≫ (e j).point ≫ D.ι j) := fun j =>
    (Retract.ofIso (whiskerLeftIso (D.ρ j) (λ_ (D.ι j)).symm)).trans
      ((((⟨(e j).sec, (e j).ret, (e j).sec_ret⟩ :
          Retract (𝟙 (D.obj j)) ((e j).back ≫ (e j).point)).map
        (postcomp _ (D.ι j))).map (precomp c (D.ρ j))).trans
        (Retract.ofIso (whiskerLeftIso (D.ρ j) (α_ _ _ _) ≪≫ (α_ _ _ _).symm)))
  obtain ⟨r⟩ := nonempty_retract_of_sum (k := k)
    (fun j => D.ptIso.inv ≫ D.bicone.π j ≫ (t j).i) (fun j => (t j).r ≫ D.bicone.ι j ≫ D.ptIso.hom)
    (by
      simp only [Category.assoc, (t _).retract_assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc (D.bicone.π _)]
      rw [← Preadditive.sum_comp, IsBilimit.total D.isBilimit, Category.id_comp,
        Iso.inv_hom_id])
  exact nonempty_pointRetraction_of_retract r

include k in
/-- **A finite semisimple 2-category has an object of which all objects are retracts.** -/
theorem exists_objectGenerator (hB : IsFiniteSemisimpleTwoCategory B k) :
    ∃ R : B, Nonempty (∀ c, PointRetraction R c) := by
  have := hB.finite_equivalenceClasses
  let P : B → {X : B // Simple (𝟙 X)} → Prop := fun R x => Nonempty (PointRetraction R x.1)
  have hequiv : ∀ {a b : B}, Nonempty (Bicategory.Equivalence a b) →
      Nonempty (PointRetraction a b) ∧ Nonempty (PointRetraction b a) := fun ⟨e⟩ =>
    ⟨nonempty_pointRetraction_of_retract (Retract.ofIso e.counit.symm),
      nonempty_pointRetraction_of_retract (Retract.ofIso e.unit)⟩
  let Q : B → Quot (fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) → Prop := fun R => Quot.lift (P R)
    fun x y hxy => propext ⟨fun ⟨r⟩ => nonempty_pointRetraction_trans r (hequiv hxy).1.some,
      fun ⟨r⟩ => nonempty_pointRetraction_trans r (hequiv hxy).2.some⟩
  let _ := Fintype.ofFinite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1))
  have key : ∀ L : List (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)), ∃ R, ∀ q ∈ L, Q R q := by
    intro L
    induction L with
    | nil =>
      obtain ⟨Z, -⟩ := hB.hasFiniteDirectSums.exists_isZero
      exact ⟨Z, by simp⟩
    | cons q L ih =>
      obtain ⟨R, hR⟩ := ih
      obtain ⟨x, rfl⟩ := q.exists_rep
      obtain ⟨S⟩ := hB.hasFiniteDirectSums.nonempty_binaryDirectSum x.1 R
      obtain ⟨rR⟩ := nonempty_pointRetraction_of_retract (Retract.ofIso S.ιπ₂.symm)
      refine ⟨S.pt, fun q' hq' => ?_⟩
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact nonempty_pointRetraction_of_retract (Retract.ofIso S.ιπ₁.symm)
      · obtain ⟨y, rfl⟩ := q'.exists_rep
        exact (hR _ hq').elim fun r => nonempty_pointRetraction_trans rR r
  obtain ⟨R, hR⟩ := key Finset.univ.toList
  refine ⟨R, ⟨fun c => Nonempty.some ?_⟩⟩
  obtain ⟨D⟩ := exists_simpleSummands hB c
  have h₁ := (hB.isFiniteSemisimple c R).1
  have h₂ := (hB.isFiniteSemisimple R c).1
  exact nonempty_pointRetraction_of_summands (k := k) inferInstance inferInstance D fun j =>
    hR (Quot.mk _ ⟨D.obj j, D.simple j⟩) (Finset.mem_toList.2 (Finset.mem_univ _))

end HigherFusion.Reduction

end
