/-
Finite sums of copies of one object of a linear bicategory.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Legs

/-!
# Sums of copies of one object

A finite sum of copies of an object `x` of a linear bicategory is a retract of `x`, along
1-morphisms whose composite is a sum of identities. If the identity of `x` has scalar endomorphisms
only, the copies are counted by the endomorphisms of the identity of the sum.

## Main results

* `HigherFusion.CentreNondegenerate.exists_pointRetraction`: the retraction.
* `HigherFusion.CentreNondegenerate.finrank_end_id`: the number of copies.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory

noncomputable section

namespace HigherFusion.CentreNondegenerate

variable {k : Type z} [Field k] {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {x a : D}
  {A : GradedTwoVect k PUnit.{1}}

/-- Legs of a sum of copies of one object, relabelled. -/
@[implicit_reducible]
def relabelLegs {B : GradedTwoVect k PUnit.{1}} (σ : B.ι ≃ A.ι) (L : Legs (fun _ => x) A a) :
    Legs (fun _ => x) B a where
  leg y := L.leg (σ y)
  proj y := L.proj (σ y)
  unit y := L.unit (σ y)
  orth _ _ h := L.orth _ _ (σ.injective.ne h)
  total := by
    obtain ⟨p, i, h⟩ := L.total
    exact ⟨fun y => p (σ y), fun y => i (σ y), (σ.sum_comp fun y => p y ≫ i y).trans h⟩

variable [LocallyLinear k D]

/-- **The copies in a sum** are counted by the endomorphisms of its identity. -/
theorem finrank_end_id (hs : ∀ η : 𝟙 x ⟶ 𝟙 x, ∃ c : k, η = c • 𝟙 _) (h₀ : 𝟙 (𝟙 x) ≠ 0)
    (L : Legs (fun _ => x) A a) : Module.finrank k (𝟙 a ⟶ 𝟙 a) = Fintype.card A.ι := by
  classical
  have h1 : Module.finrank k (𝟙 x ⟶ 𝟙 x) = 1 :=
    (finrank_eq_one_iff_of_nonzero' _ h₀).2 fun η => (hs η).imp fun _ h => h.symm
  let e (y : A.ι) := (L.unit y).some
  let F : (𝟙 a ⟶ 𝟙 a) →ₗ[k] (A.ι → (𝟙 x ⟶ 𝟙 x)) :=
    { toFun := fun η y => (e y).inv ≫ ((ρ_ (L.leg y)).inv ≫ L.leg y ◁ η ≫ (ρ_ (L.leg y)).hom) ▷
        L.proj y ≫ (e y).hom
      map_add' := fun η θ => funext fun y => by
        simp [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)]
      map_smul' := fun c η => funext fun y => by
        simp [LocallyLinear.whiskerLeft_smul (k := k), LocallyLinear.smul_whiskerRight (k := k)] }
  have hF : Function.Bijective F := by
    refine ⟨fun η θ h => L.eq_of_whiskerLeft fun y => ?_, fun φ => ?_⟩
    · rw [← cancel_epi (ρ_ (L.leg y)).inv, ← cancel_mono (ρ_ (L.leg y)).hom, Category.assoc,
        Category.assoc]
      refine L.eq_of_whiskerRight fun z => ?_
      by_cases hz : y = z
      · subst hz
        rw [← cancel_epi (e y).inv, ← cancel_mono (e y).hom, Category.assoc, Category.assoc]
        exact congrFun h y
      · exact (L.orth y z hz).eq_of_src _ _
    · obtain ⟨p, i, ht⟩ := L.total
      choose c hc using fun y => hs (φ y)
      have hpi (y z : A.ι) (hz : z ≠ y) : L.leg y ◁ (p z ≫ i z) = 0 := by
        rw [whiskerLeft_comp, ((isZero_comp_left k (L.orth y z hz.symm) (L.leg z)).of_iso
          (α_ _ _ _).symm).eq_zero_of_tgt (L.leg y ◁ p z), zero_comp]
      have hy (y : A.ι) : L.leg y ◁ ∑ z, c z • (p z ≫ i z) = c y • 𝟙 _ := by
        rw [← whiskerLeft_id, ← ht, whiskerLeft_finsetSum k, whiskerLeft_finsetSum k,
          Finset.sum_eq_single y (fun z _ hz => by
            rw [LocallyLinear.whiskerLeft_smul, hpi y z hz, smul_zero]) (by simp),
          Finset.sum_eq_single y (fun z _ hz => hpi y z hz) (by simp),
          LocallyLinear.whiskerLeft_smul]
      refine ⟨∑ z, c z • (p z ≫ i z), funext fun y => ?_⟩
      change (e y).inv ≫ ((ρ_ (L.leg y)).inv ≫ L.leg y ◁ _ ≫ (ρ_ (L.leg y)).hom) ▷ L.proj y ≫
        (e y).hom = _
      rw [hy, hc]
      simp [LocallyLinear.smul_whiskerRight (k := k)]
  have := Module.finite_of_finrank_eq_succ h1
  rw [(LinearEquiv.ofBijective F hF).finrank_eq, Module.finrank_pi_fintype]
  simp [h1]

variable (k) in
include k in
/-- **A sum of copies of an object is a retract of it**, along 1-morphisms whose composite is a sum
of identities. -/
theorem exists_pointRetraction [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    (L : Legs (fun _ => x) A a) :
    ∃ (r : PointRetraction x a) (i : A.ι → (𝟙 x ⟶ r.point ≫ r.back))
      (p : A.ι → (r.point ≫ r.back ⟶ 𝟙 x)), ∑ y, p y ≫ i y = 𝟙 _ := by
  classical
  obtain ⟨p, i, h⟩ := L.total
  let f : x ⟶ a := ⨁ L.leg
  let g : a ⟶ x := ⨁ L.proj
  let ι := biproduct.ι L.leg
  let π := biproduct.π L.leg
  let ι' := biproduct.ι L.proj
  let π' := biproduct.π L.proj
  let s : 𝟙 a ⟶ g ≫ f := ∑ y, p y ≫ ι' y ▷ L.leg y ≫ g ◁ ι y
  let r : g ≫ f ⟶ 𝟙 a := ∑ y, g ◁ π y ≫ π' y ▷ L.leg y ≫ i y
  have hz {c d e : D} (u : c ⟶ d) (v v' : d ⟶ e) : u ◁ (0 : v ⟶ v') = 0 :=
    have := precomp_additive k e u
    (precomp e u).map_zero _ _
  have hsr : s ≫ r = 𝟙 _ := by
    rw [← h, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single y (fun z _ hzy => ?_) (by simp)]
    · simp only [Category.assoc, ι, π, ι', π', ← whiskerLeft_comp_assoc, biproduct.ι_π_self,
        whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc, id_whiskerRight]
    · simp only [Category.assoc, ι, π, ← whiskerLeft_comp_assoc, biproduct.ι_π_ne _ hzy.symm, hz,
        zero_comp, comp_zero]
  have h1 (y : A.ι) : f ◁ π' y ≫ π y ▷ L.proj y ≫ ι y ▷ L.proj y ≫ f ◁ ι' y =
      f ◁ (π' y ≫ ι' y) := by
    have h2 : 𝟙 (f ≫ L.proj y) = (π y ≫ ι y) ▷ L.proj y := by
      rw [← id_whiskerRight, ← biproduct.total (f := L.leg), finsetSum_whiskerRight k]
      refine Finset.sum_eq_single y (fun z _ hzy => ?_) (by simp)
      rw [comp_whiskerRight, (L.orth z y hzy).eq_zero_of_tgt (biproduct.π L.leg z ▷ L.proj y),
        zero_comp]
    rw [whiskerLeft_comp, ← comp_whiskerRight_assoc, ← h2, Category.id_comp]
  refine ⟨⟨f, g, s, r, hsr⟩, fun y => (L.unit y).some.inv ≫ ι y ▷ L.proj y ≫ f ◁ ι' y,
    fun y => f ◁ π' y ≫ π y ▷ L.proj y ≫ (L.unit y).some.hom, ?_⟩
  calc _ = ∑ y, f ◁ (π' y ≫ ι' y) := Finset.sum_congr rfl fun y _ => by
        rw [← h1]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = 𝟙 _ := by rw [← whiskerLeft_finsetSum k, biproduct.total, whiskerLeft_id]

end HigherFusion.CentreNondegenerate
