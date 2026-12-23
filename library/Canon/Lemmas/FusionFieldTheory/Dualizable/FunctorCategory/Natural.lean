/-
Natural transformations of linear functors out of a finite semisimple category.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Dual.CenterCoendConstruction
import Canon.Lemmas.TensorCat.Dual.SemisimpleGenerator

/-!
# Natural transformations from a separable generator

In a finite semisimple category over a perfect field some object has a separable algebra of
endomorphisms and generates.  A morphism between the values of two linear functors at it is
averaged over the separability element to one commuting with these endomorphisms, and so gives a
natural transformation; this is the identity on natural transformations.  Hence a natural
transformation is determined by its component at the generator and, when the morphisms of the
target are von Neumann regular, is regular itself.

## Main definitions and results

* `FusionFieldTheory.Dualizable.SeparableGenerator`: such an object with chosen presentations.
* `FusionFieldTheory.Dualizable.SeparableGenerator.extend`: the natural transformation.
* `FusionFieldTheory.Dualizable.SeparableGenerator.exists_regular`: regularity.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace FusionFieldTheory.Dualizable

universe w v u v' u'

/-- An object through which every identity is a sum of composites, with a separability element of
its algebra of endomorphisms. -/
structure SeparableGenerator (k : Type w) [Field k] (M : Type u) [Category.{v} M] [Preadditive M]
    [Linear k M] where
  /-- The generator. -/
  gen : M
  /-- The number of composites for an object. -/
  len : M → ℕ
  /-- The morphisms to the generator. -/
  toGen : ∀ Z, Fin (len Z) → (Z ⟶ gen)
  /-- The morphisms from the generator. -/
  ofGen : ∀ Z, Fin (len Z) → (gen ⟶ Z)
  sum_toGen_ofGen : ∀ Z, ∑ t, toGen Z t ≫ ofGen Z t = 𝟙 Z
  /-- The length of the separability element. -/
  rank : ℕ
  /-- The first factors. -/
  fst : Fin rank → (gen ⟶ gen)
  /-- The second factors. -/
  snd : Fin rank → (gen ⟶ gen)
  sum_snd_fst : ∑ i, snd i ≫ fst i = 𝟙 gen
  central : ∀ w : gen ⟶ gen,
    ∑ i, (End.of (fst i ≫ w)) ⊗ₜ[k] End.of (snd i) =
      ∑ i, (End.of (fst i)) ⊗ₜ[k] End.of (w ≫ snd i)

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]

variable (k M) in
/-- A finite semisimple category over a perfect field has a separable generator. -/
theorem nonempty_separableGenerator [PerfectField k] [TensorCat.IsFiniteAbelian k M]
    [TensorCat.IsSemisimple M] : Nonempty (SeparableGenerator k M) := by
  obtain ⟨g, hg, e, hc, hm⟩ := TensorCat.IsFiniteAbelian.exists_separable_generator k M
  obtain ⟨r, x, y, rfl⟩ := TensorCat.GeneratorCoend.exists_fin_sum_tmul e
  choose n a b hab using hg
  refine ⟨⟨g, n, a, b, hab, r, x, y, ?_, fun w => ?_⟩⟩
  · rw [map_sum] at hm
    simp only [LinearMap.mul'_apply] at hm
    exact hm
  · have h := hc (End.of w)
    rw [Finset.mul_sum, Finset.sum_mul] at h
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h
    exact h

namespace SeparableGenerator

variable (P : SeparableGenerator k M) {N : Type u'} [Category.{v'} N] [Preadditive N] [Linear k N]
  {F F' G G' : M ⥤ N}

omit [Linear k N] in
/-- Transformations are determined by their components at the generator. -/
theorem app_eq_sum (η : F ⟶ G) [F.Additive] (Z : M) :
    η.app Z = ∑ t, F.map (P.toGen Z t) ≫ η.app P.gen ≫ G.map (P.ofGen Z t) := by
  rw [← Category.id_comp (η.app Z), ← F.map_id Z, ← P.sum_toGen_ofGen Z, F.map_sum,
    Preadditive.sum_comp]
  simp only [Functor.map_comp, Category.assoc, η.naturality]

/-- A morphism of values at the generator averaged over the separability element. -/
def average (h : F.obj P.gen ⟶ G.obj P.gen) : F.obj P.gen ⟶ G.obj P.gen :=
  ∑ i, F.map (P.snd i) ≫ h ≫ G.map (P.fst i)

/-- The average commutes with the endomorphisms of the generator. -/
theorem map_comp_average [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    (h : F.obj P.gen ⟶ G.obj P.gen) (w : P.gen ⟶ P.gen) :
    F.map w ≫ P.average h = P.average h ≫ G.map w := by
  let φ : End P.gen →ₗ[k] End P.gen →ₗ[k] (F.obj P.gen ⟶ G.obj P.gen) :=
    LinearMap.mk₂ k (fun a b => F.map b ≫ h ≫ G.map a)
      (fun a a' b => by rw [G.map_add, Preadditive.comp_add, Preadditive.comp_add])
      (fun c a b => by rw [G.map_smul, Linear.comp_smul, Linear.comp_smul])
      (fun a b b' => by rw [F.map_add, Preadditive.add_comp])
      (fun c a b => by rw [F.map_smul, Linear.smul_comp])
  have key : ∑ i, F.map (P.snd i) ≫ h ≫ G.map (P.fst i ≫ w) =
      ∑ i, F.map (w ≫ P.snd i) ≫ h ≫ G.map (P.fst i) := by
    simpa only [map_sum, TensorProduct.lift.tmul, φ, LinearMap.mk₂_apply] using
      congrArg (TensorProduct.lift φ) (P.central w)
  simp only [average, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, ← G.map_comp,
    ← F.map_comp_assoc, key]

variable [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]

/-- The natural transformation given by a morphism of values at the generator. -/
def extend (h : F.obj P.gen ⟶ G.obj P.gen) : F ⟶ G where
  app Z := ∑ t, F.map (P.toGen Z t) ≫ P.average h ≫ G.map (P.ofGen Z t)
  naturality Z W f := by
    have hZ : ∀ t, f ≫ P.toGen W t = ∑ s, P.toGen Z s ≫ P.ofGen Z s ≫ f ≫ P.toGen W t :=
      fun t => by
        simp only [← Category.assoc, ← Preadditive.sum_comp, P.sum_toGen_ofGen, Category.id_comp]
    have hW : ∀ s, P.ofGen Z s ≫ f = ∑ t, (P.ofGen Z s ≫ f ≫ P.toGen W t) ≫ P.ofGen W t :=
      fun s => by
        simp only [Category.assoc, ← Preadditive.comp_sum, P.sum_toGen_ofGen, Category.comp_id]
    calc F.map f ≫ ∑ t, F.map (P.toGen W t) ≫ P.average h ≫ G.map (P.ofGen W t)
        = ∑ t, ∑ s, F.map (P.toGen Z s) ≫
            (F.map (P.ofGen Z s ≫ f ≫ P.toGen W t) ≫ P.average h) ≫ G.map (P.ofGen W t) := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          conv_lhs => rw [← F.map_comp_assoc, hZ, F.map_sum, Preadditive.sum_comp]
          simp only [Functor.map_comp, Category.assoc]
      _ = ∑ s, ∑ t, F.map (P.toGen Z s) ≫ P.average h ≫
            G.map ((P.ofGen Z s ≫ f ≫ P.toGen W t) ≫ P.ofGen W t) := by
          rw [Finset.sum_comm]
          simp only [P.map_comp_average, G.map_comp, Category.assoc]
      _ = _ := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← G.map_sum, ← hW]
          simp only [G.map_comp, Category.assoc]

/-- The value of the extended transformation. -/
theorem extend_app (h : F.obj P.gen ⟶ G.obj P.gen) (Z : M) :
    (P.extend h).app Z = ∑ t, F.map (P.toGen Z t) ≫
      (∑ i, F.map (P.snd i) ≫ h ≫ G.map (P.fst i)) ≫ G.map (P.ofGen Z t) :=
  rfl

/-- Extending the component of a transformation gives it back. -/
theorem extend_app_gen (η : F ⟶ G) : P.extend (η.app P.gen) = η := by
  have hη : P.average (η.app P.gen) = η.app P.gen := by
    simp only [average, NatTrans.naturality_assoc, ← Preadditive.comp_sum, ← G.map_comp,
      ← G.map_sum, P.sum_snd_fst, G.map_id, Category.comp_id]
  ext Z
  rw [P.app_eq_sum η Z]
  change ∑ t, F.map (P.toGen Z t) ≫ P.average (η.app P.gen) ≫ G.map (P.ofGen Z t) = _
  rw [hη]

/-- Extension commutes with transformations on both sides. -/
theorem extend_comp [F'.Additive] [F'.Linear k] [G'.Additive] [G'.Linear k] (a : F' ⟶ F)
    (h : F.obj P.gen ⟶ G.obj P.gen) (b : G ⟶ G') :
    P.extend (a.app P.gen ≫ h ≫ b.app P.gen) = a ≫ P.extend h ≫ b := by
  ext Z
  simp only [NatTrans.comp_app, extend_app, Preadditive.comp_sum, Preadditive.sum_comp,
    Category.assoc, NatTrans.naturality_assoc, NatTrans.naturality]

/-- Extension is additive. -/
theorem extend_sum {ι : Type*} (s : Finset ι) (h : ι → (F.obj P.gen ⟶ G.obj P.gen)) (Z : M) :
    (P.extend (∑ j ∈ s, h j)).app Z = ∑ j ∈ s, (P.extend (h j)).app Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extend_app]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    simp only [extend_app, Preadditive.add_comp, Preadditive.comp_add, Finset.sum_add_distrib]

include P in
/-- A natural transformation is regular when the morphisms of the target are. -/
theorem exists_regular (hreg : ∀ {X Y : N} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (η : F ⟶ G) : ∃ θ : G ⟶ F, η ≫ θ ≫ η = η := by
  obtain ⟨g, hg⟩ := hreg (η.app P.gen)
  exact ⟨P.extend g, by rw [← P.extend_comp η g η, hg, P.extend_app_gen]⟩

/-- Transformations with equal components at the generator are equal. -/
theorem eq_of_app_gen {η θ : F ⟶ G} (h : η.app P.gen = θ.app P.gen) : η = θ := by
  rw [← P.extend_app_gen η, h, P.extend_app_gen]

end SeparableGenerator

end FusionFieldTheory.Dualizable
