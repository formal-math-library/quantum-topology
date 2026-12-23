import Canon.Lemmas.FusionTheory.BraidedCategory
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Pass
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Realise
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The braided functor of a category with splittings

The realisation of the objects of a braided fusion theory in a category with splittings and a
vacuum is a braided monoidal functor: the F-symbols of the theory are the associators of the
category and its exchanges are the braidings.

## Main definitions

* `LatticeConjectures.Skein.Splittings.Vacuum.realMonoidal`: the monoidal structure of the
  realisation.
* `LatticeConjectures.Skein.Splittings.Vacuum.realBraided`: the realisation is braided.

## Main results

* `LatticeConjectures.Skein.Splittings.realFuse_assoc`,
  `LatticeConjectures.Skein.Splittings.realFuse_exchange`: the regrouping carries the associator
  and the exchange of the theory to the associator and the braiding of the category.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

/-- An identity between weighted sums of numbers holds between weighted sums of vectors. -/
theorem sum_smul_of_sum_mul {R V ι κ : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [Fintype ι] [Fintype κ] {A : ι → R} {D : κ → R} {e : κ → ι}
    (h : ∀ φ : ι → R, ∑ k, A k * φ k = ∑ r, D r * φ (e r)) (φ : ι → V) :
    ∑ k, A k • φ k = ∑ r, D r • φ (e r) := by
  classical
  have hA : ∀ k, A k = ∑ r, if e r = k then D r else 0 := fun k => by
    simpa [Pi.single_apply] using h (Pi.single k 1)
  simp only [hA, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

namespace Splittings

variable (σ : Splittings B θ S) [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [MonoidalLinear ℂ C] in
/-- Two fusions bracketed to the right are the sum of those bracketed to the left with the
F-symbols. -/
theorem associator_fuse (a b c u : M) (r : Σ q, T.V a q u × T.V b c q) :
    (α_ (S a) (S b) (S c)).hom ≫ S a ◁ σ.fuse r.2.2 ≫ σ.fuse r.2.1 =
      ∑ l : Σ p, T.V a b p × T.V p c u,
        T.F a b c u l r • (σ.fuse l.2.1 ▷ S c ≫ σ.fuse l.2.2) := by
  rw [← cancel_epi (α_ (S a) (S b) (S c)).inv, Iso.inv_hom_id_assoc]
  refine σ.hom_ext_tree fun t v ν μ => ?_
  by_cases hv : v = u
  swap
  · exact (σ.hom_eq_zero hv _).trans (σ.hom_eq_zero hv _).symm
  subst hv
  rw [← Category.assoc (σ.split a t v ν) _ ((α_ _ _ _).inv ≫ _), σ.assoc_inv a b c v ⟨t, ν, μ⟩]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc,
    Preadditive.comp_sum, Linear.comp_smul, ← comp_whiskerRight_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  have hl : ∀ l l' : Σ p, T.V a b p × T.V p c v,
      σ.split l'.1 c v l'.2.2 ≫ (σ.split a b l'.1 l'.2.1 ≫ σ.fuse l.2.1) ▷ S c ≫
        σ.fuse l.2.2 = if l' = l then 𝟙 (S v) else 0 := fun ⟨p, i, j⟩ ⟨p', i', j'⟩ => by
    by_cases hp : p' = p
    · subst hp
      by_cases hi : i' = i
      · subst hi
        simp [σ.split_fuse]
      · simp [σ.split_fuse, hi]
    · rw [σ.hom_eq_zero hp (σ.split a b p' i' ≫ σ.fuse i), MonoidalPreadditive.zero_whiskerRight,
        zero_comp, comp_zero, if_neg fun h => hp (congrArg Sigma.fst h)]
  simp only [hl, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [smul_smul, ← Finset.sum_smul, mul_comm (T.F a b c v _ r), T.star_F_mul]
  by_cases ht : t = r.1
  · obtain ⟨q, g, h⟩ := r
    obtain rfl := ht
    by_cases hμ : μ = h
    · simp [σ.split_fuse, hμ]
    · simp [σ.split_fuse, hμ]
  · rw [σ.hom_eq_zero ht (σ.split b c t μ ≫ σ.fuse r.2.2), MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero, if_neg fun h => ht (congrArg Sigma.fst h), zero_smul]

end Splittings

variable [HasFiniteBiproducts C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The realisation is linear. -/
instance realFunctor_linear : (realFunctor T S).Linear ℂ where
  map_smul {X Y} f r := hom_ext_realIncl fun a x => by
    change realIncl S x ≫ realMap S (r • f) = realIncl S x ≫ (r • realMap S f)
    simp [realIncl_realMap, Finset.smul_sum, smul_smul]

variable (T S) in
/-- The realisation of a simple object is the object of its label. -/
@[simps inv]
def realSimpleIso (a : M) : realObj S (simpleObj T a) ≅ S a where
  hom := realProj S (gen T a)
  inv := realIncl S (gen T a)
  hom_inv_id := hom_ext_realIncl fun c x => by
    obtain ⟨⟨⟩, hc⟩ := x
    subst hc
    change realIncl S (gen T c) ≫ _ = realIncl S (gen T c) ≫ _
    rw [← Category.assoc, realIncl_realProj, if_pos rfl, Category.id_comp, Category.comp_id]
  inv_hom_id := (realIncl_realProj S _ _).trans (if_pos rfl)

namespace Splittings

variable (σ : Splittings B θ S)

/-- The regrouping is natural in the first factor. -/
theorem realFuse_natural_left {X Y : T.Obj} (f : X ⟶ Y) (X' : T.Obj) :
    realMap S f ▷ realObj S X' ≫ σ.realFuse Y X' =
      σ.realFuse X X' ≫ realMap S (tensorMap f (𝟙 X')) := by
  refine hom_ext_realIncl₂ fun a b x y => ?_
  rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    realIncl_realMap, realIncl_realFuse_assoc, sum_tensor]
  simp only [Preadditive.sum_comp, Category.assoc, realIncl_realMap]
  have hs : ∀ y', (f a x y' • realIncl S y' ⊗ₘ realIncl S y) ≫ σ.realFuse Y X' =
      ∑ c, ∑ i : T.V a b c, f a x y' • (σ.fuse i ≫ realIncl S (pairCopy y' y i)) := fun y' => by
    rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp,
      ← tensorHom_def, realIncl_realFuse]
    simp only [Finset.smul_sum]
  simp only [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_smul_of_sum_mul (e := fun y' => pairCopy y' y i) (D := f a x) (fun φ => ?_) _,
    Preadditive.comp_sum]
  · simp only [Linear.comp_smul]
  · exact Matrix.mul_apply.symm.trans (tensorMap_id_comp_apply f
      (fun d k (j : (simpleObj T c).carrier d) => φ (j.2 ▸ k)) x y i (gen T c))

/-- The regrouping is natural in the second factor. -/
theorem realFuse_natural_right {X Y : T.Obj} (X' : T.Obj) (f : X ⟶ Y) :
    realObj S X' ◁ realMap S f ≫ σ.realFuse X' Y =
      σ.realFuse X' X ≫ realMap S (tensorMap (𝟙 X') f) := by
  refine hom_ext_realIncl₂ fun a b x y => ?_
  rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    realIncl_realMap, realIncl_realFuse_assoc, tensor_sum]
  simp only [Preadditive.sum_comp, Category.assoc, realIncl_realMap]
  have hs : ∀ y', (realIncl S x ⊗ₘ f b y y' • realIncl S y') ≫ σ.realFuse X' Y =
      ∑ c, ∑ i : T.V a b c, f b y y' • (σ.fuse i ≫ realIncl S (pairCopy x y' i)) := fun y' => by
    rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
      ← tensorHom_def, realIncl_realFuse]
    simp only [Finset.smul_sum]
  simp only [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_smul_of_sum_mul (e := fun y' => pairCopy x y' i) (D := f b y) (fun φ => ?_) _,
    Preadditive.comp_sum]
  · simp only [Linear.comp_smul]
  · exact Matrix.mul_apply.symm.trans (id_tensorMap_comp_apply f
      (fun d k (j : (simpleObj T c).carrier d) => φ (j.2 ▸ k)) x y i (gen T c))

omit [MonoidalLinear ℂ C] in
/-- The regrouping carries the associator of the theory to that of the category. -/
theorem realFuse_assoc (X Y Z : T.Obj) :
    σ.realFuse X Y ▷ realObj S Z ≫ σ.realFuse (tensor X Y) Z ≫
        realMap S (assocIso X Y Z).hom =
      (α_ (realObj S X) (realObj S Y) (realObj S Z)).hom ≫ realObj S X ◁ σ.realFuse Y Z ≫
        σ.realFuse X (tensor Y Z) := by
  refine hom_ext_realIncl₃ fun a b c x y z => ?_
  rw [associator_naturality_assoc, ← MonoidalCategory.id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, ← MonoidalCategory.tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, realIncl_realFuse, realIncl_realFuse]
  simp only [sum_tensor, tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  have hr : ∀ q (h : T.V b c q),
      (realIncl S x ⊗ₘ σ.fuse h ≫ realIncl S (pairCopy y z h)) ≫ σ.realFuse X (tensor Y Z) =
        ∑ u, ∑ g : T.V a q u,
          S a ◁ σ.fuse h ≫ σ.fuse g ≫ realIncl S (pairCopy x (pairCopy y z h) g) := by
    intro q h
    rw [show realIncl S x ⊗ₘ σ.fuse h ≫ realIncl S (pairCopy y z h) =
        (𝟙 (S a) ⊗ₘ σ.fuse h) ≫ (realIncl S x ⊗ₘ realIncl S (pairCopy y z h)) by
      rw [tensorHom_comp_tensorHom, Category.id_comp], MonoidalCategory.id_tensorHom,
      Category.assoc, realIncl_realFuse]
    simp only [Preadditive.comp_sum]
  have hl : ∀ p (i : T.V a b p),
      (σ.fuse i ≫ realIncl S (pairCopy x y i) ⊗ₘ realIncl S z) ≫ σ.realFuse (tensor X Y) Z ≫
          realMap S (assocIso X Y Z).hom =
        ∑ u, ∑ j : T.V p c u, ∑ r : Σ q, T.V a q u × T.V b c q,
          T.F a b c u ⟨p, i, j⟩ r • (σ.fuse i ▷ S c ≫ σ.fuse j ≫
            realIncl S (pairCopy x (pairCopy y z r.2.2) r.2.1)) := by
    intro p i
    rw [show σ.fuse i ≫ realIncl S (pairCopy x y i) ⊗ₘ realIncl S z =
        (σ.fuse i ⊗ₘ 𝟙 (S c)) ≫ (realIncl S (pairCopy x y i) ⊗ₘ realIncl S z) by
      rw [tensorHom_comp_tensorHom, Category.id_comp], MonoidalCategory.tensorHom_id,
      Category.assoc, realIncl_realFuse_assoc]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, realIncl_realMap]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [← Preadditive.comp_sum]
    rw [sum_smul_of_sum_mul (A := (assocIso X Y Z).hom u (pairCopy (pairCopy x y i) z j))
      (D := fun r => T.F a b c u ⟨p, i, j⟩ r)
      (e := fun r => pairCopy x (pairCopy y z r.2.2) r.2.1)
      (fun φ => assocIso_row (x, y, z) ⟨p, i, j⟩ φ) (realIncl S)]
    simp only [Preadditive.comp_sum, Linear.comp_smul]
  simp only [hl, hr, Preadditive.comp_sum]
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, q]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have key : ∀ r : Σ q, T.V a q u × T.V b c q,
      (α_ (S a) (S b) (S c)).hom ≫ S a ◁ σ.fuse r.2.2 ≫ σ.fuse r.2.1 ≫
          realIncl S (pairCopy x (pairCopy y z r.2.2) r.2.1) =
        ∑ l : Σ p, T.V a b p × T.V p c u, T.F a b c u l r •
          (σ.fuse l.2.1 ▷ S c ≫ σ.fuse l.2.2 ≫
            realIncl S (pairCopy x (pairCopy y z r.2.2) r.2.1)) := fun r => by
    rw [← Category.assoc (S a ◁ _), ← Category.assoc (α_ _ _ _).hom, σ.associator_fuse a b c u r]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
  calc _ = ∑ l : Σ p, T.V a b p × T.V p c u, ∑ r : Σ q, T.V a q u × T.V b c q,
        T.F a b c u l r • (σ.fuse l.2.1 ▷ S c ≫ σ.fuse l.2.2 ≫
          realIncl S (pairCopy x (pairCopy y z r.2.2) r.2.1)) := by
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    _ = ∑ r : Σ q, T.V a q u × T.V b c q, (α_ (S a) (S b) (S c)).hom ≫
          S a ◁ σ.fuse r.2.2 ≫ σ.fuse r.2.1 ≫
            realIncl S (pairCopy x (pairCopy y z r.2.2) r.2.1) := by
        rw [Finset.sum_comm]
        simp only [key]
    _ = _ := by
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm

omit [MonoidalLinear ℂ C] in
/-- The regrouping carries the exchange of the theory to the braiding of the category. -/
theorem realFuse_exchange (X Y : T.Obj) :
    σ.realFuse X Y ≫ realMap S (exchange B.R X Y) =
      (β_ (realObj S X) (realObj S Y)).hom ≫ σ.realFuse Y X := by
  refine hom_ext_realIncl₂ fun a b x y => ?_
  rw [BraidedCategory.braiding_naturality_assoc, realIncl_realFuse, realIncl_realFuse_assoc]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, realIncl_realMap]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hb : ∀ φ : T.V b a c, (β_ (S a) (S b)).hom ≫ σ.fuse φ =
      ∑ i, B.R a b c i φ • σ.fuse i := fun φ => σ.crossing_fuse true a b c φ
  simp only [← Category.assoc, hb, Preadditive.sum_comp, Linear.smul_comp]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Preadditive.comp_sum, sum_smul_of_sum_mul (A := exchange B.R X Y c (pairCopy x y i))
    (D := fun φ => B.R a b c i φ) (e := fun φ => pairCopy y x φ)
    (fun φ => exchange_row B.R x y i φ) (realIncl S)]
  simp only [Preadditive.comp_sum, Linear.comp_smul]

namespace Vacuum

variable {σ} (ν : Vacuum σ)

/-- The vacuum of the category is the realisation of the unit object. -/
def realUnitIso : 𝟙_ C ≅ realObj S (simpleObj T T.one) :=
  ν.iso.symm ≪≫ (realSimpleIso T S T.one).symm

omit [MonoidalLinear ℂ C] in
/-- The regrouping carries the left unitor of the theory to that of the category. -/
theorem realFuse_leftUnitor (X : T.Obj) :
    (λ_ (realObj S X)).hom = ν.realUnitIso.hom ▷ realObj S X ≫
      σ.realFuse (simpleObj T T.one) X ≫ realMap S (isoOfEquiv (leftUnitEquiv X)).hom := by
  rw [← cancel_epi (λ_ (realObj S X)).inv]
  refine hom_ext_realIncl fun a x => ?_
  rw [Iso.inv_hom_id, Category.comp_id]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, realUnitIso, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, realSimpleIso_inv, comp_whiskerRight_assoc,
    ← tensorHom_def_assoc, realIncl_realFuse_assoc, Fintype.sum_eq_single a,
    Fintype.sum_eq_single (T.unitR a)]
  · rw [ν.fuse_unitR, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, realIncl_realMap,
      Fintype.sum_eq_single x, isoOfEquiv_hom_apply]
    · exact ((congrArg (· • realIncl S x)
        (if_pos ((leftUnitEquiv X a).apply_symm_apply x))).trans (one_smul ℂ _)).symm
    intro k hk
    rw [isoOfEquiv_hom_apply]
    exact (congrArg (· • realIncl S k) (if_neg fun h =>
      hk (h.symm.trans ((leftUnitEquiv X a).apply_symm_apply x)))).trans (zero_smul ℂ _)
  · exact fun i hi => absurd (T.unitR_unique a i) hi
  · intro c hc
    exact Finset.sum_eq_zero fun i _ => absurd (T.vacuum_left a c i).symm hc

omit [MonoidalLinear ℂ C] in
/-- The regrouping carries the right unitor of the theory to that of the category. -/
theorem realFuse_rightUnitor (X : T.Obj) :
    (ρ_ (realObj S X)).hom = realObj S X ◁ ν.realUnitIso.hom ≫
      σ.realFuse X (simpleObj T T.one) ≫ realMap S (isoOfEquiv (rightUnitEquiv X)).hom := by
  rw [← cancel_epi (ρ_ (realObj S X)).inv]
  refine hom_ext_realIncl fun a x => ?_
  rw [Iso.inv_hom_id, Category.comp_id]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, realUnitIso, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, realSimpleIso_inv, MonoidalCategory.whiskerLeft_comp_assoc,
    ← tensorHom_def'_assoc, realIncl_realFuse_assoc, Fintype.sum_eq_single a,
    Fintype.sum_eq_single (T.unitL a)]
  · rw [ν.fuse_unitL, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc,
      realIncl_realMap, Fintype.sum_eq_single x, isoOfEquiv_hom_apply]
    · exact ((congrArg (· • realIncl S x)
        (if_pos ((rightUnitEquiv X a).apply_symm_apply x))).trans (one_smul ℂ _)).symm
    intro k hk
    rw [isoOfEquiv_hom_apply]
    exact (congrArg (· • realIncl S k) (if_neg fun h =>
      hk (h.symm.trans ((rightUnitEquiv X a).apply_symm_apply x)))).trans (zero_smul ℂ _)
  · exact fun i hi => absurd (T.unitL_unique a i) hi
  · intro c hc
    exact Finset.sum_eq_zero fun i _ => absurd (T.vacuum_right a c i).symm hc

/-- The monoidal structure of the realisation. -/
@[instance_reducible]
def realMonoidal : (realFunctor T S).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ν.realUnitIso
      μIso := σ.realTensorIso
      μIso_hom_natural_left := fun f X' => σ.realFuse_natural_left f X'
      μIso_hom_natural_right := fun X' f => σ.realFuse_natural_right X' f
      associativity := σ.realFuse_assoc
      left_unitality := ν.realFuse_leftUnitor
      right_unitality := ν.realFuse_rightUnitor }

/-- The realisation is braided. -/
@[instance_reducible]
def realBraided : @Functor.Braided T.Obj _ _ B.braidedCategory C _ _ _ (realFunctor T S) :=
  letI := B.braidedCategory
  letI := ν.realMonoidal
  { braided := fun X Y => σ.realFuse_exchange X Y }

end Vacuum

end Splittings

end LatticeConjectures.Skein
