import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Functor
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VertexFamily

/-!
# Kernels of vertex families in a category with splittings

The realisation carries the kernel of a family at a vertex to the coefficients of the splittings,
or fusions, that are left when the family is read in junctions of the bundles on the three edges.

## Main results

* `LatticeConjectures.Skein.Splittings.realMap_kernel_split`: at a splitting vertex.
* `LatticeConjectures.Skein.Splittings.realMap_kernel_fuse`: at a fusion vertex.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [HasFiniteBiproducts C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- A realised morphism between two copies of a label is its entry. -/
theorem realIncl_realMap_realProj {X Y : T.Obj} (f : X ⟶ Y) {a : M} (x : X.carrier a)
    (y : Y.carrier a) :
    realIncl S x ≫ realMap S f ≫ realProj S y = f a x y • 𝟙 (S a) := by
  rw [realIncl_realMap_assoc, Preadditive.sum_comp, Fintype.sum_eq_single y]
  · rw [Linear.smul_comp, realIncl_realProj, if_pos rfl]
  · exact fun z hz => by rw [Linear.smul_comp, realIncl_realProj, if_neg hz, smul_zero]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- A summand is realised as its copy. -/
theorem realIncl_realMap_component {X : T.Obj} {a : M} (x : X.carrier a) :
    realIncl S (gen T a) ≫ realMap S (component x) = realIncl S x := by
  rw [realIncl_realMap, Fintype.sum_eq_single x]
  · rw [component, ofRow_apply, basisRow, if_pos rfl, one_smul]
  · intro y hy
    rw [component, ofRow_apply, basisRow, if_neg hy, zero_smul]

namespace Splittings

variable (σ : Splittings B θ S)

omit [MonoidalLinear ℂ C] in
/-- A break-up read in two copies is the splitting of their labels. -/
theorem realIncl_realSplit_realProj {X Y : T.Obj} {c a b : M} (k : (tensor X Y).carrier c)
    (x : X.carrier a) (y : Y.carrier b) :
    realIncl S k ≫ σ.realSplit X Y ≫ (realProj S x ⊗ₘ realProj S y) =
      ∑ i : T.V a b c, if k = pairCopy x y i then σ.split a b c i else 0 := by
  obtain ⟨⟨a', b'⟩, ⟨x', y'⟩, i'⟩ := k
  change realIncl S (pairCopy x' y' i') ≫ _ = _
  rw [σ.realIncl_realSplit_assoc, tensorHom_comp_tensorHom]
  change _ = ∑ i, if pairCopy x' y' i' = pairCopy x y i then σ.split a b c i else 0
  by_cases ha : a' = a
  swap
  · rw [realIncl_realProj_of_ne S ha, tensorHom_def, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero, Finset.sum_eq_zero]
    exact fun i _ => if_neg fun h => ha (congrArg (fun k => k.1.1) h)
  subst ha
  by_cases hb : b' = b
  swap
  · rw [realIncl_realProj_of_ne S hb, tensorHom_def, MonoidalPreadditive.whiskerLeft_zero,
      comp_zero, comp_zero, Finset.sum_eq_zero]
    exact fun i _ => if_neg fun h => hb (congrArg (fun k => k.1.2) h)
  subst hb
  have hk : ∀ i, pairCopy x' y' i' = pairCopy x y i ↔ (x' = x ∧ y' = y ∧ i' = i) := fun i => by
    refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]⟩
    obtain ⟨h12, h3⟩ := Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    exact ⟨(Prod.ext_iff.1 h12).1, (Prod.ext_iff.1 h12).2, h3⟩
  simp only [hk, realIncl_realProj]
  by_cases hx : x' = x <;> by_cases hy : y' = y <;>
    simp [hx, hy, tensorHom_def, Finset.sum_ite_eq]

omit [MonoidalLinear ℂ C] in
/-- The coefficients of the splittings left at a splitting vertex, read in junctions of the
bundles of its edges, are the kernel of the family. -/
theorem realMap_kernel_split {Zr Z₁ Z₂ : T.Obj} (ν : SplitFamily Zr Z₁ Z₂) {a b c a' b' u : M}
    (ψ : T.V a b c) (jr : (Zr ⊗ simpleObj T c).carrier u)
    (j₁ : (Z₁ ⊗ simpleObj T a).carrier a') (j₂ : (Z₂ ⊗ simpleObj T b).carrier b') :
    realIncl S jr ≫ realMap S (Zr ◁ splitting ψ ≫ ν.app (simpleObj T a) (simpleObj T b)) ≫
        σ.realSplit (Z₁ ⊗ simpleObj T a) (Z₂ ⊗ simpleObj T b) ≫
          (realProj S j₁ ⊗ₘ realProj S j₂) =
      ∑ i : T.V a' b' u,
        ν.kernel a b c ψ u jr (pairCopy j₁ j₂ i) • σ.split a' b' u i := by
  rw [realIncl_realMap_assoc]
  simp only [Preadditive.sum_comp, Linear.smul_comp, realIncl_realSplit_realProj, Finset.smul_sum,
    smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rfl

omit [MonoidalLinear ℂ C] in
/-- The coefficients of the fusions left at a fusion vertex, read in junctions of the bundles of
its edges, are the kernel of the family. -/
theorem realMap_kernel_fuse {Zr Z₁ Z₂ : T.Obj} (ν : FuseFamily Zr Z₁ Z₂) {a b c a' b' u : M}
    (ψ : T.V a b c) (jr : (Zr ⊗ simpleObj T c).carrier u)
    (j₁ : (Z₁ ⊗ simpleObj T a).carrier a') (j₂ : (Z₂ ⊗ simpleObj T b).carrier b') :
    (realIncl S j₁ ⊗ₘ realIncl S j₂) ≫
        σ.realFuse (Z₁ ⊗ simpleObj T a) (Z₂ ⊗ simpleObj T b) ≫
          realMap S (ν.app (simpleObj T a) (simpleObj T b) ≫
            Zr ◁ adjointHom (splitting ψ)) ≫ realProj S jr =
      ∑ i : T.V a' b' u,
        ν.kernel a b c ψ u jr (pairCopy j₁ j₂ i) • σ.fuse i := by
  rw [realIncl_realFuse_assoc]
  simp only [Preadditive.sum_comp, Category.assoc]
  rw [Fintype.sum_eq_single u]
  · refine Finset.sum_congr rfl fun i _ => ?_
    erw [realIncl_realMap_realProj, Linear.comp_smul, Category.comp_id]
    rfl
  · intro c' hc
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [σ.hom_eq_zero hc (realIncl S _ ≫ realMap S _ ≫ realProj S jr), comp_zero]

end Splittings

end LatticeConjectures.Skein
