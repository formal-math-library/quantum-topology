import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.Laft.AlgebraModules

/-!
# The parts of degree zero and of one further degree

The cycles of degree zero of a commutative dg algebra act on its part of each degree `m`, naturally
in the algebra.  An algebra with zero differential and elements in degrees `0` and `m ≠ 0` alone is
the split extension of these parts, and one in degree zero alone is its cycles of degree zero.

## Main definitions and results

* `LanglandsSpectral.degreeParts m`: the cycles of degree zero with the part of degree `m`.
* `LanglandsSpectral.zeroPartHom`, `LanglandsSpectral.partsHom`: the natural comparisons, with
  `isHomologyBijective_zeroPartHom` and `isHomologyBijective_partsHom`.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt DerivedGeometry
open CommDGAlgCat (zeroCycles zeroCyclesMap ofZeroCyclesHom ofAlgebra)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- A bijective map is bijective on homology. -/
theorem isHomologyBijective_of_bijective {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (hf : Function.Bijective f.hom.toAlgHom) : IsHomologyBijective f :=
  isHomologyBijective_of_surjective f hf.2 fun _ ha _ => ⟨0, map_zero _, by
    rw [hf.1 (ha.trans (map_zero _).symm), map_zero]⟩

/-- The cycles of degree zero, mapped into the algebra. -/
def zeroPartHom (E : CommDGAlgCat.{u} k) :
    (degreeZeroAlgebras k).obj (CommDGAlgCat.degreeZeroCycles.obj E) ⟶ E :=
  ofZeroCyclesHom (AlgHom.id k (zeroCycles E))

/-- The cycles of degree zero are natural. -/
theorem zeroPartHom_naturality {E E' : CommDGAlgCat.{u} k} (f : E ⟶ E') :
    zeroPartHom E ≫ f =
      (degreeZeroAlgebras k).map (CommDGAlgCat.degreeZeroCycles.map f) ≫ zeroPartHom E' :=
  hom_ext_apply fun _ => rfl

/-- An algebra in degree zero alone is its cycles of degree zero. -/
theorem isHomologyBijective_zeroPartHom (E : CommDGAlgCat.{u} k)
    (hE : ∀ i, i ≠ 0 → ∀ x ∈ E.obj.deg i, x = 0) : IsHomologyBijective (zeroPartHom E) := by
  classical
  refine isHomologyBijective_of_bijective _ ⟨Subtype.val_injective, fun x => ?_⟩
  have hx : (decompose E.obj.deg x 0 : E.obj.carrier) = x := by
    conv_rhs => rw [← sum_support_decompose E.obj.deg x]
    refine Eq.symm (Finset.sum_eq_single 0 (fun i _ hi => hE i hi _ (decompose _ x i).2)
      fun h => ?_)
    rw [DFinsupp.notMem_support_iff.1 h]
    rfl
  have h0 := (decompose E.obj.deg x 0).2
  rw [hx] at h0
  exact ⟨⟨x, h0, hE _ (by norm_num) _ (E.obj.d_mem h0)⟩, rfl⟩

section Module

variable (E : CommDGAlgCat.{u} k) (m : ℤ)

/-- The cycles of degree zero act on the part of degree `m`. -/
instance degreePartModule : Module (zeroCycles E) (E.obj.deg m) where
  smul t x := ⟨t.1 * x.1, by simpa using SetLike.mul_mem_graded t.2.1 x.2⟩
  one_smul _ := Subtype.ext (one_mul _)
  mul_smul _ _ _ := Subtype.ext (mul_assoc _ _ _)
  smul_zero _ := Subtype.ext (mul_zero _)
  smul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_mul _ _ _)
  zero_smul _ := Subtype.ext (zero_mul _)

/-- The action on the other side. -/
instance degreePartModuleOpposite : Module (zeroCycles E)ᵐᵒᵖ (E.obj.deg m) :=
  Module.compHom _ ((RingHom.id (zeroCycles E)).fromOpposite fun x y => mul_comm x y)

/-- The two actions agree. -/
instance degreePartCentral : IsCentralScalar (zeroCycles E) (E.obj.deg m) :=
  ⟨fun _ _ => rfl⟩

/-- The actions are over the ground ring. -/
instance degreePartTower : IsScalarTower k (zeroCycles E) (E.obj.deg m) :=
  ⟨fun c t x => Subtype.ext (smul_mul_assoc c t.1 x.1)⟩

end Module

/-- **The cycles of degree zero with the part of degree `m`**, functorially. -/
def degreeParts (m : ℤ) : CommDGAlgCat.{u} k ⥤ AlgebraModule.{u} k where
  obj E := { algebra := zeroCycles E, module := E.obj.deg m }
  map f :=
    { algebraMap := zeroCyclesMap f
      moduleMap :=
        { toFun := fun x => ⟨f.hom.toAlgHom x.1, f.hom.map_mem x.2⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      moduleMap_smul := fun _ _ => Subtype.ext (map_mul _ _ _) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {E E' : CommDGAlgCat.{u} k} {m : ℤ}

/-- The split extension of the parts, mapped into the algebra. -/
def partsHom (hm : m ≠ 0) (hdeg : ∀ i, i ≠ 0 → i ≠ m → ∀ x ∈ E.obj.deg i, x = 0)
    (hd : ∀ x, E.obj.d x = 0) :
    (AlgebraModule.shifts m).obj ((degreeParts m).obj E) ⟶ E :=
  let φ : TrivSqZeroExt (zeroCycles E) (E.obj.deg m) →ₐ[k] E.obj.carrier :=
    TrivSqZeroExt.lift (zeroCycles E).val (E.obj.deg m).subtype
      (fun x y => hdeg (m + m) (by omega) (by omega) _ (SetLike.mul_mem_graded x.2 y.2))
      (fun _ _ => rfl) (fun t x => (mul_comm_of_mem_zero t.2.1 x.2).symm)
  ObjectProperty.homMk
    { toAlgHom := φ
      map_mem := fun {i z} hz => by
        refine (?_ : (TrivSqZeroExt.fst z).1 + (TrivSqZeroExt.snd z).1 ∈ E.obj.deg i)
        refine add_mem ?_ ?_
        · by_cases hi : i = 0
          · subst hi
            exact (TrivSqZeroExt.fst z).2.1
          · rw [hz.1 hi]
            exact zero_mem _
        · by_cases hi : i = m
          · subst hi
            exact (TrivSqZeroExt.snd z).2
          · rw [hz.2 hi]
            exact zero_mem _
      map_d := fun z => (map_zero φ).trans (hd _).symm }

/-- The comparison on an element. -/
theorem partsHom_apply (hm : m ≠ 0) (hdeg : ∀ i, i ≠ 0 → i ≠ m → ∀ x ∈ E.obj.deg i, x = 0)
    (hd : ∀ x, E.obj.d x = 0) (z : TrivSqZeroExt (zeroCycles E) (E.obj.deg m)) :
    (partsHom hm hdeg hd).hom.toAlgHom z =
      (TrivSqZeroExt.fst z).1 + (TrivSqZeroExt.snd z).1 :=
  rfl

/-- The comparisons are natural. -/
theorem partsHom_naturality (hm : m ≠ 0)
    (hdeg : ∀ i, i ≠ 0 → i ≠ m → ∀ x ∈ E.obj.deg i, x = 0) (hd : ∀ x, E.obj.d x = 0)
    (hdeg' : ∀ i, i ≠ 0 → i ≠ m → ∀ x ∈ E'.obj.deg i, x = 0) (hd' : ∀ x, E'.obj.d x = 0)
    (f : E ⟶ E') :
    partsHom hm hdeg hd ≫ f =
      (AlgebraModule.shifts m).map ((degreeParts m).map f) ≫ partsHom hm hdeg' hd' := by
  refine hom_ext_apply fun z => ?_
  show f.hom.toAlgHom ((TrivSqZeroExt.fst z).1 + (TrivSqZeroExt.snd z).1) = _
  refine Eq.trans ?_ (partsHom_apply hm hdeg' hd' (extensionMap
    ((degreeParts m).map f).algebraMap ((degreeParts m).map f).moduleMap
      ((degreeParts m).map f).moduleMap_smul z)).symm
  refine (map_add f.hom.toAlgHom _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (congrArg Subtype.val
      (fst_extensionMap _ _ ((degreeParts m).map f).moduleMap_smul z)).symm
  · exact (congrArg Subtype.val
      (snd_extensionMap _ _ ((degreeParts m).map f).moduleMap_smul z)).symm

/-- **An algebra with zero differential in two degrees is the extension of its parts.** -/
theorem isHomologyBijective_partsHom (hm : m ≠ 0)
    (hdeg : ∀ i, i ≠ 0 → i ≠ m → ∀ x ∈ E.obj.deg i, x = 0) (hd : ∀ x, E.obj.d x = 0) :
    IsHomologyBijective (partsHom hm hdeg hd) := by
  classical
  refine isHomologyBijective_of_bijective _
    ⟨(injective_iff_map_eq_zero (partsHom hm hdeg hd).hom.toAlgHom).2 fun z hz => ?_, fun y => ?_⟩
  · replace hz : (TrivSqZeroExt.fst z).1 + (TrivSqZeroExt.snd z).1 = 0 := hz
    have h₀ := congrArg (fun a => (decompose E.obj.deg a 0 : E.obj.carrier)) hz
    simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add, decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero,
      decompose_of_mem_same _ (TrivSqZeroExt.fst z).2.1,
      decompose_of_mem_ne _ (TrivSqZeroExt.snd z).2 hm, add_zero] at h₀
    rw [h₀, zero_add] at hz
    exact TrivSqZeroExt.ext (Subtype.ext h₀) (Subtype.ext hz)
  · rw [← sum_support_decompose E.obj.deg y]
    refine (AlgHom.mem_range _).1 (sum_mem fun i _ => (AlgHom.mem_range _).2 ?_)
    have hy := (decompose E.obj.deg y i).2
    by_cases h₀ : i = 0
    · subst h₀
      let t : zeroCycles E := ⟨_, hy, hd _⟩
      exact ⟨(TrivSqZeroExt.inl t : TrivSqZeroExt (zeroCycles E) (E.obj.deg m)),
        (partsHom_apply hm hdeg hd _).trans (add_zero _)⟩
    by_cases h₁ : i = m
    · subst h₁
      let n : E.obj.deg i := ⟨_, hy⟩
      exact ⟨(TrivSqZeroExt.inr n : TrivSqZeroExt (zeroCycles E) (E.obj.deg i)),
        (partsHom_apply hm hdeg hd _).trans (zero_add _)⟩
    · rw [hdeg i h₀ h₁ _ hy]
      exact ⟨0, map_zero _⟩

end LanglandsSpectral

end
