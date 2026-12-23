/-
The unit category of a completed tensor structure.
-/
import Canon.HandleCalculus.CompletedTensor
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Cells
import Canon.Lemmas.HandleCalculus.Dualizable.LinearInverse
import Canon.Lemmas.TensorCat.HomTensor

/-!
# The unit category of a completed tensor structure

* `HandleCalculus.CompletedTensor.CompletedSymMonBicat.exists_smul_unitObj`: the endomorphisms of
  the generator of the unit category are multiples of the identity.
* `HandleCalculus.CompletedTensor.CompletedSymMonBicat.exists_genInverse_unit`: the endomorphisms
  in the unit category have generalised inverses.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped TensorProduct CategoryTheory.Prod Pseudofunctor.StrongTrans

universe u

namespace HandleCalculus.CompletedTensor

variable {k : Type u} [Field k]

namespace CompletedSymMonBicat

variable (V : CompletedSymMonBicat k)

/-- The left unitor is faithful on morphisms. -/
theorem lApp_map_injective (C : TwoVect.{u, u, u + 1} k)
    {x y : Ob (V.monoidal.tensorObj V.monoidal.tensorUnit.unit C)} {f g : x ⟶ y}
    (h : (linFunctor (V.monoidal.tensorUnit.lApp C)).map f =
      (linFunctor (V.monoidal.tensorUnit.lApp C)).map g) : f = g := by
  let η : 𝟙 (V.monoidal.tensorObj V.monoidal.tensorUnit.unit C) ≅
      V.monoidal.tensorUnit.lApp C ≫ V.monoidal.tensorUnit.leftUnitor.inv.app C :=
    { hom := V.monoidal.tensorUnit.leftUnitor.unit.hom.as.app C
      inv := V.monoidal.tensorUnit.leftUnitor.unit.inv.as.app C
      hom_inv_id := congrArg (fun m => m.as.app C) V.monoidal.tensorUnit.leftUnitor.unit.hom_inv_id
      inv_hom_id :=
        congrArg (fun m => m.as.app C) V.monoidal.tensorUnit.leftUnitor.unit.inv_hom_id }
  have hn : ∀ f : x ⟶ y, f ≫ (appIso η y).hom = (appIso η x).hom ≫
      (linFunctor (V.monoidal.tensorUnit.leftUnitor.inv.app C)).map
        ((linFunctor (V.monoidal.tensorUnit.lApp C)).map f) :=
    fun f => η.hom.hom.toNatTrans.naturality f
  exact (cancel_mono (appIso η y).hom).1 (by rw [hn, hn, h])

/-- The endomorphisms of the generator of the unit category are multiples of the identity. -/
theorem exists_smul_unitObj (f : V.unitObj ⟶ V.unitObj) : ∃ c : k, f = c • 𝟙 V.unitObj := by
  by_contra hf
  push Not at hf
  let U := V.monoidal.tensorUnit.unit
  obtain ⟨e, he⟩ := (V.box.isCompletedProduct U U).exists_homEquiv V.unitObj V.unitObj
    V.unitObj V.unitObj
  let l := linFunctor (V.monoidal.tensorUnit.lApp U)
  let p := V.leftPure (C := U) V.unitObj
  let g : V.unitObj ⟶ V.unitObj := p.inv ≫ l.map (V.box.pureHom f (𝟙 V.unitObj)) ≫ p.hom
  have h1 : V.box.pureHom f (𝟙 V.unitObj) = V.box.pureHom (𝟙 V.unitObj) g :=
    V.lApp_map_injective U ((cancel_mono p.hom).1
      (((V.leftPure_natural g).trans (Iso.hom_inv_id_assoc p _)).symm))
  have h2 : f ⊗ₜ[k] 𝟙 V.unitObj = 𝟙 V.unitObj ⊗ₜ[k] g := e.injective (by rw [he, he]; exact h1)
  have h0 : (0 : V.unitObj ⟶ V.unitObj) ≠ 𝟙 V.unitObj := fun h => hf 0 (by
    rw [← Category.comp_id f, ← h, smul_zero, Limits.comp_zero])
  have hmem : f ∉ Submodule.span k {𝟙 V.unitObj} := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact hf c hc.symm
  obtain ⟨φ, hφf, hφ⟩ := Submodule.exists_le_ker_of_notMem hmem
  have hφ1 : φ (𝟙 V.unitObj) = 0 := hφ (Submodule.mem_span_singleton_self _)
  have h3 := congrArg (fun t => TensorProduct.lid k _ (TensorProduct.map φ LinearMap.id t)) h2
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, hφ1,
    zero_smul] at h3
  exact (smul_ne_zero hφf (Ne.symm h0)) h3

/-- The endomorphisms in the unit category have generalised inverses. -/
theorem exists_genInverse_unit {z : Ob V.monoidal.tensorUnit.unit} (g : z ⟶ z) :
    ∃ h : z ⟶ z, g ≫ h ≫ g = g := by
  obtain ⟨n, into, back, hz⟩ := V.unitObj_generates z
  obtain ⟨L, hL⟩ := exists_linearMap_genInverse (Linear.rightComp k V.unitObj g)
  choose c hc using fun (v : V.unitObj ⟶ z) i => V.exists_smul_unitObj (v ≫ into i)
  have key : ∀ v : V.unitObj ⟶ z, v = ∑ i, c v i • back i := fun v => by
    conv_lhs => rw [← Category.comp_id v, ← hz, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp]
  let h : z ⟶ z := ∑ i, into i ≫ L (back i)
  have hv : ∀ v : V.unitObj ⟶ z, v ≫ h = L v := fun v => by
    conv_rhs => rw [key v]
    simp only [h, Preadditive.comp_sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp]
  refine ⟨h, ?_⟩
  rw [← Category.id_comp (g ≫ h ≫ g), ← hz, Preadditive.sum_comp]
  conv_rhs => rw [← Category.id_comp g, ← hz, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, Category.assoc, ← Category.assoc (back i), ← Category.assoc (_ ≫ g), hv]
  exact congrArg (into i ≫ ·) (hL (back i))

end CompletedSymMonBicat

end HandleCalculus.CompletedTensor
