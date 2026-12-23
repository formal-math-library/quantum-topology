import Canon.Lemmas.DerivedGeometry.DGModule.ColourMaps
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.PairTensorSupport

/-!
# Scalars and products of cycles in the homotopy category of modules

A cycle of degree zero of a semifree algebra multiplies every semifree module, compatibly with
chain maps and with tensor products.  Homogeneous elements of two modules have a product in their
tensor product, linear in each of them.

## Main definitions and results

* `LanglandsTheory.RankOne.CyclicPicard.scalar M a`: multiplication in the homotopy category.
* `LanglandsTheory.RankOne.CyclicPicard.pairValue x y`: the product of two elements.
* `LanglandsTheory.RankOne.CyclicPicard.scalar_tensor`: scalars of a tensor product.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators DerivedGeometry

noncomputable section

namespace LanglandsTheory.RankOne.CyclicPicard

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Multiplication by a cycle of degree zero, as a map of dg modules. -/
def scalarMap (M : DGModule R.1.obj) (a : CommDGAlgCat.zeroCycles R.1) : M ⟶ M where
  toLinearMap :=
    { toFun := fun x => a.1 • x
      map_add' := smul_add _
      map_smul' := fun b x => DGModule.smul_comm_of_mem_zero M a.2.1 b x }
  map_mem {n x} hx := by simpa using M.smul_mem a.2.1 hx
  map_d x := by
    show a.1 • M.d x = M.d (a.1 • x)
    rw [M.d_smul x a.2.1, show R.1.obj.d a.1 = 0 from a.2.2]
    simp

theorem scalarMap_apply (M : DGModule R.1.obj) (a : CommDGAlgCat.zeroCycles R.1) (x : M.carrier) :
    (scalarMap M a).toLinearMap x = a.1 • x :=
  rfl

section Products

variable {M N : SemifreeModule R.1.obj}

/-- Two homogeneous elements as a tuple. -/
def pairElems (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    ∀ c : Fin 2, ((pairTuple M N).obj c).toDGModule.Homog :=
  Fin.cases x (Fin.cases y fun c => c.elim0)

/-- The product of two homogeneous elements in the tensor product. -/
def pairValue (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    (pairTensor M N).toDGModule.carrier :=
  (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).toFun (pairElems x y)

theorem slot_pairElems_zero (x z : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    DGModule.slot (pairElems x y) (0 : Fin 2) z = pairElems z y := by
  funext c
  refine Fin.cases ?_ (fun i => ?_) c
  · exact Function.update_self ..
  · exact Function.update_of_ne (Fin.succ_ne_zero i) ..

theorem slot_pairElems_one (x : M.toDGModule.Homog) (y z : N.toDGModule.Homog) :
    DGModule.slot (pairElems x y) (1 : Fin 2) z = pairElems x z := by
  funext c
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) c
  · exact Function.update_of_ne (by decide) ..
  · exact Function.update_self ..

theorem pairValue_mem (x : M.toDGModule.Homog) (y : N.toDGModule.Homog) :
    pairValue x y ∈ (pairTensor M N).toDGModule.deg (x.degree + y.degree) := by
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).mem' (pairElems x y)
  rwa [Fin.sum_univ_two] at h

theorem pairValue_add_left {n : ℤ} (x x' : M.toDGModule.carrier) (hx : x ∈ M.toDGModule.deg n)
    (hx' : x' ∈ M.toDGModule.deg n) (y : N.toDGModule.Homog) :
    pairValue ⟨n, x + x', add_mem hx hx'⟩ y = pairValue ⟨n, x, hx⟩ y + pairValue ⟨n, x', hx'⟩ y :=
        by
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_add'
    (Finset.mem_univ (0 : Fin 2)) (pairElems ⟨n, x, hx⟩ y) x x' hx hx'
  exact (congrArg _ (slot_pairElems_zero _ _ _).symm).trans (h.trans
    (congrArg₂ (· + ·) (congrArg _ (slot_pairElems_zero _ _ _))
      (congrArg _ (slot_pairElems_zero _ _ _))))

theorem pairValue_add_right {n : ℤ} (x : M.toDGModule.Homog) (y y' : N.toDGModule.carrier)
    (hy : y ∈ N.toDGModule.deg n) (hy' : y' ∈ N.toDGModule.deg n) :
    pairValue x ⟨n, y + y', add_mem hy hy'⟩ = pairValue x ⟨n, y, hy⟩ + pairValue x ⟨n, y', hy'⟩ :=
        by
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_add'
    (Finset.mem_univ (1 : Fin 2)) (pairElems x ⟨n, y, hy⟩) y y' hy hy'
  exact (congrArg _ (slot_pairElems_one _ _ _).symm).trans (h.trans
    (congrArg₂ (· + ·) (congrArg _ (slot_pairElems_one _ _ _))
      (congrArg _ (slot_pairElems_one _ _ _))))

/-- A scalar of degree zero comes out of the first factor. -/
theorem pairValue_smul_left {a : R.1.obj.carrier} (ha : a ∈ R.1.obj.deg 0)
    (x x' : M.toDGModule.Homog) (hd : x'.degree = x.degree) (hv : x'.val = a • x.val)
    (y : N.toDGModule.Homog) : pairValue x' y = a • pairValue x y := by
  obtain rfl : x' = x.smul a ha := DGModule.Homog.ext (by simp [hd]) hv
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_smul'
    (Finset.mem_univ (0 : Fin 2)) (pairElems x y) a ha
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  refine Eq.trans ?_ (h.trans rfl)
  exact congrArg _ (slot_pairElems_zero _ _ _).symm

/-- A scalar of degree zero comes out of the second factor. -/
theorem pairValue_smul_right {a : R.1.obj.carrier} (ha : a ∈ R.1.obj.deg 0)
    (x : M.toDGModule.Homog) (y y' : N.toDGModule.Homog) (hd : y'.degree = y.degree)
    (hv : y'.val = a • y.val) : pairValue x y' = a • pairValue x y := by
  obtain rfl : y' = y.smul a ha := DGModule.Homog.ext (by simp [hd]) hv
  have h := (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_smul'
    (Finset.mem_univ (1 : Fin 2)) (pairElems x y) a ha
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  refine Eq.trans ?_ (h.trans rfl)
  exact congrArg _ (slot_pairElems_one _ _ _).symm

/-- The products of generators are the generators. -/
theorem pairValue_gen (i : M.basis) (l : N.basis) :
    pairValue (M.gen i) (N.gen l) = ((pairTensor M N).gen (pairGen i l)).val := by
  refine Eq.trans (congrArg
    (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).toFun ?_)
    (semifreeTensorMap_genTuple _ _ _ (pairGen i l))
  funext c
  refine (Eq.trans ?_ (genTuple_of_mem (M := (pairTuple M N).obj) (pairGen i l)
    (Finset.mem_univ c)).symm)
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => j.elim0) j) c <;> rfl

/-- The differential of a product of two cycles of degree zero. -/
theorem pairValue_mem_cycles {x : M.toDGModule.carrier} {y : N.toDGModule.carrier}
    (hx : x ∈ M.toDGModule.cycles 0) (hy : y ∈ N.toDGModule.cycles 0) :
    pairValue ⟨0, x, hx.1⟩ ⟨0, y, hy.1⟩ ∈ (pairTensor M N).toDGModule.cycles 0 := by
  refine ⟨pairValue_mem ⟨0, x, hx.1⟩ ⟨0, y, hy.1⟩, ?_⟩
  refine ((semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).d_apply' _).trans
    (Finset.sum_eq_zero fun c hc => ?_)
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  refine DerivedGeometry.MultilinearMap.toFun_eq_zero (k := k) (semifreeTensorMap (𝟙 R.1.obj)
      (pairTuple M N).obj Finset.univ) hc _ ?_
  refine (congrArg (fun z : ((pairTuple M N).obj c).toDGModule.Homog => z.val)
      (Function.update_self (β := fun d => ((pairTuple M N).obj d).toDGModule.Homog) c _ _)).trans
          ?_
  revert hc
  refine Fin.cases (fun _ => hx.2) (fun j => Fin.cases (fun _ => hy.2) (fun j => j.elim0) j) c

end Products

variable [Algebra ℚ k]

/-- Multiplication by a cycle of degree zero, in the homotopy category. -/
def scalar (M : SemifreeModule R.1.obj) (a : CommDGAlgCat.zeroCycles R.1) :
    moduleColour R M ⟶ moduleColour R M :=
  chainColourHom (scalarMap M.toDGModule a)

theorem scalar_one (M : SemifreeModule R.1.obj) : scalar M 1 = 𝟙 (moduleColour R M) := by
  rw [scalar, show scalarMap M.toDGModule (1 : CommDGAlgCat.zeroCycles R.1) = 𝟙 _ from
    DGModule.hom_ext fun x => one_smul _ x, chainColourHom_id]

theorem scalar_mul (M : SemifreeModule R.1.obj) (a b : CommDGAlgCat.zeroCycles R.1) :
    scalar M a ≫ scalar M b = scalar M (a * b) := by
  rw [scalar, scalar, ← chainColourHom_comp, scalar]
  refine congrArg _ (DGModule.hom_ext fun x => ?_)
  rw [DGModule.comp_apply, scalarMap_apply, scalarMap_apply, ← mul_smul, mul_comm a b]
  rfl

/-- Scalars commute with all maps. -/
theorem scalar_natural {M N : SemifreeModule R.1.obj}
    (f : moduleColour R M ⟶ moduleColour R N) (a : CommDGAlgCat.zeroCycles R.1) :
    f ≫ scalar N a = scalar M a ≫ f := by
  obtain ⟨g, rfl⟩ := exists_chainColourHom_eq f
  rw [scalar, scalar, ← chainColourHom_comp, ← chainColourHom_comp]
  exact congrArg _ (DGModule.hom_ext fun x => (map_smul g.toLinearMap a.1 x).symm)

/-- The tensor product of two scalars is their product. -/
theorem scalar_tensor (M N : SemifreeModule R.1.obj) (a b : CommDGAlgCat.zeroCycles R.1) :
    scalar (pairTensor M N) (a * b) ≫ (pairTensorIso M N).hom =
      (pairTensorIso M N).hom ≫ (scalar M a ⊗ₘ scalar N b) := by
  obtain ⟨h, hh, hval⟩ := exists_pairTensor_map (scalarMap M.toDGModule a) (scalarMap N.toDGModule
      b)
  rw [scalar, scalar, scalar, ← pairTensorIso_natural₂ _ _ h hh]
  refine congrArg (fun g => chainColourHom g ≫ (pairTensorIso M N).hom)
    (SemifreeModule.hom_ext _ fun t => ?_)
  let i := t ⟨0, Finset.mem_univ _⟩
  let l := t ⟨1, Finset.mem_univ _⟩
  refine Eq.symm ((hval t (pairElems ⟨M.degree i, a.1 • (M.gen i).val,
      zero_add (M.degree i) ▸ M.toDGModule.smul_mem a.2.1 (M.gen_mem i)⟩
    ⟨N.degree l, b.1 • (N.gen l).val,
      zero_add (N.degree l) ▸ N.toDGModule.smul_mem b.2.1 (N.gen_mem l)⟩) rfl rfl rfl rfl).trans ?_)
  change pairValue _ _ = _
  refine (pairValue_smul_left (x' := ⟨M.degree i, a.1 • (M.gen i).val, _⟩) a.2.1 (M.gen i) rfl rfl
    _).trans ?_
  refine (congrArg _ ((pairValue_smul_right
    (y' := ⟨N.degree l, b.1 • (N.gen l).val, _⟩) b.2.1 (M.gen i) (N.gen l) rfl rfl).trans
    (congrArg _ ((pairValue_gen i l).trans (congrArg (fun g => ((pairTensor M N).gen g).val)
      (pairGen_eta t)))))).trans ?_
  exact (mul_smul _ _ _).symm

end LanglandsTheory.RankOne.CyclicPicard

end
