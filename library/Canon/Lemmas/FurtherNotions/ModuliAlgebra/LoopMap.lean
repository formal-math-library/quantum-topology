import Canon.Lemmas.FurtherTheory.CharacterVariety.LoopSubalgebra
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Object
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.PatternMap
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.QuantumGroup.LusztigRep.Dualizable

/-!
# The maps of the coend to the moduli algebra that the loops give

The entries of the matrix of a loop on an object `V` with a dual are a map of `Vᘁ ⊗ V` to the
moduli algebra, which is dinatural in `V`.  So a loop gives a map of the coend `F` to the moduli
algebra, and the ordered product of these maps is a map of the tensor power of `F` onto it.

## Main results

* `FurtherNotions.ModuliAlgebra.loopLeg D l V`: the entries of the matrix of the loop `l` on `V`.
* `FurtherNotions.ModuliAlgebra.loopMap D l F`: the map of the coend.
* `FurtherNotions.ModuliAlgebra.surjective_surfaceMap`: the ordered product is onto.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

section Dual

variable (V : LocallyFiniteLusztigRep G ℂ q)

/-- An object with a dual is of finite dimension. -/
theorem finite_of_hasRightDual [HasRightDual V] : Module.Finite ℂ V.obj.V := by
  let W : LocallyFiniteLusztigRep G ℂ q := (Vᘁ)
  have : ExactPairing V.obj W.obj :=
    { coevaluation' := (η_ V W).hom
      evaluation' := (ε_ V W).hom
      coevaluation_evaluation' := congrArg (fun f => f.hom)
        (ExactPairing.coevaluation_evaluation' (X := V) (Y := W))
      evaluation_coevaluation' := congrArg (fun f => f.hom)
        (ExactPairing.evaluation_coevaluation' (X := V) (Y := W)) }
  exact LusztigRep.finite_of_exactPairing V.obj W.obj

/-- An object with a dual, as an object of finite rank. -/
def freeObj [HasRightDual V] : FreeLusztigRep G ℂ q :=
  ⟨V.obj, finite_of_hasRightDual V, inferInstance⟩

/-- A vector of a dual, as a linear form. -/
def toForm [HasRightDual V] :
    (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V →ₗ[ℂ] Module.Dual ℂ V.obj.V :=
  TensorProduct.curry (ε_ V (Vᘁ)).hom.1

/-- The comparison of a dual with the dual space. -/
def toStandardDual [HasRightDual V] [Module.Finite ℂ V.obj.V] :
    (Vᘁ : LocallyFiniteLusztigRep G ℂ q) ⟶ (standardDual V).rightDual :=
  @rightAdjointMate _ _ _ V V (standardDual V) _ (𝟙 V)

/-- The comparison with the dual space sends a vector of the dual to its linear form. -/
theorem toStandardDual_apply [HasRightDual V] [Module.Finite ℂ V.obj.V]
    (φ : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) :
    (toStandardDual V).hom.1 φ = toForm V φ :=
  LinearMap.ext fun v => congrArg (fun f => f.hom.1 (φ ⊗ₜ[ℂ] v))
    (@rightAdjointMate_comp_evaluation _ _ _ V V (standardDual V) _ (𝟙 V))

end Dual

variable (D : RibbonDatum G ℂ q) {g : ℕ} (l : SurfaceLoop g)

/-- The coefficients of the matrix of a loop on an object of finite rank as a morphism of
`Rep_q(G)`. -/
def coefMorphism (V : FreeLusztigRep G ℂ q) :
    LusztigRep.tensorObj V.obj.dual V.obj ⟶ moduliRep D g :=
  ⟨(toRep D g).toLinearMap ∘ₗ TensorProduct.lift (coefLin (loopMatrix D g l V)).flip,
    fun h => LinearMap.ext fun t => by
      have e := congrArg (toRep D g) (coefPairing_act (D := D) V l h t)
      exact e.trans (rho_toRep D g h _).symm,
    fun x t ht => by
      refine Submodule.tensorGrading_induction (P := V.obj.dualWeight) (Q := V.obj.weight)
        (p := fun t => toRep D g (TensorProduct.lift (coefLin (loopMatrix D g l V)).flip t) ∈
          (moduliRep D g).weight x) ?_ (fun a b hab φ hφ v hv => ?_) (fun s t hs ht => ?_)
        (fun c t ht => ?_) ht
      · rw [map_zero, map_zero]; exact zero_mem _
      · rw [toRep_mem_weight, ← hab]
        exact FurtherTheory.CharacterVariety.coef_loopMatrix_mem_weightSpan D g l V hv hφ
      · rw [map_add, map_add]; exact add_mem hs ht
      · rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ht⟩

/-- The entries of the matrix of a loop on an object with a dual. -/
def loopLeg (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V] :
    (Vᘁ : LocallyFiniteLusztigRep G ℂ q) ⊗ V ⟶ moduliObject D g :=
  letI := finite_of_hasRightDual V
  toStandardDual V ▷ V ≫ ObjectProperty.homMk (coefMorphism D l (freeObj V))

/-- On `φ ⊗ v` the morphism of a loop is the coefficient of the matrix of the loop at `v` and the
linear form of `φ`. -/
theorem loopLeg_tmul (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
    (φ : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V) :
    (loopLeg D l V).hom.1 (φ ⊗ₜ[ℂ] v) =
      toRep D g (coef (loopMatrix D g l (freeObj V)) v (toForm V φ)) :=
  letI := finite_of_hasRightDual V
  congrArg (fun ψ => toRep D g (coef (loopMatrix D g l (freeObj V)) v ψ))
    (toStandardDual_apply V φ)

/-- The entries of the matrices of a loop are dinatural. -/
theorem loopLeg_dinatural {V W : LocallyFiniteLusztigRep G ℂ q} [HasRightDual V] [HasRightDual W]
    (f : V ⟶ W) : rightAdjointMate f ▷ V ≫ loopLeg D l V = (Wᘁ) ◁ f ≫ loopLeg D l W := by
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun φ v => ?_))
  refine (loopLeg_tmul D l V _ v).trans (Eq.trans (congrArg (toRep D g) ?_)
    (loopLeg_tmul D l W φ _).symm)
  let f' : freeObj V ⟶ freeObj W := ObjectProperty.homMk f.hom
  have e : toForm V ((rightAdjointMate f).hom.1 φ) = toForm W φ ∘ₗ f'.hom.1 :=
    LinearMap.ext fun w =>
      congrArg (fun k => k.hom.1 (φ ⊗ₜ[ℂ] w)) (rightAdjointMate_comp_evaluation f)
  exact (congrArg (coef (loopMatrix D g l (freeObj V)) v) e).trans
    ((intertwines_loopMatrix (D := D) l f').coef_eq v (toForm W φ)).symm

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  (F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))

/-- The map of the coend to the moduli algebra that a loop gives. -/
def loopMap : F.X ⟶ moduliObject D g :=
  (F.exists_desc (fun V _ => loopLeg D l V) fun _ _ _ _ f => loopLeg_dinatural D l f).choose

/-- On the component of `V` the map of a loop is given by the entries of the matrix of the loop on
`V`. -/
theorem ι_loopMap (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V] :
    F.ι V ≫ loopMap D l F = loopLeg D l V :=
  (F.exists_desc (fun V _ => loopLeg D l V) fun _ _ _ _ f =>
    loopLeg_dinatural D l f).choose_spec V

open ShortProofs.CharacterVariety.Vacuum in
/-- The map of a loop is onto the entries of its matrices. -/
theorem exists_loopMap_eq {a : moduliAlgebra D g} (ha : a ∈ loopEntries D g l) :
    ∃ t, (loopMap D l F).hom.1 t = toRep D g a := by
  suffices h : loopEntries D g l ≤ (LinearMap.range (loopMap D l F).hom.1).comap
    (toRep D g).toLinearMap from h ha
  refine iSup_le fun V => entrySpan_le_of_coef fun v φ => ?_
  let V' : LocallyFiniteLusztigRep G ℂ q := ofFree V
  have : Module.Finite ℂ V'.obj.V := V.property.1
  let _ : HasRightDual V' := standardDual V'
  refine ⟨(F.ι V').hom.1 (φ ⊗ₜ[ℂ] v), ?_⟩
  refine (congrArg (fun k => k.hom.1 (φ ⊗ₜ[ℂ] v)) (ι_loopMap D l F V')).trans ?_
  exact loopLeg_tmul D l V' φ v

open ShortProofs.CharacterVariety.Model in
variable (g) in
/-- The maps of the loops `b 0, a 0, b 1, a 1, …`. -/
def surfaceMaps (p : ℕ) : F.X ⟶ moduliObject D g :=
  if h : p < 2 * g then loopMap D (orderedLoop ⟨p, h⟩) F else 0

open ShortProofs.CharacterVariety.Model ShortProofs.CharacterVariety.Vacuum in
/-- The ordered product of the maps of some loops is onto the product of their entries. -/
theorem exists_orderedMap_eq : ∀ (k : ℕ) (hk : k ≤ 2 * g) {a : moduliAlgebra D g},
    a ∈ (List.ofFn fun p : Fin k => loopEntries D g (orderedLoop ⟨p, p.2.trans_le hk⟩)).prod →
      ∃ t, (orderedMap (surfaceMaps D g F) k).hom.1 t = toRep D g a
  | 0, _, a, ha => by
    rw [List.ofFn_zero, List.prod_nil, Submodule.mem_one] at ha
    obtain ⟨c, rfl⟩ := ha
    have key : c • toRep D g 1 = toRep D g (algebraMap ℂ (moduliAlgebra D g) c) := by
      rw [← map_smul, Algebra.algebraMap_eq_smul_one]
    exact ⟨c, key⟩
  | k + 1, hk, a, ha => by
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨s, hs⟩ := exists_orderedMap_eq k (by omega) ha
      obtain ⟨t, ht⟩ := exists_loopMap_eq D _ F hb
      have ht' : (surfaceMaps D g F k).hom.1 t = toRep D g b :=
        (congrArg (fun f : F.X ⟶ moduliObject D g => f.hom.1 t) (dif_pos hk)).trans ht
      refine ⟨s ⊗ₜ[ℂ] t, ?_⟩
      rw [← repMul_tmul, ← hs, ← ht']
      rfl
    | add a _ b _ ha hb =>
      obtain ⟨s, hs⟩ := ha
      obtain ⟨t, ht⟩ := hb
      exact ⟨s + t, (map_add _ _ _).trans (by rw [hs, ht]; exact (map_add _ _ _).symm)⟩

open ShortProofs.CharacterVariety.Vacuum in
variable (g) in
/-- The ordered product of the maps of all loops is onto the moduli algebra. -/
theorem surjective_surfaceMap :
    Function.Surjective (orderedMap (surfaceMaps D g F) (2 * g)).hom.1 := fun x => by
  obtain ⟨a, rfl⟩ := (toRep D g).surjective x
  exact exists_orderedMap_eq D F (2 * g) le_rfl (prod_loopEntries_eq_top.ge Submodule.mem_top)

end FurtherNotions.ModuliAlgebra
