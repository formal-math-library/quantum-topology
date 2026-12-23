import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.LoopMap

/-!
# The moduli algebra of some of the handles of a surface

An increasing map of the handles of a surface to those of another one gives a map of the moduli
algebras, which sends the matrices of the loops to those of their images.  It commutes with the
quantum group, so it is a map of algebras in `Rep_q(G)`.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_algHom_mapLoop`: the map of the moduli algebras.
* `FurtherNotions.ModuliAlgebra.repMap`: the map of algebras in `Rep_q(G)`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g n : ℕ}

/-- The loop of the handle `f i` for a loop of the handle `i`. -/
def mapLoop (f : Fin g → Fin n) : SurfaceLoop g → SurfaceLoop n
  | .a i => .a (f i)
  | .b i => .b (f i)
  | .aInv i => .aInv (f i)
  | .bInv i => .bInv (f i)

/-- The image of a loop belongs to the image of its handle. -/
theorem handle_mapLoop (f : Fin g → Fin n) (l : SurfaceLoop g) :
    (mapLoop f l).handle = f l.handle := by
  cases l <;> rfl

/-- The images of the loops `a i`, `b i` are such loops. -/
theorem mapLoop_mem_positiveLoops (f : Fin g → Fin n) {l : SurfaceLoop g}
    (hl : l ∈ positiveLoops g) : mapLoop f l ∈ positiveLoops n := by
  obtain ⟨i, rfl | rfl⟩ := hl
  exacts [⟨f i, Or.inl rfl⟩, ⟨f i, Or.inr rfl⟩]

variable {D} in
/-- A map of moduli algebras that sends the loops to their images. -/
abbrev IsHandleMap (f : Fin g → Fin n) (φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n) : Prop :=
  ∀ l V, Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix D g l V) =
    loopMatrix D n (mapLoop f l) V

/-- **The handles of a surface in a larger one**: an increasing map of the handles gives a map of
the moduli algebras. -/
theorem exists_algHom_mapLoop {f : Fin g → Fin n} (hf : StrictMono f) :
    ∃ φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n, IsHandleMap f φ := by
  let X : Fin (2 * g) → ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D n :=
    fun p => loopMatrix D n (mapLoop f (orderedLoop p))
  have hpos : ∀ p : Fin (2 * g), mapLoop f (orderedLoop p) ∈ positiveLoops n := fun p =>
    mapLoop_mem_positiveLoops f (orderedLoop_mem_positiveLoops p)
  obtain ⟨φ, hφ⟩ := exists_algHom_moduliAlgebra D (X := X)
    (fun p => isLoopFamily_loopMatrix (hpos p)) fun i j hij V W => by
      by_cases h : i.val / 2 = j.val / 2
      · let k : Fin g := ⟨i.val / 2, by omega⟩
        have hi : orderedLoop i = .b k := if_pos (by omega)
        have hj : orderedLoop j = .a k :=
          (if_neg (by omega)).trans (congrArg SurfaceLoop.a (Fin.ext h.symm))
        have e := congrArg (· * (rUnit D V W).val) (handle_semiconjBy D V W (f k)).2.eq
        simp only [pushed, crossed, mul_assoc, Units.inv_mul, _root_.mul_one] at e
        have hc : handleColour i j = false := decide_eq_false (by simpa using h)
        rw [hc, show crossing (rFamily D) false V W = (flipFamily (rFamily D) V W)⁻¹ from rfl,
          inv_inv]
        simp only [X, hi, hj, mapLoop, mul_assoc]
        exact e
      · have e := congrArg (· * (rUnit D V W).val) (handles_commute D V W (hpos i) (hpos j) (by
          rw [handle_mapLoop, handle_mapLoop]
          refine hf (Fin.lt_def.2 ?_)
          rw [← loopPosition_div_two, ← loopPosition_div_two, loopPosition_orderedLoop,
            loopPosition_orderedLoop]
          omega)).1.eq
        simp only [pushed, mul_assoc, Units.inv_mul, _root_.mul_one] at e
        rw [show handleColour i j = true from decide_eq_true h]
        simp only [mul_assoc]
        exact e
  refine ⟨φ, fun l V => (hφ l V).trans ?_⟩
  have hinv : ∀ m : SurfaceLoop n, Ring.inverse (loopMatrix D n m V) = loopMatrix D n m.inv V :=
    fun m => show Ring.inverse (matrixUnit D m V).val = (matrixUnit D m V)⁻¹.val from
      Ring.inverse_unit _
  have hpl : ∀ l ∈ positiveLoops g, X (loopPosition l) V = loopMatrix D n (mapLoop f l) V :=
    fun l hl => by simp only [X, orderedLoop_loopPosition hl]
  cases l with
  | a i => exact hpl _ ⟨i, Or.inl rfl⟩
  | b i => exact hpl _ ⟨i, Or.inr rfl⟩
  | aInv i => exact (congrArg Ring.inverse (hpl _ ⟨i, Or.inl rfl⟩)).trans (hinv _)
  | bInv i => exact (congrArg Ring.inverse (hpl _ ⟨i, Or.inr rfl⟩)).trans (hinv _)

section Equivariant

variable {D} {f : Fin g → Fin n} {φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n}
  (hφ : IsHandleMap f φ)

include hφ

/-- The homomorphism of a map of handles sends the entries of the matrix of a loop to those of the
matrix of its image. -/
theorem map_coef_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) (v : V.obj.V)
    (ξ : Module.Dual ℂ V.obj.V) :
    φ (coef (loopMatrix D g l V) v ξ) = coef (loopMatrix D n (mapLoop f l) V) v ξ := by
  rw [← hφ]
  exact (entriesOf_map φ _ _).symm

/-- The map of the handles commutes with the quantum group. -/
theorem map_act (h : RestrictedUq G.latticeDatum ℂ q) (a : moduliAlgebra D g) :
    φ ((moduliAlgebra.action D g).act h a) = (moduliAlgebra.action D n).act h (φ a) := by
  let S : Subalgebra ℂ (moduliAlgebra D g) :=
    { carrier := {a | ∀ h, φ ((moduliAlgebra.action D g).act h a) =
        (moduliAlgebra.action D n).act h (φ a)}
      algebraMap_mem' := fun c h => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.ModuleAlgebra.act_one,
          map_one]
      add_mem' := fun ha hb h => by simp only [map_add, ha h, hb h]
      mul_mem' := fun {a b} ha hb h => by
        rw [Bialgebra.ModuleAlgebra.act_mul, map_mul, Bialgebra.ModuleAlgebra.act_mul]
        induction Coalgebra.comul (R := ℂ) h using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            TensorProduct.lift.tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, map_mul]
          exact congrArg₂ _ (ha x) (hb y)
        | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht] }
  suffices hS : S = ⊤ from (hS.ge (Algebra.mem_top (x := a)) : a ∈ S) h
  refine eq_top_of_entriesOf_mem fun l V ξ => ?_
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine entrySpan_le_of_coef (S := Subalgebra.toSubmodule S) (fun v ξ h => ?_) ⟨ξ, rfl⟩
  have e : ∀ t : Module.Dual ℂ V.obj.V ⊗[ℂ] V.obj.V,
      φ (TensorProduct.lift (coefLin (loopMatrix D g l V)).flip t) =
        TensorProduct.lift (coefLin (loopMatrix D n (mapLoop f l) V)).flip t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ξ v => exact map_coef_loopMatrix hφ l V v ξ
    | add s t hs ht => simp only [map_add, hs, ht]
  refine (congrArg φ (coefPairing_act (D := D) V l h (ξ ⊗ₜ[ℂ] v)).symm).trans ((e _).trans ?_)
  exact (coefPairing_act (D := D) V (mapLoop f l) h (ξ ⊗ₜ[ℂ] v)).trans
    (congrArg ((moduliAlgebra.action D n).act h) (e (ξ ⊗ₜ[ℂ] v)).symm)

/-- The map of the handles is homogeneous. -/
theorem map_mem_weightSpan {x : Λ} {a : moduliAlgebra D g}
    (ha : a ∈ weightSpan (moduliAlgebra.action D g) x) :
    φ a ∈ weightSpan (moduliAlgebra.action D n) x := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨hx, Z, k, hk, z, hz, rfl⟩ := ha
    exact Submodule.subset_span ⟨hx, Z, φ.toLinearMap ∘ₗ k, fun h z =>
      (congrArg φ (hk h z)).trans (map_act hφ h _), z, hz, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

end Equivariant

section RepMap

variable {D} {f : Fin g → Fin n} (φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D n)

/-- A map of moduli algebras on the spaces of their objects. -/
def repLinear : (moduliRep D g).V →ₗ[ℂ] (moduliRep D n).V :=
  (toRep D n).toLinearMap ∘ₗ φ.toLinearMap ∘ₗ (toRep D g).symm.toLinearMap

/-- The map of representations is the homomorphism of the moduli algebras on the elements. -/
theorem repLinear_toRep (a : moduliAlgebra D g) :
    repLinear φ (toRep D g a) = toRep D n (φ a) :=
  congrArg (fun b => toRep D n (φ b)) ((toRep D g).symm_apply_apply a)

variable {φ} (hφ : IsHandleMap f φ)

/-- The map of the handles as a morphism of `Rep_q(G)`. -/
def repMap : moduliObject D g ⟶ moduliObject D n :=
  ObjectProperty.homMk ⟨repLinear φ,
    fun h => LinearMap.ext fun x => by
      obtain ⟨a, rfl⟩ := (toRep D g).surjective x
      change repLinear φ ((moduliRep D g).ρ h (toRep D g a)) =
        (moduliRep D n).ρ h (repLinear φ (toRep D g a))
      rw [rho_toRep, repLinear_toRep, repLinear_toRep, rho_toRep, map_act hφ],
    fun x y hy => by
      obtain ⟨a, rfl⟩ := (toRep D g).surjective y
      change repLinear φ (toRep D g a) ∈ (moduliRep D n).weight x
      rw [repLinear_toRep]
      exact (toRep_mem_weight D n).2 (map_mem_weightSpan hφ ((toRep_mem_weight D g).1 hy))⟩

instance isMonHom_repMap : IsMonHom (repMap hφ) where
  one_hom := by
    refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun c => ?_))
    have key : ∀ c : ℂ, repLinear φ (c • toRep D g 1) = c • toRep D n 1 := fun c => by
      rw [map_smul, repLinear_toRep, map_one]
    exact key c
  mul_hom := by
    refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun a b => ?_))
    obtain ⟨a, rfl⟩ := (toRep D g).surjective a
    obtain ⟨b, rfl⟩ := (toRep D g).surjective b
    have key : repLinear φ (repMul D g (toRep D g a ⊗ₜ[ℂ] toRep D g b)) =
        repMul D n (repLinear φ (toRep D g a) ⊗ₜ[ℂ] repLinear φ (toRep D g b)) := by
      rw [repMul_tmul, repLinear_toRep, repLinear_toRep, repLinear_toRep, repMul_tmul, map_mul]
    exact key

end RepMap

end FurtherNotions.ModuliAlgebra
