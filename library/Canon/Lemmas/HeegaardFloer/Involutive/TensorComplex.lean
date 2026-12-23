/-
The involutive homology over the ring in `U` and `Q`.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Cone
import Canon.Lemmas.FloerAnalysis.Naturality.ModuleComplex
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The involutive homology over the ring in `U` and `Q`

Let `C` be a complex of modules over `F[U]` with a chain map `ι`.  The ring `F[U, Q] / (Q²)` is
that of dual numbers over `F[U]`, and `C ⊗ F[U, Q] / (Q²)` is a complex over it with the
differential `∂ + Q (1 + ι)`.  Its homology is the involutive homology.

## Main results

* `HeegaardFloer.Involutive.exists_equiv_homology_tensor`.
-/

open scoped Polynomial DualNumber TensorProduct
open Polynomial HeegaardFloer.PolynomialHomology FloerAnalysis

noncomputable section

namespace HeegaardFloer.Involutive

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}

/-- The element `x + Q y` of the cone of an element `1 ⊗ x + Q ⊗ y`. -/
def ofTensor (U : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    (ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U →ₗ[(ZMod 2)[X]] Module.AEval' (coneU U) :=
  TensorProduct.lift
    (LinearMap.toSpanSingleton (ZMod 2)[X] _ (polynomialMap (φ := inclFirst B)
        (LinearMap.ext fun x => (Cone.coneU_inclFirst U x).symm)) ∘ₗ
      (TrivSqZeroExt.fstHom (ZMod 2)[X] (ZMod 2)[X] (ZMod 2)[X]).toLinearMap +
    LinearMap.toSpanSingleton (ZMod 2)[X] _ (polynomialMap (φ := inclSecond B)
        (LinearMap.ext fun x => (coneU_inclSecond U x).symm)) ∘ₗ
      TrivSqZeroExt.sndHom (ZMod 2)[X] (ZMod 2)[X])

/-- The value on `1 ⊗ x + Q ⊗ y`. -/
theorem ofTensor_add (x y : B →₀ ZMod 2) :
    ofTensor U (1 ⊗ₜ Module.AEval'.of U x + ε ⊗ₜ Module.AEval'.of U y) =
      Module.AEval'.of (coneU U) (inclFirst B x + inclSecond B y) := by
  simp [ofTensor, polynomialMap_of]

/-- Every element has the form `1 ⊗ x + Q ⊗ y`. -/
theorem exists_eq_tensor (z : (ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U) :
    ∃ x y : B →₀ ZMod 2, z = 1 ⊗ₜ Module.AEval'.of U x + ε ⊗ₜ Module.AEval'.of U y := by
  induction z with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul r c =>
    obtain ⟨x, hx⟩ := (Module.AEval'.of U).surjective (r.fst • c)
    obtain ⟨y, hy⟩ := (Module.AEval'.of U).surjective (r.snd • c)
    refine ⟨x, y, ?_⟩
    rw [hx, hy, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp
  | add a b ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨x', y', rfl⟩ := hb
    exact ⟨x + x', y + y', by simp only [map_add, TensorProduct.tmul_add]; abel⟩

/-- The cone is the complex over the ring in `U` and `Q`. -/
theorem bijective_ofTensor : Function.Bijective (ofTensor U) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_eq_tensor z
    rw [ofTensor_add, LinearEquiv.map_eq_zero_iff, Cone.add_eq_zero_iff] at hz
    simp [hz.1, hz.2]
  · obtain ⟨w, rfl⟩ := (Module.AEval'.of (coneU U)).surjective w
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add w
    exact ⟨_, ofTensor_add x y⟩

/-- The element `1 ⊗ x + Q ⊗ y` of an element `x + Q y` of the cone. -/
def toTensor (U : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    Module.AEval' (coneU U) →ₗ[(ZMod 2)[X]] (ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U :=
  (LinearEquiv.ofBijective (ofTensor U) bijective_ofTensor).symm.toLinearMap

theorem ofTensor_toTensor (w : Module.AEval' (coneU U)) : ofTensor U (toTensor U w) = w :=
  (LinearEquiv.ofBijective (ofTensor U) bijective_ofTensor).apply_symm_apply w

/-- `Q` acts on the cone as on `C ⊗ F[U, Q] / (Q²)`. -/
theorem ofTensor_eps_smul (z : (ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U) :
    ofTensor U ((ε : (ZMod 2)[X][ε]) • z) = coneQLinear U (ofTensor U z) := by
  obtain ⟨x, y, rfl⟩ := exists_eq_tensor z
  rw [ofTensor_add, coneQLinear_of, map_add, coneQ_apply_inclFirst, coneQ_apply_inclSecond,
    add_zero, ← zero_add (inclSecond B x), ← map_zero (inclFirst B), ← ofTensor_add]
  simp [TensorProduct.smul_tmul']

theorem toTensor_coneQLinear (w : Module.AEval' (coneU U)) :
    toTensor U (coneQLinear U w) = (ε : (ZMod 2)[X][ε]) • toTensor U w :=
  bijective_ofTensor.1 (by rw [ofTensor_toTensor, ofTensor_eps_smul, ofTensor_toTensor])

/-- A map of modules over `F[U]` commutes with `U`. -/
theorem commute_of_apply {d : Module.End (ZMod 2)[X] (Module.AEval' U)}
    (hd : ∀ x, d (Module.AEval'.of U x) = Module.AEval'.of U (δ x)) : Commute U δ :=
  LinearMap.ext fun x => (Module.AEval'.of U).injective (by
    have := d.map_smul X (Module.AEval'.of U x)
    rw [hd, Module.AEval'.X_smul_of, Module.AEval'.X_smul_of, hd] at this
    exact this.symm)

section Differential

variable {d i : Module.End (ZMod 2)[X] (Module.AEval' U)}
  {D : Module.End (ZMod 2)[X][ε] ((ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U)}

/-- The differential of the cone is `d + Q (1 + i)`. -/
theorem ofTensor_differential (hd : ∀ x, d (Module.AEval'.of U x) = Module.AEval'.of U (δ x))
    (hi : ∀ x, i (Module.AEval'.of U x) = Module.AEval'.of U (ι x))
    (hD : D = d.baseChange _ + (ε : (ZMod 2)[X][ε]) • (1 + i).baseChange _)
    {z : (ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U} {w : B ⊕ B →₀ ZMod 2}
    (h : ofTensor U z = Module.AEval'.of (coneU U) w) :
    ofTensor U (D z) = Module.AEval'.of (coneU U) (differential δ ι w) := by
  obtain ⟨x, y, rfl⟩ := exists_eq_tensor z
  rw [ofTensor_add, EmbeddingLike.apply_eq_iff_eq] at h
  rw [← h, Cone.differential_apply, ← ofTensor_add, hD]
  congr 1
  simp [TensorProduct.smul_tmul', hd, hi, TensorProduct.tmul_add]
  abel

/-- The cycles of the cone are those of `C ⊗ F[U, Q] / (Q²)`. -/
theorem ofTensor_mem_stableCycles (hd : ∀ x, d (Module.AEval'.of U x) = Module.AEval'.of U (δ x))
    (hi : ∀ x, i (Module.AEval'.of U x) = Module.AEval'.of U (ι x))
    (hD : D = d.baseChange _ + (ε : (ZMod 2)[X][ε]) • (1 + i).baseChange _)
    (z : (ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U) :
    ofTensor U z ∈ stableCycles (coneU U) (differential δ ι) ↔ D z = 0 := by
  obtain ⟨w, hw⟩ := (Module.AEval'.of (coneU U)).surjective (ofTensor U z)
  rw [← hw, mem_stableCycles (Cone.commute (commute_of_apply hd) (commute_of_apply hi)),
    ← (injective_iff_map_eq_zero' _).1 bijective_ofTensor.1, ofTensor_differential hd hi hD hw.symm,
    LinearEquiv.map_eq_zero_iff]

/-- The boundaries of the cone are those of `C ⊗ F[U, Q] / (Q²)`. -/
theorem ofTensor_mem_span (hd : ∀ x, d (Module.AEval'.of U x) = Module.AEval'.of U (δ x))
    (hi : ∀ x, i (Module.AEval'.of U x) = Module.AEval'.of U (ι x))
    (hD : D = d.baseChange _ + (ε : (ZMod 2)[X][ε]) • (1 + i).baseChange _)
    (z : (ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U) :
    ofTensor U z ∈ Submodule.span (ZMod 2)[X]
      (Module.AEval'.of (coneU U) '' (LinearMap.range (differential δ ι) : Set _)) ↔
      z ∈ LinearMap.range D := by
  obtain ⟨w, hw⟩ := (Module.AEval'.of (coneU U)).surjective (ofTensor U z)
  rw [← hw, mem_span_range (Cone.commute (commute_of_apply hd) (commute_of_apply hi))]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨y, hy⟩ := bijective_ofTensor.2 (Module.AEval'.of (coneU U) u)
    exact ⟨y, bijective_ofTensor.1 ((ofTensor_differential hd hi hD hy).trans hw)⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨u, hu⟩ := (Module.AEval'.of (coneU U)).surjective (ofTensor U y)
    exact ⟨u, (Module.AEval'.of (coneU U)).injective
      ((ofTensor_differential hd hi hD hu.symm).symm.trans hw.symm)⟩

end Differential

/-- **The involutive homology is that of `C ⊗ F[U, Q] / (Q²)`.**  Let `C` be the module over `F[U]`
of the complex, with the differential `d` and the map `i`.  The cycles of `C ⊗ F[U, Q] / (Q²)` for
the differential `d + Q (1 + i)`, modulo the boundaries, are the involutive homology, and `Q` acts
on it as `HeegaardFloer.Involutive.qMap`. -/
theorem exists_equiv_homology_tensor {d i : Module.End (ZMod 2)[X] (Module.AEval' U)}
    (hd : ∀ x, d (Module.AEval'.of U x) = Module.AEval'.of U (δ x))
    (hi : ∀ x, i (Module.AEval'.of U x) = Module.AEval'.of U (ι x))
    {D : Module.End (ZMod 2)[X][ε] ((ZMod 2)[X][ε] ⊗[(ZMod 2)[X]] Module.AEval' U)}
    (hD : D = d.baseChange _ + (ε : (ZMod 2)[X][ε]) • (1 + i).baseChange _) :
    ∃ e : homology U δ ι ≃ₗ[(ZMod 2)[X]] (LinearMap.ker D).map (LinearMap.range D).mkQ,
      ∀ v, e (qMap U δ ι v) = (ε : (ZMod 2)[X][ε]) • e v := by
  have hk : ∀ w ∈ stableCycles (coneU U) (differential δ ι), D (toTensor U w) = 0 := fun w hw =>
    (ofTensor_mem_stableCycles hd hi hD _).1 (by rw [ofTensor_toTensor]; exact hw)
  let Φ : stableCycles (coneU U) (differential δ ι) →ₗ[(ZMod 2)[X]]
      (LinearMap.ker D).map (LinearMap.range D).mkQ :=
    { toFun := fun w => ⟨(LinearMap.range D).mkQ (toTensor U w), _, hk w w.2, rfl⟩
      map_add' := fun v w => Subtype.ext (by simp)
      map_smul' := fun r w => Subtype.ext (by simp) }
  have hΦ : ∀ w, Φ w = 0 ↔ w ∈ (Submodule.span (ZMod 2)[X] (Module.AEval'.of (coneU U) ''
      (LinearMap.range (differential δ ι) : Set _))).submoduleOf _ := fun w =>
    Subtype.ext_iff.trans ((Submodule.Quotient.mk_eq_zero _).trans
      ((ofTensor_mem_span hd hi hD _).symm.trans (by rw [ofTensor_toTensor]; rfl)))
  let F : homology U δ ι →ₗ[(ZMod 2)[X]] (LinearMap.ker D).map (LinearMap.range D).mkQ :=
    Submodule.liftQ _ Φ fun w hw => (hΦ w).2 hw
  have hF : ∀ w, F (Submodule.Quotient.mk w) = Φ w := fun _ => rfl
  have hε : ∀ w, (LinearMap.range D).mkQ (toTensor U (coneQLinear U w)) =
      (ε : (ZMod 2)[X][ε]) • (LinearMap.range D).mkQ (toTensor U w) := fun w => by
    rw [toTensor_coneQLinear, map_smul]
  have hQ : ∀ v, F (qMap U δ ι v) = (ε : (ZMod 2)[X][ε]) • F v := fun v =>
    Submodule.Quotient.induction_on _ v fun w => Subtype.ext (hε w)
  refine ⟨LinearEquiv.ofBijective F ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
    fun ⟨_, z, hz, h⟩ => ?_⟩, hQ⟩
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hΦ w).1 ((hF w).symm.trans hv))
  · exact ⟨Submodule.Quotient.mk ⟨_, (ofTensor_mem_stableCycles hd hi hD z).2 hz⟩,
      Subtype.ext ((congrArg _ (bijective_ofTensor.1 (ofTensor_toTensor _))).trans h)⟩

end HeegaardFloer.Involutive
