/-
The action of the points of an affine group scheme on the base changes of a comodule.
-/
import Canon.CharacterStack.Points
import Canon.Comodule.Category

/-!
# Points of an affine group scheme acting on a comodule

Let `G = Spec H` be an affine group scheme over a field `k` and let `V` be a comodule over `H`.  A
point `g` of `G` with values in an algebra `R` takes a vector `v` of `V` to the translate
`∑ g(hᵢ) ⊗ vᵢ` in `R ⊗ V`, if the coaction takes `v` to `∑ vᵢ ⊗ hᵢ`.

## Main results

* `Published3.ComodulePoints.translate_coact_one`, `translate_coact_mul`: the translates are an
  action of the group of points.
* `Published3.ComodulePoints.existsUnique_transition`: a base change followed by a translation is
  again a base change.
-/

open CategoryTheory AffineGroup
open scoped TensorProduct

universe u w

noncomputable section

namespace Published3.ComodulePoints

section Coaction

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {V : Type w} [AddCommGroup V] [Module k V]

/-- The translate `∑ g(hᵢ) ⊗ vᵢ` of `v` by the point `g`, if `δ` takes `v` to `∑ vᵢ ⊗ hᵢ`. -/
def translate (δ : V →ₗ[k] V ⊗[k] H) (g : Points k H R) : V →ₗ[k] R ⊗[k] V :=
  (TensorProduct.comm k V R).toLinearMap ∘ₗ g.hom.toLinearMap.lTensor V ∘ₗ δ

theorem translate_apply (δ : V →ₗ[k] V ⊗[k] H) (g : Points k H R) (v : V) :
    translate δ g v = TensorProduct.comm k V R (g.hom.toLinearMap.lTensor V (δ v)) :=
  rfl

theorem translate_one (δ : V →ₗ[k] V ⊗[k] H) (v : V) :
    translate δ (1 : Points k H R) v = TensorProduct.comm k V R
      ((Algebra.ofId k R).toLinearMap.lTensor V ((Coalgebra.counit (R := k)).lTensor V (δ v))) := by
  rw [← LinearMap.lTensor_comp_apply]
  rfl

theorem translate_mul (δ : V →ₗ[k] V ⊗[k] H) (g h : Points k H R) (v : V) :
    translate δ (g * h) v = TensorProduct.comm k V R (((Algebra.TensorProduct.lmul' k).comp
      (Algebra.TensorProduct.map g.hom h.hom)).toLinearMap.lTensor V
        ((Coalgebra.comul (R := k)).lTensor V (δ v))) := by
  rw [← LinearMap.lTensor_comp_apply]
  rfl

/-- The translate of a translate, in terms of the iterated coaction. -/
theorem liftBaseChange_translate (δ : V →ₗ[k] V ⊗[k] H) (g h : Points k H R) (v : V) :
    (translate δ g).liftBaseChange R (translate δ h v) = TensorProduct.comm k V R
      (((Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map g.hom h.hom)).toLinearMap.lTensor V
          (TensorProduct.assoc k V H H (δ.rTensor H (δ v)))) := by
  rw [translate_apply]
  generalize δ v = y
  induction y with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w b =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
      LinearMap.liftBaseChange_tmul, translate_apply]
    generalize δ w = z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, TensorProduct.add_tmul, hx, hy]
    | tmul u a => simp [TensorProduct.smul_tmul', mul_comm]

theorem rTensor_translate (δ : V →ₗ[k] V ⊗[k] H) (f : R →ₐ[k] S) (g : Points k H R) (v : V) :
    f.toLinearMap.rTensor V (translate δ g v) = translate δ (Points.map f g) v := by
  rw [translate_apply, translate_apply]
  generalize δ v = z
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u a => simp

/-- A linear map that commutes with the translations by the universal point commutes with the
coactions. -/
theorem coact_comp_of_translate {W : Type*} [AddCommGroup W] [Module k W] {δ : V →ₗ[k] V ⊗[k] H}
    {ε : W →ₗ[k] W ⊗[k] H} {f : V →ₗ[k] W}
    (h : ∀ v, translate ε (Points.of (AlgHom.id k H)) (f v) =
      f.baseChange H (translate δ (Points.of (AlgHom.id k H)) v)) :
    ε ∘ₗ f = f.rTensor H ∘ₗ δ := by
  refine LinearMap.ext fun v => (TensorProduct.comm k W H).injective ?_
  have h1 := h v
  rw [translate_apply, translate_apply, Points.hom_of, AlgHom.toLinearMap_id,
    LinearMap.lTensor_id, LinearMap.lTensor_id] at h1
  refine h1.trans ?_
  rw [LinearMap.comp_apply]
  generalize δ v = y
  induction y with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m h => rfl

end Coaction

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]
  {T : Type u} [CommRing T] [Algebra k T] (V : Comod.{u, u, u} k H)

theorem translate_coact_one (v : V) : translate V.coact (1 : Points k H R) v = 1 ⊗ₜ[k] v := by
  rw [translate_one, V.counit_apply]
  simp

theorem translate_coact_mul (g h : Points k H R) (v : V) :
    translate V.coact (g * h) v =
      (translate V.coact g).liftBaseChange R (translate V.coact h v) := by
  rw [translate_mul, liftBaseChange_translate, V.coassoc_apply]

/-- The translations are a representation of the group of points. -/
def action (R : Type u) [CommRing R] [Algebra k R] :
    Points k H R →* Module.End R (R ⊗[k] V) where
  toFun g := (translate V.coact g).liftBaseChange R
  map_one' := by
    refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
    simp [translate_coact_one, TensorProduct.smul_tmul']
  map_mul' g h := by
    refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
    simp [translate_coact_mul]

@[simp]
theorem action_tmul (g : Points k H R) (r : R) (v : V) :
    action V R g (r ⊗ₜ v) = r • translate V.coact g v :=
  LinearMap.liftBaseChange_tmul _ _ _ _

theorem rTensor_action (f : R →ₐ[k] S) (g : Points k H R) (x : R ⊗[k] V) :
    f.toLinearMap.rTensor V (action V R g x) =
      action V S (Points.map f g) (f.toLinearMap.rTensor V x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    simp only [action_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ← rTensor_translate]
    generalize translate V.coact g v = z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul s u => simp [TensorProduct.smul_tmul']

/-- The base change `R ⊗ V → S ⊗ V` along an algebra map, followed by a translation. -/
def transition (f : R →ₐ[k] S) (g : Points k H S) : R ⊗[k] V →ₛₗ[f.toRingHom] S ⊗[k] V where
  toFun x := action V S g (f.toLinearMap.rTensor V x)
  map_add' x y := by simp
  map_smul' r x := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul a v => simp [TensorProduct.smul_tmul', mul_smul]

theorem transition_tmul (f : R →ₐ[k] S) (g : Points k H S) (r : R) (v : V) :
    transition V f g (r ⊗ₜ v) = f r • translate V.coact g v :=
  action_tmul V g _ v

theorem transition_id_one (x : R ⊗[k] V) : transition V (AlgHom.id k R) 1 x = x := by
  change action V R 1 ((AlgHom.id k R).toLinearMap.rTensor V x) = x
  rw [map_one, AlgHom.toLinearMap_id, LinearMap.rTensor_id]
  rfl

theorem transition_comp (f : R →ₐ[k] S) (g : Points k H S) (f' : S →ₐ[k] T) (g' : Points k H T)
    (x : R ⊗[k] V) :
    transition V (f'.comp f) (g' * Points.map f' g) x =
      transition V f' g' (transition V f g x) := by
  change action V T (g' * Points.map f' g) ((f'.toLinearMap ∘ₗ f.toLinearMap).rTensor V x) =
    action V T g' (f'.toLinearMap.rTensor V (action V S g (f.toLinearMap.rTensor V x)))
  rw [rTensor_action, map_mul, LinearMap.rTensor_comp_apply]
  rfl

theorem baseChange_transition {V W : Comod.{u, u, u} k H} (φ : V ⟶ W) (f : R →ₐ[k] S)
    (g : Points k H S) (x : R ⊗[k] V) :
    (Comod.Hom.toLinearMap φ).baseChange S (transition V f g x) =
      transition W f g ((Comod.Hom.toLinearMap φ).baseChange R x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    rw [LinearMap.baseChange_tmul, transition_tmul, transition_tmul, map_smul]
    congr 1
    simp only [translate_apply, Comod.Hom.comm_apply]
    generalize V.coact v = z
    induction z with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u a => rfl

/-- A base change followed by a translation has the universal property of the base change. -/
theorem existsUnique_transition (f : R →ₐ[k] S) (g : Points k H S) (P : ModuleCat.{u} S)
    (t : R ⊗[k] V →ₛₗ[f.toRingHom] P) :
    ∃! h : S ⊗[k] V →ₗ[S] P, ∀ m : R ⊗[k] V, h (transition V f g m) = t m := by
  let : Module k P := Module.compHom P (algebraMap k S)
  have : IsScalarTower k S P := ⟨fun c s p => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let t₁ : V →ₗ[k] P :=
    { toFun v := t (1 ⊗ₜ v)
      map_add' v w := by rw [TensorProduct.tmul_add, map_add]
      map_smul' c v := by
        have h1 : (1 : R) ⊗ₜ[k] (c • v) = algebraMap k R c • ((1 : R) ⊗ₜ[k] v) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        rw [h1, t.map_smulₛₗ]
        change f (algebraMap k R c) • _ = _
        rw [f.commutes]
        rfl }
  have h1 : action V S g⁻¹ * action V S g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : action V S g * action V S g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  refine ⟨t₁.liftBaseChange S ∘ₗ action V S g⁻¹, fun m => ?_, fun h hh => ?_⟩
  · change t₁.liftBaseChange S ((action V S g⁻¹ * action V S g) (f.toLinearMap.rTensor V m)) = _
    rw [h1, Module.End.one_apply]
    induction m with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r v =>
      have h3 := t.map_smulₛₗ r ((1 : R) ⊗ₜ[k] v)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h3
      rw [h3]
      exact LinearMap.liftBaseChange_tmul _ _ _ _
  · have h3 : h ∘ₗ action V S g = t₁.liftBaseChange S := by
      refine TensorProduct.AlgebraTensorModule.ext fun s v => ?_
      have h4 := hh (1 ⊗ₜ v)
      rw [transition_tmul, map_one, one_smul] at h4
      rw [LinearMap.comp_apply, action_tmul, map_smul, h4, LinearMap.liftBaseChange_tmul]
      rfl
    rw [← h3, LinearMap.comp_assoc]
    exact (congrArg h.comp h2).symm

end Published3.ComodulePoints

end
