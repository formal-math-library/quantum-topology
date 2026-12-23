import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSubfamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.Partition
import Canon.Lemmas.FurtherTheory.StolzTeichner.TwistProduct

/-!
# Tensor products of field theories

If a twist `P` is the tensor product of `T` and `T'`, then the tensor product of a field theory
twisted by `T` and one twisted by `T'` is twisted by `P`.

## Main definitions

* `FurtherTheory.FieldTheory.TensorProduct m Φ Ψ Θ`: the data that make `Θ` the tensor product of
  the field theories `Φ` and `Ψ`.
* `FurtherTheory.FieldTheory.constantTensor Φ`: the constant field theory is a unit.

## Main results

* `FurtherTheory.FieldTheory.TensorProduct.nonempty_iso`: tensor products are unique.
* `FurtherTheory.FieldTheory.TensorProduct.partition_mul`: partition functions are multiplied.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

section

variable {S : CSManifold.{u}} {V : ModuleSheaf S} {U : Opens S.space}

/-- Properties of sections can be checked on the homogeneous ones. -/
theorem ModuleSheaf.induction_degree {p : V.sections U → Prop} (h : ∀ x k, V.HasDegree x k → p x)
    (h' : ∀ x y, p x → p y → p (x + y)) (x : V.sections U) : p x :=
  induction_parity (fun x hx => h x 0 (hx.trans (one_smul ℤ x).symm))
    (fun x hx => h x 1 (hx.trans (by rw [pow_one, neg_one_smul]))) h' x

variable {V₁ V₁' V₂ V₂' V' W : ModuleSheaf S}

/-- A bilinear map on two tensor products is determined by its values at products of homogeneous
sections. -/
theorem ModuleSheaf.Bilinear.IsTensor.ext_degree {m : Bilinear V₁ V₁' V} {m' : Bilinear V₂ V₂' V'}
    (hm : m.IsTensor) (hm' : m'.IsTensor) {b b' : Bilinear V V' W}
    (h : ∀ U x x' y y' p q, V₁'.HasDegree x' p → V₂.HasDegree y q →
      b.app U (m.app U x x') (m'.app U y y') = b'.app U (m.app U x x') (m'.app U y y')) :
    b = b' :=
  hm.ext hm' fun U x x' y y' => by
    induction x' using induction_degree with
    | h x' p hp =>
      induction y using induction_degree with
      | h y q hq => exact h U x x' y y' p q hp hq
      | h' y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    | h' x' z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

end

namespace FieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {g : C^∞⟮I, X; K, Z⟯} {T T' P : Twist.{u} K Z}

/-- The data that make the field theory `Θ` the tensor product of the field theories `Φ` and `Ψ`,
for a tensor product `m` of their twists: so are the families of all collars, compatibly with maps
of collars, the actions of the twists and disjoint unions. -/
structure TensorProduct (m : T.Product T' P) (Φ : FieldTheory T I X g) (Ψ : FieldTheory T' I X g)
    (Θ : FieldTheory P I X g) where
  /-- The product of sections. -/
  mul : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S), Bilinear (Φ.obj A) (Ψ.obj A) (Θ.obj A)
  isTensor_mul : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S), (mul A).IsTensor
  map_mul : ∀ {S' S : CSManifold.{u}} {f : CSManifold.Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Map f (refl A') (refl A)) U e e',
      (Θ.map φ).app U ((mul A).app U e e') =
        (mul A').app _ ((Φ.map φ).app U e) ((Ψ.map φ).app U e')
  act_mul : ∀ {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S} (B : Bordism.Over A₀ A₁)
    U x y e e' p q, ((T'.pullback g).obj B).HasDegree y p → (Φ.obj A₀).HasDegree e q →
      (Θ.act B).app U (((m.pullback g).mul B).app U x y) ((mul A₀).app U e e') =
        (-1 : ℤ) ^ (p * q) • (mul A₁).app U ((Φ.act B).app U x e) ((Ψ.act B).app U y e')
  union_mul : ∀ {S : CSManifold.{u}} {A C D : Collar.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) U a a' c c' p q, (Ψ.obj A).HasDegree a' p →
      (Φ.obj C).HasDegree c q →
        (Θ.union w).app U ((mul A).app U a a') ((mul C).app U c c') = (-1 : ℤ) ^ (p * q) •
          (mul D).app U ((Φ.union w).app U a c) ((Ψ.union w).app U a' c')
  mul_unit : ∀ {S : CSManifold.{u}} (A : Collar.Over I X S) (h : IsEmpty A.1.core.space),
    (mul A).app ⊤ (Φ.unit A h) (Ψ.unit A h) = Θ.unit A h

namespace TensorProduct

variable {m : T.Product T' P} {Φ : FieldTheory T I X g} {Ψ : FieldTheory T' I X g}
  {Θ Θ' : FieldTheory P I X g}

/-- Two tensor products of field theories are isomorphic. -/
theorem nonempty_iso (h : TensorProduct m Φ Ψ Θ) (h' : TensorProduct m Φ Ψ Θ') :
    Nonempty (Θ.Iso Θ') := by
  choose hom inv hhom hinv hinv' using fun (S : CSManifold.{u}) (A : Collar.Over I X S) =>
    (h.isTensor_mul A).exists_inverse (h'.isTensor_mul A)
  refine ⟨{
    hom := hom _
    inv := inv _
    inv_hom := fun A U x => congrArg (fun L : Hom (.id _) _ _ => L.app U x) (hinv _ A)
    hom_inv := fun A U x => congrArg (fun L : Hom (.id _) _ _ => L.app U x) (hinv' _ A)
    hom_map := fun {S' S f A' A} φ U x => ?_
    hom_act := fun {S A₀ A₁} B U x e => ?_
    hom_union := fun {S A C D} w U x y => ?_
    hom_unit := fun {S} A hA => ?_ }⟩
  · refine congrArg (fun ψ : BaseChange f _ _ => ψ.app U x) ((h.isTensor_mul A).ext_baseChange
      (φ := (Θ.map φ).postcomp (hom _ A')) (ψ := (Θ'.map φ).precomp (hom _ A)) fun U e e' => ?_)
    change (hom _ A').app _ ((Θ.map φ).app U _) = (Θ'.map φ).app U ((hom _ A).app U _)
    rw [h.map_mul, hhom, hhom, h'.map_mul]
  · refine congrArg (fun b : Bilinear _ _ _ => b.app U x e)
      (((m.pullback g).isTensor_mul B).ext_degree (h.isTensor_mul A₀)
        (b := (Θ.act B).postcomp (hom _ A₁)) (b' := (Θ'.act B).precomp (.id _) (hom _ A₀))
        fun U x y e e' p q hp hq => ?_)
    exact ((congrArg ((hom _ A₁).app U) (h.act_mul B U x y e e' p q hp hq)).trans
      ((map_zsmul ((hom _ A₁).app U) _ _).trans (congrArg _ (hhom _ A₁ U _ _)))).trans
        ((congrArg ((Θ'.act B).app U _) (hhom _ A₀ U e e')).trans
          (h'.act_mul B U x y e e' p q hp hq)).symm
  · refine congrArg (fun b : Bilinear _ _ _ => b.app U x y)
      ((h.isTensor_mul A).ext_degree (h.isTensor_mul C) (b := (Θ.union w).postcomp (hom _ D))
        (b' := (Θ'.union w).precomp (hom _ A) (hom _ C)) fun U a a' c c' p q hp hq => ?_)
    exact ((congrArg ((hom _ D).app U) (h.union_mul w U a a' c c' p q hp hq)).trans
      ((map_zsmul ((hom _ D).app U) _ _).trans (congrArg _ (hhom _ D U _ _)))).trans
        ((congrArg₂ ((Θ'.union w).app U · ·) (hhom _ A U a a') (hhom _ C U c c')).trans
          (h'.union_mul w U a a' c c' p q hp hq)).symm
  · rw [← h.mul_unit, hhom, h'.mul_unit]

variable {S : CSManifold.{u}} {A₀ A₁ : Collar.Over I X S}

theorem act_mul_of_even (h : TensorProduct m Φ Ψ Θ) (B : Bordism.Over A₀ A₁) {U : Opens S.space}
    (x : ((T.pullback g).obj B).sections U) (y : ((T'.pullback g).obj B).sections U)
    {e : (Φ.obj A₀).sections U} (he : (Φ.obj A₀).parity U e = e) (e' : (Ψ.obj A₀).sections U) :
    (Θ.act B).app U (((m.pullback g).mul B).app U x y) ((h.mul A₀).app U e e') =
      (h.mul A₁).app U ((Φ.act B).app U x e) ((Ψ.act B).app U y e') := by
  induction y using induction_degree with
  | h y p hp =>
    refine (h.act_mul B U x y e e' p 0 hp (he.trans (one_smul ℤ e).symm)).trans ?_
    rw [mul_zero, pow_zero, one_smul]
  | h' y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']

/-- The partition function of a tensor product is the product of the partition functions. -/
theorem partition_mul (h : TensorProduct m Φ Ψ Θ) (B : Bordism.Over A₀ A₁)
    (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space) {U : Opens S.space}
    (x : ((T.pullback g).obj B).sections U) (y : ((T'.pullback g).obj B).sections U) :
    (Θ.partition B h₀ h₁).app U (((m.pullback g).mul B).app U x y) =
      (mulBilinear S).app U ((Φ.partition B h₀ h₁).app U x) ((Ψ.partition B h₀ h₁).app U y) := by
  have hu (A : Collar.Over I X S) (hA : IsEmpty A.1.core.space) :
      (h.mul A).app U ((Φ.obj A).restrict le_top (Φ.unit A hA))
        ((Ψ.obj A).restrict le_top (Ψ.unit A hA)) = (Θ.obj A).restrict le_top (Θ.unit A hA) :=
    ((h.mul A).natural le_top _ _).trans (congrArg _ (h.mul_unit A hA))
  have hp (A : Collar.Over I X S) (hA : IsEmpty A.1.core.space) :
      (Φ.obj A).parity U ((Φ.obj A).restrict le_top (Φ.unit A hA)) =
        (Φ.obj A).restrict le_top (Φ.unit A hA) := by
    rw [← (Φ.obj A).restrict_parity, Φ.parity_unit]
  refine ((Θ.isFreeOn_unit A₁ h₁).bijective (Θ.parity_unit A₁ h₁) U).1 ?_
  refine (Θ.partition_smul B h₀ h₁ _).trans ?_
  rw [← hu, h.act_mul_of_even B x y (hp A₀ h₀), ← Φ.partition_smul B h₀ h₁,
    ← Ψ.partition_smul B h₀ h₁, (h.mul A₁).app_smul_left, (h.mul A₁).app_smul_right (hp A₁ h₁), hu,
    smul_smul]
  rfl

end TensorProduct

/-- The constant field theory is a unit for the tensor product. -/
def constantTensor (Φ : FieldTheory T I X g) :
    TensorProduct (constantProduct T) (constantTheory g) Φ Φ where
  mul A := smulBilinear (Φ.obj A)
  isTensor_mul _ := isTensor_smulBilinear _
  map_mul φ U e e' := (Φ.map φ).app_smul U e e'
  act_mul {S} _ _ B U x _ _ e' _ _ hp hq :=
    (Φ.act B).app_smul_smul (show S.functions U from x) hp hq e'
  union_mul {S} _ _ _ w U a _ _ c' _ _ hp hq :=
    (Φ.union w).app_smul_smul (show S.functions U from a) hp hq c'
  mul_unit {S} A h := one_smul (S.functions ⊤) (Φ.unit A h)

end FieldTheory

end FurtherTheory

end
