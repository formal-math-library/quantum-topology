import Canon.Lemmas.LanglandsStatement.RankOne.PicardPoints.ChartMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareDerivedPart.LineCocycle

/-!
# The lines of line bundles at a point of the curve

A point of the first chart of a curve turns the sections over that chart of a line bundle over an
algebra into an invertible module over the algebra, functorially in the points of the stack of
line bundles.

## Main definitions

* `AlgebraicGeometry.LineBundleTensor.ChartFamily.pointLines`: the lines, with their maps.

## Main results

* `AlgebraicGeometry.LineBundleTensor.ChartFamily.pointLines_map_comp`: they compose strictly.
-/

universe u

open CategoryTheory Opposite
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} (x : C.A₀ →ₐ[k] k)
variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- The value at a point of a function on the first chart over an algebra. -/
abbrev valueAtPoint (R : Type u) [CommRing R] [Algebra k R] : R ⊗[k] C.A₀ →ₐ[R] R :=
  Algebra.TensorProduct.lift (AlgHom.id R R) ((Algebra.ofId k R).comp x) fun a b =>
    Commute.all (AlgHom.id R R a) (((Algebra.ofId k R).comp x) b)

/-- Values commute with changes of parameters. -/
theorem valueAtPoint_paramMap (σ : R →ₐ[k] R') (b : R ⊗[k] C.A₀) :
    valueAtPoint x R' (paramMap σ C.A₀ b) = σ (valueAtPoint x R b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp
  | add b c hb hc => simp only [map_add, hb, hc]

/-- An algebra as an algebra over the functions on the first chart, at a point. -/
@[implicit_reducible]
def pointAlgebra (R : Type u) [CommRing R] [Algebra k R] : Algebra (R ⊗[k] C.A₀) R :=
  (valueAtPoint x R).toRingHom.toAlgebra

namespace Bundle

variable (L : C.Bundle R) {L' : C.Bundle R'}

/-- The line of a bundle at a point of the first chart. -/
def pointLine : ModuleCat.{u} R :=
  letI := pointAlgebra x R
  ModuleCat.of R (R ⊗[R ⊗[k] C.A₀] L.M₀)

theorem invertible_pointLine : Module.Invertible R (L.pointLine x) :=
  letI := pointAlgebra x R
  inferInstanceAs (Module.Invertible R (R ⊗[R ⊗[k] C.A₀] L.M₀))

variable {L}

/-- The map of the tensor products at a point of a map of bundles. -/
def SemilinearMap.pointTensorMap {σ : R →ₐ[k] R'} (G : SemilinearMap σ L L') :
    letI := pointAlgebra x R
    letI := pointAlgebra x R'
    R ⊗[R ⊗[k] C.A₀] L.M₀ →+ R' ⊗[R' ⊗[k] C.A₀] L'.M₀ :=
  letI := pointAlgebra x R
  letI := pointAlgebra x R'
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun r => AddMonoidHom.mk'
        (fun m => σ r ⊗ₜ[R' ⊗[k] C.A₀] G.map₀ m)
        fun m n => by rw [map_add, TensorProduct.tmul_add])
      fun r s => AddMonoidHom.ext fun m => by
        change σ (r + s) ⊗ₜ[R' ⊗[k] C.A₀] G.map₀ m = _
        rw [map_add, TensorProduct.add_tmul]
        rfl)
    fun b r m => by
      change σ (valueAtPoint x R b * r) ⊗ₜ[R' ⊗[k] C.A₀] G.map₀ m =
        σ r ⊗ₜ[R' ⊗[k] C.A₀] G.map₀ (b • m)
      rw [G.map_smul₀, map_mul, ← valueAtPoint_paramMap x σ b]
      exact TensorProduct.smul_tmul (paramMap σ C.A₀ b) (σ r) (G.map₀ m)

/-- It is semilinear. -/
theorem SemilinearMap.pointTensorMap_smul {σ : R →ₐ[k] R'} (G : SemilinearMap σ L L') (r : R) :
    letI := pointAlgebra x R
    letI := pointAlgebra x R'
    ∀ t : R ⊗[R ⊗[k] C.A₀] L.M₀, G.pointTensorMap x (r • t) = σ r • G.pointTensorMap x t := by
  let := pointAlgebra x R
  let := pointAlgebra x R'
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | tmul s m =>
    change σ (r * s) ⊗ₜ[R' ⊗[k] C.A₀] G.map₀ m = σ r • (σ s ⊗ₜ[R' ⊗[k] C.A₀] G.map₀ m)
    rw [map_mul, TensorProduct.smul_tmul']
    rfl

/-- **The map of lines at a point of a map of bundles.** -/
def SemilinearMap.pointLineMap {σ : R →ₐ[k] R'} (G : SemilinearMap σ L L') :
    L.pointLine x →ₛₗ[σ.toRingHom] L'.pointLine x where
  toFun := G.pointTensorMap x
  map_add' := (G.pointTensorMap x).map_add
  map_smul' := G.pointTensorMap_smul x

/-- The image of the map of lines generates. -/
theorem SemilinearMap.span_pointLineMap {σ : R →ₐ[k] R'} (G : SemilinearMap σ L L') :
    Submodule.span R' (Set.range (G.pointLineMap x)) = ⊤ := by
  let := pointAlgebra x R
  let := pointAlgebra x R'
  let S : Submodule R' (R' ⊗[R' ⊗[k] C.A₀] L'.M₀) :=
    Submodule.span R' (Set.range (G.pointLineMap x))
  change S = ⊤
  refine Submodule.eq_top_iff'.2 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add a b ha hb => exact S.add_mem ha hb
  | tmul r m =>
    have hm : m ∈ Submodule.span (R' ⊗[k] C.A₀) (Set.range G.map₀) :=
      G.span₀ ▸ Submodule.mem_top
    induction hm using Submodule.span_induction generalizing r with
    | zero => rw [TensorProduct.tmul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact S.add_mem (ha r) (hb r)
    | smul b a _ ha =>
      rw [← TensorProduct.smul_tmul]
      exact ha _
    | mem m hm =>
      obtain ⟨n, rfl⟩ := hm
      have h : σ 1 ⊗ₜ[R' ⊗[k] C.A₀] G.map₀ n ∈ S :=
        Submodule.subset_span ⟨(1 : R) ⊗ₜ[R ⊗[k] C.A₀] n, rfl⟩
      have h' := S.smul_mem r h
      rwa [TensorProduct.smul_tmul', map_one, smul_eq_mul, mul_one] at h'

end Bundle

end ClassicalLanglands.Picard.TwoChartCurve

namespace AlgebraicGeometry.LineBundleTensor.ChartFamily

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalLanglands.Picard

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] {F : E ⥤ Scheme.{u}}
  {H : CommAlgCat.{u} k ⥤ Eᵒᵖ} {C : TwoChartCurve k} (T : ChartFamily F H C) (x : C.A₀ →ₐ[k] k)

/-- **The lines at a point of the curve of the points of the stack of line bundles.** -/
def pointLines : RankOne.SemilinearLines (Pseudofunctor.Grothendieck.forget (points F H)) where
  line a := (T.pointBundle a).pointLine x
  invertible a := (T.pointBundle a).invertible_pointLine x
  map φ := (T.pointMap φ).pointLineMap x
  span_map φ := (T.pointMap φ).span_pointLineMap x

/-- **They compose strictly.** -/
theorem pointLines_map_comp {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b)
    (ψ : b ⟶ c) (t : (T.pointLines x).line a) :
    (T.pointLines x).map (φ ≫ ψ) t = (T.pointLines x).map ψ ((T.pointLines x).map φ t) := by
  let := TwoChartCurve.pointAlgebra x a.base
  let := TwoChartCurve.pointAlgebra x c.base
  induction (t : a.base ⊗[a.base ⊗[k] C.A₀] (T.pointBundle a).M₀)
    using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul r m =>
    refine congrArg ((ψ.base.hom (φ.base.hom r)) ⊗ₜ[c.base ⊗[k] C.A₀] ·) ?_
    refine (T.pointBundle c).injective₀ ?_
    rw [← (T.pointMap (φ ≫ ψ)).map_ι₀, T.pointMap_comp, (T.pointMap φ).map_ι₀,
      (T.pointMap ψ).map_ι₀]

end AlgebraicGeometry.LineBundleTensor.ChartFamily

end
