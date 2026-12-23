/-
The finite model of a scaled two-chart complex.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections

/-!
# The finite model of the scaled Čech complex of a bundle on two charts

On a two-chart curve a unit `g` of the overlap gives the scaled Čech map
`(v₀, v₁) ↦ g v₀| - v₁|` of the bundle of a comatrix of a family of torsors; for the ratio of the
fields dual to coordinates of the two charts it is the Čech map of the bundle tensored with
differentials. A finite free module completes it to a surjection, whose kernel is finite
projective and commutes with every change of the parameters.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.scaledCech`: the map.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.mapFree`: the image of the completion.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_scaledCech_model`: the model.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.surjective_scaledCech_coprod` and
  `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_scaledKerEquiv`: base change.
-/

noncomputable section

open Polynomial TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.DetCohomology (Lattice.exists_surjective_coprod Lattice.finite_projective_ker
  Lattice.IsChart)

universe u

namespace ClassicalLanglands.BunG

open HopfAlgebra (AffineTorsor)

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}

/-- A unit of the overlap as a unit over the parameters. -/
def overlapUnit (C : TwoChartCurve k) (R : Type u) [CommRing R] [Algebra k R] (g : C.Aˣ) :
    (R ⊗[k] C.A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A).toMonoidHom g

/-- Its value. -/
@[simp]
theorem val_overlapUnit (g : C.Aˣ) : (overlapUnit C R g : R ⊗[k] C.A) = 1 ⊗ₜ (g : C.A) :=
  rfl

/-- A chart composed with multiplication by a unit is a chart. -/
theorem _root_.ClassicalLanglands.DetCohomology.Lattice.IsChart.comp_commute {M₀ M : Type*}
    [AddCommGroup M₀] [Module R[X] M₀] [Module R M₀] [IsScalarTower R R[X] M₀] [AddCommGroup M]
    [Module R M] {t σ : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M} (h : Lattice.IsChart t ι) (hσ : Commute σ t) :
    Lattice.IsChart t (σ.toLinearMap.comp ι) where
  map_X p := by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h.map_X,
      ← LinearEquiv.mul_apply, hσ.eq]
  injective := σ.injective.comp h.injective
  exists_pow_mem m := by
    obtain ⟨j, p, hp⟩ := h.exists_pow_mem (σ.symm m)
    refine ⟨j, p, ?_⟩
    rw [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hp, ← LinearEquiv.mul_apply,
      (hσ.zpow_right (j : ℤ)).eq, LinearEquiv.mul_apply, σ.apply_symm_apply]

namespace TwoChartTorsor

variable (T : TwoChartTorsor H C R) (g : C.Aˣ)

variable (c) in
/-- The scaled Čech map `(v₀, v₁) ↦ g v₀| - v₁|`. -/
def scaledCech : T.P₀.rows c × T.P₁.rows c →ₗ[R] T.P.rows c :=
  ((T.shift c (overlapUnit C R g)).toLinearMap ∘ₗ T.ι₀.rowsRestrict c).coprod
    (-T.ι₁.rowsRestrict c)

/-- Its value. -/
theorem scaledCech_apply (x : T.P₀.rows c × T.P₁.rows c) :
    T.scaledCech c g x =
      (overlapUnit C R g : R ⊗[k] C.A) • T.ι₀.mapRows x.1 - T.ι₁.mapRows x.2 :=
  (sub_eq_add_neg _ _).symm

/-- **The model.** A finite free module completes the scaled Čech map to a surjection with finite
projective kernel. -/
theorem exists_scaledCech_model (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (a : ℕ) (ψ : (Fin a → R) →ₗ[R] T.P.rows c),
      Function.Surjective ((T.scaledCech c g).coprod ψ) ∧
        Module.Finite R (LinearMap.ker ((T.scaledCech c g).coprod ψ)) ∧
        Module.Projective R (LinearMap.ker ((T.scaledCech c g).coprod ψ)) := by
  have := T.projective_overlap hc
  obtain ⟨i, hi, hfin, hproj, h₀⟩ := T.chart₀ hc
  obtain ⟨i', hi', hfin', hproj', h₁⟩ := T.chartTwist hc 0
  have hcomm : Commute (T.shift c (overlapUnit C R g)) (T.shift c (C.coord R)) :=
    (Commute.all _ _).map _
  have h₀' := h₀.comp_commute hcomm
  obtain ⟨a, ψ, hψ⟩ := Lattice.exists_surjective_coprod h₀' h₁
  obtain ⟨hf, hp⟩ := Lattice.finite_projective_ker h₀' h₁ ψ hψ
  have he : T.scaledCech c g = ((T.shift c (overlapUnit C R g)).toLinearMap ∘ₗ
      T.ι₀.rowsRestrict c).coprod
      (-((T.shift c (C.coord R) ^ (0 : ℤ)).toLinearMap ∘ₗ T.ι₁.rowsRestrict c)) := by
    rw [zpow_zero]
    rfl
  exact ⟨a, ψ, he ▸ hψ, he ▸ hf, he ▸ hp⟩

variable {T g} {T' : TwoChartTorsor H C R'}

namespace Hom

variable [Algebra R R'] [IsScalarTower k R R']

/-- The completion of the scaled Čech map, carried along a map of families. -/
def mapFree (h : Hom (IsScalarTower.toAlgHom k R R') T T') {a : ℕ}
    (ψ : (Fin a → R) →ₗ[R] T.P.rows c) : (Fin a → R') →ₗ[R'] T'.P.rows c :=
  Fintype.linearCombination R' fun i ↦ h.homOverlap.mapRows (ψ (Pi.single i 1))

/-- Its values on a vector from the parameters. -/
theorem mapFree_comp (h : Hom (IsScalarTower.toAlgHom k R R') T T') {a : ℕ}
    (ψ : (Fin a → R) →ₗ[R] T.P.rows c) (w : Fin a → R) :
    h.mapFree ψ (fun i ↦ algebraMap R R' (w i)) = h.homOverlap.mapRows (ψ w) := by
  have hr : ∀ (r : R) (v : T.P.rows c),
      h.homOverlap.mapRows (r • v) = algebraMap R R' r • h.homOverlap.mapRows v := fun r v ↦ by
    refine (h.homOverlap.mapRows_smul _ v).trans ?_
    simp [Algebra.TensorProduct.algebraMap_apply]
    rfl
  conv_rhs => rw [pi_eq_sum_univ' w, map_sum, map_sum]
  refine (Fintype.linearCombination_apply R' _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul, hr]

omit [Algebra R R'] [IsScalarTower k R R'] in
/-- The scaled Čech maps commute with a map of families. -/
theorem scaledCech_mapPair {f : R →ₐ[k] R'} (h : Hom f T T')
    (x : T.P₀.rows c × T.P₁.rows c) :
    T'.scaledCech c g (h.mapPair x) = h.homOverlap.mapRows (T.scaledCech c g x) := by
  have e₀ : T'.ι₀.mapRows (h.hom₀.mapRows x.1) = h.homOverlap.mapRows (T.ι₀.mapRows x.1) :=
    Subtype.ext (funext fun j ↦ (DFunLike.congr_fun h.comm₀ _).symm)
  have e₁ : T'.ι₁.mapRows (h.hom₁.mapRows x.2) = h.homOverlap.mapRows (T.ι₁.mapRows x.2) :=
    Subtype.ext (funext fun j ↦ (DFunLike.congr_fun h.comm₁ _).symm)
  rw [scaledCech_apply, scaledCech_apply, map_sub, AffineTorsor.Hom.mapRows_smul]
  simp only [mapPair, LinearMap.prodMap_apply, e₀, e₁, val_overlapUnit,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

set_option maxHeartbeats 400000 in -- unifying the module structures on the rows is slow
/-- The completed scaled Čech map of a base-changed family is the extension of scalars. -/
theorem exists_scaledCechEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) {a : ℕ} (ψ : (Fin a → R) →ₗ[R] T.P.rows c) :
    ∃ (e : R' ⊗[R] ((T.P₀.rows c × T.P₁.rows c) × (Fin a → R)) ≃ₗ[R']
        (T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R'))
      (e' : R' ⊗[R] T.P.rows c ≃ₗ[R'] T'.P.rows c),
      (∀ s x, e (s ⊗ₜ x) =
        (T'.baseSMul c s (h.mapPair x.1), fun i ↦ s * algebraMap R R' (x.2 i))) ∧
        ∀ z, (T'.scaledCech c g).coprod (h.mapFree ψ) (e z) =
          e' (((T.scaledCech c g).coprod ψ).baseChange R' z) := by
  classical
  obtain ⟨e₀, he₀⟩ := h.hom₀.exists_rowsEquiv hc
  obtain ⟨e₁, he₁⟩ := h.hom₁.exists_rowsEquiv hc
  obtain ⟨e', he'⟩ := h.homOverlap.exists_rowsEquiv hc
  have he : ∀ s x, (TensorProduct.prodRight R R' R' _ _ ≪≫ₗ
      (TensorProduct.prodRight R R' R' _ _ ≪≫ₗ e₀.prodCongr e₁).prodCongr
        (TensorProduct.piScalarRight R R' R' (Fin a))) (s ⊗ₜ x) =
      (T'.baseSMul c s (h.mapPair x.1), fun i ↦ s * algebraMap R R' (x.2 i)) := fun s x ↦ by
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp [he₀, he₁, baseSMul, mapPair]
    · simp [Algebra.smul_def, mul_comm]
  refine ⟨_, e', he, fun z ↦ ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    rw [he, LinearMap.baseChange_tmul, he', LinearMap.coprod_apply, LinearMap.coprod_apply,
      map_add, smul_add, ← scaledCech_mapPair, ← mapFree_comp,
      show (fun i ↦ s * algebraMap R R' (x.2 i)) = s • fun i ↦ algebraMap R R' (x.2 i) from rfl,
      map_smul]
    refine congrArg₂ (· + ·) ?_ rfl
    exact map_smul (T'.scaledCech c g) s (h.mapPair x.1)

/-- Surjectivity of the completed map is stable under change of parameters. -/
theorem surjective_scaledCech_coprod (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) {a : ℕ} {ψ : (Fin a → R) →ₗ[R] T.P.rows c}
    (hψ : Function.Surjective ((T.scaledCech c g).coprod ψ)) :
    Function.Surjective ((T'.scaledCech c g).coprod (h.mapFree ψ)) := fun y ↦ by
  obtain ⟨e, e', -, hde⟩ := exists_scaledCechEquiv (g := g) h hc ψ
  obtain ⟨z, hz⟩ := LinearMap.lTensor_surjective R' hψ (e'.symm y)
  exact ⟨e z, (hde z).trans ((congrArg e' hz).trans (e'.apply_symm_apply y))⟩

set_option maxHeartbeats 1000000 in -- unifying the module structures on the rows is slow
/-- **The kernel of the completed map commutes with change of parameters.** -/
theorem exists_scaledKerEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) {a : ℕ} {ψ : (Fin a → R) →ₗ[R] T.P.rows c}
    (hψ : Function.Surjective ((T.scaledCech c g).coprod ψ)) :
    ∃ e : R' ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod ψ) ≃ₗ[R']
        LinearMap.ker ((T'.scaledCech c g).coprod (h.mapFree ψ)),
      ∀ s x, (e (s ⊗ₜ x)).1 =
        (T'.baseSMul c s (h.mapPair x.1.1), fun i ↦ s * algebraMap R R' (x.1.2 i)) := by
  have := T.projective_overlap hc
  obtain ⟨e, e', he, hde⟩ := exists_scaledCechEquiv (g := g) h hc ψ
  obtain ⟨eK, heK⟩ := LinearMap.exists_kerBaseChangeEquiv hψ e e' hde
  exact ⟨eK, fun s x ↦ (heK s x).trans (he s x.1)⟩

end Hom

end TwoChartTorsor

end ClassicalLanglands.BunG

end
