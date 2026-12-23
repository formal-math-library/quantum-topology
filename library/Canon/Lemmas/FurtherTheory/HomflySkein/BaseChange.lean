/-
Change of coefficients in the framed HOMFLY-PT skein category of all framed point sets.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.PointSkein
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Change of coefficients

The three local relations are defined over every commutative ring `R`, and the skein relations over
a field `k` with parameters from `R` are the skein relations over `R` with their coefficients read
in `k`.  So the morphisms over `k` are the morphisms over `R` with the coefficients extended.

## Main statements

* `FurtherTheory.HomflySkein.exists_presentedEquiv`: base change of a module given by generators and
  relations.
* `FurtherTheory.HomflySkein.exists_baseChange`: base change of the morphisms between framed point
  sets.
-/

open CategoryTheory TangleB TensorProduct

universe w w'

noncomputable section

namespace FurtherTheory.HomflySkein

variable {R : Type w'} [CommRing R] (k : Type w) [Field k] [Algebra R k]

/-- **Base change of a module given by generators and relations.** -/
theorem exists_presentedEquiv {α : Type*} (S : Set (α →₀ R)) :
    ∃ e : k ⊗[R] ((α →₀ R) ⧸ Submodule.span R S) ≃ₗ[k]
        (α →₀ k) ⧸ Submodule.span k (Finsupp.mapRange.linearMap (Algebra.linearMap R k) '' S),
      ∀ a, e (1 ⊗ₜ Submodule.Quotient.mk (Finsupp.single a 1)) =
        Submodule.Quotient.mk (Finsupp.single a 1) := by
  set φ : (α →₀ R) →ₗ[R] (α →₀ k) := Finsupp.mapRange.linearMap (Algebra.linearMap R k) with hφ
  let N := Submodule.span R S
  let N' := Submodule.span k (φ '' S)
  have ha : N ≤ LinearMap.ker ((N'.mkQ.restrictScalars R).comp φ) :=
    Submodule.span_le.2 fun f hf => (Submodule.Quotient.mk_eq_zero N').2
      (Submodule.subset_span ⟨f, hf, rfl⟩)
  let b : (α →₀ k) →ₗ[k] k ⊗[R] ((α →₀ R) ⧸ N) :=
    Finsupp.linearCombination k fun a => 1 ⊗ₜ N.mkQ (Finsupp.single a 1)
  have hs : ∀ (a : α) (r : R), φ (Finsupp.single a r) = Finsupp.single a (algebraMap R k r) :=
    fun a r => Finsupp.mapRange_single (hf := map_zero _)
  have hbs : ∀ (a : α) (c : k), b (Finsupp.single a c) = c ⊗ₜ N.mkQ (Finsupp.single a 1) :=
    fun a c => by
      rw [Finsupp.linearCombination_single, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hab : ∀ g, b (φ g) = 1 ⊗ₜ N.mkQ g := fun g => by
    induction g using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, TensorProduct.tmul_zero]
    | add g g' h h' => rw [map_add, map_add, h, h', map_add, TensorProduct.tmul_add]
    | single a r =>
      rw [hs, hbs, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← map_smul,
        Finsupp.smul_single_one]
  have hb : N' ≤ LinearMap.ker b := Submodule.span_le.2 fun f hf => by
    obtain ⟨g, hg, rfl⟩ := hf
    exact (hab g).trans ((congrArg _ ((Submodule.Quotient.mk_eq_zero N).2
      (Submodule.subset_span hg))).trans (TensorProduct.tmul_zero _ _))
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.liftBaseChange k (N.liftQ _ ha)) (N'.liftQ b hb) ?_ ?_,
    fun a => ?_⟩
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun a c => ?_)
    show LinearMap.liftBaseChange k (N.liftQ _ ha) (b (Finsupp.single a c)) = _
    rw [hbs, LinearMap.liftBaseChange_tmul]
    show c • N'.mkQ (φ (Finsupp.single a 1)) = N'.mkQ (Finsupp.single a c)
    rw [hs, map_one, ← map_smul, Finsupp.smul_single_one]
  · refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring
      (Submodule.linearMap_qext _ (LinearMap.ext fun g => ?_)))
    show N'.liftQ b hb (LinearMap.liftBaseChange k (N.liftQ _ ha) (1 ⊗ₜ N.mkQ g)) =
      1 ⊗ₜ N.mkQ g
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact hab g
  · show LinearMap.liftBaseChange k (N.liftQ _ ha) (1 ⊗ₜ N.mkQ (Finsupp.single a 1)) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    show N'.mkQ (φ (Finsupp.single a 1)) = N'.mkQ (Finsupp.single a 1)
    rw [hs, map_one]

variable (x v : Rˣ) (z δ : R)

/-- A unit of the ring as a unit of the field. -/
abbrev toUnit (x : Rˣ) : kˣ := Units.map (algebraMap R k).toMonoidHom x

/-- The local relations with parameters in the ring are those over the ring. -/
theorem localRelation_map_iff {u w : List Bool} {n : ℕ} {c : Fin n → k}
    {t : Fin n → (FT.of u ⟶ FT.of w)} :
    LocalRelation (toUnit k x) (toUnit k v) (algebraMap R k z) (algebraMap R k δ) c t ↔
      ∃ c', LocalRelation x v z δ c' t ∧ algebraMap R k ∘ c' = c := by
  have h₁ : algebraMap R k ∘ ![↑x⁻¹, -x, -z] =
      ![↑(toUnit k x)⁻¹, -(toUnit k x : k), -algebraMap R k z] := by
    ext i
    fin_cases i <;> simp
  have h₂ : algebraMap R k ∘ ![1, -(x * ↑v⁻¹)] =
      ![1, -((toUnit k x : k) * ↑(toUnit k v)⁻¹)] := by
    ext i
    fin_cases i <;> simp
  have h₃ : algebraMap R k ∘ ![1, -δ] = ![1, -algebraMap R k δ] := by
    ext i
    fin_cases i <;> simp
  constructor
  · rintro (_ | _ | _)
    exacts [⟨_, .crossing, h₁⟩, ⟨_, .kink, h₂⟩, ⟨_, .circle, h₃⟩]
  · rintro ⟨c', h, rfl⟩
    cases h with
    | crossing => exact h₁ ▸ .crossing
    | kink => exact h₂ ▸ .kink
    | circle => exact h₃ ▸ .circle

variable (R) in
/-- The morphisms between framed point sets are the combinations of framed tangles modulo the skein
relations. -/
def homEquiv (A B : PointTangles) :
    (((⟨A⟩ : FreeLinear R PointTangles) ⟶ ⟨B⟩) ⧸ Submodule.span R
      {h : (⟨A⟩ : FreeLinear R PointTangles) ⟶ ⟨B⟩ | CubeRelation x v z δ h}) ≃ₗ[R]
        ((pointClass R x v z δ).obj A ⟶ (pointClass R x v z δ).obj B) :=
  let F : ((⟨A⟩ : FreeLinear R PointTangles) ⟶ ⟨B⟩) →ₗ[R]
      ((pointClass R x v z δ).obj A ⟶ (pointClass R x v z δ).obj B) :=
    (Quotient.functor (pointSkeinRel x v z δ)).mapLinearMap R
  (Submodule.quotEquivOfEq _ _ (Submodule.ext fun f => (functor_map_eq_zero_iff f).symm)).trans
    (F.quotKerEquivOfSurjective (Quotient.functor _).map_surjective)

/-- The skein relations with parameters in the ring are those over the ring. -/
theorem image_cubeRelation (A B : PointTangles) :
    Finsupp.mapRange.linearMap (Algebra.linearMap R k) ''
        {h : (⟨A⟩ : FreeLinear R PointTangles) ⟶ ⟨B⟩ | CubeRelation x v z δ h} =
      {h : (⟨A⟩ : FreeLinear k PointTangles) ⟶ ⟨B⟩ | CubeRelation (toUnit k x) (toUnit k v)
        (algebraMap R k z) (algebraMap R k δ) h} := by
  have hs : ∀ {n : ℕ} (c : Fin n → R) (T : Fin n → (A ⟶ B)),
      Finsupp.mapRange.linearMap (Algebra.linearMap R k)
        (∑ i, c i • FreeLinear.single (T i) : (⟨A⟩ : FreeLinear R PointTangles) ⟶ ⟨B⟩) =
        (∑ i, (algebraMap R k ∘ c) i • FreeLinear.single (T i) :
          (⟨A⟩ : FreeLinear k PointTangles) ⟶ ⟨B⟩) := fun c T => by
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_smul _ _ _).trans ?_
    have e : Finsupp.mapRange.linearMap (Algebra.linearMap R k) (Finsupp.single (T i) (1 : R)) =
        Finsupp.single (T i) (1 : k) :=
      (Finsupp.mapRange_single (hf := map_zero _)).trans (congrArg _ (map_one (algebraMap R k)))
    exact (congrArg _ e).trans (algebraMap_smul k (c i) _).symm
  ext f
  constructor
  · rintro ⟨_, ⟨h, hT⟩, rfl⟩
    exact hs _ _ ▸ .mk ((localRelation_map_iff k x v z δ).2 ⟨_, h, rfl⟩) hT
  · rintro ⟨h, hT⟩
    obtain ⟨c, hc, rfl⟩ := (localRelation_map_iff k x v z δ).1 h
    exact ⟨_, .mk hc hT, hs _ _⟩

/-- **Change of coefficients.** The morphisms between framed point sets over a field are those over
a ring under it, with the coefficients extended. -/
theorem exists_baseChange (A B : PointTangles) :
    let F := pointClass R x v z δ
    let G := pointClass k (toUnit k x) (toUnit k v) (algebraMap R k z) (algebraMap R k δ)
    ∃ e : k ⊗[R] (F.obj A ⟶ F.obj B) ≃ₗ[k] (G.obj A ⟶ G.obj B),
      ∀ T : A ⟶ B, e (1 ⊗ₜ F.map T) = G.map T := by
  intro F G
  have key := exists_presentedEquiv k
    {h : (⟨A⟩ : FreeLinear R PointTangles) ⟶ ⟨B⟩ | CubeRelation x v z δ h}
  rw [image_cubeRelation] at key
  obtain ⟨e, he⟩ := key
  refine ⟨((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k k)
    (homEquiv R x v z δ A B).symm).trans e).trans (homEquiv k _ _ _ _ A B), fun T => ?_⟩
  have h : (homEquiv R x v z δ A B).symm (F.map T) = Submodule.Quotient.mk (Finsupp.single T 1) :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, h]
  exact congrArg _ (he T)

end FurtherTheory.HomflySkein

end
