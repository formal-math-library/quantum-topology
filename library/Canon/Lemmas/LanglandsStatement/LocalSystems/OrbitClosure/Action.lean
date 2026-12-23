/-
The action of the group on the closure of an equivariant family.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Closure

/-!
# The action of the group on the closure of a family

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_action_closureRing`: the group acts on the
  functions on the closure of an equivariant family.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsEquivariant.of_injective`: equivariance may be checked
  over a larger ring.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

open LanglandsStatement.OrbitClosure

variable {k H R P Q J W : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing P] [Algebra k P] [CommRing Q] [Algebra k Q] [Algebra R Q]
  [IsScalarTower k R Q] [CommRing J] [Algebra k J] [Algebra R J] [IsScalarTower k R J]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {w : C.A →ₐ[k] k} {f : Q →ₐ[R] J} {g : P →ₐ[k] J}
  {T : TwoChartTorsor H C Q} {U : TwoChartTorsor H C P} {V : TwoChartTorsor H C J}
  {DT : T.Connection F} {DU : U.Connection F} {DV : V.Connection F}
  {a : Hom (f.restrictScalars k) T V} {v : Hom g U V} {φ : T.FrameAt w} {φV : V.FrameAt w}

/-- **The group acts on the closure** of an equivariant family. -/
theorem exists_action_closureRing (h : IsUniversalPair a v DT DU DV) (hφ : a.CarriesFrame φ φV)
    {ρ : Q →ₐ[R] Q ⊗[k] H} (hρ : IsEquivariant (ρ.restrictScalars k) DT φ) :
    ∃ σ : closureRing f v φV →ₐ[R] closureRing f v φV ⊗[k] H,
      ∀ b, Algebra.TensorProduct.map (closureRing f v φV).val (AlgHom.id k H) (σ b) = ρ b := by
  obtain ⟨σ, hσf, -, hσ⟩ := h.exists_action hφ hρ
  let Λ : R ⊗[k] U.P.A →ₐ[R] J := coverMap v φV
  have hσ' (r : R) : σ (algebraMap R J r) = algebraMap R J r ⊗ₜ 1 := by
    have := DFunLike.congr_fun hσf (algebraMap R Q r)
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.commutes] at this
    rw [this, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul]
    simp
  have hΛ (z : R ⊗[k] U.P.A) : σ (Λ z) ∈ (baseMap H Λ.range.val).range := by
    induction z with
    | zero => simp only [map_zero, zero_mem]
    | add y z hy hz => simpa only [map_add] using add_mem hy hz
    | tmul r x =>
      rw [show Λ (r ⊗ₜ x) = algebraMap R J r * φV.toAlgHom (v.map x) from
        Algebra.TensorProduct.lift_tmul _ _ _ _ _, map_mul, hσ, hσ']
      refine mul_mem ⟨⟨_, r ⊗ₜ 1, ?_⟩ ⊗ₜ 1, rfl⟩ ?_
      · simp [Λ]
      · generalize U.P.coaction.coact x = z
        induction z with
        | zero => simp only [map_zero, zero_mem]
        | add y z hy hz => simpa only [map_add] using add_mem hy hz
        | tmul y z => exact ⟨⟨φV.toAlgHom (v.map y), 1 ⊗ₜ y, by simp [Λ]⟩ ⊗ₜ z, rfl⟩
  let i : closureRing f v φV ⊗[k] H →ₐ[R] Q ⊗[k] H :=
    Algebra.TensorProduct.map (closureRing f v φV).val (AlgHom.id k H)
  have hi : Function.Injective i := Module.Flat.rTensor_preserves_injective_linearMap (M := H)
    ((closureRing f v φV).val.restrictScalars k).toLinearMap Subtype.val_injective
  have hmem (b : closureRing f v φV) : ρ b ∈ i.range := by
    obtain ⟨⟨_, z, rfl⟩, hz⟩ := b.2
    refine mem_range_baseMap_val (A := H) ?_
    have := hΛ z
    rw [show Λ z = f b from hz] at this
    exact (DFunLike.congr_fun hσf (b : Q)) ▸ this
  let e := AlgEquiv.ofInjective i hi
  exact ⟨e.symm.toAlgHom.comp ((ρ.comp (closureRing f v φV).val).codRestrict i.range hmem),
    fun b ↦ congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem b⟩)⟩

/-- **Framed families are equivariant** if they become so over a larger ring. -/
theorem IsEquivariant.of_injective [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    {B : Type u} [CommRing B] [Algebra k B] [IsNoetherianRing B] (hF : F.IsDual) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {χ : B →ₐ[k] Q} (hχ : Function.Injective χ)
    {N : TwoChartTorsor H C B} {i : Hom χ N T} {DN : N.Connection F} {φN : N.FrameAt w}
    (hD : i.Carries DN DT) (hφ : i.CarriesFrame φN φ) {σ : B →ₐ[k] B ⊗[k] H}
    {ρ : Q →ₐ[k] Q ⊗[k] H}
    (hσ : ρ.comp χ = (Algebra.TensorProduct.map χ (AlgHom.id k H)).comp σ)
    (hρ : IsEquivariant ρ DT φ) : IsEquivariant σ DN φN := by
  obtain ⟨T₂, D₂, φ₂, c, e, hc, he, hcφ, heφ⟩ := hρ
  obtain ⟨N₂, DN₂, φN₂, n, hn, hnφ⟩ := exists_isTwist DN φN
  obtain ⟨i₂, hi₂⟩ := n.exists_factor (χ := Algebra.TensorProduct.map χ (AlgHom.id k H))
    (AlgHom.ext fun x ↦ by simp) (c.comp i)
  have hinj : Function.Injective (Algebra.TensorProduct.map χ (AlgHom.id k H)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := H) χ.toLinearMap hχ
  obtain ⟨m, -, hm, hmφ⟩ := Hom.exists_lift_of_frame hF hμ (h := i₂) (c := e.comp i) hinj hσ
    (hn.of_comp hi₂ (hc.comp hD)) (hφ.of_isTwist hnφ hcφ hi₂) (he.comp hD) (heφ.comp hφ)
  exact ⟨N₂, DN₂, φN₂, n, m, hn, hm, hnφ, hmφ⟩

end ClassicalLanglands.BunG.TwoChartTorsor
