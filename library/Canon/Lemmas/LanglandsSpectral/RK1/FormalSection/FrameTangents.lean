import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.TangentFrame
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FrameDifferential
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# A tangent frame with the tangent vectors of an invariant frame

A group scheme locally of finite type over a field has an invariant frame of vector fields and a
tangent frame of a Noetherian chart at the unit with the same tangent vectors: a basis of the
cotangent space gives both.

## Main results

* `LanglandsSpectral.exists_tangentFrame_invariantFrame`: the two frames.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry
open scoped MonObj DualNumber TensorProduct

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

section Cotangent

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra B k] [IsScalarTower k B k]

/-- The differentials at a rational point are those of functions. -/
theorem exists_eq_tmul_D (w : k ⊗[B] Ω[B⁄k]) :
    ∃ x : B, algebraMap B k x = 0 ∧ 1 ⊗ₜ KaehlerDifferential.D k B x = w := by
  let π : B →ₗ[k] k ⊗[B] Ω[B⁄k] :=
    ((TensorProduct.mk B k Ω[B⁄k] 1).compDer (KaehlerDifferential.D k B)).toLinearMap
  have hπ : ∀ (c : k) (x : B), π (x - algebraMap k B c) = π x := fun c x => by
    have : π (algebraMap k B c) = 0 := by simp [π]
    rw [map_sub, this, sub_zero]
  suffices h : w ∈ LinearMap.range π by
    obtain ⟨x, rfl⟩ := h
    refine ⟨x - algebraMap k B (algebraMap B k x), ?_, hπ _ x⟩
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    simp
  induction w using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add w w' hw hw' => exact add_mem hw hw'
  | tmul c v =>
    have hv : v ∈ Submodule.span B (Set.range (KaehlerDifferential.D k B)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    have e : c ⊗ₜ[B] v = c • (1 : k) ⊗ₜ[B] v := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e]
    refine Submodule.smul_mem _ c ?_
    clear e
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      exact ⟨x, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add v v' _ _ hv hv' => rw [TensorProduct.tmul_add]; exact add_mem hv hv'
    | smul b v _ hv =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul k b]
      exact Submodule.smul_mem _ _ hv

variable {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B] Ω[B⁄k]))

/-- A function vanishing with its differential at a rational point lies in the square of the
ideal of the point. -/
theorem mem_sq_of_cotangentCoord_eq_zero {y : B} (hy : algebraMap B k y = 0)
    (h : ∀ i, cotangentCoord b i y = 0) : y ∈ RingHom.ker (algebraMap B k) ^ 2 := by
  let m := RingHom.ker (algebraMap B k)
  let N : Submodule k B := (m ^ 2).restrictScalars k ⊔ k ∙ (1 : B)
  let π : B →ₗ[k] B ⧸ N := N.mkQ
  let : Module B (B ⧸ N) := Module.compHom _ (algebraMap B k)
  have : IsScalarTower B k (B ⧸ N) := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k B (B ⧸ N) := .of_algebraMap_smul fun r q => by
    change algebraMap B k (algebraMap k B r) • q = r • q
    rw [← IsScalarTower.algebraMap_apply]
    simp
  have hπ : ∀ c, π (algebraMap k B c) = 0 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show π 1 = 0 from
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self 1)), smul_zero]
  have hsub : ∀ x, x - algebraMap k B (algebraMap B k x) ∈ m := fun x => by
    rw [RingHom.mem_ker, map_sub, ← IsScalarTower.algebraMap_apply]
    simp
  let d : Derivation k B (B ⧸ N) := Derivation.mk' π fun x z => by
    have hsq : π ((x - algebraMap k B (algebraMap B k x)) *
        (z - algebraMap k B (algebraMap B k z))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (by
        rw [Submodule.restrictScalars_mem, pow_two]
        exact Ideal.mul_mem_mul (hsub x) (hsub z)))
    have e : x * z = (x - algebraMap k B (algebraMap B k x)) *
        (z - algebraMap k B (algebraMap B k z)) + algebraMap B k x • z + algebraMap B k z • x -
          algebraMap k B (algebraMap B k x * algebraMap B k z) := by
      rw [map_mul, Algebra.smul_def, Algebra.smul_def]
      ring
    change π (x * z) = algebraMap B k x • π z + algebraMap B k z • π x
    rw [e, map_sub, map_add, map_add, hsq, hπ, map_smul, map_smul, sub_zero, zero_add]
  obtain ⟨q, hq⟩ := (cotangentCoord_sum_bijective b (B ⧸ N)).2 d
  have hπy : π y = 0 := by
    refine (DFunLike.congr_fun hq y).symm.trans ?_
    rw [derivation_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    change LinearMap.toSpanSingleton k _ (q i) (cotangentCoord b i y) = 0
    rw [h i, map_zero]
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 hπy)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [Submodule.restrictScalars_mem] at hu
  have hc : c = 0 := by
    have hu0 : algebraMap B k u = 0 := Ideal.pow_le_self two_ne_zero hu
    rw [← huw, map_add, hu0, zero_add, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply] at hy
    simpa using hy
  rw [hc, zero_smul, add_zero] at huw
  exact huw ▸ hu

end Cotangent

section Chart

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k] [IsScalarTower k B₀ k] {n : ℕ}
  (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k])) {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ A) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

/-- **The chart of an invariant frame has a tangent frame with the same tangent vectors.** -/
theorem exists_tangentFrame_cotangentFrame :
    ∃ (χ : UnitChart A B₀) (G : TangentFrame χ n),
      ∀ i, algHomEquivSpec (G.tangent i) ≫ χ.map = ((cotangentFrame b j₀ h₀).tangent i).1 := by
  let χ : UnitChart A B₀ :=
    { map := j₀, isOpenImmersion := ‹_›, unit := IsScalarTower.toAlgHom k B₀ k, unit_map := h₀ }
  choose c hc₀ hc using fun j => exists_eq_tmul_D (b j)
  have hcc : ∀ i j, cotangentCoord b i (c j) = if i = j then 1 else 0 := fun i j => by
    change b.coord i (1 ⊗ₜ KaehlerDifferential.D k _ (c j)) = _
    rw [hc, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  let G : TangentFrame χ n :=
    { coordinate := c
      unit_coordinate := hc₀
      tangent := fun i => derivationLift (A := k) (cotangentCoord b i)
      fst_tangent := fun i x => by simp [derivationLift]; rfl
      snd_tangent_coordinate := fun i j => by
        rw [← hcc i j]
        simp [derivationLift]
      sub_mem := fun x => by
        refine mem_sq_of_cotangentCoord_eq_zero b ?_ fun i => ?_
        · simp only [map_sub, map_sum, ← IsScalarTower.algebraMap_apply]
          simp [hc₀, Algebra.smul_def, χ]
        · simp [derivationLift, hcc] }
  exact ⟨χ, G, fun i => rfl⟩

end Chart

attribute [local instance] sectionsAlgebra

/-- **An invariant frame and a tangent frame with the same tangent vectors.** -/
theorem exists_tangentFrame_invariantFrame (A : Over (Spec (CommRingCat.of k))) [GrpObj A]
    [LocallyOfFiniteType A.hom] :
    ∃ (B : CommAlgCat.{u} k) (_ : IsNoetherianRing B) (F : InvariantFrame A) (χ : UnitChart A B)
      (G : TangentFrame χ F.rank),
      ∀ i, algHomEquivSpec (G.tangent i) ≫ χ.map = (F.tangent i).1 := by
  obtain ⟨U₀, hU₀, ε₀, n, hb, hε⟩ := exists_cotangentChart (G := A)
  let := ε₀.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(A.left, U₀) k :=
    IsScalarTower.of_algebraMap_eq' ε₀.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(A.left, U₀))) ⟶ A :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(A.left, U₀) j₀ = 1 := hε
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsNoetherianRing Γ(A.left, U₀) :=
    IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  obtain ⟨χ, G, hG⟩ := exists_tangentFrame_cotangentFrame b j₀ h₀
  exact ⟨CommAlgCat.of k Γ(A.left, U₀), this, cotangentFrame b j₀ h₀, χ, G, hG⟩

end LanglandsSpectral

end
