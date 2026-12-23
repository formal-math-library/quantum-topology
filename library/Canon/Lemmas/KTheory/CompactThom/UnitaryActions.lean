/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.JonesRep.UnitaryExp
import Canon.Lemmas.KTheory.CompactThom.ThomOrbit
import Canon.Lemmas.KTheory.CompactThom.UnitaryThom
import Canon.Lemmas.FurtherNotions.SpinorUniqueness

/-!
# The Thom isomorphism of a compact group that acts by unitary matrices

The pairs of a unitary map of the spinors and one of the space that respect Clifford multiplication
form a compact group, which maps onto the unitary group of the space.  The group of a module of
spinors maps to it, so its Thom isomorphism follows from that of the product of both groups.

## Main definitions

* `KTheory.SpinorModule.symmetries`: the compatible pairs.

## Main results

* `KTheory.SpinorModule.symmetries_surjective`: each unitary map of the space lifts.
* `KTheory.SpinorModule.thomHom_bijective_of_unitary`: the Thom isomorphism.
-/

noncomputable section

open Matrix Topology

namespace KTheory

namespace CompactThom

/-- Unitary matrices have unitary square roots. -/
theorem exists_unitary_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Matrix.unitaryGroup ι ℂ) : ∃ r : Matrix.unitaryGroup ι ℂ, r * r = u := by
  obtain ⟨U, θ, hU, hU', hu⟩ := JonesRep.exists_unitary_diagonalization u.2
  let D : Matrix ι ι ℂ := diagonal fun j => Complex.exp ((θ j / 2 : ℝ) * Complex.I)
  have hD : D * star D = 1 := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  refine ⟨⟨U * D * star U, mem_unitaryGroup_iff.2 ?_⟩, Subtype.ext ?_⟩
  · rw [star_mul, star_mul, star_star]
    calc U * D * star U * (U * (star D * star U))
        = U * D * (star U * U) * star D * star U := by simp only [mul_assoc]
      _ = U * (D * star D) * star U := by rw [hU', mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hD, mul_one, hU]
  · rw [UnitaryGroup.mul_val, hu]
    calc U * D * star U * (U * D * star U)
        = U * D * (star U * U) * D * star U := by simp only [mul_assoc]
      _ = U * (D * D) * star U := by rw [hU', mul_one]; simp only [mul_assoc]
      _ = _ := by
        rw [diagonal_mul_diagonal]
        congr 3
        funext j
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {N : ℕ}
  (e : V ≃L[ℝ] (Fin N → ℂ))

/-- The action of the unitary group in complex coordinates. -/
@[reducible]
def coordinateAction : MulAction (Matrix.unitaryGroup (Fin N) ℂ) V where
  smul u v := e.symm (u.val *ᵥ e v)
  one_smul v := by
    show e.symm ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ e v) = v
    rw [one_mulVec, e.symm_apply_apply]
  mul_smul u u' v := by
    show e.symm ((u.val * u'.val) *ᵥ e v) = e.symm (u.val *ᵥ e (e.symm (u'.val *ᵥ e v)))
    rw [e.apply_symm_apply, mulVec_mulVec]

end CompactThom

namespace SpinorModule

open CompactThom

section symmetries

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q) {N : ℕ}
  (e : V ≃L[ℝ] (Fin N → ℂ))

/-- The pairs of a unitary map of the spinors and one of the space that are compatible. -/
def symmetries : Subgroup (Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ × Matrix.unitaryGroup (Fin N) ℂ) :=
  letI := coordinateAction e
  { carrier := {p | SemiconjBy p.1.val S.evenProj S.evenProj ∧
      ∀ v, SemiconjBy p.1.val (S.clifford v) (S.clifford (p.2 • v))}
    one_mem' := ⟨SemiconjBy.one_left _, fun v => by
      rw [Prod.snd_one, one_smul]
      exact SemiconjBy.one_left _⟩
    mul_mem' := fun ha hb => ⟨ha.1.mul_left hb.1, fun v => by
      rw [Prod.snd_mul, mul_smul]
      exact (ha.2 _).mul_left (hb.2 v)⟩
    inv_mem' := fun {a} ha => by
      have key : ∀ x y, SemiconjBy a.1.val x y → SemiconjBy (a⁻¹).1.val y x := fun x y h =>
        SemiconjBy.units_inv_symm_left (a := Unitary.toUnits a.1) h
      refine ⟨key _ _ ha.1, fun v => key _ _ ?_⟩
      have h := ha.2 (a.2⁻¹ • v)
      rwa [smul_inv_smul] at h }

variable {e}

/-- A unitary map of the space lifts to the spinors, up to the sign of the grading. -/
theorem exists_semiconjBy (hq : ∀ v, q v = linesNorm (e v)) (r : Matrix.unitaryGroup (Fin N) ℂ) :
    letI := coordinateAction e
    ∃ (w : Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ) (σ : ℤˣ),
      (S.evenProj - S.oddProj) * w.val = ((σ : ℤ) : ℂ) • (w.val * (S.evenProj - S.oddProj)) ∧
      ∀ v, SemiconjBy w.val (S.clifford v) (S.clifford (r • v)) := by
  let _ := coordinateAction e
  let ρ : V →ₗ[ℝ] V := e.symm.toLinearMap ∘ₗ (r.val.mulVecLin.restrictScalars ℝ) ∘ₗ e.toLinearMap
  have hρ : ∀ v, ρ v = r • v := fun v => rfl
  let S₁ : SpinorModule (⊥ : Subgroup G) V q :=
    S.comap (⊥ : Subgroup G).subtype continuous_subtype_val fun _ _ => rfl
  let S₂ : SpinorModule (⊥ : Subgroup G) V q :=
    { S₁ with
      clifford := S.clifford ∘ₗ ρ
      continuous_clifford := S.continuous_clifford.comp (e.symm.continuous.comp
        ((continuous_const.matrix_mulVec continuous_id).comp e.continuous))
      clifford_odd := fun v => S.clifford_odd (ρ v)
      clifford_conjTranspose := fun v => S.clifford_conjTranspose (ρ v)
      clifford_mul_self := fun v => by
        refine (S.clifford_mul_self (ρ v)).trans ?_
        rw [hq, hq, hρ, show e (r • v) = r.val *ᵥ e v from e.apply_symm_apply _,
          linesNorm_mulVec r.2]
        rfl
      rep_clifford := fun g v => by
        obtain rfl : g = 1 := Subsingleton.elim _ _
        rw [map_one, one_smul, one_mul, mul_one] }
  obtain ⟨U, σ, χ, h₁, h₂, -, hc, hE, -⟩ := FurtherNotions.exists_unitary_of_spinorModules S₁ S₂
  exact ⟨⟨U, mem_unitaryGroup_iff.2 h₂⟩, σ, hE, fun v => (hc v).symm⟩

/-- **Each unitary map of the space lifts to the spinors.** -/
theorem symmetries_surjective (hq : ∀ v, q v = linesNorm (e v))
    (u : Matrix.unitaryGroup (Fin N) ℂ) : ∃ p ∈ S.symmetries e, p.2 = u := by
  let _ := coordinateAction e
  obtain ⟨r, rfl⟩ := exists_unitary_mul_self u
  obtain ⟨w, σ, hE, hc⟩ := S.exists_semiconjBy hq r
  refine ⟨(w * w, r * r), ⟨?_, fun v => ?_⟩, rfl⟩
  · have h : Commute (w.val * w.val) (S.evenProj - S.oddProj) := by
      have hσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
      refine Eq.symm ?_
      rw [← mul_assoc, hE, smul_mul_assoc, mul_assoc, hE, mul_smul_comm, smul_smul, hσ, one_smul,
        mul_assoc]
    have h' : S.evenProj = (1 / 2 : ℂ) • (1 + (S.evenProj - S.oddProj)) := by
      rw [← S.oddProj_mul_self.2.2.2.2]
      module
    rw [h']
    exact ((Commute.one_right _).add_right h).smul_right _
  · rw [show (w * w, r * r).2 • v = r • r • v from mul_smul r r v]
    exact (hc _).mul_left (hc v)

/-- The compatible pairs form a closed set. -/
theorem isClosed_symmetries : IsClosed {p | p ∈ S.symmetries e} := by
  have h₁ : Continuous fun p : Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ ×
      Matrix.unitaryGroup (Fin N) ℂ => p.1.val := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous fun p : Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ ×
      Matrix.unitaryGroup (Fin N) ℂ => p.2.val := continuous_subtype_val.comp continuous_snd
  have h₃ : {p | p ∈ S.symmetries e} =
      {p | p.1.val * S.evenProj = S.evenProj * p.1.val} ∩ ⋂ v, {p | p.1.val * S.clifford v =
        S.clifford (e.symm (p.2.val *ᵥ e v)) * p.1.val} := by
    rw [← Set.ofPred_forall]
    rfl
  rw [h₃]
  exact (isClosed_eq (h₁.matrix_mul continuous_const) (continuous_const.matrix_mul h₁)).inter
    (isClosed_iInter fun v => isClosed_eq (h₁.matrix_mul continuous_const)
      ((S.continuous_clifford.comp (e.symm.continuous.comp
        (h₂.matrix_mulVec continuous_const))).matrix_mul h₁))

end symmetries

section graph

variable {K G V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [MulAction (K × G) V] [ContinuousSMul (K × G) V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule (K × G) V q) {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] (α : AlgAction G A)

/-- The Thom isomorphism of a group from that of its product with a group to which it maps. -/
theorem thomHom_bijective_of_graph {ψ : G →* K} (hψ : Continuous ψ)
    (hV : ∀ (g : G) (v : V), g • v = ψ.prod (MonoidHom.id G) g • v)
    (h : ∀ β : AlgAction (K × G) (ZeroAtInftyContinuousMap K A), Function.Bijective (S.thomHom β)) :
    Function.Bijective
      ((S.comap (ψ.prod (MonoidHom.id G)) (hψ.prodMk continuous_id) hV).thomHom α) := by
  let _ : MulAction (K × G) K :=
    { smul := fun h x => h.1 * x * (ψ h.2)⁻¹
      one_smul := fun x => by
        show 1 * x * (ψ 1)⁻¹ = x
        simp
      mul_smul := fun h h' x => by
        show h.1 * h'.1 * x * (ψ (h.2 * h'.2))⁻¹ = h.1 * (h'.1 * x * (ψ h'.2)⁻¹) * (ψ h.2)⁻¹
        rw [map_mul]
        group }
  have hsmul : ∀ (h : K × G) (x : K), h • x = h.1 * x * (ψ h.2)⁻¹ := fun _ _ => rfl
  have : ContinuousSMul (K × G) K := ⟨((continuous_fst.comp continuous_fst).mul continuous_snd).mul
    (hψ.comp (continuous_snd.comp continuous_fst)).inv⟩
  refine S.thomHom_bijective_of_orbit (hψ.prodMk continuous_id) hV
    (α.comap (MonoidHom.snd K G) continuous_snd) (x₀ := (1 : K)) (s := fun x => (x, 1))
    (fun g => ?_) (fun h hh => ?_) (continuous_id.prodMk continuous_const) (fun x => ?_)
    (fun n σ hσ => ⟨n, σ.comp (MonoidHom.snd K G), 1, 1, hσ.comp continuous_snd, one_mul _,
      fun g => (mul_one _).trans (one_mul _).symm, fun g => (mul_one _).trans (one_mul _).symm⟩)
    (h _)
  · rw [hsmul]
    simp
  · rw [hsmul, mul_one, mul_inv_eq_one] at hh
    exact ⟨h.2, Prod.ext hh.symm rfl⟩
  · rw [hsmul]
    simp

end graph

section unitary

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q) {N : ℕ} {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A]

/-- **The Thom isomorphism of a compact group that acts by unitary matrices.** -/
theorem thomHom_bijective_of_unitary {γ : G →* Matrix.unitaryGroup (Fin N) ℂ} (hγ : Continuous γ)
    (e : V ≃L[ℝ] (Fin N → ℂ)) (he : ∀ (g : G) v, e (g • v) = (γ g).val *ᵥ e v)
    (hq : ∀ v, q v = linesNorm (e v)) (α : AlgAction G A) : Function.Bijective (S.thomHom α) := by
  let _ := coordinateAction e
  have : CompactSpace (Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ) := compactSpace_unitaryGroup _
  have : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := compactSpace_unitaryGroup _
  have hK : CompactSpace (S.symmetries e) :=
    isCompact_iff_compactSpace.1 S.isClosed_symmetries.isCompact
  -- the projections of the group of symmetries
  let p : S.symmetries e →* Matrix.unitaryGroup (Fin N) ℂ :=
    (MonoidHom.snd _ _).comp (S.symmetries e).subtype
  let w : S.symmetries e →* Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
    (Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ).subtype.comp
      ((MonoidHom.fst _ _).comp (S.symmetries e).subtype)
  have hp : Continuous p := continuous_snd.comp continuous_subtype_val
  have hw : Continuous w := continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val)
  have hps : Function.Surjective p := fun u => by
    obtain ⟨k, hk, rfl⟩ := S.symmetries_surjective hq u
    exact ⟨⟨k, hk⟩, rfl⟩
  -- the spinors of the product of the group with the group of symmetries
  let _ : MulAction (S.symmetries e × G) V := MulAction.compHom V (p.comp (MonoidHom.fst _ _))
  have hsmul : ∀ (h : S.symmetries e × G) v, h • v = e.symm ((p h.1).val *ᵥ e v) := fun _ _ => rfl
  have : ContinuousSMul (S.symmetries e × G) V := ⟨e.symm.continuous.comp
    ((continuous_subtype_val.comp (hp.comp (continuous_fst.comp continuous_fst))).matrix_mulVec
      (e.continuous.comp continuous_snd))⟩
  let T : SpinorModule (S.symmetries e × G) V q :=
    { S with
      rep := w.comp (MonoidHom.fst _ _)
      continuous_rep := hw.comp continuous_fst
      rep_mem_unitary := fun h => h.1.1.1.2
      rep_even := fun h i j hij => by
        have h' := congrFun (congrFun h.1.2.1.eq i) j
        rw [evenProj, mul_diagonal, diagonal_mul] at h'
        show h.1.1.1.val i j = 0
        cases hi : S.even i <;> cases hj : S.even j <;> simp_all
      rep_clifford := fun h v => h.1.2.2 v }
  -- the homomorphism to the group of symmetries
  let ψ : G →* S.symmetries e :=
    ((S.rep.codRestrict _ S.rep_mem_unitary).prod γ).codRestrict _ fun g =>
      ⟨(S.rep_oddProj g).2, fun v => by
        have h := S.rep_clifford g v
        rwa [← show γ g • v = g • v from e.symm_apply_eq.2 (he g v).symm] at h⟩
  have hψ : Continuous ψ :=
    ((S.continuous_rep.subtype_mk S.rep_mem_unitary).prodMk hγ).subtype_mk _
  have hV : ∀ (g : G) (v : V), g • v = ψ.prod (MonoidHom.id G) g • v := fun g v =>
    (e.symm_apply_eq.2 (he g v).symm).symm
  -- a faithful representation of the group of symmetries
  have hRi : Function.Injective
      (blockRep w ((Matrix.unitaryGroup (Fin N) ℂ).subtype.comp p)) := fun a b hab => by
    obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 hab
    exact Subtype.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
  exact T.thomHom_bijective_of_graph α hψ hV fun β =>
    T.thomHom_bijective_of_surjective _ (continuous_blockRep hw (continuous_subtype_val.comp hp))
      hRi p hp hps e (fun h v => by rw [hsmul, e.apply_symm_apply]) hq β

end unitary

end SpinorModule

end KTheory

end
