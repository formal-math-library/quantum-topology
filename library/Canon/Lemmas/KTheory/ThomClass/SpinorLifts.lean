/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.Lemmas.KTheory.CompactThom.UnitaryStates
import Canon.Lemmas.KTheory.FHT.ThomRestrict
import Canon.Lemmas.FurtherNotions.MathlibLinks.SpinorClifford
import Mathlib.Analysis.Complex.Circle

/-!
# The central extension of a group of isometries of a space with spinors

Let a group `K` act by linear isometries on a space `V` with spinors of another group.  The pairs of
an element `k` and an even unitary map of the spinors that carries Clifford multiplication by `v` to
that by `k v` form a group, an extension of `K` by the circle if `K` keeps the orientation.  A
character of this group that is inverse to the scalars on the circle gives spinors of `K`.

## Main definitions

* `KTheory.SpinorModule.lifts`: the extension.
* `KTheory.SpinorModule.liftSpinors`: its action on the spinors.

## Main results

* `KTheory.SpinorModule.exists_lift`: isometries lift to the spinors, up to the sign of the grading.
* `KTheory.SpinorModule.nonempty_spinorModule_of_character`: spinors from a character.
-/

noncomputable section

open Matrix Topology

namespace KTheory.SpinorModule

variable {T V : Type*} [Group T] [TopologicalSpace T] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction T V] {q : V → ℝ} (S : SpinorModule T V q)
  (K : Type*) [Group K] [MulAction K V]

/-- **The lifts of the elements of a group to the spinors**: the pairs of an element and an even
unitary map that carries Clifford multiplication along. -/
def lifts : Subgroup (K × Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ) where
  carrier := {p | SemiconjBy p.2.val S.evenProj S.evenProj ∧
    ∀ v, SemiconjBy p.2.val (S.clifford v) (S.clifford (p.1 • v))}
  one_mem' := ⟨SemiconjBy.one_left _, fun v => by
    rw [Prod.fst_one, one_smul]
    exact SemiconjBy.one_left _⟩
  mul_mem' ha hb := ⟨ha.1.mul_left hb.1, fun v => by
    rw [Prod.fst_mul, mul_smul]
    exact (ha.2 _).mul_left (hb.2 v)⟩
  inv_mem' {a} ha := by
    have key : ∀ x y, SemiconjBy a.2.val x y → SemiconjBy (a⁻¹).2.val y x := fun x y h =>
      SemiconjBy.units_inv_symm_left (a := Unitary.toUnits a.2) h
    refine ⟨key _ _ ha.1, fun v => key _ _ ?_⟩
    have h := ha.2 (a.1⁻¹ • v)
    rwa [smul_inv_smul] at h

variable {K}

/-- **A linear isometry lifts to the spinors**, up to the sign of the grading. -/
theorem exists_lift (k : K) (hk : ∃ f : V →ₗ[ℝ] V, ∀ v, f v = k • v)
    (hc : Continuous fun v : V => k • v) (hq : ∀ v, q (k • v) = q v) :
    ∃ (w : Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ) (σ : ℤˣ),
      (S.evenProj - S.oddProj) * w.val = ((σ : ℤ) : ℂ) • (w.val * (S.evenProj - S.oddProj)) ∧
      ∀ v, SemiconjBy w.val (S.clifford v) (S.clifford (k • v)) := by
  obtain ⟨f, hf⟩ := hk
  let S₁ : SpinorModule (⊥ : Subgroup T) V q :=
    S.comap (⊥ : Subgroup T).subtype continuous_subtype_val fun _ _ => rfl
  let S₂ : SpinorModule (⊥ : Subgroup T) V q :=
    { S₁ with
      clifford := S.clifford ∘ₗ f
      continuous_clifford := S.continuous_clifford.comp <| by
        rwa [show ⇑f = fun v => k • v from funext hf]
      clifford_odd := fun v => S.clifford_odd (f v)
      clifford_conjTranspose := fun v => S.clifford_conjTranspose (f v)
      clifford_mul_self := fun v => by
        refine (S.clifford_mul_self (f v)).trans ?_
        rw [hf, hq]
        rfl
      rep_clifford := fun g v => by
        obtain rfl : g = 1 := Subsingleton.elim _ _
        rw [map_one, one_smul, one_mul, mul_one] }
  obtain ⟨U, σ, χ, h₁, h₂, -, h, hE, -⟩ := FurtherNotions.exists_unitary_of_spinorModules S₁ S₂
  exact ⟨⟨U, mem_unitaryGroup_iff.2 h₂⟩, σ, hE, fun v => by
    rw [← hf]
    exact (h v).symm⟩

variable [TopologicalSpace K] [ContinuousSMul K V]

/-- The lifts form a closed set. -/
theorem isClosed_lifts : IsClosed {p | p ∈ S.lifts K} := by
  have h₁ : Continuous fun p : K × Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ => p.2.val :=
    continuous_subtype_val.comp continuous_snd
  have h₂ : {p | p ∈ S.lifts K} = {p | p.2.val * S.evenProj = S.evenProj * p.2.val} ∩
      ⋂ v, {p | p.2.val * S.clifford v = S.clifford (p.1 • v) * p.2.val} := by
    rw [← Set.ofPred_forall]
    rfl
  rw [h₂]
  exact (isClosed_eq (h₁.matrix_mul continuous_const) (continuous_const.matrix_mul h₁)).inter
    (isClosed_iInter fun v => isClosed_eq (h₁.matrix_mul continuous_const)
      ((S.continuous_clifford.comp (continuous_fst.smul continuous_const)).matrix_mul h₁))

instance [CompactSpace K] : CompactSpace (S.lifts K) :=
  have := CompactThom.compactSpace_unitaryGroup (Fin (2 ^ S.m))
  isCompact_iff_compactSpace.1 S.isClosed_lifts.isCompact

/-- The element under a lift. -/
def liftProj : S.lifts K →ₜ* K :=
  ⟨(MonoidHom.fst _ _).comp (S.lifts K).subtype, continuous_fst.comp continuous_subtype_val⟩

/-- The unitary map of a lift. -/
def liftMap : S.lifts K →ₜ* Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ :=
  ⟨(MonoidHom.snd _ _).comp (S.lifts K).subtype, continuous_snd.comp continuous_subtype_val⟩

/-- **The lifts act on the spinors.** -/
def liftSpinors : SpinorModule (S.lifts K) (Along (S.liftProj (K := K)) V) fun v => q v.out where
  m := S.m
  finiteDimensional := S.finiteDimensional
  finrank_eq := S.finrank_eq
  rep := (Matrix.unitaryGroup _ ℂ).subtype.comp S.liftMap.toMonoidHom
  continuous_rep := continuous_subtype_val.comp S.liftMap.continuous_toFun
  rep_mem_unitary l := (S.liftMap l).2
  even := S.even
  rep_even l i j h := by
    have h' := congrFun (congrFun l.2.1.eq i) j
    rw [evenProj, mul_diagonal, diagonal_mul] at h'
    show l.1.2.val i j = 0
    cases hi : S.even i <;> cases hj : S.even j <;> simp_all
  clifford := S.clifford
  continuous_clifford := S.continuous_clifford
  clifford_odd := S.clifford_odd
  clifford_conjTranspose := S.clifford_conjTranspose
  clifford_mul_self := S.clifford_mul_self
  rep_clifford l v := (l.2.2 v).eq
  continuous_form := S.continuous_form
  tendsto_form := S.tendsto_form
  form_pos := S.form_pos

/-- The projection to the group is closed. -/
theorem isClosedMap_liftProj : IsClosedMap (S.liftProj (K := K)) := by
  have := CompactThom.compactSpace_unitaryGroup (Fin (2 ^ S.m))
  exact isClosedMap_fst_of_compactSpace.comp
    S.isClosed_lifts.isClosedEmbedding_subtypeVal.isClosedMap

/-- A scalar is a unitary map of the spinors. -/
def scalarUnitary (n : Type*) [Fintype n] [DecidableEq n] (z : Circle) : Matrix.unitaryGroup n ℂ :=
  ⟨(z : ℂ) • 1, mem_unitaryGroup_iff.2 <| by
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.mul_conj,
      Circle.normSq_coe, Complex.ofReal_one, one_smul]⟩

/-- The scalars lie over the identity. -/
def scalarLift : Circle →ₜ* S.lifts K where
  toFun z := ⟨(1, scalarUnitary _ z), (SemiconjBy.one_left _).smul_left _, fun v => by
    rw [one_smul]
    exact (SemiconjBy.one_left _).smul_left _⟩
  map_one' := Subtype.ext (Prod.ext rfl (Subtype.ext (one_smul ℂ _)))
  map_mul' z z' := Subtype.ext (Prod.ext (one_mul 1).symm (Subtype.ext (by
    show ((z * z' : Circle) : ℂ) • (1 : Matrix _ _ ℂ) = (z : ℂ) • 1 * (z' : ℂ) • 1
    rw [smul_mul_smul_comm, one_mul, Circle.coe_mul])))
  continuous_toFun := (continuous_const.prodMk
    ((continuous_subtype_val.smul continuous_const).subtype_mk _)).subtype_mk _

omit [ContinuousSMul K V] in
/-- Lifts of one element differ by a scalar. -/
theorem exists_eq_mul_scalarLift {l l' : S.lifts K} (h : S.liftProj l = S.liftProj l') :
    ∃ z, l' = l * S.scalarLift z := by
  have h₁ : (l⁻¹ * l').1.1 = 1 := by
    show (S.liftProj l)⁻¹ * S.liftProj l' = 1
    rw [h, inv_mul_cancel]
  obtain ⟨r, hr⟩ := FurtherNotions.SpinorClifford.exists_eq_smul_one S
    (X := (S.liftMap (l⁻¹ * l')).val) fun v => by
      have h' := (l⁻¹ * l').2.2 v
      rwa [h₁, one_smul] at h'
  have hn : r * star r = 1 := by
    have h' := mem_unitaryGroup_iff.1 (S.liftMap (l⁻¹ * l')).2
    rw [hr, star_smul, star_one, smul_mul_smul_comm, one_mul] at h'
    simpa using congrFun (congrFun h' ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
  refine ⟨⟨r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · rw [Complex.star_def, Complex.mul_conj'] at hn
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) two_ne_zero).1 (by exact_mod_cast hn)
  · rw [← inv_mul_eq_iff_eq_mul]
    exact Subtype.ext (Prod.ext h₁ (Subtype.ext hr))

/-- **Spinors from a character of the lifts.** -/
theorem nonempty_spinorModule_of_character (hs : Function.Surjective (S.liftProj (K := K)))
    (χ : S.lifts K →ₜ* Circle) (hχ : ∀ z, χ (S.scalarLift z) = z⁻¹) :
    Nonempty (SpinorModule K V q) := by
  let F : S.lifts K →* Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
    { toFun := fun l => (χ l : ℂ) • (S.liftMap l).val
      map_one' := by rw [map_one, map_one, Circle.coe_one, one_smul]; rfl
      map_mul' := fun l l' => by
        rw [map_mul, map_mul, Circle.coe_mul, UnitaryGroup.mul_val, smul_mul_smul_comm] }
  have hF : ∀ l l', S.liftProj l = S.liftProj l' → F l = F l' := fun l l' h => by
    obtain ⟨z, rfl⟩ := S.exists_eq_mul_scalarLift h
    have hz : F (S.scalarLift z) = 1 := by
      show (χ (S.scalarLift z) : ℂ) • ((z : ℂ) • (1 : Matrix _ _ ℂ)) = 1
      rw [hχ, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
    rw [map_mul, hz, mul_one]
  have hFc : Continuous F := (continuous_subtype_val.comp χ.continuous_toFun).smul
    (continuous_subtype_val.comp S.liftMap.continuous_toFun)
  choose s hs using hs
  have hsF : ∀ l, F (s (S.liftProj l)) = F l := fun l => hF _ _ (hs _)
  have hq : IsQuotientMap (S.liftProj (K := K)) :=
    S.isClosedMap_liftProj.isQuotientMap S.liftProj.continuous_toFun fun k => ⟨_, hs k⟩
  exact ⟨{
    m := S.m
    finiteDimensional := S.finiteDimensional
    finrank_eq := S.finrank_eq
    rep :=
      { toFun := fun k => F (s k)
        map_one' := by
          have h := hsF 1
          rwa [map_one, map_one] at h
        map_mul' := fun k k' => by
          rw [← map_mul, ← hsF (s k * s k'), map_mul, hs, hs] }
    continuous_rep := hq.continuous_iff.2 (hFc.congr fun l => (hsF l).symm)
    rep_mem_unitary := fun k => by
      show ((χ (s k) : Circle) : ℂ) • (S.liftMap (s k)).val ∈ _
      rw [← one_mul (S.liftMap (s k)).val, ← smul_mul_assoc]
      exact mul_mem (scalarUnitary _ (χ (s k))).2 (S.liftMap (s k)).2
    even := S.even
    rep_even := fun k i j h => (congrArg (((χ (s k) : Circle) : ℂ) • ·)
      (S.liftSpinors.rep_even (s k) i j h)).trans (smul_zero _)
    clifford := S.clifford
    continuous_clifford := S.continuous_clifford
    clifford_odd := S.clifford_odd
    clifford_conjTranspose := S.clifford_conjTranspose
    clifford_mul_self := S.clifford_mul_self
    rep_clifford := fun k v => by
      have h := ((s k).2.2 v).eq
      rw [show (s k).1.1 = k from hs k] at h
      show ((χ (s k) : Circle) : ℂ) • (s k).1.2.val * S.clifford v = _ * ((χ (s k) : ℂ) • _)
      rw [smul_mul_assoc, mul_smul_comm, h]
      rfl
    continuous_form := S.continuous_form
    tendsto_form := S.tendsto_form
    form_pos := S.form_pos }⟩

end KTheory.SpinorModule

end
