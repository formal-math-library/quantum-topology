/-
Slices for scalars and a finite group of linear maps.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Slices for scalars and a finite group

A finite group acts linearly on a vector space, together with the scalars.  The elements of both
that fix a vector `y₀` form a finite group, which has an invariant functional with the value one at
`y₀`.  Near `y₀` the vectors with this value are a slice.

## Main definitions

* `GromovWitten.lineStabilizer`: the scalars with an element of the group that fix a vector.
* `GromovWitten.kernelRep`: their action on the kernel of an invariant functional.

## Main results

* `GromovWitten.exists_invariant_functional`, `GromovWitten.exists_slice_nhds`.
-/

open Set Topology Filter

noncomputable section

namespace GromovWitten

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : Type*} [Group G]
  (ρ : G →* (V ≃L[ℂ] V)) (y₀ : V)

/-- A scalar and an element of the group as a linear map. -/
def scaledRep : ℂˣ × G →* (V →L[ℂ] V) where
  toFun a := (a.1 : ℂ) • (ρ a.2 : V →L[ℂ] V)
  map_one' := by
    ext y
    simp only [Prod.fst_one, Prod.snd_one, map_one, Units.val_one, one_smul]
    rfl
  map_mul' a b := by
    ext y
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, mul_smul]
    exact congrArg ((a.1 : ℂ) • ·) (map_smul (ρ a.2) (b.1 : ℂ) (ρ b.2 y)).symm

/-- The scalars with an element of the group that fix a vector. -/
def lineStabilizer : Subgroup (ℂˣ × G) where
  carrier := {a | scaledRep ρ a y₀ = y₀}
  one_mem' := by
    change scaledRep ρ 1 y₀ = y₀
    rw [map_one]
    rfl
  mul_mem' {a b} ha hb := by
    change scaledRep ρ (a * b) y₀ = y₀
    rw [map_mul]
    exact (congrArg (scaledRep ρ a) hb).trans ha
  inv_mem' {a} ha := by
    change scaledRep ρ a⁻¹ y₀ = y₀
    have h : scaledRep ρ a y₀ = y₀ := ha
    conv_lhs => rw [← h]
    refine (DFunLike.congr_fun (map_mul (scaledRep ρ) a⁻¹ a) y₀).symm.trans ?_
    rw [inv_mul_cancel, map_one]
    rfl

variable {ρ y₀}

/-- The elements that fix a vector are finitely many. -/
theorem finite_lineStabilizer [Finite G] (h : y₀ ≠ 0) : Finite (lineStabilizer ρ y₀) := by
  refine Finite.of_injective (fun a => a.1.2) fun a b hab => ?_
  have h1 : (a.1.1 : ℂ) • ρ a.1.2 y₀ = y₀ := a.2
  have h2 : (b.1.1 : ℂ) • ρ b.1.2 y₀ = y₀ := b.2
  have hab' : a.1.2 = b.1.2 := hab
  rw [← hab'] at h2
  have h3 : ρ a.1.2 y₀ ≠ 0 := (map_ne_zero_iff _ (ρ a.1.2).injective).2 h
  exact Subtype.ext (Prod.ext (Units.ext (smul_left_injective ℂ h3 (h1.trans h2.symm))) hab)

/-- **An invariant functional** with the value one at the vector. -/
theorem exists_invariant_functional [Finite G] (h : y₀ ≠ 0) : ∃ l : V →L[ℂ] ℂ, l y₀ = 1 ∧
    ∀ a ∈ lineStabilizer ρ y₀, ∀ y, l (scaledRep ρ a y) = l y := by
  have := finite_lineStabilizer (ρ := ρ) h
  have := Fintype.ofFinite (lineStabilizer ρ y₀)
  obtain ⟨l₀, hl₀⟩ := SeparatingDual.exists_eq_one (R := ℂ) h
  have hc : (Fintype.card (lineStabilizer ρ y₀) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let l : V →L[ℂ] ℂ := (Fintype.card (lineStabilizer ρ y₀) : ℂ)⁻¹ •
    ∑ a : lineStabilizer ρ y₀, l₀.comp (scaledRep ρ a.1)
  have hl : ∀ y, l y = (Fintype.card (lineStabilizer ρ y₀) : ℂ)⁻¹ *
      ∑ a : lineStabilizer ρ y₀, l₀ (scaledRep ρ a.1 y) := fun y => by
    simp [l]
  refine ⟨l, ?_, fun a ha y => ?_⟩
  · rw [hl, Finset.sum_congr rfl fun a _ => show l₀ (scaledRep ρ a.1 y₀) = 1 from
      (congrArg l₀ a.2).trans hl₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hc]
  · rw [hl, hl]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight ⟨a, ha⟩) _ _ fun b => ?_)
    exact congrArg l₀ (DFunLike.congr_fun (map_mul (scaledRep ρ) b.1 a) y).symm

variable (ρ) in
/-- The elements that fix the vector act on the kernel of an invariant functional. -/
def kernelRep (l : V →L[ℂ] ℂ) (hinv : ∀ a ∈ lineStabilizer ρ y₀, ∀ y, l (scaledRep ρ a y) = l y) :
    lineStabilizer ρ y₀ →* (l.ker →L[ℂ] l.ker) where
  toFun a := ((scaledRep ρ a.1).comp l.ker.subtypeL).codRestrict l.ker fun w =>
    (hinv a.1 a.2 w.1).trans w.2
  map_one' := ContinuousLinearMap.ext fun w => Subtype.ext
    (DFunLike.congr_fun (map_one (scaledRep ρ)) w.1)
  map_mul' a b := ContinuousLinearMap.ext fun w => Subtype.ext
    (DFunLike.congr_fun (map_mul (scaledRep ρ) a.1 b.1) w.1)

omit [Group G] in
/-- The multiples of the vectors of value one are open. -/
theorem isOpenMap_smul_slice {l : V →L[ℂ] ℂ} (hl : l y₀ = 1) :
    IsOpenMap fun a : ℂˣ × l.ker => (a.1 : ℂ) • (y₀ + a.2.1) := by
  have h1 : ∀ a : ℂˣ × l.ker, l ((a.1 : ℂ) • (y₀ + a.2.1)) = a.1 := fun a => by
    rw [map_smul, map_add, hl, show l a.2.1 = 0 from a.2.2, add_zero, smul_eq_mul, mul_one]
  have h2 : ∀ z : {z : ℂ // z ≠ 0}, ((unitsHomeomorphNeZero.symm z : ℂˣ) : ℂ) = z.1 := fun z =>
    congrArg Subtype.val (unitsHomeomorphNeZero.apply_symm_apply z)
  let e : ℂˣ × l.ker ≃ₜ {y : V // l y ≠ 0} :=
    { toFun := fun a => ⟨(a.1 : ℂ) • (y₀ + a.2.1), by rw [h1]; exact a.1.ne_zero⟩
      invFun := fun y => (unitsHomeomorphNeZero.symm ⟨l y.1, y.2⟩, ⟨(l y.1)⁻¹ • y.1 - y₀, by
        change l _ = 0
        rw [map_sub, map_smul, hl, smul_eq_mul, inv_mul_cancel₀ y.2, sub_self]⟩)
      left_inv := fun a => Prod.ext (Units.ext ((h2 _).trans (h1 a))) (Subtype.ext (by
        change (l _)⁻¹ • _ - y₀ = a.2.1
        rw [h1, inv_smul_smul₀ a.1.ne_zero, add_sub_cancel_left]))
      right_inv := fun y => Subtype.ext (by
        change ((unitsHomeomorphNeZero.symm _ : ℂˣ) : ℂ) • (y₀ + ((l y.1)⁻¹ • y.1 - y₀)) = y.1
        rw [h2, add_sub_cancel, smul_inv_smul₀ y.2])
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have h3 : Continuous fun y : {y : V // l y ≠ 0} => l y.1 := by fun_prop
        exact (unitsHomeomorphNeZero.symm.continuous.comp (h3.subtype_mk _)).prodMk
          ((((h3.inv₀ fun y => y.2).smul continuous_subtype_val).sub
            continuous_const).subtype_mk _) }
  exact (isOpen_ne_fun l.continuous continuous_const).isOpenMap_subtype_val.comp e.isOpenMap

/-- Near the vector, the elements over one element of the group that move vectors of value one to
such vectors fix the vector. -/
theorem exists_nhds_of_mem_group (h : y₀ ≠ 0) {l : V →L[ℂ] ℂ} (hl : l y₀ = 1)
    (hinv : ∀ a ∈ lineStabilizer ρ y₀, ∀ y, l (scaledRep ρ a y) = l y) (γ : G) :
    ∃ N ∈ 𝓝 (0 : V), ∀ t : ℂˣ, ∀ w ∈ N, ∀ w' ∈ N, l w = 0 → l w' = 0 →
      scaledRep ρ (t, γ) (y₀ + w) = y₀ + w' → (t, γ) ∈ lineStabilizer ρ y₀ := by
  have key : ∀ (t : ℂˣ) {y y' : V}, l y' = 1 → scaledRep ρ (t, γ) y = y' →
      (t : ℂ) * l (ρ γ y) = 1 := fun t y y' hy' he =>
    (map_smul l (t : ℂ) (ρ γ y)).symm.trans ((congrArg l he).trans hy')
  have hl' : ∀ {w}, l w = 0 → l (y₀ + w) = 1 := fun hw => by rw [map_add, hl, hw, add_zero]
  by_cases hγ : ∃ t : ℂˣ, (t, γ) ∈ lineStabilizer ρ y₀
  · obtain ⟨t', ht'⟩ := hγ
    refine ⟨univ, univ_mem, fun t w _ w' _ hw hw' he => ?_⟩
    have h1 := key t (hl' hw') he
    have h2 := key t' ((hinv _ ht' _).trans (hl' hw)) rfl
    have h3 : t = t' := Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1)
      (h1.trans h2.symm))
    rwa [h3]
  · let f : V × V → V := fun q => l (ρ γ (y₀ + q.1)) • (y₀ + q.2) - ρ γ (y₀ + q.1)
    have hf : Continuous f := by fun_prop
    have h0 : f (0, 0) ≠ 0 := fun h0 => by
      have h1 : l (ρ γ y₀) • y₀ = ρ γ y₀ := by simpa [f, sub_eq_zero] using h0
      have h2 : l (ρ γ y₀) ≠ 0 := fun h2 => (map_ne_zero_iff _ (ρ γ).injective).2 h
        (h1.symm.trans (by rw [h2, zero_smul]))
      exact hγ ⟨(Units.mk0 _ h2)⁻¹, (inv_smul_eq_iff₀ h2).2 h1.symm⟩
    obtain ⟨N, hN, N', hN', hNN'⟩ := mem_nhds_prod_iff.1 (hf.continuousAt.eventually_ne h0)
    refine ⟨N ∩ N', inter_mem hN hN', fun t w hw w' hw' hlw hlw' he => ?_⟩
    refine absurd ?_ (hNN' (mk_mem_prod hw.1 hw'.2))
    change l (ρ γ (y₀ + w)) • (y₀ + w') - ρ γ (y₀ + w) = 0
    have h1 := key t (hl' hlw') he
    have he' : (t : ℂ) • ρ γ (y₀ + w) = y₀ + w' := he
    rw [← he', smul_smul, mul_comm, h1, one_smul, sub_self]

/-- **The slice**: an open set, invariant under the elements that fix the vector, such that all
elements that move a point of the slice to another one fix the vector. -/
theorem exists_slice_nhds [Finite G] (h : y₀ ≠ 0) {l : V →L[ℂ] ℂ} (hl : l y₀ = 1)
    (hinv : ∀ a ∈ lineStabilizer ρ y₀, ∀ y, l (scaledRep ρ a y) = l y) :
    ∃ N : Set V, IsOpen N ∧ 0 ∈ N ∧ (∀ a ∈ lineStabilizer ρ y₀, ∀ w ∈ N, scaledRep ρ a w ∈ N) ∧
      ∀ a, ∀ w ∈ N, ∀ w' ∈ N, l w = 0 → l w' = 0 → scaledRep ρ a (y₀ + w) = y₀ + w' →
        a ∈ lineStabilizer ρ y₀ := by
  have := finite_lineStabilizer (ρ := ρ) h
  choose N hN hN' using exists_nhds_of_mem_group h hl hinv
  obtain ⟨N₁, hN₁, hN₁o, h0⟩ := mem_nhds_iff.1 (iInter_mem.2 hN)
  have h1 : ∀ w ∈ ⋂ a : lineStabilizer ρ y₀, scaledRep ρ a.1 ⁻¹' N₁, ∀ γ, w ∈ N γ :=
    fun w hw γ => mem_iInter.1 (hN₁ (by
      have h2 := mem_iInter.1 hw 1
      rwa [mem_preimage, OneMemClass.coe_one, map_one] at h2)) γ
  refine ⟨⋂ a : lineStabilizer ρ y₀, scaledRep ρ a.1 ⁻¹' N₁,
    isOpen_iInter_of_finite fun a => hN₁o.preimage (scaledRep ρ a.1).continuous,
    mem_iInter.2 fun a => ?_, fun a ha w hw => mem_iInter.2 fun b => ?_,
    fun a w hw w' hw' => hN' a.2 a.1 w (h1 w hw _) w' (h1 w' hw' _)⟩
  · rwa [mem_preimage, map_zero]
  · have h2 := mem_iInter.1 hw (b * ⟨a, ha⟩)
    rwa [mem_preimage, Subgroup.coe_mul, map_mul] at h2

end GromovWitten
