/-
Conical charts of the moduli space from conical charts of tuples.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ConeChart
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryFunction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep

/-!
# Conical charts of tuples

A tuple in `SU(n)` with the value at the relator of the surface group that belongs to a degree is a
representation.  A family of tuples over a cone that meets the classes of all irreducible tuples
near a given one with the same value at the relator gives a conical chart of the moduli space.

## Main definitions

* `LaszloCone.IsTupleChart`: conical charts of tuples.

## Main results

* `LaszloCone.IsTupleChart.hasConeChart`: they give conical charts of the moduli space.
-/

open Filter Topology Matrix Set Metric FlatConnection FurtherTheory.Faithful QuantumRep.SUn
open scoped ContDiff

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {d : ZMod n}

section Classes

variable {ρ ρ' : centralHolonomyVariety g _ (specialUnitaryCentre n d)}

/-- Two representations have the same class when their tuples are conjugate. -/
theorem mk_eq_iff_conjTuple : (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) = Quotient.mk'' ρ' ↔
    ∃ k, conjTuple k (fun x => ρ.1 (some x)) = fun x => ρ'.1 (some x) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exact h.symm
    exact ⟨ConjAct.ofConjAct k, funext fun x => congrFun (congrArg Subtype.val hk) (some x)⟩
  · rintro ⟨k, hk⟩
    refine Eq.symm (Quotient.sound ⟨ConjAct.toConjAct k, Subtype.ext (funext fun o => ?_)⟩)
    show k * ρ.1 o * k⁻¹ = ρ'.1 o
    cases o with
    | none =>
      rw [ρ'.2.2, ρ.2.2, Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 k,
        mul_inv_cancel_right]
    | some x => exact congrFun hk x

/-- A representation is irreducible when its tuple is. -/
theorem mk_mem_irreducibleModuli_iff :
    (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) ∈ irreducibleModuli g n d ↔
      IsIrreducible fun x => ρ.1 (some x) := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := isIrreducible_of_mk_mem h
    refine ⟨h0, fun W hW => h1 W fun o => ?_⟩
    cases o with
    | none =>
      intro v hv
      rw [ρ.2.2]
      show (Complex.exp _ • 1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W
      rw [smul_mulVec, one_mulVec]
      exact W.smul_mem _ hv
    | some x => exact hW x
  · exact fun h => ⟨ρ, ⟨h.1, fun W hW => h.2 W fun x => hW (some x)⟩, rfl⟩

end Classes

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A conical chart of tuples with a given value at the relator: a smooth family over a cone, with
the value `a` at the tip, such that exactly the members over the cone are irreducible, these meet
the classes of all irreducible tuples near `a`, and two conjugate members stay conjugate when the
cone is contracted. -/
structure IsTupleChart (a : Tuple g n) (K : Set W) (r : ℝ) (τ : W → Tuple g n) : Prop where
  smoothCone : Tip.SmoothCone K
  nonempty : K.Nonempty
  pos : 0 < r
  contDiffAt : ∀ y ∈ ball (0 : W) r, ContDiffAt ℝ ∞ (fun z x i j => (τ z x).1 i j) y
  lift_eq : ∀ y ∈ closure K ∩ ball (0 : W) r, FreeGroup.lift (τ y) (FreeGroup.mk (surfaceWord g)) =
    FreeGroup.lift a (FreeGroup.mk (surfaceWord g))
  isIrreducible_iff : ∀ y ∈ closure K ∩ ball (0 : W) r, IsIrreducible (τ y) ↔ y ∈ K
  apply_zero : τ 0 = a
  exists_eq : ∀ N ∈ 𝓝 (0 : W), ∀ᶠ b in 𝓝 a, FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) =
    FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) → IsIrreducible b →
      ∃ y ∈ N ∩ K, ∃ k, conjTuple k (τ y) = b
  homogeneous : ∀ y ∈ K ∩ ball (0 : W) r, ∀ z ∈ K ∩ ball (0 : W) r, ∀ k,
    conjTuple k (τ y) = τ z → ∀ s ∈ Ioc (0 : ℝ) 1, ∃ k', conjTuple k' (τ (s • y)) = τ (s • z)

/-- **A conical chart of tuples gives a conical chart of the moduli space.** -/
theorem IsTupleChart.hasConeChart [FiniteDimensional ℝ W] {K : Set W} {r : ℝ} {τ : W → Tuple g n}
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (h : IsTupleChart (fun x => ρ.1 (some x)) K r τ) :
    Tip.HasConeChart (Quotient.mk'' : _ → SpecialUnitaryModuli g n d) IsSmoothCurve
      (irreducibleModuli g n d) (Quotient.mk'' ρ) := by
  have h0 : (0 : W) ∈ closure K := h.smoothCone.zero_mem_closure h.nonempty
  have hG : ∀ y, ∃ σ : centralHolonomyVariety g _ (specialUnitaryCentre n d),
      y ∈ closure K ∩ ball (0 : W) r → (fun x => σ.1 (some x)) = τ y := fun y => by
    by_cases hy : y ∈ closure K ∩ ball (0 : W) r
    · obtain ⟨σ, hσ⟩ := exists_variety ((h.lift_eq y hy).trans (lift_variety ρ))
      exact ⟨σ, fun _ => funext hσ⟩
    · exact ⟨ρ, fun h => absurd h hy⟩
  choose G hG using hG
  have he : ∀ y ∈ closure K ∩ ball (0 : W) r, entries (G y) = fun x i j => (τ y x).1 i j :=
    fun y hy => funext fun x => congrArg Subtype.val (congrFun (hG y hy) x)
  refine ⟨W, _, _, inferInstance, K, r, G, h.smoothCone, h.nonempty, h.pos,
    fun w hw hwK x i j => ?_, fun y hy => ?_, fun y hy => ?_, ?_, fun U hU => ?_,
    fun y hy z hz hyz s hs => ?_⟩
  · have h1 : (fun t => ((G (w t)).1 (some x)).1 i j) = fun t => (τ (w t) x).1 i j :=
      funext fun t => congrFun (congrFun (congrFun (he _
        ⟨(hwK t).2.elim (fun h1 => h1 ▸ h0) fun h1 => subset_closure h1, (hwK t).1⟩) x) i) j
    rw [h1]
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    have h2 := (h.contDiffAt _ (hwK t).1).comp t hw.contDiffAt
    exact contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 h2 x) i) j
  · refine isOpenQuotientMap_mk.continuous.continuousAt.comp_continuousWithinAt ?_
    rw [ContinuousWithinAt, isInducing_entries.tendsto_nhds_iff, he y hy]
    exact ((h.contDiffAt y hy.2).continuousAt.continuousWithinAt.tendsto).congr'
      (eventually_nhdsWithin_of_forall fun z hz => (he z hz).symm)
  · rw [mk_mem_irreducibleModuli_iff, hG y hy, h.isIrreducible_iff y hy]
  · refine congrArg Quotient.mk'' (injective_entries ?_)
    rw [he 0 ⟨h0, mem_ball_self h.pos⟩, h.apply_zero]
    rfl
  · obtain ⟨N, hN, hNU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (mem_map.1 hU)
    have h1 : Tendsto (fun (σ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) x =>
        σ.1 (some x)) (𝓝 ρ) (𝓝 fun x => ρ.1 (some x)) :=
      (continuous_pi fun x => (continuous_apply (some x)).comp continuous_subtype_val).tendsto ρ
    have h2 : ∀ᶠ σ in 𝓝 ρ, (Quotient.mk'' σ : SpecialUnitaryModuli g n d) ∈
        irreducibleModuli g n d → (Quotient.mk'' σ : SpecialUnitaryModuli g n d) ∈ U := by
      filter_upwards [h1.eventually (h.exists_eq _ (inter_mem hN (ball_mem_nhds 0 h.pos)))]
        with σ h3 hσ
      obtain ⟨y, hy, k, hk⟩ := h3 ((lift_variety σ).trans (lift_variety ρ).symm)
        (mk_mem_irreducibleModuli_iff.1 hσ)
      have h4 : (Quotient.mk'' (G y) : SpecialUnitaryModuli g n d) = Quotient.mk'' σ :=
        mk_eq_iff_conjTuple.2 ⟨k, by rw [hG y ⟨subset_closure hy.2, hy.1.2⟩, hk]⟩
      exact h4 ▸ hNU ⟨hy.1.1, hy.2⟩
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [isOpenQuotientMap_mk.isOpenMap.image_mem_nhds h2]
    rintro _ ⟨σ, hσ, rfl⟩ hm
    exact hσ hm
  · have hsm : ∀ x ∈ K ∩ ball (0 : W) r, s • x ∈ closure K ∩ ball (0 : W) r := fun x hx =>
      ⟨subset_closure (h.smoothCone.smul_mem s hs.1 x hx.1), by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt (mem_ball_zero_iff.1 hx.2)⟩
    obtain ⟨k, hk⟩ := mk_eq_iff_conjTuple.1 hyz
    rw [hG y ⟨subset_closure hy.1, hy.2⟩, hG z ⟨subset_closure hz.1, hz.2⟩] at hk
    obtain ⟨k', hk'⟩ := h.homogeneous y hy z hz k hk s hs
    exact mk_eq_iff_conjTuple.2 ⟨k', by rw [hG _ (hsm y hy), hk', hG _ (hsm z hz)]⟩

end LaszloCone

end
