/-
Solutions of the branch equation and framed covers.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Continuity
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Basic
import Canon.Lemmas.GromovWitten.LocalDegree.BranchValues

/-!
# Solutions of the branch equation

Let different numbers `β j` be given.  A vector of the polar bundle at a stable curve solves the
branch equation when there is a function with its polar parts whose branch values are the `β j`.
This function is then unique, the curve is smooth, and the function with the coordinates at the
marks is a framed cover.

## Main definitions

* `GromovWitten.IsBranchSolution`: the solutions.
* `GromovWitten.IsBranchSolution.cover`: the framed cover of a solution.

## Main results

* `GromovWitten.exists_isBranchSolution_iff`: the solutions in terms of the branch map.
* `GromovWitten.IsBranchSolution.eq`: the function is unique.
-/

open Set Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n r N : ℕ} {μ k : Fin n → ℕ} {C D : StableNodalCurve g n}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {β : Fin r → ℂ}

/-- The function `f` has the polar parts described by the vector `v`, and its branch values are the
numbers `β j`. -/
structure IsBranchSolution (C : StableNodalCurve g n) (z : Fin n → C.carrier → ℂ) (β : Fin r → ℂ)
    (v : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : C.carrier → ℂ) : Prop where
  isPolarFunction : IsPolarFunction C (polarParts v z) f
  branch : polarBranch C v f = Finset.univ.val.map β

/-- The solutions in terms of the branch map. -/
theorem exists_isBranchSolution_iff (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N)
    (hμ : ∀ i, 0 < μ i) (hr : r + 2 = 2 * g + n + ∑ i, μ i) (v : (polarBundle g μ k).fibre C) :
    (∃ f, IsBranchSolution C (z C) β v f) ↔ polarForm hz C v = 0 ∧ branchMap z (r - 1) (.mk v) =
      fun l : Fin (r - 1) => centredPowerSum (l + 2) (Finset.univ.val.map β) := by
  rw [polarForm_eq_zero_iff]
  constructor
  · rintro ⟨f, h⟩
    refine ⟨⟨f, h.isPolarFunction⟩, funext fun l => ?_⟩
    rw [branchMap_mk hz hN hμ, h.isPolarFunction.branchPowerSum_eq, h.branch]
  · rintro ⟨⟨f, hf⟩, h⟩
    have hcard : Multiset.card (polarBranch C v f) = r := by
      have h1 := (hf.hasMarkPoles_polarParts hμ (hz.order_mark C)).card_branchDivisor
        (Q := fun i => polarPolynomial (μ i) (v i).2) fun i _ => natDegree_polarPolynomial _
      have h2 : Multiset.card (polarBranch C v f) + 2 = r + 2 := h1.trans hr.symm
      omega
    obtain ⟨c, hc⟩ := exists_eq_map_add_of_centredPowerSum_eq (B := polarBranch C v f)
      (B' := Finset.univ.val.map β) (by simp [hcard]) fun l h2 hl => by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h2
        rw [hcard] at hl
        have h1 := congrFun h ⟨l, by omega⟩
        rwa [branchMap_mk hz hN hμ, hf.branchPowerSum_eq] at h1
    exact ⟨fun y => f y + c, hf.add_const c, (polarBranch_add v f c).trans hc.symm⟩

/-! ### The coordinates at the marks -/

/-- A chart near its centre. -/
theorem tendsto_chartAt_nhdsNE {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (x : X) :
    Tendsto (chartAt ℂ x) (𝓝[≠] x) (𝓝[≠] chartAt ℂ x x) := by
  set χ := chartAt ℂ x
  have hx : x ∈ χ.source := mem_chart_source ℂ x
  refine tendsto_nhdsWithin_iff.2 ⟨(χ.continuousAt hx).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (χ.open_source.mem_nhds hx)]
    with y hy hys h
  exact hy (χ.injOn hys hx h)

/-- A surface has no isolated points. -/
theorem neBot_nhdsNE {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (x : X) :
    (𝓝[≠] x).NeBot := by
  set χ := chartAt ℂ x
  have hx : χ x ∈ χ.target := χ.map_source (mem_chart_source ℂ x)
  have hc := (χ.continuousAt_symm hx).tendsto
  rw [χ.left_inv (mem_chart_source ℂ x)] at hc
  have h : Tendsto χ.symm (𝓝[≠] χ x) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (χ.open_target.mem_nhds hx)]
      with w hw hwt h
    exact hw (by rw [← χ.right_inv hwt, show χ.symm w = x from h]; rfl)
  exact h.neBot

/-- The coordinates tend to zero at the marks, without reaching it. -/
theorem IsMarkCoordinates.tendsto_mark (hz : IsMarkCoordinates N z) (C : StableNodalCurve g n)
    (i : Fin n) : Tendsto (z C i) (𝓝[≠] C.mark i) (𝓝[≠] 0) := by
  set χ := chartAt ℂ (C.mark i)
  have hx : C.mark i ∈ χ.source := mem_chart_source ℂ _
  have hd := (hz.mdifferentiableAt C i).self_of_nhds
  have hc := hd.continuousAt.tendsto
  rw [hz.apply_mark] at hc
  refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
  have h1 : deriv (z C i ∘ χ.symm) (χ (C.mark i)) ≠ 0 := by
    rw [← curveDeriv_eq_deriv hd, hz.curveDeriv_mark]
    exact one_ne_zero
  have h2 := (differentiableAt_of_deriv_ne_zero h1).hasDerivAt.eventually_ne (c := 0) h1
  filter_upwards [(tendsto_chartAt_nhdsNE (C.mark i)).eventually h2,
    mem_nhdsWithin_of_mem_nhds (χ.open_source.mem_nhds hx)] with y hy hys
  rwa [Function.comp_apply, χ.left_inv hys] at hy

/-- A monic polynomial in `u / z` begins with a power. -/
theorem tendsto_polarPart_mul_pow {X : Type*} {l : Filter X} {Q : Polynomial ℂ} (hQ : Q.Monic)
    {u : ℂ} (hu : u ≠ 0) {z : X → ℂ} (hz : Tendsto z l (𝓝[≠] 0)) :
    Tendsto (fun y => polarPart Q u z y * (z y / u) ^ Q.natDegree) l (𝓝 1) := by
  have h0 : Tendsto (fun y => z y / u) l (𝓝 0) := by
    simpa using (hz.mono_right nhdsWithin_le_nhds).div_const u
  have h2 := (Q.reverse.continuous.tendsto 0).comp h0
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse, hQ.leadingCoeff] at h2
  refine h2.congr' ((tendsto_nhdsWithin_iff.1 hz).2.mono fun y hy => ?_)
  have hx : z y / u ≠ 0 := div_ne_zero hy hu
  let := invertibleOfNonzero (inv_ne_zero hx)
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (z y / u)⁻¹ Q
  rw [invOf_eq_inv, inv_inv, inv_div] at h
  change Q.reverse.eval (z y / u) = Q.eval (u / z y) * (z y / u) ^ Q.natDegree
  rw [show Q.eval (u / z y) = _ from h.symm, mul_assoc, ← mul_pow, div_mul_div_cancel₀ hy,
    div_self hu, one_pow, mul_one]
  rfl

namespace IsBranchSolution

variable {v : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f f' : C.carrier → ℂ}

/-- The function is unique. -/
theorem eq (hr : 0 < r) (h : IsBranchSolution C (z C) β v f)
    (h' : IsBranchSolution C (z C) β v f') : f = f' := by
  obtain ⟨c, hc⟩ := h.isPolarFunction.exists_eq_add h'.isPolarFunction
  have h1 := (polarBranch_add v f' c).symm
  rw [h'.branch, ← funext hc, h.branch, Multiset.map_map] at h1
  have h2 := congrArg Multiset.sum h1
  have h3 : ∑ j, (β j + c) = ∑ j, β j := h2
  rw [Finset.sum_add_distrib, add_eq_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h3
  exact funext fun y => by rw [hc, h3.resolve_left hr.ne', add_zero]

/-- A solution with different branch values lives on a smooth curve, has a pole at every mark, and
is a simple cover. -/
theorem exists_isSimpleCover (h : IsBranchSolution C (z C) β v f) (hz : IsMarkCoordinates N z)
    (hμ : ∀ i, 0 < μ i) (hβ : Injective β) :
    C.nodes = 0 ∧ (∀ i, (v i).1 ≠ 0) ∧
      ∃ c : Fin r → C.carrier, IsSimpleCover C.mark μ f c ∧ ∀ j, f (c j) = β j := by
  have hf := h.isPolarFunction.hasMarkPoles_polarParts hμ (hz.order_mark C)
  have hb : (polarBranch C v f).Nodup := h.branch ▸ Finset.univ.nodup.map hβ
  exact ⟨(hf.of_nodup hb).1, (hf.of_nodup hb).2.2.1, hf.exists_isSimpleCover hβ h.branch⟩

/-- **The framed cover of a solution.** -/
def cover (h : IsBranchSolution C (z C) β v f) (hz : IsMarkCoordinates N z)
    (hμ : ∀ i, 0 < μ i) (hβ : Injective β) : FramedCover β μ where
  carrier := C.carrier
  compactSpace := C.compactSpace
  connectedSpace := (connectedSpace_of_nodes_eq_zero (h.exists_isSimpleCover hz hμ hβ).1).1
  pole := C.mark
  injective_pole := C.injective_mark
  toFun := f
  crit := (h.exists_isSimpleCover hz hμ hβ).2.2.choose
  isSimpleCover := (h.exists_isSimpleCover hz hμ hβ).2.2.choose_spec.1
  apply_crit := (h.exists_isSimpleCover hz hμ hβ).2.2.choose_spec.2
  coord i y := z C i y / (v i).1
  order_coord i := by
    have h1 := order_const_mul (inv_ne_zero ((h.exists_isSimpleCover hz hμ hβ).2.1 i)) (z C i)
      (C.mark i)
    simp only [inv_mul_eq_div, hz.order_mark C i] at h1
    exact h1
  tendsto_coord i := by
    have hu := (h.exists_isSimpleCover hz hμ hβ).2.1 i
    have h1 := tendsto_polarPart_mul_pow (monic_polarPolynomial (v i).2) hu (hz.tendsto_mark C i)
    have h2 : Tendsto (fun y => z C i y / (v i).1) (𝓝[≠] C.mark i) (𝓝 0) := by
      simpa using ((hz.tendsto_mark C i).mono_right nhdsWithin_le_nhds).div_const (v i).1
    have h3 := ((h.isPolarFunction.sub i).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {C.mark i}ᶜ))).mul (h2.pow (μ i))
    rw [natDegree_polarPolynomial] at h1
    rw [zero_pow (hμ i).ne', mul_zero] at h3
    have h4 := h1.add h3
    rw [add_zero] at h4
    refine h4.congr fun y => ?_
    rw [← add_mul]
    exact congrArg (· * _) (add_sub_cancel _ _)

end IsBranchSolution

end GromovWitten
