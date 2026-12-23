/-
Charts of the moduli space of irreducible flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Charts of the irreducible locus

The slice at an irreducible representation gives a chart of the moduli space around its class: a
homeomorphism between an open set of classes and an open set of a Euclidean space, with a smooth
family of representations over the latter.  The coordinates of the class of a representation depend
smoothly on its matrices, as does a matrix that conjugates it into the family.

## Main results

* `FurtherTheory.Faithful.exists_chart`: the chart around a class.
-/

open Filter Topology Matrix FlatConnection Set QuantumRep.SUn
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

attribute [local instance] compactSpace_su isTopologicalGroup_su

/-- Conjugation of tuples is continuous. -/
theorem continuous_conjTuple :
    Continuous fun p : specialUnitaryGroup (Fin n) ℂ × Tuple g n => conjTuple p.1 p.2 := by
  refine continuous_pi fun x => ?_
  have h : Continuous fun p : specialUnitaryGroup (Fin n) ℂ × Tuple g n => p.2 x :=
    (continuous_apply x).comp continuous_snd
  exact (continuous_fst.mul h).mul continuous_fst.inv

/-- Scalar matrices do not change tuples. -/
theorem conjTuple_of_eq_smul {k : specialUnitaryGroup (Fin n) ℂ} {μ : ℂ} (hk : k.1 = μ • 1)
    (b : Tuple g n) : conjTuple k b = b := funext fun x => mul_inv_eq_iff_eq_mul.2
  (Subtype.ext (by simp [hk]))

/-- Members of the slice near its centre that are conjugate are equal. -/
theorem eventually_eq_of_conjTuple {a : Tuple g n} (ha : IsIrreducible a) {m : ℕ}
    {s : EuclideanSpace ℝ (Fin m) → Tuple g n}
    {ψ : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) → suAlgebra n × EuclideanSpace ℝ (Fin m)}
    (hs0 : s 0 = a) (hs : ContinuousAt s 0)
    (hψ : ∀ᶠ p in 𝓝 0, ψ (values (conjTuple (suExp p.1) (s p.2))) = p) :
    ∀ᶠ p in 𝓝 0 ×ˢ 𝓝 0, ∀ k, conjTuple k (s p.1) = s p.2 → p.1 = p.2 := by
  rw [← nhds_prod_eq]
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_).mono
    fun p hp k => hp k (mem_univ k)
  have h1 : Tendsto (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
      specialUnitaryGroup (Fin n) ℂ => z.1.1) (𝓝 ((0, 0), k)) (𝓝 0) :=
    (continuous_fst.comp continuous_fst).tendsto _
  have h2 : Tendsto (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
      specialUnitaryGroup (Fin n) ℂ => z.1.2) (𝓝 ((0, 0), k)) (𝓝 0) :=
    (continuous_snd.comp continuous_fst).tendsto _
  by_cases h : conjTuple k a = a
  · obtain ⟨μ, hμ⟩ := exists_eq_smul_one ha (Y := k.1) fun x =>
      (congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 (congrFun h x))).symm
    obtain ⟨log, hl0, -, hl, hls⟩ := exists_suLog n
    have h3 : Tendsto (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        specialUnitaryGroup (Fin n) ℂ => z.2 * k⁻¹) (𝓝 ((0, 0), k)) (𝓝 1) :=
      (continuous_snd.mul continuous_const).tendsto' _ _ (mul_inv_cancel k)
    have h4 : Tendsto (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        specialUnitaryGroup (Fin n) ℂ => log (z.2 * k⁻¹).1) (𝓝 ((0, 0), k)) (𝓝 0) :=
      hl0 ▸ hls.self_of_nhds.continuousAt.tendsto.comp
        ((continuous_subtype_val.tendsto' 1 1 rfl).comp h3)
    filter_upwards [h3.eventually hl, (h4.prodMk_nhds h1).eventually hψ,
      ((tendsto_const_nhds (x := (0 : suAlgebra n))).prodMk_nhds h2).eventually hψ] with z h5 h6 h7 h8
    rw [h5, ← conjTuple_of_eq_smul hμ (s z.1.1), ← conjTuple_mul, inv_mul_cancel_right, h8] at h6
    rw [suExp_zero, conjTuple_one, h6] at h7
    exact congrArg Prod.snd h7
  · have h3 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        specialUnitaryGroup (Fin n) ℂ => s z.1.1) ((0, 0), k) := hs.tendsto.comp h1
    have h4 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        specialUnitaryGroup (Fin n) ℂ => s z.1.2) ((0, 0), k) := hs.tendsto.comp h2
    have h5 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        specialUnitaryGroup (Fin n) ℂ => conjTuple z.2 (s z.1.1)) ((0, 0), k) :=
      ContinuousAt.comp (f := fun z : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        specialUnitaryGroup (Fin n) ℂ => (z.2, s z.1.1)) (g := fun p => conjTuple p.1 p.2)
        continuous_conjTuple.continuousAt (continuousAt_snd.prodMk h3)
    filter_upwards [(h5.ne_iff_eventually_ne h4).1 (by rwa [hs0])] with z hz h
    exact absurd h hz

variable (g n d) in
/-- A chart of the irreducible locus with a smooth family of representations over its target, such
that the coordinates of the class of a representation, and a matrix that conjugates it into the
family, are smooth functions of its matrices. -/
structure ModuliChart extends OpenPartialHomeomorph (irreducibleModuli g n d)
    (EuclideanSpace ℝ (Fin (moduliDim g n))) where
  /-- The family of representations over the target. -/
  family : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrreducibleRep g n d
  toModuli_family : ∀ y ∈ target, (family y).toModuli = invFun y
  contDiffAt_family : ∀ y ∈ target, ∀ x, ContDiffAt ℝ ∞ (fun z => (tuple (family z) x).1) y
  exists_coord : ∀ ρ : IrreducibleRep g n d, ρ.toModuli ∈ source →
    ∃ (κ : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) → EuclideanSpace ℝ (Fin (moduliDim g n)))
      (k : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) → specialUnitaryGroup (Fin n) ℂ),
      ContDiffAt ℝ ∞ κ (values (tuple ρ)) ∧ ContDiffAt ℝ ∞ (fun A => (k A).1) (values (tuple ρ)) ∧
      ∀ᶠ ρ' : IrreducibleRep g n d in 𝓝 ρ, κ (values (tuple ρ')) = toFun ρ'.toModuli ∧
        conjTuple (k (values (tuple ρ'))) (tuple (family (toFun ρ'.toModuli))) = tuple ρ'

/-- **Charts of the irreducible locus** exist around every class. -/
theorem exists_chart (hg : 0 < g) (ρ₀ : IrreducibleRep g n d) :
    ∃ c : ModuliChart g n d, ρ₀.toModuli ∈ c.source ∧
      c.family (c.toOpenPartialHomeomorph ρ₀.toModuli) = ρ₀ := by
  have hirr := isIrreducible_tuple ρ₀
  have hzc (k : specialUnitaryGroup (Fin n) ℂ) :
      k * (specialUnitaryCentre n d).1 * k⁻¹ = (specialUnitaryCentre n d).1 := by
    rw [Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 k, mul_inv_cancel_right]
  obtain ⟨s, ψ, hs0, hψ0, hs, hψs, hψb, hψp⟩ := exists_slice hg
    ((isIrreducible_iff hirr.1 _).1 hirr) (congrArg Subtype.val (lift_tuple ρ₀))
  rw [lift_tuple] at hs hψb
  -- the members of the slice near its centre
  have hsc : ∀ {y}, (∀ x, ContDiffAt ℝ ∞ (fun z => (s z x).1) y) → ContinuousAt s y := fun h =>
    isInducing_values.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun x => (h x).continuousAt.tendsto)
  have hst : Tendsto s (𝓝 0) (𝓝 (tuple ρ₀)) := hs0 ▸ (hsc hs.self_of_nhds.1).tendsto
  have hψ' : ∀ᶠ y in 𝓝 0, ψ (values (s y)) = (0, y) := by
    filter_upwards [((tendsto_const_nhds (x := (0 : suAlgebra n))).prodMk_nhds
      (tendsto_id (x := 𝓝 (0 : EuclideanSpace ℝ (Fin (moduliDim g n)))))).eventually hψp] with y h
    rwa [suExp_zero, conjTuple_one] at h
  obtain ⟨V, hV, hVi⟩ := (eventually_prod_self_iff (r := fun y y' => ∀ k,
    conjTuple k (s y) = s y' → y = y')).1
      (eventually_eq_of_conjTuple hirr hs0 (hsc hs.self_of_nhds.1) hψp)
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 ((hs.and (hψ'.and ((hst.eventually
    ((eventually_isIrreducible hirr).and hψb.eventually_nhds)).and
      (((continuous_values.tendsto _).comp hst).eventually hψs)))).and hV)
  have hbt : ∀ y ∈ W, Tendsto (fun b => (ψ (values b)).2) (𝓝 (s y)) (𝓝 y) := fun y hy => by
    have h := ((continuous_snd.tendsto (ψ (values (s y)))).comp
      (hW y hy).1.2.2.2.continuousAt.tendsto).comp (continuous_values.tendsto (s y))
    rwa [(hW y hy).1.2.1] at h
  have hb : ∀ y ∈ W, ∀ᶠ b in 𝓝 (s y),
      FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1 →
        (ψ (values b)).2 ∈ W ∧ conjTuple (suExp (ψ (values b)).1) (s (ψ (values b)).2) = b := by
    intro y hy
    filter_upwards [(hW y hy).1.2.2.1.2, (hbt y hy).eventually (hWo.mem_nhds hy)] with b h5 h6 h7
    exact ⟨h6, h5 h7⟩
  -- the representations of the slice
  have hF : ∀ y, ∃ ρ : IrreducibleRep g n d, y ∈ W → tuple ρ = s y := fun y => by
    by_cases hy : y ∈ W
    · obtain ⟨ρ, hρ⟩ := exists_tuple_eq (hW y hy).1.2.2.1.1 (hW y hy).1.1.2
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨ρ₀, fun h => absurd h hy⟩
  choose F hF using hF
  have hFe : ∀ y ∈ W, (fun z => tuple (F z)) =ᶠ[𝓝 y] s := fun y hy =>
    mem_of_superset (hWo.mem_nhds hy) hF
  have hinj : InjOn (fun y => (F y).toModuli) W := fun y hy y' hy' h => by
    obtain ⟨k, hk⟩ := toModuli_eq_iff_tuple.1 h
    rw [hF y hy, hF y' hy'] at hk
    exact hVi y (hW y hy).2 y' (hW y' hy').2 k hk
  have hFm : ∀ (ρ : IrreducibleRep g n d) (y) (k), y ∈ W → conjTuple k (s y) = tuple ρ →
      (F y).toModuli = ρ.toModuli := fun ρ y k hy hk =>
    toModuli_eq_iff_tuple.2 ⟨k, by rw [hF y hy, hk]⟩
  let e := hinj.toPartialEquiv
  have hc : ContinuousOn e e.source := fun y hy => by
    have h1 : ContinuousAt (fun z => tuple (F z)) y :=
      (hsc (hW y hy).1.1.1).congr (hFe y hy).symm
    exact (isOpenQuotientMap_toModuli.continuous.continuousAt.comp
      (isInducing_tuple.tendsto_nhds_iff.2 h1)).continuousWithinAt
  have ho : IsOpenMap (e.source.domRestrict e) := by
    refine isOpenMap_iff_nhds_le.2 fun ⟨y, hy⟩ S hS => ?_
    have h1 : ∀ᶠ z in 𝓝 y, e z ∈ S := by
      rw [← hWo.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hy⟩]
      exact hS
    show S ∈ 𝓝 (F y).toModuli
    rw [← isOpenQuotientMap_toModuli.isOpenMap.map_nhds_eq
      isOpenQuotientMap_toModuli.continuous.continuousAt]
    have h2 : Tendsto tuple (𝓝 (F y)) (𝓝 (s y)) := hF y hy ▸ isInducing_tuple.continuous.tendsto _
    show ∀ᶠ ρ in 𝓝 (F y), ρ.toModuli ∈ S
    filter_upwards [h2.eventually (hb y hy), h2.eventually ((hbt y hy).eventually h1)] with ρ h3 h4
    obtain ⟨h5, h6⟩ := h3 (lift_tuple ρ)
    exact (hFm ρ _ _ h5 h6) ▸ h4
  refine ⟨⟨(OpenPartialHomeomorph.ofContinuousOpenRestrict e hc ho hWo).symm, F, fun y hy => rfl,
    fun y hy x => ((hW y hy).1.1.1 x).congr_of_eventuallyEq ((hFe y hy).mono fun z hz => by
      simp only [hz]), ?_⟩, ⟨0, hW0, ?_⟩, ?_⟩
  · rintro ρ ⟨y, hy, hρ⟩
    obtain ⟨k, hk⟩ := toModuli_eq_iff_tuple.1 hρ
    rw [hF y hy] at hk
    let C : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) → Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
      fun A x => k⁻¹.1 * A x * k.1
    have hC : ContDiff ℝ ∞ C := contDiff_pi.2 fun x =>
      (contDiff_const.mul (contDiff_apply ℝ _ x)).mul contDiff_const
    have hCv (b : Tuple g n) : C (values b) = values (conjTuple k⁻¹ b) := funext fun x => by
      simp [C, values, conjTuple]
    have hCρ : C (values (tuple ρ)) = values (s y) := by
      rw [hCv, ← hk, ← conjTuple_mul, inv_mul_cancel, conjTuple_one]
    have h1 : ContDiffAt ℝ ∞ (fun A => ψ (C A)) (values (tuple ρ)) :=
      ContDiffAt.comp _ (hCρ ▸ (hW y hy).1.2.2.2) hC.contDiffAt
    refine ⟨fun A => (ψ (C A)).2, fun A => k * suExp (ψ (C A)).1, contDiffAt_snd.comp _ h1,
      contDiffAt_const.mul (contDiff_suExp.contDiffAt.comp _ (contDiffAt_fst.comp _ h1)), ?_⟩
    have h2 : Tendsto (fun ρ' : IrreducibleRep g n d => conjTuple k⁻¹ (tuple ρ')) (𝓝 ρ)
        (𝓝 (s y)) := (Continuous.comp (g := fun p => conjTuple p.1 p.2)
          (f := fun ρ' : IrreducibleRep g n d => (k⁻¹, tuple ρ')) continuous_conjTuple
          (continuous_const.prodMk isInducing_tuple.continuous)).tendsto' ρ _ (by
            rw [Function.comp_apply, ← hk, ← conjTuple_mul, inv_mul_cancel, conjTuple_one])
    filter_upwards [h2.eventually (hb y hy)] with ρ' h3
    obtain ⟨h4, h5⟩ := h3 (by rw [lift_conjTuple, lift_tuple, hzc])
    rw [← hCv] at h4 h5
    have h6 : conjTuple (k * suExp (ψ (C (values (tuple ρ')))).1)
        (s (ψ (C (values (tuple ρ')))).2) = tuple ρ' := by
      rw [conjTuple_mul, h5, ← conjTuple_mul, mul_inv_cancel, conjTuple_one]
    have h7 : e.symm ρ'.toModuli = (ψ (C (values (tuple ρ')))).2 := by
      rw [← hFm ρ' _ _ h4 h6]
      exact e.left_inv h4
    refine ⟨h7.symm, ?_⟩
    show conjTuple _ (tuple (F (e.symm ρ'.toModuli))) = _
    rw [h7, hF _ h4, h6]
  · exact hFm ρ₀ 0 1 hW0 (by rw [conjTuple_one, hs0])
  · refine injective_tuple ?_
    show tuple (F (e.symm ρ₀.toModuli)) = _
    rw [← hFm ρ₀ 0 1 hW0 (by rw [conjTuple_one, hs0]), show e.symm (F 0).toModuli = 0 from
      e.left_inv hW0, hF 0 hW0, hs0]

end FurtherTheory.Faithful
