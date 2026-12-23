/-
The decomposition of equivariant one-forms depends smoothly on the group and the representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FamilyLp
import Canon.Lemmas.FurtherTheory.Faithful.Charts.JetOperators
import Canon.Lemmas.FurtherTheory.Faithful.Charts.LeastSquares
import Canon.Lemmas.FurtherTheory.Faithful.Charts.PullDz
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.CutPole

/-!
# The Hodge decomposition in families

Families of cocompact groups and unitary representations are trivialised near a parameter by maps of
the half-plane and linear maps.  Read in a trivialisation, the exact part of the decomposition of a
smooth family of equivariant one-forms is smooth in the parameter, in square mean.

## Main definitions

* `FurtherTheory.Faithful.IsFormTrivialisation`: trivialisations.

## Main results

* `FurtherTheory.Faithful.IsFormTrivialisation.exists_contDiffOn`: smoothness in square mean.
-/

open Complex MeasureTheory Set Filter Topology Function
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

universe u

variable {Γ : Type*} [Group Γ] {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Maps of the half-plane and linear maps that carry the action of a group and its representation
for one parameter to those for the parameters near it. -/
structure IsFormTrivialisation (ι : P → Γ →* SL(2, ℝ)) (R : P → Γ →* (V ≃ₗᵢ[ℂ] V)) (q₀ : P)
    (U : Set P) (w : P → ℂ → ℂ) (A : P → ℂ → V →L[ℂ] V) : Prop where
  isOpen : IsOpen U
  mem : q₀ ∈ U
  contDiffOn_map : ContDiffOn ℝ ∞ (uncurry w) (U ×ˢ upperHalfPlaneSet)
  contDiffOn_frame : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ upperHalfPlaneSet)
  mapsTo : ∀ q ∈ U, MapsTo (w q) upperHalfPlaneSet upperHalfPlaneSet
  jacobian_ne : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, planeJacobian (w q) z ≠ 0
  isUnit : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, IsUnit (A q z)
  map_moebius : ∀ q ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    w q (moebius (ι q₀ γ) z) = moebius (ι q γ) (w q z)
  frame_moebius : ∀ q ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ v,
    A q (moebius (ι q₀ γ) z) (R q₀ γ v) = R q γ (A q z v)
  map_self : ∀ z ∈ upperHalfPlaneSet, w q₀ z = z
  frame_self : ∀ z ∈ upperHalfPlaneSet, A q₀ z = 1

variable {ι : P → Γ →* SL(2, ℝ)} {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)} {q₀ : P} {U : Set P}
  {w : P → ℂ → ℂ} {A : P → ℂ → V →L[ℂ] V}

/-- The derivatives of a smooth family of maps are smooth families. -/
theorem contDiffOn_dz_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hU : IsOpen U)
    {F : P → ℂ → E} (hF : ContDiffOn ℝ ∞ (uncurry F) (U ×ˢ upperHalfPlaneSet)) :
    ContDiffOn ℝ ∞ (uncurry fun q => dz (F q)) (U ×ˢ upperHalfPlaneSet) ∧
      ContDiffOn ℝ ∞ (uncurry fun q => dzbar (F q)) (U ×ˢ upperHalfPlaneSet) :=
  have h := fun p (hp : p ∈ U ×ˢ upperHalfPlaneSet) => contDiffAt_dz_param (f := F)
    (hF.contDiffAt ((hU.prod isOpen_upperHalfPlaneSet).mem_nhds hp))
  ⟨fun p hp => (h p hp).1.contDiffWithinAt, fun p hp => (h p hp).2.contDiffWithinAt⟩

/-- The derivatives of the identity of the half-plane. -/
theorem dz_of_eq_self {w : ℂ → ℂ} (h : ∀ z ∈ upperHalfPlaneSet, w z = z) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : dz w z = 1 ∧ dzbar w z = 0 := by
  obtain ⟨d1, d2⟩ := dz_congr (g := id)
    (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) h)
  obtain ⟨d3, d4⟩ := wirtinger_of_differentiableAt (f := id) (z := z) differentiableAt_id
  rw [d1, d2, dz_eq_wirtinger, dzbar_eq_wirtingerBar, d3, d4, deriv_id]
  exact ⟨rfl, rfl⟩

/-- The derivatives of a family of linear maps applied to a map. -/
theorem dz_clm_apply {B : ℂ → V →L[ℂ] V} {f : ℂ → V} {z : ℂ} (hB : DifferentiableAt ℝ B z)
    (hf : DifferentiableAt ℝ f z) :
    dz (fun z => B z (f z)) z = dz B z (f z) + B z (dz f z) ∧
      dzbar (fun z => B z (f z)) z = dzbar B z (f z) + B z (dzbar f z) := by
  have h1 : HasFDerivAt (fun z => (B z).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).comp (fderiv ℝ B z)) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp z hB.hasFDerivAt
  refine dz_eq_of_hasFDerivAt (h1.clm_apply hf.hasFDerivAt) fun v => ?_
  simp [fderiv_apply_eq_dz]
  module

/-- Equivariant maps for the parameter `q`, read in a trivialisation. -/
theorem IsFormTrivialisation.inverse_mem [CompleteSpace V]
    (T : IsFormTrivialisation ι R q₀ U w A) {q : P} (hq : q ∈ U) {x : ℂ → V}
    (hx : x ∈ equivariantMaps (ι q) (R q)) :
    (fun z => Ring.inverse (A q z) (x (w q z))) ∈ equivariantMaps (ι q₀) (R q₀) := by
  have hm : ∀ z ∈ upperHalfPlaneSet, (q, z) ∈ U ×ˢ upperHalfPlaneSet := fun z hz => ⟨hq, hz⟩
  have hw : ContDiffOn ℝ ∞ (w q) upperHalfPlaneSet :=
    T.contDiffOn_map.comp (f := fun z => (q, z)) (by fun_prop) hm
  have hA : ContDiffOn ℝ ∞ (A q) upperHalfPlaneSet :=
    T.contDiffOn_frame.comp (f := fun z => (q, z)) (by fun_prop) hm
  refine ⟨fun γ z hz => ?_, ?_⟩
  · have h1 := T.frame_moebius q hq γ z hz (Ring.inverse (A q z) (x (w q z)))
    rw [← _root_.mul_apply_eq_comp (A q z), Ring.mul_inverse_cancel _ (T.isUnit q hq z hz),
      _root_.one_apply_eq_self] at h1
    simp only [Pi.zero_apply, zero_add]
    rw [T.map_moebius q hq γ z hz, hx.1 γ _ (T.mapsTo q hq hz), Pi.zero_apply, zero_add, ← h1,
      ← _root_.mul_apply_eq_comp, Ring.inverse_mul_cancel _
        (T.isUnit q hq _ (moebius_mem (ι q₀ γ) hz)), _root_.one_apply_eq_self]
  · have h1 : ContDiffOn ℝ ∞ (fun z => Ring.inverse (A q z)) upperHalfPlaneSet := fun z hz => by
      obtain ⟨u, hu⟩ := T.isUnit q hq z hz
      exact (hu ▸ (contDiffAt_ringInverse ℂ u).restrict_scalars ℝ).comp_contDiffWithinAt z (hA z hz)
    exact ContDiffOn.apply_clm h1 (hx.2.comp hw (T.mapsTo q hq))

/-- **The exact part of a smooth family of equivariant one-forms** is smooth in square mean, in a
trivialisation. -/
theorem IsFormTrivialisation.exists_contDiffOn [FiniteDimensional ℂ V]
    (T : IsFormTrivialisation ι R q₀ U w A) (h : IsProperCocompact (ι q₀))
    (hR : ∀ v, (∀ γ, R q₀ γ v = v) → v = 0) {b x : P → ℂ → V}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hbγ : ∀ q ∈ U, IsEquivariantForm (ι q) (R q) (b q))
    (hx : ∀ q ∈ U, x q ∈ equivariantMaps (ι q) (R q))
    (ha : ∀ q ∈ U, DifferentiableOn ℂ (fun z => b q z - dz (x q) z) upperHalfPlaneSet) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ U' ⊆ U, IsOpen U' ∧ q₀ ∈ U' ∧ ∃ ξ : P → Lp V 2 (volume.restrict L), ContDiffOn ℝ ∞ ξ U' ∧
      ∀ q ∈ U', ξ q =ᵐ[volume.restrict L] fun z => x q (w q z) := by
  have := FiniteDimensional.complete ℂ V
  have hU := isOpen_upperHalfPlaneSet
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := h.exists_cutoff
  have hχ : IsCutoff (ι q₀) χ := ⟨c1, c2, c3, c4, c5⟩
  have := hχ.isFiniteMeasure
  have : IsFiniteMeasure (volume.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
  have hμ : ∀ᵐ z ∂cutoffMeasure χ, z ∈ tsupport χ :=
    hχ.ae_cutoffMeasure (Eventually.of_forall fun _ => id)
  have hμL : ∀ᵐ z ∂volume.restrict L, z ∈ L := ae_restrict_mem hL.measurableSet
  obtain ⟨P₀, P₁, hP⟩ := hχ.exists_jetOperators h hR
  obtain ⟨Q, hQ⟩ := hχ.exists_restriction h hR hL hLU
  -- derivatives of the trivialisation
  obtain ⟨hw, hw'⟩ := contDiffOn_dz_param T.isOpen T.contDiffOn_map
  obtain ⟨hA, hA'⟩ := contDiffOn_dz_param T.isOpen T.contDiffOn_frame
  have hc := conjCLE.contDiff.comp_contDiffOn hw
  have hc' := conjCLE.contDiff.comp_contDiffOn hw'
  -- the operators
  obtain ⟨M₁, hM₁, e₁⟩ := exists_contDiffOn_mul hχ.hasCompactSupport.isCompact hμ T.isOpen hU
    hχ.tsupport_subset (F := fun q z => conj (dz (w q) z) • A q z) (hc.smul T.contDiffOn_frame)
  obtain ⟨M₂, hM₂, e₂⟩ := exists_contDiffOn_mul hχ.hasCompactSupport.isCompact hμ T.isOpen hU
    hχ.tsupport_subset (F := fun q z => conj (dzbar (w q) z) • A q z)
    (hc'.smul T.contDiffOn_frame)
  obtain ⟨M₃, hM₃, e₃⟩ := exists_contDiffOn_mul hχ.hasCompactSupport.isCompact hμ T.isOpen hU
    hχ.tsupport_subset (F := fun q => dzPull (w q) (A q)) ((hc.smul hA).sub (hc'.smul hA'))
  obtain ⟨M₄, hM₄, e₄⟩ := exists_contDiffOn_mul hχ.hasCompactSupport.isCompact hμ T.isOpen hU
    hχ.tsupport_subset (F := fun q z => (planeJacobian (w q) z : ℂ)⁻¹ • (1 : V →L[ℂ] V))
    (((ofRealCLM.contDiff.comp_contDiffOn ((hw.norm_sq ℝ).sub (hw'.norm_sq ℝ))).inv
      fun p hp => ofReal_ne_zero.2 (T.jacobian_ne p.1 hp.1 p.2 hp.2)).smul contDiffOn_const)
  obtain ⟨M₅, hM₅, e₅⟩ := exists_contDiffOn_mul hL hμL T.isOpen hU hLU T.contDiffOn_frame
  obtain ⟨β, hβ, eβ⟩ := exists_contDiffOn_Lp hχ.hasCompactSupport.isCompact hμ T.isOpen hU
    hχ.tsupport_subset (F := fun q z => b q (w q z))
    (hb.comp (f := fun p : P × ℂ => (p.1, w p.1 p.2)) (contDiffOn_fst.prodMk T.contDiffOn_map)
      fun p hp => ⟨hp.1, T.mapsTo p.1 hp.1 hp.2⟩) 2
  set D := hχ.dzLp (R q₀) with hD
  set S : P → Lp V 2 (cutoffMeasure χ) →L[ℂ] Lp V 2 (cutoffMeasure χ) := fun q =>
    M₁ q - M₂ q ∘L P₁ + M₃ q ∘L P₀ with hS
  have hSs : ContDiffOn ℝ ∞ S U := (hM₁.sub (ContDiffOn.comp_clm hM₂ contDiffOn_const)).add
    (ContDiffOn.comp_clm hM₃ contDiffOn_const)
  have hdiff : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (A q) z :=
    fun q hq z hz => ((T.contDiffOn_frame.contDiffAt ((T.isOpen.prod hU).mem_nhds
      ⟨hq, hz⟩)).differentiableAt (by simp)).comp z (hasFDerivAt_prodMk_right q z).differentiableAt
  have hwdiff : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (w q) z :=
    fun q hq z hz => ((T.contDiffOn_map.contDiffAt ((T.isOpen.prod hU).mem_nhds
      ⟨hq, hz⟩)).differentiableAt (by simp)).comp z (hasFDerivAt_prodMk_right q z).differentiableAt
  have hfd : ∀ (f : equivariantMaps (ι q₀) (R q₀)), ∀ z ∈ upperHalfPlaneSet,
    DifferentiableAt ℝ (f : ℂ → V) z := fun f z hz =>
      (f.2.2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have eS : ∀ q ∈ U, ∀ f : equivariantMaps (ι q₀) (R q₀),
      S q (D f) =ᵐ[cutoffMeasure χ] dzPull (w q) fun z => A q z ((f : ℂ → V) z) := fun q hq f => by
    filter_upwards [e₁ q hq (D f), e₂ q hq (P₁ (D f)), e₃ q hq (P₀ (D f)), (hP f).1, (hP f).2,
      hχ.coeFn_dzLp f, Lp.coeFn_sub (M₁ q (D f)) (M₂ q (P₁ (D f))),
      Lp.coeFn_add (M₁ q (D f) - M₂ q (P₁ (D f))) (M₃ q (P₀ (D f))), hμ]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hz := hχ.tsupport_subset h9
    refine h8.trans ?_
    obtain ⟨d1, d2⟩ := dz_clm_apply (hdiff q hq z hz) (hfd f z hz)
    rw [Pi.add_apply, h7, Pi.sub_apply, h1, h2, h3, h4, h5, h6]
    simp only [dzPull, d1, d2, _root_.smul_apply, _root_.sub_apply]
    module
  classical
  let X : P → equivariantMaps (ι q₀) (R q₀) := fun q =>
    if hq : q ∈ U then ⟨_, T.inverse_mem hq (hx q hq)⟩ else 0
  have hX : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, A q z ((X q : ℂ → V) z) = x q (w q z) :=
    fun q hq z hz => by
      simp only [X, dif_pos hq]
      rw [← _root_.mul_apply_eq_comp (A q z), Ring.mul_inverse_cancel _ (T.isUnit q hq z hz),
        _root_.one_apply_eq_self]
  have eX : ∀ q ∈ U, ∀ z ∈ upperHalfPlaneSet, dzPull (w q) (fun z => A q z ((X q : ℂ → V) z)) z =
      (planeJacobian (w q) z : ℂ) • dz (x q) (w q z) := fun q hq z hz => by
    obtain ⟨d1, d2⟩ := dz_congr (eventually_of_mem (hU.mem_nhds hz) fun y hy => hX q hq y hy)
    have hd := ((hx q hq).2.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (T.mapsTo q hq hz))
    rw [← dzPull_comp hd (hwdiff q hq z hz), dzPull, d1, d2, dzPull]
  set K := (LinearMap.range D).topologicalClosure with hK
  have : CompleteSpace K := (LinearMap.range D).isClosed_topologicalClosure.completeSpace_coe
  have hDK : ∀ f, D f ∈ K := fun f => (LinearMap.range D).le_topologicalClosure ⟨f, rfl⟩
  have hKc : ∀ {p : Lp V 2 (cutoffMeasure χ) → Prop}, IsClosed {η | p η} → (∀ f, p (D f)) →
      ∀ η ∈ K, p η := fun hC hf η hη => closure_minimal (range_subset_iff.2 hf) hC hη
  have hw₀ := fun z hz => dz_of_eq_self T.map_self (z := z) hz
  have hS₀ : ∀ f, S q₀ (D f) = D f := fun f => Lp.ext (by
    filter_upwards [eS q₀ T.mem f, hχ.coeFn_dzLp f, hμ] with z h1 h2 h3
    have hz := hχ.tsupport_subset h3
    obtain ⟨d1, -⟩ := dz_congr (f := fun z => A q₀ z ((f : ℂ → V) z)) (g := f)
      (eventually_of_mem (hU.mem_nhds hz) fun y hy => by
        simp only [T.frame_self y hy, _root_.one_apply_eq_self])
    rw [h1, h2, dzPull, (hw₀ z hz).1, (hw₀ z hz).2, d1]
    simp)
  have hM₀ : ∀ η, M₄ q₀ η = η := fun η => Lp.ext (by
    filter_upwards [e₄ q₀ T.mem η, hμ] with z h1 h2
    have hz := hχ.tsupport_subset h2
    rw [h1, planeJacobian, (hw₀ z hz).1, (hw₀ z hz).2]
    simp)
  obtain ⟨U', hU', hU'o, hq₀, hξ⟩ := exists_contDiffOn_of_normal (K := K) (S := S)
    (T := fun q => M₄ q ∘L S q) (β := β) (ξ := fun q => D (X q)) T.isOpen T.mem hSs
    (ContDiffOn.comp_clm hM₄ hSs) hβ
    (hKc (isClosed_eq (S q₀).continuous continuous_id) hS₀)
    (hKc (isClosed_eq (M₄ q₀ ∘L S q₀).continuous continuous_id) fun f => (hM₀ _).trans (hS₀ f))
    (fun q _ => hDK _) fun q hq => hKc (isClosed_eq ((S q).continuous.inner continuous_const)
      continuous_const) fun f => by
    rw [L2.inner_def]
    have haq : IsEquivariantForm (ι q) (R q) fun z => b q z - dz (x q) z := fun γ z hz => by
      rw [smul_sub, hbγ q hq γ z hz, ((hx q hq).1.dz_moebius ((hx q hq).2.of_le (by norm_num))
        γ hz).1, map_sub]
    have hwq : ContDiffOn ℝ ∞ (w q) upperHalfPlaneSet :=
      T.contDiffOn_map.comp (f := fun z => (q, z)) (by fun_prop) fun z hz => ⟨hq, hz⟩
    have hAq : ContDiffOn ℝ ∞ (A q) upperHalfPlaneSet :=
      T.contDiffOn_frame.comp (f := fun z => (q, z)) (by fun_prop) fun z hz => ⟨hq, hz⟩
    refine Eq.trans (integral_congr_ae ?_) ((hχ.integral_cutoffMeasure _).trans
      (hχ.integral_inner_dzPull (R := R q) h hwq (T.mapsTo q hq) (T.map_moebius q hq)
        (y := fun z => A q z ((f : ℂ → V) z)) (ContDiffOn.apply_clm hAq f.2.2) (fun γ z hz => ?_)
        (ha q hq) haq))
    · filter_upwards [eS q hq f, eβ q hq, e₄ q hq (S q (D (X q))), eS q hq (X q),
        Lp.coeFn_sub (β q) (M₄ q (S q (D (X q)))), hμ] with z h1 h2 h3 h4 h5 h6
      have hz := hχ.tsupport_subset h6
      rw [h1]
      congr 1
      refine h5.trans ?_
      rw [Pi.sub_apply, h2, h3, h4, eX q hq z hz, _root_.smul_apply, _root_.one_apply_eq_self,
        inv_smul_smul₀ (ofReal_ne_zero.2 (T.jacobian_ne q hq z hz))]
    · simp only [f.2.1 γ z hz, Pi.zero_apply, zero_add, T.frame_moebius q hq γ z hz]
  refine ⟨U', hU', hU'o, hq₀, fun q => M₅ q (Q (D (X q))), ?_, fun q hq => ?_⟩
  · exact ContDiffOn.apply_clm (hM₅.mono hU')
      ((Q.restrictScalars ℝ).contDiff.comp_contDiffOn hξ)
  · filter_upwards [e₅ q (hU' hq) (Q (D (X q))), hQ (X q), hμL] with z h1 h2 h3
    rw [h1, h2, hX q (hU' hq) z (hLU h3)]

end FurtherTheory.Faithful
