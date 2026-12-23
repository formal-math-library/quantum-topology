/-
Smooth families of vacua that do not vanish near a class of representations.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Families
import Canon.Lemmas.FurtherProofs.LaszloRoute.VacuumFrames
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumRatio
import Canon.Lemmas.FurtherProofs.LaszloTheta.BasePoints
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.GoodDegree
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Vacuum

/-!
# Vacua without zeros near a class

At all large levels some vacuum does not vanish at the words that glue a given bundle.  It belongs
to a smooth family of vacua without zeros near the class of the bundle.

## Main results

* `FurtherProofs.LaszloSection.exists_forall_vacuum_ne_zero`: a vacuum for one curve.
* `FurtherProofs.LaszloSection.IsVacuaFamily.exists_ne_zero`: a family without zeros near it.
* `FurtherProofs.LaszloSection.exists_isVacuaFamily_ne_zero`: a vacuum belongs to such a family.
-/

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute
open LaszloTheta QuantumRep.SUn Filter Set Topology
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ}

/-- **At all large levels some vacuum does not vanish** at a word that glues a bundle. -/
theorem exists_forall_vacuum_ne_zero (hg : 2 ≤ g) (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ K₀ : ℕ, ∀ K > K₀, ∀ (ρ : Rep g N) (w : List (RootFactor N)), Glues h ρ w →
      ∃ φ ∈ vacuaFibre hN K (mirrorMarking h), φ (loopOrbitVector hN K w) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_forall_isGoodDegree_mirrorMarking hg hh N
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  refine ⟨levelBound (mirrorMarking h) N n, fun K hK ρ w hw => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_isThetaForm hN K
  exact (hn n le_rfl).exists_apply_ne_zero hP.eventually_notMem_markedOrbit hK hΦ
    (fun x => (Matrix.mem_specialUnitaryGroup_iff.1 (ρ.1 (some x)).2).1) hw

/-- Whether a vacuum vanishes at the words that glue a bundle depends on the class of the bundle
only. -/
theorem apply_ne_zero_of_toModuli_eq (hg : 2 ≤ g) (hN : 2 ≤ N) {K : ℕ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    {ρ ρ' : Rep g N} {w w' : List (RootFactor N)} (hρ : ρ.toModuli = ρ'.toModuli)
    (hw : Glues h ρ w) (hw' : Glues h ρ' w') (h0 : φ (loopOrbitVector hN K w) ≠ 0) :
    φ (loopOrbitVector hN K w') ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨r, hr, A, B, hAB⟩ := exists_isGluingData hg hh (glues_of_toModuli_eq hρ hw)
  obtain ⟨r', hr', A', B', hAB'⟩ := exists_isGluingData hg hh hw'
  obtain ⟨M, -, χ, hχ, hv⟩ := exists_forall_apply_eq_of_isGluingData hN hg hh hr hr' hAB hAB'
  rw [(hv K φ hφ).1]
  exact mul_ne_zero (pow_ne_zero K hχ) h0

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A smooth family of vacua without zero at a bundle has none near the class of the bundle. -/
theorem IsVacuaFamily.exists_ne_zero [FiniteDimensional ℝ T] (hg : 2 ≤ g) {hN : 2 ≤ N} {K : ℕ}
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {V : Set T}
    {Ψ : T → Module.Dual ℂ (vacuumModule hN K)} (hΨ : IsVacuaFamily hN K h V Ψ) {t₀ : T}
    (hV : V ∈ 𝓝 t₀) (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t₀)
    {ρ₀ : Rep g N} {w₀ : List (RootFactor N)} (hw₀ : Glues (h t₀) ρ₀ w₀)
    (h0 : Ψ t₀ (loopOrbitVector hN K w₀) ≠ 0) :
    ∃ (U : Set T) (O : Set (SpecialUnitaryModuli g N 0)), IsOpen U ∧ t₀ ∈ U ∧ U ⊆ V ∧ IsOpen O ∧
      ρ₀.toModuli ∈ O ∧ ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
        Ψ t (loopOrbitVector hN K w) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨L, hL, hglue⟩ := exists_smoothWords hg hh hs ρ₀
  have h1 : ContinuousAt (fun q : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) =>
      Ψ q.1 (loopOrbitVector hN K (wordAt L q))) (t₀, ρ₀.value) :=
    (contDiffAt_apply_loopOrbitVector hN (φ := fun q => Ψ q.1) (continuous_fst.continuousAt hV)
      (fun v => ContDiffOn.comp (f := Prod.fst) (hΨ.contDiffOn v) contDiffOn_fst
        fun _ hp => hp) hL).continuousAt
  have h2 := apply_ne_zero_of_toModuli_eq hg hN hh.self_of_nhds (hΨ.mem t₀ (mem_of_mem_nhds hV))
    rfl hw₀ hglue.self_of_nhds h0
  have h3 : ContinuousAt (fun q : T × Rep g N => (q.1, q.2.value)) (t₀, ρ₀) :=
    (continuous_fst.prodMk (continuous_value.comp continuous_snd)).continuousAt
  have hq : IsOpenQuotientMap fun q : T × Rep g N => (q.1, q.2.toModuli) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
  have h4 := hglue.and ((h3.eventually (h1.eventually_ne h2)).and
    (continuous_fst.continuousAt ((eventually_mem_set.2 hV).and hh)))
  obtain ⟨U, O, hU, htU, hO, hρO, hUO⟩ := mem_nhds_prod_iff'.1 (hq.isOpenMap.image_mem_nhds h4)
  have hUO' (t : T) (ht : t ∈ U) (x : SpecialUnitaryModuli g N 0) (hx : x ∈ O) :
      ∃ ρ : Rep g N, ρ.toModuli = x ∧ Glues (h t) ρ (wordAt L (t, ρ.value)) ∧
        Ψ t (loopOrbitVector hN K (wordAt L (t, ρ.value))) ≠ 0 ∧ t ∈ V ∧
          IsTeichmullerPoint (h t) := by
    obtain ⟨⟨s, ρ⟩, h5, h8⟩ := hUO (mk_mem_prod ht hx)
    obtain ⟨rfl, h8⟩ := Prod.ext_iff.1 h8
    exact ⟨ρ, h8, h5⟩
  refine ⟨U, O, hU, htU, fun t ht => ?_, hO, hρO, fun t ht ρ w hw hρ => ?_⟩
  · obtain ⟨ρ, -, -, -, h5, -⟩ := hUO' t ht _ hρO
    exact h5
  · obtain ⟨ρ', h5, h6, h7, h8, h9⟩ := hUO' t ht _ hρ
    exact apply_ne_zero_of_toModuli_eq hg hN h9 (hΨ.mem t h8) h5 h6 hw h7

/-- **A vacuum without zero at a bundle belongs to a smooth family** without zeros near the class of
the bundle. -/
theorem exists_isVacuaFamily_ne_zero [FiniteDimensional ℝ T] (hg : 2 ≤ g) (hN : 2 ≤ N) {K : ℕ}
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}
    (hh : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (h t))
    (hs : ∀ᶠ t in 𝓝 t₀, ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t)
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking (h t₀)))
    {ρ₀ : Rep g N} {w₀ : List (RootFactor N)} (hw₀ : Glues (h t₀) ρ₀ w₀)
    (h0 : φ (loopOrbitVector hN K w₀) ≠ 0) :
    ∃ (U : Set T) (O : Set (SpecialUnitaryModuli g N 0))
      (Ψ : T → Module.Dual ℂ (vacuumModule hN K)), IsOpen U ∧ t₀ ∈ U ∧ IsOpen O ∧
        ρ₀.toModuli ∈ O ∧ IsVacuaFamily hN K h U Ψ ∧ ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w →
          ρ.toModuli ∈ O → Ψ t (loopOrbitVector hN K w) ≠ 0 := by
  obtain ⟨V, d, F, ht₀, hF⟩ := exists_isVacuumFrame hg hN K hh hs
  rw [← hF.span_eq t₀ ht₀, Submodule.mem_span_range_iff_exists_fun] at hφ
  obtain ⟨y, rfl⟩ := hφ
  have hΨ : IsVacuaFamily hN K h V fun t => ∑ i, y i • F i t := by
    refine ⟨fun t ht => hF.span_eq t ht ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun v => ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (hF.contDiffOn i v)
  obtain ⟨U, O, hU, htU, hUV, hO, hρO, hUO⟩ := hΨ.exists_ne_zero hg (hF.isOpen.mem_nhds ht₀) hh
    hs.self_of_nhds hw₀ h0
  exact ⟨U, O, _, hU, htU, hO, hρO, ⟨fun t ht => hΨ.mem t (hUV ht),
    fun v => (hΨ.contDiffOn v).mono hUV⟩, hUO⟩

end FurtherProofs.LaszloSection
