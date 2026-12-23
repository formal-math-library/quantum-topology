/-
Meromorphic extension of solutions of the classical Yang–Baxter equation to the plane.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.Pole
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Extension of a solution to the whole plane

In the spectral equation the value at `x + y` solves a linear system with coefficients linear in
the values at `x` and `y`, and this system determines it when `y` is small.  So a solution on a
disc extends to every translate of the disc by a small `y`, and by gluing to the plane.

## Main results

* `meromorphicOn_propagate`: the identity theorem for germs of meromorphic maps.
* `exists_meromorphicNFOn_glue`: gluing of meromorphic maps.
* `LieAlgebra.IsSolutionOn.exists_extension`: the extension.
-/

noncomputable section

open Module Filter Topology Set

section Meromorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f f' : ℂ → E}

/-- Meromorphic maps on a connected open set that agree near a point, the point excepted, agree
near every point of the set. -/
theorem meromorphicOn_propagate {V : Set ℂ} (hV : IsPreconnected V) (hf : MeromorphicOn f V)
    (hf' : MeromorphicOn f' V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (h : f =ᶠ[𝓝[≠] z₀] f') {z : ℂ}
    (hz : z ∈ V) : f =ᶠ[𝓝[≠] z] f' := by
  have h0 : meromorphicOrderAt (f - f') z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (h.mono fun w hw => by simp [hw])
  by_contra hne
  have hz' : meromorphicOrderAt (f - f') z ≠ ⊤ := fun e =>
    hne ((meromorphicOrderAt_eq_top_iff.1 e).mono fun w hw => sub_eq_zero.1 hw)
  have hall := ((hf.sub hf').exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨z, hz⟩, hV⟩).1
    ⟨⟨z, hz⟩, hz'⟩
  exact hall ⟨z₀, hz₀⟩ h0

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- A normal form agrees at a point of analyticity with the map that it agrees with nearby. -/
theorem toMeromorphicNFAt_eq_of_eventuallyEq {w : ℂ} (hf : MeromorphicAt f w)
    (hf' : AnalyticAt ℂ f' w) (h : f =ᶠ[𝓝[≠] w] f') : toMeromorphicNFAt f w w = f' w := by
  have h1 : toMeromorphicNFAt f w =ᶠ[𝓝[≠] w] f' := hf.eq_nhdsNE_toMeromorphicNFAt.symm.trans h
  have ha : AnalyticAt ℂ (toMeromorphicNFAt f w) w := by
    refine (meromorphicNFAt_toMeromorphicNFAt).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rw [meromorphicOrderAt_congr h1]
    exact hf'.meromorphicOrderAt_nonneg
  exact tendsto_nhds_unique (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hf'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h1.symm)

/-- Compatible meromorphic maps on open sets glue to a map in normal form. -/
theorem exists_meromorphicNFOn_glue {ι : Type*} (V : ι → Set ℂ) (hV : ∀ i, IsOpen (V i))
    (F : ι → ℂ → E) (hF : ∀ i, MeromorphicOn (F i) (V i))
    (hcompat : ∀ i j, ∀ z ∈ V i ∩ V j, F i =ᶠ[𝓝[≠] z] F j) :
    ∃ G : ℂ → E, MeromorphicNFOn G (⋃ i, V i) ∧ ∀ i, ∀ z ∈ V i, G =ᶠ[𝓝[≠] z] F i := by
  classical
  let G : ℂ → E := fun w =>
    if hw : ∃ i, w ∈ V i then toMeromorphicNFAt (F hw.choose) w w else 0
  have key : ∀ i, ∀ z ∈ V i, ∀ᶠ w in 𝓝[≠] z, G w = F i w := fun i z hz => by
    filter_upwards [(hF i z hz).eventually_analyticAt,
      eventually_nhdsWithin_of_eventually_nhds ((hV i).mem_nhds hz)] with w hw hwi
    have hex : ∃ j, w ∈ V j := ⟨i, hwi⟩
    rw [show G w = _ from dif_pos hex]
    exact toMeromorphicNFAt_eq_of_eventuallyEq (hF _ w hex.choose_spec) hw
      (hcompat _ _ w ⟨hex.choose_spec, hwi⟩)
  refine ⟨G, fun z hz => ?_, key⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  have hex : ∃ j, z ∈ V j := ⟨i, hi⟩
  have hj := hF _ z hex.choose_spec
  have hev : G =ᶠ[𝓝 z] toMeromorphicNFAt (F hex.choose) z := by
    refine eventuallyEq_nhdsWithin_iff.1 (Filter.EventuallyEq.trans (key _ z hex.choose_spec)
      hj.eq_nhdsNE_toMeromorphicNFAt) |>.mono fun w hw => ?_
    by_cases hwz : w = z
    · subst hwz
      exact dif_pos hex
    · exact hw hwz
  exact (meromorphicNFAt_congr hev).2 meromorphicNFAt_toMeromorphicNFAt

omit [CompleteSpace E] in
/-- Cramer's rule for meromorphic linear systems in finite dimension. -/
theorem exists_meromorphicOn_solve [FiniteDimensional ℂ E] {T : ℂ → E →L[ℂ] E} {w : ℂ → E}
    {V : Set ℂ} (hT : MeromorphicOn T V) (hw : MeromorphicOn w V) :
    ∃ H : ℂ → E, MeromorphicOn H V ∧
      ∀ x, IsUnit (T x) → ∀ v, T x v = w x → H x = v := by
  classical
  let b := finBasis ℂ E
  let A : ℂ → Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ := fun x =>
    LinearMap.toMatrix b b (T x : E →ₗ[ℂ] E)
  have hco : ∀ {f : ℂ → E}, MeromorphicOn f V → ∀ i, MeromorphicOn (fun x => b.repr (f x) i) V :=
    fun {f} hf i z hz => by
      obtain ⟨n, hn⟩ := hf z hz
      refine ⟨n, ?_⟩
      have := ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp hn
      simpa [Function.comp_def] using this
  have hentry : ∀ i j, MeromorphicOn (fun x => A x i j) V := fun i j z hz => by
    obtain ⟨n, hn⟩ := hT z hz
    refine ⟨n, ?_⟩
    have := ((LinearMap.toContinuousLinearMap (b.coord i)).comp
      (ContinuousLinearMap.apply ℂ E (b j))).analyticAt _ |>.comp hn
    simpa [A, LinearMap.toMatrix_apply, Function.comp_def] using this
  have hdet : ∀ (B : ℂ → Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ),
      (∀ i j, MeromorphicOn (fun x => B x i j) V) → MeromorphicOn (fun x => (B x).det) V := by
    intro B hB z hz
    simp only [Matrix.det_apply']
    exact MeromorphicAt.fun_sum fun σ _ =>
      (MeromorphicAt.const _ z).mul (MeromorphicAt.fun_prod fun i _ => hB _ _ z hz)
  have hadj : ∀ i j, MeromorphicOn (fun x => (A x).adjugate i j) V := fun i j => by
    simp only [Matrix.adjugate_apply]
    refine hdet _ fun k l z hz => ?_
    simp only [Matrix.updateRow_apply]
    by_cases h : k = j
    · simp [h, MeromorphicAt.const]
    · simpa [h] using hentry k l z hz
  refine ⟨fun x => ((A x).det)⁻¹ •
    ∑ i, (∑ j, (A x).adjugate i j * b.repr (w x) j) • b i, fun z hz => ?_, fun x hx v hv => ?_⟩
  · refine (hdet A hentry z hz).inv.smul (MeromorphicAt.fun_sum fun i _ => ?_)
    exact (MeromorphicAt.fun_sum fun j _ => (hadj i j z hz).mul (hco hw j z hz)).smul
      (MeromorphicAt.const _ z)
  · have hd : (A x).det ≠ 0 := by
      simp only [A, LinearMap.det_toMatrix]
      exact (LinearMap.isUnit_det _ (hx.map (ContinuousLinearMap.toLinearMapRingHom))).ne_zero
    have hmul : ∀ j, b.repr (w x) j = ((A x).mulVec (b.repr v)) j := fun j => by
      rw [LinearMap.toMatrix_mulVec_repr]
      simp [hv]
    have hrec : ∀ i, ∑ j, (A x).adjugate i j * b.repr (w x) j = (A x).det * b.repr v i := by
      intro i
      have : (A x).adjugate.mulVec ((A x).mulVec (b.repr v)) = (A x).det • ⇑(b.repr v) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, hmul] using congrFun this i
    show (A x).det⁻¹ • ∑ i, (∑ j, (A x).adjugate i j * b.repr (w x) j) • b i = v
    have hsum : ∀ i, (∑ j, (A x).adjugate i j * b.repr (w x) j) • b i =
        (A x).det • (b.repr v i • b i) := fun i => by rw [hrec, mul_smul]
    simp_rw [hsum]
    rw [← Finset.smul_sum, inv_smul_smul₀ hd, b.sum_repr]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [CompleteSpace E] in
/-- A continuous linear map preserves meromorphy. -/
theorem MeromorphicAt.continuousLinearMap_apply (Λ : E →L[ℂ] F) {z : ℂ} {u : ℂ → E}
    (hu : MeromorphicAt u z) : MeromorphicAt (fun x => Λ (u x)) z := by
  obtain ⟨n, hn⟩ := hu
  refine ⟨n, ?_⟩
  simpa [Function.comp_def] using (Λ.analyticAt _).comp hn

omit [CompleteSpace E] in
/-- A small multiple does not destroy the invertibility of a system. -/
theorem eventually_isUnit_comp_smul_add [CompleteSpace (E →L[ℂ] E)] (Λ : E →L[ℂ] E →L[ℂ] F)
    (Ρ : E →L[ℂ] E →L[ℂ] F) (L : F →L[ℂ] E) (P : E) {u : ℂ → E} (hu : ContinuousAt u 0)
    (h : L.comp (Ρ (u 0)) = 1) :
    ∀ᶠ y in 𝓝 (0 : ℂ), IsUnit (L.comp (y • Λ P + Ρ (u y))) := by
  have hcont : ContinuousAt (fun y : ℂ => L.comp (y • Λ P + Ρ (u y))) 0 :=
    (ContinuousLinearMap.compL ℂ E F E L).continuous.continuousAt.comp
      ((continuousAt_id.smul continuousAt_const).add (Ρ.continuous.continuousAt.comp hu))
  refine hcont.preimage_mem_nhds (Units.isOpen.mem_nhds ?_)
  show IsUnit (L.comp ((0 : ℂ) • Λ P + Ρ (u 0)))
  rw [zero_smul, zero_add, h]
  exact isUnit_one

omit [CompleteSpace E] in
/-- The solution of a linear system whose coefficients are meromorphic on an open set is
meromorphic there, when the system is invertible near one point. -/
theorem exists_meromorphicOn_of_system [FiniteDimensional ℂ E] [CompleteSpace (E →L[ℂ] E)]
    (Λ : E →L[ℂ] E →L[ℂ] F) (M Q : E →L[ℂ] F) (L : F →L[ℂ] E) {u S v : ℂ → E} {V : Set ℂ}
    {x₁ : ℂ}
    (hunit : IsUnit (L.comp (Λ (u x₁) + M))) (hu : ContinuousAt u x₁) (hS : MeromorphicOn S V)
    (hSu : S =ᶠ[𝓝[≠] x₁] u) (heq : ∀ᶠ x in 𝓝[≠] x₁, (Λ (u x) + M) (v x) = Q (u x)) :
    ∃ H : ℂ → E, MeromorphicOn H V ∧ H =ᶠ[𝓝[≠] x₁] v := by
  have hT : MeromorphicOn (fun x => L.comp (Λ (S x) + M)) V := fun z hz =>
    (((hS z hz).continuousLinearMap_apply Λ).add
      (MeromorphicAt.const M z)).continuousLinearMap_apply
      (ContinuousLinearMap.compL ℂ E F E L)
  obtain ⟨H, hH, hHsolve⟩ := exists_meromorphicOn_solve hT
    (w := fun x => (L.comp Q) (S x)) fun z hz => (hS z hz).continuousLinearMap_apply _
  have hev : ∀ᶠ x in 𝓝 x₁, IsUnit (L.comp (Λ (u x) + M)) :=
    ((ContinuousLinearMap.compL ℂ E F E L).continuous.continuousAt.comp
      ((Λ.continuous.continuousAt.comp hu).add continuousAt_const)).preimage_mem_nhds
      (Units.isOpen.mem_nhds hunit)
  refine ⟨H, hH, ?_⟩
  filter_upwards [hSu, eventually_nhdsWithin_of_eventually_nhds hev, heq] with x hSx hx hvx
  exact hHsolve x (by simpa [hSx] using hx) _ (by simp [hSx, ← hvx])

end Meromorphic

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- `P ↦ (Z ↦ (η, ζ) ↦ [P η, Z ζ])`. -/
def leftSystem : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g →L[ℂ] g) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => LinearMap.toContinuousLinearMap
        { toFun := fun Z => ((ContinuousLinearMap.compL ℂ g g g).flip Z).comp (adCLM.comp P)
          map_add' := fun Z Z' => by ext η ζ; simp
          map_smul' := fun r Z => by ext η ζ; simp }
      map_add' := fun P P' => by ext Z η ζ; simp
      map_smul' := fun r P => by ext Z η ζ; simp }

/-- `Q ↦ (Z ↦ (η, ζ) ↦ Z [Qᵗ η, ζ])`. -/
def rightSystem : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g →L[ℂ] g) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q => LinearMap.toContinuousLinearMap
        { toFun := fun Z => (ContinuousLinearMap.compL ℂ g g g Z).comp
            (adCLM.comp (killingAdjoint Q))
          map_add' := fun Z Z' => by ext η ζ; simp
          map_smul' := fun r Z => by ext η ζ; simp }
      map_add' := fun Q Q' => by ext Z η ζ; simp
      map_smul' := fun r Q => by ext Z η ζ; simp }

/-- `P ↦ (η, ζ) ↦ -P [Q ζ, η]`. -/
def systemValue (Q : g →L[ℂ] g) : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g →L[ℂ] g) :=
  -((ContinuousLinearMap.compL ℂ g (g →L[ℂ] g) (g →L[ℂ] g)).flip (adCLM.comp Q).flip).comp
    (ContinuousLinearMap.compL ℂ g g g)

omit [IsSimple ℂ g] in
@[simp]
theorem systemValue_apply (Q P : g →L[ℂ] g) (η ζ : g) :
    systemValue Q P η ζ = -P ⁅Q ζ, η⁆ := by
  simp [systemValue]

theorem spectralEquation_iff_system {R : ℂ → (g →L[ℂ] g)} {x y : ℂ} :
    SpectralEquation R x y ↔
      (leftSystem (R x) + rightSystem (R y)) (R (x + y)) = systemValue (R y) (R x) := by
  have key : ∀ η ζ : g, (leftSystem (R x) + rightSystem (R y)) (R (x + y)) η ζ -
      systemValue (R y) (R x) η ζ = ⁅R x η, R (x + y) ζ⁆ + R x ⁅R y ζ, η⁆ +
        R (x + y) ⁅killingAdjoint (R y) η, ζ⁆ := fun η ζ => by
    simp [leftSystem, rightSystem]
    abel
  refine ⟨fun h => ?_, fun h η ζ => ?_⟩
  · ext η ζ
    exact sub_eq_zero.1 ((key η ζ).trans (h η ζ))
  · rw [← key, h, sub_self]

theorem rightSystem_id_injective {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (rightSystem (c • ContinuousLinearMap.id ℂ g)) := fun Z Z' h => by
  have hZ : ∀ η ζ : g, Z ⁅η, ζ⁆ = Z' ⁅η, ζ⁆ := fun η ζ => smul_right_injective g hc <| by
    simpa [rightSystem, killingAdjoint_id] using congrArg (fun B : (g →L[ℂ] g →L[ℂ] g) => B η ζ) h
  exact ContinuousLinearMap.coe_injective (linearMap_ext_lie (f := (Z : g →ₗ[ℂ] g))
    (f' := (Z' : g →ₗ[ℂ] g)) hZ)

namespace IsSolutionOn

variable {R : ℂ → (g →L[ℂ] g)} {U : Set ℂ}

/-- For small `y` the map `x ↦ R (x + y)` is, near one point, a meromorphic expression in `R x`,
which makes sense on every disc to which `R` extends. -/
theorem exists_translate (h : IsSolutionOn R U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x₁ : ℂ) (ε : ℝ), 0 < ε ∧ ε ≤ δ / 2 ∧ ‖x₁‖ < δ / 2 ∧
      ∀ y : ℂ, y ≠ 0 → ‖y‖ < ε → ∀ (V : Set ℂ) (S : ℂ → (g →L[ℂ] g)),
        MeromorphicOn S V → S =ᶠ[𝓝[≠] x₁] R →
        ∃ H : ℂ → (g →L[ℂ] g), MeromorphicOn H V ∧ H =ᶠ[𝓝[≠] x₁] fun x => R (x + y) := by
  obtain ⟨c, F, hc, hF, hF0, hR⟩ := h.exists_residue
  obtain ⟨x₁, hx₁, hx₁U, hax₁⟩ : ∃ x₁ : ℂ, ‖x₁‖ < δ / 2 ∧ x₁ ∈ U ∧ AnalyticAt ℂ R x₁ := by
    obtain ⟨x, hx, hx'⟩ := (h.eventually_mem_analyticAt.and
      (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : ℂ) (half_pos hδ)))
      ).exists
    exact ⟨x, by simpa using hx', hx⟩
  obtain ⟨L₀, hL₀⟩ := (rightSystem (c • ContinuousLinearMap.id ℂ g) :
      (g →L[ℂ] g) →ₗ[ℂ] (g →L[ℂ] g →L[ℂ] g)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (rightSystem_id_injective hc))
  let L : (g →L[ℂ] g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) := LinearMap.toContinuousLinearMap L₀
  -- the normalised system is near the identity for small `y`
  have hunit : ∀ᶠ y in 𝓝 (0 : ℂ),
      IsUnit (L.comp (y • leftSystem (R x₁) + rightSystem (F y))) :=
    by
      refine eventually_isUnit_comp_smul_add (E := g →L[ℂ] g) (F := g →L[ℂ] g →L[ℂ] g)
        leftSystem rightSystem L (R x₁) hF.continuousAt ?_
      ext1 Z
      rw [hF0]
      exact LinearMap.congr_fun hL₀ Z
  obtain ⟨ε, hε, hεall⟩ := Metric.mem_nhdsWithin_iff.1
    ((eventually_nhdsWithin_of_eventually_nhds hunit).and
      ((eventually_nhdsWithin_of_eventually_nhds (h.eventually_add_mem_analyticAt hx₁U hax₁)).and
        (h.eventually_mem_analyticAt.and hR)))
  refine ⟨x₁, min ε (δ / 2), lt_min hε (half_pos hδ), min_le_right _ _, hx₁,
    fun y hy hylt V S hS hSR => ?_⟩
  obtain ⟨hyunit, ⟨hxyU, haxy⟩, ⟨hyU, hay⟩, hRy⟩ :=
    hεall ⟨by simpa using lt_of_lt_of_le hylt (min_le_left _ _), hy⟩
  have hFy : F y = y • R y := by rw [hRy, smul_smul, mul_inv_cancel₀ hy, one_smul]
  have hunit₁ : IsUnit ((y • L).comp (leftSystem (R x₁) + rightSystem (R y))) := by
    convert hyunit using 1
    ext1 Z
    simp [hFy]
  refine exists_meromorphicOn_of_system (E := g →L[ℂ] g) (F := g →L[ℂ] g →L[ℂ] g) leftSystem
    (rightSystem (R y)) (systemValue (R y)) (y • L)
    hunit₁ hax₁.continuousAt hS hSR (eventually_nhdsWithin_of_eventually_nhds ?_)
  have hadd : Tendsto (fun x => x + y) (𝓝 x₁) (𝓝 (x₁ + y)) := (continuous_add_const y).tendsto x₁
  filter_upwards [h.isOpen.mem_nhds hx₁U, hax₁.eventually_analyticAt,
    hadd.eventually (h.isOpen.mem_nhds hxyU), hadd.eventually haxy.eventually_analyticAt]
    with x hxU hax hxyU' haxy'
  exact spectralEquation_iff_system.1 (h.equation x y hxU hyU hxyU' hax hay haxy')

/-- **Extension to the plane**: a solution on a connected neighbourhood of `0` agrees outside a
discrete set with a solution in normal form on the whole plane. -/
theorem exists_extension (h : IsSolutionOn R U) (hU : IsConnected U) :
    ∃ G : ℂ → (g →L[ℂ] g),
      IsSolutionOn G univ ∧ MeromorphicNFOn G univ ∧ R =ᶠ[codiscreteWithin U] G := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 h.isOpen 0 h.zero_mem
  obtain ⟨x₁, ε, hε, hεδ, hx₁, htr⟩ := h.exists_translate hδ
  have hRball : MeromorphicOn R (Metric.ball 0 δ) := fun z hz => h.meromorphic z (hδU hz)
  -- extensions to the discs of radius `δ + n ε`
  have hext : ∀ n : ℕ, ∃ S : ℂ → (g →L[ℂ] g), MeromorphicOn S (Metric.ball 0 (δ + n * ε)) ∧
      S =ᶠ[𝓝[≠] (0 : ℂ)] R := by
    intro n
    induction n with
    | zero => exact ⟨R, by simpa using hRball, EventuallyEq.rfl⟩
    | succ n ih =>
      obtain ⟨S, hS, hSR⟩ := ih
      set ρ : ℝ := δ + n * ε with hρ
      have hδρ : δ ≤ ρ := le_add_of_nonneg_right (by positivity)
      have hS₁ : S =ᶠ[𝓝[≠] x₁] R := meromorphicOn_propagate (convex_ball 0 δ).isPreconnected
        (fun z hz => hS z (Metric.ball_subset_ball hδρ hz)) hRball (Metric.mem_ball_self hδ) hSR
        (by rw [mem_ball_zero_iff]; linarith)
      have hpiece : ∀ y : {y : ℂ // ‖y‖ < ε}, ∃ H : ℂ → (g →L[ℂ] g),
          MeromorphicOn H (Metric.ball y.1 ρ) ∧ H =ᶠ[𝓝[≠] (0 : ℂ)] R := by
        rintro ⟨y, hy⟩
        by_cases hy0 : y = 0
        · subst hy0
          exact ⟨S, hS, hSR⟩
        obtain ⟨H, hH, hHx⟩ := htr y hy0 hy _ S hS hS₁
        refine ⟨fun z => H (z - y), fun z hz => ?_, ?_⟩
        · refine meromorphicAt_comp_sub_const_iff_meromorphicAt.2 (hH (z - y) ?_)
          simpa [mem_ball_zero_iff, dist_eq_norm] using hz
        have hsub : Metric.ball (0 : ℂ) δ ∩ Metric.ball y ρ ⊆ Metric.ball 0 δ := inter_subset_left
        refine meromorphicOn_propagate ((convex_ball 0 δ).inter (convex_ball y ρ)).isPreconnected
          (fun z hz => ?_) (fun z hz => hRball z (hsub hz)) (z₀ := x₁ + y) ?_ ?_
          ⟨Metric.mem_ball_self hδ, by rw [Metric.mem_ball, dist_zero_left]; linarith⟩
        · refine meromorphicAt_comp_sub_const_iff_meromorphicAt.2 (hH (z - y) ?_)
          simpa [mem_ball_zero_iff, dist_eq_norm] using hz.2
        · refine ⟨?_, ?_⟩
          · rw [mem_ball_zero_iff]
            linarith [norm_add_le x₁ y]
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
            linarith
        · have hm : Tendsto (fun z => z - y) (𝓝[≠] (x₁ + y)) (𝓝[≠] x₁) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · simpa using ((continuous_sub_right y).tendsto (x₁ + y)).mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with z hz h'
              exact hz (by rw [← h']; simp)
          filter_upwards [hm.eventually hHx] with z hz
          simpa using hz
      choose H hH hH0 using hpiece
      obtain ⟨G, hG, hGeq⟩ := exists_meromorphicNFOn_glue
        (fun y : {y : ℂ // ‖y‖ < ε} => Metric.ball y.1 ρ) (fun _ => Metric.isOpen_ball) H hH
        fun i j z hz => by
          refine meromorphicOn_propagate
            ((convex_ball i.1 ρ).inter (convex_ball j.1 ρ)).isPreconnected
            (fun w hw => hH i w hw.1) (fun w hw => hH j w hw.2)
            (z₀ := 0) ⟨?_, ?_⟩ ((hH0 i).trans (hH0 j).symm) hz
          · rw [Metric.mem_ball, dist_zero_left]; linarith [i.2]
          · rw [Metric.mem_ball, dist_zero_left]; linarith [j.2]
      refine ⟨G, fun z hz => (hG.meromorphicOn z ?_), ?_⟩
      · rw [mem_iUnion]
        rw [mem_ball_zero_iff] at hz
        by_cases hzρ : ‖z‖ < ρ
        · exact ⟨⟨0, by simpa using hε⟩, by simpa [mem_ball_zero_iff] using hzρ⟩
        have hzpos : 0 < ‖z‖ := by linarith
        set s : ℝ := (‖z‖ - ρ + ε) / 2 with hs
        push_cast at hz
        have hsε : s < ε := by rw [hs]; linarith
        have hs0 : 0 ≤ s := by rw [hs]; linarith
        refine ⟨⟨((s / ‖z‖ : ℝ) : ℂ) * z, ?_⟩, ?_⟩
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            div_mul_cancel₀ _ hzpos.ne']
          exact hsε
        · rw [Metric.mem_ball, dist_eq_norm,
            show z - ((s / ‖z‖ : ℝ) : ℂ) * z = ((1 - s / ‖z‖ : ℝ) : ℂ) * z by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, sub_mul, one_mul,
            div_mul_cancel₀ _ hzpos.ne']
          · rw [hs]; linarith
          · rw [sub_nonneg, div_le_one hzpos, hs]; linarith
      · exact (hGeq ⟨0, by simpa using hε⟩ 0 (Metric.mem_ball_self (by linarith))).trans
          (hH0 ⟨0, by simpa using hε⟩)
  choose S hS hS0 using hext
  have hδn : ∀ n : ℕ, 0 < δ + n * ε := fun n => add_pos_of_pos_of_nonneg hδ (by positivity)
  obtain ⟨G, hG, hGeq⟩ := exists_meromorphicNFOn_glue (fun n : ℕ => Metric.ball 0 (δ + n * ε))
    (fun _ => Metric.isOpen_ball) S hS fun i j z hz => by
      refine meromorphicOn_propagate ((convex_ball 0 _).inter (convex_ball 0 _)).isPreconnected
        (fun w hw => hS i w hw.1) (fun w hw => hS j w hw.2)
        ⟨Metric.mem_ball_self (hδn i), Metric.mem_ball_self (hδn j)⟩
        ((hS0 i).trans (hS0 j).symm) hz
  have huniv : (⋃ n : ℕ, Metric.ball (0 : ℂ) (δ + n * ε)) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ / ε)
    refine ⟨n, ?_⟩
    rw [mem_ball_zero_iff]
    rw [div_lt_iff₀ hε] at hn
    linarith
  rw [huniv] at hG
  have hG0 : G =ᶠ[𝓝[≠] (0 : ℂ)] R :=
    (hGeq 0 0 (Metric.mem_ball_self (hδn 0))).trans (hS0 0)
  have hGR : ∀ z ∈ U, G =ᶠ[𝓝[≠] z] R := fun z hz => meromorphicOn_propagate hU.isPreconnected
    (fun w _ => hG.meromorphicOn w (mem_univ w)) h.meromorphic h.zero_mem hG0 hz
  have hsame : ∀ z ∈ U, AnalyticAt ℂ R z → AnalyticAt ℂ G z → G z = R z := fun z hz hR hGz =>
    tendsto_nhds_unique (hGz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hGR z hz).symm)
  have han : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ G z :=
    (hG.meromorphicOn 0 (mem_univ 0)).eventually_analyticAt
  refine ⟨G, ⟨isOpen_univ, mem_univ _, hG.meromorphicOn, ?_, ?_⟩, hG, ?_⟩
  · -- the equation extends by the identity theorem, in each argument
    set Φ : ℂ → ℂ → g → g → g := fun x y η ζ => adCLM (G x η) (G (x + y) ζ) +
      G x (adCLM (G y ζ) η) + G (x + y) (adCLM (killingAdjoint (G y) η) ζ) with hΦ
    have hcodis : ∀ {f : ℂ → (g →L[ℂ] g)}, MeromorphicOn f univ →
        {z | AnalyticAt ℂ f z}ᶜ.Countable := fun hf => by
      simpa using hf.countable_compl_analyticAt_inter
    have hmerG : ∀ a : ℂ, MeromorphicOn (fun z => G (z + a)) univ := fun a z _ =>
      meromorphicAt_comp_add_const_iff_meromorphicAt.2 (hG.meromorphicOn _ (mem_univ _))
    have hgood : ∀ a : ℂ,
        IsPreconnected {z | AnalyticAt ℂ G z ∧ AnalyticAt ℂ (fun z => G (z + a)) z} := fun a => by
      have := (((hcodis hG.meromorphicOn).union
        (hcodis (hmerG a))).isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
      rw [compl_union, compl_compl, compl_compl] at this
      exact this
    have hbase : ∀ y : ℂ, ‖y‖ < δ / 2 → AnalyticAt ℂ G y → AnalyticAt ℂ R y → y ≠ 0 →
        ∀ x, AnalyticAt ℂ G x → AnalyticAt ℂ G (x + y) → ∀ η ζ, Φ x y η ζ = 0 := by
      intro y hy hGy hRy hy0 x hx hxy η ζ
      have hshift : ∀ z, AnalyticAt ℂ (fun z => G (z + y)) z ↔ AnalyticAt ℂ G (z + y) := fun z =>
        ⟨fun h' => by
          have := h'.comp_of_eq (f := fun w => w - y) (x := z + y) (by fun_prop) (by simp)
          simpa [Function.comp_def] using this,
        fun h' => h'.comp_of_eq (f := fun w => w + y) (by fun_prop) rfl⟩
      have han' : AnalyticOnNhd ℂ (fun z => Φ z y η ζ)
          {z | AnalyticAt ℂ G z ∧ AnalyticAt ℂ (fun z => G (z + y)) z} := fun z hz => by
        exact ((analyticAt_lie (analyticAt_apply hz.1 analyticAt_const)
          (analyticAt_apply hz.2 analyticAt_const)).add
          (analyticAt_apply hz.1 analyticAt_const)).add (analyticAt_apply hz.2 analyticAt_const)
      obtain ⟨x₀, ⟨hx₀U, hx₀R⟩, hx₀G, hx₀δ, hx₀y⟩ := (h.eventually_mem_analyticAt.and
        (han.and ((eventually_nhdsWithin_of_eventually_nhds
          (Metric.ball_mem_nhds (0 : ℂ) (half_pos hδ))).and
          (eventually_nhdsWithin_of_eventually_nhds
            (((continuous_add_const y).tendsto' 0 y (by simp)).eventually
              (hGy.eventually_analyticAt.and hRy.eventually_analyticAt)))))).exists
      refine han'.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hgood y) (z₀ := x₀)
        ⟨hx₀G, (hshift _).2 hx₀y.1⟩ ?_ ⟨hx, (hshift _).2 hxy⟩
      filter_upwards [hx₀R.eventually_analyticAt, hx₀G.eventually_analyticAt,
        Metric.isOpen_ball.mem_nhds hx₀δ,
        ((continuous_add_const y).tendsto x₀).eventually
          (hx₀y.1.eventually_analyticAt.and hx₀y.2.eventually_analyticAt)] with z hzR hzG hzδ hzy
      have hzU : z ∈ U := hδU (Metric.ball_subset_ball (by linarith) hzδ)
      have hyU : y ∈ U := hδU (by rw [mem_ball_zero_iff]; linarith)
      have hzyU : z + y ∈ U := hδU (by
        rw [mem_ball_zero_iff] at hzδ ⊢
        linarith [norm_add_le z y])
      have := h.equation z y hzU hyU hzyU hzR hRy hzy.2 η ζ
      simp only [hΦ, adCLM_apply, Pi.zero_apply]
      rw [hsame z hzU hzR hzG, hsame y hyU hRy hGy, hsame _ hzyU hzy.2 hzy.1]
      exact this
    intro x y _ _ _ hx hy hxy η ζ
    have hshift : ∀ z, AnalyticAt ℂ G (z + x) → AnalyticAt ℂ (fun z => G (z + x)) z :=
      fun z h' => h'.comp_of_eq (f := fun w => w + x) (by fun_prop) rfl
    have han' : AnalyticOnNhd ℂ (fun z => Φ x z η ζ)
        {z | AnalyticAt ℂ G z ∧ AnalyticAt ℂ (fun z => G (z + x)) z} := fun z hz => by
      have hz2 : AnalyticAt ℂ (fun z => G (x + z)) z := by simpa [add_comm x] using hz.2
      exact ((analyticAt_lie analyticAt_const (analyticAt_apply hz2 analyticAt_const)).add
        (analyticAt_apply analyticAt_const
          (analyticAt_lie (analyticAt_apply hz.1 analyticAt_const) analyticAt_const))).add
        (analyticAt_apply hz2 (analyticAt_lie
          (analyticAt_apply ((killingAdjoint : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g)).comp_analyticOnNhd
            (s := {z}) (fun _ h => h ▸ hz.1) z rfl) analyticAt_const)
          analyticAt_const))
    obtain ⟨y₀, hy₀G, hy₀R, hy₀δ, hy₀ne, hy₀x⟩ := (han.and
      ((h.eventually_mem_analyticAt.mono fun _ h => h.2).and
        ((eventually_nhdsWithin_of_eventually_nhds
          (Metric.ball_mem_nhds (0 : ℂ) (half_pos hδ))).and (eventually_mem_nhdsWithin.and
            (eventually_nhdsWithin_of_eventually_nhds
              (((continuous_const_add x).tendsto' 0 x (by simp)).eventually
                hx.eventually_analyticAt)))))).exists
    have := han'.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hgood x) (z₀ := y₀)
      ⟨hy₀G, hshift _ (by rwa [add_comm])⟩ (by
        filter_upwards [hy₀G.eventually_analyticAt, hy₀R.eventually_analyticAt,
          Metric.isOpen_ball.mem_nhds hy₀δ, isOpen_ne.mem_nhds hy₀ne,
          ((continuous_const_add x).tendsto y₀).eventually hy₀x.eventually_analyticAt]
          with z hzG hzR hzδ hz0 hzx
        exact hbase z (by simpa using hzδ) hzG hzR hz0 x hx hzx η ζ)
      ⟨hy, hshift _ (by rwa [add_comm])⟩
    simpa [hΦ] using this
  · filter_upwards [hG0, h.nondegenerate] with z hz hz'
    rwa [hz]
  · refine mem_codiscreteWithin.2 fun z hz => ?_
    rw [disjoint_principal_right]
    filter_upwards [hGR z hz] with w hw
    simp [hw]

end IsSolutionOn

end LieAlgebra
