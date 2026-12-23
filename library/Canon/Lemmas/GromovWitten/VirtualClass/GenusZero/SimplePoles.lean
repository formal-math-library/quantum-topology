/-
Functions with simple poles on curves of genus zero near a given one.
-/
import Canon.Lemmas.GromovWitten.Functions.Existence
import Canon.Lemmas.GromovWitten.VirtualClass.FibreLimit
import Mathlib.Topology.Instances.Matrix

/-!
# Functions with simple poles in genus zero

On a stable curve of genus zero there are functions with simple poles at the marked points and any
residues.  Conditions on their values at other marked points that have only one solution on the
model curve `D(w₀)` also have one on the model curves `D(w)` near it, and it depends continuously on
`w`.

## Main results

* `GromovWitten.exists_linear_simple_poles`: the functions on one curve.
* `GromovWitten.exists_tendsto_simple_poles`: the solutions on nearby curves.
-/

open Filter Function Set Topology StableMappingClass.Moduli StableMappingClass.Moduli.CoverDiscs
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- Linear equations that converge to equations with only one solution have solutions that converge
to it. -/
theorem exists_tendsto_of_linear {α : Type*} {l : Filter α} {n : ℕ}
    {L : α → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ} {L₀ : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ}
    (hL : ∀ v, Tendsto (fun a => L a v) l (𝓝 (L₀ v))) (h₀ : Injective L₀) (v₀ : Fin n → ℂ) :
    ∃ v : α → Fin n → ℂ, Tendsto v l (𝓝 v₀) ∧ ∀ᶠ a in l, L a (v a) = L₀ v₀ := by
  have hM : Tendsto (fun a => LinearMap.toMatrix' (L a)) l (𝓝 (LinearMap.toMatrix' L₀)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      simpa [LinearMap.toMatrix'_apply] using tendsto_pi_nhds.1 (hL (Pi.single j 1)) i
  have hdet : (LinearMap.toMatrix' L₀).det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo L₀ h₀)).ne_zero
  refine ⟨fun a => (LinearMap.toMatrix' (L a))⁻¹.mulVec (L₀ v₀), ?_, ?_⟩
  · have h1 : ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹.mulVec (L₀ v₀))
        (LinearMap.toMatrix' L₀) :=
      (continuous_id.matrix_mulVec continuous_const).continuousAt.comp
        (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hdet.isUnit.unit))
    have h2 := h1.tendsto.comp hM
    rwa [show (LinearMap.toMatrix' L₀)⁻¹.mulVec (L₀ v₀) = v₀ by
      rw [← LinearMap.toMatrix'_mulVec L₀ v₀, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mulVec]] at h2
  · filter_upwards [((continuous_id.matrix_det).tendsto _).comp hM |>.eventually_ne hdet] with a ha
    have ha : (LinearMap.toMatrix' (L a)).det ≠ 0 := ha
    rw [← LinearMap.toMatrix'_mulVec (L a), Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ha.isUnit, Matrix.one_mulVec]

section Curve

variable {n : ℕ} {C : StableNodalCurve 0 n} {F : CoverDiscs C}

/-- **Functions with simple poles in genus zero** have any residues.  They can be chosen linearly,
with the value `0` at a given point. -/
theorem exists_linear_simple_poles {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    (hN : ∃ f P r, F.Normalises f P r) (y : F.Carrier w hw) :
    ∃ E : (Fin n → ℂ) →ₗ[ℂ] F.Carrier w hw → ℂ, ∀ s, E s y = 0 ∧
      IsPolarFunction (F.curve w hN hw)
        (fun i P => s i / (markCoord F w hw i P - w.2.2 i)) (E s) := by
  have hz := taylorCoord_markCoord (F := F) hw
  obtain ⟨E, hE⟩ := exists_linear_isPolarFunction (F.curve w hN hw) (fun _ => 1)
    fun i P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P)
  have := (F.curve w hN hw).compactSpace
  have : Subsingleton (RiemannSurface.regularOneForms (F.curve w hN hw).node) :=
    Module.finrank_zero_iff.1 (RiemannSurface.finrank_regularOneForms _)
  have hmem (s : Fin n → ℂ) : (fun i _ => s i) ∈ principalCoefficients (F.curve w hN hw)
      (fun _ => 1) fun i P => taylorCoord 1 1 (w.2.2 i) (markCoord F w hw i P) :=
    mem_principalCoefficients.2 ((exists_isPolarFunction_iff
      (meromorphicAt_principalParts (fun i => (hz i).1) _)).2 fun θ hθ => by
        obtain rfl : θ = 0 := congrArg Subtype.val (Subsingleton.elim ⟨θ, hθ⟩ 0)
        refine Finset.sum_eq_zero fun i _ => TopologicalRecursion.residue_eq_zero_of_analyticAt ?_
        simpa using analyticAt_const)
  let J := E ∘ₗ LinearMap.codRestrict _ (LinearMap.pi fun i => LinearMap.pi fun _ =>
    LinearMap.proj i) hmem
  refine ⟨J - LinearMap.pi fun _ => LinearMap.proj y ∘ₗ J, fun s => ⟨sub_self _, ?_⟩⟩
  refine (congrArg (IsPolarFunction _ · _) ?_).mp ((hE ⟨_, hmem s⟩).add_const (-(J s y)))
  funext i P
  simp [principalParts, taylorCoord, div_eq_mul_inv]

end Curve

variable {n : ℕ} {α : Type*} {l : Filter α}

/-- The values at the marked points converge with the residues and the value at one point.  At a
pole this is the value of the regular part. -/
theorem tendsto_markPoint_of_simple_poles {g : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
    {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8} {w₀ : Param F.crit C.nodes n}
    {hw₀ : ‖w₀‖ < 1 / 8} {hN : ∃ f P r, F.Normalises f P r} (hwl : Tendsto w l (𝓝 w₀))
    {s : α → Fin n → ℂ} {s₀ : Fin n → ℂ} (hs : ∀ i, Tendsto (fun a => s a i) l (𝓝 (s₀ i)))
    {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ} {Φ₀ : F.Carrier w₀ hw₀ → ℂ}
    (hΦ : ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a))
      (fun i P => s a i / (markCoord F (w a) (hw a) i P - (w a).2.2 i)) (Φ a))
    (hΦ₀ : IsPolarFunction (F.curve w₀ hN hw₀)
      (fun i P => s₀ i / (markCoord F w₀ hw₀ i P - w₀.2.2 i)) Φ₀) {y : F.core}
    (hy : ∀ i, markCore F w₀ hw₀ i ≠ y)
    (hlim : Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) y)) l (𝓝 (Φ₀ (F.ofCore w₀ hw₀ y))))
    (i : Fin n) : Tendsto (fun a => Φ a (F.markPoint (w a) (hw a) i)) l
      (𝓝 (Φ₀ (F.markPoint w₀ hw₀ i))) := by
  obtain ⟨ρ, h⟩ := exists_polarPartsTendsto_simple hwl hs
  obtain ⟨-, hc, hl⟩ := h.tendstoLocallyUniformlyOn_regular hΦ hΦ₀ hy hlim i
  have h1 := tendsto_apply_of_tendstoLocallyUniformlyOn hl Metric.isOpen_ball hc.continuousOn
    tendsto_id (Metric.mem_ball_self (half_pos h.pos)) tendsto_const_nhds
  simpa [discPoint_mark] using h1

variable {C : StableNodalCurve 0 n} {F : CoverDiscs C} {w : α → Param F.crit C.nodes n}
  {hw : ∀ a, ‖w a‖ < 1 / 8} {w₀ : Param F.crit C.nodes n} {hw₀ : ‖w₀‖ < 1 / 8}
  {hN : ∃ f P r, F.Normalises f P r}

/-- **Functions with simple poles on nearby curves.**  In genus zero let a function on `D(w₀)` have
simple poles at marked points in `S`, and let there be no other function with poles in `S` for which
the differences of the values at `τ i`, for `i` in `S`, and at `i₁` are the same, except for
constants.  Then the model curves `D(w)` near `D(w₀)` have functions with poles in `S` and the same
values at these points, and they converge to the given one. -/
theorem exists_tendsto_simple_poles (hwl : Tendsto w l (𝓝 w₀)) {S : Set (Fin n)}
    {τ : Fin n → Fin n} {i₁ : Fin n} {s₀ : Fin n → ℂ} {Φ₀ : F.Carrier w₀ hw₀ → ℂ}
    (hs₀ : ∀ i ∉ S, s₀ i = 0) (hΦ₀ : IsPolarFunction (F.curve w₀ hN hw₀)
      (fun i P => s₀ i / (markCoord F w₀ hw₀ i P - w₀.2.2 i)) Φ₀)
    (hU : ∀ (b : Fin n → ℂ) (G : F.Carrier w₀ hw₀ → ℂ), (∀ i ∉ S, b i = 0) →
      IsPolarFunction (F.curve w₀ hN hw₀)
        (fun i P => b i / (markCoord F w₀ hw₀ i P - w₀.2.2 i)) G →
      (∀ i ∈ S, G (F.markPoint w₀ hw₀ (τ i)) = G (F.markPoint w₀ hw₀ i₁)) → b = 0) :
    ∃ (s : α → Fin n → ℂ) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ),
      (∀ i, Tendsto (fun a => s a i) l (𝓝 (s₀ i))) ∧
      (∀ K : Set F.core, IsCompact K → (∀ i, markCore F w₀ hw₀ i ∉ K) →
        TendstoUniformlyOn (fun a x => Φ a (F.ofCore (w a) (hw a) x))
          (fun x => Φ₀ (F.ofCore w₀ hw₀ x)) l K) ∧
      (∀ a, IsPolarFunction (F.curve (w a) hN (hw a))
        (fun i P => s a i / (markCoord F (w a) (hw a) i P - (w a).2.2 i)) (Φ a)) ∧
      ∀ᶠ a in l, (∀ i ∉ S, s a i = 0) ∧
        Φ a (F.markPoint (w a) (hw a) i₁) = Φ₀ (F.markPoint w₀ hw₀ i₁) ∧
        ∀ i ∈ S, Φ a (F.markPoint (w a) (hw a) (τ i)) = Φ₀ (F.markPoint w₀ hw₀ (τ i)) := by
  classical
  set y := F.collarPoint (.inl ⟨0, F.crit_pos⟩)
  have hy (i : Fin n) : markCore F w₀ hw₀ i ≠ y := FixedMaps.markCore_ne_collarPoint
  choose E hE using fun a => exists_linear_simple_poles (hw a) hN (F.ofCore (w a) (hw a) y)
  obtain ⟨E₀, hE₀⟩ := exists_linear_simple_poles hw₀ hN (F.ofCore w₀ hw₀ y)
  have hmark {s : α → Fin n → ℂ} {s₀ : Fin n → ℂ} (hs : Tendsto s l (𝓝 s₀)) (i : Fin n) :
      Tendsto (fun a => E a (s a) (F.markPoint (w a) (hw a) i)) l
        (𝓝 (E₀ s₀ (F.markPoint w₀ hw₀ i))) :=
    tendsto_markPoint_of_simple_poles (Φ := fun a => E a (s a)) hwl (tendsto_pi_nhds.1 hs)
      (.of_forall fun a => (hE a _).2) (hE₀ _).2 hy
      (by simp only [(hE _ _).1, (hE₀ _).1]; exact tendsto_const_nhds) i
  -- the equations for the residues
  let L {X : Type _} (E : (Fin n → ℂ) →ₗ[ℂ] X → ℂ) (p : Fin n → X) :
      (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ := LinearMap.pi fun i => if i ∈ S then
    LinearMap.proj (φ := fun _ => ℂ) (p (τ i)) ∘ₗ E - LinearMap.proj (φ := fun _ => ℂ) (p i₁) ∘ₗ E
      else LinearMap.proj i
  have hL₁ {X : Type _} (E : (Fin n → ℂ) →ₗ[ℂ] X → ℂ) (p : Fin n → X) (s) {i} (hi : i ∈ S) :
      L E p s i = E s (p (τ i)) - E s (p i₁) := by simp [L, hi]
  have hL₂ {X : Type _} (E : (Fin n → ℂ) →ₗ[ℂ] X → ℂ) (p : Fin n → X) (s) {i} (hi : i ∉ S) :
      L E p s i = s i := by simp [L, hi]
  obtain ⟨s, hs, hsL⟩ := exists_tendsto_of_linear (L := fun a => L (E a) (F.markPoint (w a) (hw a)))
    (L₀ := L E₀ (F.markPoint w₀ hw₀)) (fun v => tendsto_pi_nhds.2 fun i => by
      by_cases hi : i ∈ S
      · simp only [hL₁ _ _ _ hi]
        exact (hmark tendsto_const_nhds _).sub (hmark tendsto_const_nhds _)
      · simp only [hL₂ _ _ _ hi]
        exact tendsto_const_nhds) ((injective_iff_map_eq_zero _).2 fun b hb => hU b (E₀ b)
      (fun i hi => (hL₂ _ _ _ hi).symm.trans (congrFun hb i)) (hE₀ b).2 fun i hi =>
        sub_eq_zero.1 ((hL₁ _ _ _ hi).symm.trans (congrFun hb i))) s₀
  obtain ⟨c, hc⟩ : ∃ c, ∀ P : F.Carrier w₀ hw₀, Φ₀ P = E₀ s₀ P + c :=
    hΦ₀.exists_eq_add (hE₀ s₀).2
  have hp := fun a => (hE a (s a)).2.add_const (Φ₀ (F.markPoint w₀ hw₀ i₁) -
    E a (s a) (F.markPoint (w a) (hw a) i₁))
  refine ⟨s, _, tendsto_pi_nhds.1 hs, fun K hK hKm => ?_, hp, ?_⟩
  · obtain ⟨ρ, h⟩ := exists_polarPartsTendsto_simple hwl (tendsto_pi_nhds.1 hs)
    refine h.tendstoUniformlyOn_core (.of_forall hp) hΦ₀ hy ?_ hK hKm
    simp only [(hE _ _).1, zero_add]
    rw [show Φ₀ (F.ofCore w₀ hw₀ y) = Φ₀ (F.markPoint w₀ hw₀ i₁) - E₀ s₀ (F.markPoint w₀ hw₀ i₁) by
      rw [hc, (hE₀ _).1, hc, zero_add, add_sub_cancel_left]]
    exact (hmark hs i₁).const_sub _
  · filter_upwards [hsL] with a ha
    refine ⟨fun i hi => ?_, add_sub_cancel _ _, fun i hi => ?_⟩
    · rw [← hL₂ (E a) (F.markPoint (w a) (hw a)) (s a) hi, ha, hL₂ _ _ _ hi, hs₀ i hi]
    · have h := congrFun ha i
      rw [hL₁ _ _ _ hi, hL₁ _ _ _ hi] at h
      linear_combination h - hc (F.markPoint w₀ hw₀ (τ i)) + hc (F.markPoint w₀ hw₀ i₁)

end GromovWitten
