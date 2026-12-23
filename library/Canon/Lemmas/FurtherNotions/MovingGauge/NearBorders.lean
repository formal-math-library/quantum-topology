/-
Framings whose vectors and functions converge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Near borders

Let borders with one matrix frame a Fredholm operator between Banach spaces.  If their vectors and
functions converge to those of a framing, then in the end they give the same orientation.

## Main results

* `FurtherNotions.MovingGauge.eventually_relSign_eq_one`: the relative sign.
-/

open Filter Topology SingularInstanton
open FloerAnalysis.Orientation (Realisation)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherNotions.MovingGauge

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {U₀ : Submodule ℝ U} {T₀ : Submodule ℝ T}
  {Q₀ : Set (U → ℝ)} {R : Realisation U₀ T₀ Q₀ W E} {D : U → T} {L : W →L[ℝ] E} {b : Border U T}

/-- The solutions of an equation with further unknowns depend continuously on the right-hand
side. -/
private theorem exists_tendsto_solve (hD : R.Realises D L) (hL : IsFredholm L)
    (hb : b.IsFraming D U₀ T₀ Q₀) {f : ℕ → T₀} (hf : Tendsto (fun i => R.tgt (f i)) atTop (𝓝 0)) :
    ∃ (u : ℕ → U₀) (p : ℕ → Fin b.m → ℝ), Tendsto (fun i => R.emb (u i)) atTop (𝓝 0) ∧
      Tendsto p atTop (𝓝 0) ∧ ∀ i, Border.solve D U₀ b.ψ b.Q b.M (f i, 0) = ((u i : U), p i) := by
  let S : Set E := Set.range R.tgt
  choose! h hh using fun (e : E) (he : e ∈ S) => he
  obtain ⟨x, hx, hx'⟩ := R.exists_continuousOn_solution (P := E) (S := S) (Dp := fun _ => D)
    (Lp := fun _ => L) (g := b) (fun _ _ => hD) (fun _ _ => hL) continuousOn_const
    (fun _ _ => hb) (f := fun e => h e) (fun e _ => (h e).2) (eF := id) (fun e he => (hh e he).symm)
    continuousOn_id (y := fun _ => 0) continuousOn_const
  have h0 : (0 : E) ∈ S := ⟨0, map_zero _⟩
  have h1 (i : ℕ) : R.tgt (f i) ∈ S := ⟨f i, rfl⟩
  have h2 {e : T₀} : h (R.tgt e) = e := R.tgt_injective (hh _ ⟨e, rfl⟩)
  choose u hu hu' using fun i => hx' _ (h1 i)
  have h3 : x 0 = 0 := by
    obtain ⟨v, hv, hv'⟩ := hx' 0 h0
    have h4 : h 0 = 0 := map_zero R.tgt ▸ h2
    have h5 : D 0 = 0 := hD.isLinearMap.map_zero
    have h6 : b.Q 0 = 0 := by simpa using hb.2.2.2.1 0 0 U₀.zero_mem
    have h7 : Border.solve D U₀ b.ψ b.Q b.M (0, 0) = (0, 0) := Border.solve_eq
      (hb.2.2.2.2 0 T₀.zero_mem 0) ⟨U₀.zero_mem, by simp [Border.extend, h5, h6]⟩
    rw [h4] at hv'
    have h8 := Prod.mk.inj (hv'.symm.trans h7)
    have h9 : v = 0 := Subtype.ext h8.1
    rw [h9, map_zero] at hv
    exact Prod.ext hv.symm h8.2
  have h4 : Tendsto (fun i => x (R.tgt (f i))) atTop (𝓝 0) := by
    have := (hx 0 h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hf, .of_forall h1⟩)
    rwa [h3] at this
  refine ⟨u, fun i => (x (R.tgt (f i))).2, ?_, ?_, fun i => ?_⟩
  · simp only [hu]
    exact (continuous_fst.tendsto _).comp h4
  · exact (continuous_snd.tendsto _).comp h4
  · have := hu' i
    rw [h2] at this
    exact this

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
private theorem pad_self (b : Border U T) :
    (b.padψ b.m, b.padQ b.n, b.padM b.m b.n) = (b.ψ, b.Q, b.M) := by
  refine Prod.ext (funext fun j => dif_pos j.2) (Prod.ext (funext fun u => funext fun k =>
    dif_pos k.2) ?_)
  ext k j
  simp [Border.padM]

/-- **Near borders** frame an operator alike: if the vectors and the functions of framings converge
to those of a framing, then in the end the relative sign is one. -/
theorem eventually_relSign_eq_one (hD : R.Realises D L) (hL : IsFredholm L)
    (hb : b.IsFraming D U₀ T₀ Q₀) {ψ : ℕ → Fin b.m → T} {Q : ℕ → U → Fin b.n → ℝ}
    {c : ℕ → Border U T} (hc : ∀ i, c i = ⟨b.m, b.n, ψ i, Q i, b.M⟩)
    (hc' : ∀ i, (c i).IsFraming D U₀ T₀ Q₀)
    (hψ : ∀ j, ∃ f : ℕ → T₀, (∀ i, ψ i j - b.ψ j = f i) ∧
      Tendsto (fun i => R.tgt (f i)) atTop (𝓝 0))
    (hQ : ∀ (u : ℕ → U₀) (v : U₀), Tendsto (fun i => R.emb (u i)) atTop (𝓝 (R.emb v)) → ∀ k,
      Tendsto (fun i => Q i (u i) k) atTop (𝓝 (b.Q v k))) :
    ∀ᶠ i in atTop, relSign D (U₀ : Set U) T₀ Q₀ (c i) b = 1 := by
  obtain rfl : c = fun i => ⟨b.m, b.n, ψ i, Q i, b.M⟩ := funext hc
  have h1 : Tendsto (fun i => Border.compMatrix D (U₀ : Set U) (ψ i) b.ψ (Q i) b.Q b.M b.M) atTop
      (𝓝 (Matrix.fromBlocks 1 (.of fun j k =>
        (Border.solve D U₀ b.ψ b.Q b.M (0, Pi.single k (1 : ℝ))).2 j) 0 1)) := by
    have h5 (u : ℕ → U₀) (v : U₀) (hu : Tendsto (fun i => R.emb (u i)) atTop (𝓝 (R.emb v)))
        (k : Fin b.n) : Tendsto (fun i => Q i (u i) k - b.Q (u i) k) atTop (𝓝 0) := by
      obtain ⟨l, hl⟩ := R.exists_form _ (hb.2.1 k)
      have h6 := (l.continuous.tendsto _).comp hu
      rw [← hl] at h6
      simpa using (hQ u v hu k).sub (h6.congr fun i => (hl (u i)).symm)
    refine tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun k => ?_
    simp only [Border.compMatrix, Matrix.of_apply, sub_self, Matrix.zero_mulVec, add_zero]
    rcases k with j | k
    · obtain ⟨f, hf, hf'⟩ := hψ j
      obtain ⟨u, p, hu, hp, h3⟩ := exists_tendsto_solve hD hL hb hf'
      simp only [Sum.elim_inl, hf, h3]
      rcases l with j' | k'
      · simpa [Matrix.one_apply] using (tendsto_pi_nhds.1 hp j').const_add
          ((1 : Matrix (Fin b.m) (Fin b.m) ℝ) j' j)
      · simpa using h5 u 0 (by simpa using hu) k'
    · obtain ⟨h3, -⟩ := Border.solve_spec (hb.2.2.2.2 0 T₀.zero_mem (Pi.single k 1)).exists
      simp only [Sum.elim_inr]
      rcases l with j' | k'
      · simp
      · simpa [Matrix.one_apply] using
          (h5 (fun _ => ⟨_, h3⟩) ⟨_, h3⟩ tendsto_const_nhds k').const_add
            ((1 : Matrix (Fin b.n) (Fin b.n) ℝ) k' k)
  have h2 := ((Continuous.matrix_det continuous_id).tendsto _).comp h1
  rw [id, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul] at h2
  have h3 (i : ℕ) := congrArg₂ (fun x y =>
    (Border.compMatrix D (U₀ : Set U) x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2).det)
      (pad_self (⟨b.m, b.n, ψ i, Q i, b.M⟩ : Border U T)) (pad_self b)
  have h4 := FarTopology.InstantonClosed.eventually_relSign_eq_sign (l := atTop)
    (D := fun _ : ℕ => D) (fun _ => hD.isLinearMap) hc' (g := fun _ => b)
    (fun _ => hb) (fun _ => rfl) (fun _ => rfl) one_ne_zero (h2.congr fun i => (h3 i).symm)
  simpa using h4

end FurtherNotions.MovingGauge
