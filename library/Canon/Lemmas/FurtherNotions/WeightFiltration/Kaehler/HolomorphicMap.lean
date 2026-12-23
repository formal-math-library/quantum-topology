/-
Regular maps of smooth projective varieties are holomorphic in holomorphic charts.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Chart

/-!
# Regular maps in holomorphic charts

Near each point the coframes of the image of a regular map can be chosen as a holomorphic function
of the coframes of the point.  So a regular map is holomorphic in holomorphic charts, and two
holomorphic charts that meet have the same dimension.

## Main definitions

* `FurtherNotions.WeightFiltration.HasHolomorphicRows f`: coframes of `f s` depend holomorphically on
  those of `s`.

## Main results

* `FurtherNotions.WeightFiltration.hasHolomorphicRows_of_isRegularPairMap`.
* `FurtherNotions.WeightFiltration.HasHolomorphicRows.differentiableOn`.
* `FurtherNotions.WeightFiltration.IsHolomorphicChart.dim_eq`.
-/

open Module Module.Grassmannian Set Topology Filter

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {n a b n' a' b' : ℕ}
  {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
  {S' : Set (Grassmannian ℂ (Fin n' → ℂ) a' × Grassmannian ℂ (Fin n' → ℂ) b')}

/-- Near each point, coframes of the image under `f` are a holomorphic function of the coframes of
the point. -/
def HasHolomorphicRows (f : S → S') : Prop :=
  ∀ (s : S) (A : Fin a ⊕ Fin b → Fin n → ℂ), IsRows s.1 A →
    ∃ G : (Fin a ⊕ Fin b → Fin n → ℂ) → Fin a' ⊕ Fin b' → Fin n' → ℂ, DifferentiableAt ℂ G A ∧
      ∀ᶠ A' in 𝓝 A, ∀ y : S, IsRows y.1 A' → IsRows (f y).1 (G A')

/-- The identity has holomorphic rows. -/
theorem hasHolomorphicRows_id : HasHolomorphicRows (id : S → S) := fun _ _ _ =>
  ⟨id, differentiableAt_id, Eventually.of_forall fun _ _ h => h⟩

/-- The coframe with the same ratios of Plücker coordinates as a family of numbers. -/
theorem isCoframe_of_proportional {c : ℕ} {W : Grassmannian ℂ (Fin n → ℂ) c}
    {F : (Fin c → Fin n → ℂ) → ℂ} {v : Fin c → Fin n → ℂ} (hv : F v ≠ 0)
    (h : ∀ φ, W.IsCoframe φ → ∀ w w', pluckerCoord φ w * F w' = pluckerCoord φ w' * F w) :
    W.IsCoframe (rowForm fun i j => F (Function.update v i (Pi.single j 1)) / F v) := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe W
  have hφv : pluckerCoord φ v ≠ 0 := fun h0 => by
    obtain ⟨w, hw⟩ := hφ.exists_pluckerCoord_ne_zero
    have := h φ hφ w v
    rw [h0, zero_mul] at this
    exact mul_ne_zero hw hv this
  have hA : (fun i j => F (Function.update v i (Pi.single j 1)) / F v) = fun i j =>
      pluckerCoord φ (Function.update v i (Pi.single j 1)) / pluckerCoord φ v :=
    funext₂ fun i j => (div_eq_div_iff hv hφv).2 ((mul_comm _ _).trans (h φ hφ _ _))
  rw [hA, rowForm_eq_rowForms]
  exact FurtherTheory.isCoframe_rowForms_pluckerCoord hφ hφv

/-- Regular maps are holomorphic in the coframes. -/
theorem hasHolomorphicRows_of_isRegularPairMap {f : S → S'} (hf : IsRegularPairMap S S' f) :
    HasHolomorphicRows f := by
  intro s A hA
  obtain ⟨F, G, hne, hprop⟩ := hf s
  obtain ⟨⟨v, hv⟩, w, hw⟩ := hne _ _ hA.1 hA.2
  let e := fun (p : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ)
    (A : Fin a ⊕ Fin b → Fin n → ℂ) =>
      MvPolynomial.eval (pairCoord (rowForm (A ∘ Sum.inl)) (rowForm (A ∘ Sum.inr))) p
  have he : ∀ p, Differentiable ℂ (e p) := fun p => differentiable_pairCoord_eval p
  refine ⟨fun A => Sum.elim
    (fun i j => e (F (Function.update v i (Pi.single j 1))) A / e (F v) A)
    fun i j => e (G (Function.update w i (Pi.single j 1))) A / e (G w) A, ?_, ?_⟩
  · refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    rcases i with i | i
    · simp only [Sum.elim_inl, div_eq_mul_inv]
      exact (he _ A).fun_mul ((he _ A).fun_inv hv)
    · simp only [Sum.elim_inr, div_eq_mul_inv]
      exact (he _ A).fun_mul ((he _ A).fun_inv hw)
  · filter_upwards [(he (F v)).continuous.continuousAt.eventually_ne hv,
      (he (G w)).continuous.continuousAt.eventually_ne hw] with B hBv hBw y hB
    refine ⟨isCoframe_of_proportional (F := fun u => e (F u) B) hBv fun φ hφ => ?_,
      isCoframe_of_proportional (F := fun u => e (G u) B) hBw fun ψ hψ => ?_⟩
    · obtain ⟨ψ, hψ⟩ := exists_isCoframe (f y).1.2
      exact (hprop y _ _ φ ψ hB.1 hB.2 hφ hψ).1
    · obtain ⟨φ, hφ⟩ := exists_isCoframe (f y).1.1
      exact (hprop y _ _ φ ψ hB.1 hB.2 hφ hψ).2

/-- A map that is holomorphic in the coframes is holomorphic in holomorphic charts. -/
theorem HasHolomorphicRows.differentiableOn {f : S → S'} (hf : HasHolomorphicRows f)
    (hfc : Continuous f) {d d' : ℕ} {e : OpenPartialHomeomorph S (Fin d → ℂ)}
    {e' : OpenPartialHomeomorph S' (Fin d' → ℂ)} (he : IsHolomorphicChart e)
    (he' : IsHolomorphicChart e') :
    DifferentiableOn ℂ (e' ∘ f ∘ e.symm) (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) := by
  obtain ⟨σ, hσ, hσe⟩ := he.exists_rows
  obtain ⟨Q, hQ⟩ := he'.exists_coord
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)) :=
    e.isOpen_inter_preimage_symm (e'.open_source.preimage hfc)
  intro z hz
  obtain ⟨G, hG, hGf⟩ := hf _ _ (hσe z hz.1)
  have hσz : DifferentiableAt ℂ σ z := (hσ z hz.1).differentiableAt (e.open_target.mem_nhds hz.1)
  have hQz : DifferentiableAt ℂ Q (G (σ z)) := (hQ _ hz.2 _ (hGf.self_of_nhds _ (hσe z hz.1))).1
  refine ((hQz.comp z (hG.comp z hσz)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hO.mem_nhds hz, hσz.continuousAt.eventually hGf] with z' hz' hGz'
  exact (hQ _ hz'.2 _ (hGz' _ (hσe z' hz'.1))).2.symm

/-- Two holomorphic charts around the same point have the same dimension. -/
theorem IsHolomorphicChart.dim_eq {d d' : ℕ} {e : OpenPartialHomeomorph S (Fin d → ℂ)}
    {e' : OpenPartialHomeomorph S (Fin d' → ℂ)} (he : IsHolomorphicChart e)
    (he' : IsHolomorphicChart e') {s : S} (hs : s ∈ e.source) (hs' : s ∈ e'.source) : d = d' := by
  have key : ∀ {d d' : ℕ} {e : OpenPartialHomeomorph S (Fin d → ℂ)}
      {e' : OpenPartialHomeomorph S (Fin d' → ℂ)}, IsHolomorphicChart e → IsHolomorphicChart e' →
      s ∈ e.source → s ∈ e'.source → d ≤ d' := by
    intro d d' e e' he he' hs hs'
    have h₁ : DifferentiableAt ℂ (e' ∘ e.symm) (e s) := by
      refine (hasHolomorphicRows_id.differentiableOn continuous_id he he').differentiableAt
        ((e.isOpen_inter_preimage_symm e'.open_source).mem_nhds ⟨e.map_source hs, ?_⟩)
      simpa [e.left_inv hs] using hs'
    have h₂ : DifferentiableAt ℂ (e ∘ e'.symm) ((e' ∘ e.symm) (e s)) := by
      rw [Function.comp_apply, e.left_inv hs]
      refine (hasHolomorphicRows_id.differentiableOn continuous_id he' he).differentiableAt
        ((e'.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨e'.map_source hs', ?_⟩)
      simpa [e'.left_inv hs'] using hs
    have h₃ : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e s)] id := by
      filter_upwards [(e.isOpen_inter_preimage_symm e'.open_source).mem_nhds
        (show e s ∈ e.target ∩ e.symm ⁻¹' e'.source from
          ⟨e.map_source hs, by simpa [e.left_inv hs] using hs'⟩)] with z hz
      simp only [Function.comp_apply, id]
      rw [e'.left_inv hz.2, e.right_inv hz.1]
    have h₄ := (h₂.hasFDerivAt.comp (e s) h₁.hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℂ) (e s)).congr_of_eventuallyEq h₃)
    have hinj : Function.Injective (fderiv ℂ (e' ∘ e.symm) (e s)).toLinearMap := fun x y hxy => by
      have := DFunLike.congr_fun h₄
      rw [← show _ = x from this x, ← show _ = y from this y]
      exact congrArg (fderiv ℂ (e ∘ e'.symm) ((e' ∘ e.symm) (e s))) hxy
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  exact (key he he' hs hs').antisymm (key he' he hs' hs)

end FurtherNotions.WeightFiltration
