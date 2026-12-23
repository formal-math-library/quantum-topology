/-
Converging elements of `H¹(C, f^* O(-1))` that give the expansions of the differentials.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ExpansionZero
import Canon.Lemmas.GromovWitten.BehrendFantechi.FunctionalLimit
import Canon.Lemmas.GromovWitten.BehrendFantechi.TaylorLimit
import Canon.Lemmas.GromovWitten.BehrendFantechi.VectorLimit

/-!
# Limits of elements of `H¹(C, f^* O(-1))` from the expansions of the differentials

Let the domains of converging stable maps lie in one space `E`.  The elements of `H¹(C, f^* O(-1))`
are functionals on differentials.  Let a finite module have values in these spaces, and let the
coefficients of the expansions of the differentials, in functions on `E`, be combinations of the
values of elements of the module.  Then these values converge in the bundle.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsExpansion`: values that give the expansions.

## Main results

* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.tendsto_mk_of_isExpansion`
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {ι : Type} [Finite ι] {g n d : ℕ} {f : StableMap g n d} {F : ℕ → StableMap g n d}
  {q : Fin 3 → OnePoint ℂ} {z₀ : ℂ} {x : Fin (3 * d) → f.curve.carrier}
  {X : ∀ k, Fin (3 * d) → (F k).curve.carrier} {i : ∀ k, f.curve.carrier → (F k).curve.carrier}
  {A M E : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M] [TopologicalSpace E]

/-- **The expansions of the differentials** of a stable map `f` are given by the elements `m k s` of
`M` and functions on the part `O` of the space `E`, for maps `j` from the domain to `E` and `v` from
`M` to `H¹(C, f^* O(-1))`. -/
structure IsExpansion (j : f.curve.carrier → E) (v : M → f.Obstruction) (b : Bool) (O : Set E)
    (T : E → ℂ) {N : ℕ → ℕ} (c : ∀ k, Fin (N k) → E → ℂ) (m : ∀ k, Fin (N k) → M) : Prop where
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => T (j y)) (j ⁻¹' O)
  sum_eq (k : ℕ) (y : f.curve.carrier) (hy : j y ∈ O) (θ : lineForms f.curve.node f.toFun 1) :
    ∑ s, c k s (j y) * v (m k s) θ = taylorResidue b (T ∘ j) k y θ

variable {j₀ : f.curve.carrier → E} {j : ∀ k, (F k).curve.carrier → E}

/-- **Elements converge in the bundle** if they are values of additive maps on a finite module that
give the expansions of the differentials. -/
theorem ObstructionBundle.tendsto_mk_of_isExpansion [Module.Finite A M] (hd : 0 < d)
    (h : f.NumbersFibres q x) (H : ∀ k, (F k).NumbersFibres q (X k)) (h0 : q 0 = z₀)
    (L : IsNearLimit h.curve (fun k => (H k).curve) i) (hj₀ : Continuous j₀)
    (hj : ∀ k, Continuous (j k))
    (hi : ∀ y ∉ range (specialPoint h.curve), TendsToInclusion atTop j₀ j i y)
    {p : ℕ → A →ₐ[ℂ] ℂ} {p₀ : A →ₐ[ℂ] ℂ} (hp : ∀ a, Tendsto (fun k => p k a) atTop (𝓝 (p₀ a)))
    {v : ∀ k, M →ₛₗ[(p k : A →+* ℂ)] (F k).Obstruction} {v₀ : M →ₛₗ[(p₀ : A →+* ℂ)] f.Obstruction}
    (hv₀ : ∀ ν : M →ₛₗ[(p₀ : A →+* ℂ)] ℂ, ∃ θ, ∀ m, ν m = v₀ m θ)
    {S : Set f.curve.carrier} (hS : S.Finite)
    (hT : ∀ y ∉ S, ∃ (b : Bool) (O : Set E) (T : E → ℂ) (N : ℕ → ℕ) (c : ∀ k, Fin (N k) → E → ℂ)
      (m : ∀ k, Fin (N k) → M), f.toFun y ≠ framePole b ∧ IsOpen O ∧ j₀ y ∈ O ∧ ContinuousOn T O ∧
        (∀ k s, ContinuousOn (c k s) O) ∧
          deriv ((T ∘ j₀) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0 ∧
            IsExpansion j₀ v₀ b O T c m ∧ ∀ a, IsExpansion (j a) (v a) b O T c m)
    (u : ι → M) : Tendsto (fun k => mk fun s => v k (u s)) atTop (𝓝 (mk fun s => v₀ (u s))) := by
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have := f.curve.compactSpace
  choose e hec heS using fun s : ConnectedComponents f.curve.carrier =>
    exists_mem_connectedComponent_notMem (hS.union (finite_range (specialPoint h.curve))) s.out
  choose b O T N c m hb hO heO hT hc hd' hP₀ hP using fun s => hT (e s) fun h => heS s (.inl h)
  have he (s) : e s ∉ range (specialPoint h.curve) := fun h => heS s (.inr h)
  refine tendsto_mk hd h H h0 L fun χ hχ θ θ₀ hθ s => ?_
  have hlim (s) : Tendsto (fun k => j (χ k) (i (χ k) (e s))) atTop (𝓝 (j₀ (e s))) :=
    (hi _ (he s)).tendsto.comp (hχ.tendsto_atTop.prodMk tendsto_const_nhds)
  refine tendsto_apply_of_span (p := fun k => p (χ k)) (p₀ := p₀)
    (S := ConnectedComponents f.curve.carrier × ℕ)
    (μ := fun k => (Module.Dual.eval ℂ _ (θ k)).toAddMonoidHom.comp (v (χ k)).toAddMonoidHom)
    (μ₀ := (Module.Dual.eval ℂ _ θ₀).toAddMonoidHom.comp v₀.toAddMonoidHom)
    (J := fun s => Fin (N s.1 s.2)) (x := fun s => m s.1 s.2)
    (b := fun s r k => c s.1 s.2 r (j (χ k) (i (χ k) (e s.1))))
    (b₀ := fun s r => c s.1 s.2 r (j₀ (e s.1))) (fun a => (hp a).comp hχ.tendsto_atTop)
    (fun k a m => LinearMap.congr_fun (map_smulₛₗ (v (χ k)) a m) (θ k))
    (fun a m => LinearMap.congr_fun (map_smulₛₗ v₀ a m) θ₀) (fun s r => ?_) (fun s => ?_)
    (fun ν hν h1 => ?_) (u s)
  · exact ((hc s.1 s.2 r).continuousAt ((hO s.1).mem_nhds (heO s.1))).tendsto.comp (hlim s.1)
  · refine ((tendsto_taylorResidue hd h (fun k => H (χ k)) (L.comp hχ) hj₀ (fun k => hj (χ k))
      (fun y hy => (hi y hy).comp hχ.tendsto_atTop) (he s.1) (hb s.1) (hO s.1) (heO s.1) (hT s.1)
      (hP₀ s.1).1 (fun k => (hP s.1 (χ k)).1) (hd' s.1) (hθ _) s.2).congr' ?_).trans_eq
        (congrArg 𝓝 ((hP₀ s.1).sum_eq s.2 _ (heO s.1) θ₀).symm)
    filter_upwards [hlim s.1 ((hO s.1).mem_nhds (heO s.1))] with k hk
    exact ((hP s.1 (χ k)).sum_eq s.2 _ hk (θ k)).symm
  · obtain ⟨θ, hθ⟩ := hv₀ { ν with map_smul' := hν }
    suffices h : θ = 0 by
      ext m
      exact (hθ m).trans (by rw [h, map_zero, AddMonoidHom.zero_apply])
    refine Subtype.ext (eq_zero_of_taylorResidue_eq_zero f.mdifferentiable f.toFun_node
      (S := fun s => T s ∘ j₀) (fun a => ⟨.mk a, ?_⟩) (fun s hs => he s ?_) hb (fun s => ?_) hd' θ.2
      fun s k => ?_)
    · exact connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1
        (Quotient.out_eq (ConnectedComponents.mk a))) ▸ hec _
    · rw [range_specialPoint, h.special_eq]
      rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩
      exacts [.inl (.inl ⟨(k, false), hk⟩), .inl (.inl ⟨(k, true), hk⟩)]
    · exact analyticAt_chart (mem_chart_source ℂ (e s)) (Filter.eventually_of_mem (((hO s).preimage
        hj₀).mem_nhds (heO s)) fun y hy => (hP₀ s).1.mdifferentiableAt
          (((hO s).preimage hj₀).mem_nhds hy))
    · refine ((hP₀ s).sum_eq k _ (heO s) θ).symm.trans (.trans ?_ (h1 (s, k)))
      exact Finset.sum_congr rfl fun s _ => congrArg _ (hθ _).symm

end GromovWitten.FixedMaps.StableMap
