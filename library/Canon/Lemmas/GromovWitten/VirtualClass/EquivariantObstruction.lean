/-
The equivariant vector bundle of the spaces `H¹(C, f^* O(-1))`.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.HomotopyBundle
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionCharts
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionContinuous

/-!
# The equivariant bundle of the spaces `H¹(C, f^* O(-1))`

The spaces `H¹(C, f^* O(-1)) ^ ι` form a complex vector bundle over the space of stable maps, and
the multiplicative group acts linearly on its fibres.  So the homotopy quotients form a complex
vector bundle too.

## Main results

* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.isComplexOrbibundle_proj`: the bundle.
* `GromovWitten.FixedMaps.StableMap.SmallObstruction.isComplexOrbibundle_quotientProj`: its homotopy
  quotient.
-/

open Function RiemannSurface Set StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

universe u v

/-- A chart of a complex vector bundle is a chart of every bundle that is isomorphic to it. -/
theorem isOrbibundleChart_congr {V B : Type u} {V' B' : Type v} {U : Type} [TopologicalSpace V]
    [TopologicalSpace B] [TopologicalSpace V'] [TopologicalSpace B'] [TopologicalSpace U]
    [MulAction ℂ V] [MulAction ℂ V'] {p : C(V, B)} {p' : C(V', B')} {r : ℕ} {φ : C(U, B)}
    {ψ : C(U × (Fin r → ℂ), V)} (e : V ≃ₜ V') (e₀ : B ≃ₜ B') (he : ∀ (a : ℂ) x, e (a • x) = a • e x)
    (hp : ∀ x, p' (e x) = e₀ (p x)) (h : IsOrbibundleChart p φ ψ) :
    IsOrbibundleChart p' ((e₀ : C(B, B')).comp φ) ((e : C(V, V')).comp ψ) := by
  obtain ⟨hφ, hψ, hr, hpr, hs, G, i1, i2, i3, i4, ρ, hU, hV⟩ := h
  refine ⟨e₀.isOpenMap.comp hφ, e.isOpenMap.comp hψ, ?_, fun u y => (hp _).trans
    (congrArg e₀ (hpr u y)), fun a u y => (congrArg e (hs a u y)).trans (he a _), G, i1, i2, i3, i4,
    ρ, fun u v => e₀.injective.eq_iff.trans (hU u v),
    fun u v y z => e.injective.eq_iff.trans (hV u v y z)⟩
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [mem_preimage, hp]
  exact (exists_congr fun _ => e.injective.eq_iff).trans ((Set.ext_iff.1 hr x).trans
    (exists_congr fun _ => e₀.injective.eq_iff.symm))

namespace StableMap

variable {ι : Type} {g n d r : ℕ}

/-- The vectors of two maps that the action carries into each other correspond linearly. -/
theorem exists_linearEquiv_dilate {f f' : StableMap g n d} {t : ℂˣ} (w : ι → ℤ)
    (h : dilation t • f.toModuli = f'.toModuli) (E : (Fin r → ℂ) ≃ₗ[ℂ] (ι → f.Obstruction))
    (E' : (Fin r → ℂ) ≃ₗ[ℂ] (ι → f'.Obstruction)) : ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y,
      ObstructionBundle.dilate w t (.mk (E y)) = .mk (E' (A y)) := by
  obtain ⟨e, he⟩ := toModuli_eq_iff.1 h
  have h1 : ∀ y, f.toFun y = dilation t⁻¹ • (dilation t • f).toFun y := fun y => by
    rw [map_inv]
    exact (inv_smul_smul _ _).symm
  let L : (ι → f.Obstruction) →ₗ[ℂ] ι → f'.Obstruction := LinearMap.pi fun i =>
    LinearMap.lcomp ℂ ℂ (dilateForms (w i) (fun _ => rfl) ∘ₗ he.pullForms 1) ∘ₗ LinearMap.proj i
  have hL : Injective L := fun v v' hv => funext fun i => LinearMap.ext fun θ => by
    have h2 := LinearMap.congr_fun (congrFun hv i) (he.symm.pullForms 1 (dilateForms (w i) h1 θ))
    have h3 : dilateForms (w i) (fun _ => rfl) (he.pullForms 1 (he.symm.pullForms 1
        (dilateForms (w i) h1 θ))) = θ := by
      refine Subtype.ext (funext fun b => ?_)
      have h4 := (dilateForms (w i) h1 θ).2.1 b
      have h5 := (pullForm_comp e.mdifferentiable_toFun e.mdifferentiable_invFun h4).symm.trans
        ((congrArg (pullForm · _) (funext e.toEquiv.symm_apply_apply)).trans (pullForm_id h4))
      refine (congrArg (frameNumber t (w i) 1 b • ·) h5).trans ((smul_smul _ _ _).trans ?_)
      rw [frameNumber, frameNumber, ← mul_zpow, mul_inv_cancel, one_zpow, one_smul]
    exact (congrArg (v i) h3).symm.trans (h2.trans (congrArg (v' i) h3))
  refine ⟨.ofInjectiveEndo (E'.symm.toLinearMap ∘ₗ L ∘ₗ E.toLinearMap)
    (E'.symm.injective.comp (hL.comp E.injective)), fun y => Quotient.sound ⟨e, he, fun i θ => ?_⟩⟩
  exact (LinearMap.congr_fun (congrFun (E'.apply_symm_apply (L (E y))) i) θ).symm

variable [Fintype ι]

/-- **The spaces `H¹(C, f^* O(-1)) ^ ι` form a complex vector bundle** over the orbifold of stable
maps `f : C → ℙ¹`. -/
theorem ObstructionBundle.isComplexOrbibundle_proj (hd : 0 < d)
    (hr : r = Fintype.card ι * (g + d - 1)) :
    IsComplexOrbibundle (⟨proj, continuous_proj hd⟩ : C(ObstructionBundle ι g n d, Moduli g n d))
      r := by
  obtain ⟨U, i, φ, ψ, h⟩ := exists_charts (ι := ι) (g := g) (n := n) hd hr
  refine ⟨U, i, φ, ψ, fun b => ⟨(h b).1, (h b).2.1, (h b).2.2.1⟩, fun b b' u u' hu => ?_⟩
  obtain ⟨f, E, hf, hE⟩ := (h b).2.2.2 u
  obtain ⟨f', E', hf', hE'⟩ := (h b').2.2.2 u'
  obtain ⟨A, hA⟩ := exists_linearEquiv_dilate (t := 1) (0 : ι → ℤ)
    (by rw [← hf, ← hf', map_one, one_smul, hu]) E E'
  exact ⟨A, fun y => by rw [hE, hE', ← hA, dilate_one]⟩

namespace SmallObstruction

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

/-- **The homotopy quotients of the bundle of the spaces `H¹(C, f^* O(-1)) ^ ι`** form a complex
vector bundle. -/
theorem isComplexOrbibundle_quotientProj (hd : 0 < d) (w : ι → ℤ)
    (hr : r = Fintype.card ι * (g + d - 1)) :
    IsComplexOrbibundle (VirtualClass.quotientProj (proj (w := w) (g := g) (n := n) hd)
      (proj_smul hd)) r := by
  have := continuousSMul hd (g := g) (n := n) (w := w)
  have := StableMap.continuousSMul hd (g := g) (n := n)
  obtain ⟨U, _, φ, ψ, h⟩ := ObstructionBundle.exists_charts (ι := ι) (g := g) (n := n) hd hr
  let s := toSmallModuli g n d
  let S : ObstructionBundle ι g n d ≃ₜ SmallObstruction w g n d := ofBundle w
  refine VirtualClass.isComplexOrbibundle_quotientProj (U := fun b => U (s.symm b))
    (φ := fun b => (s : C(_, _)).comp (φ (s.symm b)))
    (ψ := fun b => (S : C(_, _)).comp (ψ (s.symm b))) _
    (fun b => ⟨(h _).1, ?_, isOrbibundleChart_congr S s ofBundle_smul (proj_ofBundle hd)
      (h _).2.2.1⟩) fun t b b' u u' hu => ?_
  · obtain ⟨u, hu⟩ := (h (s.symm b)).2.1
    exact ⟨u, (s.symm_apply_eq.1 hu.symm).symm⟩
  · obtain ⟨f, E, hf, hE⟩ := (h (s.symm b)).2.2.2 u
    obtain ⟨f', E', hf', hE'⟩ := (h (s.symm b')).2.2.2 u'
    obtain ⟨A, hA⟩ := exists_linearEquiv_dilate (t := t ()) w (by
      rw [← hf, ← hf']
      exact s.injective ((toSmallModuli_smul t _).trans hu)) E E'
    refine ⟨A, fun y => (ofBundle_dilate t _).symm.trans (congrArg (ofBundle w) ?_)⟩
    rw [hE, hE', hA]

end SmallObstruction

end StableMap

end GromovWitten.FixedMaps
