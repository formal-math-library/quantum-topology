/-
Local biholomorphisms of simply connected Lagrangians respect spin structures.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold.SpinIsomorphism
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold.SpinMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.RootPullback

/-!
# Maps of simply connected Lagrangians with spin structures

A simply connected manifold has at most one spin structure.  So local biholomorphisms between simply
connected Lagrangians respect the spin structures.

## Main results

* `FurtherTheory.LagrangianFloer.SpinMap.exists_of_simplyConnected`
-/

open Bundle Topology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {P' P : LagrangianPair n}

/-- Homomorphisms between the lines of the spin structures of a pair, carried to another pair by
isomorphisms of the lines, depend continuously on the given ones. -/
theorem continuous_spinHom_comp {e₀ : C(P'.fst.carrier, P.fst.carrier)}
    {e₁ : C(P'.snd.carrier, P.snd.carrier)}
    {β : ∀ x, P.fst.spin.pullback e₀ x →L[ℂ] P'.fst.spin.fibre x}
    (hβ : Continuous fun x => TotalSpace.mk' (ℂ →L[ℂ] ℂ)
      (E := fun x => P.fst.spin.pullback e₀ x →L[ℂ] P'.fst.spin.fibre x) x (β x))
    {α : ∀ x, P'.snd.spin.fibre x →L[ℂ] P.snd.spin.pullback e₁ x}
    (hα : Continuous fun x => TotalSpace.mk' (ℂ →L[ℂ] ℂ)
      (E := fun x => P'.snd.spin.fibre x →L[ℂ] P.snd.spin.pullback e₁ x) x (α x)) :
    Continuous fun ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P') => TotalSpace.mk' (ℂ →L[ℂ] ℂ)
      (E := spinHom P) (e₀ ϑ.proj.1, e₁ ϑ.proj.2)
        ((α ϑ.proj.2).comp (ContinuousLinearMap.comp ϑ.snd (β ϑ.proj.1))) := by
  refine continuous_iff_continuousAt.2 fun ϑ₀ => ?_
  obtain ⟨s, U, hU, hx, hs⟩ := exists_section (P.fst.spin.pullback e₀) ϑ₀.proj.1
  have hp : ContinuousAt (fun ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P') => ϑ.proj) ϑ₀ :=
    (FiberBundle.continuous_proj _ _).continuousAt
  have h₁ : ContinuousAt (fun ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P') => TotalSpace.mk' ℂ
      (E := P.fst.spin.pullback e₀) ϑ.proj.1 (s ϑ.proj.1)) ϑ₀ :=
    (hs _ hx).2.comp (f := fun ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P') => ϑ.proj.1) hp.fst
  have h₂ := (hβ.continuousAt.comp hp.fst).clm_bundle_apply (F₁ := ℂ) (F₂ := ℂ) h₁
  have h₃ := (continuousAt_id (x := ϑ₀)).clm_bundle_apply (F₁ := ℂ) (F₂ := ℂ)
    ((P'.fst.spin.continuousAt_pullback_iff ContinuousMap.fst).2 ⟨hp, h₂⟩)
  have h₄ := (hα.continuousAt.comp hp.snd).clm_bundle_apply (F₁ := ℂ) (F₂ := ℂ)
    ((P'.snd.spin.continuousAt_pullback_iff ContinuousMap.snd).1 h₃).2
  exact continuousAt_spinHom (b := fun ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom P') =>
    (e₀ ϑ.proj.1, e₁ ϑ.proj.2)) ((e₀.continuous.continuousAt.comp hp.fst).prodMk
      (e₁.continuous.continuousAt.comp hp.snd)) ((P.fst.spin.continuousAt_pullback_iff e₀).1 h₁).2
    (hs _ hx).1 ((P.snd.spin.continuousAt_pullback_iff e₁).1 h₄).2 fun _ => rfl

/-- The projection of a chart, on a Lagrangian, is differentiable. -/
theorem LZeroChart.mdifferentiableAt_fst (c : LZeroChart P) {Λ : SpinLagrangian P.isSymplectic}
    {x : Λ.carrier} (hx : x.1 ∈ c.toChart.source) : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      (fun y : Λ.carrier => (c.toChart y).1) x := by
  have h := ((contMDiffOn_of_mem_maximalAtlas c.mem_maximalAtlas).contMDiffAt
    (c.toChart.open_source.mem_nhds hx)).comp x (Λ.isSmoothEmbedding.contMDiff x)
  exact (((ContinuousLinearMap.fst ℂ (Coord n) (Coord n)).contMDiff.contMDiffAt.comp x h :
    ContMDiffAt _ _ ω _ _)).mdifferentiableAt (by simp)

/-- The polarisations of two charts, on Lagrangians on which they agree. -/
theorem LZeroChart.projectionDeriv_mfderiv {Λ' : SpinLagrangian P'.isSymplectic}
    {Λ : SpinLagrangian P.isSymplectic} {e : Λ'.carrier → Λ.carrier}
    (he : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω e) {c' : LZeroChart P'} {c : LZeroChart P}
    (h : ∀ x : Λ'.carrier, x.1 ∈ c'.toChart.source →
      (e x).1 ∈ c.toChart.source ∧ c.toChart (e x) = c'.toChart x)
    {x : Λ'.carrier} (hx : x.1 ∈ c'.toChart.source) (v : TangentSpace 𝓘(ℂ, Coord n) x) :
    c.projectionDeriv (e x) (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e x v) =
      c'.projectionDeriv x v := by
  have h' : (fun y : Λ'.carrier => (c'.toChart y).1) =ᶠ[𝓝 x]
      (fun y : Λ.carrier => (c.toChart y).1) ∘ e :=
    Filter.eventually_of_mem ((c'.toChart.open_source.preimage continuous_subtype_val).mem_nhds hx)
      fun y hy => congrArg Prod.fst (h y hy).2.symm
  exact congrArg (fun f : Coord n →L[ℂ] Coord n => f v) ((h'.mfderiv_eq (I := 𝓘(ℂ, Coord n))
    (I' := 𝓘(ℂ, Coord n))).trans (mfderiv_comp x (c.mdifferentiableAt_fst (h x hx).1)
      ((he x).mdifferentiableAt (by simp)))).symm

variable {e₀ : P'.fst.carrier → P.fst.carrier} {e₁ : P'.snd.carrier → P.snd.carrier}
  (h₀ : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω e₀)
  (h₀' : ∀ x, Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e₀ x))
  (h₁ : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω e₁)
  (h₁' : ∀ x, Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e₁ x))

include h₀ h₀' h₁ h₁' in
/-- Local biholomorphisms between simply connected Lagrangians respect the spin structures. -/
theorem SpinMap.exists_of_simplyConnected [SimplyConnectedSpace P'.fst.carrier]
    [SimplyConnectedSpace P'.snd.carrier] : ∃ e : SpinMap P' P, e.fst = e₀ ∧ e.snd = e₁ ∧
      ∀ (c' : LZeroChart P') (c : LZeroChart P),
        (∀ x : P'.fst.carrier, x.1 ∈ c'.toChart.source →
          (e₀ x).1 ∈ c.toChart.source ∧ c.toChart (e₀ x) = c'.toChart x) →
        (∀ x : P'.snd.carrier, x.1 ∈ c'.toChart.source →
          (e₁ x).1 ∈ c.toChart.source ∧ c.toChart (e₁ x) = c'.toChart x) →
        EqOn c'.potential c.potential c'.base → e.Carries c' c := by
  obtain ⟨β, hβ, hβ'⟩ := (P.fst.spin.comap h₀ h₀').exists_hom_square_eq P'.fst.spin
  obtain ⟨α, hα, hα'⟩ := P'.snd.spin.exists_hom_square_eq (P.snd.spin.comap h₁ h₁')
  refine ⟨⟨⟨e₀, h₀.continuous⟩, ⟨e₁, h₁.continuous⟩, ⟨_, continuous_spinHom_comp hβ hα⟩,
    fun _ => rfl, ?_⟩, rfl, rfl, fun c' c hc₀ hc₁ hf => ⟨hc₀, hc₁, hf, ?_⟩⟩
  · rintro ⟨x, ϑ⟩ ⟨_, ϑ'⟩ rfl h
    have h' := TotalSpace.mk_injective (F := ℂ →L[ℂ] ℂ) (E := spinHom P) (e₀ x.1, e₁ x.2) h
    obtain ⟨s, U, -, hx, hs⟩ := exists_section (P.fst.spin.comap h₀ h₀').fibre x.1
    have hs' : β x.1 (s x.1) ≠ 0 := CanonicalRoot.ne_zero_of_square_ne_zero fun h0 =>
      (P.fst.spin.comap h₀ h₀').square_ne_zero _ _ (hs _ hx).1 ((hβ' _ _).symm.trans h0)
    refine congrArg (TotalSpace.mk x) (spinHom_ext hs' (sub_eq_zero.1 (not_not.1 fun hd => ?_)))
    refine CanonicalRoot.ne_zero_of_square_ne_zero (fun h0 => P'.snd.spin.square_ne_zero _ _ hd
      ((hα' _ _).symm.trans h0)) ((map_sub (α x.2) _ _).trans (sub_eq_zero.2 ?_))
    exact congrArg (fun φ : spinHom P (e₀ x.1, e₁ x.2) => φ (s x.1)) h'
  · rintro ⟨x, ϑ⟩ hx₀ hx₁ hϑ s v w hvw
    have hs (A : Coord n →L[ℂ] Coord n) (hA : Injective A) : Surjective A :=
      LinearMap.injective_iff_surjective.1 hA
    choose v' hv' using fun i => hs (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e₀ x.1) (h₀' x.1) (v i)
    choose w' hw' using fun i => hs (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e₁ x.2) (h₁' x.2) (w i)
    have h₂ := hϑ (β x.1 s) v' w' fun i => by
      have h := hvw i
      rw [← hv' i, ← hw' i] at h
      exact ((LZeroChart.projectionDeriv_mfderiv h₁ hc₁ hx₁ (w' i)).symm.trans h).trans
        (LZeroChart.projectionDeriv_mfderiv h₀ hc₀ hx₀ (v' i))
    have h₃ := congrArg (fun a : Coord n [⋀^Fin n]→L[ℂ] ℂ => a v') (hβ' x.1 s)
    have h₄ := congrArg (fun a : Coord n [⋀^Fin n]→L[ℂ] ℂ => a w') (hα' x.2 (ϑ (β x.1 s)))
    refine (congrArg (P.snd.spin.square (e₁ x.2) _) (funext hw').symm).trans (h₄.trans
      (h₂.trans (h₃.trans (congrArg (P.fst.spin.square (e₀ x.1) s) (funext hv')))))

end FurtherTheory.LagrangianFloer

end
