/-
The signs of strips in spin frames and systems of orientations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.GeneratorSigns
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Exists
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.OneRatio
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.PeriodicRatio
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.StillStrip
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FlatCharts

/-!
# Systems of orientations in spin frames

Between simply connected submanifolds a system of orientations, read in spin frames, differs from a
coherent system of signs of the normal forms by signs of the common points.

## Main results

* `SpinFloer.exists_sign_eq`
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SeidelSmith
open HeegaardFloer.WhitneyPath (classEquiv)
open SeidelSmith.StripIndex (IsEndBasis IsPhasedPair)
open Links5 (regauge)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁}

/-- A strip written in a spin frame. -/
theorem IsSpinFrame.regauge {x y : ↥(T₀ ∩ T₁)} {r : StripRep d M} {k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsSpinFrame c r x y k G) :
    IsSpinFrame c (regauge r G) x y k fun _ => .id ℝ _ :=
  ⟨contDiffOn_const, fun _ _ => bijective_id, hG.map_smul_I, hG.edge_fst, hG.edge_snd, hG.left,
    hG.right⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {o : CoherentOrientation 𝒥 T₀ T₁}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **Systems of orientations in spin frames.**  Between closed simply connected submanifolds a
system of orientations, read in spin frames, differs from a coherent system of signs of the normal
forms by signs of the common points. -/
theorem exists_sign_eq [T2Space M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [SimplyConnectedSpace T₀]
    [SimplyConnectedSpace T₁] (hd : 2 ≤ d) (h : IsStraightPair (d := d) T₀ T₁) (h₀ : IsClosed T₀)
    (h₁ : IsClosed T₁) (hI : IsTamedPath T₀ T₁ (complexPath d M)) (hJ : complexPath d M ∈ 𝒥)
    {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ g₁ : M → ℝ} (hν : IsPhasedPair ν T₀ T₁ g₀ g₁)
    (hs : IsSignSystem fun _ _ => sgn) :
    ∃ f : ↥(T₀ ∩ T₁) → ℤˣ, ∀ ⦃x y : ↥(T₀ ∩ T₁)⦄ (φ : WhitneyClass T₀ T₁ (x : M) y)
      (r : StripRep d M) (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : StripBorder d),
      r.IsOver φ → IsSpinFrame c r x y k G →
      b.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
        (stripForms d) →
      o.sign φ (complexPath d M) r b =
        f x * f y * sgn (gaugePotential r G) (changeBorder G (fun p => Ring.inverse (G p)) b) := by
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : M) (v : Fin d → ℂ),
      complexPath d M s q v = (Complex.I • v : Fin d → ℂ) := fun s _ q v => complexPath_apply s q v
  have hB : ∀ z ∈ T₀ ∩ T₁, ∃ B θ, IsEndBasis (d := d) T₀ T₁ z B θ := fun z hz =>
    h.exists_isEndBasis hI hz
  -- strips with spin frames that have the ratio `ε`
  let H (x y : ↥(T₀ ∩ T₁)) (φ : WhitneyClass T₀ T₁ (x : M) y) (k : ℤ) (r : StripRep d M)
      (ε : ℤˣ) : Prop := IsSpinFrame c r x y k (fun _ => .id ℝ _) ∧
    IsNormalStrip φ (c.angle x) (shiftEnd k (c.angle y)) r ∧
    HasNormalRatio o sgn φ (complexPath d M) r ε
  have hU : ∀ {x y φ k k' r r' ε ε'}, H x y φ k r ε → H x y φ k' r' ε' → ε = ε' :=
    fun {x y _ _ _ _ _ _ _} ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ =>
      IsSpinStrip.eq (h.hasFlatCharts h₀ h₁) hI hJ
        (fun k => hs.isModelSign _ _ (c.isGeneric x) ((c.isGeneric y).shiftEnd k)) hB h2.isOver
        h2'.isOver ⟨h1, h2.isPotential, h3⟩ ⟨h1', h2'.isPotential, h3'⟩
  have hex (x y : ↥(T₀ ∩ T₁)) (φ : WhitneyClass T₀ T₁ (x : M) y) :
      ∃ k R r ε, IsStillStrip c φ k R r ∧ H x y φ k r ε := by
    obtain ⟨k, R, r, hr⟩ := exists_isStillStrip_of_isTamedPath hI c hd h h₀ h₁ φ
    obtain ⟨ε, hε⟩ := hr.isNormalStrip.exists_hasNormalRatio (o := o) hJ hi
      (hs.isModelSign _ _ (c.isGeneric x) ((c.isGeneric y).shiftEnd k))
    exact ⟨k, R, r, ε, hr, hr.isSpinFrame, hr.isNormalStrip, hε⟩
  obtain ⟨f, hf⟩ := exists_generatorSigns (H := fun x y φ ε => ∃ k r, H x y φ k r ε)
    (fun x y ⟨φ⟩ => ⟨(classEquiv y.2 x.2).symm (classEquiv x.2 y.2 φ).symm⟩)
    (fun x y φ => by
      obtain ⟨k, -, r, ε, -, h⟩ := hex x y φ
      exact ⟨ε, k, r, h⟩)
    (fun x y φ ε ε' ⟨k, r, h⟩ ⟨k', r', h'⟩ => hU h h')
    (fun x y z φ φ' ε ε' ⟨k, r, h⟩ ⟨k', r', h'⟩ => by
      obtain ⟨l, R, q, e, hq, he⟩ := hex x y φ
      obtain ⟨l', R', q', e', hq', he'⟩ := hex y z φ'
      obtain ⟨q'', h1, h2, h3⟩ := (hq.mono (le_max_left R R')).exists_glue hB
        (hq'.mono (le_max_right R R')) hs hJ he.2.2 he'.2.2
      rw [hU h he, hU h' he']
      exact ⟨_, q'', h1, h2, h3⟩)
    fun x φ => by
      obtain ⟨r, h1, h2, -, h3⟩ := exists_periodic c (o := o) h hν hJ hI.1 hs (hB x x.2) φ
      exact ⟨0, r, h2, (shiftEnd_zero (c.angle x)).symm ▸ h1, h3⟩
  refine ⟨f, fun x y φ r k G b hr hG hb => ?_⟩
  have hn := isNormalStrip_regauge hI.1 hr (hG.isStripGauge hr) (isEndBasis_base hI c x)
    (c.isEndBasis y (hB y y.2) k)
  obtain ⟨ε, hε⟩ := hn.exists_hasNormalRatio (o := o) hJ hi
    (hs.isModelSign _ _ (c.isGeneric x) ((c.isGeneric y).shiftEnd k))
  obtain ⟨k', r', h'⟩ := hf φ
  have hu := (hG.isStripGauge hr).isUnit
  have hb' := isFraming_changeBorder hi hr hn.isOver hG.contDiffOn hu
    (fun _ _ => ⟨rfl, rfl, rfl⟩) hb hI.1
  rw [hn.operator_eq hi] at hb'
  rw [← sign_changeBorder hJ hi hr hn.isOver hG.contDiffOn hu (fun _ _ => ⟨rfl, rfl, rfl⟩) hb,
    hε _ hb', hU ⟨hG.regauge, hn, hε⟩ h']
  push_cast
  rfl

end SpinFloer
