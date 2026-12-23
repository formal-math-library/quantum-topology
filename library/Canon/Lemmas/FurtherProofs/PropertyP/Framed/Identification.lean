/-
Identifications of framed manifolds from parametrisations.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Identifications from parametrisations

Parts of two framed manifolds are often described by the same coordinates.  Points with the same
coordinates correspond to each other, and this relation is an identification as soon as it is one to
one and the frames have the same components in the coordinates.

## Main results

* `FurtherProofs.PropertyP.exists_isFrameIdentification_of_relation`: identifications from
  relations.
* `FurtherProofs.PropertyP.exists_transfer`: functions from coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I' x}

/-- **Identifications from relations**: a one to one relation between the points of two framed
manifolds is an identification if it is, near related points, the graph of a smooth function which
carries the frame along, and so the other way round. -/
theorem exists_isFrameIdentification_of_relation [Nonempty M] [Nonempty N] {R : M → N → Prop}
    (h1 : ∀ x y y', R x y → R x y' → y = y') (h2 : ∀ x x' y, R x y → R x' y → x = x')
    (hr : ∀ x y, R x y → ∃ r : M → N, ContMDiffAt I I' ∞ r x ∧ (∀ᶠ z in 𝓝 x, R z (r z)) ∧
      ∀ i, mfderiv I I' r x (e i x) = e' i (r x))
    (hs : ∀ x y, R x y → ∃ s : N → M, ContMDiffAt I' I ∞ s y ∧ ∀ᶠ z in 𝓝 y, R (s z) z) :
    ∃ σ : OpenPartialHomeomorph M N, IsFrameIdentification e e' σ ∧
      σ.source = {x | ∃ y, R x y} ∧ ∀ x y, R x y → σ x = y := by
  set a : M → N := fun x => Classical.epsilon (R x)
  set b : N → M := fun y => Classical.epsilon fun x => R x y
  have ha : ∀ {x y}, R x y → a x = y := fun {x y} h =>
    h1 x _ _ (Classical.epsilon_spec (p := R x) ⟨y, h⟩) h
  have hb : ∀ {x y}, R x y → b y = x := fun {x y} h =>
    h2 _ _ y (Classical.epsilon_spec (p := fun x => R x y) ⟨x, h⟩) h
  have hac : ∀ x y, R x y → ContMDiffAt I I' ∞ a x := fun x y h => by
    obtain ⟨r, hr, hz, -⟩ := hr x y h
    exact hr.congr_of_eventuallyEq (hz.mono fun z hz => ha hz)
  have hbc : ∀ x y, R x y → ContMDiffAt I' I ∞ b y := fun x y h => by
    obtain ⟨s, hs, hz⟩ := hs x y h
    exact hs.congr_of_eventuallyEq (hz.mono fun z hz => hb hz)
  have ha' : ContMDiffOn I I' ∞ a {x | ∃ y, R x y} := fun x ⟨y, h⟩ => (hac x y h).contMDiffWithinAt
  have hb' : ContMDiffOn I' I ∞ b {y | ∃ x, R x y} := fun y ⟨x, h⟩ => (hbc x y h).contMDiffWithinAt
  have ho : IsOpen {x | ∃ y, R x y} := isOpen_iff_mem_nhds.2 fun x ⟨y, h⟩ => by
    obtain ⟨r, -, hz, -⟩ := hr x y h
    exact hz.mono fun z hz => ⟨r z, hz⟩
  have ho' : IsOpen {y | ∃ x, R x y} := isOpen_iff_mem_nhds.2 fun y ⟨x, h⟩ => by
    obtain ⟨s, -, hz⟩ := hs x y h
    exact hz.mono fun z hz => ⟨s z, hz⟩
  let σ : OpenPartialHomeomorph M N :=
    { toFun := a
      invFun := b
      source := {x | ∃ y, R x y}
      target := {y | ∃ x, R x y}
      map_source' := by
        rintro x ⟨y, h⟩
        exact ⟨x, (ha h).symm ▸ h⟩
      map_target' := by
        rintro y ⟨x, h⟩
        exact ⟨y, (hb h).symm ▸ h⟩
      left_inv' := by
        rintro x ⟨y, h⟩
        rw [ha h, hb h]
      right_inv' := by
        rintro y ⟨x, h⟩
        rw [hb h, ha h]
      open_source := ho
      open_target := ho'
      continuousOn_toFun := ha'.continuousOn
      continuousOn_invFun := hb'.continuousOn }
  refine ⟨σ, ⟨ha', hb', ?_⟩, rfl, fun x y h => ha h⟩
  rintro x ⟨y, h⟩ i
  obtain ⟨r, -, hz, hd⟩ := hr x y h
  have h3 : a =ᶠ[𝓝 x] r := hz.mono fun z hz => ha hz
  show mfderiv I I' a x (e i x) = e' i (a x)
  rw [h3.mfderiv_eq, h3.self_of_nhds]
  exact hd i

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {Q : Type*} [TopologicalSpace Q] [ChartedSpace K Q]

/-- **Functions from coordinates**: a function of the coordinates is a function of the points. -/
theorem exists_transfer {f : Q → M} {g : Q → N} {p : Q} (hf : IsLocalDiffeomorphAt J I ∞ f p)
    (hg : ContMDiffAt J I' ∞ g p) {O : Set Q} (hO : O ∈ 𝓝 p) :
    ∃ r : M → N, ContMDiffAt I I' ∞ r (f p) ∧ r (f p) = g p ∧
      (∀ᶠ z in 𝓝 (f p), ∃ q ∈ O, f q = z ∧ g q = r z) ∧
      ∀ v, mfderiv I I' r (f p) (mfderiv J I f p v) = mfderiv J I' g p v := by
  set s := hf.localInverse
  have hs : s (f p) = p := hf.localInverse_left_inv hf.localInverse_mem_target
  have hg' : ContMDiffAt J I' ∞ g (s (f p)) := by rwa [hs]
  have hr : ContMDiffAt I I' ∞ (g ∘ s) (f p) := hg'.comp (f p) hf.localInverse_contMDiffAt
  refine ⟨g ∘ s, hr, congrArg g hs, ?_, fun v => ?_⟩
  · have hc : Tendsto s (𝓝 (f p)) (𝓝 p) := by
      have := hf.localInverse_contMDiffAt.continuousAt
      rwa [ContinuousAt, hs] at this
    filter_upwards [hc hO, hf.localInverse_eventuallyEq_right] with z hz hz'
    exact ⟨s z, hz, hz', rfl⟩
  · have h1 : (g ∘ s) ∘ f =ᶠ[𝓝 p] g := by
      filter_upwards [hf.localInverse_eventuallyEq_left] with q hq using congrArg g hq
    have h2 := mfderiv_comp p (hr.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq] at h2
    exact (congrArg (fun L : TangentSpace J p →L[ℝ] E => L v) h2).symm

end FurtherProofs.PropertyP
