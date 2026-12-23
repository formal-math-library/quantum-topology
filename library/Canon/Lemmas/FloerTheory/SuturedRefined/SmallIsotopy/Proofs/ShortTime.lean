/-
Short times of an isotopy keep the Spin^c structures of nearby crossings.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.Lower
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer

/-!
# Short times of an isotopy

Along a fixed isotopy of the surface the tracks up to a short time of the points moved near a
given point stay near it.  So if the upper circles of a diagram are moved by an isotopy
up to a short time, crossings near those of a generator have its structure.

## Main results

* `FarFloer.Sutured.eventually_track_mem`: short tracks.
* `FarFloer.Sutured.exists_nhds_isGeneratorSpinc_upperTime`: the structures.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace FarFloer.Sutured

section Track

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : Set S}

/-- An isotopy run at a constant speed. -/
def scaledIsotopy (A : AmbientIsotopy 𝓘(ℝ, ℂ) P) (τ : ℝ) : AmbientIsotopy 𝓘(ℝ, ℂ) P where
  map σ := A.map (σ * τ)
  contMDiff_map := A.contMDiff_map.comp
    ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd)
  contMDiff_symm := A.contMDiff_symm.comp
    ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd)
  map_zero z := by rw [zero_mul]; exact A.map_zero z
  map_eq_self σ z hz := A.map_eq_self _ z hz

/-- The tracks up to short times of points that end near `p` stay near `p`. -/
theorem eventually_track_mem (A : AmbientIsotopy 𝓘(ℝ, ℂ) P) {p : S} {W : Set S} (hW : W ∈ 𝓝 p) :
    ∀ᶠ x : ℝ × S in 𝓝 ((0 : ℝ), p),
      ∀ σ ∈ Icc (0 : ℝ) 1, A.map (σ * x.1) ((A.map x.1).symm x.2) ∈ W := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ _ => ?_
  have hc : Continuous fun y : (ℝ × S) × ℝ => A.map (y.2 * y.1.1) ((A.map y.1.1).symm y.1.2) :=
    A.contMDiff_map.continuous.comp (f := fun y : (ℝ × S) × ℝ =>
      (y.2 * y.1.1, (A.map y.1.1).symm y.1.2))
      ((continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
        (A.contMDiff_symm.continuous.comp continuous_fst))
  refine (hc.tendsto (((0 : ℝ), p), σ)).eventually_mem ?_
  have h0 : (A.map 0).symm p = p := (A.map 0).toEquiv.symm_apply_eq.2 (A.map_zero p).symm
  simp only [mul_zero]
  rw [h0, A.map_zero]
  exact hW

end Track

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- Neighbourhoods whose short tracks stay in given ones. -/
theorem exists_nhds_eventually_track_mem {L : Set D.Surface}
    (A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) {p : Fin D.size → D.Surface}
    {W : Fin D.size → Set D.Surface} (hW : ∀ k, W k ∈ 𝓝 (p k)) :
    ∃ U : Fin D.size → Set D.Surface, (∀ k, U k ∈ 𝓝 (p k)) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ k, ∀ y ∈ U k,
        A.map τ ((A.map τ).symm y) = y ∧
          ∀ σ ∈ Icc (0 : ℝ) 1, A.map (σ * τ) ((A.map τ).symm y) ∈ W k := by
  have h : ∀ k, ∃ V ∈ 𝓝 (0 : ℝ), ∃ U ∈ 𝓝 (p k), ∀ τ ∈ V, ∀ y ∈ U,
      ∀ σ ∈ Icc (0 : ℝ) 1, A.map (σ * τ) ((A.map τ).symm y) ∈ W k := fun k => by
    obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.1 (eventually_track_mem A (hW k))
    exact ⟨V, hV, U, hU, fun τ hτ y hy => hVU (mk_mem_prod hτ hy)⟩
  choose V hV U hU hVU using h
  exact ⟨U, hU, (eventually_all.2 fun k => eventually_of_mem (hV k)
    fun τ hτ y hy => ⟨(A.map τ).apply_symm_apply y, hVU k τ hτ y hy⟩)⟩

/-- **Upper circles moved for a short time.** -/
theorem exists_nhds_isGeneratorSpinc_upperTime (D : BalancedDiagram γ)
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    {L : Set D.Surface} (hL : IsCompact L) (A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ)
    (p : Fin D.size → D.Surface) :
    ∃ U : Fin D.size → Set D.Surface, (∀ k, U k ∈ 𝓝 (p k)) ∧ ∀ᶠ τ in 𝓝 (0 : ℝ),
      ∀ (x : D.Generator), SymmetricProductSpace.mk p = (x : D.SymProduct) →
      ∀ E : BalancedDiagram γ, range E.inclusion = range D.inclusion →
        E.inclusion '' Manifold3.circleSet E.lower =
          D.inclusion '' Manifold3.circleSet D.lower →
        E.inclusion '' Manifold3.circleSet E.upper =
          D.inclusion '' (A.map τ '' Manifold3.circleSet D.upper) →
      ∀ (h : E.size = D.size) (x' : E.Generator) (p' : Fin E.size → E.Surface),
        SymmetricProductSpace.mk p' = (x' : E.SymProduct) →
        (∀ k, ∃ y ∈ U (Fin.cast h k), E.inclusion (p' k) = D.inclusion y) →
        ∀ s, D.IsGeneratorSpinc x s → E.IsGeneratorSpinc x' s := by
  obtain ⟨W, hW, hkey⟩ := exists_nhds_isGeneratorSpinc_upper D hfield p
  obtain ⟨U, hU, hev⟩ := exists_nhds_eventually_track_mem A hW
  refine ⟨U, hU, hev.mono fun τ hτ x hx E hr hl hu h x' p' hp' hnear => ?_⟩
  refine hkey x hx hL (scaledIsotopy A τ) E hr hl
    (by simpa [scaledIsotopy] using hu) h x' p' hp' fun k => ?_
  obtain ⟨y, hy, hye⟩ := hnear k
  obtain ⟨he, htrack⟩ := hτ _ y hy
  exact ⟨(A.map τ).symm y, by simpa [scaledIsotopy, he] using hye, htrack⟩

end FarFloer.Sutured

end
