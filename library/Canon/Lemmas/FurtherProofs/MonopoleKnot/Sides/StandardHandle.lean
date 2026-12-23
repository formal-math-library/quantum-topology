/-
The standard surface as a torus with handles.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.HomeomorphInvariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorus
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.ConnectedSum
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.TorusType

/-!
# The standard surface as a torus with handles

The standard surface of genus `h + 1` is the connected sum of a torus and the standard surface of
genus `h`.

## Main results

* `MonopoleKnot.Sides.exists_isHandledTorus_standard`: the standard surface is a torus with handles.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- **The standard surface of genus `h + 1` is a torus with `h` handles** put in for one point, and
some open set of it misses the torus. -/
theorem exists_isHandledTorus_standard (h : ℕ) :
    ∃ (p : Circle × Circle) (J : Circle × Circle → Surface.standard (h + 1)),
      IsHandledTorus h {p} J ∧ ∃ O, IsOpen O ∧ O.Nonempty ∧ Disjoint O (J '' {p}ᶜ) := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := GaugeAnalysis.Closure.exists_euclideanCopy (I := (𝓡 1).prod (𝓡 1))
    (n := 2) (by simp) (Circle × Circle)
  have := e.toHomeomorph.t2Space
  let z : Circle := ⟨⟨-3 / 5, -4 / 5⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num)⟩
  obtain ⟨a, had, hai, ha⟩ :=
    Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) (e (z, z))
  have hB := Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard h))
  have := hB.t2Space
  obtain ⟨b₀, -, hb₀, -⟩ := exists_disc_subset (p := hB.nonempty.some) Filter.univ_mem
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨U, O, hU, hO, hqU, hqO, hUO⟩ := t2_separation (hb₀.ne hv)
  obtain ⟨b, hbd, hbi, -, hbU⟩ := exists_disc_subset (hU.mem_nhds hqU)
  have hOb : Disjoint O (range b) := hUO.symm.mono_right hbU
  obtain ⟨F, _, _, _, _, jA, jB, hF⟩ := exists_isConnectedSum had hai hbd hbi
  have hFt := hF.isOfType (Surface.isOfType_torus.of_homeomorph e.toHomeomorph) hB
  rw [add_comm] at hFt
  obtain ⟨-, ⟨eF⟩⟩ := hFt.homeomorph_standard_of_isPlanarAt fun x => ⟨_, mem_chart_source _ x⟩
  have := isCompact_iff_compactSpace.1 (Surface.isCompact_standard (h + 1))
  obtain ⟨o⟩ := Manifold.IsOrientableB.of_homeomorph (n := 2)
    ⟨Surface.standardOrientation (h + 1)⟩ eF.symm
  obtain ⟨Φ, -⟩ := Surface.exists_diffeomorph_standard_of_isOfType hFt o
  have he : ∀ {x}, x ≠ (z, z) → e x ≠ a 0 := fun hx h' => hx (e.injective (h'.trans ha))
  have hb : ∀ x ∈ O, x ≠ b 0 := fun x hx h' => disjoint_left.1 hOb hx ⟨0, h'.symm⟩
  refine ⟨(z, z), fun x => Φ (jA (e x)), ⟨?_, isClosed_singleton, ?_, fun x hx y hy hxy => ?_,
    fun x hx => ?_⟩, Φ '' (jB '' O), Φ.toHomeomorph.isOpenMap _ ?_,
    (Nonempty.image _ ⟨_, hqO⟩).image _, ?_⟩
  · exact Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  · rintro _ rfl
    have h1 : (z : ℂ).re = -3 / 5 := rfl
    have h2 : (z : ℂ).im = -4 / 5 := rfl
    simp only [h1, h2]
    norm_num
  · exact e.injective (hF.left.injOn (he hx) (he hy) (Φ.injective hxy))
  · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorph x)
      (hF.left.isLocalDiffeomorphAt _ (he hx))) (Φ.isLocalDiffeomorph _)
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hF.right.isLocalDiffeomorphAt x (hb x hx)).map_nhds_eq']
    exact Filter.image_mem_map (hO.mem_nhds hx)
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨v, -, -, hv⟩ := (hF.eq_iff _ (he hy) x (hb x hx)).1 (Φ.injective hxy)
    exact disjoint_left.1 hOb hx ⟨v, hv⟩

end FurtherProofs.MonopoleKnot.Sides
