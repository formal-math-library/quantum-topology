/-
The closed disc as a closed triangle with three given points of its circle as corners.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The disc with three marked points of its circle

Three different points of the unit circle are the corners of an inscribed triangle, and the
radial rescaling about its centroid carries this triangle onto the closed disc, fixing the
corners.  So the closed disc without these points has an ideal triangulation with one face and
three boundary edges.

## Main results

* `exists_triangle_disc`: the continuous bijection from the closed triangle onto
  the closed disc with the given corners.
* `exists_idealTriangulation_compl_three`: the triangulation with one face.
-/

open Set Metric Topology Surface

namespace GarsideBaxter.DonaldsonThomas

/-- The combination carries the closed triangle onto the convex hull of the points. -/
theorem image_linearCombination_stdSimplex (a : Fin 3 → ℂ) :
    Fintype.linearCombination ℝ a '' stdSimplex ℝ (Fin 3) = convexHull ℝ (range a) := by
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
  congr 2
  funext i
  simp [Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

/-- **The disc as a triangle with given corners.**  For three different points of the unit circle
there is a continuous bijection from the closed triangle onto the closed unit disc which carries
the vertices to these points. -/
theorem exists_triangle_disc {a : Fin 3 → ℂ} (ha : Function.Injective a)
    (hnorm : ∀ i, ‖a i‖ = 1) :
    ∃ φ : stdSimplex ℝ (Fin 3) → ℂ, Continuous φ ∧ Function.Injective φ ∧
      range φ = closedBall 0 1 ∧
      ∀ (x : stdSimplex ℝ (Fin 3)) (i : Fin 3), (x : Fin 3 → ℝ) = Pi.single i 1 → φ x = a i := by
  have hind : AffineIndependent ℝ a :=
    EuclideanGeometry.Cospherical.affineIndependent (s := sphere (0 : ℂ) 1)
      ⟨0, 1, fun p hp => hp⟩ (range_subset_iff.2 fun i => mem_sphere_zero_iff_norm.2 (hnorm i)) ha
  let b : AffineBasis (Fin 3) ℝ ℂ := ⟨a, hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [Complex.finrank_real_complex])⟩
  obtain ⟨c, hc⟩ : ∃ c, c ∈ interior (convexHull ℝ (range a)) :=
    ⟨_, b.centroid_mem_interior_convexHull⟩
  have hsub : convexHull ℝ (range a) ⊆ closedBall (0 : ℂ) 1 :=
    convexHull_min (range_subset_iff.2 fun i => mem_closedBall_zero_iff.2 (hnorm i).le)
      (convex_closedBall 0 1)
  -- both sets moved so that the centre is at the origin
  set t : Set ℂ := (fun z => z + c) ⁻¹' convexHull ℝ (range a)
  set s : Set ℂ := (fun z => z + c) ⁻¹' closedBall (0 : ℂ) 1
  have htc : Convex ℝ t := (convex_convexHull ℝ _).translate_preimage_left c
  have hsc : Convex ℝ s := (convex_closedBall 0 1).translate_preimage_left c
  have ht0 : t ∈ 𝓝 (0 : ℂ) :=
    (continuous_add_const c).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hc)
  have hts : t ⊆ s := preimage_mono hsub
  have hs0 : s ∈ 𝓝 (0 : ℂ) := Filter.mem_of_superset ht0 hts
  have hsb : Bornology.IsVonNBounded ℝ s := by
    refine (NormedSpace.isVonNBounded_closedBall ℝ ℂ (1 + ‖c‖)).subset fun z hz => ?_
    have hz' : ‖z + c‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    rw [mem_closedBall_zero_iff]
    have := norm_sub_le (z + c) c
    rw [add_sub_cancel_right] at this
    linarith
  have htb := hsb.subset hts
  have hsclosed : IsClosed s := isClosed_closedBall.preimage (continuous_add_const c)
  have htclosed : IsClosed t :=
    ((finite_range a).isClosed_convexHull ℝ).preimage (continuous_add_const c)
  let G := gaugeRescaleHomeomorph s t hsc hs0 hsb htc ht0 htb
  have hG : G '' s = t := by
    have h : G '' closure s = closure t := image_gaugeRescaleHomeomorph_closure ..
    rwa [hsclosed.closure_eq, htclosed.closure_eq] at h
  -- the corners are on both frontiers, so they are fixed
  have hfix : ∀ i, G.symm (a i - c) = a i - c := fun i => by
    have hat : a i - c ∈ t := by
      change a i - c + c ∈ convexHull ℝ (range a)
      rw [sub_add_cancel]
      exact subset_convexHull ℝ _ (mem_range_self i)
    have hns : a i - c ∉ interior s := fun h => by
      have h' : a i - c ∈ Homeomorph.addRight c ⁻¹' interior (closedBall (0 : ℂ) 1) := by
        rw [Homeomorph.preimage_interior]
        exact h
      simp only [mem_preimage, Homeomorph.coe_addRight, sub_add_cancel] at h'
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hnorm] at h'
      exact lt_irrefl _ h'
    have h1 : gauge s (a i - c) = 1 :=
      (gauge_eq_one_iff_mem_frontier hsc hs0).2 ⟨subset_closure (hts hat), hns⟩
    have h2 : gauge t (a i - c) = 1 :=
      (gauge_eq_one_iff_mem_frontier htc ht0).2
        ⟨subset_closure hat, fun h => hns (interior_mono hts h)⟩
    rw [Homeomorph.symm_apply_eq]
    change _ = gaugeRescale s t (a i - c)
    rw [gaugeRescale_def, h1, h2, div_one, one_smul]
  refine ⟨fun x => G.symm (Fintype.linearCombination ℝ a x - c) + c, ?_, ?_, ?_, fun x i hx => ?_⟩
  · have : Continuous fun x : stdSimplex ℝ (Fin 3) => Fintype.linearCombination ℝ a x :=
      ((Fintype.linearCombination ℝ a).continuous_of_finiteDimensional).comp continuous_subtype_val
    exact (G.symm.continuous.comp (this.sub continuous_const)).add continuous_const
  · intro x y h
    have h' : Fintype.linearCombination ℝ a x = Fintype.linearCombination ℝ a y :=
      sub_left_injective (G.symm.injective (add_left_injective c h))
    refine Subtype.ext (funext fun i => sub_eq_zero.1 ?_)
    refine affineIndependent_iff.1 hind Finset.univ (fun j => (x : Fin 3 → ℝ) j - y.1 j) ?_ ?_ i
      (Finset.mem_univ i)
    · simp only [Finset.sum_sub_distrib]
      exact sub_eq_zero.2 (x.2.2.trans y.2.2.symm)
    · simp only [sub_smul, Finset.sum_sub_distrib, ← Fintype.linearCombination_apply]
      exact sub_eq_zero.2 h'
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx : Fintype.linearCombination ℝ a x - c ∈ G '' s := by
        rw [hG]
        change Fintype.linearCombination ℝ a x - c + c ∈ convexHull ℝ (range a)
        rw [sub_add_cancel, ← image_linearCombination_stdSimplex]
        exact mem_image_of_mem _ x.2
      obtain ⟨w, hw, hwx⟩ := hx
      dsimp only
      rw [← hwx, Homeomorph.symm_apply_apply]
      exact hw
    · intro hz
      have hz' : G (z - c) ∈ t := hG ▸ mem_image_of_mem G
        (show z - c + c ∈ closedBall (0 : ℂ) 1 by rwa [sub_add_cancel])
      have hz'' : G (z - c) + c ∈ Fintype.linearCombination ℝ a '' stdSimplex ℝ (Fin 3) := by
        rw [image_linearCombination_stdSimplex]
        exact hz'
      obtain ⟨x, hx, hxz⟩ := hz''
      refine ⟨⟨x, hx⟩, ?_⟩
      change G.symm (Fintype.linearCombination ℝ a x - c) + c = z
      rw [hxz, add_sub_cancel_right, Homeomorph.symm_apply_apply, sub_add_cancel]
  · dsimp only
    have : Fintype.linearCombination ℝ a x = a i := by
      simp [Fintype.linearCombination_apply, hx, Pi.single_apply, ite_smul]
    rw [this, hfix, sub_add_cancel]

/-- **The disc with three marked points.**  A Hausdorff space homeomorphic to the closed unit
disc, without three different points of the circle, has an ideal triangulation with one face. -/
theorem exists_idealTriangulation_compl_three {X : Type*} [TopologicalSpace X] [T2Space X]
    (e : X ≃ₜ closedBall (0 : ℂ) 1) {p : Fin 3 → X} (hp : Function.Injective p)
    (hnorm : ∀ i, ‖(e (p i) : ℂ)‖ = 1) :
    Nonempty (IdealTriangulation ↥(range p)ᶜ Unit (Fin 3)) := by
  obtain ⟨φ, hφc, hφi, hφr, hφv⟩ := exists_triangle_disc (a := fun i => (e (p i) : ℂ))
    (fun i j h => hp (e.injective (Subtype.ext h))) hnorm
  have hmem : ∀ x, φ x ∈ closedBall (0 : ℂ) 1 := fun x => hφr ▸ mem_range_self x
  set ψ : Unit → stdSimplex ℝ (Fin 3) → X := fun _ x => e.symm ⟨φ x, hmem x⟩ with hψ
  have hinj : Function.Injective (ψ ()) := fun x y h =>
    hφi (congrArg Subtype.val (e.symm.injective h))
  have hvert : ∀ (x : stdSimplex ℝ (Fin 3)) (i : Fin 3),
      (x : Fin 3 → ℝ) i = 1 → ψ () x = p i := fun x i hi => by
    have hx : (x : Fin 3 → ℝ) = Pi.single i 1 := by
      funext j
      by_cases hji : j = i
      · rw [hji, hi, Pi.single_eq_same]
      · have h := Finset.add_le_sum (f := (x : Fin 3 → ℝ)) (fun k _ => x.2.1 k)
          (Finset.mem_univ j) (Finset.mem_univ i) hji
        rw [Pi.single_eq_of_ne hji]
        have hsum : ∑ k, (x : Fin 3 → ℝ) k = 1 := x.2.2
        have hj : 0 ≤ (x : Fin 3 → ℝ) j := x.2.1 j
        refine le_antisymm ?_ hj
        linarith
    rw [hψ]
    dsimp only
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hφv x i hx)
  refine ⟨IdealTriangulation.ofClosed (range p) IdealTriangulation.triangleSide
    (fun e => ⟨(), e, rfl⟩) (fun q r _ h _ => Or.inl (Prod.ext rfl h)) ψ
    (fun _ => e.symm.continuous.comp (hφc.subtype_mk hmem)) (fun y _ => ?_) (fun _ x => ?_)
    fun q r => ?_⟩
  · obtain ⟨x, hx⟩ : (e y : ℂ) ∈ range φ := hφr.symm ▸ (e y).2
    refine ⟨(), x, ?_⟩
    rw [hψ]
    dsimp only
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext hx
  · constructor
    · rintro ⟨i, hi⟩
      let v : stdSimplex ℝ (Fin 3) := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
      have hv := hvert v i (Pi.single_eq_same i 1)
      exact ⟨i, by rw [hinj (hi.symm.trans hv.symm)]; exact Pi.single_eq_same i 1⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (hvert x i hi).symm⟩
  · constructor
    · intro h
      refine Or.inl (Sigma.ext (Subsingleton.elim _ _) (heq_of_eq ?_))
      exact Subtype.ext (congrArg Subtype.val (hinj h) : _)
    · rintro (rfl | h)
      · rfl
      · exact absurd h (IdealTriangulation.not_sideGlued_triangleSide q r)

end GarsideBaxter.DonaldsonThomas
