/-
The thickened torus as an irreducible 3-manifold bounded by incompressible tori.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.SpaceRegion
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Schoenflies.Transfer
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.ToroidalBoundary
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The thickened torus

The facts about the thickened torus `T² × [0, 1]` that the pieces of a torus decomposition are
tested on.

* `Published3.isIrreducible_thickenedTorus`: it is irreducible.
* `Published3.nonempty_orientation_thickenedTorus`: it is orientable.
* `Published3.hasToroidalBoundary_thickenedTorus`: its boundary consists of two tori.
* `Published3.isPi1Injective_boundary_thickenedTorus`: the boundary tori are incompressible.
-/

namespace Published3

open Set Metric Topology Manifold3 TopManifold

/-- A bicollared sphere misses the boundary of the space. -/
theorem notMem_boundary_of_sphereCollar {M : Type*} [TopologicalSpace M]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : c p ∉ boundary 3 M := fun hp => by
  rw [mem_boundary_iff_of_isOpenEmbedding hc] at hp
  obtain ⟨ψ, hψ⟩ := exists_chart_prod (k := 2) (m := 1) (exists_chart_sphere_plane p.1)
    ⟨realEuclidean.toOpenPartialHomeomorph, mem_univ p.2⟩
  exact notMem_boundary_of_mem_source ψ hψ hp

/-- The thickened torus is irreducible: its spheres lie in the interior `T² × (0, 1)`. -/
theorem isIrreducible_thickenedTorus : IsIrreducible ((Circle × Circle) × unitInterval) := by
  refine exists_ball_of_bicollar_of_isOpenEmbedding (M := (Circle × Circle) × ℝ)
    (fun _ hc => exists_ball_of_bicollar_torus_prod_real hc) fun c hc => ?_
  have hs : IsOpenEmbedding unitInterval.sigmoid :=
    ⟨isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  refine ⟨Prod.map id unitInterval.sigmoid, IsOpenEmbedding.id.prodMap hs, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h := notMem_boundary_of_sphereCollar hc p
  rw [boundary_torus_prod_unitInterval] at h
  rw [range_prodMap, range_id, unitInterval.range_sigmoid]
  exact ⟨mem_univ _, unitInterval.pos_iff_ne_zero.2 fun h0 => h (Or.inl h0),
    unitInterval.lt_one_iff_ne_one.2 fun h1 => h (Or.inr h1)⟩

/-- The thickened torus as the points of space whose distance from a circle lies between `1 / 2` and
`1`. -/
noncomputable def thickenedTorusInSpace (q : (Circle × Circle) × unitInterval) : ℂ × ℝ :=
  (((2 + (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).re : ℝ) : ℂ) * (q.1.1 : ℂ),
    (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).im)

/-- The thickened torus lies in space without self-intersections. -/
theorem injective_thickenedTorusInSpace : Function.Injective thickenedTorusInSpace := by
  have hnorm : ∀ q : (Circle × Circle) × unitInterval, ‖(thickenedTorusInSpace q).1‖ =
      2 + (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).re ∧
      0 < 2 + (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).re := fun q => by
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (q.1.2 : ℂ)).trans (Circle.norm_coe _).le)).1
    have h2 := q.2.2.1
    have h3 := q.2.2.2
    have h4 : 0 < 2 + (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).re := by nlinarith
    rw [thickenedTorusInSpace, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h4.le]
    exact ⟨rfl, h4⟩
  intro p q h
  have hp := (hnorm p).1
  rw [h, (hnorm q).1] at hp
  have h2 : (1 + (p.2 : ℝ)) / 2 * (p.1.2 : ℂ).im = (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).im :=
    congrArg Prod.snd h
  have hv : ∀ v : Circle, (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := fun v => by
    rw [← Circle.normSq_coe v, Complex.normSq_apply]
    ring
  have ht : (p.2 : ℝ) = q.2 := by
    have h1 := hv p.1.2
    have h3 := hv q.1.2
    have h5 : (1 + (p.2 : ℝ)) / 2 * (p.1.2 : ℂ).re = (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).re := by
      linarith
    have h4 : ((1 + (p.2 : ℝ)) / 2) ^ 2 = ((1 + (q.2 : ℝ)) / 2) ^ 2 := by
      linear_combination -((1 + (p.2 : ℝ)) / 2) ^ 2 * h1 +
        ((1 + (p.2 : ℝ)) / 2 * (p.1.2 : ℂ).re + (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).re) * h5 +
        ((1 + (p.2 : ℝ)) / 2 * (p.1.2 : ℂ).im + (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).im) * h2 +
        ((1 + (q.2 : ℝ)) / 2) ^ 2 * h3
    have h6 := p.2.2.1
    have h7 := q.2.2.1
    nlinarith
  have hpos : 0 < (1 + (q.2 : ℝ)) / 2 := by linarith [q.2.2.1]
  rw [ht] at hp h2
  have hre : (p.1.2 : ℂ).re = (q.1.2 : ℂ).re := mul_left_cancel₀ hpos.ne' (by linarith)
  have him : (p.1.2 : ℂ).im = (q.1.2 : ℂ).im := mul_left_cancel₀ hpos.ne' h2
  have hu : (p.1.1 : ℂ) = q.1.1 := by
    have h3 : ((2 + (1 + (p.2 : ℝ)) / 2 * (p.1.2 : ℂ).re : ℝ) : ℂ) * (p.1.1 : ℂ) =
        ((2 + (1 + (q.2 : ℝ)) / 2 * (q.1.2 : ℂ).re : ℝ) : ℂ) * (q.1.1 : ℂ) := congrArg Prod.fst h
    rw [ht, hre] at h3
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hnorm q).2.ne') h3
  exact Prod.ext (Prod.ext (Circle.ext hu) (Circle.ext (Complex.ext hre him))) (Subtype.ext ht)

/-- The thickened torus is orientable: it lies in space. -/
theorem nonempty_orientation_thickenedTorus :
    Nonempty (Orientation 3 ((Circle × Circle) × unitInterval)) :=
  FurtherTheory.nonempty_orientation_of_space
    (isTopologicalManifold_torus.prod_one isTopologicalManifold_unitInterval)
    (by unfold thickenedTorusInSpace; fun_prop) injective_thickenedTorusInSpace

/-- The boundary of the thickened torus consists of two tori. -/
theorem hasToroidalBoundary_thickenedTorus :
    HasToroidalBoundary ((Circle × Circle) × unitInterval) := by
  let e : Fin 2 × (Circle × Circle) → ↥({p | p.2 = 0 ∨ p.2 = 1} :
      Set ((Circle × Circle) × unitInterval)) := fun q =>
    ⟨(q.2, if q.1 = 0 then 0 else 1), by by_cases h : q.1 = 0 <;> simp [h]⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, x'⟩ h
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.1.2) h
      fin_cases i <;> fin_cases j <;> simp_all [e]
    · rintro ⟨⟨x, t⟩, ht⟩
      rcases ht with ht | ht <;> obtain rfl : t = _ := ht
      · exact ⟨(0, x), Subtype.ext (by simp [e])⟩
      · exact ⟨(1, x), Subtype.ext (by simp [e])⟩
  have hcont : Continuous e := (continuous_snd.prodMk ((continuous_of_discreteTopology
    (f := fun i : Fin 2 => if i = 0 then (0 : unitInterval) else 1)).comp
      continuous_fst)).subtype_mk _
  exact ⟨2, ⟨((Homeomorph.setCongr boundary_torus_prod_unitInterval).trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e he) hcont).symm)⟩⟩

/-- The boundary tori of the thickened torus are incompressible. -/
theorem isPi1Injective_boundary_thickenedTorus :
    IsPi1Injective (boundary 3 ((Circle × Circle) × unitInterval)) := by
  rw [boundary_torus_prod_unitInterval]
  exact CharacteristicPairExamples.isPi1Injective_ends (Circle × Circle)

end Published3
