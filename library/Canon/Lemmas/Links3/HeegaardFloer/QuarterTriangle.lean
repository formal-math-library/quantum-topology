/-
The homotopy class of the one holomorphic triangle on the quarter disc.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.InsideMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# The triangle of the quarter disc

The quarter disc in the first quadrant is a triangle with two straight edges on the axes and a round
edge.  It gives the only holomorphic triangle between its corners.

## Main results

* `Published3.QuarterTriangle.exists_class`: its homotopy class, with Maslov index and
  multiplicities.
* `Published3.QuarterTriangle.eq_cornerOne`: the real and the round edge meet in one corner.
-/

open Complex FloerAnalysis HeegaardFloer Metric Set
open FloerAnalysis.QuarterDisc FloerAnalysis.TriangleModel HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel
open scoped Manifold

namespace Published3.QuarterTriangle

/-- The homotopy classes of Whitney triangles between the corners of the quarter disc. -/
abbrev Class : Type :=
  TriangleClass (torus (single realArc)) (torus (single imagArc)) (torus (single roundArc))
    (pt 0) (pt I) (pt 1)

/-- There is one class with a holomorphic triangle.  It has one such triangle, the Maslov index
zero, the multiplicity one inside the quarter disc and the multiplicity zero outside. -/
theorem exists_class : ∃ ψ : Class,
    (∀ μ, IsTriangleIndex (single realArc) (single imagArc) (single roundArc) ψ μ ↔ μ = 0) ∧
    (∀ z ∈ outside, ∀ n, IsTriangleMultiplicity z ψ n ↔ n = 0) ∧
    (∀ z ∈ openQuarter, ∀ n, IsTriangleMultiplicity z ψ n ↔ n = 1) ∧
    (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ).ncard = 1 ∧
    ∀ φ : Class, φ ≠ ψ → (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily φ).ncard = 0 := by
  obtain ⟨u, h, hu, hmem, hm⟩ := exists_quarterTriangle
  have huniq : ∀ {φ : Class} {u'}, u' ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily φ → u' = u :=
    fun h' => ContinuousMap.ext fun z => (eq_quarterTriangle h' z).trans (hu z).symm
  refine ⟨Quot.mk _ ⟨u, h⟩, isTriangleIndex_iff _, fun z hz n => ?_, fun z hz n =>
    FloerTheory.TriangleStepTests.isTriangleMultiplicity_inside hz hmem n,
    Set.ncard_eq_one.2 ⟨u, Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun _ => huniq⟩⟩,
    fun φ hφ => ?_⟩
  · have h0 := hm z fun hq => hz (Or.inl (Or.inl (Or.inl hq)))
    have hoff := notMem_arcs hz
    simp only [mem_union, not_or] at hoff
    obtain ⟨m, -, hmu⟩ := existsUnique_isTriangleMultiplicity (a := single realArc)
      (b := single imagArc) (c := single roundArc) (fun _ => hoff.1.1) (fun _ => hoff.1.2)
      (fun _ => hoff.2) (Quot.mk _ ⟨u, h⟩ : Class)
    exact ⟨fun hn => (hmu n hn).trans (hmu 0 h0).symm, fun hn => hn ▸ h0⟩
  · by_contra h0
    obtain ⟨u', hu'⟩ := Set.nonempty_of_ncard_ne_zero h0
    obtain rfl := huniq hu'
    obtain ⟨_, rfl, -⟩ := hu'
    exact hφ rfl

/-- The corner of the two straight edges. -/
noncomputable def cornerZero : ↥(torus (single realArc) ∩ torus (single imagArc)) :=
  ⟨pt 0, (mk_mem_torus_single_iff _).2 (by norm_num [realArc]),
    (mk_mem_torus_single_iff _).2 (by norm_num [imagArc])⟩

/-- The corner on the imaginary axis. -/
noncomputable def cornerI : ↥(torus (single imagArc) ∩ torus (single roundArc)) :=
  ⟨pt I, (mk_mem_torus_single_iff _).2 (by norm_num [imagArc]),
    (mk_mem_torus_single_iff _).2 (by norm_num [roundArc])⟩

/-- The corner on the real axis. -/
noncomputable def cornerOne : ↥(torus (single realArc) ∩ torus (single roundArc)) :=
  ⟨pt 1, (mk_mem_torus_single_iff _).2 (by norm_num [realArc]),
    (mk_mem_torus_single_iff _).2 (by norm_num [roundArc])⟩

/-- The real axis and the round arc meet in one point. -/
theorem eq_cornerOne (v : ↥(torus (single realArc) ∩ torus (single roundArc))) : v = cornerOne := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hv⟩ := v
  have h1 := (mk_mem_torus_single_iff s).1 hv
  have h2 : s 0 ∈ realArc := hs 0
  refine Subtype.ext (congrArg SymmetricProductSpace.mk (funext fun k => ?_))
  obtain rfl := Subsingleton.elim k 0
  have hsq := Complex.sq_norm (s 0)
  rw [h1.1, Complex.normSq_apply, h2.1] at hsq
  refine Complex.ext ?_ h2.1
  rw [Complex.one_re]
  nlinarith [h2.2.1]

/-- The point `-1 - i` lies outside the quarter disc and off the axes and the circle. -/
theorem neg_one_sub_I_mem : (-1 - I : ℂ) ∈ outside := by
  simp only [outside, quarter, mem_compl_iff, mem_union, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  have h : ‖(-1 - I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  rintro (((h1 | h1) | h1) | h1)
  · norm_num at h1
  · norm_num at h1
  · norm_num at h1
  · rw [h1] at h
    norm_num at h

/-- The point `(1 + i) / 4` lies inside. -/
theorem quarter_mem : (1 / 4 + 1 / 4 * I : ℂ) ∈ openQuarter := by
  have h : ‖(1 / 4 + 1 / 4 * I : ℂ)‖ ^ 2 = 1 / 8 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  refine ⟨?_, by norm_num, by norm_num⟩
  nlinarith [norm_nonneg (1 / 4 + 1 / 4 * I : ℂ)]

end Published3.QuarterTriangle
