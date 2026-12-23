/-
The two parts of a solution on a short neck.
-/
import Canon.Lemmas.FloerAnalysis.CPT.ChartReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckTori
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.SplitSolution

/-!
# The two parts of a solution on a short neck

Where a solution on a short neck has one point inside the middle circle and the others outside, the
point inside is a solution in the torus, with edges on its two circles, and where the path is a
product of the given one the others are a solution of the old diagram.

## Main definitions

* `FurtherProofs.FloerNaturality.ShortNeck.outerPoints`,
  `FurtherProofs.FloerNaturality.ShortNeck.torusPoint`: the two parts.
* `FurtherProofs.FloerNaturality.ShortNeck.IsProductAt`: where the path is a product.

## Main results

* `FurtherProofs.FloerNaturality.ShortNeck.isStripSolution_torusPoint`: the point inside.
* `FurtherProofs.FloerNaturality.ShortNeck.isStripSolution_outerPoints`: the points outside.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality.ShortNeck

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  (M : ShortNeck N A J U K b P)

/-- The points outside the middle circle. -/
def outerPoints (y : SymmetricProductSpace M.marking.Carrier (D.d + 1)) :
    SymmetricProductSpace D.Surface D.d :=
  (M.split.symm y).1

/-- The point inside, on the torus. -/
def torusPoint (y : SymmetricProductSpace M.marking.Carrier (D.d + 1)) : AngleTorus :=
  M.torusPart.symm (M.split.symm y).2

/-- The reading of the torus turns `i` into `P`. -/
theorem mfderiv_torusPart_symm {p : M.marking.Carrier} (hp : p ∈ M.torusPart.target) (u : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart.symm p (Complex.I * u : ℂ)) =
      P (M.torusPart.symm p) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart.symm p u) := by
  have he : M.torusPart.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨M.contMDiffOn_torusPart.1.mdifferentiableOn (by simp),
      M.contMDiffOn_torusPart.2.mdifferentiableOn (by simp)⟩
  have hy := M.torusPart.map_target hp
  set y := M.torusPart.symm p with hydef
  have h1 := he.symm_comp_deriv hy
  have h2 := he.comp_symm_deriv hp
  have hpy : M.torusPart y = p := M.torusPart.right_inv hp
  rw [hpy] at h1
  set w : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart.symm p u with hw
  have hu : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y w : ℂ) = u := DFunLike.congr_fun h2 u
  have h3 := M.mfderiv_torusPart hy w
  rw [show (Complex.I * u : ℂ) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y (P y w) from
    (h3.trans (congrArg (Complex.I * ·) hu)).symm]
  exact DFunLike.congr_fun h1 (P y w)

/-- The splitting of a tuple. -/
theorem split_symm_mem {y : SymmetricProductSpace M.marking.Carrier (D.d + 1)}
    (hy : y ∈ M.split.target) :
    (∀ a ∈ points (M.outerPoints y), a ∈ M.outer.source) ∧
      (M.split.symm y).2 ∈ M.inner ∧ (M.split.symm y).2 ∈ M.torusPart.target ∧
      M.torusPart (M.torusPoint y) = (M.split.symm y).2 := by
  obtain ⟨h1, h2⟩ := (mem_splitChart_source _ _ _).1 (M.split.map_target hy)
  exact ⟨h1, h2, M.inner_subset_torusPart_target h2,
    M.torusPart.right_inv (M.inner_subset_torusPart_target h2)⟩

/-- The parts of a split tuple. -/
theorem outerPoints_split {x : SymmetricProductSpace D.Surface D.d} {e : AngleTorus}
    (h : (x, M.torusPart e) ∈ M.split.source) (he : e ∈ M.torusPart.source) :
    M.outerPoints (M.split (x, M.torusPart e)) = x ∧
      M.torusPoint (M.split (x, M.torusPart e)) = e := by
  rw [outerPoints, torusPoint, M.split.left_inv h]
  exact ⟨rfl, M.torusPart.left_inv he⟩

/-- The parts of a tuple on circles over those of the diagram and a circle of the torus. -/
theorem parts_of_mem_tuples {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus}
    (hγ : ∀ i s, γ i s ∉ (N.coord.coord 0).source)
    (hδ : ∀ s, δ s ∉ (torusCoordinates.coord 0).source)
    {y : SymmetricProductSpace M.marking.Carrier (D.d + 1)} (hy : y ∈ M.tuples γ δ) :
    M.outerPoints y ∈ torus (range ∘ γ) ∧ M.torusPoint y ∈ range δ := by
  obtain ⟨-, x, hx, s, hs, rfl⟩ := M.exists_of_mem_tuples hγ hδ hy
  obtain ⟨h1, h2⟩ := M.outerPoints_split hs (M.newMap_source_subset (M.mem_newMap_source (hδ s)))
  exact ⟨h1.symm ▸ hx, s, h2.symm⟩

/-- The parts of a solution are smooth. -/
theorem contMDiffOn_parts {v : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1)}
    {T : Set (ℝ × ℝ)} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ v T)
    (hT : ∀ z ∈ T, v z ∈ M.split.target) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (fun z => M.outerPoints (v z)) T ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun z => M.torusPoint (v z)) T := by
  have h := (contMDiffOn_splitChart_symm M.outer M.isOpen_inner M.disjoint_outer_inner
    M.contMDiffOn_outer.1 M.contMDiffOn_outer.2).comp hv hT
  refine ⟨contMDiff_fst.comp_contMDiffOn h, M.contMDiffOn_torusPart.2.comp
    (contMDiff_snd.comp_contMDiffOn h) fun z hz => (M.split_symm_mem (hT z hz)).2.2.1⟩

/-- At the time `s` the path is the product of `L` with `i` at the split tuple `y`. -/
def IsProductAt (L : D.target.Path D.d) (s : ℝ)
    (y : SymmetricProductSpace M.marking.Carrier (D.d + 1)) : Prop :=
  ∀ (ξ : Fin D.d → ℂ) (τ : ℂ), (show Fin (D.d + 1) → ℂ from M.path s y
      (splitDeriv M.outer M.isOpen_inner M.disjoint_outer_inner (M.split.symm y) (ξ, τ))) =
    splitDeriv M.outer M.isOpen_inner M.disjoint_outer_inner (M.split.symm y)
      (L s (M.outerPoints y) ξ, Complex.I * τ)

/-- The path is a product at the split tuples, with `J` where the point inside is in `U`. -/
theorem exists_isProductAt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace M.marking.Carrier (D.d + 1)} (hy : y ∈ M.split.target) :
    (∃ L : D.target.Path D.d, A.IsPath L ∧ M.IsProductAt L s y) ∧
      (M.torusPoint y ∈ U ∩ (newMap M.small).source → M.IsProductAt J s y) := by
  obtain ⟨L, hL, hLJ, hprod⟩ := M.isShortNeck.split s hs _ (M.split.map_target hy)
  have hsp : appendPoint (SymmetricProductSpace.map (neckOuter N.coord M.marking.map.toHomeomorph
      (2 * √b)) (M.split.symm y).1, (M.split.symm y).2) = y := M.split.right_inv hy
  rw [hsp] at hprod
  refine ⟨⟨L, hL, hprod⟩, fun h => ?_⟩
  rwa [hLJ ⟨_, ⟨_, h.1, rfl⟩, (M.torusPart_apply h.2).symm.trans (M.split_symm_mem hy).2.2.2⟩]
    at hprod

variable {v : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1)} {O : Set (ℝ × ℝ)}

/-- **The two equations** of a solution in the split tuples. -/
theorem equation_of_isProductAt {T₀ T₁ : Set (SymmetricProductSpace M.marking.Carrier (D.d + 1))}
    (hv : IsStripSolution T₀ T₁ (fun z => M.path z.1) O v) {z : ℝ × ℝ}
    (hz : z ∈ O ∩ Ioo (0 : ℝ) 1 ×ˢ univ) (hzs : v z ∈ M.split.target) {L : D.target.Path D.d}
    (hL : M.IsProductAt L z.1 (v z)) :
    (show Fin D.d → ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (fun w => M.outerPoints (v w)) z (1, 0)) +
      (show Fin D.d → ℂ from L z.1 (M.outerPoints (v z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (fun w => M.outerPoints (v w)) z (0, 1))) = 0 ∧
    (show ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun w => (M.split.symm (v w)).2) z (1, 0)) +
      Complex.I * (show ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun w => (M.split.symm (v w)).2) z (0, 1)) = 0 :=
  split_equation_of_product M.outer M.isOpen_inner M.disjoint_outer_inner
    M.contMDiffOn_outer.1 M.contMDiffOn_outer.2 (hv.mdifferentiableAt hz) hzs
    (B := L z.1 (M.outerPoints (v z))) (A := M.path z.1 (v z)) hL (hv.equation z hz)

variable {δ₀ δ₁ : Circle → AngleTorus} (hδ₀ : ∀ s, δ₀ s ∉ (torusCoordinates.coord 0).source)
  (hδ₁ : ∀ s, δ₁ s ∉ (torusCoordinates.coord 0).source)
  (hv : IsStripSolution (M.tuples D.upper δ₁) (M.tuples D.lower δ₀) (fun z => M.path z.1) O v)
  (hO : ∀ z ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ M.split.target)

include hδ₀ hδ₁ hv hO

/-- **The point inside** is a solution in the torus. -/
theorem isStripSolution_torusPoint :
    IsStripSolution (range δ₁) (range δ₀) (fun _ => P) O fun z => M.torusPoint (v z) := by
  refine ⟨hv.isOpen, (M.contMDiffOn_parts hv.contMDiffOn hO).2, fun z hz => ?_,
    fun t ht => (M.parts_of_mem_tuples N.notMem_source.2.1 hδ₁ (hv.edge_zero t ht)).2,
    fun t ht => (M.parts_of_mem_tuples N.notMem_source.1 hδ₀ (hv.edge_one t ht)).2⟩
  have hzS : z ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ univ := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
  have hi := (mfderiv_eq_splitDeriv M.outer M.isOpen_inner M.disjoint_outer_inner
    M.contMDiffOn_outer.1 M.contMDiffOn_outer.2 (hv.mdifferentiableAt hz) (hO z hzS)).2.1
  have hp := (M.split_symm_mem (hO z hzS)).2.2.1
  obtain ⟨⟨L, -, hL⟩, -⟩ := M.exists_isProductAt hzS.2.1 (hO z hzS)
  exact equation_comp (v := fun w => (M.split.symm (v w)).2) (q := M.torusPart.symm) hi
    ((M.contMDiffOn_torusPart.2.contMDiffAt
      (M.torusPart.open_target.mem_nhds hp)).mdifferentiableAt (by simp))
    (M.mfderiv_torusPart_symm hp) (M.equation_of_isProductAt hv hz (hO z hzS) hL).2

/-- **The points outside** are a solution of the old diagram where the path is a product of `J`. -/
theorem isStripSolution_outerPoints
    (hJ : ∀ z ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), M.IsProductAt J z.1 (v z)) :
    IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (fun z => J z.1) O
      fun z => M.outerPoints (v z) := by
  refine ⟨hv.isOpen, (M.contMDiffOn_parts hv.contMDiffOn hO).1, fun z hz => ?_,
    fun t ht => (M.parts_of_mem_tuples N.notMem_source.2.1 hδ₁ (hv.edge_zero t ht)).1,
    fun t ht => (M.parts_of_mem_tuples N.notMem_source.1 hδ₀ (hv.edge_one t ht)).1⟩
  have hzS : z ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ univ := ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
  exact (M.equation_of_isProductAt hv hz (hO z hzS) (hJ z hzS)).1

end FurtherProofs.FloerNaturality.ShortNeck
