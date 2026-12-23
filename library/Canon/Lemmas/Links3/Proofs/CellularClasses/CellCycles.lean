import Canon.Lemmas.Links3.Proofs.CellularClasses.CellValues
import Canon.Lemmas.Links3.Proofs.CellularClasses.Coboundaries
import Canon.Lemmas.Links3.Proofs.CellularClasses.Filtration
import Canon.Lemmas.Links3.Proofs.CellularClasses.RelativeCycles
import Canon.Lemmas.Links3.Proofs.CellularClasses.Values
import Canon.Lemmas.Links3.Proofs.LinkHomology.SubfunctorRealizations

/-!
# Classes of a cell on its relative cycle

An official class of two consecutive stages of the realisation restricts to zero on a cell exactly
when its value on a relative cycle of the cell is zero.
-/

noncomputable section

open AlgebraicTopology Burnside Canon CategoryTheory Set
open Canon.LinkHomology.RealizationCohomology
open Published3.Links.SubfunctorRealizations (realizationHomeomorph)

namespace Published3.Links.CellularClasses

variable {n k m : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (R : Burnside.SpatialRefinement F k)

/-- The homeomorphism of the two realisations, as a map. -/
abbrev compare : C(R.toCubeRefinement.Realization, R.realization.space.right) :=
  ⟨realizationHomeomorph R, (realizationHomeomorph R).continuous⟩

variable {R} {v : Cube n} {hv : v.weight = m} {x : (F.obj ⟨v⟩).carrier}
  {g : singularChains R.toCubeRefinement.Realization (k + m)}

/-- The image of a relative cycle of a cell lies in the stage below and the cell. -/
theorem IsRelativeCycle.pushChain_mem
    (hg : IsRelativeCycle R.toCubeRefinement (cellIndex hv x) g) :
    pushChain (compare R) (k + m) g ∈ chainsWithin (R.skeleton m ∪ R.cell v x) (k + m) :=
  pushChain_mem_chainsWithin _
    (fun _ => realizationMap_mem_cell R (a := (cellIndex (k := k) hv x).1) hv) hg.mem

/-- A class that restricts to zero on a cell is zero on the relative cycles of the cell. -/
theorem valueOn_eq_zero_of_cellRestriction
    (hg : IsRelativeCycle R.toCubeRefinement (cellIndex hv x) g)
    (ω : relativeCocycles (ZMod 2) (R.skeleton (m + 1)) (ZMod 2) (Subtype.val ⁻¹' R.skeleton m)
      (k + m))
    (h : cellRestriction R hv x (Submodule.Quotient.mk ω) = 0) :
    valueOn (compare R) ω.1 g = 0 := by
  have hb : pushChain (compare R) (k + m - 1)
      ((singularChainComplex R.toCubeRefinement.Realization).d (k + m) (k + m - 1) g) ∈
        chainsWithin (R.skeleton m) (k + m - 1) :=
    pushChain_mem_chainsWithin _ (fun w hw => realizationMap_mem_skeleton R
      (a := (cellIndex (k := k) hv x).1) hv hw) hg.boundary_mem
  obtain ⟨θ, hθ, hθω⟩ := mem_relativeCoboundaries_iff.1 ((relativeCohomology.mk_eq_zero_iff _).1
    ((relativeCohomology.map_mk _ _ _ _ _ _).symm.trans h))
  rw [← valueOn_inclusion (R.skeleton_union_cell_subset hv x) ω.1 hg.pushChain_mem]
  refine (DFunLike.congr_fun (congrArg (valueOn (compare R)) hθω) g).symm.trans ?_
  rw [valueOn_coboundaryTo _ hg.pushChain_mem, valueOn_eq_zero hθ hb]

/-- **Classes of a cell.** A class of two stages restricts to zero on a cell exactly when its value
on a relative cycle of the cell is zero. -/
theorem valueOn_eq_zero_iff (hk : 0 < k)
    (hg : IsRelativeCycle R.toCubeRefinement (cellIndex hv x) g)
    (ω : relativeCocycles (ZMod 2) (R.skeleton (m + 1)) (ZMod 2) (Subtype.val ⁻¹' R.skeleton m)
      (k + m)) :
    valueOn (compare R) ω.1 g = 0 ↔
      cellRestriction R hv x (Submodule.Quotient.mk ω) = 0 := by
  refine ⟨fun h0 => by_contra fun h => ?_, valueOn_eq_zero_of_cellRestriction hg ω⟩
  obtain ⟨φ, hφ, hφd, hφg⟩ := hg.exists_functional
  have hs (m : ℕ) : realizationHomeomorph R ⁻¹' R.skeleton m ⊆
      skeleton R.toCubeRefinement (k + m) := fun w hw =>
    mem_skeleton_of_realizationMap_mem R hk hw
  obtain ⟨ω₀, hω₀⟩ := exists_relativeCocycle (realizationHomeomorph R) (S := R.skeleton m)
    (Z := R.skeleton (m + 1)) (fun c hc => hφ c (chainsWithin_mono (hs m) hc))
    fun c hc => hφd c (chainsWithin_mono (hs (m + 1)) hc)
  have h1 : valueOn (compare R) ω₀.1 g = 1 := (hω₀ g (chainsWithin_mono
    (R.skeleton_union_cell_subset hv x) hg.pushChain_mem)).trans hφg
  have h2 : cellRestriction R hv x (Submodule.Quotient.mk ω₀) ≠ 0 := fun h =>
    one_ne_zero (h1.symm.trans (valueOn_eq_zero_of_cellRestriction hg ω₀ h))
  have h3 := valueOn_eq_zero_of_cellRestriction hg (ω - ω₀)
    ((map_sub (cellRestriction R hv x) _ _).trans
      (sub_eq_zero.2 (cellRestriction_eq_of_ne_zero R hv x h h2)))
  have h4 : valueOn (compare R) ω.1 g - valueOn (compare R) ω₀.1 g = 0 :=
    (value_sub ω.1 ω₀.1 _).symm.trans h3
  rw [h0, h1] at h4
  exact absurd h4 (by decide)

end Published3.Links.CellularClasses
