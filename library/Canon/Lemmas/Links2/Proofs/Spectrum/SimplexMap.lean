/-
The map of spectra that a simplex of a level determines, in the proofs and officially.
-/
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Strictification
import Canon.Published2.FreeSpectrumMap

/-!
# Iterated suspensions of a simplex

Let `x` be a simplex of dimension `k` of the level `n` of a spectrum. The proofs suspend `x` again
and again: its suspensions in the level `q` are indexed by the simplices of dimension `k` of a
sphere of dimension `q - n`. Officially `x` determines a map of spectra out of the free spectrum on
`Δ[k]` at the level `n`. The free spectrum consists of the iterated suspensions of the simplices of
`Δ[k]`, and the official map takes those of `Δ[k]` itself to those of `x`.

## Main results

* `Published2.Links.Spectrum.iterateSimplex_eq`: the iterated suspensions of `x` are the values of
  the official map at those of `Δ[k]`.
* `Published2.Links.Spectrum.suspensions_comp_ofSimplex`: the same for all simplices of `Δ[k]`.
* `Published2.Links.Spectrum.epi_suspensions`: these are all simplices of the free spectrum.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace Published2.Links.Spectrum

open CobordismProgram CobordismProgram.CoherentSpectrumMap CobordismProgram.FreeSpectrum
open HigherCat (genericSimplex)
open Published2.FreeSpectrum (free evaluation adjunction)
open Published2.FreeSpectrumMap (ofSimplex)

variable {n k : ℕ} {E F : SSet.Spectrum.{u}}

variable (n k) in
/-- The free spectrum at the level `n` on the simplex `Δ[k]` with a disjoint base point. -/
abbrev simplexSpectrum : SSet.Spectrum.{u} :=
  (free n).obj ((disjointBasepoint SSet.{u}).obj Δ[k])

variable (n k) in
/-- The simplex `Δ[k]` in the level `n` of the free spectrum on it. -/
def topSimplex : Δ[k] ⟶ (simplexSpectrum.{u} n k).X n :=
  coprod.inl ≫ ((adjunction n).unit.app ((disjointBasepoint SSet.{u}).obj Δ[k])).right

/-- The map of spectra given by a simplex takes `Δ[k]` to it. -/
theorem topSimplex_comp_ofSimplex (x : E.X n _⦋k⦌) :
    topSimplex n k ≫ SSet.Spectrum.Hom.app (ofSimplex n x) n = SSet.yonedaEquiv.symm x := by
  have h := ((adjunction n).homEquiv_unit ((disjointBasepoint SSet.{u}).obj Δ[k]) E
    (ofSimplex n x)).symm.trans (Equiv.apply_symm_apply _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (fun f => coprod.inl ≫ f.right) h).trans
    (coprod.inl_desc _ _))

/-- Two maps of spectra that agree on `Δ[k]` are equal. -/
theorem simplexSpectrum_hom_ext {f g : simplexSpectrum n k ⟶ E}
    (h : topSimplex n k ≫ SSet.Spectrum.Hom.app f n = topSimplex n k ≫ SSet.Spectrum.Hom.app g n) :
    f = g := by
  refine ((adjunction n).homEquiv _ _).injective (((adjunction n).homEquiv_unit _ _ f).trans
    (Eq.trans ?_ ((adjunction n).homEquiv_unit _ _ g).symm))
  refine Under.UnderMorphism.ext (coprod.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))
  · exact (Under.w ((adjunction n).unit.app _ ≫ (evaluation n).map f)).trans
      (Under.w ((adjunction n).unit.app _ ≫ (evaluation n).map g)).symm

/-- Maps of spectra commute with the iterated suspensions. -/
theorem iterateMap_comp {L : SSet.{u}} (x : L ⟶ E.X n) (g : E ⟶ F) (q : ℕ) :
    iterateMap q x ≫ SSet.Spectrum.Hom.app g q = iterateMap q (x ≫ SSet.Spectrum.Hom.app g n) := by
  ext l ⟨⟨_ | w⟩, κ⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.Spectrum.Hom.base g q) l) PUnit.unit
  · exact hom_iterate E g (x.app l κ) q w.2 w.1

/-- The iterated suspensions of `Δ[k]` in the free spectrum on it. -/
def suspensions (n k q : ℕ) : level.{u} n q ⊗ Δ[k] ⟶ (simplexSpectrum.{u} n k).X q :=
  iterateMap q (topSimplex n k)

/-- The official map of spectra of a simplex `x` takes the iterated suspensions of the simplices of
`Δ[k]` to those of the corresponding simplices of the spectrum. -/
theorem suspensions_comp_ofSimplex (x : E.X n _⦋k⦌) (q : ℕ) :
    suspensions n k q ≫ SSet.Spectrum.Hom.app (ofSimplex n x) q =
      iterateMap q (SSet.yonedaEquiv.symm x) :=
  (iterateMap_comp _ _ q).trans (congrArg (iterateMap q) (topSimplex_comp_ofSimplex x))

/-- **Iterated suspensions.** The iterated suspensions of a simplex `x` in the sense of the proofs
are the values of the official map of spectra of `x` at the iterated suspensions of `Δ[k]`. -/
theorem iterateSimplex_eq (x : E.X n _⦋k⦌) (q : ℕ) (z : (level.{u} n q).obj (op ⦋k⦌)) :
    iterateSimplex E q x z = (SSet.Spectrum.Hom.app (ofSimplex n x) q).app (op ⦋k⦌)
      ((suspensions n k q).app (op ⦋k⦌) (z, genericSimplex (op ⦋k⦌))) :=
  (congrArg (iterateSimplex E q · z) (SSet.yonedaEquiv.apply_symm_apply x).symm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (suspensions_comp_ofSimplex x q) (op ⦋k⦌))
      ((z, genericSimplex _) : (level.{u} n q ⊗ Δ[k] : SSet.{u}).obj (op ⦋k⦌))).symm

/-- The base point is an iterated suspension. -/
private theorem base_mem (n k q : ℕ) (l : SimplexCategoryᵒᵖ) :
    baseAt (simplexSpectrum.{u} n k) q l ∈ (SSet.Subcomplex.range (suspensions n k q)).obj l :=
  ⟨((Quot.mk _ none : (level.{u} n q).obj l), (SSet.stdSimplex.objEquiv.symm
    (l.unop.const ⦋k⦌ 0) : (Δ[k] : SSet.{u}).obj l)), rfl⟩

/-- The suspension of an iterated suspension is one. -/
private theorem σ_mem {q : ℕ} {l : SimplexCategoryᵒᵖ} {a : ((simplexSpectrum.{u} n k).X q).obj l}
    (ha : a ∈ (SSet.Subcomplex.range (suspensions n k q)).obj l) (e : (Δ[1] : SSet.{u}).obj l) :
    ((simplexSpectrum.{u} n k).σ q).app l (a, e) ∈
      (SSet.Subcomplex.range (suspensions n k (q + 1))).obj l := by
  obtain ⟨⟨⟨_ | w⟩, κ⟩, rfl⟩ := ha
  · exact Set.mem_of_eq_of_mem (σ_base_apply (simplexSpectrum.{u} n k) q l e)
      (base_mem n k (q + 1) l)
  · exact ⟨(cell (w.2.trans q.le_succ) (w.1.snoc e), κ), iterate_snoc _ _ w.2 w.1 e⟩

/-- The iterated suspensions of `Δ[k]` as a spectrum. -/
def suspensionsSpectrum (n k : ℕ) : SSet.Spectrum.{u} where
  X q := SSet.Subcomplex.range (suspensions n k q)
  base q := Subfunctor.lift ((simplexSpectrum n k).base q) (by
    rintro l _ ⟨_, rfl⟩
    exact base_mem n k q l)
  σ q := Subfunctor.lift (((SSet.Subcomplex.range (suspensions n k q)).ι ▷ Δ[1]) ≫
    (simplexSpectrum n k).σ q) (by
      rintro l _ ⟨⟨a, e⟩, rfl⟩
      exact σ_mem a.2 e)
  σ_base q := by
    ext l ⟨_, e⟩
    exact Subtype.ext (σ_base_apply (simplexSpectrum.{u} n k) q l e)
  σ_boundary q := by
    ext l ⟨a, e⟩
    exact Subtype.ext (σ_boundary_apply (simplexSpectrum.{u} n k) q l a.1 e.2)

/-- The inclusion of the iterated suspensions of `Δ[k]`. -/
def suspensionsι (n k : ℕ) : suspensionsSpectrum.{u} n k ⟶ simplexSpectrum n k where
  app q := (SSet.Subcomplex.range (suspensions n k q)).ι
  base _ := rfl
  σ _ := rfl

/-- `Δ[k]` is among its iterated suspensions. -/
theorem range_topSimplex_le : SSet.Subcomplex.range (topSimplex.{u} n k) ≤
    SSet.Subcomplex.range (suspensions n k n) := by
  rintro l _ ⟨κ, rfl⟩
  exact ⟨(cell le_rfl (Cube.empty n l), κ), iterate_self _ _ _ _⟩

/-- Every simplex of the free spectrum on `Δ[k]` is an iterated suspension of a simplex of `Δ[k]`,
or the base point. -/
theorem epi_suspensions (n k q : ℕ) : Epi (suspensions.{u} n k q) := by
  let x : (suspensionsSpectrum n k).X n _⦋k⦌ :=
    SSet.yonedaEquiv (Subfunctor.lift (topSimplex n k) range_topSimplex_le)
  have h : ofSimplex n x ≫ suspensionsι n k = 𝟙 (simplexSpectrum.{u} n k) := by
    refine simplexSpectrum_hom_ext ((Category.assoc _ _ _).symm.trans ?_)
    refine Eq.trans (congrArg (· ≫ (SSet.Subcomplex.range (suspensions n k n)).ι)
      ((topSimplex_comp_ofSimplex x).trans (Equiv.symm_apply_apply _ _))) ?_
    exact (Category.comp_id _).symm
  refine (Subfunctor.epi_iff_range_eq_top _).2 (eq_top_iff.2 fun l a _ => ?_)
  have ha := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => SSet.Spectrum.Hom.app f q) h) l) a
  exact Set.mem_of_eq_of_mem (y := Subtype.val ((SSet.Spectrum.Hom.app (ofSimplex n x) q).app l a))
    ha.symm (Subtype.property _)

end Published2.Links.Spectrum
