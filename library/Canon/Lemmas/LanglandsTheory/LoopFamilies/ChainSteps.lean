import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsTheory.LoopFamilies.ChainFamilies
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Chains

/-!
# Semismallness on families of chains at a constant point

At a constant point the discs of the cuts of a chain are those of power series and the disc with
all labels punctured that of Laurent series.  A family of chains with, at each rational point, a
first step in `Gr^a` whose loop takes a fixed `g₀` over `Gr^ν` back into `Gr^c`, and with distinct
classes of these loops at distinct points, has at most half the dimension `⟨2ρ, a + c - ν⟩`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main definitions

* `LanglandsTheory.LoopFamilies.cutCoordinates`, `LanglandsTheory.LoopFamilies.topCoordinates`.
* `LanglandsTheory.LoopFamilies.IsStepLoop`: the loops of the first step at a rational point.

## Main results

* `LanglandsTheory.LoopFamilies.exists_ringKrullDim_le_of_chains`: semismallness on chains.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

section Moves

variable [IsProper X.hom] {C C' : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom C C')
  {n m N : ChainNode C.operation} {n' m' N' : ChainNode C'.operation}

/-- **Moves of specialisations are loops**, read at nodes equal to the lifts. -/
theorem isLoopAt_pushMove_of_eq {hn : n ≤ N} {hm : m ≤ N} {hn' : n' ≤ N'} {hm' : m' ≤ N'}
    (e₀ : n'.lift f.operation = n) (e₁ : m'.lift f.operation = m) (e : N'.lift f.operation = N)
    {φ : (functionsFunctor.obj (m.disc C.points) : Type u) ≃ₐ[k] (C.algebra : Type u)⟦X⟧}
    {ψ : (functionsFunctor.obj (N.disc C.points) : Type u) →ₐ[k] (C.algebra : Type u)⸨X⸩}
    {A : CommAlgCat.{u} k} {z : C.algebra ⟶ A}
    {φ' : (functionsFunctor.obj (m'.disc C'.points) : Type u) →ₐ[k] (A : Type u)⟦X⟧}
    {ψ' : (functionsFunctor.obj (N'.disc C'.points) : Type u) →ₐ[k] (A : Type u)⸨X⸩}
    (d₀ : n.disc C.points ⟶ n'.disc C'.points) (hd₀ : d₀.map = f.map)
    (hφ : ∀ d₁ : m.disc C.points ⟶ m'.disc C'.points, d₁.map = f.map →
      φ'.comp (functionsFunctor.map d₁).hom = (PowerSeries.mapAlgHom z.hom).comp φ.toAlgHom)
    (hψ : ∀ d : N.disc C.points ⟶ N'.disc C'.points, d.map = f.map →
      ψ'.comp (functionsFunctor.map d).hom = (LaurentSeries.mapCoeffAlgHom z.hom).comp ψ)
    (hres : ψ'.comp (functionsFunctor.map (ChainNode.discHom C'.disjoint hm')).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k A).comp φ')
    {s : Disc C n ⟶ (C.torsor n).tot} (hs : s ≫ (C.torsor n).proj = 𝟙 _)
    {s' : Disc C' n' ⟶ (C'.torsor n').tot} {hs' : s' ≫ (C'.torsor n').proj = 𝟙 _}
    (hM : n ≤ n'.lift f.operation)
    (hss' : s' ≫ (f.torsor n').hom ≫ (C.restrict hM).hom = functionsTestHom X d₀ ≫ s)
    {t : Disc C' m' ⟶ (C'.torsor m').tot} {ht : t ≫ (C'.torsor m').proj = 𝟙 _}
    {b : Disc C' N' ⟶ hopfGroup k H} (hb : IsMove hn' hm' hs' ht b) :
    IsLoopAt φ (C.torsor m) (chainFrame hn hm ψ s hs) z (pointMap ψ' b) := by
  subst e₀ e₁ e
  rw [show (C.restrict hM).hom = 𝟙 _ from C.restrict_refl _, Category.comp_id] at hss'
  obtain rfl : s' = pushSection f hs := (f.torsor n').isPullback.hom_ext
    ((hss'.trans (congrArg (· ≫ s) (ChainPoint.functionsTestHom_congr hd₀))).trans
      (pushSection_torsor f hs).symm)
    (hs'.trans (pushSection_proj f hs).symm)
  exact isLoopAt_pushMove f hn hm (hφ _ rfl) (hψ _ rfl) hres hs hb

end Moves

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

section Coordinates

/-- The disc around all labels of a chain. -/
abbrev cutDisc (C : ChainPoint.{u, w} X (hopfGroup k H)) : PuncturedDiscData X :=
  ⟨C.algebra, ChainNode.pointsAt C.points Set.univ, ChainNode.pointsAt C.points ∅,
    fun _ hq => ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1.elim⟩

variable {C : ChainPoint.{u, w} X (hopfGroup k H)}
  (hC : ∀ i, C.points i = constantPoint x (C.algebra : Type u))
  [Nonempty (FactorisationOperation.Label C.operation)]

/-- The point of that disc when all labels are at `x`. -/
@[reducible] def cutUnique : Unique {p // p ∈ (cutDisc C).points} where
  default := ⟨C.points (Classical.arbitrary _), (ChainNode.mem_pointsAt _).2 ⟨_, trivial, rfl⟩⟩
  uniq := fun ⟨q, hq⟩ => Subtype.ext <| by
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact (hC j).trans (hC _).symm

omit [IsAlgClosed k] in
/-- No point of it is punctured. -/
theorem cutDisc_punctured (C : ChainPoint.{u, w} X (hopfGroup k H)) :
    (cutDisc C).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hq =>
    ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1

variable {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The coordinates on the disc of a cut: power series over the algebra. -/
def cutCoordinates (c : ChainNode C.operation) :
    (functionsFunctor.obj ((aroundAll c ∅).disc C.points) : Type u) ≃ₐ[k]
      (C.algebra : Type u)⟦X⟧ :=
  let := cutUnique hC
  functionsEquiv (D := cutDisc C) ht (hC _) (cutDisc_punctured C)

/-- The coordinates on the disc with all labels punctured: Laurent series over the algebra. -/
def topCoordinates (h : (FactorisationOperation.colour C.operation).isHecke = true) :
    (functionsFunctor.obj ((topNode h).disc C.points) : Type u) ≃ₐ[k]
      (C.algebra : Type u)⸨X⸩ :=
  let := cutUnique hC
  puncturedFunctionsEquiv (D := cutDisc C) ht (hC _) (cutDisc_punctured C)

variable {h : (FactorisationOperation.colour C.operation).isHecke = true}
  {c : ChainNode C.operation}

/-- The coordinates restrict to the inclusion of power series. -/
theorem topCoordinates_restrict :
    (topCoordinates hC ht h).toAlgHom.comp
        (functionsFunctor.map (ChainNode.discHom C.disjoint (le_topNode h c ∅))).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k C.algebra).comp (cutCoordinates hC ht c).toAlgHom :=
  let := cutUnique hC
  puncturedFunctionsEquiv_comp_puncture (D := cutDisc C) ht (hC _) (cutDisc_punctured C)

variable {C' : ChainPoint.{u, w} X (hopfGroup k H)}
  (hC' : ∀ i, C'.points i = constantPoint x (C'.algebra : Type u))
  [Nonempty (FactorisationOperation.Label C'.operation)]
  {h' : (FactorisationOperation.colour C'.operation).isHecke = true}
  {c' : ChainNode C'.operation}

/-- The coordinates at cuts are natural. -/
theorem cutCoordinates_comp (d : (aroundAll c ∅).disc C.points ⟶ (aroundAll c' ∅).disc C'.points) :
    (cutCoordinates hC' ht c').toAlgHom.comp (functionsFunctor.map d).hom =
      (PowerSeries.mapAlgHom d.map.hom).comp (cutCoordinates hC ht c).toAlgHom :=
  let := cutUnique hC
  let := cutUnique hC'
  functionsEquiv_comp (D := cutDisc C) (E := cutDisc C') ht (hC _) (cutDisc_punctured C) (hC' _)
    (cutDisc_punctured C') d

/-- The coordinates with all labels punctured are natural. -/
theorem topCoordinates_comp (d : (topNode h).disc C.points ⟶ (topNode h').disc C'.points)
    (d₁ : cutDisc C ⟶ cutDisc C') (e : d.map = d₁.map) :
    (topCoordinates hC' ht h').toAlgHom.comp (functionsFunctor.map d).hom =
      (LaurentSeries.mapCoeffAlgHom d.map.hom).comp (topCoordinates hC ht h).toAlgHom :=
  let := cutUnique hC
  let := cutUnique hC'
  (puncturedFunctionsEquiv_naturality (D := cutDisc C) (E := cutDisc C') ht (hC _)
    (cutDisc_punctured C) (hC' _) (cutDisc_punctured C') d₁ d e).trans (by rw [e]; rfl)

end Coordinates

variable {C : ChainPoint.{u, w} X (hopfGroup k H)}
  [Nonempty (FactorisationOperation.Label C.operation)]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  (h : (FactorisationOperation.colour C.operation).isHecke = true) (c₀ c₁ : ChainNode C.operation)
  (s : Disc C (aroundAll c₀ ∅) ⟶ (C.torsor (aroundAll c₀ ∅)).tot)

/-- A loop of the step from the section `s` to the cut `c₁` at a rational point: the move, in the
coordinates, on a chain over the field to which the family maps over the point. -/
def IsStepLoop (z : C.algebra ⟶ CommAlgCat.of k k) (y : LoopGroup k H k) : Prop :=
  ∃ (C' : ChainPoint.{u, w} X (hopfGroup k H)) (f : ChainPoint.Hom C C')
    (_ : Nonempty (FactorisationOperation.Label C'.operation))
    (hC' : ∀ i, C'.points i = constantPoint x (C'.algebra : Type u))
    (e : C'.algebra ≅ CommAlgCat.of k k)
    (h' : (FactorisationOperation.colour C'.operation).isHecke = true)
    (c₀' c₁' : ChainNode C'.operation)
    (e₀ : (aroundAll c₀' ∅).lift f.operation = aroundAll c₀ ∅)
    (d₀ : (aroundAll c₀ ∅).disc C.points ⟶ (aroundAll c₀' ∅).disc C'.points)
    (s' : Disc C' (aroundAll c₀' ∅) ⟶ (C'.torsor (aroundAll c₀' ∅)).tot)
    (hs' : s' ≫ (C'.torsor (aroundAll c₀' ∅)).proj = 𝟙 _)
    (t' : Disc C' (aroundAll c₁' ∅) ⟶ (C'.torsor (aroundAll c₁' ∅)).tot)
    (ht' : t' ≫ (C'.torsor (aroundAll c₁' ∅)).proj = 𝟙 _)
    (b : Disc C' (topNode h') ⟶ hopfGroup k H),
    (aroundAll c₁' ∅).lift f.operation = aroundAll c₁ ∅ ∧
      (topNode h').lift f.operation = topNode h ∧ f.map ≫ e.hom = z ∧ d₀.map = f.map ∧
      s' ≫ (f.torsor (aroundAll c₀' ∅)).hom ≫ (C.restrict e₀.ge).hom =
        functionsTestHom X d₀ ≫ s ∧
      IsMove (le_topNode h' c₀' ∅) (le_topNode h' c₁' ∅) hs' ht' b ∧
      y = pointMap ((groundLaurentSeries e).toAlgHom.comp
        (topCoordinates hC' ht h').toAlgHom) b

variable {ht h c₀ c₁ s}

/-- The loops of the step are loops of the family of the bundles at the cut. -/
theorem IsStepLoop.isLoopAt (hC : ∀ i, C.points i = constantPoint x (C.algebra : Type u))
    (hs : s ≫ (C.torsor (aroundAll c₀ ∅)).proj = 𝟙 _) {z : C.algebra ⟶ CommAlgCat.of k k}
    {y : LoopGroup k H k} (hy : IsStepLoop ht h c₀ c₁ s z y) :
    IsLoopAt (cutCoordinates hC ht c₁) (C.torsor (aroundAll c₁ ∅))
      (chainFrame (le_topNode h c₀ ∅) (le_topNode h c₁ ∅) (topCoordinates hC ht h).toAlgHom s hs)
      z y := by
  obtain ⟨C', f, _, hC', e, h', c₀', c₁', e₀, d₀, s', hs', t', ht', b, e₁, eN, rfl, hd₀, hss',
    hb, rfl⟩ := hy
  refine isLoopAt_pushMove_of_eq f e₀ e₁ eN
    (φ' := (groundPowerSeries e).toAlgHom.comp (cutCoordinates hC' ht c₁').toAlgHom) d₀ hd₀
    (fun d hd => ?_) (fun d hd => ?_) ?_ hs e₀.ge hss' hb
  · rw [AlgHom.comp_assoc, cutCoordinates_comp hC ht hC' d, ← AlgHom.comp_assoc, hd]
    congr 1
  · rw [AlgHom.comp_assoc, topCoordinates_comp hC ht hC' d d₀ (hd.trans hd₀.symm),
      ← AlgHom.comp_assoc, hd]
    exact congrArg (AlgHom.comp · _) (LaurentSeries.mapCoeffAlgHom_comp _ _).symm
  · rw [AlgHom.comp_assoc, topCoordinates_restrict, ← AlgHom.comp_assoc]
    exact congrArg (AlgHom.comp · _) (ofPowerSeriesAlgHom_mapAlgHom k e.hom)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (hG : IsReductive k H)
  [Algebra.FiniteType k C.algebra] [Nontrivial C.algebra]

include hG in
/-- **Semismallness on families of chains.** A family at the constant point `x` with a section at
the first cut whose first steps at the rational points have loops in `Gr^a` that take `g₀` back
into `Gr^c`, for `g₀` over `Gr^ν`, and of distinct classes at distinct points, has at most half the
dimension `⟨2ρ, a + c - ν⟩`. -/
theorem exists_ringKrullDim_le_of_chains
    (hC : ∀ i, C.points i = constantPoint x (C.algebra : Type u))
    (hs : s ≫ (C.torsor (aroundAll c₀ ∅)).proj = 𝟙 _) {a c ν : Λ →+ ℤ} (ha : P.IsDominant a)
    (hc : P.IsDominant c) (hν : P.IsDominant ν) {g₀ : LoopGroup k H k}
    (hg₀ : loopQuotientPoint k H (CommAlgCat.of k k) g₀ ∈ P.arcOrbit ν)
    (y : (C.algebra ⟶ CommAlgCat.of k k) → LoopGroup k H k)
    (hy : ∀ z, IsStepLoop ht h c₀ c₁ s z (y z) ∧
      loopQuotientPoint k H (CommAlgCat.of k k) (y z) ∈ P.arcOrbit a ∧
        loopQuotientPoint k H (CommAlgCat.of k k) ((y z)⁻¹ * g₀) ∈ P.arcOrbit c)
    (hinj : Function.Injective fun z => loopQuotientPoint k H (CommAlgCat.of k k) (y z)) :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (a + c - ν) P.twoRho ∧ ringKrullDim C.algebra ≤ d :=
  exists_ringKrullDim_le_of_exists_loop P hG ha hc hν hg₀
    (chainFrame_proj _ _ (topCoordinates_restrict hC ht) hs)
    (fun z => ⟨y z, (hy z).1.isLoopAt hC hs, (hy z).2⟩) fun z z' _ h₁ h₂ =>
    hinj ((((hy z).1.isLoopAt hC hs).loopQuotientPoint_eq h₁).trans
      (h₂.loopQuotientPoint_eq ((hy z').1.isLoopAt hC hs)))

end LanglandsTheory.LoopFamilies

end
