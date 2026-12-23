import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.CellsComparison
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.DiscExtend

/-!
# The maps out of the dilatation

For the dilatation of a cell extension `E` of `R` along `A ⟶ A[e]` and a map `x : A ⟶ X`, the
maps out of it over `x` are, up to weak equivalence, the maps out of `E` into `X[x, e]` with the
prescribed composite to `X[e]`.

## Main definitions and results

* `LanglandsSpectral.Dilatation.extension`: the dilatation, a cell extension of `A`.
* `LanglandsSpectral.Dilatation.exists_extensionMap`: its map to the disc.
* `LanglandsSpectral.Dilatation.isWeakEquivalence_comparison`: the comparison.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory HomotopicalAlgebra
  DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat CoherentNerve InfinityCat
  InfinityCat.KanExtensions
open SSet.modelCategoryQuillen
open LanglandsSpectral.SliceNerve

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R A X : (semifreeAlgebras k).Obj}
  {E : CellExtension R.1} {g : zeroCycles A.1} {ι : R.1 ⟶ A.1}
  {β : E.total ⟶ (oneCell g.2.1 g.2.2).total}
  (hβ : E.incl ≫ β = (ι ≫ discIncl g) ≫ toKoszul g)

/-- The cells over the disc. -/
abbrev discCells : CellExtension (disc g) :=
  cells (isSplitQuotient_toKoszul g) E hβ

/-- The cells over the disc, as a semifree algebra. -/
abbrev discCellsObj : (semifreeAlgebras k).Obj :=
  semifreeTotal (B := discObj A g) (discCells hβ)

/-- The dilatation, a cell extension of `A`. -/
abbrev extension : CellExtension A.1 :=
  (discCells hβ).push (collapse g)

/-- **The dilatation maps to its disc**, over the cells and over `A`. -/
theorem exists_extensionMap :
    ∃ ψ : (discCells hβ).total ⟶ disc (zeroCyclesMap (extension hβ).incl g),
      (discCells hβ).incl ≫ ψ = discMap (extension hβ).incl rfl ∧
        ψ ≫ collapse _ = (discCells hβ).pushHom (collapse g) := by
  let gb := zeroCyclesMap (extension hβ).incl g
  obtain ⟨G, hG₁, hG₂⟩ := CellExtension.exists_lift (discCells hβ) (discMap (extension hβ).incl rfl)
    (eq_zero_of_isSemifree_of_neg (isSemifree_disc A.2 g)) (J := PUnit.{1})
    (fun _ => collapse gb) (fun _ => (discCells hβ).pushHom (collapse g))
    (fun _ => ((discCells hβ).incl_pushHom (collapse g)).trans (discMap_collapse _).symm)
    (fun i => ⟨(discIncl gb).hom.toAlgHom
        (((discCells hβ).pushHom (collapse g)).hom.toAlgHom ((discCells hβ).gen i)),
      (discIncl gb).hom.map_mem
        (((discCells hβ).pushHom (collapse g)).hom.map_mem ((discCells hβ).gen_mem i)),
      fun _ => congrArg
        (fun F : (extension hβ).total ⟶ (extension hβ).total => F.hom.toAlgHom
          (((discCells hβ).pushHom (collapse g)).hom.toAlgHom ((discCells hβ).gen i)))
        (discIncl_collapse gb)⟩)
    fun m b hb hb₀ hdb => by
      obtain ⟨z, hz, hdz⟩ := collapse_exists_primitive gb b (hb₀ PUnit.unit) hdb
      refine ⟨(DirectSum.decompose (disc gb).obj.deg z m).1,
        (DirectSum.decompose (disc gb).obj.deg z m).2, fun _ => ?_, ?_⟩
      · rw [CommDGAlgCat.map_decompose, hz, DirectSum.decompose_zero]
        rfl
      · rw [CommDGAlgCat.d_decompose, hdz, DirectSum.decompose_of_mem_same _ hb]
  exact ⟨G, hG₁, hG₂ PUnit.unit⟩

variable (x : A.1 ⟶ X.1) {gX : zeroCycles X.1} (hx : zeroCyclesMap x g = gX)
  {ψ : (discCells hβ).total ⟶ disc (zeroCyclesMap (extension hβ).incl g)}
  (hψ₁ : (discCells hβ).incl ≫ ψ = discMap (extension hβ).incl rfl)

/-- The maps out of the dilatation over `x`, as maps out of the cells. -/
def toDiscCells :
    homFibre (homOfMap (X := A) (Y := semifreeTotal (extension hβ)) (extension hβ).incl)
        (homOfMap x) ⟶
      homFibre (homOfMap (X := discObj A g) (Y := discCellsObj hβ) (discCells hβ).incl)
        (homOfMap (X := discObj A g) (Y := discObj X gX) (discMap x hx)) :=
  pullback.lift (discExtend x hx (extension hβ) ≫
      preHom (homOfMap (X := discCellsObj hβ) (Y := extensionDisc g (extension hβ)) ψ) _)
    (pullback.snd _ _) (by
      rw [Category.assoc, ← preHom_comp, homOfMap_comp_eq hψ₁, discExtend_discMap,
        SSet.comp_const])

theorem toDiscCells_fst :
    toDiscCells hβ x hx hψ₁ ≫ pullback.fst _ _ = discExtend x hx (extension hβ) ≫
      preHom (homOfMap (X := discCellsObj hβ) (Y := extensionDisc g (extension hβ)) ψ) _ :=
  pullback.lift_fst _ _ _

/-- **They are all of them up to homotopy.** -/
theorem isWeakEquivalence_toDiscCells
    (hψ₁ : (discCells hβ).incl ≫ ψ = discMap (extension hβ).incl rfl)
    (hψ₂ : ψ ≫ collapse _ = (discCells hβ).pushHom (collapse g)) :
    HigherCat.IsWeakEquivalence (toDiscCells hβ x hx hψ₁) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  let a := homOfMap (X := A) (Y := semifreeTotal (extension hβ)) (extension hβ).incl
  let c₀ := homOfMap (X := discObj A g) (Y := A) (collapse g)
  have := fibration_preHom (A := discObj A g) (discCells hβ) (discObj X gX)
  have := fibration_preHom (A := discObj A g) (discCells hβ) X
  let c := homFibrePost (u := homOfMap (X := discObj A g) (Y := discObj X gX) (discMap x hx))
    (homOfMap (X := discObj A g) (Y := discCellsObj hβ) (discCells hβ).incl)
    (homOfMap (X := discObj X gX) (Y := X) (collapse gX)) (u' := c₀ ≫ homOfMap x)
    ((homOfMap_comp_eq (discMap_collapse hx)).trans (homOfMap_comp _ _))
  have hc : HigherCat.IsWeakEquivalence c := isWeakEquivalence_homFibrePost _ _ _
    (isWeakEquivalence_postHom_collapse _ _ _) (isWeakEquivalence_postHom_collapse _ _ _)
  refine HigherCat.IsWeakEquivalence.of_comp_right hc ?_
  have sq := (IsPullback.of_hasPullback (preHom a X)
    (SSet.const (mapVertex (homOfMap x)) : (Δ[0] : SSet.{u + 1}) ⟶ _)).paste_horiz
      (isPullback_preHom (A := discObj A g) (B := discCellsObj hβ) (C := A)
        (P := semifreeTotal (extension hβ))
        (isPullback_mapsPrecomp_of_isPushout
          ((discCells hβ).isPushout_pushHom (collapse g)) X.1))
  rw [const_preHom] at sq
  have e : toDiscCells hβ x hx hψ₁ ≫ c = sq.isoPullback.hom := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, homFibrePost_fst, ← Category.assoc, toDiscCells_fst, Category.assoc,
      ← postHom_preHom, ← Category.assoc (discExtend x hx (extension hβ)), discExtend_collapse,
      Category.assoc, ← preHom_comp, homOfMap_comp_eq hψ₂]
    exact sq.isoPullback_hom_fst.symm
  rw [e]
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- **The comparison.**  The maps out of the dilatation over `x` are the maps out of `E` to the
disc of `X` over the given maps to its Koszul algebra. -/
theorem isWeakEquivalence_comparison
    (hψ₁ : (discCells hβ).incl ≫ ψ = discMap (extension hβ).incl rfl)
    (hψ₂ : ψ ≫ collapse _ = (discCells hβ).pushHom (collapse g))
    {vX : R.1 ⟶ disc gX} (hv : ι ≫ x ≫ discIncl gX = vX) {u' : R ⟶ koszulCellObj X gX}
    (hu' : homOfMap (X := R) (Y := discObj X gX) vX ≫
      homOfMap (X := discObj X gX) (Y := koszulCellObj X gX) (toKoszul gX) = u')
    (ν : homFibre (homOfMap (X := A) (Y := semifreeTotal (extension hβ)) (extension hβ).incl)
        (homOfMap x) ⟶
      homFibre (homOfMap (X := R) (Y := semifreeTotal E) E.incl)
        (homOfMap (X := R) (Y := discObj X gX) vX))
    (hν : ν ≫ pullback.fst _ _ = discExtend x hx (extension hβ) ≫
      preHom (homOfMap (X := semifreeTotal E) (Y := extensionDisc g (extension hβ))
        (fromCells (isSplitQuotient_toKoszul g) E hβ ≫ ψ)) (discObj X gX))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ homFibre (homOfMap (X := R) (Y := semifreeTotal E) E.incl) u')
    (hb : b ≫ pullback.fst _ _ = SSet.const (mapVertex (homOfMap (X := semifreeTotal E)
      (Y := koszulCellObj X gX)
      (β ≫ oneCellMap x g.2.1 g.2.2 gX.2.1 gX.2.2 (congrArg Subtype.val hx :))))) :
    ∃ w : ν ≫ homFibrePost _
        (homOfMap (X := discObj X gX) (Y := koszulCellObj X gX) (toKoszul gX)) hu' =
          SSet.stdSimplex.isTerminalObj₀.from _ ≫ b,
      HigherCat.IsWeakEquivalence
        (pullback.lift ν (SSet.stdSimplex.isTerminalObj₀.from _) w) := by
  let fc := homOfMap (X := semifreeTotal E) (Y := discCellsObj hβ)
    (fromCells (isSplitQuotient_toKoszul g) E hβ)
  have hv' : (ι ≫ discIncl g) ≫ discMap x hx = vX := by
    rw [Category.assoc, discIncl_discMap, hv]
  let p : homFibre (homOfMap (X := discObj A g) (Y := discCellsObj hβ) (discCells hβ).incl)
        (homOfMap (X := discObj A g) (Y := discObj X gX) (discMap x hx)) ⟶
      homFibre (homOfMap (X := R) (Y := semifreeTotal E) E.incl)
        (homOfMap (X := R) (Y := discObj X gX) vX) :=
    pullback.lift (pullback.fst _ _ ≫ preHom fc _) (pullback.snd _ _) (by
      rw [Category.assoc, ← preHom_comp,
        (homOfMap_comp_eq (incl_fromCells (isSplitQuotient_toKoszul g) E hβ)).trans
          (homOfMap_comp (Y := discObj A g) _ _),
        preHom_comp, pullback.condition_assoc, const_preHom, homOfMap_comp_eq hv'])
  obtain ⟨e, he⟩ := isIso_cellsComparison (R := R) (B := discObj A g) (S := discObj X gX)
    (S' := koszulCellObj X gX) (isSplitQuotient_toKoszul gX) (discMap_discVar hx)
    (discMap_toKoszul hx) hv' hu' p (pullback.lift_fst _ _ _) b hb
  have hνp : ν = toDiscCells hβ x hx hψ₁ ≫ p := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hν, Category.assoc, pullback.lift_fst, ← Category.assoc (toDiscCells hβ x hx hψ₁),
      toDiscCells_fst, Category.assoc, ← preHom_comp, homOfMap_comp_eq (X := semifreeTotal E)
        (Y := discCellsObj hβ) (Z := extensionDisc g (extension hβ))
        (rfl : fromCells (isSplitQuotient_toKoszul g) E hβ ≫ ψ = _)]
  have w : ν ≫ homFibrePost _
      (homOfMap (X := discObj X gX) (Y := koszulCellObj X gX) (toKoszul gX)) hu' =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ b := by
    rw [hνp, Category.assoc, e, ← Category.assoc]
    exact congrArg (· ≫ b) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨w, ?_⟩
  rw [show pullback.lift ν (SSet.stdSimplex.isTerminalObj₀.from _) w =
      toDiscCells hβ x hx hψ₁ ≫ pullback.lift p (SSet.stdSimplex.isTerminalObj₀.from _) e from
    pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hνp])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)]
  exact (isWeakEquivalence_toDiscCells hβ x hx hψ₁ hψ₂).comp
    (HigherCat.isWeakEquivalence_of_isIso _)

end LanglandsSpectral.Dilatation
