import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.ScalarDiagram
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.StructureSheafScalars
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone

/-!
# An increasing union of open and closed parts of `Spec k`

Scalars `e n` with `e j * e i = e i` for `i < j`, for example an increasing sequence of
idempotents, give the union of the parts where some `e n` is one: a derived stack with affine
diagonal, on which the structure sheaf is the colimit of itself under the multiplications by the
`e n`.  If none of the parts is the whole union, the structure sheaf is not compact.

## Main results

* `DerivedGeometry.FurtherTheory.unionLocus e`, with `isDerivedStack_unionLocus` and
  `hasAffineDiagonal_unionLocus`.
* `DerivedGeometry.FurtherTheory.not_isCardinalCompact_structureSheaf_union`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.RelativeLocalization InfinityCat.MarkedPair DerivedGeometry.SimplicialModuleTuple
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k] (e : ℕ → k)

/-- That some `e n` is one persists along maps of algebras. -/
theorem exists_algebraMap_eq_one_of_hom ⦃R S : CommAlgCat.{u} k⦄ (g : R ⟶ S)
    (h : ∃ n, algebraMap k R (e n) = 1) : ∃ n, algebraMap k S (e n) = 1 :=
  h.imp fun n hn => ((g.hom.commutes (e n)).symm.trans (congrArg g.hom hn)).trans (map_one g.hom)

/-- The union of the parts of `Spec k` where some `e n` is one. -/
abbrev unionLocus : Prestack k :=
  algebraLocus (fun R => ∃ n, algebraMap k R (e n) = 1) (exists_algebraMap_eq_one_of_hom e)

/-- The union has affine diagonal. -/
theorem hasAffineDiagonal_unionLocus : HasAffineDiagonal (unionLocus e).proj :=
  hasAffineDiagonal_of_mono _

variable {e} (he : ∀ i j, i < j → e j * e i = e i)
include he

/-- Where `e n` is one, so are the later ones. -/
theorem algebraMap_eq_one_of_le {R : CommAlgCat.{u} k} {n i : ℕ} (hni : n ≤ i)
    (hn : algebraMap k R (e n) = 1) : algebraMap k R (e i) = 1 := by
  obtain rfl | h := hni.eq_or_lt
  · exact hn
  calc algebraMap k R (e i) = algebraMap k R (e i) * algebraMap k R (e n) := by rw [hn, mul_one]
    _ = 1 := by rw [← map_mul, he n i h, hn]

/-- The union is a derived stack. -/
theorem isDerivedStack_unionLocus : IsDerivedStack (unionLocus e).obj := by
  refine isDerivedStack_algebraLocus _ (fun n A B g hb h => ?_) fun R S g hg h => ?_
  · choose N hN using h
    refine ⟨Finset.univ.sup N, hb.1 (funext fun i => ?_)⟩
    dsimp only
    rw [AlgHom.commutes, map_one]
    exact algebraMap_eq_one_of_le he (Finset.le_sup (Finset.mem_univ i)) (hN i)
  · exact h.imp fun n hn =>
      hg.injective ((g.hom.commutes (e n)).trans (hn.trans (map_one g.hom).symm))

/-- At every simplicial point of the union the later `e i` act as the identity. -/
theorem exists_forall_fibreHoMap_eq_id (B : SimplicialObject (CommAlgCat.{u} k))
    (y : (Prestack.simplicialPointsOf (unionLocus e) : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.simplicialPointsOf.algebra (unionLocus e)).app _ y = nerveEquiv.symm B) :
    ∃ n, ∀ i, n ≤ i → fibreHoMap (fibreScalar PUnit.{u + 1} B (e i)) = 𝟙 _ := by
  obtain ⟨n, hn⟩ := algebraLocus_components B y hy
  refine ⟨n, fun i hi => ?_⟩
  have hQ := algebraMap_eq_one_of_le he hi hn
  obtain ⟨h, h₁, h₀⟩ : algebraMap k (B.obj (op ⦋0⦌)) (e i) - 1 ∈ homotopicToZero B :=
    Ideal.Quotient.eq.1 hQ
  refine (fibreHoMap_fibreScalar_eq_of_homotopic PUnit.{u + 1} (d := 1) (h + 1)
    (by rw [map_add, h₁, map_one, sub_add_cancel])
    (by rw [map_add, h₀, map_one, zero_add, map_one])).trans ?_
  have h1 : fibreScalar PUnit.{u + 1} B (1 : k) = 𝟙 _ :=
    Subtype.ext (congrArg (fun τ => NatTrans.app τ B) (scalarEnd_one _))
  rw [h1, fibreHoMap_id]

omit he in
/-- The value at a point of a map to the sheaves, in terms of the family of sections. -/
theorem comp_evalFibre_ι {Y : Prestack k} {L : SSet.{u + 1}}
    (m : L ⟶ (Prestack.QC Y : SSet.{u + 1}))
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) :
    m ≫ evalFibre y hy ≫ (fibre _ _).ι = lift (SSet.const y) (𝟙 _) ≫
      (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ m ≫
        MarkedPair.sectionFamily (simplicialModuleFamilyProj k)
          (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) :=
  (congrArg (m ≫ ·) (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((comp_lift_const_assoc y _ _).trans (congrArg (_ ≫ ·)
      ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
          (MonoidalClosed.uncurry_natural_left _ _))))))

omit he in
/-- Sheaves form a quasicategory. -/
theorem quasicategory_qc (Y : Prestack k) : Quasicategory (Prestack.QC Y : SSet.{u + 1}) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have := quasicategory_of_iso (asIso (nerveBase k))
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hc : InnerFibration (Prestack.qcProj Y) :=
    (Prestack.isSymmetricMonoidal_qcProj hq Y).isCoCartesianFibration.1
  exact quasicategory_fibre (Prestack.qcProj Y) (NFin.pt.{u + 1} 1)

omit he in
/-- An edge over an algebra acting as the identity on its homotopy category is invertible. -/
theorem isInvertibleEdge_unit_scalarEnd (B : SimplicialObject (CommAlgCat.{u} k)) (c : k)
    (hc : fibreHoMap (fibreScalar PUnit.{u + 1} B c) = 𝟙 _) :
    (simplicialModuleFamily k).IsInvertibleEdge
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((scalarEnd (fun _ : Fin 1 => PUnit.{u + 1}) c).app B))) := by
  have := quasicategory_fibreVertex B
  let E := (nerve.edgeMk (fibreScalar PUnit.{u + 1} B c)).map (fibreUnit B)
  have hiso : IsIso (HomotopyCategory.homMk E.toTruncated) :=
    (congrArg IsIso (Truncated.mapHomotopyCategory_homMk _ _)).mp
      ((congrArg IsIso hc).mpr inferInstance)
  obtain ⟨I⟩ := (isInvertibleEdge_iff_isIso_homMk E).2 hiso
  exact ⟨(I.map (fibre _ _).ι).ofEq
    (congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (F := Functor.Fiber.fiberInclusion) (fibreScalar PUnit.{u + 1} B c)))⟩

/-- The structure sheaf of the union is the colimit of itself under the `e n`. -/
theorem isColimitCocone_scalarCocone
    {h : nerve Steps.{u} ⊗ Δ[1] ⟶ (Prestack.QC (unionLocus e) : SSet.{u + 1})}
    {x : (Prestack.QC (unionLocus e) : SSet.{u + 1}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hval : ∀ (y : (Prestack.simplicialPointsOf (unionLocus e) : SSet.{u + 1}) _⦋0⦌)
        (B : SimplicialObject (CommAlgCat.{u} k)),
        (Prestack.simplicialPointsOf.algebra (unionLocus e)).app _ y = nerveEquiv.symm B →
        ∀ i : Steps.{u},
          SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm i)) (𝟙 Δ[1]) ≫
              lift (SSet.const y) (𝟙 _) ≫
                (Prestack.simplicialPointsOf (unionLocus e) : SSet.{u + 1}) ◁ h ≫
                MarkedPair.sectionFamily (simplicialModuleFamilyProj k)
                  (Prestack.simplicialPointsOf.algebra (unionLocus e) ▷ NFin.{u + 1})
                  (NFin.pt.{u + 1} 1)) =
            (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
              (ComposableArrows.mk₁
                ((scalarEnd (fun _ : Fin 1 => PUnit.{u + 1}) (e i.down)).app B))) :
    IsColimitCocone h x := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have := quasicategory_of_iso (asIso (nerveBase k))
  refine isColimitCocone_sectionsAt_of_invertible_tail hq.1
    (Prestack.simplicialPointsOf.algebra (unionLocus e) ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) hx
    fun y => ?_
  obtain ⟨B, hy⟩ : ∃ B,
      (Prestack.simplicialPointsOf.algebra (unionLocus e)).app _ y = nerveEquiv.symm B :=
    ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  obtain ⟨n, hn⟩ := exists_forall_fibreHoMap_eq_id he B y hy
  exact ⟨⟨n⟩, fun i hi => (congrArg (SSet.IsInvertibleEdge _) (hval y B hy i)).mpr
    (isInvertibleEdge_unit_scalarEnd B (e i.down) (hn i.down hi))⟩

omit he in
/-- The structure sheaf is no retract of itself under a scalar that vanishes at a nonzero point. -/
theorem homMk_comp_homMk_ne_id {Y : Prestack k} {R : CommAlgCat.{u} k} [Nontrivial R]
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y =
      nerveEquiv.symm ((constAlgebras k).obj R))
    {c : k} (hc : algebraMap k R c = 0) {a : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌}
    (ha : a = freeSheaf PUnit.{u + 1} Y) (g : Edge (freeSheaf PUnit.{u + 1} Y) a)
    (ℓ : Edge a (freeSheaf PUnit.{u + 1} Y))
    (hℓ : ((evalFibre y hy).app _ ℓ.edge).1 =
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((scalarEnd (fun _ : Fin 1 => PUnit.{u + 1}) c).app
          ((constAlgebras k).obj R)))) :
    HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk ℓ.toTruncated ≠
      HomotopyCategory.homMk (Edge.id (freeSheaf PUnit.{u + 1} Y)).toTruncated := by
  subst ha
  intro hgl
  have hgl' := congrArg (evalHo Y y hy).map hgl
  rw [Functor.map_comp, evalHo_map_homMk_eq Y ℓ y hy hℓ] at hgl'
  have hzero : valueScalar Y y hy c = valueScalar Y y hy 0 :=
    congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
      (fibreHoMap_fibreScalar_eq_of_homotopic PUnit.{u + 1} (0 : R)
        (by rw [map_zero]; exact hc.symm) (by rw [map_zero, map_zero]))
  have hid : HomotopyCategory.homMk (Edge.id (freeSheaf PUnit.{u + 1} Y)).toTruncated = 𝟙 _ :=
    HomotopyCategory.homMk_id _
  rw [hzero, hid, CategoryTheory.Functor.map_id] at hgl'
  have hone : valueScalar Y y hy 1 = 𝟙 _ := by
    have h1 : fibreScalar PUnit.{u + 1} ((constAlgebras k).obj R) (1 : k) = 𝟙 _ :=
      Subtype.ext (congrArg (fun τ => NatTrans.app τ _) (scalarEnd_one _))
    simp [valueScalar, h1, fibreHoMap_id]
  have h01 : valueScalar Y y hy 1 = valueScalar Y y hy 0 := by
    rw [hone]
    conv_rhs => rw [← Category.id_comp (valueScalar Y y hy 0), ← hgl', Category.assoc,
      valueScalar_comp, mul_zero, hgl']
  exact one_ne_zero (α := R) ((map_one (algebraMap k R)).symm.trans
    (algebraMap_eq_zero_of_fibreHoMap_fibreScalar_eq ((cancel_mono _).1 ((cancel_epi _).1 h01))))

omit he in
/-- The value at a point of an edge in the image of a map to the sheaves. -/
theorem evalFibre_app_comp_val {Y : Prestack k} {L : SSet.{u + 1}} (b : Δ[1] ⟶ L)
    (m : L ⟶ (Prestack.QC Y : SSet.{u + 1}))
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) :
    ((evalFibre y hy).app _ (SSet.yonedaEquiv (b ≫ m))).1 =
      SSet.yonedaEquiv (b ≫ lift (SSet.const y) (𝟙 _) ≫
        (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ m ≫
          MarkedPair.sectionFamily (simplicialModuleFamilyProj k)
            (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) :=
  (SSet.yonedaEquiv_comp (b ≫ m) (evalFibre y hy ≫ (fibre _ _).ι)).symm.trans
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (b ≫ ·) (comp_evalFibre_ι m y hy))))

omit he in
/-- The natural numbers are a filtered shape of diagrams. -/
theorem isCardinalFiltered_nerve_steps : SSet.IsCardinalFiltered.{u} ℵ₀ (nerve Steps.{u}) :=
  (isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS =>
    have := (hasCardinalLT_aleph0_iff S).1 hS
    S.toFinite.bddAbove

omit he in
/-- The natural numbers are a small shape of diagrams. -/
theorem small_nerve_steps (d : SimplexCategoryᵒᵖ) : Small.{u} ((nerve Steps.{u}).obj d) :=
  small_of_injective (f := fun F : (nerve Steps.{u}).obj d => fun a => (F.obj a).down)
    fun _ _ h => CategoryTheory.Functor.ext (fun a => ULift.ext _ _ (congrFun h a))
      fun _ _ _ => Subsingleton.elim _ _

/-- **The structure sheaf of the union is not compact** when no part is the whole of it: each
`e i` vanishes in some nonzero algebra in which a later one is one. -/
theorem not_isCardinalCompact_structureSheaf_union
    (hsep : ∀ i, ∃ R : CommAlgCat.{u} k, Nontrivial R ∧ algebraMap k R (e i) = 0 ∧
      ∃ N, algebraMap k R (e N) = 1) :
    ¬ SSet.IsCardinalCompact.{u} ℵ₀ (freeSheaf PUnit.{u + 1} (unionLocus e)) := by
  intro hO
  have := quasicategory_qc (unionLocus e)
  obtain ⟨h, hapex, hbase, hval⟩ := exists_scalarCocone e he (unionLocus e)
  have hcol := isColimitCocone_scalarCocone he hapex hval
  obtain ⟨a, g, ℓ, hℓ, hgl⟩ := InfinityCat.IsColimitCocone.exists_factor_of_isCardinalCompact
    hO small_nerve_steps isCardinalFiltered_nerve_steps ⟨nerveEquiv.symm ⟨0⟩⟩ hcol (Edge.id _)
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨R, hR, hi, hN⟩ := hsep i.down
  obtain ⟨y, hy⟩ :=
    exists_simplicialPoint_algebraLocus (hP := exists_algebraMap_eq_one_of_hom e) hN
  refine homMk_comp_homMk_ne_id y hy hi (hbase i) g ℓ ?_ hgl
  rw [hℓ, ← hval y _ hy i]
  exact evalFibre_app_comp_val _ h y hy

end DerivedGeometry.FurtherTheory

end
