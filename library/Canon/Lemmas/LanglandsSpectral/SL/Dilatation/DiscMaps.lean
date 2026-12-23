import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Disc

/-!
# Functoriality of the acyclic change in front of a Koszul cell

A map carrying `g` to `g'` extends to `A[x, e] ⟶ A'[x, e]`, compatibly with the quotient by `x` and
with the collapse, and its square with the inclusions gives a pullback of mapping spaces.  An odd
cell on `g` is a split quotient of `A[x, e]`.

## Main definitions and results

* `LanglandsSpectral.Dilatation.discMap`, `isPullback_mapsPrecomp_discMap`.
* `LanglandsSpectral.Dilatation.oneCellIso`: an odd cell is the free one.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k] [Algebra ℚ k]

attribute [local instance] CellExtension.order

/-- Maps out of two sets of cells on corresponding cycles form a pullback. -/
theorem isPullback_mapsPrecomp_liftCycles {A A' : CommDGAlgCat.{u} k} {ι : Type u} (n : ι → ℕ)
    (z : ι → A.obj.carrier) (hz : ∀ i, z i ∈ A.obj.deg ((n i : ℤ) - 1))
    (hdz : ∀ i, A.obj.d (z i) = 0) (φ : A ⟶ A') (z' : ι → A'.obj.carrier)
    (hz' : ∀ i, z' i ∈ A'.obj.deg ((n i : ℤ) - 1)) (hdz' : ∀ i, A'.obj.d (z' i) = 0)
    (h : ∀ i, φ.hom.toAlgHom (z i) = z' i) {χ : _ ⟶ _}
    (hχ : (CellExtension.ofCycles A n z hz hdz).incl ≫ χ =
      φ ≫ (CellExtension.ofCycles A' n z' hz' hdz').incl)
    (hχg : ∀ i, χ.hom.toAlgHom ((CellExtension.ofCycles A n z hz hdz).gen i) =
      (CellExtension.ofCycles A' n z' hz' hdz').gen i) (S : CommDGAlgCat.{u} k) :
    IsPullback (mapsPrecomp S χ)
      (mapsPrecomp S (CellExtension.ofCycles A' n z' hz' hdz').incl)
      (mapsPrecomp S (CellExtension.ofCycles A n z hz hdz).incl) (mapsPrecomp S φ) := by
  obtain rfl : z' = fun i => φ.hom.toAlgHom (z i) := funext fun i => (h i).symm
  obtain rfl : χ = CellExtension.pushCells n z hz hdz φ :=
    CellExtension.hom_ext (hχ.trans (CellExtension.incl_pushCells n z hz hdz φ).symm)
      fun i => (hχg i).trans (CellExtension.pushCells_gen n z hz hdz φ i).symm
  exact isPullback_mapsPrecomp_pushCells n z hz hdz φ S

variable {A A' A'' : CommDGAlgCat.{u} k} (φ : A ⟶ A')

/-- The map of polynomial algebras over `φ`. -/
def variableMap : (variableCell A).total ⟶ (variableCell A').total :=
  variableLift (φ ≫ (variableCell A').incl) (variableX A')

theorem incl_variableMap :
    (variableCell A).incl ≫ variableMap φ = φ ≫ (variableCell A').incl :=
  incl_variableLift _ _

theorem variableMap_X : (variableMap φ).hom.toAlgHom (variableX A).1 = (variableX A').1 :=
  variableLift_X _ _

variable {φ} {g : zeroCycles A} {g' : zeroCycles A'} {g'' : zeroCycles A''}

theorem variableMap_shifted (h : zeroCyclesMap φ g = g') :
    (variableMap φ).hom.toAlgHom (shifted g).1 = (shifted g').1 := by
  subst h
  show (variableMap φ).hom.toAlgHom ((variableX A).1 + (variableCell A).incl.hom.toAlgHom g.1) =
    (variableX A').1 + (variableCell A').incl.hom.toAlgHom (φ.hom.toAlgHom g.1)
  rw [map_add, variableMap_X]
  exact congrArg ((variableX A').1 + ·)
    (congrArg (fun F : A ⟶ (variableCell A').total => F.hom.toAlgHom g.1) (incl_variableMap φ))

variable (φ) in
/-- The map `A[x, e] ⟶ A'[x, e]` over a map carrying `g` to `g'`. -/
def discMap (h : zeroCyclesMap φ g = g') : disc g ⟶ disc g' :=
  oneCellMap (variableMap φ) (shifted g).2.1 (shifted g).2.2 (shifted g').2.1 (shifted g').2.2
    (variableMap_shifted h)

variable (h : zeroCyclesMap φ g = g')

theorem discIncl_discMap : discIncl g ≫ discMap φ h = φ ≫ discIncl g' := by
  rw [Category.assoc, discMap, incl_oneCellMap, ← Category.assoc, incl_variableMap, Category.assoc]

theorem discMap_discVar : (discMap φ h).hom.toAlgHom (discVar g).1 = (discVar g').1 :=
  (congrArg (fun F : (variableCell A).total ⟶ disc g' => F.hom.toAlgHom (variableX A).1)
    (incl_oneCellMap (variableMap φ) _ _ _ _ (variableMap_shifted h))).trans
    (congrArg (discCell g').incl.hom.toAlgHom (variableMap_X φ))

/-- Maps out of `A[x, e]` are determined on `A`, `x` and `e`. -/
theorem disc_ext {S : CommDGAlgCat.{u} k} {F F' : disc g ⟶ S}
    (h₁ : discIncl g ≫ F = discIncl g ≫ F')
    (h₂ : F.hom.toAlgHom (discVar g).1 = F'.hom.toAlgHom (discVar g).1)
    (h₃ : F.hom.toAlgHom (oneCellGen (shifted g).2.1 (shifted g).2.2) =
      F'.hom.toAlgHom (oneCellGen (shifted g).2.1 (shifted g).2.2)) : F = F' :=
  CellExtension.hom_ext (E := discCell g)
    (variableLift_ext (by simpa only [Category.assoc] using h₁) h₂) fun _ => h₃

theorem discMap_gen :
    (discMap φ h).hom.toAlgHom (oneCellGen (shifted g).2.1 (shifted g).2.2) =
      oneCellGen (shifted g').2.1 (shifted g').2.2 :=
  oneCellMap_gen _ _ _ _ _ _

theorem collapse_discVar : (collapse g).hom.toAlgHom (discVar g).1 = -g.1 :=
  (congrArg (fun F : (variableCell A).total ⟶ A => F.hom.toAlgHom (variableX A).1)
    (CellExtension.incl_liftCycles (fun _ : PUnit.{u + 1} => 1) (fun _ => (shifted g).1) _ _
      (evalShifted g) (y := fun _ => (0 : A.obj.carrier)) (fun _ => zero_mem _)
      fun _ => (map_zero _).trans (evalShifted_shifted g).symm)).trans (variableLift_X _ _)

theorem collapse_gen :
    (collapse g).hom.toAlgHom (oneCellGen (shifted g).2.1 (shifted g).2.2) = 0 :=
  CellExtension.liftCycles_gen (fun _ : PUnit.{u + 1} => 1) (fun _ => (shifted g).1) _ _
    (evalShifted g) (y := fun _ => (0 : A.obj.carrier)) (fun _ => zero_mem _)
    (fun _ => (map_zero _).trans (evalShifted_shifted g).symm) PUnit.unit

/-- The collapse is natural. -/
theorem discMap_collapse : discMap φ h ≫ collapse g' = collapse g ≫ φ := by
  refine disc_ext ?_ ?_ ?_
  · rw [← Category.assoc, discIncl_discMap, Category.assoc, discIncl_collapse, Category.comp_id,
      ← Category.assoc, discIncl_collapse, Category.id_comp]
  · show (collapse g').hom.toAlgHom ((discMap φ h).hom.toAlgHom (discVar g).1) =
      φ.hom.toAlgHom ((collapse g).hom.toAlgHom (discVar g).1)
    rw [discMap_discVar, collapse_discVar, collapse_discVar, map_neg, ← h]
    rfl
  · show (collapse g').hom.toAlgHom ((discMap φ h).hom.toAlgHom _) =
      φ.hom.toAlgHom ((collapse g).hom.toAlgHom _)
    rw [discMap_gen, collapse_gen, collapse_gen, map_zero]

/-- The quotient by `x` is natural. -/
theorem discMap_toKoszul :
    discMap φ h ≫ toKoszul g' =
      toKoszul g ≫ oneCellMap φ g.2.1 g.2.2 g'.2.1 g'.2.2 (congrArg Subtype.val h) := by
  refine disc_ext ?_ ?_ ?_
  · rw [← Category.assoc, discIncl_discMap, Category.assoc, discIncl_toKoszul, ← Category.assoc,
      discIncl_toKoszul]
    exact (incl_oneCellMap φ g.2.1 g.2.2 g'.2.1 g'.2.2
      (congrArg Subtype.val h : φ.hom.toAlgHom g.1 = g'.1)).symm
  · change (toKoszul g').hom.toAlgHom ((discMap φ h).hom.toAlgHom (discVar g).1) =
      (oneCellMap φ g.2.1 g.2.2 g'.2.1 g'.2.2 (congrArg Subtype.val h :)).hom.toAlgHom
        ((toKoszul g).hom.toAlgHom (discVar g).1)
    rw [discMap_discVar, (isSplitQuotient_toKoszul g').map_cycle,
      (isSplitQuotient_toKoszul g).map_cycle, map_zero]
  · change (toKoszul g').hom.toAlgHom ((discMap φ h).hom.toAlgHom _) =
      (oneCellMap φ g.2.1 g.2.2 g'.2.1 g'.2.2 (congrArg Subtype.val h :)).hom.toAlgHom
        ((toKoszul g).hom.toAlgHom _)
    rw [discMap_gen, toKoszul, toKoszul, oneCellMap_gen, oneCellMap_gen]
    exact (oneCellMap_gen φ g.2.1 g.2.2 g'.2.1 g'.2.2
      (congrArg Subtype.val h : φ.hom.toAlgHom g.1 = g'.1)).symm

/-- Maps of discs compose. -/
theorem discMap_comp {ψ : A' ⟶ A''} (h' : zeroCyclesMap ψ g' = g'')
    (h'' : zeroCyclesMap (φ ≫ ψ) g = g'') :
    discMap φ h ≫ discMap ψ h' = discMap (φ ≫ ψ) h'' := by
  refine disc_ext ?_ ?_ ?_
  · rw [← Category.assoc, discIncl_discMap, Category.assoc, discIncl_discMap, discIncl_discMap,
      Category.assoc]
  · show (discMap ψ h').hom.toAlgHom ((discMap φ h).hom.toAlgHom (discVar g).1) = _
    rw [discMap_discVar, discMap_discVar, discMap_discVar]
  · show (discMap ψ h').hom.toAlgHom ((discMap φ h).hom.toAlgHom _) = _
    rw [discMap_gen, discMap_gen, discMap_gen]

/-- **Maps out of the square of discs are a pullback.** -/
theorem isPullback_mapsPrecomp_discMap (S : CommDGAlgCat.{u} k) :
    IsPullback (mapsPrecomp S (discMap φ h)) (mapsPrecomp S (discIncl g'))
      (mapsPrecomp S (discIncl g)) (mapsPrecomp S φ) :=
  isPullback_mapsPrecomp_paste
    (isPullback_mapsPrecomp_oneCellMap (variableMap φ) (shifted g).2.1 (shifted g).2.2
      (shifted g').2.1 (shifted g').2.2 (variableMap_shifted h) S)
    (isPullback_mapsPrecomp_liftCycles (fun _ : PUnit.{u + 1} => 0) (fun _ => 0)
      (fun _ => zero_mem _) (fun _ => map_zero _) φ (fun _ => 0) (fun _ => zero_mem _)
      (fun _ => map_zero _) (fun _ => map_zero _) (incl_variableMap φ)
      (fun _ => variableMap_X φ) S)

/-- The disc of a semifree algebra is semifree. -/
theorem isSemifree_disc (hA : IsSemifree A) (g : zeroCycles A) : IsSemifree (disc g) :=
  CellExtension.isSemifree_total _ (CellExtension.isSemifree_total _ hA)

section OddCell

variable {K : CommDGAlgCat.{u} k} {i : A ⟶ K} {e : K.obj.carrier}
  (he : IsOddCell i.hom g.1 e)

/-- The comparison of the free odd cell with an odd cell on the same cycle. -/
def oneCellComparison : (oneCell g.2.1 g.2.2).total ⟶ K :=
  CellExtension.liftCycles _ _ _ _ i (y := fun _ => e) (fun _ => by simpa using he.gen_mem)
    fun _ => he.d_gen

theorem incl_oneCellComparison : (oneCell g.2.1 g.2.2).incl ≫ oneCellComparison he = i :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem isIso_oneCellComparison : IsIso (oneCellComparison he) := by
  let C := oneCell g.2.1 g.2.2
  have h₀ := oneCell_isOddCell g.2.1 g.2.2
  refine isIso_of_bijective_toAlgHom _ ((Function.Bijective.of_comp_iff _ h₀.bijective).1 ?_)
  have h₁ : ∀ a, (oneCellComparison he).hom.toAlgHom (C.incl.hom.toAlgHom a) =
      i.hom.toAlgHom a := fun a =>
    congrArg (fun F : A ⟶ K => F.hom.toAlgHom a) (incl_oneCellComparison he)
  have h₂ : (oneCellComparison he).hom.toAlgHom (oneCellGen g.2.1 g.2.2) = e :=
    CellExtension.liftCycles_gen _ _ _ _ _ _ _ PUnit.unit
  convert he.bijective using 1
  funext p
  show (oneCellComparison he).hom.toAlgHom (C.incl.hom.toAlgHom p.1 +
    oneCellGen g.2.1 g.2.2 * C.incl.hom.toAlgHom p.2) = _
  rw [map_add, map_mul, h₁, h₁, h₂]

/-- **An odd cell is the free one.** -/
def oneCellIso : (oneCell g.2.1 g.2.2).total ≅ K :=
  @asIso _ _ _ _ (oneCellComparison he) (isIso_oneCellComparison he)

theorem incl_oneCellIso : (oneCell g.2.1 g.2.2).incl ≫ (oneCellIso he).hom = i :=
  incl_oneCellComparison he

end OddCell

end LanglandsSpectral.Dilatation
