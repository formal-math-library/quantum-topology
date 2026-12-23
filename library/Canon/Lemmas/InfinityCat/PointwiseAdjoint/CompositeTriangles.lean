import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LocalCommas
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap

/-!
# Composites of the value of an object with its arrow

An object `w` of the comma category over `σ : L ⟶ K` is a family of coCartesian sections on the
arrows out of the points of `L` with arrows to `d` on the triples.  At a triple with arrow
`y ⟶ z t` it gives an edge of `X` over that arrow from its value at `y` to its value at the arrow,
and a vertical edge from there to `d t`.  A composite triangle of `w` is a triangle on these two
edges; its long side is the edge by which finality of `w` is tested.

## Main definitions and results

* `InfinityCat.LocalComma.growTriples`, `InfinityCat.LocalComma.sectionValue`,
  `InfinityCat.LocalComma.arrowValue`: the two edges.
* `InfinityCat.LocalComma.IsCompositeTriangle`: composite triangles, which restrict.
* `InfinityCat.LocalComma.exists_isCompositeTriangle`: composite triangles extend.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace overObjects

variable {C D A : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌}

/-- The start of the arrow of an object. -/
theorem const_zero_curve (w : (overObjects F d) _⦋0⦌) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _) ≫
          homotopy (SSet.yonedaEquiv.symm w) = SSet.const (F.app _ ((base F d).app _ w)) := by
  rw [← Category.assoc, comp_lift, Category.comp_id, const_comp,
    show lift (SSet.const _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[0]) ≫ ι₀ from by
        ext : 1 <;> simp [ι₀],
    Category.assoc, ι₀_homotopy, SSet.yonedaEquiv_symm_zero]
  simp only [const_comp, comp_const]

/-- The end of the arrow of an object. -/
theorem const_one_curve (w : (overObjects F d) _⦋0⦌) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _) ≫
          homotopy (SSet.yonedaEquiv.symm w) = SSet.const d := by
  rw [← Category.assoc, comp_lift, Category.comp_id, const_comp,
    show lift (SSet.const _) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[0]) ≫ ι₁ from by
        ext : 1 <;> simp [ι₁],
    Category.assoc, ι₁_homotopy, comp_const]

end overObjects

namespace LocalComma

open MarkedPair

variable {X S K Z L L' A A' : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- The growing arrows of a triple, as a homotopy from the identity at its point to its arrow. -/
def growTriples (σ : L ⟶ K) (z : Z ⟶ K) : arrowTriples σ z ⊗ Δ[1] ⟶ arrowTriples σ (𝟙 K) :=
  triplesLift σ (𝟙 K) (fst _ _ ≫ triplePoint σ z) (grow (tripleArrow σ z))
    (toHomotopy (tripleArrow σ z))
    (by rw [Category.assoc, grow_source, triplePoint_comp])
    (by rw [grow_target, Category.comp_id])

/-- Growing arrows end along the arrows. -/
@[reassoc]
theorem growTriples_end (σ : L ⟶ K) (z : Z ⟶ K) :
    growTriples σ z ≫ tripleEnd σ (𝟙 K) = toHomotopy (tripleArrow σ z) :=
  triplesLift_end _ _ _ _ _ _ _

/-- Growing arrows grow to the arrows. -/
@[reassoc]
theorem ι₁_growTriples (σ : L ⟶ K) (z : Z ⟶ K) : ι₁ ≫ growTriples σ z = toSlice σ z := by
  apply triples_ext
  · rw [Category.assoc, growTriples, triplesLift_point, ι₁_fst_assoc, toSlice, triplesLift_point]
  · rw [Category.assoc, growTriples, triplesLift_arrow, ι₁_grow, toSlice, triplesLift_arrow]
  · rw [Category.assoc, growTriples_end, toSlice_end, ← comp_target, tripleArrow_comp]

/-- Growing is natural in the simplicial set over the base. -/
theorem growTriples_naturality (k : L' ⟶ L) {σ : L ⟶ K} {σ' : L' ⟶ K} (hk : k ≫ σ = σ')
    (z : Z ⟶ K) :
    arrowTriplesMap k hk z ▷ Δ[1] ≫ growTriples σ z =
      growTriples σ' z ≫ arrowTriplesMap k hk (𝟙 K) := by
  apply triples_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [growTriples, growTriples, triplesLift_point, whiskerRight_fst_assoc, arrowTriplesMap_point,
      arrowTriplesMap_point, ← Category.assoc (triplesLift _ _ _ _ _ _ _), triplesLift_point]
    simp only [Category.assoc]
  · rw [Category.assoc, growTriples, triplesLift_arrow, grow_comp, arrowTriplesMap_arrow,
      Category.assoc, arrowTriplesMap_arrow, growTriples, triplesLift_arrow]
  · rw [Category.assoc, growTriples_end, ← toHomotopy_comp, arrowTriplesMap_arrow,
      Category.assoc, arrowTriplesMap_end, growTriples_end]

variable (q v z d)

/-- The base of the composite triangles: the arrow followed by a degenerate one. -/
abbrev compositeBase (σ : L ⟶ K) : arrowTriples σ z ⊗ Δ[2] ⟶ S :=
  (_ ◁ stdSimplex.σ 1) ≫ toHomotopy (tripleArrow σ z) ≫ v

variable {q v z d} {σ : L ⟶ K} {σ' : L' ⟶ K}

/-- The values of a restricted section. -/
theorem lift_const_restriction {B C : SSet.{u}} {b : B ⟶ S} {c : C ⟶ S} (r : C ⟶ B)
    (hr : r ≫ b = c) (x : (sectionsOver q b) _⦋0⦌) :
    lift (𝟙 C) (SSet.const ((restriction q r hr).app _ x)) ≫ sectionFamily q _ _ =
      r ≫ lift (𝟙 B) (SSet.const x) ≫ sectionFamily q _ _ := by
  rw [show lift (𝟙 C) (SSet.const ((restriction q r hr).app _ x)) =
      lift (𝟙 C) (SSet.const x) ≫ C ◁ restriction q r hr from by
        rw [lift_whiskerLeft, const_comp],
    Category.assoc, restriction_family, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
    Category.comp_id, SSet.comp_const]

/-- The values of the section of an object. -/
def sectionValue (w : (comma q v z d σ) _⦋0⦌) : arrowTriples σ (𝟙 K) ⟶ X :=
  lift (𝟙 _) (SSet.const ((overObjects.base (localRestrict q v z σ)
    (localValue q v z d σ)).app _ w)) ≫ sectionFamily q _ _

/-- The arrow of an object to `d`, as an edge of sections. -/
def arrowCurve (w : (comma q v z d σ) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ sectionsOver q (tripleEnd σ z ≫ z ≫ v) :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
    overObjects.homotopy (SSet.yonedaEquiv.symm w)

/-- The arrows of an object to `d` at the triples. -/
def arrowValue (w : (comma q v z d σ) _⦋0⦌) : arrowTriples σ z ⊗ Δ[1] ⟶ X :=
  (_ ◁ arrowCurve w) ≫ sectionFamily q _ _

/-- The section lies over the ends of the arrows. -/
theorem sectionValue_comp (w : (comma q v z d σ) _⦋0⦌) :
    sectionValue w ≫ q = tripleEnd σ (𝟙 K) ≫ v := by
  rw [sectionValue, Category.assoc, sectionFamily_comp, lift_fst_assoc, baseAt_fst,
    Category.id_comp]

/-- The section is coCartesian. -/
theorem isCoCartesianEdge_sectionValue (w : (comma q v z d σ) _⦋0⦌)
    (e : (arrowTriples σ (𝟙 K)) _⦋1⦌) : IsCoCartesianEdge q ((sectionValue w).app _ e) := by
  have h := isCoCartesianEdge_sectionFamily (q := q) (g := fst (arrowTriples σ (𝟙 K)) Δ[0] ≫
    tripleEnd σ (𝟙 K) ≫ v) (t := stdSimplex.obj₀Equiv.symm 0) e
      ((overObjects.base (localRestrict q v z σ) (localValue q v z d σ)).app _ w)
  refine (congrArg (IsCoCartesianEdge q) ?_).mp h
  refine congrArg ((sectionFamily q _ _).app _) (Prod.ext rfl ?_)
  exact congrArg (fun f => (sectionsOver q (tripleEnd σ (𝟙 K) ≫ v)).map f _)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The arrows lie over the ends. -/
theorem arrowValue_comp (w : (comma q v z d σ) _⦋0⦌) :
    arrowValue w ≫ q = fst _ _ ≫ tripleEnd σ z ≫ z ≫ v := by
  rw [arrowValue, Category.assoc, sectionFamily_comp, whiskerLeft_fst_assoc, baseAt_fst]

/-- The arrows start at the values of the section. -/
theorem ι₀_arrowValue (w : (comma q v z d σ) _⦋0⦌) :
    ι₀ ≫ arrowValue w = toSlice σ z ≫ sectionValue w := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : arrowTriples σ z ⟶ Δ[1]) ≫ arrowCurve w =
      SSet.const ((localRestrict q v z σ).app _ ((overObjects.base (localRestrict q v z σ)
        (localValue q v z d σ)).app _ w)) := overObjects.const_zero_curve w
  rw [arrowValue, show (ι₀ : arrowTriples σ z ⟶ _) =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl, lift_whiskerLeft_assoc, h,
    lift_const_restriction, sectionValue]

/-- The arrows end at the values of `d`. -/
theorem ι₁_arrowValue (w : (comma q v z d σ) _⦋0⦌) :
    ι₁ ≫ arrowValue w =
      lift (tripleEnd σ z) (SSet.const d) ≫ sectionFamily q _ _ := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : arrowTriples σ z ⟶ Δ[1]) ≫ arrowCurve w =
      SSet.const ((restriction q (tripleEnd σ z) rfl).app _ d) := overObjects.const_one_curve w
  rw [arrowValue, show (ι₁ : arrowTriples σ z ⟶ _) =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl, lift_whiskerLeft_assoc, h,
    lift_const_restriction, comp_lift_assoc, Category.comp_id, SSet.comp_const]

/-- Sections restrict with the objects. -/
theorem sectionValue_map (k : L' ⟶ L) (hk : k ≫ σ = σ') (w : (comma q v z d σ) _⦋0⦌) :
    arrowTriplesMap k hk (𝟙 K) ≫ sectionValue w =
      sectionValue ((map q v z d k hk).app _ w) := by
  have h : (overObjects.base (localRestrict q v z σ') (localValue q v z d σ')).app _
      ((map q v z d k hk).app _ w) = (sliceMap q v k hk).app _
        ((overObjects.base (localRestrict q v z σ) (localValue q v z d σ)).app _ w) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    exact congrArg (fun φ => φ.app _ w) (show map q v z d k hk ≫ overObjects.base _ _ =
        overObjects.base _ _ ≫ sliceMap q v k hk from
      (Category.id_comp _).symm.trans
        ((overObjects.comp_mapSquare_base (𝟙 _)).trans (Category.id_comp _)))
  rw [sectionValue, sectionValue, h, lift_const_restriction]

/-- Arrows to `d` restrict with the objects. -/
theorem arrowValue_map (k : L' ⟶ L) (hk : k ≫ σ = σ') (w : (comma q v z d σ) _⦋0⦌) :
    arrowTriplesMap k hk z ▷ Δ[1] ≫ arrowValue w =
      arrowValue ((map q v z d k hk).app _ w) := by
  have h : arrowCurve ((map q v z d k hk).app _ w) = arrowCurve w ≫ tripleMap q v z k hk := by
    rw [arrowCurve, arrowCurve, ← SSet.yonedaEquiv_symm_comp, LocalComma.map,
      overObjects.homotopy_comp_mapSquare, Category.assoc]
  rw [arrowValue, arrowValue, h, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    restriction_family, whisker_exchange_assoc]

/-- A triangle on the two edges of `w` at the triples picked by `k`, over the arrows. -/
structure IsCompositeTriangle (w : (comma q v z d σ) _⦋0⦌) (k : A ⟶ arrowTriples σ z)
    (T : A ⊗ Δ[2] ⟶ X) : Prop where
  /-- It lies over the arrows. -/
  over : T ≫ q = k ▷ Δ[2] ≫ compositeBase v z σ
  /-- Its first side is the section along the growing arrows. -/
  first : A ◁ stdSimplex.δ 2 ≫ T = k ▷ Δ[1] ≫ growTriples σ z ≫ sectionValue w
  /-- Its last side is the arrow to `d`. -/
  last : A ◁ stdSimplex.δ 0 ≫ T = k ▷ Δ[1] ≫ arrowValue w

namespace IsCompositeTriangle

/-- Composite triangles restrict along maps of the parameters. -/
theorem comp {w : (comma q v z d σ) _⦋0⦌} {k : A ⟶ arrowTriples σ z} {T : A ⊗ Δ[2] ⟶ X}
    (h : IsCompositeTriangle w k T) (i : A' ⟶ A) :
    IsCompositeTriangle w (i ≫ k) (i ▷ Δ[2] ≫ T) where
  over := by rw [Category.assoc, h.over, comp_whiskerRight, Category.assoc]
  first := by rw [whisker_exchange_assoc, h.first, comp_whiskerRight, Category.assoc]
  last := by rw [whisker_exchange_assoc, h.last, comp_whiskerRight, Category.assoc]

/-- Composite triangles of an object are those of its restrictions. -/
theorem map_iff {w : (comma q v z d σ) _⦋0⦌} (l : L' ⟶ L) (hl : l ≫ σ = σ')
    {k : A ⟶ arrowTriples σ' z} {T : A ⊗ Δ[2] ⟶ X} :
    IsCompositeTriangle ((map q v z d l hl).app _ w) k T ↔
      IsCompositeTriangle w (k ≫ arrowTriplesMap l hl z) T := by
  have e₁ : (k ≫ arrowTriplesMap l hl z) ▷ Δ[1] ≫ growTriples σ z ≫ sectionValue w =
      k ▷ Δ[1] ≫ growTriples σ' z ≫ sectionValue ((map q v z d l hl).app _ w) := by
    rw [comp_whiskerRight, Category.assoc, reassoc_of% growTriples_naturality l hl z,
      sectionValue_map]
  have e₀ : (k ≫ arrowTriplesMap l hl z) ▷ Δ[1] ≫ arrowValue w =
      k ▷ Δ[1] ≫ arrowValue ((map q v z d l hl).app _ w) := by
    rw [comp_whiskerRight, Category.assoc, arrowValue_map]
  have eb : (k ≫ arrowTriplesMap l hl z) ▷ Δ[2] ≫ compositeBase v z σ =
      k ▷ Δ[2] ≫ compositeBase v z σ' := by
    rw [comp_whiskerRight, Category.assoc, compositeBase, compositeBase,
      ← whisker_exchange_assoc, ← Category.assoc (arrowTriplesMap l hl z ▷ Δ[1]), ← toHomotopy_comp,
      arrowTriplesMap_arrow]
  exact ⟨fun h => ⟨eb ▸ h.over, e₁ ▸ h.first, e₀ ▸ h.last⟩,
    fun h => ⟨eb.symm ▸ h.over, e₁.symm ▸ h.first, e₀.symm ▸ h.last⟩⟩

end IsCompositeTriangle

/-- **Composite triangles extend** from any part of the parameters. -/
theorem exists_isCompositeTriangle [InnerFibration q] (w : (comma q v z d σ) _⦋0⦌)
    (k : A ⟶ arrowTriples σ z) (P : A.Subcomplex) {TP : (P : SSet.{u}) ⊗ Δ[2] ⟶ X}
    (hTP : IsCompositeTriangle w (P.ι ≫ k) TP) :
    ∃ T : A ⊗ Δ[2] ⟶ X, P.ι ▷ Δ[2] ≫ T = TP ∧ IsCompositeTriangle w k T := by
  have hbase : ∀ (j : (Δ[1] : SSet.{u}) ⟶ Δ[2]),
      A ◁ j ≫ k ▷ Δ[2] ≫ compositeBase v z σ =
        k ▷ Δ[1] ≫ (_ ◁ (j ≫ stdSimplex.σ 1)) ≫ toHomotopy (tripleArrow σ z) ≫ v := fun j => by
    rw [whisker_exchange_assoc, compositeBase, MonoidalCategory.whiskerLeft_comp_assoc]
  obtain ⟨T, hTP', hT₂, hT₀, hTq⟩ := exists_triangle_family (p := q) P
    (k ▷ Δ[1] ≫ growTriples σ z ≫ sectionValue w) (k ▷ Δ[1] ≫ arrowValue w)
    (by
      rw [ι₁_comp_assoc, ι₀_comp_assoc, ι₁_growTriples_assoc, ι₀_arrowValue])
    (k ▷ Δ[2] ≫ compositeBase v z σ)
    (by
      rw [hbase, Category.assoc, Category.assoc, sectionValue_comp, growTriples_end_assoc,
        edge_δ_two_σ_one, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by
      rw [hbase, Category.assoc, arrowValue_comp, edge_δ_zero_σ_one,
        show (_ ◁ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
          arrowTriples σ z ⊗ Δ[1] ⟶ _ ⊗ Δ[1]) = fst _ _ ≫ ι₁ from by
            ext : 1 <;> simp [ι₁, comp_const],
        Category.assoc, ← Category.assoc ι₁, ← comp_target, tripleArrow_comp, Category.assoc])
    TP (by rw [hTP.over, comp_whiskerRight, Category.assoc])
    (by rw [hTP.first, comp_whiskerRight, Category.assoc])
    (by rw [hTP.last, comp_whiskerRight, Category.assoc])
  exact ⟨T, hTP', hTq, hT₂, hT₀⟩

/-- The long side of a composite triangle lies over the arrows. -/
theorem IsCompositeTriangle.long_comp {w : (comma q v z d σ) _⦋0⦌} {k : A ⟶ arrowTriples σ z}
    {T : A ⊗ Δ[2] ⟶ X} (h : IsCompositeTriangle w k T) :
    (A ◁ stdSimplex.δ 1 ≫ T) ≫ q = k ▷ Δ[1] ≫ toHomotopy (tripleArrow σ z) ≫ v := by
  rw [Category.assoc, h.over, whisker_exchange_assoc, compositeBase,
    ← MonoidalCategory.whiskerLeft_comp_assoc, edge_δ_one_σ_one, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The long side of a composite triangle ends at the values of `d`. -/
theorem IsCompositeTriangle.ι₁_long {w : (comma q v z d σ) _⦋0⦌} {k : A ⟶ arrowTriples σ z}
    {T : A ⊗ Δ[2] ⟶ X} (h : IsCompositeTriangle w k T) :
    ι₁ ≫ A ◁ stdSimplex.δ 1 ≫ T = lift (k ≫ tripleEnd σ z) (SSet.const d) ≫ sectionFamily q _ _ := by
  rw [reassoc_of% ι₁_whiskerLeft_δ_one, h.last, ι₁_comp_assoc, ι₁_arrowValue, comp_lift_assoc,
    comp_const]

end LocalComma

end InfinityCat
