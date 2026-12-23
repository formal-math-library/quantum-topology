import Canon.CobordismLurie.DualizablePart.Proofs.AnyDimension
import Canon.Lemmas.Checks.Proofs.HigherCat.DualsWithAdjoints
import Canon.StandardForms.AnySize.ConformalNets.Proofs.AdjointsAmong

/-!
# Fully dualizable objects through duals and adjoints

An object of a symmetric monoidal `(∞, n)`-category is `n`-dualizable when it has a dual, the
evaluation and the coevaluation have adjoints, the units and the counits of these adjunctions have
adjoints, and so on up to the morphisms of dimension `n - 1`.  These objects are the fully
dualizable ones, which come from a symmetric monoidal `(∞, n)`-category with duals.

## Main results

* `HigherCat.isFullyDualizable_iff_exists_isDualityOf`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge StandardForms.AnySize
open CobordismLow.DimensionTwo.DualPart (π₀_eq_of_isIso_arrow)
open Checks.DualizableDegrees hiding exists_unitCounitCellOf_of_isDualityOf

namespace HigherCat

open IsTwoDualizableObject (IsDualityOf)

section Cells

variable {N k : ℕ} {Z : NUpleSimplicialSpace.{u} N}

/-- Replacing two `k`-morphisms by others of the same components keeps a duality. -/
theorem isDualityOf_congr (hZ : IsCompleteSegalSpace ((Z.cells k) _⦋1⦌))
    {l l' r r' : (((Z.cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌} {c e : HoArrow ((Z.cells k) _⦋1⦌)}
    (hl : SSet.π₀.mk l = SSet.π₀.mk l') (hr : SSet.π₀.mk r = SSet.π₀.mk r')
    (h : IsDualityOf (Z.cells k) l r c e) : IsDualityOf (Z.cells k) l' r' c e := by
  have := hZ.1.1 0
  have key {a b : (((Z.cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b)
      {d : (((Z.cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌}
      (i : ∃ i : HoArrow ((Z.cells k) _⦋1⦌), i.IsIso ∧ i.src = a ∧ i.tgt = d) :
      ∃ i : HoArrow ((Z.cells k) _⦋1⦌), i.IsIso ∧ i.src = b ∧ i.tgt = d := by
    obtain ⟨i, hi, rfl, rfl⟩ := i
    exact exists_isIso_of_π₀_eq (h.symm.trans (π₀_eq_of_isIso_arrow hZ i hi))
  obtain ⟨η, ε, ⟨ω, hω, i, j⟩, hη, hε⟩ := h
  exact ⟨η, ε, ⟨ω, hω, key hl i, key hr j⟩, hη, hε⟩

/-- The component of the arrow of a `(k + 1)`-morphism, raised to the next degree, is that of the
morphism. -/
theorem raise_edgeClass_cellArrow (c : (((Z.cells (k + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    raise (Z.cellArrow k c).edgeClass = SSet.π₀.mk c := by
  have key : ∀ {K K' : Fin N → SimplexCategory} (h : K = K') (h' : K' = K)
      (c : (Z.obj (op K)) _⦋0⦌), (Z.map (eqToHom h).op).app (op ⦋0⦌)
        ((Z.map (eqToHom h').op).app (op ⦋0⦌) c) = c := by
    rintro K _ rfl h' c
    rw [eqToHom_refl, op_id, Z.map_id]
    rfl
  exact (congrArg raise (HoArrow.edgeClass_ofEdge _)).trans ((SSet.mapπ₀_mk _ _).trans
    (congrArg SSet.π₀.mk (key _ (cellIndexFunctor_obj_succ k N) c)))

/-- A duality of `k`-morphisms is presented by a 4-simplex with their components, and with those of
the unit and the counit. -/
theorem exists_unitCounitCellOf_of_isDualityOf (hZ : IsCompleteSegalSpace ((Z.cells k) _⦋1⦌))
    {l r : (((Z.cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌} {c e : (((Z.cells (k + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : IsDualityOf (Z.cells k) l r (Z.cellArrow k c) (Z.cellArrow k e)) :
    ∃ ω η ε, UnitCounitCellOf (Z.cells k) ω η ε ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 1 2) = SSet.π₀.mk l ∧
      SSet.π₀.mk (edgeOf (Z.cells k) ω 2 3) = SSet.π₀.mk r ∧
      raise η.edgeClass = SSet.π₀.mk c ∧ raise ε.edgeClass = SSet.π₀.mk e := by
  obtain ⟨η, ε, h, hη, hε⟩ := h
  obtain ⟨ω, hω, hl, hr⟩ := exists_unitCounitCellOf_of_isAdjointPairOf hZ h
  exact ⟨ω, η, ε, hω, hl, hr,
    (congrArg raise (edgeClass_eq_of_isIsoArrow hZ hη)).trans (raise_edgeClass_cellArrow c),
    (congrArg raise (edgeClass_eq_of_isIsoArrow hZ hε)).trans (raise_edgeClass_cellArrow e)⟩

end Cells

/-- **Fully dualizable objects are `n`-dualizable objects.**  An object `x` of a symmetric monoidal
`(∞, n + 1)`-category is fully dualizable exactly when it belongs to a family of objects and
morphisms in which every member of dimension at most `n` has a right and a left adjoint, and these
adjoints, their units and their counits are in the family too.  For objects, which are the
1-morphisms of the bar construction, adjoints are duals, units coevaluations and counits
evaluations.  So `x` has a dual, the evaluation and the coevaluation have adjoints, the units and
the counits of these have adjoints, and so on up to the morphisms of dimension `n`. -/
theorem isFullyDualizable_iff_exists_isDualityOf {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hC : IsSymmetricMonoidalComplete C)
    (x : (C.obj (1 : ℕ)).Obj) :
    IsFullyDualizable C x ↔
      ∃ G : ∀ k, ((((deloopingSpace C).cells k) _⦋1⦌) _⦋0⦌) _⦋0⦌ → Prop,
        G 1 (deloopingArrow C x) ∧ ∀ k, 0 < k → k ≤ n + 1 → ∀ f, G k f →
          (∃ r c e, G k r ∧ G (k + 1) c ∧ G (k + 1) e ∧ IsDualityOf ((deloopingSpace C).cells k) f r
            ((deloopingSpace C).cellArrow k c) ((deloopingSpace C).cellArrow k e)) ∧
          ∃ l c e, G k l ∧ G (k + 1) c ∧ G (k + 1) e ∧ IsDualityOf ((deloopingSpace C).cells k) l f
            ((deloopingSpace C).cellArrow k c) ((deloopingSpace C).cellArrow k e) := by
  constructor
  · intro h
    obtain ⟨D, i, hD, hd, -, hi⟩ := CobordismLurie.DualizablePart.exists_universalPart hC
    obtain ⟨d, rfl⟩ := hi x h
    have hd' := (hasDuals_iff_hasAdjoints_deloopingSpace D n.succ_pos).1 hd
    let φ := deloopingSpaceMap i
    refine ⟨fun k f => ∃ f', SSet.π₀.mk
        ((((cellsMap k φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f') = SSet.π₀.mk f,
      ⟨deloopingArrow D d, congrArg SSet.π₀.mk (deloopingArrow_map i d)⟩,
      fun k hk₀ hk f ⟨f', hf⟩ => ?_⟩
    have hs := isCompleteSegalSpace_cells_deloopingSpace hC hk₀ hk
    have hs' := (isCompleteSegalSpace_cells_deloopingSpace hD hk₀ hk).1
    obtain ⟨⟨l, hl⟩, r, hr⟩ := hd' k hk₀ (Nat.lt_succ_of_le hk) f'
    obtain ⟨c, e, hce⟩ := exists_isDualityOf hs' hr
    obtain ⟨c', e', hce'⟩ := exists_isDualityOf hs' hl
    replace hce := hce.map (cellsMap k φ)
    replace hce' := hce'.map (cellsMap k φ)
    rw [cellArrow_map, cellArrow_map] at hce hce'
    exact ⟨⟨_, _, _, ⟨r, rfl⟩, ⟨c, rfl⟩, ⟨e, rfl⟩, isDualityOf_congr hs hf rfl hce⟩,
      _, _, _, ⟨l, rfl⟩, ⟨c', rfl⟩, ⟨e', rfl⟩, isDualityOf_congr hs rfl hf hce'⟩
  · rintro ⟨G, hx, hG⟩
    refine isFullyDualizable_of_adjointsAmong C hC
      (fun k => {c | ∃ f, SSet.π₀.mk f = c ∧ G k f}) ?_ x ⟨_, rfl, hx⟩
    rintro k hk₀ hk _ ⟨f, rfl, hf⟩
    have hs := isCompleteSegalSpace_cells_deloopingSpace hC hk₀ (Nat.le_of_lt_succ hk)
    obtain ⟨⟨r, c, e, hr, hc, he, h⟩, l, c', e', hl, hc', he', h'⟩ :=
      hG k hk₀ (Nat.le_of_lt_succ hk) f hf
    obtain ⟨ω, η, ε, hω, h₁, h₂, h₃, h₄⟩ := exists_unitCounitCellOf_of_isDualityOf hs h
    obtain ⟨ω', η', ε', hω', h₁', h₂', h₃', h₄'⟩ := exists_unitCounitCellOf_of_isDualityOf hs h'
    exact ⟨⟨ω, η, ε, hω, h₁, ⟨r, h₂.symm, hr⟩, ⟨c, h₃.symm, hc⟩, e, h₄.symm, he⟩,
      ω', η', ε', hω', h₂', ⟨l, h₁'.symm, hl⟩, ⟨c', h₃'.symm, hc'⟩, e', h₄'.symm, he'⟩

end HigherCat
