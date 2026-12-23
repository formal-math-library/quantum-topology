import Canon.CobordismProgram.Realisation
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.ContractibleDiagonal

/-!
# The realisations of the walking cells are contractible

The diagonal of the walking cell of a multi-index contracts onto its zero vertex, one direction
after the other, the last one first.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_realisation_cell`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismProgram

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- A cell of the diagonal moved to the zero vertex in the directions after `i`, and in the
direction `i` itself where `e` vanishes. -/
def squeeze (i : ℕ) {q : SimplexCategory} (e : q ⟶ ⦋1⦌) (f : (fun _ => q) ⟶ K) :
    (fun _ => q) ⟶ K := fun j =>
  SimplexCategory.mkHom
    ⟨fun p => if (j : ℕ) < i ∨ (j : ℕ) = i ∧ e.toOrderHom p ≠ 0 then (f j).toOrderHom p else 0,
      fun p p' h => by
        have h₁ := e.toOrderHom.monotone h
        have h₂ := (f j).toOrderHom.monotone h
        dsimp only
        split_ifs with a b b
        · exact h₂
        · exact absurd (a.imp id (And.imp id fun a c =>
            a (le_antisymm (c ▸ h₁) (Fin.zero_le _)))) b
        · exact Fin.zero_le _
        · exact le_rfl⟩

/-- Moving cells of the diagonal respects the relation of the walking cells. -/
theorem squeeze_cellRel (i : ℕ) {q : SimplexCategory} (e : q ⟶ ⦋1⦌) {f g : (fun _ => q) ⟶ K}
    (h : NUpleSimplicialSpace.CellRel f g) :
    Quot.mk NUpleSimplicialSpace.CellRel (squeeze i e f) = Quot.mk _ (squeeze i e g) := by
  obtain ⟨i₀, hi, c, hc⟩ := h
  have key : ∀ j, j ≤ i₀ → squeeze i e f j = squeeze i e g j := fun j hj => by
    simp only [squeeze, hi j hj]
  by_cases h₀ : (i₀ : ℕ) < i
  · refine Quot.sound ⟨i₀, key, c, ?_⟩
    rw [← hc]
    ext p : 3
    exact if_pos (Or.inl h₀)
  · refine congrArg _ (funext fun j => ?_)
    by_cases hj : j ≤ i₀
    · exact key j hj
    · have : (i₀ : ℕ) < j := not_le.1 hj
      have hn : ∀ p, ¬ ((j : ℕ) < i ∨ (j : ℕ) = i ∧ e.toOrderHom p ≠ 0) := fun p => by omega
      ext p : 3
      exact (if_neg (hn p)).trans (if_neg (hn p)).symm

/-- The realisation of a walking cell. -/
abbrev cellRealisation (K : Fin n → SimplexCategory) : SSet.{0} :=
  (realisation n).obj ((NUpleSimplicialSpace.cell.{0} n).obj K)

/-- The homotopy that moves a walking cell to the zero vertex in the direction `i`. -/
def squeezeHomotopy (K : Fin n → SimplexCategory) (i : ℕ) :
    cellRealisation K ⊗ Δ[1] ⟶ cellRealisation K where
  app q := ↾fun x => ULift.up (Quot.lift
    (fun f => Quot.mk _ (squeeze i (SSet.stdSimplex.objEquiv x.2) f))
    (fun _ _ h => squeeze_cellRel i _ h) x.1.down)
  naturality q q' u := by
    ext ⟨⟨⟨f⟩⟩, e⟩
    rfl

/-- The walking cell moved to the zero vertex in the directions from `i` on. -/
noncomputable def squeezeMap (K : Fin n → SimplexCategory) (i : ℕ) :
    cellRealisation K ⟶ cellRealisation K :=
  SSet.ι₀ ≫ squeezeHomotopy K i

/-- The moved walking cell, on cells. -/
theorem squeezeMap_app (i : ℕ) (q : SimplexCategoryᵒᵖ) (f : (fun _ => q.unop) ⟶ K) :
    (squeezeMap K i).app q (ULift.up (Quot.mk _ f)) =
      ULift.up (Quot.mk _ (squeeze i (q.unop.const ⦋1⦌ 0) f)) :=
  rfl

/-- The homotopy ends at the next stage. -/
theorem ι₁_squeezeHomotopy (i : ℕ) :
    SSet.ι₁ ≫ squeezeHomotopy K i = squeezeMap K (i + 1) := by
  ext q ⟨⟨f⟩⟩
  refine congrArg (fun f => ULift.up (Quot.mk _ f)) (funext fun j => ?_)
  ext p : 3
  refine if_congr ?_ rfl rfl
  change (j : ℕ) < i ∨ (j : ℕ) = i ∧ (1 : Fin 2) ≠ 0 ↔
    (j : ℕ) < i + 1 ∨ (j : ℕ) = i + 1 ∧ (0 : Fin 2) ≠ 0
  simp
  omega

/-- The stages are homotopic. -/
theorem homotopyClass_squeezeMap (K : Fin n → SimplexCategory) (i : ℕ) :
    HomotopyClass.mk (squeezeMap K i) = HomotopyClass.mk (squeezeMap K 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (HomotopyClass.mk_eq_of_homotopy
      (homotopyOfEnds (squeezeHomotopy K i) rfl (ι₁_squeezeHomotopy i))).symm.trans ih

/-- The last stage moves nothing. -/
theorem squeezeMap_eq_id : squeezeMap K n = 𝟙 _ := by
  ext q ⟨⟨f⟩⟩
  refine congrArg (fun f => ULift.up (Quot.mk _ f)) (funext fun j => ?_)
  ext p : 3
  exact if_pos (Or.inl j.2)

/-- The map of realisations from a walking cell to the walking object is a weak equivalence. -/
theorem isWeakEquivalence_realisation_cell (K : Fin n → SimplexCategory) :
    IsWeakEquivalence ((realisation n).map ((NUpleSimplicialSpace.cell.{0} n).map (toZero K))) := by
  let z : zeroIndex n ⟶ K := fun i => (⦋0⦌ : SimplexCategory).const (K i) 0
  refine isWeakEquivalence_of_homotopyInverse _
    ((realisation n).map ((NUpleSimplicialSpace.cell.{0} n).map z)) ?_ ?_
  · rw [← squeezeMap_eq_id, homotopyClass_squeezeMap]
    refine congrArg HomotopyClass.mk ?_
    ext q ⟨⟨f⟩⟩
    refine congrArg (fun f => ULift.up (Quot.mk _ f)) (funext fun j => ?_)
    ext p : 3
    refine Eq.symm (if_neg ?_)
    change ¬ ((j : ℕ) < 0 ∨ (j : ℕ) = 0 ∧ (0 : Fin 2) ≠ 0)
    simp
  · refine congrArg HomotopyClass.mk ?_
    rw [← Functor.map_comp, ← Functor.map_comp,
      show z ≫ toZero K = 𝟙 _ from funext fun _ => Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

end FurtherTheorems.TangleHypothesis
