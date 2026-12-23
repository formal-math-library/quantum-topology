import Canon.Lemmas.HigherCat.ClosedCellsUnit

/-!
# Lifting maps into cells to closed cells

A map of a simplicial set into a level of cells whose faces are those of its image in the unit
part lifts to a map into the closed cells, with constant paths.

## Main results

* `HigherCat.NUpleSimplicialSpace.relLooping.exists_lift`: the lift.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- Two lifts to a homotopy fibre product, one of them after a map, have the same image under
a map of homotopy fibre products when their components have. -/
theorem hoPullback.lift_comp_map_eq {K W X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g) (v : W ⟶ K)
    {a₀ : K ⟶ X} {b₀ : K ⟶ Y} (w₀ : a₀ ≫ f = b₀ ≫ g) (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (ha : a ≫ α = (v ≫ a₀) ≫ α)
    (hb : b ≫ β = (v ≫ b₀) ≫ β) :
    hoPullback.lift w ≫ hoPullback.map α β γ hf hg =
      (v ≫ hoPullback.lift w₀) ≫ hoPullback.map α β γ hf hg := by
  rw [hoPullback.comp_lift, hoPullback.lift_map, hoPullback.lift_map]
  exact hoPullback.lift_congr _ (ha.trans rfl) (hb.trans rfl)

namespace NUpleSimplicialSpace

/-- A map of a simplicial set `W` into the cells of multi-index `(1, …, 1, K)` of `X` that has,
in the first `k` directions, the faces of the image of a map `ε` into those of `U` lifts to the
closed cells relative to `u : U ⟶ X`; on vertices the lift is the closed cell with constant
paths. -/
theorem relLooping.exists_lift :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) {W : SSet.{u}} (γ : W ⟶ X.obj (op (loopIndex k K)))
      (ε : W ⟶ U.obj (op (loopIndex k K))),
      (∀ (L : Fin (n + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (n + k)),
        (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
          γ ≫ X.map φ.op = (ε ≫ u.app (op (loopIndex k K))) ≫ X.map φ.op) →
      ∃ q : W ⟶ (relLooping k u).obj (op K), q ≫ relLooping.toCell k u K = γ ∧
        ∀ (w : W _⦋0⦌) (p : (X.obj (op (loopIndex k K))) _⦋0⦌)
          (e : (U.obj (op (loopIndex k K))) _⦋0⦌) (_ : γ.app (op ⦋0⦌) w = p)
          (_ : ε.app (op ⦋0⦌) w = e)
          (h : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e)),
          q.app (op ⦋0⦌) w = relLooping.ofParallel k u K p e h
  | 0, _, _, _, _, _, _, γ, _, _ => ⟨γ, Category.comp_id _, fun _ _ _ hp _ _ => hp⟩
  | k + 1, n, U, X, u, K, W, γ, ε, h => by
    have hu : ∀ L : Fin (n + k) → SimplexCategory,
        (U.ends.app (op L)) ≫ ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L) =
          ((curryMap u).app (op ⦋1⦌)).app (op L) ≫ X.ends.app (op L) := fun L =>
      congrArg (fun t => t.app (op L)) (ends_comp_tensorHom u)
    have key : ∀ j : Fin 2,
        γ ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K)) =
          (ε ≫ u.app (op (loopIndex (k + 1) K))) ≫
            (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K)) := fun j =>
      h _ ((consFunctor (n + k)).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (loopIndex k K)) :
          ((⦋0⦌, loopIndex k K) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
            (⦋1⦌, loopIndex k K))) 0 (Nat.succ_pos k) (fun _ _ => rfl)
    have e₀ : X.ends ≫ fst _ _ = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := lift_fst _ _
    have e₁ : X.ends ≫ snd _ _ = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := lift_snd _ _
    have hends : γ ≫ X.ends.app (op (loopIndex k K)) =
        (ε ≫ u.app (op (loopIndex (k + 1) K))) ≫ X.ends.app (op (loopIndex k K)) :=
      CartesianMonoidalCategory.hom_ext _ _
        (((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·)
          (NatTrans.congr_app e₀ (op (loopIndex k K)))).trans ((key 0).trans
            (congrArg ((ε ≫ u.app _) ≫ ·) (NatTrans.congr_app e₀ (op (loopIndex k K))).symm)))).trans
          (Category.assoc _ _ _).symm)
        (((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·)
          (NatTrans.congr_app e₁ (op (loopIndex k K)))).trans ((key 1).trans
            (congrArg ((ε ≫ u.app _) ≫ ·) (NatTrans.congr_app e₁ (op (loopIndex k K))).symm)))).trans
          (Category.assoc _ _ _).symm)
    have w : γ ≫ X.ends.app (op (loopIndex k K)) =
        (ε ≫ U.ends.app (op (loopIndex k K))) ≫
          ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op (loopIndex k K)) :=
      hends.trans ((Category.assoc _ _ _).trans
        ((congrArg (ε ≫ ·) (hu _).symm).trans (Category.assoc _ _ _).symm))
    obtain ⟨q, hq₁, hq₂⟩ := relLooping.exists_lift k (relUnit u) K (W := W)
      (hoPullback.lift w) ε fun L φ i hi hφ =>
        hoPullback.lift_comp_map_eq w ε
          (congrArg (fun t => t.app (op (loopIndex k K))) (ends_comp_tensorHom u).symm) _ _ _
          (X.ends.naturality φ.op).symm
          (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality φ.op).symm
          (h _ ((consFunctor (n + k)).map
            ((𝟙 ⦋1⦌, φ) : ((⦋1⦌, L) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
              (⦋1⦌, loopIndex k K))) i.succ (Nat.succ_lt_succ hi) hφ)
          rfl
    refine ⟨q, ?_, fun x p e hp he hpe => ?_⟩
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hoPullback.fst _ _) hq₁)).trans
        (hoPullback.lift_fst _)
    · exact hq₂ x _ e (hoPullback.lift_app_eq_vertex w x hp (congrArg ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌)) he) _) he (hpe.relHom u)

end NUpleSimplicialSpace

end HigherCat
