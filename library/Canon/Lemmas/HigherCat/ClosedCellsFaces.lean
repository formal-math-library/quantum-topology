import Canon.Lemmas.HigherCat.ClosedCellsStrict
import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherCat.Suspension

/-!
# The faces of a closed cell

A closed cell of dimension `k` relative to a map `u : U ⟶ X` keeps cells of `U` and paths from the
faces of the cell under it to their images.  So every face in one of the first `k` directions lies
in the path component of the image of a cell of `U`.

## Main results

* `HigherCat.NUpleSimplicialSpace.relLooping.exists_π₀_mk_map_toCell_eq`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.NUpleSimplicialSpace

/-- The cell under a closed cell has, at every structure map that is constant in one of the first
`k` directions, a vertex in the path component of the image of a cell of the source. -/
theorem relLooping.exists_π₀_mk_map_toCell_eq :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (c : ((relLooping k u).obj (op K)) _⦋0⦌)
      (L : Fin (n + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (n + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ∃ e : (U.obj (op L)) _⦋0⦌,
          SSet.π₀.mk ((X.map φ.op).app (op ⦋0⦌) ((toCell k u K).app (op ⦋0⦌) c)) =
            SSet.π₀.mk ((u.app (op L)).app (op ⦋0⦌) e)
  | 0, _, _, _, _, _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, n, U, X, u, K, c, L, φ, i, hi, hφ => by
    let c' : ((relHom u).obj (op (loopIndex k K))) _⦋0⦌ :=
      (toCell k (relUnit u) K).app (op ⦋0⦌) c
    let p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌ := (hoPullback.fst _ _).app (op ⦋0⦌) c'
    have hp : (toCell (k + 1) u K).app (op ⦋0⦌) c = p := rfl
    have key : ∀ (L' : Fin (n + k + 1) → SimplexCategory) (d : L' ⟶ loopIndex (k + 1) K)
        (ψ : L ⟶ L'), φ = ψ ≫ d → (∃ e : (U.obj (op L')) _⦋0⦌,
          SSet.π₀.mk ((X.map d.op).app (op ⦋0⦌) p) =
            SSet.π₀.mk ((u.app (op L')).app (op ⦋0⦌) e)) →
        ∃ e : (U.obj (op L)) _⦋0⦌, SSet.π₀.mk ((X.map φ.op).app (op ⦋0⦌) p) =
          SSet.π₀.mk ((u.app (op L)).app (op ⦋0⦌) e) := by
      rintro L' d ψ rfl ⟨e, he⟩
      refine ⟨(U.map ψ.op).app (op ⦋0⦌) e, ?_⟩
      refine (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) p)) (X.map_comp d.op ψ.op)).trans ?_
      refine (congrArg (SSet.mapπ₀ (X.map ψ.op)) he).trans ?_
      exact congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) e)) (u.naturality ψ.op).symm
    rw [hp]
    induction i using Fin.cases with
    | zero =>
      have hc : ∀ j : Fin 2, ∃ e : (U.obj (op ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K)))) _⦋0⦌,
          SSet.π₀.mk ((X.map ((consFunctor (n + k)).map
            ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (loopIndex k K)) :
              ((⦋0⦌, loopIndex k K) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
                (⦋1⦌, loopIndex k K))).op).app (op ⦋0⦌) p) =
            SSet.π₀.mk ((u.app _).app (op ⦋0⦌) e) := by
        have h := π₀_mk_app_fst_eq _ _ c'
        exact Fin.forall_fin_two.2
          ⟨⟨((hoPullback.snd _ _).app (op ⦋0⦌) c').1, congrArg (SSet.mapπ₀ (fst _ _)) h⟩,
            ⟨((hoPullback.snd _ _).app (op ⦋0⦌) c').2, congrArg (SSet.mapπ₀ (snd _ _)) h⟩⟩
      refine key _ _ (fun a => Fin.cases
        (motive := fun a => L a ⟶ (consFunctor (n + k)).obj (⦋0⦌, loopIndex k K) a)
        ((L 0).const ⦋0⦌ 0) (fun j => φ j.succ) a) ?_ (hc ((φ 0).toOrderHom 0))
      funext a
      induction a using Fin.cases with
      | zero =>
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
        exact hφ x 0
      | succ j => exact (Category.comp_id _).symm
    | succ j =>
      obtain ⟨e, he⟩ := exists_π₀_mk_map_toCell_eq k (relUnit u) K c (restIndex L)
        (fun a => φ a.succ) j (Nat.lt_of_succ_lt_succ hi) hφ
      refine key _ ((consFunctor (n + k)).map
        ((𝟙 ⦋1⦌, fun a => φ a.succ) :
          ((⦋1⦌, restIndex L) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
            (⦋1⦌, loopIndex k K)))
        (fun a => Fin.cases
          (motive := fun a => L a ⟶ (consFunctor (n + k)).obj (⦋1⦌, restIndex L) a)
          (φ 0) (fun j => 𝟙 (L j.succ)) a) ?_ ⟨e, ?_⟩
      · funext a
        induction a using Fin.cases with
        | zero => exact (Category.comp_id _).symm
        | succ j => exact (Category.id_comp _).symm
      · refine Eq.trans (congrArg SSet.π₀.mk ?_)
          ((congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) he).trans (congrArg SSet.π₀.mk ?_))
        · exact (congrArg (fun t : (relHom u).obj (op (loopIndex k K)) ⟶
            (X.curry _⦋1⦌).obj (op (restIndex L)) => t.app (op ⦋0⦌) c')
              (hoPullback.map_fst _ _ _ (X.ends.naturality (Quiver.Hom.op fun a => φ a.succ)).symm
                (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality
                  (Quiver.Hom.op fun a => φ a.succ)).symm)).symm
        · exact congrArg (fun t : (U.curry _⦋1⦌).obj (op (restIndex L)) ⟶
            (X.curry _⦋1⦌).obj (op (restIndex L)) => t.app (op ⦋0⦌) e)
              (hoPullback.lift_fst (NatTrans.congr_app (ends_comp_tensorHom u).symm _))

end HigherCat.NUpleSimplicialSpace
