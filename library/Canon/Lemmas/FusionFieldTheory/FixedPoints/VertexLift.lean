/-
Lifts of maps out of simplicial sets with one vertex.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Lifts over a simplicial set with one vertex

A map `φ : K ⟶ B` out of a simplicial set with one vertex `s` lifts through `p : E ⟶ B` with
value `v` at `s` as soon as each of its edges lifts to a loop at `v` and `p` lifts against the
boundaries of dimension at least two whose vertices are at `v`: the simplices of `E` over those of
`K` with all vertices at `v` map to `K` by a map with the right lifting property against all
monomorphisms, so this map has a section.

## Main results

* `FusionFieldTheory.exists_lift_of_edges`: **the lift.**
* `FusionFieldTheory.exists_horn_filler_over`: fillers of horns over a simplex of the base.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace FusionFieldTheory

variable {K E B : SSet.{u}}

/-- **A lift from the lifts of the edges.** -/
theorem exists_lift_of_edges (p : E ⟶ B) (φ : K ⟶ B) {s : K _⦋0⦌} (hK : ∀ x : K _⦋0⦌, x = s)
    (v : E _⦋0⦌) (hv : p.app (op ⦋0⦌) v = φ.app (op ⦋0⦌) s)
    (hedge : ∀ e : K _⦋1⦌, ∃ a : E _⦋1⦌,
      (∀ i, E.δ i a = v) ∧ p.app (op ⦋1⦌) a = φ.app (op ⦋1⦌) e)
    (hfill : ∀ m, 2 ≤ m → ∀ (f : (∂Δ[m] : SSet.{u}) ⟶ E) (g : Δ[m] ⟶ B), f ≫ p = ∂Δ[m].ι ≫ g →
      (∀ x : (∂Δ[m] : SSet.{u}) _⦋0⦌, f.app (op ⦋0⦌) x = v) →
      ∃ τ : Δ[m] ⟶ E, ∂Δ[m].ι ≫ τ = f ∧ τ ≫ p = g) :
    ∃ w : K ⟶ E, w ≫ p = φ ∧ w.app (op ⦋0⦌) s = v := by
  let W : SSet.{u} := E ⊗ K
  let S : W.Subcomplex :=
    { obj := fun U => {z | p.app U z.1 = φ.app U z.2 ∧
        ∀ j : ⦋0⦌ ⟶ U.unop, E.map j.op z.1 = v}
      map := fun {U V} θ z hz => by
        refine ⟨?_, fun j => ?_⟩
        · change p.app V (E.map θ z.1) = φ.app V (K.map θ z.2)
          rw [NatTrans.naturality_apply p θ, NatTrans.naturality_apply φ θ, hz.1]
        · change E.map j.op (E.map θ z.1) = v
          rw [← Functor.map_comp_apply]
          exact hz.2 (j ≫ θ.unop) }
  let q : (S : SSet.{u}) ⟶ K := S.ι ≫ snd E K
  have hvert : ∀ z : (S : SSet.{u}) _⦋0⦌, z.1.1 = v := fun z => by
    refine Eq.trans ?_ (z.2.2 (𝟙 _))
    rw [op_id, Functor.map_id_apply]
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [SSet.rlp_monomorphisms]
    rintro A C i ⟨m⟩
    refine ⟨fun {t y} sq => ?_⟩
    suffices hτ : ∃ τ : Δ[m] ⟶ E, ∂Δ[m].ι ≫ τ = t ≫ S.ι ≫ fst E K ∧ τ ≫ p = y ≫ φ ∧
        ∀ j : ⦋0⦌ ⟶ ⦋m⦌, E.map j.op (SSet.yonedaEquiv τ) = v by
      obtain ⟨τ, hτ, hτp, hτv⟩ := hτ
      have hmem : ((SSet.yonedaEquiv τ, SSet.yonedaEquiv y) : W _⦋m⦌) ∈ S.obj (op ⦋m⦌) :=
        ⟨(SSet.yonedaEquiv_comp τ p).symm.trans ((congrArg SSet.yonedaEquiv hτp).trans
          (SSet.yonedaEquiv_comp y φ)), hτv⟩
      let g : Δ[m] ⟶ (S : SSet.{u}) := SSet.yonedaEquiv.symm ⟨_, hmem⟩
      have hg : g ≫ S.ι = lift τ y := SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp]
        exact congrArg (S.ι.app _) (Equiv.apply_symm_apply _ _))
      refine ⟨⟨⟨g, (cancel_mono S.ι).1 ?_, ?_⟩⟩⟩
      · rw [Category.assoc, hg]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.assoc]
          exact hτ
        · rw [Category.assoc, lift_snd, Category.assoc]
          exact sq.w.symm
      · rw [reassoc_of% hg, lift_snd]
    rcases m with _ | _ | m
    · refine ⟨SSet.const v, SSet.boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_, fun j => ?_⟩
      · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
          hK (SSet.yonedaEquiv y)]
        exact hv
      · rw [Subsingleton.elim j (𝟙 _), op_id, Functor.map_id_apply, SSet.yonedaEquiv_const]
    · obtain ⟨a, ha, hap⟩ := hedge (SSet.yonedaEquiv y)
      refine ⟨SSet.yonedaEquiv.symm a, SSet.boundary.hom_ext fun j => ?_, ?_, fun j => ?_⟩
      · rw [SSet.boundary.ι_ι_assoc]
        refine SSet.yonedaEquiv.injective (Eq.trans ?_
          (hvert (SSet.yonedaEquiv (SSet.boundary.ι j ≫ t))).symm)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ha j
      · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ p).trans ?_)
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        exact hap
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 2, j = SimplexCategory.δ i :=
          ⟨(j.toOrderHom 0).rev, by
            ext k
            obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
            exact congrArg Fin.val ((by decide : ∀ a : Fin 2, a = (Fin.rev a).succAbove 0)
              (j.toOrderHom 0))⟩
        rw [Equiv.apply_symm_apply]
        exact ha i
    · obtain ⟨τ, hτ, hτp⟩ := hfill (m + 2) (by omega) (t ≫ S.ι ≫ fst E K) (y ≫ φ) (by
        rw [← reassoc_of% sq.w]
        ext U z
        exact (t.app U z).2.1) (fun x => hvert (t.app _ x))
      refine ⟨τ, hτ, hτp, fun j => ?_⟩
      have hj : ¬ Function.Surjective j.toOrderHom := fun h => by
        have := Fintype.card_le_of_surjective _ h
        simp at this
      refine Eq.trans ?_ (hvert (t.app (op ⦋0⦌) ⟨SSet.stdSimplex.objEquiv.symm j, hj⟩))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌))
        ⟨SSet.stdSimplex.objEquiv.symm j, hj⟩)
      exact (SSet.yonedaEquiv_naturality j τ).trans ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (τ.app _) (SSet.yonedaEquiv_map j)))
  have := hq (⊥ : K.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq ((SSet.Subcomplex.isInitialBot).to (S : SSet.{u}))
      (⊥ : K.Subcomplex).ι q (𝟙 K) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨sq.lift ≫ S.ι ≫ fst E K, ?_, hvert _⟩
  ext U x
  refine (sq.lift.app U x).2.1.trans (congrArg (φ.app U) ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right U) x :)

/-- A horn of simplices over a simplex of the base of a Kan fibration is filled over it. -/
theorem exists_horn_filler_over {n : ℕ} (p : E ⟶ B) [Fibration p] (i : Fin (n + 3))
    (T : B _⦋n + 2⦌) (f : Fin (n + 3) → E _⦋n + 1⦌)
    (hp : ∀ j, j ≠ i → p.app _ (f j) = B.δ j T)
    (hc : ∀ j k (hjk : j < k), j ≠ i → k ≠ i → E.δ (k.pred (Fin.ne_zero_of_lt hjk)) (f j) =
      E.δ (j.castPred (Fin.ne_last_of_lt hjk)) (f k)) :
    ∃ x : E _⦋n + 2⦌, (∀ j, j ≠ i → E.δ j x = f j) ∧ p.app _ x = T := by
  have hf : SSet.horn.IsCompatible (i := i)
      (fun j (_ : j ≠ i) => SSet.yonedaEquiv.symm (f j)) :=
    (SSet.horn.isCompatible_iff _).2 fun j k hj hk hjk => by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        hc j k hjk hj hk]
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p (SSet.yonedaEquiv.symm T) fun j hj => by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, hp j hj]
  refine ⟨SSet.yonedaEquiv φ, fun j hj => ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ j hj, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hφp, Equiv.apply_symm_apply]

end FusionFieldTheory

end
