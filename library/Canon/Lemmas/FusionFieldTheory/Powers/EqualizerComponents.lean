/-
Components of fibred equalisers.
-/
import Canon.Lemmas.FusionFieldTheory.Powers.FibredEqualizer
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# Components of fibred equalisers

Every component of the middle of a fibred equaliser with equal images in the target comes from
the equaliser, and only from one when any two parallel paths of the target are homotopic.

* `FusionFieldTheory.IsFibredEqualizer.exists_π₀_eq`: existence.
* `FusionFieldTheory.IsFibredEqualizer.π₀_eq`: uniqueness.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {P L X : SSet.{u}} {r : P ⟶ L} {e₀ e₁ : L ⟶ X}

/-- A simplex with equal images comes from the equaliser. -/
theorem IsFibredEqualizer.exists_simplex (h : IsFibredEqualizer r e₀ e₁) {n : ℕ} (c : L _⦋n⦌)
    (hc : e₀.app (op ⦋n⦌) c = e₁.app (op ⦋n⦌) c) : ∃ p : P _⦋n⦌, r.app (op ⦋n⦌) p = c := by
  obtain ⟨g, hg⟩ := h.exists_lift (SSet.yonedaEquiv.symm c) (SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hc]))
  exact ⟨SSet.yonedaEquiv g, by rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]⟩

/-- **Existence.** A component with equal images comes from the equaliser. -/
theorem IsFibredEqualizer.exists_π₀_eq (h : IsFibredEqualizer r e₀ e₁) (c : L _⦋0⦌)
    (hc : SSet.π₀.mk (e₀.app (op ⦋0⦌) c) = SSet.π₀.mk (e₁.app (op ⦋0⦌) c)) :
    ∃ p : P _⦋0⦌, SSet.π₀.mk (r.app (op ⦋0⦌) p) = SSet.π₀.mk c := by
  have := h.kan
  have := h.fibration
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq X hc.symm
  obtain ⟨W, hW, hWp⟩ := InfinityCat.exists_edge_of_fibration (lift e₀ e₁) c
    ((X.σ 0 (e₀.app (op ⦋0⦌) c), γ.edge) : (X ⊗ X) _⦋1⦌)
    (Prod.ext (SSet.δ_comp_σ_succ_apply (0 : Fin 1) _) γ.src_eq)
  have h₀ : e₀.app (op ⦋0⦌) (L.δ 0 W) = e₀.app (op ⦋0⦌) c :=
    (SSet.δ_naturality_apply e₀ 0 W).trans ((congrArg (X.δ 0) (congrArg Prod.fst hWp)).trans
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := X) (i := (0 : Fin 1))) _))
  have h₁ : e₁.app (op ⦋0⦌) (L.δ 0 W) = e₀.app (op ⦋0⦌) c :=
    (SSet.δ_naturality_apply e₁ 0 W).trans
      ((congrArg (X.δ 0) (congrArg Prod.snd hWp)).trans γ.tgt_eq)
  obtain ⟨p, hp⟩ := h.exists_simplex (L.δ 0 W) (h₀.trans h₁.symm)
  exact ⟨p, (congrArg SSet.π₀.mk hp).trans (SSet.π₀.sound (SSet.Edge.mk W hW rfl)).symm⟩

/-- **Uniqueness.** When parallel paths of the target are homotopic, two points of the equaliser
in one component of the middle are in one component. -/
theorem IsFibredEqualizer.π₀_eq (h : IsFibredEqualizer r e₀ e₁) [SSet.KanComplex L]
    (hfill : ∀ u v : X _⦋1⦌, X.δ 1 u = X.δ 1 v → X.δ 0 u = X.δ 0 v →
      ∃ S : X _⦋2⦌, X.δ 2 S = u ∧ X.δ 1 S = v ∧ X.δ 0 S = X.σ 0 (X.δ 0 u))
    {p p' : P _⦋0⦌} (hp : SSet.π₀.mk (r.app (op ⦋0⦌) p) = SSet.π₀.mk (r.app (op ⦋0⦌) p')) :
    SSet.π₀.mk p = SSet.π₀.mk p' := by
  have := h.kan
  have := h.fibration
  have := h.mono
  obtain ⟨w⟩ := nonempty_edge_of_π₀_mk_eq L hp
  have hends : ∀ (i : Fin 2) (q : P _⦋0⦌), L.δ i w.edge = r.app (op ⦋0⦌) q →
      X.δ i (e₁.app (op ⦋1⦌) w.edge) = X.δ i (e₀.app (op ⦋1⦌) w.edge) := fun i q hq ↦ by
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hq]
    exact (congrArg (fun k ↦ k.app (op ⦋0⦌) q) h.w).symm
  obtain ⟨S, hS₂, hS₁, hS₀⟩ := hfill (e₁.app (op ⦋1⦌) w.edge) (e₀.app (op ⦋1⦌) w.edge)
    (hends 1 p w.src_eq) (hends 0 p' w.tgt_eq)
  obtain ⟨R, hR₂, hR₀, hRp⟩ := InfinityCat.exists_two_simplex_of_fibration_inner (lift e₀ e₁)
    w.edge (L.σ 0 (r.app (op ⦋0⦌) p'))
    (w.tgt_eq.trans (SSet.δ_comp_σ_succ_apply (0 : Fin 1) _).symm)
    ((X.σ 1 (e₀.app (op ⦋1⦌) w.edge), S) : (X ⊗ X) _⦋2⦌)
    (Prod.ext (SSet.δ_comp_σ_succ_apply (1 : Fin 2) _) hS₂)
    (Prod.ext
      ((ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le (X := X) (i := 0) (j := 0) (Fin.zero_le _)) _).trans
        ((congrArg (X.σ 0) ((SSet.δ_naturality_apply e₀ 0 w.edge).symm.trans
          (congrArg _ w.tgt_eq))).trans (SSet.σ_naturality_apply e₀ 0 _).symm))
      (hS₀.trans ((congrArg (X.σ 0) ((SSet.δ_naturality_apply e₁ 0 w.edge).symm.trans
        (congrArg _ w.tgt_eq))).trans (SSet.σ_naturality_apply e₁ 0 _).symm)))
  obtain ⟨q, hq⟩ := h.exists_simplex (L.δ 1 R) (by
    rw [SSet.δ_naturality_apply e₀ 1 R, SSet.δ_naturality_apply e₁ 1 R]
    refine (congrArg (X.δ 1) (congrArg Prod.fst hRp)).trans
      (Eq.trans ?_ (congrArg (X.δ 1) (congrArg Prod.snd hRp)).symm)
    exact (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_self (X := X) (i := (1 : Fin 2))) _).trans hS₁.symm)
  have hinj : Function.Injective (r.app (op ⦋0⦌)) := fun a b e ↦
    SSet.yonedaEquiv.symm.injective ((cancel_mono r).1 (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, e])))
  refine SSet.π₀.sound (SSet.Edge.mk q (hinj ?_) (hinj ?_))
  · have e : L.δ 1 (L.δ 1 R) = L.δ 1 (L.δ 2 R) := (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := L) (i := 1) (j := 1) (le_refl _)) R).symm
    rw [SSet.δ_naturality_apply, hq, e, hR₂]
    exact w.src_eq
  · have e : L.δ 0 (L.δ 1 R) = L.δ 0 (L.δ 0 R) := ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := L) (i := 0) (j := 0) (le_refl _)) R
    rw [SSet.δ_naturality_apply, hq, e, hR₀]
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := L) (i := (0 : Fin 1))) _

end FusionFieldTheory
