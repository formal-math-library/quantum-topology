import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.StrictPushoutSquare
import Canon.Lemmas.InfinityCat.UnderVertex.Initial
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Pushout squares from the arrows out of a vertex

In a quasicategory let `f` and `g` be arrows out of a vertex `a`.  They are vertices of the
simplicial set of arrows out of `a`, and the arrows out of each of them lie over it.  An initial
vertex of the fibre product of these two is a commutative square under `f` and `g`, and it is a
pushout square.

## Main definitions and results

* `FurtherTheory.DerivedInfinityCategory.unitEdge`: the arrow from the degenerate edge at a vertex
  to an arrow out of it.
* `FurtherTheory.DerivedInfinityCategory.exists_isPushoutSquare`: the pushout square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

/-- Simplices of a fibre product are equal if both their parts are. -/
theorem pullback_simplex_ext {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ}
    {x y : (pullback f g) _⦋n⦌} (h₁ : (pullback.fst f g).app _ x = (pullback.fst f g).app _ y)
    (h₂ : (pullback.snd f g).app _ x = (pullback.snd f g).app _ y) : x = y := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  exacts [congrArg _ h₁, congrArg _ h₂]

/-- Simplices with the same image form one of the fibre product. -/
theorem exists_pullback_simplex {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} {a : A _⦋n⦌}
    {b : B _⦋n⦌} (h : f.app _ a = g.app _ b) :
    ∃ z : (pullback f g) _⦋n⦌, (pullback.fst f g).app _ z = a ∧ (pullback.snd f g).app _ z = b := by
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) ?_),
    ?_, ?_⟩
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

variable {X : SSet.{u}} {a : X _⦋0⦌} {n : ℕ}

/-- A simplex of arrows out of a vertex with one more arrow in front, the degenerate one. -/
def repeatFirst (s : (underVertex a) _⦋n⦌) : (underVertex a) _⦋n + 1⦌ :=
  ⟨X.σ 0 s.1, by
    refine (X.map_comp_apply (SimplexCategory.σ 0).op (SimplexCategory.const ⦋0⦌ ⦋n + 1 + 1⦌ 0).op
      s.1).symm.trans (Eq.trans ?_ s.2)
    exact congrArg (fun f => X.map f s.1) (Quiver.Hom.unop_inj
      ((SimplexCategory.const_comp _ _ _).trans rfl))⟩

/-- The simplex of a simplex with a degenerate arrow in front. -/
theorem repeatFirst_val (s : (underVertex a) _⦋n⦌) : (repeatFirst s).1 = X.σ 0 s.1 :=
  rfl

/-- The face opposite the new arrow. -/
theorem δ_zero_repeatFirst (s : (underVertex a) _⦋n⦌) :
    (underVertex a).δ 0 (repeatFirst s) = s :=
  Subtype.ext ((underVertex.δ_val 0 (repeatFirst s)).trans (δ_comp_σ_succ_apply 0 s.1))

/-- The faces that keep the new arrow. -/
theorem δ_succ_repeatFirst (j : Fin (n + 2)) (s : (underVertex a) _⦋n + 1⦌) :
    (underVertex a).δ j.succ (repeatFirst s) = repeatFirst ((underVertex a).δ j s) :=
  Subtype.ext ((underVertex.δ_val j.succ (repeatFirst s)).trans
    ((δ_comp_σ_of_gt_apply (i := j.succ) (j := 0) (Fin.succ_pos j) s.1).trans
      (congrArg (X.σ 0) (underVertex.δ_val j s).symm)))

/-- A simplex with a degenerate arrow in front lies over the simplex itself. -/
theorem forget_repeatFirst (s : (underVertex a) _⦋n⦌) :
    (underVertex.forget a).app _ (repeatFirst s) = s.1 :=
  (underVertex.forget_app_eq_δ (repeatFirst s)).trans (δ_comp_σ_self_apply 0 s.1)

/-- The new arrow is the degenerate one. -/
theorem δ_one_repeatFirst (s : (underVertex a) _⦋0⦌) :
    (underVertex a).δ 1 (repeatFirst s) = underVertex.idVertex a := by
  refine Subtype.ext ((underVertex.δ_val 1 (repeatFirst s)).trans ?_)
  refine (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) s.1).trans ?_
  refine Eq.trans (congrArg (X.σ 0) (Eq.trans ?_ s.2)) ?_
  · exact congrArg (fun f => X.map f s.1) (Quiver.Hom.unop_inj (by ext i : 3; fin_cases i; rfl))
  · exact congrArg (fun f => X.map f a) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The arrow from the degenerate edge at a vertex to an edge out of it. -/
def unitEdge (s : (underVertex a) _⦋0⦌) : Edge (underVertex.idVertex a) s :=
  Edge.mk (repeatFirst s) (δ_one_repeatFirst s) (δ_zero_repeatFirst s)

/-- An edge between arrows out of a vertex bounds a triangle with the arrows from the degenerate
edge. -/
def unitTriangle {s t : (underVertex a) _⦋0⦌} (e : Edge s t) :
    Edge.CompStruct (unitEdge s) e (unitEdge t) :=
  Edge.CompStruct.mk (repeatFirst e.edge)
    ((δ_succ_repeatFirst 1 e.edge).trans (congrArg repeatFirst e.src_eq))
    (δ_zero_repeatFirst e.edge)
    ((δ_succ_repeatFirst 0 e.edge).trans (congrArg repeatFirst e.tgt_eq))

/-- The first vertex of an arrow out of a vertex. -/
theorem δ_one_val (s : (underVertex a) _⦋0⦌) : X.δ 1 s.1 = a :=
  Eq.trans (congrArg (fun f => X.map f s.1) (Quiver.Hom.unop_inj (by ext i : 3; fin_cases i; rfl)))
    s.2

/-- An arrow out of a vertex as an edge. -/
def arrow (s : (underVertex a) _⦋0⦌) : Edge a ((underVertex.forget a).app _ s) :=
  Edge.mk s.1 (δ_one_val s) (underVertex.forget_app_eq_δ s).symm

variable [Quasicategory X]

/-- **Pushout squares from initial vertices of fibre products of slices.** -/
theorem exists_isPushoutSquare {f g : (underVertex a) _⦋0⦌}
    {w : (pullback (underVertex.forget f) (underVertex.forget g)) _⦋0⦌}
    (hw : IsStronglyInitial w) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      z.app _ (unitSquareTriangle 0 1).simplex =
          ((pullback.fst (underVertex.forget f) (underVertex.forget g)).app _ w).1.1 ∧
        z.app _ (unitSquareTriangle 1 0).simplex =
          ((pullback.snd (underVertex.forget f) (underVertex.forget g)).app _ w).1.1 ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  let v := underVertex.forget a
  have hv : leftFibrations v := underVertex.leftFibrations_forget a
  have := hv.innerFibration
  have : Quasicategory (underVertex a) := quasicategory_of_innerFibration v
  have hz := underVertex.leftFibrations_forget f
  have hp := underVertex.leftFibrations_forget g
  let w₁ := (pullback.fst (underVertex.forget f) (underVertex.forget g)).app _ w
  let w₂ := (pullback.snd (underVertex.forget f) (underVertex.forget g)).app _ w
  have hy : (underVertex.forget g).app _ w₂ = (underVertex.forget f).app _ w₁ :=
    congrArg (fun φ : pullback (underVertex.forget f) (underVertex.forget g) ⟶ _ => φ.app _ w)
      pullback.condition.symm
  let α := arrow w₁
  let β := (arrow w₂).ofEq rfl hy
  obtain ⟨φ, h₁, h₂⟩ := exists_square_map (unitTriangle α) (unitTriangle β)
  refine ⟨φ ≫ v, (congrArg (v.app _) h₁).trans (forget_repeatFirst α.edge),
    (congrArg (v.app _) h₂).trans (forget_repeatFirst β.edge), ?_⟩
  let ψ : (Δ[1] : SSet.{u}) ⟶ underVertex f := SSet.yonedaEquiv.symm (unitEdge w₁).edge
  have hψ : ψ ≫ underVertex.forget f = ι₁ ≫ φ := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine (forget_repeatFirst w₁).trans ?_
    refine ((unitTriangle α).d₀.symm.trans (congrArg _ h₁.symm)).trans ?_
    refine ((unitSquareTriangle 0 1).map φ).d₀.trans ?_
    exact congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have e₁₀ : φ.app _ (unitSquareEdge 0 0 1 0).edge = (unitEdge g).edge :=
    ((unitSquareTriangle 1 0).map φ).d₂.symm.trans ((congrArg _ h₂).trans (unitTriangle β).d₂)
  have e₀₁ : φ.app _ (unitSquareEdge 0 0 0 1).edge = (unitEdge f).edge :=
    ((unitSquareTriangle 0 1).map φ).d₂.symm.trans ((congrArg _ h₁).trans (unitTriangle α).d₂)
  have ha₀ : φ.app _ (unitSquareVertex 0 0) = underVertex.idVertex a :=
    ((unitSquareEdge 0 0 1 0).map φ).src_eq.symm.trans ((congrArg _ e₁₀).trans (unitEdge g).src_eq)
  have hg₀ : φ.app _ (unitSquareVertex 1 0) = g :=
    ((unitSquareEdge 0 0 1 0).map φ).tgt_eq.symm.trans ((congrArg _ e₁₀).trans (unitEdge g).tgt_eq)
  have hf₀ : IsStronglyInitial (underVertex.idVertex f) :=
    underVertex.isStronglyInitial_idVertex f
  have hψ₀ : ψ.app _ (stdSimplex.obj₀Equiv.symm 0) = underVertex.idVertex f :=
    (SSet.yonedaEquiv_symm_app_vertex_zero _).trans (unitEdge w₁).src_eq
  have hψ₁ : ψ.app _ (stdSimplex.obj₀Equiv.symm 1) = w₁ :=
    (SSet.yonedaEquiv_symm_app_vertex_one _).trans (unitEdge w₁).tgt_eq
  refine FoundationalLemmas.SigmaInfinity.isPushoutSquare_of_square_in_slice hv hz φ ψ hψ
    fun i t hta htz => ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · let w' : (pullback (underVertex.forget f) (𝟙 (underVertex a))) _⦋0⦌ :=
      (inv (pullback.fst (underVertex.forget f) (𝟙 (underVertex a)))).app _ (underVertex.idVertex f)
    have hw' : IsStronglyInitial w' := (isStronglyInitial_app_iff_of_isIso _ _).2 hf₀
    have hw₁ : (pullback.fst (underVertex.forget f) (𝟙 (underVertex a))).app _ w' =
        underVertex.idVertex f :=
      congrArg (fun φ : underVertex f ⟶ _ => φ.app _ (underVertex.idVertex f))
        (IsIso.inv_hom_id (pullback.fst (underVertex.forget f) (𝟙 (underVertex a))))
    have hw₂ : (pullback.snd (underVertex.forget f) (𝟙 (underVertex a))).app _ w' = f := by
      refine Eq.trans (congrArg (fun φ : pullback (underVertex.forget f) (𝟙 (underVertex a)) ⟶ _ =>
        φ.app _ w') (pullback.condition.trans (Category.comp_id _))).symm ?_
      exact (congrArg ((underVertex.forget f).app _) hw₁).trans (underVertex.forget_idVertex f)
    refine FoundationalLemmas.SigmaInfinity.isStronglyInitial_triple hz
      ((leftHornInclusions.{u}.rlp).id_mem _) hf₀ (underVertex.isStronglyInitial_idVertex a) hw'
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ) ?_ (Eq.trans ?_ hw₂.symm)
      ha₀.symm t (hta.trans (Category.comp_id _).symm) ((htz.trans hψ₀).trans hw₁.symm)
    · refine Eq.trans ?_ ha₀
      exact congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
    · refine Eq.trans ?_ (((unitSquareEdge 0 0 0 1).map φ).tgt_eq.symm.trans
        ((congrArg _ e₀₁).trans (unitEdge f).tgt_eq))
      exact congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
  · let ρ : (Δ[1] : SSet.{u}) ⟶ underVertex g := SSet.yonedaEquiv.symm (unitEdge w₂).edge
    refine FoundationalLemmas.SigmaInfinity.isStronglyInitial_triple hz hp hf₀
      (underVertex.isStronglyInitial_idVertex g) hw ρ
      ((SSet.yonedaEquiv_symm_app_vertex_zero _).trans (unitEdge w₂).src_eq)
      ((SSet.yonedaEquiv_symm_app_vertex_one _).trans (unitEdge w₂).tgt_eq)
      ((underVertex.forget_idVertex g).trans hg₀.symm) t (hta.trans ?_) (htz.trans hψ₁)
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (forget_repeatFirst w₂).symm
    refine Eq.trans ?_ ((congrArg _ h₂).trans (unitTriangle β).d₀)
    refine Eq.trans ?_ ((unitSquareTriangle 1 0).map φ).d₀.symm
    exact congrArg (φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

end FurtherTheory.DerivedInfinityCategory
