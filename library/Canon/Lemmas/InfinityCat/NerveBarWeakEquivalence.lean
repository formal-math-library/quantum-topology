import Canon.Lemmas.CobordismProgram.KanLifts
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.DerivedGeometry.FlatDescent.SimplicialComplexLifting
import Canon.Lemmas.InfinityCat.NerveBarBounds
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Homomorphisms of simplicial abelian groups that are bijective on classes

A homomorphism that detects bounds of simplices without faces, and hits every simplex without
faces up to a bound, lifts maps from simplices up to a homotopy fixed on the boundary.  The
homotopy is given by the bound, read along the map from the prism that contracts the bottom to
the first vertex.

## Main results

* `InfinityCat.RelativeNerve.isWeakEquivalence_setMap_of_classes`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  CategoryTheory.SimplicialObject DerivedGeometry

noncomputable section

namespace InfinityCat.RelativeNerve

variable {A B : SimplicialObject AddCommGrpCat.{u}} {W W' : SSet.{u}}

/-- The value of a map to the underlying simplicial set of a simplicial group, in the group. -/
def groupValue (g : W ⟶ setOf B) (d : SimplexCategoryᵒᵖ) (x : W.obj d) : B.obj d :=
  g.app d x

/-- The difference of two maps to the underlying simplicial set of a simplicial group. -/
def subHom (g h : W ⟶ setOf B) : W ⟶ setOf B where
  app d := ↾fun x => groupValue g d x - groupValue h d x
  naturality d d' θ := by
    ext x
    exact (congrArg₂ (· - ·) (NatTrans.naturality_apply g θ x :)
      (NatTrans.naturality_apply h θ x :)).trans (map_sub (B.map θ).hom _ _).symm

/-- Restriction of a difference. -/
theorem comp_subHom (r : W' ⟶ W) (g h : W ⟶ setOf B) :
    r ≫ subHom g h = subHom (r ≫ g) (r ≫ h) :=
  rfl

/-- The difference from the zero map. -/
theorem subHom_zero (g : W ⟶ setOf B) {d₀ : W ⟶ setOf B}
    (h : ∀ d x, groupValue d₀ d x = 0) : subHom g d₀ = g := by
  ext d x
  exact ((congrArg (groupValue g d x - ·) (h d x)).trans (sub_zero _) :)

/-- A simplex with a zero face is zero along the operators that avoid the vertex. -/
theorem yonedaEquiv_symm_apply_eq_zero {n : ℕ} {e : B _⦋n + 1⦌} {l : Fin (n + 2)}
    (he : B.δ l e = 0) {d : SimplexCategoryᵒᵖ} (s : (Δ[n + 1] : SSet.{u}).obj d)
    (hs : ∀ t, stdSimplex.asOrderHom s t ≠ l) :
    (show B.obj d from (SSet.yonedaEquiv (X := setOf B).symm e).app d s) = 0 := by
  let θ : d.unop ⟶ ⦋n + 1⦌ := stdSimplex.objEquiv s
  change B.map θ.op e = 0
  have hθ : θ = SimplexCategory.factor_δ θ l ≫ SimplexCategory.δ l :=
    (SimplexCategory.factor_δ_spec θ l hs).symm
  rw [hθ, op_comp, B.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg (B.map _) he).trans (map_zero _)

variable (n : ℕ)

/-- The map from the prism that contracts the bottom to the first vertex and moves the top to
the opposite face. -/
def prismContraction : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
  mapOfPair
    ⟨fun w => if w.2 = 0 then 0 else w.1.succ, fun a b hab => by
      dsimp only
      split_ifs with ha hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (hab.2.trans (le_of_eq ‹_›)) (Fin.zero_le _)) ha
      · exact Fin.succ_le_succ_iff.2 hab.1⟩

variable {n}

/-- The value of the contraction. -/
theorem asOrderHom_prismContraction {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] ⊗ Δ[1] : SSet.{u}).obj d) (t : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom ((prismContraction n).app d x) t =
      if stdSimplex.asOrderHom x.2 t = 0 then 0 else (stdSimplex.asOrderHom x.1 t).succ :=
  rfl

/-- The contraction at the top. -/
theorem ι₁_prismContraction :
    SSet.ι₁ ≫ prismContraction.{u} n = stdSimplex.δ 0 := by
  ext d x
  refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun t => ?_)))
  refine (asOrderHom_prismContraction _ t).trans ?_
  exact (if_neg (show (1 : Fin 2) ≠ 0 by decide)).trans (Fin.succAbove_zero_apply _).symm

/-- The bound read along the contraction vanishes at the bottom and on the boundary. -/
theorem prismContraction_eq_zero {e : B _⦋n + 1⦌} (he : ∀ l : Fin (n + 1), B.δ l.succ e = 0)
    {d : SimplexCategoryᵒᵖ} (x : (Δ[n] ⊗ Δ[1] : SSet.{u}).obj d)
    (hx : (∀ t, stdSimplex.asOrderHom x.2 t = 0) ∨
      ∃ l : Fin (n + 1), ∀ t, stdSimplex.asOrderHom x.1 t ≠ l) :
    (show B.obj d from
      (prismContraction n ≫ SSet.yonedaEquiv (X := setOf B).symm e).app d x) = 0 := by
  rcases hx with hx | ⟨l, hl⟩
  · refine yonedaEquiv_symm_apply_eq_zero (he (Fin.last n)) _ fun t => ?_
    refine (asOrderHom_prismContraction x t).trans_ne ?_
    rw [if_pos (hx t)]
    exact (Fin.succ_ne_zero _).symm
  · refine yonedaEquiv_symm_apply_eq_zero (he l) _ fun t => ?_
    refine (asOrderHom_prismContraction x t).trans_ne ?_
    split_ifs
    · exact (Fin.succ_ne_zero _).symm
    · exact fun h => hl t (Fin.succ_injective _ h)

variable (f : A ⟶ B)

/-- The map of underlying simplicial sets. -/
abbrev setMap : setOf A ⟶ setOf B :=
  Functor.whiskerRight f (forget AddCommGrpCat.{u})

/-- A simplex that agrees on the boundary with the image of one, up to a bound, gives a lift up
to a homotopy fixed on the boundary. -/
theorem exists_lift_of_bounds {l : ℕ} {σ : (∂Δ[l] : SSet.{u}) ⟶ setOf A}
    (τ : Δ[l] ⟶ setOf B) (hσ : σ ≫ setMap f = ∂Δ[l].ι ≫ τ) (a : A _⦋l⦌)
    (ha : ∂Δ[l].ι ≫ SSet.yonedaEquiv (X := setOf A).symm a = σ)
    (hb : Bounds (A := B) ((show B _⦋l⦌ from SSet.yonedaEquiv τ) - f.app _ a)) :
    ∃ (L : Δ[l] ⟶ setOf A) (G : Δ[l] ⊗ Δ[1] ⟶ setOf B),
      ∂Δ[l].ι ≫ L = σ ∧ SSet.ι₀ ≫ G = τ ∧ SSet.ι₁ ≫ G = L ≫ setMap f ∧
        ∂Δ[l].ι ▷ Δ[1] ≫ G = fst _ _ ≫ σ ≫ setMap f := by
  obtain ⟨e, he₀, he⟩ := hb
  let E := prismContraction l ≫ SSet.yonedaEquiv (X := setOf B).symm e
  refine ⟨_, subHom (fst _ _ ≫ τ) E, ha, ?_, ?_, ?_⟩
  · rw [comp_subHom, ι₀_fst_assoc]
    refine subHom_zero _ fun d x => ?_
    exact prismContraction_eq_zero he _ (Or.inl fun t => rfl)
  · rw [comp_subHom, ι₁_fst_assoc, ← Category.assoc, ι₁_prismContraction]
    refine yonedaEquiv.injective ?_
    change groupValue τ _ (stdSimplex.objEquiv.symm (𝟙 _)) -
      groupValue (stdSimplex.δ 0 ≫ SSet.yonedaEquiv (X := setOf B).symm e) _
        (stdSimplex.objEquiv.symm (𝟙 _)) = _
    have h₁ : groupValue (stdSimplex.δ 0 ≫ SSet.yonedaEquiv (X := setOf B).symm e) _
        (stdSimplex.objEquiv.symm (𝟙 ⦋l⦌)) = B.δ 0 e :=
      ((stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv (X := setOf B).symm e) 0).trans
        (congrArg _ (Equiv.apply_symm_apply _ _)) :)
    have h₂ : SSet.yonedaEquiv (SSet.yonedaEquiv (X := setOf A).symm a ≫ setMap f) =
        f.app _ a :=
      (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
    refine (congrArg (_ - ·) (h₁.trans he₀)).trans (Eq.trans ?_ h₂.symm)
    exact sub_sub_cancel _ _
  · rw [comp_subHom, whiskerRight_fst_assoc, ← hσ]
    refine subHom_zero _ fun d x => ?_
    refine prismContraction_eq_zero he _ (Or.inr ?_)
    have h : ¬Function.Surjective (stdSimplex.asOrderHom x.1.1) := x.1.2
    rw [Function.Surjective, not_forall] at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, fun t ht => hv ⟨t, ht⟩⟩

/-- **A homomorphism bijective on classes is a weak equivalence.** -/
theorem isWeakEquivalence_setMap_of_classes
    (hinj : ∀ (m : ℕ) (a : A _⦋m⦌), HasNoFaces (A := A) a →
      Bounds (A := B) (f.app _ a) → Bounds (A := A) a)
    (hsurj : ∀ (m : ℕ) (b : B _⦋m⦌), HasNoFaces (A := B) b →
      ∃ a : A _⦋m⦌, HasNoFaces (A := A) a ∧ Bounds (A := B) (b - f.app _ a)) :
    HigherCat.IsWeakEquivalence (setMap f) := by
  have := kanComplex_simplicialAddCommGrp A
  have := kanComplex_simplicialAddCommGrp B
  refine CobordismProgram.KanLifts.isWeakEquivalence_of_lifts _ fun l σ τ hσ => ?_
  obtain _ | m := l
  · obtain ⟨a, -, ha⟩ := hsurj 0 (yonedaEquiv τ) trivial
    exact exists_lift_of_bounds f τ hσ a boundary.hom_ext₀ ha
  · let x : Fin (m + 2) → A _⦋m⦌ := fun j => yonedaEquiv (boundary.ι j ≫ σ)
    have hx : IsSphere (A := A) x := isSphere_of_boundary σ
    let t : B _⦋m + 1⦌ := yonedaEquiv τ
    have ht (j : Fin (m + 2)) : B.δ j t = f.app _ (x j) := by
      have h := congrArg (fun v => yonedaEquiv (boundary.ι j ≫ v)) hσ
      simp only [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] at h
      exact h.symm
    obtain ⟨y, hy⟩ := exists_horn_eq (hx.isHorn 0)
    obtain ⟨w, hw₀, hw⟩ := hinj m _ (hasNoFaces_sub hx hy) (⟨t - f.app _ y, by
      rw [map_sub, ht, δ_map, map_sub], fun j => by
      rw [map_sub, ht, δ_map, hy _ (Fin.succ_ne_zero j), sub_self]⟩)
    have hyw (j : Fin (m + 2)) : A.δ j (y + w) = x j := by
      rw [map_add]
      induction j using Fin.cases with
      | zero => rw [hw₀, add_sub_cancel]
      | succ j => rw [hw, add_zero, hy _ (Fin.succ_ne_zero j)]
    obtain ⟨a₁, ha₁, hb⟩ := hsurj (m + 1) (t - f.app _ (y + w))
      (show ∀ j, _ = _ from fun j => by rw [map_sub, ht, δ_map, hyw, sub_self])
    refine exists_lift_of_bounds f τ hσ (y + w + a₁) (boundary.hom_ext fun j => ?_) ?_
    · refine yonedaEquiv.injective ?_
      rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (map_add (A.δ j).hom _ _).trans (by rw [hyw, ha₁, add_zero])
    · rw [map_add, ← sub_sub]
      exact hb

end InfinityCat.RelativeNerve
