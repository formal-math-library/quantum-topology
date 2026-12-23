import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare
import Canon.Lemmas.FoundationalLemmas.Spectrification.GridStages
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Extension of diagrams from `Q_n` to the grid

A family of diagrams on `Q_{k+1}` extends to `Q_k` by a pullback square at `(k, k)`: joining with
the square turns the extension into one of families of squares over families of cospans. Going
down from `n` through all the stages, a diagram on the grid with pullback squares below `n` is
final over restriction to the stage `n`, and in a quasicategory whose opposite has finite colimits
every diagram on the stage extends to one.

## Main results

* `FoundationalLemmas.Spectrification.isFinalOver_pre_belowStage`: pullback squares below `n` give
  finality.
* `FoundationalLemmas.Spectrification.exists_hasPullbackSquaresBelow`: every diagram on the stage
  extends.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace FoundationalLemmas.Spectrification

open SSet

variable {C : SSet.{u}}

/-- Maps to a stage are determined by the vertices of their values. -/
theorem stageHom_ext {Y : SSet.{u}} {k : ℤ} {φ ψ : Y ⟶ (belowStage.{u} k : SSet.{u})}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (y : Y.obj d) (i : Fin (d.unop.len + 1)),
      ((φ.app d y).1.obj i).down = ((ψ.app d y).1.obj i).down) : φ = ψ :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y =>
    Subtype.ext (gridChain_ext (h d y)))

/-- Away from the corner `(k, k)` joining with the square forgets one of its coordinates. -/
theorem stagePush_degenerate {k : ℤ} (x : (belowStage.{u} k : SSet.{u}) _⦋0⦌)
    (hx : (x.1.obj 0).down ≠ (k, k)) :
    (lift (const x) (𝟙 _) ≫ stagePush k = fst (Δ[1] : SSet.{u}) Δ[1] ≫
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ lift (const x) (𝟙 _) ≫ stagePush k) ∨
    lift (const x) (𝟙 _) ≫ stagePush k = snd (Δ[1] : SSet.{u}) Δ[1] ≫
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ lift (const x) (𝟙 _) ≫ stagePush k := by
  have key : ∀ p : ℤ × ℤ, p ≠ (k, k) → (∀ i j, pushPoint k p i j = pushPoint k p i 0) ∨
      ∀ i j, pushPoint k p i j = pushPoint k p 0 j := by
    rintro ⟨p, q⟩ hpq
    by_cases h : (k, k) ≤ (p, q)
    · obtain ⟨h₁, h₂⟩ := Prod.mk_le_mk.1 h
      have : k + 1 ≤ q ∨ k + 1 ≤ p := by
        by_contra hc
        exact hpq (Prod.ext (show p = k by omega) (show q = k by omega))
      refine this.imp (fun h' i j => ?_) (fun h' i j => ?_)
      · have hj : (j : ℤ) ≤ 1 := by omega
        simp only [pushPoint, if_pos h]
        exact Prod.ext rfl ((sup_eq_left.2 (show k + (j : ℤ) ≤ q by omega)).trans
          (sup_eq_left.2 (show k + ((0 : Fin 2) : ℤ) ≤ q by simp; omega)).symm)
      · have hi : (i : ℤ) ≤ 1 := by omega
        simp only [pushPoint, if_pos h]
        exact Prod.ext ((sup_eq_left.2 (show k + (i : ℤ) ≤ p by omega)).trans
          (sup_eq_left.2 (show k + ((0 : Fin 2) : ℤ) ≤ p by simp; omega)).symm) rfl
    · exact Or.inl fun i j => by simp only [pushPoint, if_neg h]
  exact (key _ hx).imp (fun h => stageHom_ext fun d s i => h _ _)
    fun h => stageHom_ext fun d s i => h _ _

variable [Quasicategory C]

/-- **One step.**  A map given on a part of `Q_k × T` that contains `Q_{k+1} × T` and all
vertices, and is closed under joining with the square, extends when the square at `(k, k)` over
the last vertex of each simplex outside is a pullback square. -/
theorem exists_extension_step {k : ℤ} {T : SSet.{u}}
    (A : ((belowStage.{u} k : SSet.{u}) ⊗ T).Subcomplex)
    (hstage : ∀ (d : SimplexCategoryᵒᵖ) (x : ((belowStage.{u} k : SSet.{u}) ⊗ T : SSet.{u}).obj d),
      x.1.1 ∈ (belowStage (k + 1)).obj d → x ∈ A.obj d)
    (hpush : ∀ (d : SimplexCategoryᵒᵖ) (x : ((belowStage.{u} k : SSet.{u}) ⊗ T : SSet.{u}).obj d)
      (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d), x ∈ A.obj d →
        (((stagePush k).app d (x.1, s), x.2) :
          ((belowStage.{u} k : SSet.{u}) ⊗ T : SSet.{u}).obj d) ∈ A.obj d)
    (hvert : ∀ v, v ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ C)
    (hsq : ∀ (m : ℕ) (b : ((belowStage.{u} k : SSet.{u}) ⊗ T : SSet.{u}) _⦋m + 1⦌),
      b ∉ A.obj (op ⦋m + 1⦌) →
        ∀ g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u}),
          g ≫ A.ι = lift (stageSquare k)
            (const (T.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.2)) →
          IsPullbackSquare ((unitSquareTriangle 0 1).map (g ≫ f))
            ((unitSquareTriangle 1 0).map (g ≫ f))) :
    ∃ F : (belowStage.{u} k : SSet.{u}) ⊗ T ⟶ C, A.ι ≫ F = f := by
  let R : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (A : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (lift (lift (snd _ _ ≫ A.ι ≫ fst _ _) (fst _ _) ≫ stagePush k)
      (snd _ _ ≫ A.ι ≫ snd _ _)) (by
        rintro d _ ⟨⟨s, x⟩, rfl⟩
        exact hpush d x.1 s x.2)
  let Rc : (squareCospan : SSet.{u}) ⊗ ((belowStage.{u} k : SSet.{u}) ⊗ T) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (lift (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ squareCospan.ι) ≫ stagePush k)
      (snd _ _ ≫ snd _ _)) (by
        rintro d _ ⟨⟨s, x⟩, rfl⟩
        refine hstage d _ fun i => ?_
        refine pushPoint_mem (x.1.2 i) (le_add_of_nonneg_right zero_le_one) le_rfl _ _ ?_
        exact Or.inr (Or.inr (s.2.imp (fun h => h i) fun h => h i)))
  obtain ⟨l, hl, -⟩ := IsFinalOver.exists_extension (π := (pre squareCospan.ι).app C) A hvert
    (curry (R ≫ f)) (curry (Rc ≫ f)) (MonoidalClosed.uncurry_injective (by
      rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ f) ?_
      rw [← cancel_mono A.ι]
      rfl))
    fun m b _ hb => by
      let a : (A : SSet.{u}) _⦋0⦌ :=
        ⟨((belowStage.{u} k : SSet.{u}) ⊗ T : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b, hvert _⟩
      let g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (A : SSet.{u}) := lift (𝟙 _) (const a) ≫ R
      have hga : g ≫ A.ι = lift (lift (const a.1.1) (𝟙 _) ≫ stagePush k) (const a.1.2) := by
        refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
        rfl
      have hg : IsPullbackSquare ((unitSquareTriangle 0 1).map (g ≫ f))
          ((unitSquareTriangle 1 0).map (g ≫ f)) := by
        by_cases hp : (a.1.1.1.obj 0).down = (k, k)
        · refine hsq m b hb g (hga.trans ?_)
          have hc : a.1.1 = stageCorner k := Subtype.ext (gridChain_ext fun i => by
            rw [Subsingleton.elim (α := Fin 1) i 0]
            exact hp)
          rw [hc]
          rfl
        rcases stagePush_degenerate a.1.1 hp with h | h
        · have hg' : g = fst _ _ ≫
              lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ g := by
            rw [← cancel_mono A.ι]
            simp only [Category.assoc]
            rw [hga, comp_lift, comp_lift, comp_const, comp_const]
            exact congrArg (lift · _) h
          rw [hg', Category.assoc]
          exact isPullbackSquare_fst _
        · have hg' : g = snd _ _ ≫
              lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ g := by
            rw [← cancel_mono A.ι]
            simp only [Category.assoc]
            rw [hga, comp_lift, comp_lift, comp_const, comp_const]
            exact congrArg (lift · _) h
          rw [hg', Category.assoc]
          exact isPullbackSquare_snd _
      convert isFinalOver_pre_squareCospan _ hg using 1
      refine (Equiv.symm_apply_eq _).1 ((homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).trans ?_)
      rw [MonoidalClosed.uncurry_curry, Category.assoc]
  refine ⟨lift (const (unitSquareVertex 0 0)) (𝟙 _) ≫ uncurry l, ?_⟩
  have hl' := congrArg uncurry hl
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at hl'
  have h : A.ι ≫ lift (const (unitSquareVertex 0 0)) (𝟙 _) =
      lift (const (unitSquareVertex 0 0)) (𝟙 _) ≫ _ ◁ A.ι := by
    rw [comp_lift, lift_whiskerLeft, comp_const, Category.comp_id, Category.id_comp]
  rw [← Category.assoc, h, Category.assoc, hl', ← Category.assoc]
  convert Category.id_comp f using 2
  rw [← cancel_mono A.ι]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Prod.ext (Subtype.ext (gridChain_ext fun i => pushPoint_zero k _)) rfl

/-- The inclusion of a stage into a lower one. -/
abbrev stageInclusion {k m : ℤ} (h : k ≤ m) :
    (belowStage.{u} m : SSet.{u}) ⟶ (belowStage.{u} k : SSet.{u}) :=
  Subcomplex.homOfLE (belowStage_antitone h)

/-- A diagram on `Q_k` with a pullback square at `(k, k)` is final over its restriction to
`Q_{k+1}`. -/
theorem isFinalOver_pre_step {k m : ℤ} (hm : k + 1 = m) (w : (belowStage.{u} k : SSet.{u}) ⟶ C)
    (hw : IsPullbackSquare ((unitSquareTriangle 0 1).map (stageSquare k ≫ w))
      ((unitSquareTriangle 1 0).map (stageSquare k ≫ w))) :
    IsFinalOver ((pre (stageInclusion.{u} (show k ≤ m by omega))).app C)
      (homVertexEquiv _ C w) := by
  subst hm
  intro n σ τ hστ hlast
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let B : SSet.{u} := (belowStage.{u} k : SSet.{u}) ⊗ Δ[n + 1]
  let P₁ : B.Subcomplex := (belowStage (k + 1)).preimage (fst _ _ ≫ (belowStage k).ι)
  let P₂ : B.Subcomplex := D.preimage (snd _ _)
  let f₁ : (P₁ : SSet.{u}) ⟶ C :=
    lift (Subcomplex.lift (P₁.ι ≫ fst _ _ ≫ (belowStage k).ι) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)) (P₁.ι ≫ snd _ _) ≫ uncurry τ
  let f₂ : (P₂ : SSet.{u}) ⟶ C :=
    lift (P₂.ι ≫ fst _ _) (Subcomplex.lift (P₂.ι ≫ snd _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)) ≫ uncurry σ
  have e := congrArg uncurry hστ
  rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left] at e
  obtain ⟨f, hf₁, hf₂⟩ := exists_glue P₁ P₂ (P₁ ⊔ P₂) le_rfl f₁ f₂ fun d x h₁ h₂ =>
    (congrArg (fun φ => φ.app d (⟨x.1.1, h₁⟩, ⟨x.2, h₂⟩)) e).symm
  have hvert : ∀ v, v ∈ (P₁ ⊔ P₂).obj (op ⦋0⦌) := fun v => Or.inr (by
    change v.2 ∈ D.obj _
    simp [D, boundary_obj_eq_univ])
  obtain ⟨F, hF⟩ := exists_extension_step (P₁ ⊔ P₂) (fun d x hx => Or.inl hx) (by
      rintro d x s (hx | hx)
      · exact Or.inl fun i => pushPoint_mem (x.1.2 i) (by omega) le_rfl _ _
          ((hx i).imp id Or.inl)
      · exact Or.inr hx)
    hvert f (fun m b hb g hg => by
      obtain ⟨i, hi⟩ := not_not.1 (fun h => hb (Or.inr h)) (Fin.last _)
      have ht : (Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.2 =
            (boundaryVertex n (Fin.last _)).1 := SSet.stdSimplex.ext _ _ fun _ =>
        le_antisymm (Fin.le_last _)
          (hi.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)))
      rw [ht] at hg
      suffices hgf : g ≫ f = stageSquare k ≫ w by rwa [hgf]
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
      have hs : ((stageSquare k).app d s,
          (const (boundaryVertex n (Fin.last _)).1 : _ ⟶ Δ[n + 1]).app d s) ∈ (P₁ ⊔ P₂).obj d :=
        Or.inr (D.map _ (boundaryVertex n (Fin.last _)).2)
      refine Eq.trans (congrArg (f.app d) (Subtype.ext (a2 := ⟨_, hs⟩)
        (congrArg (fun φ => φ.app d s) hg))) ?_
      refine (hf₂ d _ _ (D.map _ (boundaryVertex n (Fin.last _)).2)).trans ?_
      rw [← (homVertexEquiv _ C).symm_apply_apply w, ← hlast,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      rfl)
  refine ⟨curry F, MonoidalClosed.uncurry_injective ?_, MonoidalClosed.uncurry_injective ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    exact (congrArg (fun φ => φ.app d ⟨(x, t.1), Or.inr t.2⟩) hF).trans
      (hf₂ d _ _ t.2)
  · rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    exact (congrArg (fun φ => φ.app d ⟨(⟨x.1, belowStage_antitone (by omega) _ x.2⟩, t),
      Or.inl x.2⟩) hF).trans (hf₁ d _ _ x.2)

omit [Quasicategory C] in
/-- Compatible maps on the members of an increasing union glue. -/
theorem exists_desc_of_monotone {X : SSet.{u}} (A : ℕ → X.Subcomplex) (hA : Monotone A)
    (hcov : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d), ∃ j, x ∈ (A j).obj d)
    (f : ∀ j, (A j : SSet.{u}) ⟶ C)
    (hf : ∀ j, Subcomplex.homOfLE (hA j.le_succ) ≫ f (j + 1) = f j) :
    ∃ F : X ⟶ C, ∀ j, (A j).ι ≫ F = f j := by
  have key : ∀ {i j : ℕ}, i ≤ j → ∀ {d : SimplexCategoryᵒᵖ} (x : X.obj d)
      (hi : x ∈ (A i).obj d) (hj : x ∈ (A j).obj d),
      (f j).app d ⟨x, hj⟩ = (f i).app d ⟨x, hi⟩ := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ _ => rfl
    | succ j hij ih =>
      intro d x hi hj
      exact (congrArg (fun φ => φ.app d ⟨x, hA hij _ hi⟩) (hf j)).trans (ih x hi _)
  have key' : ∀ (i j : ℕ) {d : SimplexCategoryᵒᵖ} (x : X.obj d)
      (hi : x ∈ (A i).obj d) (hj : x ∈ (A j).obj d),
      (f j).app d ⟨x, hj⟩ = (f i).app d ⟨x, hi⟩ := fun i j _ x hi hj =>
    (le_total i j).elim (fun h => key h x hi hj) fun h => (key h x hj hi).symm
  choose J hJ using hcov
  refine ⟨{ app := fun d => ↾fun x => (f (J d x)).app d ⟨x, hJ d x⟩
            naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => ?_ },
    fun j => NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      key' j (J d x.1) x.1 x.2 _)⟩
  exact (key' (J d x) (J d' _) _ ((A (J d x)).map φ (hJ d x)) _).trans
    (NatTrans.naturality_apply (f (J d x)) φ ⟨x, hJ d x⟩)

/-- A diagram on `Q_{k+1}` extends to `Q_k` by a pullback square at `(k, k)`. -/
theorem exists_extension_step_square {k m : ℤ} (hm : k + 1 = m) (hC : HasFiniteColimits C.op)
    (τ : (belowStage.{u} m : SSet.{u}) ⟶ C) :
    ∃ w : (belowStage.{u} k : SSet.{u}) ⟶ C,
      stageInclusion (show k ≤ m by omega) ≫ w = τ ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map (stageSquare k ≫ w))
        ((unitSquareTriangle 1 0).map (stageSquare k ≫ w)) := by
  subst hm
  let c : (squareCospan : SSet.{u}) ⟶ (belowStage.{u} (k + 1) : SSet.{u}) :=
    Subcomplex.lift (squareCospan.ι ≫ squareMap k) (by
      rintro d _ ⟨s, rfl⟩ i
      refine pushPoint_mem ((stageCorner.{u} k).2 0) (le_add_of_nonneg_right zero_le_one) le_rfl
        _ _ ?_
      exact Or.inr (Or.inr (s.2.imp (fun h => h i) fun h => h i)))
  obtain ⟨z, hz, hzsq⟩ := exists_pullbackSquare_extension hC (c ≫ τ)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let B : SSet.{u} := (belowStage.{u} k : SSet.{u}) ⊗ Δ[0]
  let j : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B := lift (stageSquare k) (const pt)
  have hj : ∀ (d : SimplexCategoryᵒᵖ) (s t : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d),
      j.app d s = j.app d t → s = t := fun d s t h => by
    have h' : ∀ i, (((stageSquare k).app d s).1.obj i).down =
        (((stageSquare k).app d t).1.obj i).down := fun i =>
      congrArg (fun x : B.obj d => (x.1.1.obj i).down) h
    simp only [stageSquare_obj, Prod.mk.injEq, add_right_inj, Int.natCast_inj, Fin.val_inj] at h'
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => (h' i).1) (SSet.stdSimplex.ext _ _ fun i =>
        (h' i).2)
  have : ∀ d, Mono (j.app d) := fun d => (mono_iff_injective _).2 fun s t => hj d s t
  have : Mono j := NatTrans.mono_of_mono_app j
  let P₁ : B.Subcomplex := (belowStage (k + 1)).preimage (fst _ _ ≫ (belowStage k).ι)
  let P₂ : B.Subcomplex := Subcomplex.range j
  let f₁ : (P₁ : SSet.{u}) ⟶ C := Subcomplex.lift (P₁.ι ≫ fst _ _ ≫ (belowStage k).ι) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2) ≫ τ
  have hf₂ : ∀ (d : SimplexCategoryᵒᵖ) (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d)
      (h : j.app d s ∈ P₂.obj d),
      (inv (Subcomplex.toRange j) ≫ z).app d ⟨j.app d s, h⟩ = z.app d s := fun d s h =>
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d s)
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange j) z)
  obtain ⟨f, hf₁, hf⟩ := exists_glue P₁ P₂ (P₁ ⊔ P₂) le_rfl f₁ (inv (Subcomplex.toRange j) ≫ z)
    (by
      rintro d _ h₁ ⟨s, rfl⟩
      refine Eq.trans ?_ (hf₂ d s _).symm
      have hs : s ∈ squareCospan.obj d := by
        by_contra hs
        obtain ⟨ha, hb⟩ := not_or.1 hs
        obtain ⟨i, hi⟩ := not_forall.1 ha
        obtain ⟨l, hl⟩ := not_forall.1 hb
        have key : ∀ a a' : Fin 2, a ≠ 1 → a' ≤ a → a' = 0 := by decide
        have h0 : stdSimplex.asOrderHom s.1 0 = 0 ∧ stdSimplex.asOrderHom s.2 0 = 0 :=
          ⟨key _ _ hi ((stdSimplex.asOrderHom s.1).monotone (Fin.zero_le i)),
            key _ _ hl ((stdSimplex.asOrderHom s.2).monotone (Fin.zero_le l))⟩
        have h' := h₁ 0
        simp only [j, NatTrans.comp_app] at h'
        change (((stageSquare k).app d s).1.obj 0).down.1 ≠
            (((stageSquare k).app d s).1.obj 0).down.2 ∨
          k + 1 ≤ (((stageSquare k).app d s).1.obj 0).down.1 at h'
        rw [stageSquare_obj, h0.1, h0.2] at h'
        simp at h'
      exact (congrArg (fun φ => φ.app d ⟨s, hs⟩) hz).symm)
  obtain ⟨F, hF⟩ := exists_extension_step (P₁ ⊔ P₂) (fun d x hx => Or.inl hx) (by
      rintro d x s (hx | ⟨t, rfl⟩)
      · exact Or.inl fun i => pushPoint_mem (x.1.2 i) (le_add_of_nonneg_right zero_le_one) le_rfl
          _ _ ((hx i).imp id Or.inl)
      · refine Or.inr ⟨((lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ mapOfPair maxHom).app d
          (t, s), (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ mapOfPair maxHom).app d (t, s)),
          Prod.ext (Subtype.ext (gridChain_ext fun i => ?_)) rfl⟩
        have key : ∀ a b a' b' : Fin 2, pushPoint k (k + a, k + b) a' b' =
            (k + ((max a a' : Fin 2) : ℤ), k + ((max b b' : Fin 2) : ℤ)) := fun a b a' b' => by
          rw [pushPoint, if_pos (Prod.mk_le_mk.2 ⟨by omega, by omega⟩), Prod.mk_sup_mk]
          refine Prod.ext ?_ ?_ <;> (simp only [Fin.coe_max]; push_cast; omega)
        refine (stageSquare_obj k _ i).trans (Eq.trans ?_ (stagePush_obj k _ i).symm)
        exact ((congrArg (pushPoint k · _ _) (stageSquare_obj k t i)).trans (key _ _ _ _)).symm)
    (fun v => by
      by_cases hv : (v.1.1.obj 0).down = (k, k)
      · refine Or.inr ⟨unitSquareVertex 0 0,
          Prod.ext (Subtype.ext (gridChain_ext fun i => ?_))
            (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)⟩
        rw [Subsingleton.elim (α := Fin 1) i 0, hv]
        exact (stageSquare_obj k _ 0).trans (Prod.ext (add_zero k) (add_zero k))
      · refine Or.inl fun i => ?_
        change (v.1.1.obj i).down.1 ≠ (v.1.1.obj i).down.2 ∨ k + 1 ≤ (v.1.1.obj i).down.1
        have hi : (v.1.1.obj i).down ≠ (k, k) := by
          rwa [Subsingleton.elim (α := Fin 1) i 0]
        by_cases hd : (v.1.1.obj i).down.1 = (v.1.1.obj i).down.2
        · refine Or.inr ?_
          have h' := (v.1.2 i).resolve_left (not_not.2 hd)
          by_contra hk
          exact hi (Prod.ext (show (v.1.1.obj i).down.1 = k by omega)
            (show (v.1.1.obj i).down.2 = k by omega))
        · exact Or.inl hd)
    f fun m b _ g hg => by
      suffices hgf : g ≫ f = z by rwa [hgf]
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
      have hgs : (g.app d s).1 = j.app d s := by
        change (g ≫ (P₁ ⊔ P₂ : B.Subcomplex).ι).app d s = j.app d s
        rw [hg]
        exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
      refine (congrArg (f.app d) (Subtype.ext (a2 := ⟨j.app d s, Or.inr ⟨s, rfl⟩⟩) hgs)).trans ?_
      exact (hf d _ _ ⟨s, rfl⟩).trans (hf₂ d s _)
  refine ⟨lift (𝟙 _) (const pt) ≫ F, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    let y : B.obj d := (⟨x.1, belowStage_antitone (show k ≤ k + 1 by omega) _ x.2⟩,
      (const pt : (belowStage.{u} (k + 1) : SSet.{u}) ⟶ Δ[0]).app d x)
    have hy : y ∈ (P₁ ⊔ P₂).obj d := Or.inl x.2
    exact (congrArg (fun φ : (P₁ ⊔ P₂ : B.Subcomplex).toSSet ⟶ C => φ.app d ⟨y, hy⟩) hF).trans
      (hf₁ d y hy x.2)
  · suffices e : stageSquare k ≫ lift (𝟙 _) (const pt) ≫ F = z by rwa [e]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact (congrArg (fun φ => φ.app d ⟨j.app d s, Or.inr ⟨s, rfl⟩⟩) hF).trans
      ((hf d _ _ ⟨s, rfl⟩).trans (hf₂ d s _))

/-- **A diagram on the grid with pullback squares below `n` is final over its restriction to the
stage `n`.** -/
theorem isFinalOver_pre_belowStage {n : ℤ} (Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C)
    (hZ : HasPullbackSquaresBelow n Z) :
    IsFinalOver ((pre (belowStage.{u} n).ι).app C) (homVertexEquiv _ C Z) := by
  intro m σ τ hστ hlast
  let D : (Δ[m + 1] : SSet.{u}).Subcomplex := ∂Δ[m + 1]
  let Good (j : ℕ) : Type u :=
    {l : Δ[m + 1] ⟶ (ihom (belowStage.{u} (n - j) : SSet.{u})).obj C //
      D.ι ≫ l = σ ≫ (pre (belowStage.{u} (n - j)).ι).app C}
  have hnext : ∀ (j : ℕ) (l : Good j), ∃ l' : Good (j + 1),
      l'.1 ≫ (pre (stageInclusion (show n - (j + 1 : ℕ) ≤ n - j by omega))).app C = l.1 := by
    intro j l
    obtain ⟨l', h₁, h₂⟩ := isFinalOver_pre_step (show n - (j + 1 : ℕ) + 1 = n - j by omega)
      ((belowStage.{u} (n - (j + 1 : ℕ))).ι ≫ Z)
      (by rw [← Category.assoc]; exact hZ _ (by omega)) m
      (σ ≫ (pre (belowStage.{u} (n - (j + 1 : ℕ))).ι).app C) l.1
      (by rw [Category.assoc, ← pre_app_comp, Subcomplex.homOfLE_ι]; exact l.2.symm)
      ((congrArg (((pre (belowStage.{u} (n - (j + 1 : ℕ))).ι).app C).app (op ⦋0⦌)) hlast).trans
        (pre_app_homVertexEquiv (belowStage.{u} (n - (j + 1 : ℕ))).ι Z))
    exact ⟨⟨l', h₁⟩, h₂⟩
  choose next hnext using hnext
  let l : ∀ j, Good j := fun j => Nat.rec
    ⟨τ ≫ (pre (stageInclusion (show n ≤ n - (0 : ℕ) by omega))).app C, by
      rw [← Category.assoc, ← hστ, Category.assoc, ← pre_app_comp, Subcomplex.homOfLE_ι]⟩
    next j
  let A (j : ℕ) : (nerve (ULift.{u} (ℤ × ℤ)) ⊗ Δ[m + 1] : SSet.{u}).Subcomplex :=
    (belowStage.{u} (n - j)).preimage (fst _ _)
  obtain ⟨U, hU⟩ := exists_desc_of_monotone A
    (fun i j h => fun d x hx => belowStage_antitone (show n - (j : ℤ) ≤ n - i by omega) _ hx)
    (fun d x => exists_mem_belowStage n x.1)
    (fun j => lift (Subcomplex.lift ((A j).ι ≫ fst _ _) (by
        rintro d _ ⟨x, rfl⟩
        exact x.2)) ((A j).ι ≫ snd _ _) ≫ uncurry (l j).1)
    fun j => by
      have e := congrArg uncurry (hnext j (l j))
      rw [uncurry_comp_pre] at e
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
      exact congrArg (fun φ => φ.app d (⟨x.1.1, x.2⟩, x.1.2)) e
  refine ⟨curry U, MonoidalClosed.uncurry_injective ?_, MonoidalClosed.uncurry_injective ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    obtain ⟨j, hj⟩ := exists_mem_belowStage n x
    have e := congrArg uncurry (l j).2
    rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left] at e
    exact (congrArg (fun φ => φ.app d ⟨(x, t.1), hj⟩) (hU j)).trans
      (congrArg (fun φ => φ.app d (⟨x, hj⟩, t)) e)
  · rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    refine (congrArg (fun φ => φ.app d
      ⟨(x.1, t), belowStage_antitone (show n - (0 : ℕ) ≤ n by omega) _ x.2⟩) (hU 0)).trans ?_
    exact congrArg (fun φ => φ.app d (⟨x.1, belowStage_antitone (by omega) _ x.2⟩, t))
      (uncurry_comp_pre (stageInclusion (show n ≤ n - (0 : ℕ) by omega)) τ)

/-- **Every diagram on the stage `n` extends to the grid with pullback squares below `n`**, when
the opposite of the quasicategory has finite colimits. -/
theorem exists_hasPullbackSquaresBelow (hC : HasFiniteColimits C.op) {n : ℤ}
    (τ : (belowStage.{u} n : SSet.{u}) ⟶ C) :
    ∃ Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C,
      (belowStage n).ι ≫ Z = τ ∧ HasPullbackSquaresBelow n Z := by
  choose next hnext hsquare using fun (j : ℕ) (w : (belowStage.{u} (n - j) : SSet.{u}) ⟶ C) =>
    exists_extension_step_square (show n - (j + 1 : ℕ) + 1 = n - j by omega) hC w
  let w : ∀ j : ℕ, (belowStage.{u} (n - j) : SSet.{u}) ⟶ C := fun j =>
    Nat.rec (stageInclusion (show n ≤ n - (0 : ℕ) by omega) ≫ τ) next j
  obtain ⟨Z, hZ⟩ := exists_desc_of_monotone (fun j => belowStage.{u} (n - (j : ℕ)))
    (fun i j h => belowStage_antitone (show n - (j : ℤ) ≤ n - i by omega))
    (fun d x => exists_mem_belowStage n x) w fun j => hnext j (w j)
  refine ⟨Z, ?_, fun k hk => ?_⟩
  · rw [← Subcomplex.homOfLE_ι (belowStage_antitone (show n - (0 : ℕ) ≤ n by omega)),
      Category.assoc, hZ 0]
    change stageInclusion (show n - (0 : ℕ) ≤ n by omega) ≫
      stageInclusion (show n ≤ n - (0 : ℕ) by omega) ≫ τ = τ
    rw [← Category.assoc]
    convert Category.id_comp τ
    rfl
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = n - (j + 1 : ℕ) := ⟨(n - k - 1).toNat, by omega⟩
    have h := hsquare j (w j)
    rw [show next j (w j) = (belowStage.{u} (n - (j + 1 : ℕ))).ι ≫ Z from (hZ (j + 1)).symm,
      ← Category.assoc] at h
    exact h

end FoundationalLemmas.Spectrification
