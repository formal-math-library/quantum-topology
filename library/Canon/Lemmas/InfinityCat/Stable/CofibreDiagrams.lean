import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource

/-!
# Cofibre diagrams of arrows

The cofibre diagrams `X ⟶ Y ⟶ 0`, `0' ⟶ Z ⟶ W` of a stable ∞-category form a full simplicial
subset of its diagrams on the rectangle, and restriction to the first arrow `X ⟶ Y` is a trivial
fibration: diagrams on the rim extend over every extension of their first arrow, zero objects
being final, and cofibre diagrams are initial over their rims (Lurie, *Higher algebra*,
Remark 1.1.1.7 and Definition 1.1.2.11).  So every arrow, and every map of arrows, has a cofibre
diagram.

## Main definitions and results

* `InfinityCat.cofibreDiagrams C`: the cofibre diagrams.
* `InfinityCat.firstArrow C`: the restriction to the first arrow.
* `InfinityCat.hasLiftingProperty_firstArrow`: it is a trivial fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The first arrow of the rectangle. -/
def topLeftEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.δ (2 : Fin 3)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The cofibre diagrams of a simplicial set. -/
def cofibreDiagrams (C : SSet.{u}) : ((ihom ((Δ[2] : SSet.{u}) ⊗ Δ[1])).obj C).Subcomplex :=
  fullSubcomplex _ {F | IsCofiberDiagram (homOfVertex F)}

/-- The first arrow of a cofibre diagram. -/
def firstArrow (C : SSet.{u}) : (cofibreDiagrams C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  (cofibreDiagrams C).ι ≫ (MonoidalClosed.pre topLeftEdge).app C

/-- The first arrow, as a simplicial subset of the rim. -/
def rimFirstArrow : (rectangleRim.{u} : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.1.1 l ≠ 2 ∧ stdSimplex.asOrderHom x.1.2 l = 0}
  map φ _ hx l := hx (φ.unop.toOrderHom l)

/-- The first arrow goes onto its part of the rim. -/
def toRimFirstArrow : (Δ[1] : SSet.{u}) ⟶ (rimFirstArrow.{u} : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.lift topLeftEdge (by
      rintro d _ ⟨x, rfl⟩
      exact Or.inl fun _ => rfl))
    (by
      rintro d _ ⟨x, rfl⟩
      exact fun l => ⟨Fin.succAbove_ne (2 : Fin 3) _, rfl⟩)

/-- The part of the rim is read on the interval. -/
def ofRimFirstArrow : (rimFirstArrow.{u} : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  rimFirstArrow.ι ≫ rectangleRim.ι ≫ columnRetraction 2 ≫ fst _ _

/-- Reading back the first arrow gives it. -/
theorem toRim_ofRimFirstArrow : toRimFirstArrow.{u} ≫ ofRimFirstArrow = 𝟙 _ := by
  ext d x
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  exact (by decide : ∀ a : Fin 2, (![0, 1, 1] ((2 : Fin 3).succAbove a) : Fin 2) = a) _

/-- The part of the rim is the first arrow. -/
theorem ofRimFirstArrow_topLeftEdge :
    ofRimFirstArrow.{u} ≫ topLeftEdge = rimFirstArrow.ι ≫ rectangleRim.ι := by
  ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
  · exact (by decide : ∀ a : Fin 3, a ≠ 2 → (2 : Fin 3).succAbove (![0, 1, 1] a : Fin 2) = a) _
      (x.2 l).1
  · exact (x.2 l).2.symm

variable [Quasicategory C]

omit [Quasicategory C] in
/-- A cofibre diagram is read from its vertex. -/
theorem isCofiberDiagram_of_mem (F : (cofibreDiagrams C : SSet.{u}) _⦋0⦌) :
    IsCofiberDiagram (homOfVertex F.1) :=
  (vertex_mem_fullSubcomplex_iff _).1 F.2

/-- Families of cofibre diagrams extend over every extension of their first arrows. -/
theorem isInitialOver_firstArrow (x : (cofibreDiagrams C : SSet.{u}) _⦋0⦌) :
    IsInitialOver (firstArrow C) x := by
  intro n σ t w _
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let σ' := σ ≫ (cofibreDiagrams C).ι
  have hmem : ∀ y : (D : SSet.{u}) _⦋0⦌, IsCofiberDiagram (homOfVertex (σ'.app _ y)) :=
    fun y => isCofiberDiagram_of_mem (σ.app _ y)
  let S' := rimFirstArrow.{u}
  obtain ⟨f₀, h₀₁, h₀₂⟩ := exists_uncurried_pair (S := S') D
    (σ' ≫ (MonoidalClosed.pre rectangleRim.ι).app C)
    (t ≫ (MonoidalClosed.pre ofRimFirstArrow).app C) (by
      rw [← reassoc_of% w, firstArrow]
      simp only [Category.assoc, σ', ← pre_app_comp, ofRimFirstArrow_topLeftEdge, S'])
  have hD : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ D.obj (op ⦋0⦌) :=
    fun v => by simp [D, boundary_obj_eq_univ]
  obtain ⟨F, hF, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (stdSimplex.isTerminalObj₀.from C) (A := S'.unionProd D)
    (fun v => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hD _)))
    f₀ (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b _ hb a _ ha => by
      obtain ⟨-, hbS⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff S' D b).2 e)
      let e : ⦋0⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)
      let v : (rectangleRim.{u} : SSet.{u}) _⦋0⦌ := (rectangleRim.{u} : SSet.{u}).map e.op b.1
      let y : (D : SSet.{u}) _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map e.op b.2, hD _⟩
      have hv : v ∉ S'.obj (op ⦋0⦌) := fun h => hbS fun l => by
        have h₁ := (stdSimplex.asOrderHom b.1.1.1).monotone (Fin.le_last l)
        have h₂ := (stdSimplex.asOrderHom b.1.1.2).monotone (Fin.le_last l)
        have key : ∀ i i' : Fin 3, i ≤ i' → i' ≠ 2 → i ≠ 2 := by decide
        exact ⟨key _ _ h₁ (h 0).1, le_antisymm (h₂.trans (h 0).2.le) (Fin.zero_le _)⟩
      have hval : a.app _ (boundaryVertex m (Fin.last _)) =
          (homOfVertex (σ'.app _ y)).app _ v.1 := by
        refine (ha _).trans ((congrArg (fun φ => φ.app _ ((v, y) :
          ((rectangleRim : SSet.{u}) ⊗ (D : SSet.{u})) _⦋0⦌)) h₀₁).trans ?_)
        rw [uncurry_comp_pre, homOfVertex_app_eq]
        exact congrArg (fun z => (MonoidalClosed.uncurry σ').app _ z)
          (Prod.ext rfl (SSet.const_app_vertex y v.1).symm)
      have hz : IsZeroVertex C (a.app _ (boundaryVertex m (Fin.last _))) := by
        rw [hval]
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1.1
        obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1.2
        have hij : v.1 = cofiberShapeVertex i j := Prod.ext hi.symm hj.symm
        have h0 : stdSimplex.asOrderHom v.1.1 0 = i ∧ stdSimplex.asOrderHom v.1.2 0 = j := by
          rw [← hi, ← hj]
          exact ⟨rfl, rfl⟩
        have key : ∀ (i : Fin 3) (j : Fin 2), (j = 0 ∨ i = 0) → ¬ (i ≠ 2 ∧ j = 0) →
            (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by decide
        rw [hij]
        rcases key i j (v.2.imp (fun h => h0.2 ▸ h 0) fun h => h0.1 ▸ h 0)
          (fun h => hv fun l => by
            obtain rfl := Subsingleton.elim (α := Fin 1) l 0
            exact ⟨h0.1 ▸ h.1, h0.2 ▸ h.2⟩) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hmem y).isZero_upper
        · exact (hmem y).isZero_lower
      obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal _).2 hz.2 m a rfl
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨e₁, e₂⟩ := lift_of_uncurried_extension h₀₁ h₀₂ hF
  obtain ⟨f, h₁, h₂⟩ := exists_uncurried_pair (S := rectangleRim) D σ' (MonoidalClosed.curry F)
    e₁.symm
  have hy₀ := hmem (boundaryVertex n 0)
  obtain ⟨G, hG⟩ := isInitialExtension_iff_unionProd.1
    (isInitialExtension_rectangleRim hy₀.isPushout_left hy₀.isPushout_right) n f
    ((homVertexEquiv_symm_app_of_unionProd h₁ _).trans rfl)
  obtain ⟨g₁, g₂⟩ := lift_of_uncurried_extension h₁ h₂ hG
  have hrange : Subcomplex.range (MonoidalClosed.curry G) ≤ cofibreDiagrams C :=
    range_le_fullSubcomplex (P := {F | IsCofiberDiagram (homOfVertex F)}) (MonoidalClosed.curry G)
      fun v => by
        have h := congrArg (fun φ => φ.app _ ⟨v, hD v⟩) g₁
        exact h.symm ▸ hmem ⟨v, hD v⟩
  refine ⟨Subcomplex.lift _ hrange, ?_, ?_⟩
  · rw [← cancel_mono (cofibreDiagrams C).ι, Category.assoc, Subcomplex.lift_ι, g₁]
  · rw [firstArrow, Subcomplex.lift_ι_assoc]
    have h := congrArg (· ≫ (MonoidalClosed.pre toRimFirstArrow).app C)
      ((congrArg (· ≫ (MonoidalClosed.pre S'.ι).app C) g₂).trans e₂)
    simp only [Category.assoc, ← pre_app_comp, toRim_ofRimFirstArrow] at h
    rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id] at h
    exact h

/-- In a stable ∞-category every null pushout square is the left square of a cofibre diagram. -/
theorem exists_cofibreDiagram_of_square (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hzero : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberDiagram D ∧ cofiberShapeSquare D 2 = z := by
  obtain ⟨r, hr, hzero', hpo'⟩ := exists_nullPushout hC ((unitSquareEdge 1 0 1 1).map z)
  obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle z (squareTransposition ≫ r) (by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hr.symm.trans ?_))
    · exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · exact congrArg (r.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
  have hl : IsPushoutDiagram (cofiberShapeSquare D 2) := by
    rw [IsPushoutDiagram, cofiberShapeSquare, hD₂]
    exact hpo
  have hr₂ : IsPushoutDiagram (cofiberShapeSquare D 0) := by
    rw [IsPushoutDiagram, cofiberShapeSquare, hD₀, isPushoutSquare_transposition_iff]
    exact hpo'
  have e₂₀ : D.app _ (cofiberShapeVertex 2 0) = r.app _ (unitSquareVertex 0 1) := by
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex 1 0)) hD₀)
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have e₀₁ : D.app _ (cofiberShapeVertex 0 1) = z.app _ (unitSquareVertex 0 1) := by
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex 0 1)) hD₂)
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  refine ⟨D, ⟨e₂₀ ▸ hzero', e₀₁ ▸ hzero, hl, hr₂, ?_⟩, hD₂⟩
  refine (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) _).2
    ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [squareCorner, show ∀ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      homOfVertex (diagramVertex s) = s from (homVertexEquiv _ C).symm_apply_apply]
  · refine Eq.mpr (congrArg (IsZeroVertex C) ?_) (e₀₁ ▸ hzero)
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  · exact isPushoutSquare_outer hl hr₂
  · refine Eq.mpr (congrArg (IsZeroVertex C) ?_) (e₂₀ ▸ hzero')
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))

/-- In a stable ∞-category every arrow is the first arrow of a cofibre diagram. -/
theorem exists_cofibreDiagram (hC : IsStableCategory C) (g : (Δ[1] : SSet.{u}) ⟶ C) :
    ∃ D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberDiagram D ∧ topLeftEdge ≫ D = g := by
  obtain ⟨z, hz, hzero, hpo⟩ := exists_nullPushout hC
    (Edge.mk (SSet.yonedaEquiv g) rfl rfl : Edge (C.δ 1 (SSet.yonedaEquiv g))
      (C.δ 0 (SSet.yonedaEquiv g)))
  obtain ⟨D, hD, hD₂⟩ := exists_cofibreDiagram_of_square hC z hzero hpo
  refine ⟨D, hD, ?_⟩
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ hz)
  refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
    φ.app _ (unitSquareEdge 0 0 1 0).edge) hD₂)
  exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- **Restriction of cofibre diagrams to their first arrows is a trivial fibration.** -/
theorem hasLiftingProperty_firstArrow (hC : IsStableCategory C) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (firstArrow C) :=
  hasLiftingProperty_boundary_of_isInitialOver isInitialOver_firstArrow (fun a => by
    obtain ⟨D, hD, htop⟩ := exists_cofibreDiagram hC (homOfVertex a)
    have e : homOfVertex (homVertexEquiv _ C D) = D := (homVertexEquiv _ C).symm_apply_apply D
    let F : (cofibreDiagrams C : SSet.{u}) _⦋0⦌ := ⟨homVertexEquiv _ C D,
      (vertex_mem_fullSubcomplex_iff (P := {F | IsCofiberDiagram (homOfVertex F)}) _).2
        (e.symm ▸ hD)⟩
    refine ⟨F, ?_⟩
    have h := (pre_app_homVertexEquiv topLeftEdge D).trans
      ((congrArg (homVertexEquiv _ C) htop).trans ((homVertexEquiv _ C).apply_symm_apply a))
    exact h) n

end InfinityCat
