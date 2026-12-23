import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Evaluation of coCartesian sections at a weakly initial object is conservative

Let `q : X ⟶ N(D)` be an inner fibration and `P` a category with an object `x₀` that maps to every
object, as `[0]` does in the simplex category.  A morphism of coCartesian sections over a fixed
vertex of the parameters is invertible as soon as its value at `x₀` is: its value at `x` completes
a square with the two coCartesian edges over a map `x₀ ⟶ x`.  This is the conservativity of the
projection of a totalisation to its zeroth term, used in the proof of Theorem 4.7 of Ben-Zvi,
Francis and Nadler.

## Main results

* `InfinityCat.isInvertibleEdge_coCartesianSections`: the criterion.
* `InfinityCat.isInvertibleEdge_coCartesianSections_iff`: evaluation at `x₀` detects invertibility.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.LocalizationExistence (pairEdge homMk_square isInvertibleEdge_app)

namespace InfinityCat

variable {P D : Type u} [Category.{0} P] [Category.{0} D] {X Z : SSet.{u}} {q : X ⟶ nerve D}
  {g : nerve P ⊗ Z ⟶ nerve D}

/-- The value of a family of coCartesian sections at an object. -/
noncomputable abbrev sectionEval (x : P) : (coCartesianSections q g : SSet.{u}) ⟶ X :=
  lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫
    MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)

/-- The two vertices of the interval. -/
theorem vertex_one (v : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    ⟨_, SimplexCategory.eq_const_of_zero v⟩
  fin_cases i
  · left; ext j; fin_cases j; rfl
  · right; ext j; fin_cases j; rfl

/-- The three vertices of the triangle. -/
theorem vertex_two (v : (⦋0⦌ : SimplexCategory) ⟶ ⦋2⦌) :
    v = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 ∨
      v = SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 ∨
      v = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ i :=
    ⟨_, SimplexCategory.eq_const_of_zero v⟩
  fin_cases i
  · left; ext j; fin_cases j; rfl
  · right; left; ext j; fin_cases j; rfl
  · right; right; ext j; fin_cases j; rfl

/-- A morphism of coCartesian sections over a fixed parameter is invertible if all its values
are. -/
theorem isInvertibleEdge_coCartesianSections_of_forall {A B : SSet.{u}} {q : X ⟶ B}
    {g : A ⊗ Z ⟶ B} [Quasicategory B] [InnerFibration q] [Quasicategory Z]
    {s t : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (ε : Edge s t) {z : Z _⦋0⦌}
    (hε : ((coCartesianSections q g).ι ≫ snd _ _).app _ ε.edge = Z.σ 0 z)
    (h : ∀ x : A _⦋0⦌, X.IsInvertibleEdge ((coCartesianSectionsEval q g x).app _ ε.edge)) :
    (coCartesianSections q g : SSet.{u}).IsInvertibleEdge ε.edge := by
  have : Quasicategory X := quasicategory_of_innerFibration q
  have := quasicategory_coCartesianSections_of_innerFibration q g
  let Γ : SSet.{u} := coCartesianSections q g
  have hinv : ((ihom A).obj X).IsInvertibleEdge
      (((coCartesianSections q g).ι ≫ fst _ _).app _ ε.edge) := by
    refine isInvertibleEdge_of_components (ε.map ((coCartesianSections q g).ι ≫ fst _ _))
      fun x => ?_
    have e : evalAt X x = lift (SSet.const x) (𝟙 _) ≫ (ihom.ev A).app X := rfl
    rw [e, Edge.map_edge, ← NatTrans.comp_app_apply, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_eq]
    exact h x
  obtain ⟨I⟩ := hinv
  let f₁ : Edge (((coCartesianSections q g).ι ≫ fst _ _).app _ s)
      (((coCartesianSections q g).ι ≫ fst _ _).app _ t) :=
    ε.map ((coCartesianSections q g).ι ≫ fst _ _)
  let I₁ : f₁.InvStruct := I.ofEq rfl
  have hs₁ : ((coCartesianSections q g).ι ≫ snd _ _).app _ s = z := by
    rw [← ε.src_eq, δ_naturality_apply, hε]
    exact δ_comp_σ_succ_apply (0 : Fin 1) z
  have ht₁ : ((coCartesianSections q g).ι ≫ snd _ _).app _ t = z := by
    rw [← ε.tgt_eq, δ_naturality_apply, hε]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl z
  have hf₁ : ((ihom A).map q).app _ f₁.edge =
      ((ihom A).obj B).σ 0 ((MonoidalClosed.curry g).app _ z) := by
    refine (ε.edge.2.1).trans ?_
    refine (congrArg ((MonoidalClosed.curry g).app _) hε).trans ?_
    exact σ_naturality_apply _ 0 z
  obtain ⟨g₁, l₁, σ, τ, hσ, hτ⟩ := exists_inverses_over ((ihom A).map q)
    ⟨I₁.inv, I₁.inv, ⟨I₁.homInvId⟩, ⟨I₁.invHomId⟩⟩ hf₁
  -- pairs with degenerate parameters are coCartesian sections
  have mem : ∀ {Δ : SimplexCategoryᵒᵖ} (a : ((ihom A).obj X).obj Δ),
      ((ihom A).map q).app _ a = ((ihom A).obj B).map
        (SimplexCategory.const Δ.unop ⦋0⦌ 0).op ((MonoidalClosed.curry g).app _ z) →
      (∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom A).obj X).map v.op a =
          ((coCartesianSections q g).ι ≫ fst _ _).app _ s ∨
        ((ihom A).obj X).map v.op a =
          ((coCartesianSections q g).ι ≫ fst _ _).app _ t) →
      (a, Z.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op z) ∈
        (coCartesianSections q g).obj Δ := by
    intro Δ a ha hv
    refine ⟨ha.trans (NatTrans.naturality_apply (MonoidalClosed.curry g)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op z).symm, fun v => ?_⟩
    change ((ihom A).obj X).map v.op a ∈ _
    rcases hv v with hv | hv <;> rw [hv]
    exacts [(vertex_mem_fullSubcomplex_iff _).1 s.2.2, (vertex_mem_fullSubcomplex_iff _).1 t.2.2]
  let fs : ((ihom A).obj X) _⦋0⦌ := ((coCartesianSections q g).ι ≫ fst _ _).app _ s
  let ft : ((ihom A).obj X) _⦋0⦌ := ((coCartesianSections q g).ι ≫ fst _ _).app _ t
  have lift₁ : ∀ (k : Edge ft fs), ((ihom A).map q).app _ k.edge =
      ((ihom A).obj B).σ 0 ((MonoidalClosed.curry g).app _ z) →
      ∃ k' : Edge t s, (coCartesianSections q g).ι.app _ k'.edge = (k.edge, Z.σ 0 z) := by
    intro k hk
    have hsimp : (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 :=
      Subsingleton.elim _ _
    have hm := mem (Δ := op ⦋1⦌) k.edge (by
      rw [← hsimp]
      exact hk) (fun v => by
      rcases vertex_one v with rfl | rfl
      exacts [.inr k.src_eq, .inl k.tgt_eq])
    rw [← hsimp] at hm
    refine ⟨Edge.mk ⟨(k.edge, Z.σ 0 z), hm⟩ (Subtype.ext (Prod.ext k.src_eq ?_))
      (Subtype.ext (Prod.ext k.tgt_eq ?_)), rfl⟩
    · exact (δ_comp_σ_succ_apply (0 : Fin 1) z).trans ht₁.symm
    · exact (δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl z).trans hs₁.symm
  have lift₂ : ∀ (a : ((ihom A).obj X) _⦋2⦌), ((ihom A).map q).app _ a =
      ((ihom A).obj B).σ 0
        (((ihom A).obj B).σ 0 ((MonoidalClosed.curry g).app _ z)) →
      (∀ v : ⦋0⦌ ⟶ ⦋2⦌, ((ihom A).obj X).map v.op a = fs ∨
        ((ihom A).obj X).map v.op a = ft) →
      (a, Z.σ 0 (Z.σ 0 z)) ∈ (coCartesianSections q g).obj _ := by
    intro a ha hv
    have hsimp : ∀ (Y : SSet.{u}) (y : Y _⦋0⦌),
        Y.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op y = Y.σ 0 (Y.σ 0 y) := fun Y y => by
      rw [Subsingleton.elim (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
        (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)), op_comp,
        Functor.map_comp_apply]
      rfl
    have hm := mem (Δ := op ⦋2⦌) a (ha.trans (hsimp _ _).symm) hv
    rwa [show Z.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op z = _ from hsimp _ _] at hm
  have hfsq : ((ihom A).map q).app _ fs = (MonoidalClosed.curry g).app _ z := by
    refine (s.2.1).trans ?_
    exact congrArg ((MonoidalClosed.curry g).app _) hs₁
  have hg₁ : ((ihom A).map q).app _ g₁.edge =
      ((ihom A).obj B).σ 0 ((MonoidalClosed.curry g).app _ z) := by
    rw [← σ.d₀, δ_naturality_apply, hσ]
    exact δ_comp_σ_self_apply (0 : Fin 2) _
  have hl₁ : ((ihom A).map q).app _ l₁.edge =
      ((ihom A).obj B).σ 0 ((MonoidalClosed.curry g).app _ z) := by
    rw [← τ.d₂, δ_naturality_apply, hτ]
    exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      (congrArg (((ihom A).obj B).σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) _))
  obtain ⟨g', hg'⟩ := lift₁ g₁ hg₁
  obtain ⟨l', hl'⟩ := lift₁ l₁ hl₁
  have verts : ∀ {a : ((ihom A).obj X) _⦋2⦌} {x y w : ((ihom A).obj X) _⦋0⦌}
      {e₁ : Edge x y} {e₂ : Edge y w} {e₃ : Edge x w} (c : Edge.CompStruct e₁ e₂ e₃),
      c.simplex = a → ∀ v : ⦋0⦌ ⟶ ⦋2⦌, ((ihom A).obj X).map v.op a = x ∨
        ((ihom A).obj X).map v.op a = y ∨ ((ihom A).obj X).map v.op a = w := by
    intro a x y w e₁ e₂ e₃ c hc v
    rcases vertex_two v with rfl | rfl | rfl
    all_goals rw [op_comp, Functor.map_comp_apply, ← hc]
    · exact .inl ((congrArg _ c.d₂).trans e₁.src_eq)
    · exact .inr (.inl ((congrArg _ c.d₂).trans e₁.tgt_eq))
    · exact .inr (.inr ((congrArg _ c.d₀).trans e₂.tgt_eq))
  have hσm := lift₂ σ.simplex hσ fun v => by
    rcases verts σ rfl v with h | h | h
    exacts [.inl h, .inr h, .inl h]
  have hτm := lift₂ τ.simplex hτ fun v => by
    rcases verts τ rfl v with h | h | h
    exacts [.inr h, .inl h, .inr h]
  have hz₂ : ∀ i : Fin 3, Z.δ i (Z.σ 0 (Z.σ 0 z)) = Z.σ 0 z := fun i => by
    fin_cases i
    · exact δ_comp_σ_self'_apply (i := (0 : Fin 2)) rfl _
    · exact δ_comp_σ_succ'_apply (i := (0 : Fin 2)) rfl _
    · exact (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
        (congrArg (Z.σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) z))
  refine SSet.isInvertibleEdge_of_left_right ε (g := g') (h := l')
    (Edge.CompStruct.mk ⟨(σ.simplex, Z.σ 0 (Z.σ 0 z)), hσm⟩
      (Subtype.ext (Prod.ext σ.d₂ ((hz₂ 2).trans hε.symm)))
      (Subtype.ext ((Prod.ext σ.d₀ (hz₂ 0)).trans hg'.symm))
      (Subtype.ext (Prod.ext σ.d₁ ((hz₂ 1).trans (congrArg (Z.σ 0) hs₁.symm)))))
    (Edge.CompStruct.mk ⟨(τ.simplex, Z.σ 0 (Z.σ 0 z)), hτm⟩
      (Subtype.ext ((Prod.ext τ.d₂ (hz₂ 2)).trans hl'.symm))
      (Subtype.ext (Prod.ext τ.d₀ ((hz₂ 0).trans hε.symm)))
      (Subtype.ext (Prod.ext τ.d₁ ((hz₂ 1).trans (congrArg (Z.σ 0) ht₁.symm)))))


/-- A morphism of coCartesian sections over a fixed parameter is invertible if its value at an
object `x₀` that maps to every object is. -/
theorem isInvertibleEdge_coCartesianSections [InnerFibration q] [Quasicategory Z] {x₀ : P}
    (h₀ : ∀ x, Nonempty (x₀ ⟶ x)) {s t : (coCartesianSections q g : SSet.{u}) _⦋0⦌}
    (ε : Edge s t) {z : Z _⦋0⦌}
    (hε : ((coCartesianSections q g).ι ≫ snd _ _).app _ ε.edge = Z.σ 0 z)
    (h : X.IsInvertibleEdge ((sectionEval x₀).app _ ε.edge)) :
    (coCartesianSections q g : SSet.{u}).IsInvertibleEdge ε.edge := by
  have : Quasicategory X := quasicategory_of_innerFibration q
  refine isInvertibleEdge_coCartesianSections_of_forall ε hε fun y => ?_
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  let Γ : SSet.{u} := coCartesianSections q g
  let u : nerve P ⊗ Γ ⟶ X := MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)
  have hu : u ≫ q = nerve P ◁ ((coCartesianSections q g).ι ≫ snd _ _) ≫ g := by
    have h := uncurry_coCartesianSections_comp (𝟙 Γ) (q := q) (g := g)
    rwa [Category.id_comp, Category.id_comp] at h
  have hval : ∀ (x : (nerve P) _⦋0⦌),
      (lift (SSet.const x) (𝟙 Γ) ≫ u).app _ ε.edge =
        ((pairEdge (Edge.id x) ε).map u).edge := fun x => by
    refine congrArg (u.app _) (Prod.ext ?_ rfl)
    exact const_app_one x ε.edge
  have hover : ∀ (x : (nerve P) _⦋0⦌), q.app _ ((pairEdge (Edge.id x) ε).map u).edge =
      (nerve D).σ 0 (g.app _ (x, z)) := fun x => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hu _)
      ((pairEdge (Edge.id x) ε).edge)).trans ?_
    refine Eq.trans ?_ (σ_naturality_apply g 0 ((x, z) : (nerve P ⊗ Z : SSet.{u}) _⦋0⦌))
    exact congrArg (g.app _) (Prod.ext rfl hε)
  obtain ⟨f⟩ := h₀ y
  have hc : ∀ w : Γ _⦋0⦌,
      IsCoCartesianEdge q ((pairEdge (nerve.edgeMk f) (Edge.id w)).map u).edge := fun w => by
    have h := isCoCartesianEdge_uncurry_coCartesianSections (𝟙 Γ) (q := q) (g := g)
      (ComposableArrows.mk₁ f) w
    rwa [Category.id_comp] at h
  obtain ⟨ha, hl⟩ := arrowBelow_eq_eqToHom (hover (nerveEquiv.symm x₀))
  obtain ⟨hb, hr⟩ := arrowBelow_eq_eqToHom (hover (nerveEquiv.symm y))
  refine (hc s).isInvertibleEdge_of_square (hc t) ha hb hl hr
    (homMk_square u (nerve.edgeMk f) ε) ?_
  exact (congrArg X.IsInvertibleEdge (hval _)).mp h

/-- Evaluation at an object that maps to every object detects invertibility of morphisms of
coCartesian sections over a point. -/
theorem isInvertibleEdge_coCartesianSections_iff [InnerFibration q]
    {g : nerve P ⊗ Δ[0] ⟶ nerve D} {x₀ : P} (h₀ : ∀ x, Nonempty (x₀ ⟶ x))
    {s t : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (ε : Edge s t) :
    (coCartesianSections q g : SSet.{u}).IsInvertibleEdge ε.edge ↔
      X.IsInvertibleEdge ((sectionEval x₀).app _ ε.edge) := by
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    { hornFilling' := fun _ _ _ _ _ =>
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩ }
  exact ⟨isInvertibleEdge_app _, isInvertibleEdge_coCartesianSections h₀ ε
    (z := ((coCartesianSections q g).ι ≫ snd _ _).app _ s) (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)⟩

end InfinityCat
