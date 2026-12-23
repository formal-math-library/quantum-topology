import Canon.Lemmas.InfinityCat.Stable.InitialOverCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Diagrams that are initial over their restrictions

For a map of shapes `j : A ⟶ B`, a diagram `z : B ⟶ C` is an initial extension of its restriction
when it is initial over `Fun(B, C) ⟶ Fun(A, C)`.  For a simplicial subset this says that a family
of diagrams on `A` over a simplex, extended over the boundary with `z` at the first vertex,
extends to `B`.  These are the left Kan extensions along `j` in the sense of lifting properties.

## Main definitions and results

* `InfinityCat.IsInitialExtension j z`: the notion.
* `InfinityCat.isInitialExtension_iff_unionProd`: its reading on maps of two variables.
* `InfinityCat.IsInitialExtension.exists_extension`: extension of families of diagrams.
* `InfinityCat.IsInitialExtension.comp`, `InfinityCat.IsInitialExtension.of_comp`,
  `InfinityCat.IsInitialExtension.of_section`, `InfinityCat.IsInitialExtension.of_isPushout`:
  the calculus.
* `InfinityCat.isInitialExtension_of_innerAnodyne`,
  `InfinityCat.isInitialExtension_of_isStronglyInitial`: two sources of initial extensions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A A' B C : SSet.{u}}

/-- A diagram `z : B ⟶ C` is an *initial extension* along `j : A ⟶ B` when it is initial over
the restriction map of diagrams along `j`. -/
def IsInitialExtension (j : A ⟶ B) (z : B ⟶ C) : Prop :=
  IsInitialOver ((MonoidalClosed.pre j).app C) (homVertexEquiv B C z)

/-- Restriction on the vertices of the simplicial set of diagrams. -/
theorem pre_app_homVertexEquiv (j : A ⟶ B) (z : B ⟶ C) :
    ((MonoidalClosed.pre j).app C).app _ (homVertexEquiv B C z) =
      homVertexEquiv A C (j ≫ z) := by
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- A family of diagrams and its restriction, uncurried. -/
theorem uncurry_comp_pre {T : SSet.{u}} (j : A ⟶ B) (g : T ⟶ (ihom B).obj C) :
    MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre j).app C) =
      j ▷ T ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]

/-- Restriction along a composite is the composite of the restrictions. -/
theorem pre_app_comp (j : A ⟶ A') (k : A' ⟶ B) :
    (MonoidalClosed.pre (j ≫ k)).app C =
      (MonoidalClosed.pre k).app C ≫ (MonoidalClosed.pre j).app C := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]

/-- Composition of initial extensions. -/
theorem IsInitialExtension.comp {j : A ⟶ A'} {k : A' ⟶ B} {z : B ⟶ C}
    (hk : IsInitialExtension k z) (hj : IsInitialExtension j (k ≫ z)) :
    IsInitialExtension (j ≫ k) z := by
  rw [IsInitialExtension, pre_app_comp]
  exact IsInitialOver.comp hk (by rwa [pre_app_homVertexEquiv])

/-- Cancellation of initial extensions. -/
theorem IsInitialExtension.of_comp [Quasicategory C] {j : A ⟶ A'} {k : A' ⟶ B} [Mono k]
    {z : B ⟶ C} (h : IsInitialExtension (j ≫ k) z) (hj : IsInitialExtension j (k ≫ z)) :
    IsInitialExtension k z := by
  rw [IsInitialExtension, pre_app_comp] at h
  exact IsInitialOver.of_comp h (by rwa [pre_app_homVertexEquiv])

/-- Descent of initial extensions along a restriction with a section. -/
theorem IsInitialExtension.of_section {j : A ⟶ A'} {k : A' ⟶ B} {z : B ⟶ C}
    (t : (ihom A').obj C ⟶ (ihom B).obj C) (ht : t ≫ (MonoidalClosed.pre k).app C = 𝟙 _)
    (hk : IsInitialExtension k z) (h : IsInitialExtension (j ≫ k) z) :
    IsInitialExtension j (k ≫ z) := by
  rw [IsInitialExtension, pre_app_comp] at h
  rw [IsInitialExtension, ← pre_app_homVertexEquiv]
  exact IsInitialOver.of_section t ht hk h

/-- A pushout of shapes gives a pullback of simplicial sets of diagrams. -/
theorem isPullback_pre {A₀ B₀ : SSet.{u}} {i : A₀ ⟶ B₀} {f : A₀ ⟶ A} {g : B₀ ⟶ B} {j : A ⟶ B}
    (sq : IsPushout f i j g) :
    IsPullback ((MonoidalClosed.pre g).app C) ((MonoidalClosed.pre j).app C)
      ((MonoidalClosed.pre i).app C) ((MonoidalClosed.pre f).app C) := by
  have w : (MonoidalClosed.pre g).app C ≫ (MonoidalClosed.pre i).app C =
      (MonoidalClosed.pre j).app C ≫ (MonoidalClosed.pre f).app C := by
    rw [← pre_app_comp, ← pre_app_comp, sq.w]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => MonoidalClosed.curry ((sq.map (tensorRight s.pt)).desc
      (MonoidalClosed.uncurry s.snd) (MonoidalClosed.uncurry s.fst)
      (by
        have := congrArg MonoidalClosed.uncurry s.condition
        rw [uncurry_comp_pre, uncurry_comp_pre] at this
        exact this.symm)))
    (fun s => MonoidalClosed.uncurry_injective (by
      rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry]
      exact (sq.map (tensorRight s.pt)).inr_desc _ _ _))
    (fun s => MonoidalClosed.uncurry_injective (by
      rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry]
      exact (sq.map (tensorRight s.pt)).inl_desc _ _ _))
    fun s m h₁ h₂ => MonoidalClosed.uncurry_injective ((sq.map (tensorRight s.pt)).hom_ext ?_ ?_)⟩⟩
  · rw [MonoidalClosed.uncurry_curry, IsPushout.inl_desc, ← h₂, uncurry_comp_pre]
    rfl
  · rw [MonoidalClosed.uncurry_curry, IsPushout.inr_desc, ← h₁, uncurry_comp_pre]
    rfl

/-- Base change of initial extensions along a pushout of shapes. -/
theorem IsInitialExtension.of_isPushout {A₀ B₀ : SSet.{u}} {i : A₀ ⟶ B₀} {f : A₀ ⟶ A}
    {g : B₀ ⟶ B} {j : A ⟶ B} (sq : IsPushout f i j g) {z : B ⟶ C}
    (h : IsInitialExtension i (g ≫ z)) : IsInitialExtension j z :=
  IsInitialOver.of_isPullback (isPullback_pre sq).flip (by rwa [pre_app_homVertexEquiv])

variable {S : B.Subcomplex}

/-- A family of diagrams given over a simplicial subset and on the subset of the shape, glued. -/
theorem exists_uncurried_pair {Q : SSet.{u}} (P : Q.Subcomplex)
    (σ : (P : SSet.{u}) ⟶ (ihom B).obj C) (τ : Q ⟶ (ihom (S : SSet.{u})).obj C)
    (h : σ ≫ (MonoidalClosed.pre S.ι).app C = P.ι ≫ τ) :
    ∃ f : (S.unionProd P : SSet.{u}) ⟶ C,
      Subcomplex.unionProd.ι₁ S P ≫ f = MonoidalClosed.uncurry σ ∧
        Subcomplex.unionProd.ι₂ S P ≫ f = MonoidalClosed.uncurry τ := by
  have e := congrArg MonoidalClosed.uncurry h
  rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left] at e
  exact ⟨(Subcomplex.unionProd.isPushout S P).desc _ _ e,
    (Subcomplex.unionProd.isPushout S P).inl_desc _ _ _,
    (Subcomplex.unionProd.isPushout S P).inr_desc _ _ _⟩

/-- An extension of the glued family is an extension of the family of diagrams over its
restriction. -/
theorem lift_of_uncurried_extension {Q : SSet.{u}} {P : Q.Subcomplex}
    {σ : (P : SSet.{u}) ⟶ (ihom B).obj C} {τ : Q ⟶ (ihom (S : SSet.{u})).obj C}
    {f : (S.unionProd P : SSet.{u}) ⟶ C}
    (h₁ : Subcomplex.unionProd.ι₁ S P ≫ f = MonoidalClosed.uncurry σ)
    (h₂ : Subcomplex.unionProd.ι₂ S P ≫ f = MonoidalClosed.uncurry τ)
    {F : B ⊗ Q ⟶ C} (hF : (S.unionProd P).ι ≫ F = f) :
    P.ι ≫ MonoidalClosed.curry F = σ ∧
      MonoidalClosed.curry F ≫ (MonoidalClosed.pre S.ι).app C = τ := by
  subst hF
  constructor
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      ← Subcomplex.unionProd.ι₁_ι_assoc, h₁]
  · refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry,
      ← Subcomplex.unionProd.ι₂_ι_assoc, h₂]

/-- The diagram over a vertex of a family of diagrams. -/
theorem homVertexEquiv_symm_app_of_unionProd {Q : SSet.{u}} {P : Q.Subcomplex}
    {σ : (P : SSet.{u}) ⟶ (ihom B).obj C} {f : (S.unionProd P : SSet.{u}) ⟶ C}
    (h₁ : Subcomplex.unionProd.ι₁ S P ≫ f = MonoidalClosed.uncurry σ) (q : (P : SSet.{u}) _⦋0⦌) :
    lift (𝟙 B) (const q) ≫ Subcomplex.unionProd.ι₁ S P ≫ f =
      (homVertexEquiv B C).symm (σ.app _ q) := by
  rw [h₁, homVertexEquiv_symm_app_eq_lift_comp_uncurry]

/-- Initial extensions along a simplicial subset, read on maps of two variables. -/
theorem isInitialExtension_iff_unionProd {z : B ⟶ C} :
    IsInitialExtension S.ι z ↔ ∀ (n : ℕ)
      (f : (S.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C),
        lift (𝟙 B) (const (boundaryVertex n 0)) ≫ Subcomplex.unionProd.ι₁ _ _ ≫ f = z →
          ∃ F : B ⊗ Δ[n + 1] ⟶ C,
            (S.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ F = f := by
  constructor
  · intro h n f hf
    obtain ⟨l, hl, hlπ⟩ := h n
      (MonoidalClosed.curry (Subcomplex.unionProd.ι₁ _ _ ≫ f))
      (MonoidalClosed.curry (Subcomplex.unionProd.ι₂ _ _ ≫ f))
      (MonoidalClosed.uncurry_injective (by
        rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_curry]
        simpa using (Subcomplex.unionProd.isPushout S _).toCommSq.w =≫ f))
      (by
        rw [← hf]
        refine (Equiv.symm_apply_eq _).1 ?_
        rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry])
    refine ⟨MonoidalClosed.uncurry l, (Subcomplex.unionProd.isPushout S _).hom_ext ?_ ?_⟩
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, ← MonoidalClosed.uncurry_natural_left, hl,
        MonoidalClosed.uncurry_curry]
    · rw [Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_comp_pre, hlπ, MonoidalClosed.uncurry_curry]
  · intro h n σ τ hστ hσ
    obtain ⟨f, h₁, h₂⟩ := exists_uncurried_pair _ σ τ hστ
    obtain ⟨F, hF⟩ := h n f (by
      rw [homVertexEquiv_symm_app_of_unionProd h₁, hσ, Equiv.symm_apply_apply])
    exact ⟨MonoidalClosed.curry F, lift_of_uncurried_extension h₁ h₂ hF⟩

/-- Families of diagrams extend over simplices that start at initial extensions. -/
theorem IsInitialExtension.exists_extension {Q : SSet.{u}} (P : Q.Subcomplex)
    (hP : ∀ q : Q _⦋0⦌, q ∈ P.obj (op ⦋0⦌)) (f : (S.unionProd P : SSet.{u}) ⟶ C)
    (hf : ∀ (n : ℕ) (b : Q _⦋n + 1⦌), b ∈ Q.nonDegenerate (n + 1) → b ∉ P.obj (op ⦋n + 1⦌) →
      IsInitialExtension S.ι (lift (𝟙 B)
        (const (⟨Q.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hP _⟩ : (P : SSet.{u}) _⦋0⦌)) ≫
          Subcomplex.unionProd.ι₁ _ _ ≫ f)) :
    ∃ F : B ⊗ Q ⟶ C, (S.unionProd P).ι ≫ F = f := by
  obtain ⟨l, hl, hlπ⟩ := IsInitialOver.exists_extension (π := (MonoidalClosed.pre S.ι).app C) P hP
    (MonoidalClosed.curry (Subcomplex.unionProd.ι₁ _ _ ≫ f))
    (MonoidalClosed.curry (Subcomplex.unionProd.ι₂ _ _ ≫ f))
    (MonoidalClosed.uncurry_injective (by
      rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_curry]
      simpa using (Subcomplex.unionProd.isPushout S P).toCommSq.w =≫ f))
    (fun n b hb hbP => by
      have := hf n b hb hbP
      rw [IsInitialExtension] at this
      convert this using 1
      refine (Equiv.symm_apply_eq _).1 ?_
      refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).trans ?_
      rw [MonoidalClosed.uncurry_curry])
  refine ⟨MonoidalClosed.uncurry l, (Subcomplex.unionProd.isPushout S P).hom_ext ?_ ?_⟩
  · rw [Subcomplex.unionProd.ι₁_ι_assoc, ← MonoidalClosed.uncurry_natural_left, hl,
      MonoidalClosed.uncurry_curry]
  · rw [Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_comp_pre, hlπ, MonoidalClosed.uncurry_curry]

/-- Along an inner anodyne inclusion every diagram is an initial extension. -/
theorem isInitialExtension_of_innerAnodyne [Quasicategory C] (hS : innerAnodyneExtensions S.ι)
    (z : B ⟶ C) : IsInitialExtension S.ι z :=
  isInitialExtension_iff_unionProd.2 fun _ f _ =>
    exists_inner_extension (innerAnodyneExtensions_unionProd_ι' S _ hS) f

/-- A diagram is an initial extension when the first vertices of all simplices outside the subset
go to strongly initial vertices. -/
theorem isInitialExtension_of_isStronglyInitial {z : B ⟶ C}
    (hz : ∀ (m : ℕ) (b : B _⦋m⦌), b ∉ S.obj (op ⦋m⦌) →
      IsStronglyInitial (z.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op b))) :
    IsInitialExtension S.ι z := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  refine SSet.EdgeExtension.exists_lift_of_boundaries (stdSimplex.isTerminalObj₀.from C)
    (A := S.unionProd D)
    (fun w => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [D, boundary_obj_eq_univ])))
    f (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun m b _ hb a _ ha => ?_) |>.imp fun F h => h.1
  obtain ⟨hbD, hbS⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff S D b).2 e)
  obtain ⟨i, hi⟩ := not_not.1 hbD 0
  have h0 : stdSimplex.asOrderHom b.2 0 = 0 :=
    le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le)
      (Fin.zero_le _)
  obtain ⟨τ, hτ⟩ := hz _ b.1 hbS m a (by
    refine (ha 0).trans ?_
    have e := congrArg (fun φ : B ⟶ C =>
      φ.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1)) hf
    refine Eq.trans ?_ e
    refine congrArg (f.app _) (Subtype.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ => ?_)))
    exact h0)
  exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

end InfinityCat
