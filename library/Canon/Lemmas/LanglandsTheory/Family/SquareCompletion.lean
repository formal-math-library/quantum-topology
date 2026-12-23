import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Completing squares of arrows against an initial arrow

Let `π : C ⟶ S` be an inner fibration, `R : D ⟶ C` a map and `θ : c ⟶ R d` an arrow that is
strongly initial among the arrows from `c` to values of `R` with the same image in `S`.  A family
of squares with left side `θ`, whose top and bottom sides are given, has a right side in `D`,
relative to any part of the parameters where such a side and square are given.

## Main definitions and results

* `LanglandsTheory.SquareCompletion.arrowsOverEdge`: the arrows with the image of a given one.
* `LanglandsTheory.SquareCompletion.exists_square`: the completion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.underObjects

noncomputable section

namespace LanglandsTheory.SquareCompletion

variable {C D S T : SSet.{u}} (π : C ⟶ S) {R : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}
  (θ : Edge c (R.app _ d))

/-- The arrows of the images in the base. -/
abbrev imageArrows (R : D ⟶ C) (c : C _⦋0⦌) :
    underObjects R c ⟶ underObjects (𝟙 S) (π.app _ c) :=
  mk (base R c ≫ R ≫ π) (homotopy (𝟙 _) ≫ π)
    (by rw [← Category.assoc, (homotopy_ends _).1, const_comp])
    (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.comp_id,
      Category.assoc])

/-- The arrows from `c` to values of `R` whose image in the base is that of `θ`. -/
abbrev arrowsOverEdge : (underObjects R c).Subcomplex :=
  InfinityCat.fibre (imageArrows π R c) ((imageArrows π R c).app _ (ofEdge θ))

/-- The arrow itself is one of them. -/
theorem ofEdge_mem_arrowsOverEdge : ofEdge θ ∈ (arrowsOverEdge π θ).obj (op ⦋0⦌) :=
  Subcomplex.mem_ofSimplex_obj _

/-- The arrow as a vertex of the arrows over its image. -/
abbrev arrowVertex : (arrowsOverEdge π θ : SSet.{u}) _⦋0⦌ :=
  ⟨ofEdge θ, ofEdge_mem_arrowsOverEdge π θ⟩

/-- The image of `θ` in the base, as a map from the interval. -/
abbrev baseEdge : (Δ[1] : SSet.{u}) ⟶ S :=
  SSet.yonedaEquiv.symm (π.app _ θ.edge)

/-- The constant family at `θ` lies over its image. -/
theorem homotopy_const_ofEdge_comp :
    homotopy (SSet.const (ofEdge θ) : T ⟶ underObjects R c) ≫ π = snd _ _ ≫ baseEdge π θ := by
  rw [homotopy_const_ofEdge, Category.assoc, SSet.yonedaEquiv_symm_comp]

variable {π θ} in
/-- A family of arrows over the image of `θ` maps into them. -/
theorem range_le_arrowsOverEdge (f : T ⟶ underObjects R c)
    (hf : homotopy f ≫ π = snd _ _ ≫ baseEdge π θ) :
    Subcomplex.range f ≤ arrowsOverEdge π θ := by
  have e : f ≫ imageArrows π R c = SSet.const ((imageArrows π R c).app _ (ofEdge θ)) := by
    rw [← const_comp]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, Category.assoc, mk_base]
      have h₁ : ∀ g : T ⟶ underObjects R c, g ≫ base R c ≫ R ≫ π = ι₁ ≫ homotopy g ≫ π :=
        fun g => by rw [← Category.assoc ι₁, (homotopy_ends g).2]; simp only [Category.assoc]
      rw [h₁, h₁, hf, homotopy_const_ofEdge_comp]
    · rw [homotopy_comp, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id,
        homotopy_comp, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id, hf,
        homotopy_const_ofEdge_comp]
  rintro Δ _ ⟨x, rfl⟩
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ?_
  exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app e Δ) x).symm⟩

/-- The times of the first of two squares: the smaller of the two parameters. -/
def minTime : Fin 2 × Fin 2 →o Fin 2 where
  toFun x := min x.1 x.2
  monotone' _ _ h := min_le_min h.1 h.2

/-- The times of the second of two squares: the larger of the two parameters. -/
def maxTime : Fin 2 × Fin 2 →o Fin 2 where
  toFun x := max x.1 x.2
  monotone' _ _ h := max_le_max h.1 h.2

/-- The time of a triangle of two squares: `0`, then the other parameter, then `1`. -/
def middleTime : Fin 3 × Fin 2 →o Fin 2 where
  toFun x := ![0, x.2, 1] x.1
  monotone' := by
    intro x y h
    revert x y
    decide

/-- The cylinder with its time first. -/
abbrev timeFirst (T : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1]) ⟶ (T ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)

/-- A square read along a rule of its times. -/
abbrev reTime (T : SSet.{u}) (τ : Fin 2 × Fin 2 →o Fin 2) :
    (T ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mapOfPair τ)) (snd _ _)

variable [InnerFibration π] [Quasicategory S]

omit [Quasicategory S] in
/-- Two squares that agree at their common side compose, relative to a part where the composite
is given with both. -/
theorem exists_composite {X : SSet.{u}} (A : X.Subcomplex) (w : X ⟶ S)
    (Q₁ Q₂ : (Δ[1] : SSet.{u}) ⊗ X ⟶ C) (hQ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ),
      Q₁.app Δ (endSimplex Δ 1, x) = Q₂.app Δ (endSimplex Δ 0, x))
    (H : (Δ[2] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ C)
    (h₁ : Q₁ ≫ π = snd _ _ ≫ w) (h₂ : Q₂ ≫ π = snd _ _ ≫ w) (hH : H ≫ π = snd _ _ ≫ A.ι ≫ w)
    (hH₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (x : (A : SSet.{u}).obj Δ),
      (∀ i, SSet.stdSimplex.asOrderHom t i ≠ 2) →
        H.app Δ (t, x) = Q₁.app Δ ((SSet.stdSimplex.map (SimplexCategory.σ 1)).app Δ t, x.1))
    (hH₂ : ∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (x : (A : SSet.{u}).obj Δ),
      (∀ i, SSet.stdSimplex.asOrderHom t i ≠ 0) →
        H.app Δ (t, x) = Q₂.app Δ ((SSet.stdSimplex.map (SimplexCategory.σ 0)).app Δ t, x.1)) :
    ∃ K : (Δ[2] : SSet.{u}) ⊗ X ⟶ C, K ≫ π = snd _ _ ≫ w ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (x : X.obj Δ),
        (∀ i, SSet.stdSimplex.asOrderHom t i = 0) → K.app Δ (t, x) = Q₁.app Δ (endSimplex Δ 0, x)) ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (x : X.obj Δ),
        (∀ i, SSet.stdSimplex.asOrderHom t i = 2) → K.app Δ (t, x) = Q₂.app Δ (endSimplex Δ 1, x)) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (x : (A : SSet.{u}).obj Δ),
        K.app Δ (t, x.1) = H.app Δ (t, x) := by
  let P₁ : ((Δ[2] : SSet.{u}) ⊗ X).Subcomplex :=
    (SSet.stdSimplex.face {0, 1}).preimage (fst _ _)
  let P₂ : ((Δ[2] : SSet.{u}) ⊗ X).Subcomplex :=
    (SSet.stdSimplex.face {1, 2}).preimage (fst _ _)
  let P₀ : ((Δ[2] : SSet.{u}) ⊗ X).Subcomplex := A.preimage (snd _ _)
  have hm₁ : ∀ {Δ : SimplexCategoryᵒᵖ} {z : ((Δ[2] : SSet.{u}) ⊗ X).obj Δ},
      z ∈ P₁.obj Δ ↔ ∀ i, SSet.stdSimplex.asOrderHom z.1 i ≠ 2 := fun {Δ z} => by
    change z.1 ∈ (SSet.stdSimplex.face ({0, 1} : Finset (Fin 3))).obj Δ ↔ _
    rw [SSet.stdSimplex.mem_face_iff]
    exact forall_congr' fun i =>
      (by decide : ∀ a : Fin 3, a ∈ ({0, 1} : Finset (Fin 3)) ↔ a ≠ 2) _
  have hm₂ : ∀ {Δ : SimplexCategoryᵒᵖ} {z : ((Δ[2] : SSet.{u}) ⊗ X).obj Δ},
      z ∈ P₂.obj Δ ↔ ∀ i, SSet.stdSimplex.asOrderHom z.1 i ≠ 0 := fun {Δ z} => by
    change z.1 ∈ (SSet.stdSimplex.face ({1, 2} : Finset (Fin 3))).obj Δ ↔ _
    rw [SSet.stdSimplex.mem_face_iff]
    exact forall_congr' fun i =>
      (by decide : ∀ a : Fin 3, a ∈ ({1, 2} : Finset (Fin 3)) ↔ a ≠ 0) _
  obtain ⟨g, hg₁, hg₂⟩ := exists_desc_sup P₁ P₂
    (P₁.ι ≫ (SSet.stdSimplex.map (SimplexCategory.σ 1)) ▷ X ≫ Q₁)
    (P₂.ι ≫ (SSet.stdSimplex.map (SimplexCategory.σ 0)) ▷ X ≫ Q₂) fun Δ z h h' => by
      have hz : ∀ i, SSet.stdSimplex.asOrderHom z.1 i = 1 := fun i =>
        (by decide : ∀ a : Fin 3, a ≠ 2 → a ≠ 0 → a = 1) _ (hm₁.1 h i) (hm₂.1 h' i)
      change Q₁.app Δ ((SSet.stdSimplex.map (SimplexCategory.σ 1)).app Δ z.1, z.2) =
        Q₂.app Δ ((SSet.stdSimplex.map (SimplexCategory.σ 0)).app Δ z.1, z.2)
      rw [show (SSet.stdSimplex.map (SimplexCategory.σ 1)).app Δ z.1 = endSimplex Δ 1 from
          SSet.stdSimplex.ext _ _ fun i => congrArg (Fin.predAbove (1 : Fin 2)) (hz i),
        show (SSet.stdSimplex.map (SimplexCategory.σ 0)).app Δ z.1 = endSimplex Δ 0 from
          SSet.stdSimplex.ext _ _ fun i => congrArg (Fin.predAbove (0 : Fin 2)) (hz i)]
      exact hQ Δ z.2
  obtain ⟨k, hk, hk₀⟩ := exists_desc_sup (P₁ ⊔ P₂) P₀ g
    (lift (P₀.ι ≫ fst _ _) (Subcomplex.lift (P₀.ι ≫ snd _ _) (by
      rintro Δ _ ⟨z, rfl⟩
      exact z.2)) ≫ H) fun Δ z h h' => by
      rcases h with h | h
      · exact (hg₁ Δ z h).trans (hH₁ Δ z.1 ⟨z.2, h'⟩ (hm₁.1 h)).symm
      · exact (hg₂ Δ z h).trans (hH₂ Δ z.1 ⟨z.2, h'⟩ (hm₂.1 h)).symm
  let U : ((Δ[2] : SSet.{u}) ⊗ X).Subcomplex :=
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).unionProd A
  have hU : U ≤ (P₁ ⊔ P₂) ⊔ P₀ := fun Δ z hz => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with hA | hh
    · exact Or.inr hA
    rw [mem_horn_iff] at hh
    obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).1 hh
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at ha
    rcases (by decide : ∀ a : Fin 3, a ≠ 1 → a = 0 ∨ a = 2) a ha.2 with rfl | rfl
    · exact Or.inl (Or.inr (hm₂.2 ha.1))
    · exact Or.inl (Or.inl (hm₁.2 ha.1))
  let f : (U : SSet.{u}) ⟶ C := Subcomplex.homOfLE hU ≫ k
  have hf : f ≫ π = U.ι ≫ snd _ _ ≫ w := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_
    change π.app Δ (k.app Δ ⟨z.1, hU _ z.2⟩) = w.app Δ z.1.2
    rcases hU _ z.2 with (h | h) | h
    · rw [hk Δ _ (Or.inl h), hg₁ Δ _ h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ)
        ((_, z.1.2) : ((Δ[1] : SSet.{u}) ⊗ X).obj Δ)
    · rw [hk Δ _ (Or.inr h), hg₂ Δ _ h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ Δ)
        ((_, z.1.2) : ((Δ[1] : SSet.{u}) ⊗ X).obj Δ)
    · rw [hk₀ Δ _ h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hH Δ)
        ((z.1.1, ⟨z.1.2, h⟩) : ((Δ[2] : SSet.{u}) ⊗ (A : SSet.{u})).obj Δ)
  have := (innerAnodyneExtensions_unionProd_ι' (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex) A
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) _ (mem_innerFibrations π)
  have sq : CommSq f U.ι π (snd _ _ ≫ w) := ⟨hf⟩
  have hl : ∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[2] : SSet.{u}) ⊗ X).obj Δ) (h : z ∈ U.obj Δ),
      sq.lift.app Δ z = k.app Δ ⟨z, hU _ h⟩ := fun Δ z h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left Δ) ⟨z, h⟩
  have hmem : ∀ {Δ : SimplexCategoryᵒᵖ} (t : (Δ[2] : SSet.{u}).obj Δ) (e a : Fin 3),
      (∀ i, SSet.stdSimplex.asOrderHom t i = e) → a ≠ e → a ≠ 1 →
        t ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj Δ := fun t e a ht hae ha1 => by
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨a, ?_⟩
    rintro (⟨i, hi⟩ | h)
    · exact hae (hi.symm.trans (ht i))
    · exact ha1 h
  refine ⟨sq.lift, sq.fac_right, fun Δ t x ht => ?_, fun Δ t x ht => ?_, fun Δ t x => ?_⟩
  · have h : ((t, x) : ((Δ[2] : SSet.{u}) ⊗ X).obj Δ) ∈ P₁.obj Δ :=
      hm₁.2 fun i => (ht i).trans_ne (by decide)
    refine (hl Δ (t, x) ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr (hmem t 0 2 ht (by decide) (by decide))))).trans ?_
    refine (hk Δ _ (Or.inl h)).trans ((hg₁ Δ _ h).trans ?_)
    exact congrArg (Q₁.app Δ)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun i => congrArg (Fin.predAbove (1 : Fin 2)) (ht i)) rfl)
  · have h : ((t, x) : ((Δ[2] : SSet.{u}) ⊗ X).obj Δ) ∈ P₂.obj Δ :=
      hm₂.2 fun i => (ht i).trans_ne (by decide)
    refine (hl Δ (t, x) ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr (hmem t 2 0 ht (by decide) (by decide))))).trans ?_
    refine (hk Δ _ (Or.inr h)).trans ((hg₂ Δ _ h).trans ?_)
    exact congrArg (Q₂.app Δ)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun i => congrArg (Fin.predAbove (0 : Fin 2)) (ht i)) rfl)
  · refine (hl Δ (t, x.1) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl x.2))).trans ?_
    exact hk₀ Δ (t, x.1) x.2

variable {π θ}

/-- A family of arrows over the image of `θ`, as a family among those arrows. -/
def toArrowsOverEdge (f : T ⟶ underObjects R c)
    (hf : homotopy f ≫ π = snd _ _ ≫ baseEdge π θ) :
    T ⟶ (arrowsOverEdge π θ : SSet.{u}) :=
  Subcomplex.lift f (range_le_arrowsOverEdge f hf)

omit [InnerFibration π] [Quasicategory S] in
/-- The family is the one given. -/
theorem toArrowsOverEdge_ι (f : T ⟶ underObjects R c)
    (hf : homotopy f ≫ π = snd _ _ ≫ baseEdge π θ) :
    toArrowsOverEdge f hf ≫ (arrowsOverEdge π θ).ι = f :=
  Subcomplex.lift_ι _ _

/-- The two outer levels of a triangle. -/
abbrev outerTime : (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  SSet.stdSimplex.map (SimplexCategory.δ 1)

/-- The triangle is collapsed to the interval at its first two levels. -/
abbrev collapseLow : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ 0)

/-- The triangle is collapsed to the interval at its last two levels. -/
abbrev collapseHigh : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ 1)

omit [InnerFibration π] [Quasicategory S] in
/-- Data on the two ends of a cylinder and over a part of it, glued, with the values on each. -/
theorem exists_glued {B : SSet.{u}} (P : B.Subcomplex) (GS : (P : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (g₀ g₁ : B ⟶ C) (h₀ : ι₀ ≫ GS = P.ι ≫ g₀) (h₁ : ι₁ ≫ GS = P.ι ≫ g₁)
    (v : B ⊗ Δ[1] ⟶ S) (hGS : GS ≫ π = (P.ι ▷ Δ[1]) ≫ v) (hg₀ : g₀ ≫ π = ι₀ ≫ v)
    (hg₁ : g₁ ≫ π = ι₁ ≫ v) :
    ∃ e : (P.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C,
      e ≫ π = Subfunctor.ι _ ≫ v ∧
      (∀ d y, y.1.2 = endSimplex d 0 → e.app d y = g₀.app d y.1.1) ∧
      (∀ d y, y.1.2 = endSimplex d 1 → e.app d y = g₁.app d y.1.1) ∧
      ∀ d y (hy : y.1.1 ∈ P.obj d), e.app d y = GS.app d (⟨y.1.1, hy⟩, y.1.2) := by
  obtain ⟨e, he₀, he₁, heP⟩ := exists_glueEnds P GS g₀ g₁ h₀ h₁
  refine ⟨e, ?_, he₀, he₁, heP⟩
  ext k ⟨⟨c, t⟩, ht⟩
  change π.app k (e.app k _) = v.app k (c, t)
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 ht with h | h
  · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
    fin_cases j
    · exact (congrArg (π.app k) (he₀ _ _ rfl)).trans (congrArg (fun φ => φ.app k c) hg₀)
    · exact (congrArg (π.app k) (he₁ _ _ rfl)).trans (congrArg (fun φ => φ.app k c) hg₁)
  · exact (congrArg (π.app k) (heP _ _ h)).trans
      (congrArg (fun φ => φ.app k (⟨c, h⟩, t)) hGS)

/-- The inclusion of the parameters at a time. -/
abbrev atTimeMap (ε : Fin 2) (X : SSet.{u}) : X ⟶ (Δ[1] : SSet.{u}) ⊗ X :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm ε)) (𝟙 X)

section Completion

variable (T' : T.Subcomplex) {a G : T ⊗ Δ[1] ⟶ C} {F : T ⟶ D}
  {b₀ : (T' : SSet.{u}) ⊗ Δ[1] ⟶ D} {Q₀ : ((T' : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}

omit [InnerFibration π] [Quasicategory S] in
/-- The top of the squares lies over the start of the image. -/
theorem top_app (ha : a ≫ π = SSet.const (π.app _ c)) (hG₀ : ι₀ ≫ G = ι₁ ≫ a)
    (hG : G ≫ π = snd _ _ ≫ baseEdge π θ) {Δ : SimplexCategoryᵒᵖ} (x : T.obj Δ)
    (t : (Δ[1] : SSet.{u}).obj Δ) :
    π.app Δ (a.app Δ (x, t)) = (baseEdge π θ).app Δ (endSimplex Δ 0) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ha Δ)
    ((x, t) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ha Δ)
    ((x, endSimplex Δ 1) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ)).symm.trans ?_
  refine (congrArg (π.app Δ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ Δ) x)).symm.trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hG Δ)
    ((x, endSimplex Δ 0) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ)

/-- The square from a diagonal to `G`, with top `a` and constant right side. -/
theorem exists_lowerSquare (ha₀ : ι₀ ≫ a = SSet.const c) (ha : a ≫ π = SSet.const (π.app _ c))
    (hG₀ : ι₀ ≫ G = ι₁ ≫ a) (hG₁ : ι₁ ≫ G = F ≫ R) (hG : G ≫ π = snd _ _ ≫ baseEdge π θ)
    (hb₁ : ι₁ ≫ b₀ = T'.ι ≫ F)
    (hQ₀ : ι₀ ≫ Q₀ = T'.ι ▷ Δ[1] ≫ a) (hQ₁ : ι₁ ≫ Q₀ = b₀ ≫ R)
    (hQG : ι₁ ▷ Δ[1] ≫ Q₀ = T'.ι ▷ Δ[1] ≫ G)
    (hQ : Q₀ ≫ π = snd _ _ ≫ baseEdge π θ) :
    ∃ l : (Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1]) ⟶ C, l ≫ π = snd _ _ ≫ snd _ _ ≫ baseEdge π θ ∧
      atTimeMap 1 (T ⊗ Δ[1]) ≫ l = G ∧ ι₀ ≫ atTimeMap 0 (T ⊗ Δ[1]) ≫ l = SSet.const c ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj Δ) (x : T.obj Δ),
        l.app Δ (t, (x, endSimplex Δ 0)) = a.app Δ (x, t)) ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj Δ) (x : T.obj Δ),
        l.app Δ (t, (x, endSimplex Δ 1)) = R.app Δ (F.app Δ x)) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (t s : (Δ[1] : SSet.{u}).obj Δ) (x : (T' : SSet.{u}).obj Δ),
        l.app Δ (t, (x.1, s)) = Q₀.app Δ ((x, (mapOfPair maxTime).app Δ (t, s)), s) := by
  have hcorner : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (T' : SSet.{u}).obj Δ),
      Q₀.app Δ ((x, endSimplex Δ 1), endSimplex Δ 1) = R.app Δ (F.app Δ x.1) := fun {Δ} x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hQ₁ Δ)
        ((x, endSimplex Δ 1) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ)).trans
      (congrArg (R.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app hb₁ Δ) x))
  have hGend : ∀ {Δ : SimplexCategoryᵒᵖ} (x : T.obj Δ),
      G.app Δ (x, endSimplex Δ 1) = R.app Δ (F.app Δ x) := fun {Δ} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ Δ) x
  have hFR : F ≫ R ≫ π = ι₁ ≫ snd _ _ ≫ baseEdge π θ := by
    rw [← hG, ← Category.assoc ι₁, hG₁, Category.assoc]
  have hA : ∀ k : (T ⊗ (Δ[1] : SSet.{u})) _⦋0⦌,
      k ∈ (T'.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) := fun k =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  let A : (T ⊗ (Δ[1] : SSet.{u})).Subcomplex := T'.unionProd ∂Δ[1]
  -- the square from a diagonal to `G`
  let S₁ : ((Δ[1] : SSet.{u}) ⊗ T).Subcomplex := T'.preimage (snd _ _)
  let toT₁ : (S₁ : SSet.{u}) ⟶ (T' : SSet.{u}) :=
    Subcomplex.lift (S₁.ι ≫ snd _ _) (by rintro Δ _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨e₁, he₁p, he₁₀, he₁₁, he₁S⟩ := exists_glued S₁
    (lift (lift (fst _ _ ≫ toT₁) (fst _ _ ≫ S₁.ι ≫ fst _ _)) (snd _ _) ≫
      reTime (T' : SSet.{u}) maxTime ≫ Q₀)
    (lift (snd _ _) (fst _ _) ≫ a) (snd _ _ ≫ F ≫ R) (π := π)
    (by
      ext Δ ⟨⟨t, x⟩, hx⟩
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hQ₀ Δ)
        ((⟨x, hx⟩, t) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ))
      refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.ext _ _ fun i => max_eq_left (Fin.zero_le _))
    (by
      ext Δ ⟨⟨t, x⟩, hx⟩
      refine Eq.trans ?_ (hcorner ⟨x, hx⟩)
      refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.ext _ _ fun i => max_eq_right (Fin.le_last _))
    (snd _ _ ≫ baseEdge π θ)
    (by simp only [Category.assoc, hQ]; rfl)
    (by
      ext Δ x
      exact top_app ha hG₀ hG x.2 x.1)
    (by rw [Category.assoc, Category.assoc, hFR]; rfl)
  let g : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ C :=
    Subcomplex.lift (lift (lift (fst _ _) (snd _ _ ≫ A.ι ≫ fst _ _)) (snd _ _ ≫ A.ι ≫ snd _ _))
      (by
        rintro Δ _ ⟨z, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2
          ((Subcomplex.mem_unionProd_iff _ _ _).1 z.2.2)) ≫ e₁
  obtain ⟨l, hlA, hl₁, hlp⟩ := exists_lift_homotopy_one (p := π) A hA g G
    (snd _ _ ≫ snd _ _ ≫ baseEdge π θ)
    (by
      ext Δ ⟨⟨x, s⟩, hx⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (he₁₀ Δ _ rfl).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ Δ) x).symm
        · exact (he₁₁ Δ _ rfl).trans (hGend x).symm
      · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hQG Δ)
          ((⟨x, h⟩, s) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ))
        refine (he₁S Δ ⟨((endSimplex Δ 1, x), s), (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inr h)⟩ h).trans ?_
        refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
        exact SSet.stdSimplex.ext _ _ fun i => max_eq_left (Fin.le_last _))
    (by rw [Category.assoc, he₁p]; rfl) hG
    fun n z _ hz => by
      have hs : z.2 (Fin.last (n + 1)) = 1 := (endpoints_of_notMem_boundary fun h =>
        hz ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))).2
      let x₁ : T _⦋0⦌ :=
        T.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op z.1
      refine ⟨(Edge.InvStruct.invStructId (R.app _ (F.app _ x₁))).ofEq ?_⟩
      refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ g).trans
        (congrArg (g.app _) (yonedaEquiv_lift_id_const _))).symm
      refine ((he₁₁ (op ⦋1⦌) _ (SSet.stdSimplex.ext _ _ fun i => hs)).trans ?_).symm
      exact ((congrArg (R.app _) (σ_naturality_apply F 0 x₁)).trans (σ_naturality_apply R 0 _))
  have hlA' : ∀ {Δ : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj Δ) (x : (A : SSet.{u}).obj Δ),
      l.app Δ (t, x.1) = g.app Δ (t, x) := fun {Δ} t x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hlA Δ)
      ((t, x) : ((Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})).obj Δ)
  have hl0 : ∀ {Δ : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj Δ) (x : T.obj Δ),
      l.app Δ (t, (x, endSimplex Δ 0)) = a.app Δ (x, t) := fun {Δ} t x =>
    (hlA' t ⟨_, mem_unionProd_endSimplex T' x 0⟩).trans (he₁₀ Δ _ rfl)
  have hl1 : ∀ {Δ : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj Δ) (x : T.obj Δ),
      l.app Δ (t, (x, endSimplex Δ 1)) = R.app Δ (F.app Δ x) := fun {Δ} t x =>
    (hlA' t ⟨_, mem_unionProd_endSimplex T' x 1⟩).trans (he₁₁ Δ _ rfl)
  have hlS : ∀ {Δ : SimplexCategoryᵒᵖ} (t s : (Δ[1] : SSet.{u}).obj Δ)
      (x : (T' : SSet.{u}).obj Δ), l.app Δ (t, (x.1, s)) =
        Q₀.app Δ ((x, (mapOfPair maxTime).app Δ (t, s)), s) := fun {Δ} t s x =>
    (hlA' t ⟨_, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)⟩).trans
      (he₁S Δ ⟨((t, x.1), s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)⟩ x.2)
  refine ⟨l, hlp, hl₁, ?_, fun _ => hl0, fun _ => hl1, fun _ => hlS⟩
  ext Δ x
  exact (hl0 (endSimplex Δ 0) x).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀ Δ) x)

omit [InnerFibration π] [Quasicategory S] in
/-- The square from `θ` to a diagonal, with constant top, from a homotopy among the arrows over
the image of `θ`. -/
theorem exists_upperSquare (hθ : IsStronglyInitial (arrowVertex π θ))
    (dF : T ⊗ Δ[1] ⟶ C) (hd₀ : ι₀ ≫ dF = SSet.const c) (hd₁ : ι₁ ≫ dF = F ≫ R)
    (hdF : dF ≫ π = snd _ _ ≫ baseEdge π θ)
    (hdS : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj Δ) (x : (T' : SSet.{u}).obj Δ),
      dF.app Δ (x.1, s) =
        Q₀.app Δ ((x, (mapOfPair maxTime).app Δ (endSimplex Δ 0, s)), s))
    (ha₀ : ι₀ ≫ a = SSet.const c)
    (hb₀ : ι₀ ≫ b₀ = SSet.const d) (hb₁ : ι₁ ≫ b₀ = T'.ι ≫ F)
    (hQ₀ : ι₀ ≫ Q₀ = T'.ι ▷ Δ[1] ≫ a) (hQ₁ : ι₁ ≫ Q₀ = b₀ ≫ R)
    (hQθ : ι₀ ▷ Δ[1] ≫ Q₀ = snd _ _ ≫ SSet.yonedaEquiv.symm θ.edge)
    (hQ : Q₀ ≫ π = snd _ _ ≫ baseEdge π θ) :
    ∃ (b : T ⊗ Δ[1] ⟶ D) (Q₁ : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C),
      Q₁ ≫ π = snd _ _ ≫ baseEdge π θ ∧ ι₀ ≫ Q₁ = SSet.const c ∧ ι₁ ≫ Q₁ = b ≫ R ∧
      ι₀ ≫ b = SSet.const d ∧ ι₁ ≫ b = F ∧ T'.ι ▷ Δ[1] ≫ b = b₀ ∧
      ι₀ ▷ Δ[1] ≫ Q₁ = snd _ _ ≫ SSet.yonedaEquiv.symm θ.edge ∧
      ι₁ ▷ Δ[1] ≫ Q₁ = dF ∧
      T'.ι ▷ Δ[1] ▷ Δ[1] ≫ Q₁ = reTime (T' : SSet.{u}) minTime ≫ Q₀ := by
  let f₁ := toArrowsOverEdge (θ := θ) (mk F dF hd₀ hd₁) (by rw [homotopy_mk]; exact hdF)
  let Q₁ := reTime (T' : SSet.{u}) minTime ≫ Q₀
  have hQ₁₀ : ι₀ ≫ Q₁ = SSet.const c := by
    ext Δ ⟨x, t⟩
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hQ₀ Δ)
      ((x, endSimplex Δ 0) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀ Δ) x.1))
    refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
    exact SSet.stdSimplex.ext _ _ fun i => min_eq_right (Fin.zero_le _)
  have hQ₁₁ : ι₁ ≫ Q₁ = b₀ ≫ R := by
    ext Δ ⟨x, t⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hQ₁ Δ)
      ((x, t) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ))
    refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
    exact SSet.stdSimplex.ext _ _ fun i => min_eq_left (Fin.le_last _)
  let h₀ := toArrowsOverEdge (θ := θ) (mk b₀ Q₁ hQ₁₀ hQ₁₁)
    (by rw [homotopy_mk, Category.assoc, hQ]; rfl)
  let v₀ : (arrowsOverEdge π θ : SSet.{u}) _⦋0⦌ := arrowVertex π θ
  have hh₀ : ι₀ ≫ h₀ = SSet.const v₀ := by
    rw [← cancel_mono (arrowsOverEdge π θ).ι, Category.assoc, toArrowsOverEdge_ι, const_comp]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, hb₀, const_comp]
      exact congrArg SSet.const (base_ofEdge θ).symm
    · rw [homotopy_comp, homotopy_mk]
      refine Eq.trans ?_ (homotopy_const_ofEdge θ _).symm
      ext Δ ⟨x, s⟩
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hQθ Δ)
        ((x, s) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ))
      refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.ext _ _ fun i => min_eq_left (Fin.zero_le _)
  have hh₁ : ι₁ ≫ h₀ = (T'.ι ≫ f₁) ≫ 𝟙 _ := by
    rw [← cancel_mono (arrowsOverEdge π θ).ι]
    simp only [Category.comp_id, Category.assoc, h₀, f₁, toArrowsOverEdge_ι]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, hb₁, Category.assoc, mk_base]
    · rw [homotopy_comp, homotopy_comp, homotopy_mk, homotopy_mk]
      ext Δ ⟨x, s⟩
      refine Eq.trans ?_ (hdS Δ s x).symm
      refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.ext _ _ fun i =>
        (min_eq_right (Fin.le_last _)).trans (max_eq_right (Fin.zero_le _)).symm
  have sq : CommSq (mk (T'.ι ≫ f₁) h₀ hh₀ hh₁) T'.ι (base (𝟙 _) v₀) f₁ := ⟨mk_base _ _ _ _⟩
  have := trivialFibrations_base_of_isStronglyInitial hθ T'.ι
    (MorphismProperty.monomorphisms.infer_property _)
  let H := homotopy sq.lift ≫ (arrowsOverEdge π θ).ι
  have hH₀ : ι₀ ≫ H = SSet.const (ofEdge θ) := by
    rw [← Category.assoc, (homotopy_ends _).1, const_comp]
    rfl
  have hH₁ : ι₁ ≫ H = mk F dF hd₀ hd₁ := by
    rw [← Category.assoc, (homotopy_ends _).2, Category.comp_id, sq.fac_right, toArrowsOverEdge_ι]
  have hHS : T'.ι ▷ Δ[1] ≫ H = mk b₀ Q₁ hQ₁₀ hQ₁₁ := by
    rw [← Category.assoc, ← homotopy_comp, sq.fac_left, homotopy_mk, toArrowsOverEdge_ι]
  have hHp : homotopy H ≫ π = snd _ _ ≫ baseEdge π θ := by
    have e : H ≫ imageArrows π R c = SSet.const ((imageArrows π R c).app _ (ofEdge θ)) := by
      refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_
      obtain ⟨φ, hφ⟩ :=
        (Subcomplex.mem_ofSimplex_obj_iff _ _).1 ((homotopy sq.lift).app Δ x).2
      exact hφ.symm.trans (congrArg (fun ψ : Δ.unop ⟶ ⦋0⦌ =>
        (underObjects (𝟙 S) (π.app _ c)).map ψ.op _)
        (Subsingleton.elim _ _))
    have h := congrArg (fun f => homotopy f) e
    simp only [homotopy_comp, homotopy_mk] at h
    rw [← Category.assoc, ← homotopy_comp, Category.comp_id] at h
    refine h.trans ?_
    rw [← const_comp (g := imageArrows π R c), homotopy_comp, homotopy_mk, ← Category.assoc,
      ← homotopy_comp, Category.comp_id, homotopy_const_ofEdge_comp]
  refine ⟨H ≫ base R c, homotopy H, hHp, (homotopy_ends H).1,
    (homotopy_ends H).2.trans rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hH₀, const_comp]
    exact congrArg SSet.const (base_ofEdge θ)
  · rw [← Category.assoc, hH₁, mk_base]
  · rw [← Category.assoc, hHS, mk_base]
  · rw [← homotopy_comp, hH₀, homotopy_const_ofEdge]
  · rw [← homotopy_comp, hH₁, homotopy_mk]
  · rw [← homotopy_comp, hHS, homotopy_mk]

omit [InnerFibration π] [Quasicategory S] in
/-- The data for composing the two squares over the part where they are given or constant. -/
theorem exists_compositeData (ha : a ≫ π = SSet.const (π.app _ c)) (hG₀ : ι₀ ≫ G = ι₁ ≫ a)
    (hG : G ≫ π = snd _ _ ≫ baseEdge π θ) (hQ₀ : ι₀ ≫ Q₀ = T'.ι ▷ Δ[1] ≫ a)
    (hQ₁ : ι₁ ≫ Q₀ = b₀ ≫ R) (hQ : Q₀ ≫ π = snd _ _ ≫ baseEdge π θ) (b : T ⊗ Δ[1] ⟶ D)
    (hbS : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (T' : SSet.{u}).obj Δ) (t : (Δ[1] : SSet.{u}).obj Δ),
      b.app Δ (x.1, t) = b₀.app Δ (x, t))
    (hb : b ≫ R ≫ π = ι₁ ≫ snd _ _ ≫ baseEdge π θ) :
    ∃ Hc : (Δ[2] : SSet.{u}) ⊗
        (T'.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C,
      Hc ≫ π = snd _ _ ≫ Subfunctor.ι _ ≫ snd _ _ ≫ baseEdge π θ ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (x : T.obj Δ) h,
        Hc.app Δ (t, ⟨(x, endSimplex Δ 0), h⟩) = a.app Δ (x, collapseLow.app Δ t)) ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (x : T.obj Δ) h,
        Hc.app Δ (t, ⟨(x, endSimplex Δ 1), h⟩) =
          R.app Δ (b.app Δ (x, collapseHigh.app Δ t))) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (t : (Δ[2] : SSet.{u}).obj Δ) (s : (Δ[1] : SSet.{u}).obj Δ)
        (x : (T' : SSet.{u}).obj Δ) h, Hc.app Δ (t, ⟨(x.1, s), h⟩) =
          Q₀.app Δ ((x, (mapOfPair middleTime).app Δ (t, s)), s) := by
  let S₂ : ((Δ[2] : SSet.{u}) ⊗ T).Subcomplex := T'.preimage (snd _ _)
  let toT₂ : (S₂ : SSet.{u}) ⟶ (T' : SSet.{u}) :=
    Subcomplex.lift (S₂.ι ≫ snd _ _) (by rintro Δ _ ⟨x, rfl⟩; exact x.2)
  obtain ⟨e₂, he₂p, he₂₀, he₂₁, he₂S⟩ := exists_glued S₂
    (lift (lift (fst _ _ ≫ toT₂)
      (lift (fst _ _ ≫ S₂.ι ≫ fst _ _) (snd _ _) ≫ mapOfPair middleTime)) (snd _ _) ≫ Q₀)
    (lift (snd _ _) (fst _ _ ≫ collapseLow) ≫ a)
    (lift (snd _ _) (fst _ _ ≫ collapseHigh) ≫ b ≫ R) (π := π)
    (by
      ext Δ ⟨⟨t, x⟩, hx⟩
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hQ₀ Δ)
        ((⟨x, hx⟩, collapseLow.app Δ t) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ))
      refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.ext _ _ fun i =>
        (by decide : ∀ k : Fin 3, middleTime (k, 0) = Fin.predAbove (0 : Fin 2) k) _)
    (by
      ext Δ ⟨⟨t, x⟩, hx⟩
      refine Eq.trans ?_ (((ConcreteCategory.congr_hom (NatTrans.congr_app hQ₁ Δ)
        ((⟨x, hx⟩, collapseHigh.app Δ t) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ))).trans
          (congrArg (R.app Δ) (hbS Δ ⟨x, hx⟩ (collapseHigh.app Δ t))).symm)
      refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.ext _ _ fun i =>
        (by decide : ∀ k : Fin 3, middleTime (k, 1) = Fin.predAbove (1 : Fin 2) k) _)
    (snd _ _ ≫ baseEdge π θ)
    (by simp only [Category.assoc, hQ]; rfl)
    (by
      ext Δ x
      exact top_app ha hG₀ hG x.2 (collapseLow.app Δ x.1))
    (by rw [Category.assoc, Category.assoc, hb]; rfl)
  let A : (T ⊗ (Δ[1] : SSet.{u})).Subcomplex := T'.unionProd ∂Δ[1]
  let Hc : (Δ[2] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ C :=
    Subcomplex.lift (lift (lift (fst _ _) (snd _ _ ≫ A.ι ≫ fst _ _)) (snd _ _ ≫ A.ι ≫ snd _ _))
      (by
        rintro Δ _ ⟨z, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2
          ((Subcomplex.mem_unionProd_iff _ _ _).1 z.2.2)) ≫ e₂
  exact ⟨Hc, by rw [Category.assoc, he₂p]; rfl, fun Δ _ _ _ => he₂₀ Δ _ rfl,
    fun Δ _ _ _ => he₂₁ Δ _ rfl, fun Δ t s x _ =>
      he₂S Δ ⟨((t, x.1), s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)⟩ x.2⟩

/-- **Completion of squares.**  A family of squares with left side `θ` and given top `a` and
bottom `G` has a right side, relative to the parameters where one is given. -/
theorem exists_square (hθ : IsStronglyInitial (arrowVertex π θ))
    (ha₀ : ι₀ ≫ a = SSet.const c) (ha : a ≫ π = SSet.const (π.app _ c))
    (hG₀ : ι₀ ≫ G = ι₁ ≫ a) (hG₁ : ι₁ ≫ G = F ≫ R) (hG : G ≫ π = snd _ _ ≫ baseEdge π θ)
    (hb₀ : ι₀ ≫ b₀ = SSet.const d) (hb₁ : ι₁ ≫ b₀ = T'.ι ≫ F)
    (hQ₀ : ι₀ ≫ Q₀ = T'.ι ▷ Δ[1] ≫ a) (hQ₁ : ι₁ ≫ Q₀ = b₀ ≫ R)
    (hQθ : ι₀ ▷ Δ[1] ≫ Q₀ = snd _ _ ≫ SSet.yonedaEquiv.symm θ.edge)
    (hQG : ι₁ ▷ Δ[1] ≫ Q₀ = T'.ι ▷ Δ[1] ≫ G)
    (hQ : Q₀ ≫ π = snd _ _ ≫ baseEdge π θ) :
    ∃ (b : T ⊗ Δ[1] ⟶ D) (Q : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C),
      ι₀ ≫ b = SSet.const d ∧ ι₁ ≫ b = F ∧ ι₀ ≫ Q = a ∧ ι₁ ≫ Q = b ≫ R ∧
      ι₀ ▷ Δ[1] ≫ Q = snd _ _ ≫ SSet.yonedaEquiv.symm θ.edge ∧ ι₁ ▷ Δ[1] ≫ Q = G ∧
      Q ≫ π = snd _ _ ≫ baseEdge π θ ∧ T'.ι ▷ Δ[1] ≫ b = b₀ ∧
      T'.ι ▷ Δ[1] ▷ Δ[1] ≫ Q = Q₀ := by
  obtain ⟨l, hlp, hl₁, hd₀, hl0, hl1, hlS⟩ :=
    exists_lowerSquare T' ha₀ ha hG₀ hG₁ hG hb₁ hQ₀ hQ₁ hQG hQ
  let dF : T ⊗ Δ[1] ⟶ C := atTimeMap 0 _ ≫ l
  have hd₁ : ι₁ ≫ dF = F ≫ R := by
    ext Δ x
    exact hl1 Δ (endSimplex Δ 0) x
  obtain ⟨b, H, hHp, hH₀, hH₁, hH0, hH1, hHb, hHθ, hHd, hHQ⟩ := exists_upperSquare T' hθ dF hd₀ hd₁
    (by rw [Category.assoc, hlp, lift_snd_assoc, Category.id_comp])
    (fun Δ s x => hlS Δ (endSimplex Δ 0) s x) ha₀ hb₀ hb₁ hQ₀ hQ₁ hQθ hQ
  let A : (T ⊗ (Δ[1] : SSet.{u})).Subcomplex := T'.unionProd ∂Δ[1]
  -- the two squares are composed
  have hbS : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (T' : SSet.{u}).obj Δ)
      (t : (Δ[1] : SSet.{u}).obj Δ), b.app Δ (x.1, t) = b₀.app Δ (x, t) := fun Δ x t =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hHb Δ)
      ((x, t) : ((T' : SSet.{u}) ⊗ Δ[1]).obj Δ)
  obtain ⟨Hc, hHcp, hHc₀, hHc₁, hHcS⟩ := exists_compositeData T' ha hG₀ hG hQ₀ hQ₁ hQ b hbS (by
    rw [← hHp, ← Category.assoc ι₁, hH₁, Category.assoc])
  have hHh : ∀ {Δ : SimplexCategoryᵒᵖ} (x : T.obj Δ) (s : (Δ[1] : SSet.{u}).obj Δ),
      H.app Δ ((x, endSimplex Δ 1), s) = l.app Δ (endSimplex Δ 0, (x, s)) :=
    fun {Δ} x s => ConcreteCategory.congr_hom (NatTrans.congr_app hHd Δ)
      ((x, s) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ)
  obtain ⟨K, hKp, hK₀, hK₂, hKA⟩ := exists_composite π A (snd _ _ ≫ baseEdge π θ)
    (timeFirst T ≫ H) l (fun Δ z => hHh z.1 z.2) Hc
    (by rw [Category.assoc, hHp]; rfl) hlp hHcp
    (fun Δ t ⟨⟨x, s⟩, hx⟩ ht => by
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hHc₀ Δ _ x _).trans ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ Δ)
            ((x, collapseHigh.app Δ t) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ)).symm
          refine Eq.trans (b := a.app Δ (x, endSimplex Δ 0))
            (congrArg (a.app Δ) (Prod.ext rfl ?_))
            (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀ Δ) x)
          exact SSet.stdSimplex.ext _ _ fun j =>
            (by decide : ∀ k : Fin 3, k ≠ 2 → Fin.predAbove (0 : Fin 2) k = 0) _ (ht j)
        · exact (hHc₁ Δ _ x _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
            hH₁ Δ) ((x, collapseHigh.app Δ t) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ)).symm
      · refine (hHcS Δ _ s ⟨x, h⟩ _).trans ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hHQ Δ)
          (((⟨x, h⟩, collapseHigh.app Δ t), s) :
            (((T' : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj Δ)).symm
        refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
        exact SSet.stdSimplex.ext _ _ fun j => (by decide : ∀ (k : Fin 3) (r : Fin 2), k ≠ 2 →
          middleTime (k, r) = minTime (Fin.predAbove (1 : Fin 2) k, r)) _ _ (ht j))
    (fun Δ t ⟨⟨x, s⟩, hx⟩ ht => by
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (hHc₀ Δ _ x _).trans (hl0 Δ _ x).symm
        · refine (hHc₁ Δ _ x _).trans (Eq.trans ?_ (hl1 Δ (collapseLow.app Δ t) x).symm)
          refine congrArg (R.app Δ) (Eq.trans (b := b.app Δ (x, endSimplex Δ 1))
            (congrArg (b.app Δ) (Prod.ext rfl ?_))
            (ConcreteCategory.congr_hom (NatTrans.congr_app
              hH1 Δ) x))
          exact SSet.stdSimplex.ext _ _ fun j =>
            (by decide : ∀ k : Fin 3, k ≠ 0 → Fin.predAbove (1 : Fin 2) k = 1) _ (ht j)
      · refine (hHcS Δ _ s ⟨x, h⟩ _).trans (Eq.trans ?_ (hlS Δ (collapseLow.app Δ t) s ⟨x, h⟩).symm)
        refine congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)
        exact SSet.stdSimplex.ext _ _ fun j => (by decide : ∀ (k : Fin 3) (r : Fin 2), k ≠ 0 →
          middleTime (k, r) = maxTime (Fin.predAbove (0 : Fin 2) k, r)) _ _ (ht j))
  let Q : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (fst _ _ ≫ snd _ _ ≫ outerTime) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ K
  refine ⟨b, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hH0
  · exact hH1
  · ext Δ ⟨x, t⟩
    refine (hKA Δ (outerTime.app Δ t) ⟨_, mem_unionProd_endSimplex T' x 0⟩).trans
      ((hHc₀ Δ _ x _).trans (congrArg (a.app Δ) (Prod.ext rfl ?_)))
    exact SSet.stdSimplex.ext _ _ fun j => (by decide : ∀ k : Fin 2,
      Fin.predAbove (0 : Fin 2) (Fin.succAbove (1 : Fin 3) k) = k) _
  · ext Δ ⟨x, t⟩
    refine (hKA Δ (outerTime.app Δ t) ⟨_, mem_unionProd_endSimplex T' x 1⟩).trans
      ((hHc₁ Δ _ x _).trans (congrArg (fun w => R.app Δ (b.app Δ w)) (Prod.ext rfl ?_)))
    exact SSet.stdSimplex.ext _ _ fun j => (by decide : ∀ k : Fin 2,
      Fin.predAbove (1 : Fin 2) (Fin.succAbove (1 : Fin 3) k) = k) _
  · ext Δ ⟨x, s⟩
    refine (hK₀ Δ (outerTime.app Δ (endSimplex Δ 0)) (x, s) fun _ => rfl).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hHθ Δ)
        ((x, s) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ))
  · ext Δ ⟨x, s⟩
    exact (hK₂ Δ (outerTime.app Δ (endSimplex Δ 1)) (x, s) fun _ => rfl).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ Δ)
        ((x, s) : (T ⊗ (Δ[1] : SSet.{u})).obj Δ))
  · rw [Category.assoc, hKp]
    rfl
  · ext Δ ⟨x, t⟩
    exact hbS Δ x t
  · ext Δ ⟨⟨x, t⟩, s⟩
    refine (hKA Δ (outerTime.app Δ t)
      ⟨(x.1, s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)⟩).trans
        ((hHcS Δ _ s x _).trans (congrArg (Q₀.app Δ) (Prod.ext (Prod.ext rfl ?_) rfl)))
    exact SSet.stdSimplex.ext _ _ fun j => (by decide : ∀ k r : Fin 2,
      middleTime (Fin.succAbove (1 : Fin 3) k, r) = k) _ _

end Completion

end LanglandsTheory.SquareCompletion

end
