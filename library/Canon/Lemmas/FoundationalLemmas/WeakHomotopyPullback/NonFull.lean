import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.SSet.MappingSpacePoint
import Canon.Lemmas.SSet.MappingSpaceVertex
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.CategoryTheory.SingleObj

/-!
# A strict pullback of quasi-categories whose comparison functor is not full

Label every ordered pair of positions of a simplex by a truth value. The simplicial set of these
labellings is a quasi-category with only one morphism between two vertices in its homotopy
category. The nerve of the monoid `ℕ` maps to it by marking the pairs whose composite is not `1`;
the strict fibre over the unmarked labelling is the point, while every endomorphism of the monoid
agrees with the identity in the homotopy category of the base.

* `FoundationalLemmas.NonFull.markedPairs`: the base.
* `FoundationalLemmas.NonFull.isPullback_mark`: the strict fibre is the point.
* `FoundationalLemmas.NonFull.not_full`: the comparison functor of that square is not full at
  `A = Δ[0]`.
-/

open CategoryTheory SimplicialCategory Limits Simplicial Opposite SSet
open scoped MonoidalCategory

namespace FoundationalLemmas.NonFull

/-- The simplicial set whose `n`-simplices label each ordered pair of positions by a truth
value. -/
def markedPairs : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → Fin (m.unop.len + 1) → Bool
  map f := TypeCat.ofHom fun x i j ↦ x (f.unop.toOrderHom i) (f.unop.toOrderHom j)

/-- The composite of the arrows of a simplex of the nerve of the monoid `ℕ` between two
positions. -/
def composite {m : SimplexCategoryᵒᵖ} (x : (nerve (SingleObj ℕ)).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j) : ℕ :=
  x.map (homOfLE h)

/-- The marking of the nerve of the monoid `ℕ`: a pair `i ≤ j` is marked when the composite from
`i` to `j` is not `1`. -/
def mark : nerve (SingleObj ℕ) ⟶ markedPairs where
  app m := TypeCat.ofHom fun x i j ↦
    if h : i ≤ j then decide (composite x h ≠ 1) else false
  naturality m m' f := by
    ext x
    funext i j
    show (if h : i ≤ j then decide (composite x (f.unop.toOrderHom.monotone h) ≠ 1) else false) =
      if h : f.unop.toOrderHom i ≤ f.unop.toOrderHom j then decide (composite x h ≠ 1) else false
    by_cases hij : i ≤ j
    · rw [dif_pos hij, dif_pos (f.unop.toOrderHom.monotone hij)]
    · rw [dif_neg hij]
      split_ifs with h
      · have e : f.unop.toOrderHom i = f.unop.toOrderHom j :=
          le_antisymm h (f.unop.toOrderHom.monotone (le_of_not_ge hij))
        symm
        rw [decide_eq_false_iff_not, not_not]
        have key : ∀ (a b : Fin (m.unop.len + 1)) (hab : a ≤ b), a = b →
            composite x hab = 1 := by
          rintro a b hab rfl
          exact x.map_id a
        exact key _ _ h e
      · rfl

/-- The unmarked labelling, as a map from the point. -/
def unmarked : (Δ[0] : SSet.{0}) ⟶ markedPairs :=
  yonedaEquiv.symm (fun _ _ ↦ false)

/-- The nerve of the monoid `ℕ` has one vertex. -/
def base : (Δ[0] : SSet.{0}) ⟶ nerve (SingleObj ℕ) :=
  const (nerveEquiv.symm (SingleObj.star ℕ))

/-- The strict fibre of the marking over the unmarked labelling is the point. -/
theorem isPullback_mark : IsPullback base (𝟙 (Δ[0] : SSet.{0})) mark unmarked := by
  have hw : base ≫ mark = 𝟙 _ ≫ unmarked := by
    ext m t
    funext i j
    show (if h : i ≤ j then decide (composite (base.app m t) h ≠ 1) else false) = false
    split_ifs with h
    · rw [decide_eq_false_iff_not, not_not]
      rfl
    · rfl
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) (fun s ↦ ?_)
    (fun s ↦ Category.comp_id _) (fun s l _ hl ↦ (Category.comp_id l).symm.trans hl)⟩⟩
  ext m t
  show base.app m (s.snd.app m t) = s.fst.app m t
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
  have h := congrFun (congrFun (congrArg (fun φ : s.pt ⟶ markedPairs ↦ φ.app m t) s.condition) i) j
  change (if h : i ≤ j then decide (composite (s.fst.app m t) h ≠ 1) else false) = false at h
  rw [dif_pos (leOfHom g), decide_eq_false_iff_not, not_not] at h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ((congrArg (s.fst.app m t).map (Subsingleton.elim g _)).trans h).symm

/-- The labelling of an edge of the standard simplex read off a map from a horn. -/
noncomputable def hornLabel {n : ℕ} {k : Fin (n + 1)}
    (σ : (Λ[n, k] : SSet.{0}) ⟶ markedPairs) (a b : Fin (n + 1)) (h : a ≤ b) (s t : Fin 2) :
    Bool :=
  open Classical in
  if he : stdSimplex.edge n a b h ∈ (horn.{0} n k).obj _ then σ.app _ ⟨_, he⟩ s t else false

/-- `markedPairs` is a quasi-category: the pairs outside a horn may be left unmarked. -/
instance quasicategory_markedPairs : Quasicategory markedPairs where
  hornFilling' n k σ _ _ := by
    classical
    refine ⟨yonedaEquiv.symm fun a b ↦ if h : a ≤ b then hornLabel σ a b h 0 1
      else hornLabel σ b a (le_of_not_ge h) 1 0, ?_⟩
    ext m x
    funext i j
    obtain ⟨x, hx⟩ := x
    have key : ∀ (i j : Fin (m.unop.len + 1)) (hij : i ≤ j) (s t : Fin 2),
        hornLabel σ (stdSimplex.asOrderHom x i) (stdSimplex.asOrderHom x j)
          ((stdSimplex.asOrderHom x).monotone hij) s t = σ.app _ ⟨x, hx⟩ (![i, j] s) (![i, j] t)
      := by
      intro i j hij s t
      let f : ⦋1⦌ ⟶ m.unop := SimplexCategory.Hom.mk ⟨![i, j], by
        rw [Fin.monotone_iff_le_succ]; intro l; fin_cases l; exact hij⟩
      have hf : Δ[n + 2].map f.op x = stdSimplex.edge (n + 2) (stdSimplex.asOrderHom x i)
          (stdSimplex.asOrderHom x j) ((stdSimplex.asOrderHom x).monotone hij) := by
        refine stdSimplex.ext _ _ fun l ↦ ?_
        fin_cases l <;> rfl
      rw [hornLabel, dif_pos (hf ▸ (horn _ k).map f.op hx)]
      have hn := congrFun (congrFun (NatTrans.naturality_apply σ f.op ⟨x, hx⟩) s) t
      refine Eq.trans ?_ hn
      exact congrArg (fun e : (Λ[n + 2, k] : SSet.{0}) _⦋1⦌ ↦ σ.app _ e s t) (Subtype.ext hf.symm)
    show σ.app m ⟨x, hx⟩ i j = if h : stdSimplex.asOrderHom x i ≤ stdSimplex.asOrderHom x j
      then hornLabel σ _ _ h 0 1 else hornLabel σ _ _ (le_of_not_ge h) 1 0
    rcases le_total i j with hij | hij
    · rw [dif_pos ((stdSimplex.asOrderHom x).monotone hij)]
      exact (key i j hij 0 1).symm
    · split_ifs with h
      · have e : stdSimplex.asOrderHom x i = stdSimplex.asOrderHom x j :=
          le_antisymm h ((stdSimplex.asOrderHom x).monotone hij)
        have h₁ := key j i hij 1 0
        have h₂ := key j j le_rfl 0 1
        have h₃ := key j j le_rfl 1 0
        simp only [← e] at h₁ h₂ h₃ ⊢
        exact h₁.symm.trans (h₃.trans h₂.symm)
      · exact (key j i hij 1 0).symm

section Homotopy

open SimplexCategory.Truncated SimplicialObject.Truncated

/-- A chosen edge between two vertices of `markedPairs`. -/
def chosenEdge (x y : markedPairs _⦋0⦌) : SSet.Edge x y :=
  SSet.Edge.mk (fun i j ↦ if i = 0 ∧ j = 0 then x 0 0 else if i = 1 ∧ j = 1 then y 0 0 else false)
    (by funext i j; fin_cases i; fin_cases j; rfl)
    (by funext i j; fin_cases i; fin_cases j; rfl)

/-- Any three edges between three vertices of `markedPairs` bound a triangle. -/
def triangle {x y z : markedPairs _⦋0⦌} (e₀₁ : SSet.Edge x y) (e₁₂ : SSet.Edge y z)
    (e₀₂ : SSet.Edge x z) : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
  SSet.Edge.CompStruct.mk
    (fun i j ↦ ![![e₀₁.edge 0 0, e₀₁.edge 0 1, e₀₂.edge 0 1],
      ![e₀₁.edge 1 0, e₀₁.edge 1 1, e₁₂.edge 0 1],
      ![e₀₂.edge 1 0, e₁₂.edge 1 0, e₁₂.edge 1 1]] i j)
    (by
      funext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by
      funext i j; fin_cases i <;> fin_cases j <;> try rfl
      exact (congrFun (congrFun e₀₁.tgt_eq 0) 0).trans (congrFun (congrFun e₁₂.src_eq 0) 0).symm)
    (by
      funext i j; fin_cases i <;> fin_cases j <;> try rfl
      · exact (congrFun (congrFun e₀₁.src_eq 0) 0).trans (congrFun (congrFun e₀₂.src_eq 0) 0).symm
      · exact (congrFun (congrFun e₁₂.tgt_eq 0) 0).trans (congrFun (congrFun e₀₂.tgt_eq 0) 0).symm)

/-- The homotopy category of `markedPairs` has at most one morphism between two objects. -/
theorem subsingleton_hom_markedPairs (X Y : hoFunctor.obj markedPairs) :
    Subsingleton (X ⟶ Y) := by
  let V := (truncation 2).obj markedPairs
  let G : InducedCategory (Discrete PUnit.{1}) (fun _ : markedPairs _⦋0⦌ ↦ ⟨PUnit.unit⟩) ⥤
      V.HomotopyCategory :=
    { obj := fun x ↦ Truncated.HomotopyCategory.mk x
      map := fun {x y} _ ↦ Truncated.HomotopyCategory.homMk (chosenEdge x y).toTruncated
      map_id := fun (x : markedPairs _⦋0⦌) ↦ ((Category.comp_id _).symm.trans
        (congrArg (Truncated.HomotopyCategory.homMk (chosenEdge x x).toTruncated ≫ ·)
          (Truncated.HomotopyCategory.homMk_id (V := V) x)).symm).trans
        ((Truncated.HomotopyCategory.homMk_comp_homMk
          (triangle (chosenEdge x x) (SSet.Edge.id x) (SSet.Edge.id x))).trans
            (Truncated.HomotopyCategory.homMk_id (V := V) x))
      map_comp := fun {x y z} _ _ ↦ (Truncated.HomotopyCategory.homMk_comp_homMk
        (triangle (chosenEdge x y) (chosenEdge y z) (chosenEdge x z))).symm }
  let L : V.HomotopyCategory ⥤
      InducedCategory (Discrete PUnit.{1}) (fun _ : markedPairs _⦋0⦌ ↦ ⟨PUnit.unit⟩) :=
    Truncated.HomotopyCategory.lift (fun x ↦ x) (fun _ ↦ ⟨𝟙 _⟩)
      (fun _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
      (fun _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
  have hLG : L ⋙ G = 𝟭 _ := by
    refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) fun x y e ↦ ?_
    simp only [Functor.id_map]
    show Truncated.HomotopyCategory.homMk (chosenEdge x y).toTruncated =
      Truncated.HomotopyCategory.homMk e
    have t := Truncated.HomotopyCategory.homMk_comp_homMk
      (triangle (SSet.Edge.id x) (SSet.Edge.ofTruncated e) (chosenEdge x y))
    exact t.symm.trans ((congrArg (· ≫ Truncated.HomotopyCategory.homMk e)
      (Truncated.HomotopyCategory.homMk_id x)).trans (Category.id_comp _))
  refine ⟨fun _ _ ↦ ?_⟩
  have : (L ⋙ G).Faithful := hLG ▸ inferInstance
  have : L.Faithful := Functor.Faithful.of_comp L G
  exact L.map_injective (InducedCategory.hom_ext (Subsingleton.elim _ _))

/-- The mapping space from the point to a simplicial set whose homotopy category has at most one
morphism between two objects has the same property. -/
theorem subsingleton_hom_sHom_zero {X : SSet.{0}}
    (hX : ∀ a b : hoFunctor.obj X, Subsingleton (a ⟶ b))
    (a b : hoFunctor.obj (sHom Δ[0] X)) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ ↦ (Cat.equivOfIso (hoFunctor.mapIso (sHomStdSimplexZeroIso X))).functor.map_injective
    ((hX _ _).elim _ _)⟩

/-- The comparison functor of the fibre square of the marking is not full at `A = Δ[0]`: the
endomorphism `2` of the monoid has no preimage. -/
theorem not_full :
    ¬ ∀ {z z' : hoFunctor.obj (sHom Δ[0] (Δ[0] : SSet.{0}))}
      (u : (hoEHomMap Δ[0] base).obj z ⟶ (hoEHomMap Δ[0] base).obj z')
      (v : (hoEHomMap Δ[0] (𝟙 (Δ[0] : SSet.{0}))).obj z ⟶
        (hoEHomMap Δ[0] (𝟙 (Δ[0] : SSet.{0}))).obj z'),
      Arrow.mk ((hoEHomMap Δ[0] mark).map u) = Arrow.mk ((hoEHomMap Δ[0] unmarked).map v) →
      ∃ w : z ⟶ z', (hoEHomMap Δ[0] base).map w = u ∧
        (hoEHomMap Δ[0] (𝟙 (Δ[0] : SSet.{0}))).map w = v := by
  intro h
  let z : hoFunctor.obj (sHom Δ[0] (Δ[0] : SSet.{0})) :=
    (hoFunctor.obj.equiv _).symm (homEquiv' _ _ (𝟙 _))
  let e := Cat.equivOfIso (hoSHomStdSimplexZeroNerveIso (SingleObj ℕ))
  obtain ⟨u, hu⟩ := e.functor.map_surjective
    (X := (hoEHomMap Δ[0] base).obj z) (Y := (hoEHomMap Δ[0] base).obj z) (2 : ℕ)
  have hsq : hoEHomMap Δ[0] base ⋙ hoEHomMap Δ[0] mark =
      hoEHomMap Δ[0] (𝟙 (Δ[0] : SSet.{0})) ⋙ hoEHomMap Δ[0] unmarked := by
    simp only [hoEHomMap, ← Cat.Hom.comp_toFunctor, ← Functor.map_comp, ← eHomWhiskerLeft_comp,
      isPullback_mark.w]
  obtain ⟨w, hw, -⟩ := h u ((hoEHomMap Δ[0] (𝟙 (Δ[0] : SSet.{0}))).map (𝟙 z)) (by
    refine Eq.trans ?_ (congrArg (fun G ↦ Arrow.mk (G.map (𝟙 z))) hsq)
    exact congrArg Arrow.mk
      ((subsingleton_hom_sHom_zero subsingleton_hom_markedPairs _ _).elim _ _))
  have hw' : w = 𝟙 z := (subsingleton_hom_sHom_zero
    (fun (a b : ((truncation 2).obj (Δ[0] : SSet.{0})).HomotopyCategory) ↦
      (inferInstance : Subsingleton (a ⟶ b))) z z).elim _ _
  rw [hw', CategoryTheory.Functor.map_id] at hw
  rw [← hw, CategoryTheory.Functor.map_id] at hu
  have h12 : (1 : ℕ) = 2 := hu
  exact absurd h12 (by decide)

end Homotopy

end FoundationalLemmas.NonFull
