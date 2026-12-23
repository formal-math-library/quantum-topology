import Canon.Lemmas.HigherCat.SquareLoopsBasePoint

/-!
# Sums of loops at the corner of a square with contractible sides

A component of the corner of a square with contractible sides is the sum of two others at a point
when the classes of their loops at the image of the point compose to its class. Sums depend only
on the component of the point, have that component as unit, exist uniquely and are carried to
sums by maps of squares.

## Main definitions and results

* `HigherCat.IsLoopSum`, with `HigherCat.isLoopSum_congr`, `HigherCat.existsUnique_isLoopSum`,
  `HigherCat.isLoopSum_point_left`, `HigherCat.isLoopSum_point_right`.
* `HigherCat.isLoopSum_map`, `HigherCat.isLoopSum_map_iff`: maps of squares.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace HigherCat

/-- Classes of loops with composite classes stay so under a map. -/
theorem π₀LoopClass_map_comp {M M' : SSet.{u}} {q : Δ[0] ⟶ M} {q' : Δ[0] ⟶ M'} (γ : M ⟶ M')
    (h : q ≫ γ = 𝟙 Δ[0] ≫ q') {r s t : SSet.π₀ (hoPullback q q)}
    (e : π₀LoopClass q q t = π₀LoopClass q q r ≫ π₀LoopClass q q s) :
    π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h) t) =
      π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h) r) ≫
        π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h) s) := by
  obtain rfl : q' = q ≫ γ := (Category.id_comp _).symm.trans h.symm
  change π₀LoopClass _ _ (SSet.mapπ₀ (pathsMap γ q q) t) =
    π₀LoopClass _ _ (SSet.mapπ₀ (pathsMap γ q q) r) ≫
      π₀LoopClass _ _ (SSet.mapπ₀ (pathsMap γ q q) s)
  rw [π₀LoopClass_mapπ₀, π₀LoopClass_mapπ₀, π₀LoopClass_mapπ₀, e]
  exact (hoMap γ).map_comp _ _

/-- Along a weak equivalence composite classes come from composite classes. -/
theorem π₀LoopClass_map_comp_iff {M M' : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex M']
    {q : Δ[0] ⟶ M} {q' : Δ[0] ⟶ M'} {γ : M ⟶ M'} (hγ : IsWeakEquivalence γ)
    (h : q ≫ γ = 𝟙 Δ[0] ≫ q') {r s t : SSet.π₀ (hoPullback q q)} :
    π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h) t) =
        π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h) r) ≫
          π₀LoopClass q' q' (SSet.mapπ₀ (hoPullback.map (𝟙 _) (𝟙 _) γ h h) s) ↔
      π₀LoopClass q q t = π₀LoopClass q q r ≫ π₀LoopClass q q s := by
  have := kanComplex_stdSimplex_zero.{u}
  refine ⟨fun e => ?_, π₀LoopClass_map_comp γ h⟩
  obtain ⟨t', ht⟩ := (bijective_π₀LoopClass q q).2 (π₀LoopClass q q r ≫ π₀LoopClass q q s)
  rw [← ht]
  refine congrArg _ ((isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_id Δ[0]) hγ h h).bijective_mapπ₀.1
      ((bijective_π₀LoopClass q' q').1 (e.trans (π₀LoopClass_map_comp γ h ht).symm)))

variable {A L R M : SSet.{u}} {a : A ⟶ L} {b : A ⟶ R} {f : L ⟶ M} {g : R ⟶ M}
  [SSet.KanComplex L] [SSet.KanComplex R] [SSet.KanComplex M] (w : a ≫ f = b ≫ g)
  (hw : IsWeakEquivalence (hoPullback.lift w)) (hL : IsWeakEquivalence (toUnit L))
  (hR : IsWeakEquivalence (toUnit R))

/-- The class of the loop of a component of the corner, at a point. -/
abbrev squareLoopClass (z : Δ[0] ⟶ A) (c : SSet.π₀ A) :
    hoVertex (SSet.yonedaEquiv (z ≫ a ≫ f)) ⟶ hoVertex (SSet.yonedaEquiv (z ≫ a ≫ f)) :=
  π₀LoopClass _ _ (squareLoopsEquiv w hw hL hR z (q := z ≫ a ≫ f) rfl c)

/-- A component is the sum of two others when its loop at the point has the composite class. -/
def IsLoopSum (z : Δ[0] ⟶ A) (r s t : SSet.π₀ A) : Prop :=
  squareLoopClass w hw hL hR z t = squareLoopClass w hw hL hR z r ≫ squareLoopClass w hw hL hR z s

/-- The loops may be based at the image with another name. -/
theorem isLoopSum_iff {z : Δ[0] ⟶ A} {q : Δ[0] ⟶ M} (hq : z ≫ a ≫ f = q) {r s t : SSet.π₀ A} :
    IsLoopSum w hw hL hR z r s t ↔
      π₀LoopClass q q (squareLoopsEquiv w hw hL hR z hq t) =
        π₀LoopClass q q (squareLoopsEquiv w hw hL hR z hq r) ≫
          π₀LoopClass q q (squareLoopsEquiv w hw hL hR z hq s) := by
  subst hq
  rfl

/-- **Sums depend only on the component of the point.** -/
theorem isLoopSum_congr [SSet.KanComplex A] {z z' : Δ[0] ⟶ A}
    (h : SSet.π₀.mk (SSet.yonedaEquiv z) = SSet.π₀.mk (SSet.yonedaEquiv z'))
    {r s t : SSet.π₀ A} :
    IsLoopSum w hw hL hR z r s t ↔ IsLoopSum w hw hL hR z' r s t := by
  obtain ⟨D⟩ := nonempty_edge_of_π₀_mk_eq A h
  let γ := edgeHom ((D.map (a ≫ f)).ofEq (SSet.yonedaEquiv_comp _ _).symm
    (SSet.yonedaEquiv_comp _ _).symm)
  have conj : ∀ m, squareLoopClass w hw hL hR z m ≫ γ = γ ≫ squareLoopClass w hw hL hR z' m :=
    π₀LoopClass_squareLoopsEquiv_comp w hw hL hR z z' D
  have : IsIso γ := isIso_of_kanComplex _
  have chain : ∀ m m', (squareLoopClass w hw hL hR z m ≫ squareLoopClass w hw hL hR z m') ≫ γ =
      γ ≫ (squareLoopClass w hw hL hR z' m ≫ squareLoopClass w hw hL hR z' m') := fun m m' =>
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (conj m')).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (conj m)).trans (Category.assoc _ _ _)
  exact ⟨fun e => (cancel_epi γ).1 ((conj t).symm.trans
      ((congrArg (· ≫ γ) e).trans (chain r s))),
    fun e => (cancel_mono γ).1 ((conj t).trans
      ((congrArg (γ ≫ ·) e).trans (chain r s).symm))⟩

/-- The class at the point of its component is the identity. -/
theorem squareLoopClass_point (z : Δ[0] ⟶ A) :
    squareLoopClass w hw hL hR z (SSet.π₀.mk (SSet.yonedaEquiv z)) = 𝟙 _ := by
  rw [squareLoopClass, squareLoopsEquiv_mk]
  exact loopClass_constLoop _

/-- The component of the point is a left unit. -/
theorem isLoopSum_point_left (z : Δ[0] ⟶ A) (s : SSet.π₀ A) :
    IsLoopSum w hw hL hR z (SSet.π₀.mk (SSet.yonedaEquiv z)) s s := by
  rw [IsLoopSum, squareLoopClass_point, Category.id_comp]

/-- The component of the point is a right unit. -/
theorem isLoopSum_point_right (z : Δ[0] ⟶ A) (r : SSet.π₀ A) :
    IsLoopSum w hw hL hR z r (SSet.π₀.mk (SSet.yonedaEquiv z)) r := by
  rw [IsLoopSum, squareLoopClass_point, Category.comp_id]

/-- **Sums exist and are unique.** -/
theorem existsUnique_isLoopSum (z : Δ[0] ⟶ A) (r s : SSet.π₀ A) :
    ∃! t, IsLoopSum w hw hL hR z r s t :=
  ((bijective_π₀LoopClass _ _).comp
    (squareLoopsEquiv w hw hL hR z (q := z ≫ a ≫ f) rfl).bijective).existsUnique
      (squareLoopClass w hw hL hR z r ≫ squareLoopClass w hw hL hR z s)

variable {A' L' R' M' : SSet.{u}} [SSet.KanComplex L'] [SSet.KanComplex R'] [SSet.KanComplex M']
  {a' : A' ⟶ L'} {b' : A' ⟶ R'} {f' : L' ⟶ M'} {g' : R' ⟶ M'} (w' : a' ≫ f' = b' ≫ g')
  (hw' : IsWeakEquivalence (hoPullback.lift w')) (hL' : IsWeakEquivalence (toUnit L'))
  (hR' : IsWeakEquivalence (toUnit R')) {ω : A ⟶ A'} {α : L ⟶ L'} {β : R ⟶ R'} {γ : M ⟶ M'}
  (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β) (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
include ha hb hf hg

omit [SSet.KanComplex L] [SSet.KanComplex R] [SSet.KanComplex M] [SSet.KanComplex L']
  [SSet.KanComplex R'] [SSet.KanComplex M'] hb hg in
/-- The images of the point in the bases agree. -/
theorem comp_eq_map_point (z : Δ[0] ⟶ A) :
    (z ≫ a ≫ f) ≫ γ = 𝟙 Δ[0] ≫ (z ≫ ω) ≫ a' ≫ f' := by
  rw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc, hf, reassoc_of% ha]

/-- **Maps of squares carry sums to sums.** -/
theorem isLoopSum_map {z : Δ[0] ⟶ A} {r s t : SSet.π₀ A}
    (h : IsLoopSum w hw hL hR z r s t) :
    IsLoopSum w' hw' hL' hR' (z ≫ ω) (SSet.mapπ₀ ω r) (SSet.mapπ₀ ω s) (SSet.mapπ₀ ω t) := by
  have e := squareLoopsEquiv_map w hw hL hR w' hw' hL' hR' ha hb hf hg z (q := z ≫ a ≫ f) rfl
    (z ≫ ω) rfl (q' := (z ≫ ω) ≫ a' ≫ f') rfl (comp_eq_map_point ha hf z)
  rw [IsLoopSum, squareLoopClass, squareLoopClass, squareLoopClass, e, e, e]
  exact π₀LoopClass_map_comp γ _ h

/-- Maps of squares that are weak equivalences on the bases reflect sums. -/
theorem isLoopSum_map_iff (hγ : IsWeakEquivalence γ) {z : Δ[0] ⟶ A} {r s t : SSet.π₀ A} :
    IsLoopSum w' hw' hL' hR' (z ≫ ω) (SSet.mapπ₀ ω r) (SSet.mapπ₀ ω s) (SSet.mapπ₀ ω t) ↔
      IsLoopSum w hw hL hR z r s t := by
  have e := squareLoopsEquiv_map w hw hL hR w' hw' hL' hR' ha hb hf hg z (q := z ≫ a ≫ f) rfl
    (z ≫ ω) rfl (q' := (z ≫ ω) ≫ a' ≫ f') rfl (comp_eq_map_point ha hf z)
  rw [IsLoopSum, squareLoopClass, squareLoopClass, squareLoopClass, e, e, e]
  exact π₀LoopClass_map_comp_iff hγ _

end HigherCat

end
