import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# Families on correspondences with values in an ordered monoid

Let a functor `F` to sets give the points over the operations and let the coefficients be an
ordered commutative monoid `G`, as a symmetric monoidal infinity-category.  An object of the family
on correspondences over a tuple of colours is then a function with values in `G` on the points over
each colour, and there is an edge over an operator `f` just when on the points over each operation
of `f` the product of the functions of the inputs is at most the function of the output.

## Main definitions and results

* `InfinityCat.OrderedCorrespondence.object`: the object of a tuple of functions, with
  `object_injective` and `exists_eq_object`.
* `InfinityCat.OrderedCorrespondence.exists_edge_iff`: the edges.
* `InfinityCat.isCoCartesianEdge_whiskerLeft_iff`: coCartesian edges of a constant family.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- In a constant family an edge is coCartesian when its fibre part is. -/
theorem isCoCartesianEdge_whiskerLeft_iff {B X S : SSet.{u}} (q : X ⟶ S) (e : (B ⊗ X) _⦋1⦌) :
    IsCoCartesianEdge (B ◁ q) e ↔ IsCoCartesianEdge q e.2 := by
  constructor
  · intro h n σ₀ τ hσ he
    let d : ⦋n + 2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨fun i => if i = 0 then 0 else 1, fun i j h => by
      dsimp only
      split_ifs with hi hj
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (Fin.le_zero_iff.1 (h.trans_eq ‹_›)) hi
      · exact le_rfl⟩
    let b : Δ[n + 2] ⟶ B := SSet.stdSimplex.map d ≫ SSet.yonedaEquiv.symm e.1
    have hb : b.app _ (Λ[n + 2, 0].ι.app _ (hornInitialEdge n)) = e.1 := by
      have hd : (SSet.stdSimplex.map d).app _ (Λ[n + 2, 0].ι.app _ (hornInitialEdge n)) =
          SSet.yonedaEquiv (𝟙 Δ[1]) := by
        ext i
        fin_cases i <;> rfl
      change (SSet.yonedaEquiv.symm e.1).app _ ((SSet.stdSimplex.map d).app _ _) = _
      rw [hd]
      simp
    obtain ⟨σ, h₁, h₂⟩ := h n (lift (Λ[n + 2, 0].ι ≫ b) σ₀) (lift b τ) (by
      rw [lift_whiskerLeft, hσ, comp_lift]) (Prod.ext hb he)
    refine ⟨σ ≫ snd _ _, ?_, ?_⟩
    · simpa using congr($h₁ ≫ snd _ _)
    · simpa using congr($h₂ ≫ snd _ _)
  · intro h n σ₀ τ hσ he
    obtain ⟨σ, h₁, h₂⟩ := h n (σ₀ ≫ snd _ _) (τ ≫ snd _ _) (by
      have := congr($hσ ≫ snd _ _)
      simpa using this) (congrArg Prod.snd he)
    refine ⟨lift (τ ≫ fst _ _) σ, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
      CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · have := congr($hσ ≫ fst _ _)
      simpa using this.symm
    · simpa using h₁
    · simp
    · simpa using h₂

/-- A position goes to the one whose place in the chain is the image of its own. -/
theorem SubOperation.leavesMap_eq_some_iff {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}}
    {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ} (f : x ⟶ y) (i : Fin x.leaves.card)
    (j : Fin y.leaves.card) : SubOperation.leavesMap f i = some j ↔
      positionMap π (σ.map (homOfLE f.level_le)) (x.leaves.orderEmbOfFin rfl i) =
        some (y.leaves.orderEmbOfFin rfl j) := by
  have e (b) (h : b ∈ y.leaves) :
      (y.leaves.orderIsoOfFin rfl).symm ⟨b, h⟩ = j ↔ b = y.leaves.orderEmbOfFin rfl j :=
    (OrderIso.symm_apply_eq _).trans Subtype.ext_iff
  rw [SubOperation.leavesMap, Option.bind_eq_some_iff]
  refine ⟨fun ⟨b, hb, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · by_cases hm : b ∈ y.leaves
    · rw [dif_pos hm] at h
      rw [hb, (e b hm).1 (Option.some_injective _ h)]
    · rw [dif_neg hm] at h
      simp at h
  · rw [dif_pos (y.leaves.orderEmbOfFin_mem rfl j)]
    exact congrArg some ((e _ _).2 rfl)

namespace OrderedElements

variable {C : Type u} [Category.{0} C] (H : C ⥤ PartOrd.{u}) {E : Type*} [Category.{0} E]
  (Q : E ⥤ C)

/-- The functor to ordered elements given by a lax family of elements. -/
def liftFunctor (v : ∀ x, H.obj (Q.obj x)) (hv : ∀ {x y} (g : x ⟶ y), H.map (Q.map g) (v x) ≤ v y) :
    E ⥤ OrderedElements H where
  obj x := ⟨Q.obj x, v x⟩
  map g := ⟨Q.map g, hv g⟩
  map_id x := Subtype.ext (Q.map_id x)
  map_comp f g := Subtype.ext (Q.map_comp f g)

/-- Every functor to ordered elements over `Q` is of this form. -/
theorem exists_eq_liftFunctor (Φ : E ⥤ OrderedElements H) (h : Φ ⋙ OrderedElements.π H = Q) :
    ∃ (v : ∀ x, H.obj (Q.obj x)) (hv : ∀ {x y} (g : x ⟶ y), H.map (Q.map g) (v x) ≤ v y),
      Φ = liftFunctor H Q v hv := by
  subst h
  exact ⟨fun x => (Φ.obj x).val, fun g => (Φ.map g).2, rfl⟩

end OrderedElements

namespace OrderedCorrespondence

open OrderedMonoidModule (monoidFunctor proj)

variable {O : Type 1} [Category.{0} O] {π : O ⥤ FinPtd.{1}} (F : Operation π ⥤ Type) (G : Type 1)
  [CommMonoid G] [PartialOrder G] [MulLeftMono G] {B : SSet.{1}} (β : nerve F.Elements ⟶ B)
  {n : ℕ} (σ : ComposableArrows O n)

/-- The points over the operations. -/
abbrev spaces : nerve F.Elements ⟶ nerve (Operation π) := nerveMap (CategoryOfElements.π F)

/-- The constant family of symmetric monoidal infinity-categories given by the ordered monoid. -/
abbrev coefficients (B : SSet.{1}) :
    B ⊗ nerve (OrderedElements (monoidFunctor G)) ⟶ B ⊗ NFin.{1} :=
  B ◁ proj G

/-- The points over the parts of a chain. -/
abbrev Point : Type 1 := (SubOperation.toOperation σ ⋙ F).Elements

/-- The part under a point. -/
abbrev toPart : Point F σ ⥤ SubOperation π σ := CategoryOfElements.π _

/-- The points over the parts of a chain, as a category. -/
def pointsIso : nerve (Point F σ) ≅ partPoints (spaces F) σ :=
  (isPullback_nerve_elementsBaseMap (SubOperation.toOperation σ) F).isoPullback

theorem pointsIso_inv_fst : (pointsIso F σ).inv ≫ nerveMap (toPart F σ) = pullback.fst _ _ :=
  IsPullback.isoPullback_inv_fst _

theorem pointsIso_hom_fst : (pointsIso F σ).hom ≫ pullback.fst _ _ = nerveMap (toPart F σ) :=
  IsPullback.isoPullback_hom_fst _

theorem pointsIso_hom_snd :
    (pointsIso F σ).hom ≫ pullback.snd _ _ = nerveMap (elementsBaseMap _ F) :=
  IsPullback.isoPullback_hom_snd _

/-- The positions of the part under a point. -/
abbrev positions : Point F σ ⥤ FinPtd.{1} := toPart F σ ⋙ SubOperation.toFinPtd σ

variable {F G σ} in
/-- Functions on the points over the parts of a chain, one for each position of the part: they are
at most the function of the next level and restrict to smaller parts of the same level. -/
structure IsTuple (v : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)) : Prop where
  le {x y : Point F σ} (g : x ⟶ y) : (monoidFunctor G).map ((positions F σ).map g) (v x) ≤ v y
  eq {x y : Point F σ} (g : x ⟶ y) : x.1.level = y.1.level →
    (monoidFunctor G).map ((positions F σ).map g) (v x) = v y

variable {F G σ} {v : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)}

/-- The section of a tuple of functions. -/
def toSection (hv : IsTuple v) :
    partPoints (spaces F) σ ⟶ B ⊗ nerve (OrderedElements (monoidFunctor G)) :=
  lift (pullback.snd _ _ ≫ β) ((pointsIso F σ).inv ≫
    nerveMap (OrderedElements.liftFunctor _ (positions F σ) v hv.le))

theorem toSection_fst (hv : IsTuple v) :
    toSection β hv ≫ fst _ _ = pullback.snd _ _ ≫ β :=
  lift_fst _ _

theorem toSection_snd (hv : IsTuple v) : toSection β hv ≫ snd _ _ = (pointsIso F σ).inv ≫
    nerveMap (OrderedElements.liftFunctor _ (positions F σ) v hv.le) :=
  lift_snd _ _

theorem isCorrespondenceSection_toSection (hv : IsTuple v) :
    IsCorrespondenceSection (spaces F) β (coefficients G B) σ (toSection β hv) := by
  refine ⟨?_, fun e he => ?_⟩
  · exact (lift_whiskerLeft _ _ _).trans (congrArg (lift _)
      (congrArg (· ≫ nerveMap (SubOperation.toFinPtd σ)) (pointsIso_inv_fst F σ)))
  · refine (isCoCartesianEdge_whiskerLeft_iff _ _).2 ?_
    obtain ⟨x, y, g, hg⟩ := ComposableArrows.mk₁_surjective ((pointsIso F σ).inv.app _ e)
    have h : ((toSection β hv).app _ e).2 = ComposableArrows.mk₁
        ((OrderedElements.liftFunctor _ (positions F σ) v hv.le).map g) :=
      (congrArg ((nerveMap (OrderedElements.liftFunctor _ (positions F σ) v hv.le)).app _) hg).trans
        (nerveMap_app_mk₁ _ _)
    refine h ▸ (OrderedElements.isCoCartesianEdge_iff _ _).2 (hv.eq g ?_)
    have h₁ := congr($(pointsIso_inv_fst F σ).app _ e)
    have h₂ : (nerveMap (toPart F σ)).app (op ⦋1⦌) ((pointsIso F σ).inv.app _ e) =
        (nerveMap (toPart F σ)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
      congrArg ((nerveMap (toPart F σ)).app (op ⦋1⦌)) hg
    exact (congrArg SubOperation.IsLevelEdge (h₁.symm.trans h₂)).mp he

/-- Every section comes from a tuple of functions. -/
theorem exists_toSection
    {s : partPoints (spaces F) σ ⟶ B ⊗ nerve (OrderedElements (monoidFunctor G))}
    (hs : IsCorrespondenceSection (spaces F) β (coefficients G B) σ s) :
    ∃ (v : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)) (hv : IsTuple v),
      s = toSection β hv := by
  let Φ := functorOfNerveMap ((pointsIso F σ).hom ≫ s ≫ snd _ _)
  have hΦ : nerveMap Φ = (pointsIso F σ).hom ≫ s ≫ snd _ _ := nerveMap_functorOfNerveMap _
  have hs₁ : s ≫ snd _ _ ≫ proj G = pullback.fst _ _ ≫ nerveMap (SubOperation.toFinPtd σ) := by
    have h := congr($(hs.1) ≫ snd _ _)
    simp only [partPoints.base, Category.assoc, whiskerLeft_snd, lift_snd] at h
    exact h
  have h₂ : nerveMap (Φ ⋙ OrderedElements.π (monoidFunctor G)) = nerveMap (positions F σ) := by
    have h₃ : nerveMap Φ ≫ proj G = (pointsIso F σ).hom ≫ s ≫ snd _ _ ≫ proj G := by
      rw [hΦ, Category.assoc, Category.assoc]
    have h₄ : (pointsIso F σ).hom ≫ pullback.fst _ _ ≫ nerveMap (SubOperation.toFinPtd σ) =
        nerveMap (toPart F σ) ≫ nerveMap (SubOperation.toFinPtd σ) := by
      rw [← Category.assoc, pointsIso_hom_fst]
    exact h₃.trans ((congrArg ((pointsIso F σ).hom ≫ ·) hs₁).trans h₄)
  obtain ⟨v, hv, h⟩ := OrderedElements.exists_eq_liftFunctor _ _ Φ (NerveCone.nerveMap_injective h₂)
  refine ⟨v, ⟨hv, fun {x y} g hg => ?_⟩, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · have h₃ := congr($(pointsIso_hom_fst F σ).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    have h₄ := (isCoCartesianEdge_whiskerLeft_iff _ _).1 (hs.2 ((pointsIso F σ).hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)) ((congrArg SubOperation.IsLevelEdge h₃).mpr hg))
    have h₅ : (s.app (op ⦋1⦌) ((pointsIso F σ).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ g))).2 =
        ComposableArrows.mk₁ ((OrderedElements.liftFunctor _ (positions F σ) v hv).map g) := by
      rw [← nerveMap_app_mk₁, ← h, hΦ]
      rfl
    exact (OrderedElements.isCoCartesianEdge_iff _ _).1 (h₅ ▸ h₄)
  · have h₃ := congr($(hs.1) ≫ fst _ _)
    simp only [partPoints.base, Category.assoc, whiskerLeft_fst, lift_fst] at h₃
    exact h₃.trans (lift_fst _ _).symm
  · rw [toSection, lift_snd, ← h, hΦ, Iso.inv_hom_id_assoc]

theorem toSection_injective {v' : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)}
    (hv : IsTuple v) (hv' : IsTuple v') (h : toSection β hv = toSection β hv') : v = v' := by
  have h₁ := congr((pointsIso F σ).hom ≫ $h ≫ snd _ _)
  simp only [toSection, lift_snd, Iso.hom_inv_id_assoc] at h₁
  funext x
  have h₂ := CategoryTheory.Functor.congr_obj (NerveCone.nerveMap_injective h₁) x
  injection h₂

/-- A point over a part of a restricted chain. -/
abbrev restrictPoint {m : ℕ} (τ : Fin (m + 1) →o Fin (n + 1)) :
    Point F (σ.whiskerLeft τ.monotone.functor) ⥤ Point F σ :=
  elementsBaseMap (SubOperation.restrict σ τ) (SubOperation.toOperation σ ⋙ F)

/-- The functions on the points over the parts of a restricted chain. -/
abbrev restrictTuple (v : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)) {m : ℕ}
    (τ : Fin (m + 1) →o Fin (n + 1)) (x : Point F (σ.whiskerLeft τ.monotone.functor)) :
    (monoidFunctor G).obj ((positions F (σ.whiskerLeft τ.monotone.functor)).obj x) :=
  v ((restrictPoint τ).obj x)

theorem IsTuple.restrict (hv : IsTuple v) {m : ℕ} (τ : Fin (m + 1) →o Fin (n + 1)) :
    IsTuple (restrictTuple v τ) :=
  ⟨fun g => hv.le ((restrictPoint τ).map g),
    fun g h => hv.eq ((restrictPoint τ).map g) (congrArg τ h)⟩

theorem restrict_toSection (hv : IsTuple v) {m : ℕ} (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict (spaces F) σ τ ≫ toSection β hv = toSection β (hv.restrict τ) := by
  have h : (pointsIso F _).hom ≫ partPoints.restrict (spaces F) σ τ =
      nerveMap (restrictPoint τ) ≫ (pointsIso F σ).hom := by
    have h₁ : partPoints.restrict (spaces F) σ τ ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ nerveMap (SubOperation.restrict σ τ) := pullback.lift_fst _ _ _
    have h₂ : partPoints.restrict (spaces F) σ τ ≫ pullback.snd _ _ = pullback.snd _ _ :=
      pullback.lift_snd _ _ _
    refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := spaces F) ?_ ?_
    · rw [Category.assoc, Category.assoc, pointsIso_hom_fst, h₁, ← Category.assoc,
        pointsIso_hom_fst]
      rfl
    · rw [Category.assoc, Category.assoc, h₂, pointsIso_hom_snd, pointsIso_hom_snd]
      rfl
  have h' : partPoints.restrict (spaces F) σ τ ≫ (pointsIso F σ).inv =
      (pointsIso F _).inv ≫ nerveMap (restrictPoint τ) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, toSection_fst, toSection_fst, ← Category.assoc]
    exact congrArg (· ≫ β) (pullback.lift_snd _ _ _)
  · have h₁ : nerveMap (restrictPoint τ) ≫
        nerveMap (OrderedElements.liftFunctor _ (positions F σ) v hv.le) =
        nerveMap (OrderedElements.liftFunctor _ (positions F _) (restrictTuple v τ)
          (hv.restrict τ).le) := rfl
    rw [Category.assoc, toSection_snd, toSection_snd, ← h₁, ← Category.assoc, h', Category.assoc]

/-! ### Functions at one level -/

variable (σ) in
/-- The unit of a position of a tuple in a chain. -/
abbrev unitPart (l : Fin (n + 1)) (r : Fin (π.obj (σ.obj l)).card) : SubOperation π σ :=
  ⟨l, l, l, le_rfl, le_rfl, r⟩

/-- A part contains the units of its positions. -/
def toLeaf (q : SubOperation π σ) {r : Fin (π.obj (σ.obj q.level)).card} (hr : r ∈ q.leaves) :
    q ⟶ unitPart σ q.level r :=
  ⟨q.first_le, le_rfl, q.le_last, SubOperation.mem_leaves.1 hr⟩

/-- The restriction of a point over a part to the unit of a position. -/
def leafPoint (x : Point F σ) {r : Fin (π.obj (σ.obj x.1.level)).card} (hr : r ∈ x.1.leaves) :
    F.obj ((SubOperation.toOperation σ).obj (unitPart σ x.1.level r)) :=
  F.map ((SubOperation.toOperation σ).map (toLeaf x.1 hr)) x.2

omit [CommMonoid G] [PartialOrder G] [MulLeftMono G] in
theorem leafPoint_map {x y : Point F σ} (g : x ⟶ y) (h : x.1.level = y.1.level)
    (c : ∀ l r, F.obj ((SubOperation.toOperation σ).obj (unitPart σ l r)) → G)
    {r r'} (hr : r ∈ x.1.leaves) (hr' : r' ∈ y.1.leaves) (hrr' : (r : ℕ) = r') :
    c _ _ (leafPoint x hr) = c _ _ (leafPoint y hr') := by
  obtain ⟨⟨i, l, k, h₁, h₂, o⟩, w⟩ := x
  obtain ⟨⟨i', l', k', h₁', h₂', o'⟩, w'⟩ := y
  obtain rfl : l = l' := h
  obtain rfl : r = r' := Fin.ext hrr'
  have hw : F.map ((SubOperation.toOperation σ).map g.1) w = w' := g.2
  refine congrArg (c _ _) (Eq.trans ?_ (congrArg (F.map _) hw))
  refine Eq.trans ?_ (Functor.map_comp_apply F _ _ _)
  rw [← Functor.map_comp]
  rfl

/-- Along a map of parts that keeps the level the values are restricted. -/
theorem map_apply_of_level_eq {x y : Point F σ} (g : x ⟶ y) (h : x.1.level = y.1.level)
    (t : (monoidFunctor G).obj ((positions F σ).obj x)) (i : Fin x.1.leaves.card)
    (j : Fin y.1.leaves.card)
    (hij : (x.1.leaves.orderEmbOfFin rfl i : ℕ) = y.1.leaves.orderEmbOfFin rfl j) :
    (monoidFunctor G).map ((positions F σ).map g) t j = t i := by
  have hg (i') : SubOperation.leavesMap g.1 i' = some j ↔ i' = i := by
    rw [SubOperation.leavesMap_eq_some_iff]
    obtain ⟨⟨f, l, k, h₁, h₂, o⟩, w⟩ := x
    obtain ⟨⟨f', l', k', h₁', h₂', o'⟩, w'⟩ := y
    obtain rfl : l = l' := h
    have e : σ.map (homOfLE (le_refl l)) = 𝟙 _ := σ.map_id _
    refine (Eq.congr_left ((congrFun (congrArg (positionMap π) e) _).trans
      (congrFun (positionMap_id π _) _))).trans (Option.some_inj.trans ?_)
    rw [← Fin.ext hij]
    exact (Finset.orderEmbOfFin _ rfl).injective.eq_iff
  change ∏ i' with SubOperation.leavesMap g.1 i' = some j, t i' = t i
  rw [Finset.filter_congr fun i' _ => hg i', Finset.filter_eq', if_pos (Finset.mem_univ _)]
  exact Finset.prod_singleton _ _

variable (F G σ) in
/-- Functions at each level of a chain on the points over the units of the positions. -/
abbrev LevelFunctions : Type 1 :=
  ∀ l r, F.obj ((SubOperation.toOperation σ).obj (unitPart σ l r)) → G

/-- The values at a point of functions at each level, one for each position of the part. -/
def spread (c : LevelFunctions F G σ) (x : Point F σ) :
    (monoidFunctor G).obj ((positions F σ).obj x) :=
  fun i : Fin x.1.leaves.card => c _ _ (leafPoint x (x.1.leaves.orderEmbOfFin_mem rfl i))

theorem isTuple_spread {c : LevelFunctions F G σ}
    (h : ∀ {x y : Point F σ} (g : x ⟶ y), x.1.level < y.1.level →
      (monoidFunctor G).map ((positions F σ).map g) (spread c x) ≤ spread c y) :
    IsTuple (spread c) := by
  have key {x y : Point F σ} (g : x ⟶ y) (h : x.1.level = y.1.level) :
      (monoidFunctor G).map ((positions F σ).map g) (spread c x) = spread c y := by
    funext (j : Fin y.1.leaves.card)
    obtain ⟨i, hi⟩ : ∃ i : Fin x.1.leaves.card,
        (x.1.leaves.orderEmbOfFin rfl i : ℕ) = y.1.leaves.orderEmbOfFin rfl j := by
      obtain ⟨⟨f, l, k, h₁, h₂, o⟩, w⟩ := x
      obtain ⟨⟨f', l', k', h₁', h₂', o'⟩, w'⟩ := y
      obtain rfl : l = l' := h
      have hj := Finset.orderEmbOfFin_mem _ rfl j
      have hx := SubOperation.mem_leaves_of_map g.1 ((congrFun (congrArg (positionMap π)
        (σ.map_id l)) _).trans (congrFun (positionMap_id π _) _)) hj
      exact ⟨(Finset.orderIsoOfFin _ rfl).symm ⟨_, hx⟩, congrArg (fun a => (a.1 : ℕ))
        ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨_, hx⟩)⟩
    exact (map_apply_of_level_eq g h _ i j hi).trans (leafPoint_map g h c _ _ hi)
  exact ⟨fun {x y} g => (lt_or_eq_of_le g.1.level_le).elim (h g) fun e => (key g e).le, key⟩

variable (σ) in
theorem mem_leaves_unitPart_iff {l : Fin (n + 1)} {r a : Fin (π.obj (σ.obj l)).card} :
    a ∈ (unitPart σ l r).leaves ↔ a = r := by
  refine SubOperation.mem_leaves.trans (Iff.trans (Eq.congr_left ?_) Option.some_inj)
  exact (congrFun (congrArg (positionMap π) (σ.map_id l)) a).trans
    (congrFun (positionMap_id π _) a)

variable (σ) in
/-- The position of a unit. -/
def unitIndex (l : Fin (n + 1)) (r : Fin (π.obj (σ.obj l)).card) :
    Fin (unitPart σ l r).leaves.card :=
  ⟨0, Finset.card_pos.2 ⟨r, (mem_leaves_unitPart_iff σ).2 rfl⟩⟩

variable (σ) in
theorem orderEmbOfFin_unitPart {l : Fin (n + 1)} {r : Fin (π.obj (σ.obj l)).card}
    (i : Fin (unitPart σ l r).leaves.card) : (unitPart σ l r).leaves.orderEmbOfFin rfl i = r :=
  (mem_leaves_unitPart_iff σ).1 (Finset.orderEmbOfFin_mem _ rfl i)

/-- The functions at each level of a tuple. -/
def levelFunctions (v : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)) :
    LevelFunctions F G σ := fun l r w => v ⟨unitPart σ l r, w⟩ (unitIndex σ l r)

theorem spread_levelFunctions (hv : IsTuple v) : spread (levelFunctions v) = v := by
  funext x (i : Fin x.1.leaves.card)
  let g : x ⟶ (⟨unitPart σ _ _, leafPoint x (x.1.leaves.orderEmbOfFin_mem rfl i)⟩ : Point F σ) :=
    ⟨toLeaf x.1 _, rfl⟩
  exact (congrFun (hv.eq g rfl) (unitIndex σ _ _)).symm.trans
    (map_apply_of_level_eq g rfl _ i _ (congrArg Fin.val (orderEmbOfFin_unitPart σ _).symm))

/-! ### Objects and edges -/

/-- The unit of a colour. -/
abbrev unitOperation {X : O} (r : Fin (π.obj X).card) : Operation π := ⟨X, X, 𝟙 X, r⟩

variable (F G) in
/-- A function on the points over each colour of a tuple. -/
abbrev Functions (X : O) : Type 1 := ∀ r : Fin (π.obj X).card, F.obj (unitOperation r) → G

/-- The functions at the only level of a tuple. -/
abbrev Functions.level {X : O} (a : Functions F G X) :
    LevelFunctions F G (ComposableArrows.mk₀ X) := fun _ r w => a r w

theorem Functions.isTuple {X : O} (a : Functions F G X) : IsTuple (spread a.level) :=
  isTuple_spread fun {x y} _ h =>
    absurd (Subsingleton.elim (α := Fin 1) x.1.level y.1.level) h.ne

/-- The object of the family given by a tuple of functions. -/
def object {X : O} (a : Functions F G X) :
    (correspondenceFamily (spaces F) β (coefficients G B)) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ X, toSection β a.isTuple, isCorrespondenceSection_toSection β a.isTuple⟩

omit [CommMonoid G] [PartialOrder G] [MulLeftMono G] in
theorem leafPoint_unitPart (l : Fin (n + 1)) (r : Fin (π.obj (σ.obj l)).card) (w) :
    leafPoint (⟨unitPart σ l r, w⟩ : Point F σ) ((mem_leaves_unitPart_iff σ).2 rfl) = w := by
  refine (congrArg (fun k => F.map k w) ((SubOperation.toOperation σ).map_id _)).trans ?_
  exact Functor.map_id_apply F _ w

theorem levelFunctions_spread (c : LevelFunctions F G σ) : levelFunctions (spread c) = c := by
  funext l r w
  let x : Point F σ := ⟨unitPart σ l r, w⟩
  have h₁ : r ∈ x.1.leaves := (mem_leaves_unitPart_iff σ).2 rfl
  have h₂ := leafPoint_map (𝟙 x) rfl c (x.1.leaves.orderEmbOfFin_mem rfl (unitIndex σ l r)) h₁
    (congrArg Fin.val (orderEmbOfFin_unitPart σ _))
  exact h₂.trans (congrArg (c l r) (leafPoint_unitPart l r w))

theorem object_injective {X : O} {a b : Functions F G X} (h : object β a = object β b) : a = b := by
  have h₀ := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have h₁ := congrArg Subtype.val h₀
  have h₂ := congrArg levelFunctions (toSection_injective β a.isTuple b.isTuple h₁)
  rw [levelFunctions_spread, levelFunctions_spread] at h₂
  exact funext fun r => funext fun w => congrFun (congrFun (congrFun h₂ 0) r) w

variable (σ) in
/-- The unit of a colour in a chain. -/
def unitHom (l : Fin (n + 1)) (r : Fin (π.obj (σ.obj l)).card) :
    unitOperation r ⟶ (SubOperation.toOperation σ).obj (unitPart σ l r) :=
  ⟨𝟙 _, 𝟙 _, (Category.id_comp _).trans ((Category.comp_id _).trans (σ.map_id l)),
    congrFun (positionMap_id π _) r⟩

/-- The object under a tuple over a chain with one member. -/
theorem mk_toSection {σ : ComposableArrows O 0}
    {v : ∀ x, (monoidFunctor G).obj ((positions F σ).obj x)} (hv : IsTuple v) :
    (⟨σ, toSection β hv, isCorrespondenceSection_toSection β hv⟩ :
      (correspondenceFamily (spaces F) β (coefficients G B)) _⦋0⦌) =
      object β fun r w => levelFunctions v 0 r (F.map (unitHom σ 0 r) w) := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective σ
  have h : v = spread (Functions.level fun r w => levelFunctions v 0 r
      (F.map (unitHom (ComposableArrows.mk₀ X) 0 r) w)) := by
    refine (spread_levelFunctions hv).symm.trans (congrArg spread ?_)
    funext l r w
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (levelFunctions v 0 r) (Functor.map_id_apply F _ w).symm
  have h' {v'} (hv' : IsTuple v') (e : v = v') : toSection β hv = toSection β hv' := by
    subst e
    rfl
  exact congrArg (Sigma.mk (ComposableArrows.mk₀ X)) (Subtype.ext (h' (Functions.isTuple _) h))

/-- Every object of the family is given by a tuple of functions. -/
theorem exists_eq_object (x : (correspondenceFamily (spaces F) β (coefficients G B)) _⦋0⦌) :
    ∃ (X : O) (a : Functions F G X), x = object β a := by
  obtain ⟨σ, s, hs⟩ := x
  obtain ⟨v, hv, rfl⟩ := exists_toSection β hs
  exact ⟨_, _, mk_toSection β hv⟩

/-- The faces of an edge of the family are given by its functions at the two levels. -/
theorem δ_one_toSection {X Y : O} {f : X ⟶ Y}
    {v : ∀ x, (monoidFunctor G).obj ((positions F (ComposableArrows.mk₁ f)).obj x)}
    (hv : IsTuple v) :
    (correspondenceFamily (spaces F) β (coefficients G B)).δ 1
      ⟨ComposableArrows.mk₁ f, toSection β hv, isCorrespondenceSection_toSection β hv⟩ =
      object β (X := X) fun r w => levelFunctions v 0 r w := by
  let τ : Fin (0 + 1) →o Fin (1 + 1) := (SimplexCategory.δ 1).toOrderHom
  have h₁ : (correspondenceFamily (spaces F) β (coefficients G B)).δ 1
      ⟨ComposableArrows.mk₁ f, toSection β hv, isCorrespondenceSection_toSection β hv⟩ =
      ⟨(ComposableArrows.mk₁ f).whiskerLeft τ.monotone.functor, toSection β (hv.restrict τ),
        isCorrespondenceSection_toSection β (hv.restrict τ)⟩ :=
    congrArg (Sigma.mk _) (Subtype.ext (restrict_toSection β hv τ))
  refine h₁.trans ((mk_toSection β (hv.restrict τ)).trans ?_)
  refine congrArg (object β (X := X)) ?_
  funext r w
  exact congrArg (levelFunctions v 0 r) (Functor.map_id_apply F _ w)

theorem δ_zero_toSection {X Y : O} {f : X ⟶ Y}
    {v : ∀ x, (monoidFunctor G).obj ((positions F (ComposableArrows.mk₁ f)).obj x)}
    (hv : IsTuple v) :
    (correspondenceFamily (spaces F) β (coefficients G B)).δ 0
      ⟨ComposableArrows.mk₁ f, toSection β hv, isCorrespondenceSection_toSection β hv⟩ =
      object β (X := Y) fun r w => levelFunctions v 1 r w := by
  let τ : Fin (0 + 1) →o Fin (1 + 1) := (SimplexCategory.δ 0).toOrderHom
  have h₁ : (correspondenceFamily (spaces F) β (coefficients G B)).δ 0
      ⟨ComposableArrows.mk₁ f, toSection β hv, isCorrespondenceSection_toSection β hv⟩ =
      ⟨(ComposableArrows.mk₁ f).whiskerLeft τ.monotone.functor, toSection β (hv.restrict τ),
        isCorrespondenceSection_toSection β (hv.restrict τ)⟩ :=
    congrArg (Sigma.mk _) (Subtype.ext (restrict_toSection β hv τ))
  refine h₁.trans ((mk_toSection β (hv.restrict τ)).trans ?_)
  refine congrArg (object β (X := Y)) ?_
  funext r w
  exact congrArg (levelFunctions v 1 r) (Functor.map_id_apply F _ w)

/-- An operation contains the units of its inputs. -/
def toInput {X Y : O} (f : X ⟶ Y) {r : Fin (π.obj X).card} {c : Fin (π.obj Y).card}
    (h : positionMap π f r = some c) : (⟨X, Y, f, c⟩ : Operation π) ⟶ unitOperation r :=
  ⟨𝟙 X, f, (Category.id_comp _).trans (Category.id_comp _), h⟩

/-- An operation contains the unit of its output. -/
def toOutput {X Y : O} (f : X ⟶ Y) (c : Fin (π.obj Y).card) :
    (⟨X, Y, f, c⟩ : Operation π) ⟶ unitOperation c :=
  ⟨f, 𝟙 Y, congrArg (f ≫ ·) (Category.id_comp _) |>.trans (Category.comp_id f),
    congrFun (positionMap_id π Y) c⟩

/-- A point over an operation, at the level of the inputs. -/
abbrev wholePoint {X Y : O} (f : X ⟶ Y) (o : Fin (π.obj Y).card) (w : F.obj ⟨X, Y, f, o⟩) :
    Point F (ComposableArrows.mk₁ f) :=
  ⟨⟨0, 0, 1, le_rfl, Fin.zero_le _, o⟩, w⟩

/-- Moving to the level of the output multiplies the functions of the inputs. -/
theorem map_spread {X Y : O} {f : X ⟶ Y} (c : LevelFunctions F G (ComposableArrows.mk₁ f))
    {o : Fin (π.obj Y).card} {w : F.obj ⟨X, Y, f, o⟩} {y : Point F (ComposableArrows.mk₁ f)}
    (hy : y.1.level = 1) (g : wholePoint f o w ⟶ y) (j : Fin y.1.leaves.card) :
    (monoidFunctor G).map ((positions F _).map g) (spread c _) j =
      ∏ r : {r : Fin (π.obj X).card // positionMap π f r = some o},
        c 0 r.1 (F.map (toInput f r.2) w) := by
  obtain ⟨⟨i', l', k', h₁, h₂, o'⟩, w'⟩ := y
  obtain rfl : l' = 1 := hy
  obtain rfl : k' = 1 := le_antisymm (Fin.le_last k') h₂
  let q := (wholePoint f o w).1
  let q' : SubOperation π (ComposableArrows.mk₁ f) := ⟨i', 1, 1, h₁, h₂, o'⟩
  have h₃ (r : Fin (π.obj Y).card) :
      positionMap π ((ComposableArrows.mk₁ f).map (homOfLE (le_refl (1 : Fin 2)))) r = some r :=
    congrFun (positionMap_id π Y) r
  have hj : q'.leaves.orderEmbOfFin rfl j = o :=
    Option.some_injective _ (((h₃ _).symm.trans (SubOperation.mem_leaves.1
      (q'.leaves.orderEmbOfFin_mem rfl j))).trans ((h₃ o').symm.trans g.1.map_root))
  have hg (i : Fin q.leaves.card) : SubOperation.leavesMap g.1 i = some j := by
    rw [SubOperation.leavesMap_eq_some_iff]
    exact (SubOperation.mem_leaves.1 (q.leaves.orderEmbOfFin_mem rfl i)).trans
      (congrArg some hj.symm)
  change ∏ i : Fin q.leaves.card with SubOperation.leavesMap g.1 i = some j,
    c 0 _ (leafPoint (wholePoint f o w) (q.leaves.orderEmbOfFin_mem rfl i)) = _
  rw [Finset.filter_true_of_mem fun i _ => hg i]
  refine Fintype.prod_equiv ((q.leaves.orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun r => SubOperation.mem_leaves)) _ _ fun i => ?_
  rfl

/-- At the level of the output there is the function of the output. -/
theorem spread_output {X Y : O} {f : X ⟶ Y} (c : LevelFunctions F G (ComposableArrows.mk₁ f))
    {o : Fin (π.obj Y).card} {w : F.obj ⟨X, Y, f, o⟩} {y : Point F (ComposableArrows.mk₁ f)}
    (hy : y.1.level = 1) (g : wholePoint f o w ⟶ y) (j : Fin y.1.leaves.card) :
    (spread c y : Fin y.1.leaves.card → G) j = c 1 o (F.map (toOutput f o) w) := by
  obtain ⟨⟨i', l', k', h₁, h₂, o'⟩, w'⟩ := y
  obtain rfl : l' = 1 := hy
  obtain rfl : k' = 1 := le_antisymm (Fin.le_last k') h₂
  let q' : SubOperation π (ComposableArrows.mk₁ f) := ⟨i', 1, 1, h₁, h₂, o'⟩
  have h₃ (r : Fin (π.obj Y).card) :
      positionMap π ((ComposableArrows.mk₁ f).map (homOfLE (le_refl (1 : Fin 2)))) r = some r :=
    congrFun (positionMap_id π Y) r
  have hj : q'.leaves.orderEmbOfFin rfl j = o :=
    Option.some_injective _ (((h₃ _).symm.trans (SubOperation.mem_leaves.1
      (q'.leaves.orderEmbOfFin_mem rfl j))).trans ((h₃ o').symm.trans g.1.map_root))
  have ho : o ∈ q'.leaves := hj ▸ q'.leaves.orderEmbOfFin_mem rfl j
  let y : Point F (ComposableArrows.mk₁ f) := ⟨q', w'⟩
  refine (leafPoint_map (𝟙 y) rfl c
    (q'.leaves.orderEmbOfFin_mem rfl j) ho (congrArg Fin.val hj)).trans (congrArg (c 1 o) ?_)
  refine (congrArg (F.map _) g.2.symm).trans ((Functor.map_comp_apply F _ _ _).symm.trans ?_)
  rw [← Functor.map_comp]
  rfl

/-- **Edges of the family.** There is an edge over `f` from one tuple of functions to another just
when on the points over each operation of `f` the product of the functions of the inputs is at
most the function of the output. -/
theorem exists_edge_iff {X Y : O} (f : X ⟶ Y) (a : Functions F G X) (b : Functions F G Y) :
    (∃ e : SSet.Edge (object β a) (object β b),
      (correspondenceFamily.proj (spaces F) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ f) ↔
      ∀ (o : Fin (π.obj Y).card) (w : F.obj ⟨X, Y, f, o⟩),
        ∏ r : {r : Fin (π.obj X).card // positionMap π f r = some o},
          a r.1 (F.map (toInput f r.2) w) ≤ b o (F.map (toOutput f o) w) := by
  constructor
  · rintro ⟨⟨⟨σ, s, hs⟩, h₁, h₂⟩, he⟩ o w
    obtain rfl : σ = ComposableArrows.mk₁ f := he
    obtain ⟨v, hv, rfl⟩ := exists_toSection β hs
    have ha := object_injective β ((δ_one_toSection β hv).symm.trans h₁)
    have hb := object_injective β ((δ_zero_toSection β hv).symm.trans h₂)
    let y : Point F (ComposableArrows.mk₁ f) := ⟨⟨0, 1, 1, Fin.zero_le _, le_rfl, o⟩, w⟩
    let g : wholePoint f o w ⟶ y :=
      ⟨⟨le_rfl, Fin.zero_le _, le_rfl, congrFun (positionMap_id π Y) o⟩,
        Functor.map_id_apply F _ w⟩
    have hj : o ∈ y.1.leaves := SubOperation.mem_leaves.2 (congrFun (positionMap_id π Y) o)
    let j : Fin y.1.leaves.card := ⟨0, Finset.card_pos.2 ⟨o, hj⟩⟩
    have h := hv.le g j
    rw [← spread_levelFunctions hv] at h
    subst ha hb
    exact (map_spread _ rfl g j).symm.trans_le (h.trans_eq (spread_output _ rfl g j))
  · intro h
    let c : LevelFunctions F G (ComposableArrows.mk₁ f) := fun l => match l with
      | 0 => fun r w => a r w
      | 1 => fun r w => b r w
    have hc : IsTuple (spread c) := isTuple_spread fun {x y} g hl j => by
      have h₀ : x.1.level = 0 ∧ y.1.level = 1 := by
        revert hl
        generalize x.1.level = l, y.1.level = l'
        revert l l'
        decide
      obtain ⟨⟨i, l, k, h₁, h₂, o⟩, w⟩ := x
      obtain rfl : l = 0 := h₀.1
      obtain rfl : i = 0 := Fin.le_zero_iff.1 h₁
      obtain rfl : k = 1 := le_antisymm (Fin.le_last k)
        (h₀.2.symm.le.trans (y.1.le_last.trans g.1.last_le))
      exact (map_spread c h₀.2 g j).trans_le ((h o w).trans_eq (spread_output c h₀.2 g j).symm)
    refine ⟨⟨⟨ComposableArrows.mk₁ f, toSection β hc, isCorrespondenceSection_toSection β hc⟩,
      ?_, ?_⟩, rfl⟩
    · refine (δ_one_toSection β hc).trans (congrArg (object β) ?_)
      rw [levelFunctions_spread]
    · refine (δ_zero_toSection β hc).trans (congrArg (object β) ?_)
      rw [levelFunctions_spread]

end OrderedCorrespondence

end InfinityCat
