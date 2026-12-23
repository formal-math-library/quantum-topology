import Canon.Lemmas.InfinityCat.CylinderFamilyGluing
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.PrLDuality.Contraction
import Canon.Lemmas.InfinityCat.Stable.CofiberSquares
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The cofibre functor on arrows, three times

In a pointed quasicategory with cofibres the cofibre functor sends an arrow `f` to the arrow from
the target of `f` to its cofibre.  Applied three times it is the suspension of arrows, up to
natural equivalence (Lurie, *Higher algebra*, proof of Proposition 1.4.2.11): pasting the cofibre
square of `f` with the transposed one of its cofibre gives the suspension square of the source.
If the suspension is an equivalence, so is the cofibre functor, and taking the right edge is then
a trivial fibration from the cofibre squares to the arrows.

## Main results

* `InfinityCat.areNaturallyEquivalent_flipHom_of_square`: arrows joined by a square with constant
  sides.
* `InfinityCat.hasLiftingProperty_rightSide`: the trivial fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {A T : SSet.{u}}

/-- The value of a flipped family at an object is the member of the family. -/
theorem flipHom_comp_evalAt {B : SSet.{u}} (g : A ⟶ (ihom B).obj T) (a : A _⦋0⦌) :
    flipHom g ≫ evalAt T a = homOfVertex (g.app _ a) := by
  rw [comp_evalAt, flipHom, MonoidalClosed.uncurry_curry, homOfVertex_app_eq, ← Category.assoc]
  rfl

/-- An equivalence whose threefold composite is one. -/
theorem isEquivalence_of_threefold {f : A ⟶ A} (h : IsEquivalence (f ≫ f ≫ f)) :
    IsEquivalence f := by
  obtain ⟨hA, -, G, h₁, h₂⟩ := h
  have e₁ : AreNaturallyEquivalent (𝟙 A) (f ≫ f ≫ f ≫ G) := by
    simpa only [Category.assoc] using h₁
  have e₂ : AreNaturallyEquivalent (G ≫ f ≫ f ≫ f) (𝟙 A) := h₂
  have e₃ : AreNaturallyEquivalent (G ≫ f ≫ f) (f ≫ f ≫ G) := by
    have a : AreNaturallyEquivalent (G ≫ f ≫ f) (G ≫ f ≫ f ≫ f ≫ f ≫ f ≫ G) := by
      simpa only [Category.assoc, Category.comp_id] using e₁.comp_left (G ≫ f ≫ f)
    have b : AreNaturallyEquivalent (G ≫ f ≫ f ≫ f ≫ f ≫ f ≫ G) (f ≫ f ≫ G) := by
      simpa only [Category.assoc, Category.id_comp] using e₂.comp_right (f ≫ f ≫ G)
    exact a.trans b
  refine ⟨hA, hA, f ≫ f ≫ G, e₁, AreNaturallyEquivalent.trans ?_ e₂⟩
  simpa only [Category.assoc] using e₃.symm.comp_right f

/-- The identity of a quasicategory is an equivalence. -/
theorem isEquivalence_identity (X : SSet.{u}) [Quasicategory X] : IsEquivalence (𝟙 X) :=
  ⟨inferInstance, inferInstance, 𝟙 X, by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
    by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩

variable [Quasicategory T]

/-- Two families of arrows which are the sides of a square of functors whose other two sides are
constant are naturally equivalent. -/
theorem areNaturallyEquivalent_flipHom_of_square
    (Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom A).obj T)
    (h : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, ∃ v, lift (𝟙 _) (SSet.const t) ≫ Φ = SSet.const v) :
    AreNaturallyEquivalent
      (flipHom (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Φ))
      (flipHom (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Φ)) := by
  refine ⟨MonoidalClosed.curry (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫
    MonoidalClosed.uncurry Φ), ?_, ?_, fun a => ?_⟩
  · rw [← MonoidalClosed.curry_natural_left, flipHom, MonoidalClosed.uncurry_natural_left]
    rfl
  · rw [← MonoidalClosed.curry_natural_left, flipHom, MonoidalClosed.uncurry_natural_left]
    rfl
  · refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun t => ?_)
    obtain ⟨v, hv⟩ := h t
    refine cast (congrArg T.IsInvertibleEdge ?_)
      (LocalizationExistence.isInvertibleEdge_app (evalAt T a)
        (isInvertibleEdge_map_const v))
    have e : SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const t) ≫ Φ ≫ evalAt T a) =
        (evalAt T a).app _ (((ihom A).obj T).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) := by
      rw [← Category.assoc, hv, SSet.yonedaEquiv_comp]
      rfl
    refine e.symm.trans ?_
    change _ = (evalAt T t).app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [comp_evalAt, comp_evalAt, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    simp only [← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry Φ) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp

omit [Quasicategory T] in
/-- A family of squares along the interval, as squares depending on an object and on time. -/
def prismSquares (u : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (ihom A).obj T) :
    A ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj T :=
  MonoidalClosed.curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
    MonoidalClosed.uncurry u)

omit [Quasicategory T] in
/-- The squares of a prism at its two ends. -/
theorem homOfVertex_prismSquares (u : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (ihom A).obj T)
    (a : A _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    homOfVertex ((prismSquares u).app _ ((a, t) : (A ⊗ (Δ[1] : SSet.{u})) _⦋0⦌)) =
      lift (𝟙 _) (SSet.const t) ≫ u ≫ evalAt T a := by
  refine (homOfVertex_app_eq (prismSquares u) _).trans ?_
  rw [prismSquares, MonoidalClosed.uncurry_curry, comp_evalAt]
  rfl

omit [Quasicategory T] in
/-- A corner of a prism. -/
theorem prismSquares_comp_evalAt (u : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (ihom A).obj T)
    (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    prismSquares u ≫ evalAt T v =
      MonoidalClosed.uncurry (lift (SSet.const v) (𝟙 _) ≫ u) := by
  rw [prismSquares, comp_evalAt, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
  rfl

/-- The square, mapped to the triangle with its sides going to the two edges out of `0`. -/
def triangleFromStart : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  mapOfPair ⟨fun p => ![![0, 1], ![0, 2]] p.1 p.2, fun p q h =>
    (by decide : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
      (![![0, 1], ![0, 2]] a b : Fin 3) ≤ ![![0, 1], ![0, 2]] a' b') _ _ _ _ h.1 h.2⟩

/-- The square, mapped to the triangle with its sides going to the two edges into `2`. -/
def triangleToEnd : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  mapOfPair ⟨fun p => ![![0, 2], ![1, 2]] p.1 p.2, fun p q h =>
    (by decide : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
      (![![0, 2], ![1, 2]] a b : Fin 3) ≤ ![![0, 2], ![1, 2]] a' b') _ _ _ _ h.1 h.2⟩

/-- From the outer square of the rectangle to its right square, at time `1`. -/
def outerToRight : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ triangleToEnd) (fst _ _ ≫ snd _ _)

/-- From the transposed left square of the rectangle to its transposed outer square. -/
def leftToOuter : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ triangleFromStart) (fst _ _ ≫ fst _ _)

/-- The right edge of the chosen cofibre squares is an equivalence of arrows: its threefold
composite is the suspension of arrows. -/
theorem isEquivalence_rightSide_of_section
    (hS : IsEquivalence ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)))
    (h00 : IsEquivalence ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)))
    (s : (ihom (Δ[1] : SSet.{u})).obj T ⟶
      (fullSubcomplex _ {F | IsCoexactTriangle T F} : SSet.{u}))
    (hs : s ≫ (fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
      (MonoidalClosed.pre squareUpperSide).app T = 𝟙 _) :
    IsEquivalence (s ≫
      (fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
        (MonoidalClosed.pre squareRightSide).app T) := by
  let A := (ihom (Δ[1] : SSet.{u})).obj T
  let Q := fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}
  let C : A ⟶ A := s ≫ Q.ι ≫ (MonoidalClosed.pre squareRightSide).app T
  show IsEquivalence C
  refine isEquivalence_of_threefold ?_
  let Z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom A).obj T := flipHom (s ≫ Q.ι)
  have hZup : squareUpperSide ≫ Z = flipHom (𝟙 A) := by
    rw [← flipHom_comp_pre, Category.assoc, hs]
  have hZright : squareRightSide ≫ Z = flipHom C := by
    rw [← flipHom_comp_pre, Category.assoc]
  have hZC : squareUpperSide ≫ flipHom (C ≫ s ≫ Q.ι) = flipHom C := by
    rw [← flipHom_comp_pre]
    exact congrArg flipHom ((congrArg (· ≫ _) (Category.assoc C s Q.ι).symm).trans
      ((Category.assoc _ _ _).trans ((Category.assoc C s _).trans
        ((congrArg (C ≫ ·) hs).trans (Category.comp_id C)))))
  have hw : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      squareTransposition = squareUpperSide := by
    rw [comp_lift, lift_snd, lift_fst]
    rfl
  obtain ⟨D, hl, hr⟩ := exists_rectangle Z (squareTransposition ≫ flipHom (C ≫ s ≫ Q.ι))
    (hZright.trans (by rw [← Category.assoc _ squareTransposition, hw, hZC]))
  let D' : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom A).obj T := D ≫ (MonoidalClosed.pre C).app T
  let P₁ := outerToRight ≫ D
  let P₂ := leftToOuter ≫ D'
  have hmid : ι₁ ≫ P₁ = ι₀ ≫ P₂ := by
    have e₁ : ι₁ ≫ P₁ = stdSimplex.δ 0 ▷ Δ[1] ≫ D := by
      rw [← Category.assoc]
      refine congrArg (· ≫ D) ?_
      ext d ⟨p, q⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · exact (by decide : ∀ x : Fin 2, (![![0, 2], ![1, 2]] 1 x : Fin 3) =
          (0 : Fin 3).succAbove x) _
      · rfl
    have e₂ : ι₀ ≫ P₂ =
        squareTransposition ≫ stdSimplex.δ 2 ▷ Δ[1] ≫ D ≫ (MonoidalClosed.pre C).app T := by
      rw [← Category.assoc, ← Category.assoc squareTransposition]
      refine congrArg (· ≫ D') ?_
      ext d ⟨p, q⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · exact (by decide : ∀ x : Fin 2, (![![0, 1], ![0, 2]] 0 x : Fin 3) =
          (2 : Fin 3).succAbove x) _
      · rfl
    rw [e₁, e₂, hr, reassoc_of% hl, ← comp_flipHom]
  obtain ⟨σ, hσ₂, hσ₀⟩ : ∃ σ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[2] ⟶ (ihom A).obj T,
      _ ◁ stdSimplex.δ 2 ≫ σ = P₁ ∧ _ ◁ stdSimplex.δ 0 ≫ σ = P₂ := by
    have hcompat : stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry P₁ =
        stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry P₂ := by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
      have e : ∀ (i : Fin 2) {d : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj d),
          (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d x =
            (SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove 0)) :
              (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1]).app d
              ((Δ[1] ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
                (unitSquareVertex 0 0)) := fun i d x => SSet.stdSimplex.ext _ _ fun l =>
          congrArg i.succAbove (Subsingleton.elim (α := Fin 1) _ 0)
      refine congrArg MonoidalClosed.curry ?_
      ext d ⟨p, x⟩
      have h := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom A).obj T => φ.app d p) hmid
      exact ((congrArg (fun z => P₁.app d (p, z)) (e 0 x)).trans h).trans
        (congrArg (fun z => P₂.app d (p, z)) (e 1 x)).symm
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (i := (1 : Fin 3)) (by decide) (by decide)
      (horn₂₁.isPushout.desc _ _ hcompat)
    refine ⟨MonoidalClosed.uncurry σ, ?_, ?_⟩
    · rw [← MonoidalClosed.uncurry_natural_left, ← horn.ι_ι (1 : Fin 3) 2 (by decide),
        Category.assoc, ← hσ, horn₂₁.isPushout.inl_desc, MonoidalClosed.uncurry_curry]
    · rw [← MonoidalClosed.uncurry_natural_left, ← horn.ι_ι (1 : Fin 3) 0 (by decide),
        Category.assoc, ← hσ, horn₂₁.isPushout.inr_desc, MonoidalClosed.uncurry_curry]
  let u : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (ihom A).obj T := _ ◁ stdSimplex.δ 1 ≫ σ
  have hu₀ : ι₀ ≫ u = stdSimplex.δ 1 ▷ Δ[1] ≫ D := by
    have e : ι₀ ≫ u = ι₀ ≫ P₁ := by
      rw [← hσ₂, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) ?_
      ext d x
      · rfl
      · rfl
      · exact SSet.stdSimplex.ext _ _ fun l => rfl
    rw [e, ← Category.assoc]
    refine congrArg (· ≫ D) ?_
    ext d ⟨p, q⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : ∀ x : Fin 2, (![![0, 2], ![1, 2]] 0 x : Fin 3) =
        (1 : Fin 3).succAbove x) _
    · rfl
  have hu₁ : ι₁ ≫ u = squareTransposition ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ D' := by
    have e : ι₁ ≫ u = ι₁ ≫ P₂ := by
      rw [← hσ₀, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ σ) ?_
      ext d x
      · rfl
      · rfl
      · exact SSet.stdSimplex.ext _ _ fun l => rfl
    rw [e, ← Category.assoc, ← Category.assoc squareTransposition]
    refine congrArg (· ≫ D') ?_
    ext d ⟨p, q⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
    · exact (by decide : ∀ x : Fin 2, (![![0, 1], ![0, 2]] 1 x : Fin 3) =
        (1 : Fin 3).succAbove x) _
    · rfl
  have hsq : ∀ b : A _⦋0⦌, IsCoexactTriangle T ((s ≫ Q.ι).app _ b) := fun b =>
    (vertex_mem_fullSubcomplex_iff (P := {F | IsCoexactTriangle T F}) _).1 (s.app _ b).2
  have hrect : ∀ b : A _⦋0⦌,
      IsPushoutSquare
          ((unitSquareTriangle 0 1).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D ≫ evalAt T b))
          ((unitSquareTriangle 1 0).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D ≫ evalAt T b)) ∧
        IsZeroVertex T ((stdSimplex.δ 1 ▷ Δ[1] ≫ D ≫ evalAt T b).app _ (unitSquareVertex 0 1)) ∧
        IsZeroVertex T
          ((stdSimplex.δ 1 ▷ Δ[1] ≫ D ≫ evalAt T b).app _ (unitSquareVertex 1 0)) := by
    intro b
    have e₂ : stdSimplex.δ 2 ▷ Δ[1] ≫ D ≫ evalAt T b = homOfVertex ((s ≫ Q.ι).app _ b) := by
      rw [reassoc_of% hl, flipHom_comp_evalAt]
    have e₀ : stdSimplex.δ 0 ▷ Δ[1] ≫ D ≫ evalAt T b =
        squareTransposition ≫ homOfVertex ((s ≫ Q.ι).app _ (C.app _ b)) := by
      rw [reassoc_of% hr, flipHom_comp_evalAt]
      rfl
    refine ⟨isPushoutSquare_outer (D := D ≫ evalAt T b) (e₂ ▸ (hsq b).2)
      (e₀ ▸ isPushoutSquare_transposition _ (hsq (C.app _ b)).2), ?_, ?_⟩
    · refine cast (congrArg (IsZeroVertex T) ?_) (hsq b).1
      refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T =>
        φ.app _ (unitSquareVertex 0 1)) e₂).symm.trans
        (congrArg ((D ≫ evalAt T b).app _) (Prod.ext ?_ rfl))
      exact SSet.stdSimplex.ext _ _ fun l => rfl
    · refine cast (congrArg (IsZeroVertex T) ?_) (hsq (C.app _ b)).1
      refine Eq.trans ?_ ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T =>
        φ.app _ (unitSquareVertex 1 0)) e₀).symm.trans
        (congrArg ((D ≫ evalAt T b).app _) (Prod.ext ?_ rfl)))
      · exact congrArg ((homOfVertex ((s ≫ Q.ι).app _ (C.app _ b))).app _)
          (Prod.ext (SSet.stdSimplex.ext _ _ fun l => rfl) (SSet.stdSimplex.ext _ _ fun l => rfl))
      · exact SSet.stdSimplex.ext _ _ fun l => rfl
  let S := suspensionDiagrams T
  have hmem : Subcomplex.range (prismSquares u) ≤ S :=
    range_le_fullSubcomplex
      (P := {F | IsCoexactTriangle T F ∧ IsZeroVertex T (squareCorner T F 1 0)}) _ fun x => by
      obtain ⟨a, t⟩ := x
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      have e := homOfVertex_prismSquares u a (stdSimplex.obj₀Equiv.symm j)
      change (IsZeroVertex T ((homOfVertex _).app _ _) ∧ _) ∧
        IsZeroVertex T ((homOfVertex _).app _ _)
      rw [e]
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · rw [show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ u ≫ evalAt T a =
          stdSimplex.δ 1 ▷ Δ[1] ≫ D ≫ evalAt T a from congrArg (· ≫ evalAt T a) hu₀]
        exact ⟨⟨(hrect a).2.1, (hrect a).1⟩, (hrect a).2.2⟩
      · have hC : (MonoidalClosed.pre C).app T ≫ evalAt T a = evalAt T (C.app _ a) := by
          rw [comp_evalAt, MonoidalClosed.uncurry_pre, lift_whiskerRight_assoc, evalAt]
          exact congrArg (fun φ => lift φ (𝟙 ((ihom A).obj T)) ≫ (ihom.ev A).app T) (const_comp a C)
        rw [show lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ u ≫ evalAt T a =
          squareTransposition ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ D ≫ evalAt T (C.app _ a) from
          (congrArg (· ≫ evalAt T a) hu₁).trans (by
            rw [Category.assoc, Category.assoc, Category.assoc, hC])]
        refine ⟨⟨cast (congrArg (IsZeroVertex T) ?_) (hrect (C.app _ a)).2.2,
          isPushoutSquare_transposition _ (hrect (C.app _ a)).1⟩,
          cast (congrArg (IsZeroVertex T) ?_) (hrect (C.app _ a)).2.1⟩ <;>
          exact congrArg (fun p => (stdSimplex.δ 1 ▷ Δ[1] ≫ D ≫ evalAt T (C.app _ a)).app _ p)
            (Prod.ext (SSet.stdSimplex.ext _ _ fun l => rfl)
              (SSet.stdSimplex.ext _ _ fun l => rfl))
  let h : A ⟶ (ihom (Δ[1] : SSet.{u})).obj (S : SSet.{u}) :=
    MonoidalClosed.curry ((β_ _ _).hom ≫ Subcomplex.lift (prismSquares u) hmem)
  have hcorner : ∀ v, h ≫ (ihom (Δ[1] : SSet.{u})).map (S.ι ≫ evalAt T v) =
      flipHom (lift (SSet.const v) (𝟙 _) ≫ u) := fun v => by
    rw [← MonoidalClosed.curry_natural_right, Category.assoc, Subcomplex.lift_ι_assoc,
      prismSquares_comp_evalAt]
    rfl
  let τ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ → ((Δ[2] : SSet.{u}) ⟶ (ihom A).obj T) :=
    fun v => lift (SSet.const v) (𝟙 _) ≫ σ
  have hτ₁ : ∀ v, stdSimplex.δ 1 ≫ τ v = lift (SSet.const v) (𝟙 _) ≫ u := fun v => rfl
  have hτ₂ : ∀ v, stdSimplex.δ 2 ≫ τ v = lift (SSet.const v) (𝟙 _) ≫ P₁ := fun v => by
    rw [← hσ₂]
    rfl
  have hτ₀ : ∀ v, stdSimplex.δ 0 ≫ τ v = lift (SSet.const v) (𝟙 _) ≫ P₂ := fun v => by
    rw [← hσ₀]
    rfl
  have h₀₀ : AreNaturallyEquivalent (𝟙 A)
      (flipHom (lift (SSet.const (unitSquareVertex 0 0)) (𝟙 _) ≫ u)) := by
    have key := areNaturallyEquivalent_flipHom_of_square
      (triangleFromStart ≫ τ (unitSquareVertex 0 0)) fun t => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · refine ⟨(τ (unitSquareVertex 0 0)).app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
        rw [← Category.assoc, ← const_comp _ (τ (unitSquareVertex 0 0))]
        refine congrArg (· ≫ τ _) ?_
        ext d x
        exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
          (![![0, 1], ![0, 2]] c 0 : Fin 3) = 0) _
      · refine ⟨D'.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0), ?_⟩
        have e : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            triangleFromStart = stdSimplex.δ 0 := by
          ext d x
          exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
            (![![0, 1], ![0, 2]] c 1 : Fin 3) = (0 : Fin 3).succAbove c) _
        rw [reassoc_of% e, hτ₀, ← Category.assoc]
        refine Eq.trans (congrArg (· ≫ D') ?_) (const_comp _ D')
        ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
        · exact (by decide : ∀ c : Fin 2, (![![0, 1], ![0, 2]] c 0 : Fin 3) = 0) _
        · rfl
    have i₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
        triangleFromStart = stdSimplex.δ 2 := by
      ext d x
      exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
        (![![0, 1], ![0, 2]] 0 c : Fin 3) = (2 : Fin 3).succAbove c) _
    have i₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        triangleFromStart = stdSimplex.δ 1 := by
      ext d x
      exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
        (![![0, 1], ![0, 2]] 1 c : Fin 3) = (1 : Fin 3).succAbove c) _
    have hP : lift (SSet.const (unitSquareVertex 0 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ P₁ =
        squareUpperSide ≫ stdSimplex.δ 2 ▷ Δ[1] ≫ D := by
      rw [← Category.assoc, ← Category.assoc squareUpperSide]
      refine congrArg (· ≫ D) ?_
      ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · exact (by decide : ∀ c : Fin 2, (![![0, 2], ![1, 2]] c 0 : Fin 3) =
          (2 : Fin 3).succAbove c) _
      · rfl
    rwa [reassoc_of% i₀, reassoc_of% i₁, hτ₁, hτ₂, hP, hl, hZup, flipHom_flipHom] at key
  have h₁₁ : AreNaturallyEquivalent
      (flipHom (lift (SSet.const (unitSquareVertex 1 1)) (𝟙 _) ≫ u)) (C ≫ C ≫ C) := by
    have key := areNaturallyEquivalent_flipHom_of_square
      (triangleToEnd ≫ τ (unitSquareVertex 1 1)) fun t => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
      · refine ⟨D.app _ (stdSimplex.obj₀Equiv.symm 2, stdSimplex.obj₀Equiv.symm 1), ?_⟩
        have e : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            triangleToEnd = stdSimplex.δ 2 := by
          ext d x
          exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
            (![![0, 2], ![1, 2]] c 0 : Fin 3) = (2 : Fin 3).succAbove c) _
        rw [reassoc_of% e, hτ₂, ← Category.assoc]
        refine Eq.trans (congrArg (· ≫ D) ?_) (const_comp _ D)
        ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
        · exact (by decide : ∀ c : Fin 2, (![![0, 2], ![1, 2]] c 1 : Fin 3) = 2) _
        · rfl
      · refine ⟨(τ (unitSquareVertex 1 1)).app _ (stdSimplex.obj₀Equiv.symm 2), ?_⟩
        rw [← Category.assoc, ← const_comp _ (τ (unitSquareVertex 1 1))]
        refine congrArg (· ≫ τ _) ?_
        ext d x
        exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
          (![![0, 2], ![1, 2]] c 1 : Fin 3) = 2) _
    have i₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
        triangleToEnd = stdSimplex.δ 1 := by
      ext d x
      exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
        (![![0, 2], ![1, 2]] 0 c : Fin 3) = (1 : Fin 3).succAbove c) _
    have i₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
        triangleToEnd = stdSimplex.δ 0 := by
      ext d x
      exact SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ c : Fin 2,
        (![![0, 2], ![1, 2]] 1 c : Fin 3) = (0 : Fin 3).succAbove c) _
    have hP : lift (SSet.const (unitSquareVertex 1 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ P₂ =
        squareRightSide ≫ squareTransposition ≫ stdSimplex.δ 0 ▷ Δ[1] ≫ D' := by
      rw [← Category.assoc, ← Category.assoc squareTransposition, ← Category.assoc squareRightSide]
      refine congrArg (· ≫ D') ?_
      ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · exact (by decide : ∀ c : Fin 2, (![![0, 1], ![0, 2]] c 1 : Fin 3) =
          (0 : Fin 3).succAbove c) _
      · rfl
    rwa [reassoc_of% i₀, reassoc_of% i₁, hτ₁, hτ₀, hP, reassoc_of% hr,
      ← Category.assoc squareTransposition squareTransposition, squareTransposition_comp_self,
      Category.id_comp, ← comp_flipHom, ← flipHom_comp_pre, flipHom_flipHom, Category.assoc,
      Category.assoc, Category.assoc] at key
  have hh : IsEquivalence h := by
    refine (h00.ihom_map (Δ[1] : SSet.{u})).of_comp_right ?_
    rw [hcorner]
    exact (isEquivalence_identity _).of_areNaturallyEquivalent h₀₀
  have := hh.comp (hS.ihom_map (Δ[1] : SSet.{u}))
  rw [hcorner] at this
  exact this.of_areNaturallyEquivalent h₁₁

/-- Invertible edges lift along the right edge of cofibre squares. -/
theorem exists_lift_rightSide
    (x : (fullSubcomplex _ {F | IsCoexactTriangle T F} : SSet.{u}) _⦋0⦌)
    (e : ((ihom (Δ[1] : SSet.{u})).obj T) _⦋1⦌)
    (he : ((ihom (Δ[1] : SSet.{u})).obj T).δ 1 e =
      ((fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
        (MonoidalClosed.pre squareRightSide).app T).app _ x)
    (hi : ((ihom (Δ[1] : SSet.{u})).obj T).IsInvertibleEdge e) :
    ∃ e' : (fullSubcomplex _ {F | IsCoexactTriangle T F} : SSet.{u}) _⦋1⦌,
      (fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F} : SSet.{u}).δ 1 e'
          = x ∧
        ((fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
          (MonoidalClosed.pre squareRightSide).app T).app _ e' = e := by
  have hx := (vertex_mem_fullSubcomplex_iff (P := {F | IsCoexactTriangle T F}) _).1 x.2
  obtain ⟨I⟩ := hi
  obtain ⟨y, b, ⟨J⟩, hb⟩ := (isIsofibration_pre squareRightSide.{u} (Y := T)).2.2.2 x.1 _
    (Edge.mk e he rfl) ⟨I.ofEq rfl⟩
  obtain ⟨z, rfl⟩ := (homVertexEquiv _ T).surjective y
  obtain ⟨z₀, hz₀⟩ := (homVertexEquiv _ T).surjective x.1
  have hy : IsCoexactTriangle T (homVertexEquiv _ T z) := by
    have e₀ : homOfVertex x.1 = z₀ :=
      (congrArg homOfVertex hz₀.symm).trans ((homVertexEquiv _ T).symm_apply_apply z₀)
    refine ⟨?_, ?_⟩
    · let c := b.map (evalAt T (unitSquareVertex 0 1))
      obtain ⟨K⟩ : T.IsInvertibleEdge c.edge :=
        LocalizationExistence.isInvertibleEdge_app (evalAt T (unitSquareVertex 0 1))
          (e := b.edge) ⟨J.ofEq rfl⟩
      refine isZeroVertex_of_iso ?_ hx.1
      have hc : IsIso (Truncated.HomotopyCategory.homMk c.toTruncated) :=
        (isInvertibleEdge_iff_isIso_homMk c).1 ⟨K⟩
      refine eqToIso (congrArg hoObj ?_) ≪≫
        @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk c.toTruncated) hc ≪≫
        eqToIso (congrArg hoObj ?_)
      · exact (evalAt_app_eq_homOfVertex_app x.1 _).symm
      · exact evalAt_app_eq_homOfVertex_app _ _
    · rw [show homOfVertex (homVertexEquiv _ T z) = z from
        (homVertexEquiv _ T).symm_apply_apply z]
      exact isPushoutSquare_of_invertible (J.inv.ofEq rfl hz₀.symm)
        ⟨(Edge.InvStruct.invStructInv J).ofEq rfl⟩ (e₀ ▸ hx.2)
  exact ⟨⟨b.edge, edge_mem_fullSubcomplex_of_mem b hx hy⟩, Subtype.ext b.src_eq, hb⟩

/-- Every vertex is the first corner of a suspension square when every edge has a cofibre. -/
theorem exists_suspensionSquare_of_cofibres (h₀ : ∃ c, IsZeroVertex T c)
    (hcof : ∀ {x'' x : T _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex T (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (c : T _⦋0⦌) :
    ∃ x : (suspensionDiagrams T : SSet.{u}) _⦋0⦌,
      ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)).app _ x = c := by
  obtain ⟨v, hv⟩ := h₀
  obtain ⟨g⟩ := ((isStronglyFinal_iff_isHomTerminal v).2 hv.2).nonempty_edge c
  obtain ⟨z, hg, hy, hpo⟩ := hcof g
  have hc : z.app _ (unitSquareVertex 0 0) = c :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (T.δ 1) hg).trans g.src_eq)
  have hx : z.app _ (unitSquareVertex 1 0) = v :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (T.δ 0) hg).trans g.tgt_eq)
  have e : homOfVertex (homVertexEquiv _ T z) = z := (homVertexEquiv _ T).symm_apply_apply z
  refine ⟨⟨homVertexEquiv _ T z, (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle T F ∧ IsZeroVertex T (squareCorner T F 1 0)}) _).2
    ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · rwa [squareCorner, e]
  · rwa [e]
  · rw [squareCorner, e]
    exact hx.symm ▸ hv
  · exact (evalAt_app_diagramVertex z _).trans hc

/-- **Taking the right edge of cofibre squares is a trivial fibration when the suspension is an
equivalence.** -/
theorem hasLiftingProperty_rightSide (h₀ : ∃ c, IsZeroVertex T c)
    (hcof : ∀ {x'' x : T _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex T (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hS : IsEquivalence ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 1 1)))
    (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
        (MonoidalClosed.pre squareRightSide).app T) := by
  let Q := fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}
  have htop := hasLiftingProperty_upperSide hcof
  obtain ⟨s, hs, -⟩ := exists_section_of_hasLiftingProperty_boundary _ htop
  have : Quasicategory (Q : SSet.{u}) := inferInstance
  have hs' : IsEquivalence s := (isEquivalence_of_trivialFibration _ htop).of_comp_right
    (hs ▸ isEquivalence_identity _)
  have : Quasicategory (suspensionDiagrams T : SSet.{u}) :=
    quasicategory_fullSubcomplex {F | IsCoexactTriangle T F ∧ IsZeroVertex T (squareCorner T F 1 0)}
  have h00 : IsEquivalence ((suspensionDiagrams T).ι ≫ evalAt T (unitSquareVertex 0 0)) :=
    isEquivalence_of_trivialFibration _ (hasLiftingProperty_boundary_of_isInitialOver
      isInitialOver_suspensionFirstCorner fun c => exists_suspensionSquare_of_cofibres h₀ hcof c)
  have hR := hs'.of_comp_left (isEquivalence_rightSide_of_section hS h00 s hs)
  have : InnerFibration (Q.ι ≫ (MonoidalClosed.pre squareRightSide).app T) :=
    (innerFibration_iff _).2 (innerFibrations.comp_mem _ _
      ((innerFibration_iff _).1 (innerFibration_fullSubcomplex_ι _))
      ((innerFibration_iff _).1 (isIsofibration_pre squareRightSide).2.2.1))
  refine ⟨fun {a τ} sq => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := hR.exists_lift_boundary exists_lift_rightSide a τ sq.w
  exact ⟨⟨{ l := l, fac_left := h₁, fac_right := h₂ }⟩⟩

end InfinityCat
