import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.StrictSquare
import Canon.Lemmas.InfinityCat.Limits.LimitInterchange
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Final cones over cospans of spaces

A cospan of spaces is joined by an invertible transformation to a strict cospan of Kan
fibrations, whose fibre product is a pullback square of spaces.  So every cospan of spaces has a
final cone (Lurie, *Higher topos theory*, Theorem 4.2.4.1).

## Main definitions and results

* `FoundationalLemmas.SigmaInfinity.exists_isFinalCone_of_areNaturallyEquivalent`: final cones
  move along natural equivalences of diagrams.
* `FoundationalLemmas.SigmaInfinity.exists_fibrantPullback_cospan`: strict fibrant replacement of
  cospans.
* `FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan`: final cones over cospans.
-/

universe v u

open CategoryTheory Limits SSet Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Opposite InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

section transport

variable {K X : SSet.{u}} [Quasicategory X]

/-- A final cone moves along a natural equivalence of diagrams. -/
theorem exists_isFinalCone_of_areNaturallyEquivalent {p p' : K ⟶ X}
    (hp : AreNaturallyEquivalent p p') {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = p') (hh : IsFinalCone h x) :
    ∃ (c : K ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌), ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have e : ι₀ ≫ opCylinder K ≫ opFunctor.map h = opFunctor.map p' := by
    rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, h₁]
  obtain ⟨g, y, hg₀, hg, -⟩ := InfinityCat.IsColimitCocone.exists_of_areNaturallyEquivalent
    ((isFinalCone_iff_opCylinder h₀).1 hh) (p' := opFunctor.map p) (e.symm ▸ hp.op)
  obtain ⟨d, rfl, rfl⟩ := exists_coconeCylinder_eq g y hg₀ hg.1
  exact exists_isFinalCone_of_coconeSpace p ⟨d, hg.sset⟩

end transport

section squares

variable {C : Type u} [Category.{v} C] {A B A' B' : C} (top : A ⟶ B) (left : A ⟶ A')
  (right : B ⟶ B') (bot : A' ⟶ B') (w : left ≫ bot = top ≫ right)

/-- The functor on the square of a commutative square, the first coordinate along `top`. -/
def squareOfMaps : Fin 2 × Fin 2 ⥤ C :=
  let G : ComposableArrows (ComposableArrows C 1) 1 :=
    ComposableArrows.mk₁ (ComposableArrows.homMk₁ top bot w :
      ComposableArrows.mk₁ left ⟶ ComposableArrows.mk₁ right)
  { obj := fun c => (G.obj c.1).obj c.2
    map := fun {a b} h => (G.obj a.1).map (homOfLE (leOfHom h).2) ≫
      (G.map (homOfLE (leOfHom h).1)).app b.2
    map_id := fun a => by
      rw [Subsingleton.elim (homOfLE _) (𝟙 a.2), Subsingleton.elim (homOfLE _) (𝟙 a.1)]
      simp
    map_comp := fun {a b c} h k => by
      rw [Category.assoc, ← Category.assoc ((G.map _).app b.2), ← NatTrans.naturality,
        Category.assoc, ← Category.assoc ((G.obj a.1).map _), ← Functor.map_comp,
        ← NatTrans.comp_app, ← Functor.map_comp]
      congr }

/-- The side `(0, 0) → (1, 0)` of the square. -/
theorem squareOfMaps_top (h : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) :
    (squareOfMaps top left right bot w).map (homOfLE h) = top :=
  Category.id_comp top

/-- The side `(0, 0) → (0, 1)` of the square. -/
theorem squareOfMaps_left (h : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) :
    (squareOfMaps top left right bot w).map (homOfLE h) = left :=
  Category.comp_id left

/-- The side `(1, 0) → (1, 1)` of the square. -/
theorem squareOfMaps_right (h : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)) :
    (squareOfMaps top left right bot w).map (homOfLE h) = right :=
  Category.comp_id right

/-- The side `(0, 1) → (1, 1)` of the square. -/
theorem squareOfMaps_bottom (h : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) :
    (squareOfMaps top left right bot w).map (homOfLE h) = bot :=
  Category.id_comp bot

end squares

section edges

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (S : Fin 2 × Fin 2 ⥤ C)

/-- An edge of a strict square is the edge of the map between its corners. -/
theorem yonedaEquiv_comp_strictSquare (r : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⊗ Δ[1])
    {a b : Fin 2 × Fin 2} (h : a ≤ b)
    (ha : CoherentNerve.squareVertices (SSet.yonedaEquiv r) 0 = a)
    (hb : CoherentNerve.squareVertices (SSet.yonedaEquiv r) 1 = b) :
    SSet.yonedaEquiv (r ≫ CoherentNerve.strictSquare S) =
      (CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (S.map (homOfLE h))) := by
  subst ha hb
  rw [SSet.yonedaEquiv_comp]
  refine congrArg ((CoherentNerve.ofNerve C).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  exact Eq.trans rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end edges

/-- A map of Kan complexes is a homotopy equivalence followed by a Kan fibration. -/
theorem exists_fibration_replacement {P Y : InfinityCat.Kan.{u}} (f : P ⟶ Y) :
    ∃ (P' : InfinityCat.Kan.{u}) (j : P ⟶ P') (f' : P' ⟶ Y), j ≫ f' = f ∧
      Fibration f'.hom ∧ IsHomotopyEquivalence j.hom := by
  obtain ⟨Z, i, p, hip, hi, hp⟩ := CobordismProgram.exists_anodyne_fibration f.hom
  have : SSet.KanComplex Y.obj := Y.property
  have : SSet.KanComplex P.obj := P.property
  have : SSet.KanComplex Z := CobordismProgram.kanComplex_of_fibration p
  exact ⟨⟨Z, this⟩, ObjectProperty.homMk i, ObjectProperty.homMk p,
    ObjectProperty.hom_ext _ hip, hp,
    InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence
      (HigherCat.IsWeakEquivalence.of_anodyneExtensions hi)⟩

/-- Every edge of spaces is the edge of a map of Kan complexes. -/
theorem exists_eq_ofNerve_mk₁ (σ : infinityCategoryOfSpaces.{u} _⦋1⦌) :
    ∃ (P Y : InfinityCat.Kan.{u}) (f : P ⟶ Y),
      σ = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ σ⟩

/-- The side of the square at the end `1` of the first factor, through the interval. -/
theorem δ_zero_whiskerRight_eq :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, stdSimplex.δ_zero_eq_const,
      SSet.comp_const]
  · simp

/-- **A cospan of spaces is naturally equivalent to the cospan of a cartesian square of Kan
complexes with fibrations into the last corner.** -/
theorem exists_fibrantPullback_cospan
    (p : (Λ[2, 2] : SSet.{u + 1}) ⟶ infinityCategoryOfSpaces.{u}) :
    ∃ S : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u}, IsFibrantPullback S ∧
      AreNaturallyEquivalent p (ι₁ ≫ cospanCollapse ≫ CoherentNerve.strictSquare S) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨P, Y, f, hf⟩ := exists_eq_ofNerve_mk₁ (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ p))
  obtain ⟨Q, Y', g, hg⟩ := exists_eq_ofNerve_mk₁ (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ p))
  obtain rfl : Y = Y' := by
    have h : infinityCategoryOfSpaces.{u}.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ p)) =
        infinityCategoryOfSpaces.{u}.δ 0 (SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ p)) := by
      rw [δ_yonedaEquiv_eq_app, δ_yonedaEquiv_eq_app]
      exact congrArg (p.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
        fin_cases l; rfl))
    rw [hf, hg] at h
    exact congrArg (fun v : infinityCategoryOfSpaces.{u} _⦋0⦌ => v.obj ⟨⟨0⟩⟩) h
  obtain ⟨P', j, f', hjf, hf', hj⟩ := exists_fibration_replacement f
  obtain ⟨Q', k, g', hkg, hg', hk⟩ := exists_fibration_replacement g
  have := hf'
  have := hg'
  have : SSet.KanComplex P'.obj := P'.property
  have : Fibration (pullback.fst f'.hom g'.hom) := (fibration_iff _).2
    (MorphismProperty.pullback_fst _ _ ((fibration_iff _).1 hg'))
  have : SSet.KanComplex (pullback f'.hom g'.hom) :=
    CobordismProgram.kanComplex_of_fibration (pullback.fst f'.hom g'.hom)
  let X : InfinityCat.Kan.{u} := ⟨pullback f'.hom g'.hom, this⟩
  let ip : X ⟶ P' := ObjectProperty.homMk (pullback.fst _ _)
  let iq : X ⟶ Q' := ObjectProperty.homMk (pullback.snd _ _)
  let S := squareOfMaps ip iq f' g' (ObjectProperty.hom_ext _ pullback.condition.symm)
  have hS : IsFibrantPullback S :=
    { isPullback := by
        simp only [cornerMap, S, squareOfMaps_top, squareOfMaps_left, squareOfMaps_right,
          squareOfMaps_bottom]
        exact IsPullback.of_hasPullback _ _
      fibration_right := by
        simp only [cornerMap, S, squareOfMaps_right]
        exact hf'
      fibration_bottom := by
        simp only [cornerMap, S, squareOfMaps_bottom]
        exact hg' }
  let z := CoherentNerve.strictSquare S
  -- the leg squares
  let Sf := squareOfMaps f j (𝟙 Y) f' (by rw [hjf, Category.comp_id])
  let Sg := squareOfMaps g k (𝟙 Y) g' (by rw [hkg, Category.comp_id])
  have hend : ∀ T : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u},
      stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ CoherentNerve.strictSquare T =
        snd _ _ ≫ SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (T.map
            (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))))) :=
    fun T => by
      rw [δ_zero_whiskerRight_eq, Category.assoc]
      exact congrArg (snd _ _ ≫ ·) ((Equiv.eq_symm_apply _).2
        (yonedaEquiv_comp_strictSquare T _ _ rfl rfl))
  have hwf : stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ CoherentNerve.strictSquare Sf =
      stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ CoherentNerve.strictSquare Sg := by
    rw [hend, hend]
    simp only [Sf, Sg, squareOfMaps_right]
    rfl
  let PO := horn₂₂.isPushout.{u + 1}.map (tensorRight (Δ[1] : SSet.{u + 1}))
  let H : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u} :=
    PO.desc (CoherentNerve.strictSquare Sf) (CoherentNerve.strictSquare Sg) hwf
  have hH₂ : horn₂₂.ι₀₂ ▷ Δ[1] ≫ H = CoherentNerve.strictSquare Sf := PO.inl_desc _ _ _
  have hH₁ : horn₂₂.ι₁₂ ▷ Δ[1] ≫ H = CoherentNerve.strictSquare Sg := PO.inr_desc _ _ _
  have hp : AreNaturallyEquivalent p (ι₁ ≫ cospanCollapse ≫ z) := by
    refine ⟨H, horn₂₂.isPushout.hom_ext ?_ ?_, horn₂₂.isPushout.hom_ext ?_ ?_, fun v => ?_⟩
    · rw [← ι₀_comp_assoc, hH₂]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sf ι₀
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans ?_)
      rw [hf]
      simp only [Sf, squareOfMaps_top]
      rfl
    · rw [← ι₀_comp_assoc, hH₁]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sg ι₀
        (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans ?_)
      rw [hg]
      simp only [Sg, squareOfMaps_top]
      rfl
    · rw [← ι₁_comp_assoc, hH₂, ← ι₁_comp_assoc, ← Category.assoc (horn₂₂.ι₀₂ ▷ Δ[1]),
        ι₀₂_cospanCollapse, ← Category.assoc ι₁]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sf ι₁
        (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).trans
          (Eq.trans ?_ (yonedaEquiv_comp_strictSquare S _
            (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).symm))
      simp only [Sf, S, squareOfMaps_bottom, squareOfMaps_right]
      rfl
    · rw [← ι₁_comp_assoc, hH₁, ← ι₁_comp_assoc, ← Category.assoc (horn₂₂.ι₁₂ ▷ Δ[1]),
        ι₁₂_cospanCollapse, ← Category.assoc ι₁]
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_comp_strictSquare Sg ι₁
        (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).trans
          (Eq.trans ?_ (yonedaEquiv_comp_strictSquare S _
            (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).symm))
      simp only [Sg, S, squareOfMaps_bottom]
      rfl
    · have key : ∀ (ι : (Δ[1] : SSet.{u + 1}) ⟶ (Λ[2, 2] : SSet.{u + 1}))
          (T : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u}) (w : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
          (a b : Fin 2 × Fin 2) (hab : a ≤ b),
          ι ▷ Δ[1] ≫ H = CoherentNerve.strictSquare T →
          CoherentNerve.squareVertices (SSet.yonedaEquiv
            (lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u + 1})))) 0 = a →
          CoherentNerve.squareVertices (SSet.yonedaEquiv
            (lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u + 1})))) 1 = b →
          SSet.yonedaEquiv (lift (SSet.const (ι.app _ w)) (𝟙 Δ[1]) ≫ H) =
            (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
              (ComposableArrows.mk₁ (T.map (homOfLE hab))) := by
        intro ι T w a b hab hι ha hb
        rw [← SSet.const_comp w ι, ← lift_whiskerRight, Category.assoc, hι]
        exact yonedaEquiv_comp_strictSquare T _ hab ha hb
      have inv : ∀ {A B : InfinityCat.Kan.{u}} (m : A ⟶ B), IsHomotopyEquivalence m.hom →
          ∀ σ, σ = (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
            (ComposableArrows.mk₁ m) →
          infinityCategoryOfSpaces.{u}.IsInvertibleEdge σ := by
        rintro A B m hm σ rfl
        exact InfinityCat.isInvertibleEdge_ofNerve m hm
      have inv' : infinityCategoryOfSpaces.{u}.IsInvertibleEdge
          (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H)) := by
        obtain h | h | h : v.1 0 = (0 : Fin 3) ∨ v.1 0 = 1 ∨ v.1 0 = 2 :=
          (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) _
        · obtain rfl : v = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0) :=
            Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
          refine inv (Sf.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))) ?_ _
            (key _ Sf _ _ _ _ hH₂ rfl rfl)
          simp only [Sf, squareOfMaps_left]
          exact hj
        · obtain rfl : v = horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0) :=
            Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
          refine inv (Sg.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))) ?_ _
            (key _ Sg _ _ _ _ hH₁ rfl rfl)
          simp only [Sg, squareOfMaps_left]
          exact hk
        · obtain rfl : v = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1) :=
            Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact h)
          refine inv (Sf.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))) ?_ _
            (key _ Sf _ _ _ _ hH₂ rfl rfl)
          refine (congrArg (fun m : Y ⟶ Y => IsHomotopyEquivalence m.hom)
            (squareOfMaps_right f j (𝟙 Y) f' _ _)).mpr ?_
          have : SSet.KanComplex Y.obj := Y.property
          exact InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence (X := Y.obj) (Y := Y.obj)
            (HigherCat.IsWeakEquivalence.of_anodyneExtensions
              (SSet.anodyneExtensions.of_isIso (𝟙 Y.obj)))
      exact InfinityCat.isInvertibleEdge_of_edge_eq rfl
        (InfinityCat.isInvertibleEdge_of_invStruct inv'.some)
  exact ⟨S, hS, hp⟩

/-- **Cospans of spaces have final cones.** -/
theorem exists_isFinalCone_spaces_cospan
    (p : (Λ[2, 2] : SSet.{u + 1}) ⟶ infinityCategoryOfSpaces.{u}) :
    ∃ (c : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u})
      (y : infinityCategoryOfSpaces.{u} _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨S, hS, hp⟩ := exists_fibrantPullback_cospan p
  let z := CoherentNerve.strictSquare S
  exact exists_isFinalCone_of_areNaturallyEquivalent hp
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) rfl).trans
      ((Category.assoc _ _ _).trans (ι₀_cospanCollapse_comp z)))) rfl
    ((isPullbackSquare_iff_isFinalCone z).1 (isPullbackSquare_strictSquare hS))

end FoundationalLemmas.SigmaInfinity

end
