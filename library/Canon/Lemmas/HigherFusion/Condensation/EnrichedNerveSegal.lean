import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerve
import Canon.Lemmas.HigherFusion.Condensation.SigmaSpace
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# The Segal conditions of the nerve of an enriched category

The nerve of a category enriched in n-uple simplicial spaces is strictly Segal in its first
direction, over a discrete space of objects, and its level `1` is the disjoint union of the
objects of morphisms.  So it is an (n+1)-uple Segal space with Kan levels as soon as the objects
of morphisms are n-uple Segal spaces with Kan levels.

## Main results

* `HigherFusion.kanComplex_enrichedNerve_obj`
* `HigherFusion.isNUpleSegal_enrichedNerve`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat

variable {n : ℕ}

/-- The disjoint union of a family of n-uple simplicial spaces. -/
def sigmaNUple {T : Type u} (F : T → NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n where
  obj k := sigmaSpace fun t => (F t).obj k
  map φ := sigmaSpace.map fun t => (F t).map φ
  map_id k := sigmaSpace.hom_ext fun t => by
    rw [sigmaSpace.ι_map, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  map_comp φ ψ := sigmaSpace.hom_ext fun t => by
    rw [sigmaSpace.ι_map, Functor.map_comp, sigmaSpace.map_comp, sigmaSpace.ι_map]

/-- A disjoint union of n-uple Segal spaces with Kan levels is an n-uple Segal space. -/
theorem isNUpleSegal_sigmaNUple {T : Type u} {F : T → NUpleSimplicialSpace.{u} n}
    (hK : ∀ t k, SSet.KanComplex ((F t).obj k)) (h : ∀ t, IsNUpleSegal (F t)) :
    IsNUpleSegal (sigmaNUple F) := fun i k => by
  have hk : ∀ (a : ℕ) t, SSet.KanComplex ((F t).obj (op ((sliceFunctor i k).obj ⦋a⦌))) :=
    fun a t => hK t _
  have hh := fun t => (h t i k).2
  refine ⟨fun m => ?_, fun m j => ?_⟩
  · have := hk m
    exact sigmaSpace.kanComplex (F := fun t => (F t).obj (op ((sliceFunctor i k).obj ⦋m⦌)))
  · have := hk m
    have := hk j
    have := hk 0
    dsimp only [NUpleSimplicialSpace.slice, Functor.comp_map, Functor.op_map, sigmaNUple]
    refine sigmaSpace.isHomotopyPullback_map fun t => ?_
    exact hh t m j

variable (C : Type u) [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]

/-- The image of a single morphism under a functor, as a chain. -/
theorem mk₁_comp {D D' : Type u} [Category.{u} D] [Category.{u} D'] (P : D ⥤ D') {x y : D}
    (f : x ⟶ y) : ComposableArrows.mk₁ f ⋙ P = ComposableArrows.mk₁ (P.map f) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The chains of one morphism are the disjoint union of the objects of morphisms. -/
def sigmaHomToChains :
    sigmaNUple (fun p : C × C => enrichedHom (n := n) p.1 p.2) ⟶ enrichedChains C 1 where
  app k :=
    { app := fun l => ↾fun x =>
        ComposableArrows.mk₁ (C := LevelCat C k l) (X₀ := x.1.1) (X₁ := x.1.2) x.2
      naturality := fun l l' ψ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        obtain ⟨⟨x₀, x₁⟩, f⟩ := x
        refine Eq.trans ?_ (mk₁_comp (LevelCat.map (C := C) (𝟙 k) ψ)
          (x := (x₀ : LevelCat C k l)) (y := x₁) f).symm
        refine congrArg (fun g => ComposableArrows.mk₁ (C := LevelCat C k l') (X₀ := x₀) (X₁ := x₁)
            g)
          ?_
        change ((enrichedHom (n := n) (C := C) x₀ x₁).obj k).map ψ f =
          ((enrichedHom (n := n) (C := C) x₀ x₁).map (𝟙 k)).app l'
            (((enrichedHom (n := n) (C := C) x₀ x₁).obj k).map ψ f)
        rw [CategoryTheory.Functor.map_id]
        rfl }
  naturality k k' φ := by
    ext l x
    obtain ⟨⟨x₀, x₁⟩, f⟩ := x
    refine Eq.trans ?_ (mk₁_comp (LevelCat.map (C := C) φ (𝟙 l))
      (x := (x₀ : LevelCat C k l)) (y := x₁) f).symm
    refine congrArg (fun g => ComposableArrows.mk₁ (C := LevelCat C k' l) (X₀ := x₀) (X₁ := x₁) g)
        ?_
    change ((enrichedHom (n := n) (C := C) x₀ x₁).map φ).app l f =
      ((enrichedHom (n := n) (C := C) x₀ x₁).map φ).app l
        (((enrichedHom (n := n) (C := C) x₀ x₁).obj k).map (𝟙 l) f)
    rw [CategoryTheory.Functor.map_id]
    rfl

instance isIso_sigmaHomToChains : IsIso (sigmaHomToChains C (n := n)) := by
  have : ∀ k l, IsIso (((sigmaHomToChains C (n := n)).app k).app l) := fun k l => by
    rw [isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.2
      ⟨fun s : ComposableArrows (LevelCat C k l) 1 => ⟨(s.left, s.right), s.hom⟩, fun x => ?_,
        fun s => ?_⟩
    · rfl
    · exact ComposableArrows.mk₁_hom s
  have : ∀ k, IsIso ((sigmaHomToChains C (n := n)).app k) := fun k => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The chains of no morphism, as a map to the discrete space of objects. -/
def chainsZeroLabel : enrichedChains (n := n) C 0 ⟶ (Functor.const _).obj (discrete.obj C) where
  app k :=
    { app := fun l => ↾fun s : ComposableArrows (LevelCat C k l) 0 => s.obj 0
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

instance isIso_chainsZeroLabel : IsIso (chainsZeroLabel C (n := n)) := by
  have : ∀ k l, IsIso (((chainsZeroLabel C (n := n)).app k).app l) := fun k l => by
    rw [isIso_iff_bijective]
    exact Function.bijective_iff_has_inverse.2
      ⟨fun x => ComposableArrows.mk₀ (C := LevelCat C k l) x,
        fun s => ComposableArrows.ext₀ rfl, fun _ => rfl⟩
  have : ∀ k, IsIso ((chainsZeroLabel C (n := n)).app k) := fun k => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The chains of no morphism have only constant paths. -/
theorem hasConstantPaths_chainsZero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((enrichedChains (n := n) C 0).obj k) :=
  hasConstantPaths_of_iso ((asIso (chainsZeroLabel C)).app k)

/-- The squares of the first direction are pullback squares. -/
theorem isPullback_enrichedChains (m j : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback
      (((enrichedChainsObject C).map (SimplexCategory.subinterval (n := m + j) 0 m
        (by omega)).op).app k)
      (((enrichedChainsObject C).map (SimplexCategory.subinterval (n := m + j) m j le_rfl).op).app
        k)
      (((enrichedChainsObject C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op).app k)
      (((enrichedChainsObject C).map (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op).app k) := by
  refine IsPullback.of_forall_isPullback_app fun l => ?_
  exact (isStrictSegal_iff_forall_isPullback (nerve (LevelCat C k l))).1 inferInstance m j

variable {C} (hK : ∀ (x y : C) k, SSet.KanComplex ((enrichedHom (n := n) x y).obj k))

include hK

/-- The spaces of chains are Kan complexes. -/
theorem kanComplex_enrichedChains_obj (a : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((enrichedChains (n := n) C a).obj k) := by
  have k₀ : SSet.KanComplex ((enrichedChains (n := n) C 0).obj k) :=
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (discrete.obj C)).obj k) := inferInstanceAs (SSet.KanComplex (discrete.obj C))
    kanComplex_of_isIso ((chainsZeroLabel C).app k)
  have k₁ : SSet.KanComplex ((enrichedChains (n := n) C 1).obj k) :=
    have : SSet.KanComplex ((sigmaNUple fun p : C × C => enrichedHom (n := n) p.1 p.2).obj k) :=
      have := fun p : C × C => hK p.1 p.2 k
      inferInstanceAs (SSet.KanComplex (sigmaSpace _))
    kanComplex_of_isIso ((inv (sigmaHomToChains C)).app k)
  induction a with
  | zero => exact k₀
  | succ a ih =>
    have : SSet.KanComplex (((enrichedChainsObject C).obj (op ⦋a⦌)).obj k) := ih
    have : SSet.KanComplex (((enrichedChainsObject C).obj (op ⦋1⦌)).obj k) := k₁
    have : SSet.KanComplex (((enrichedChainsObject C).obj (op ⦋0⦌)).obj k) := k₀
    have := isIso_hoPullback_lift_of_isPullback (hasConstantPaths_chainsZero C k)
      (isPullback_enrichedChains C a 1 k)
    have := kanComplex_hoPullback
      (((enrichedChainsObject C).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op).app k)
      (((enrichedChainsObject C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
    exact @kanComplex_of_isIso _ _ _ (isIso_hoPullback_lift_of_isPullback
      (hasConstantPaths_chainsZero C k) (isPullback_enrichedChains C a 1 k)) this

/-- The levels of the nerve are Kan complexes. -/
theorem kanComplex_enrichedNerve_obj (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((enrichedNerve C).obj K) :=
  kanComplex_enrichedChains_obj hK _ _

/-- The spaces of chains form n-uple Segal spaces when the objects of morphisms do. -/
theorem isNUpleSegal_enrichedChains (h : ∀ x y : C, IsNUpleSegal (enrichedHom (n := n) x y))
    (a : ℕ) : IsNUpleSegal (enrichedChains (n := n) C a) := by
  have h₀ : IsNUpleSegal (enrichedChains (n := n) C 0) :=
    IsNUpleSegal.of_iso (asIso (chainsZeroLabel C)).symm fun i k =>
      isSegalSpace_const (discrete.obj C)
  have h₁ : IsNUpleSegal (enrichedChains (n := n) C 1) :=
    IsNUpleSegal.of_iso (asIso (sigmaHomToChains C))
      (isNUpleSegal_sigmaNUple (fun p => hK p.1 p.2) fun p => h p.1 p.2)
  induction a with
  | zero => exact h₀
  | succ a ih =>
    let f := (enrichedChainsObject (n := n) C).map
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op
    let g := (enrichedChainsObject (n := n) C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    have w : (enrichedChainsObject (n := n) C).map
        (SimplexCategory.subinterval (n := a + 1) 0 a (by omega)).op ≫ f =
      (enrichedChainsObject C).map (SimplexCategory.subinterval (n := a + 1) a 1 le_rfl).op ≫ g :=
      NatTrans.ext (funext fun k => (isPullback_enrichedChains C a 1 k).w)
    have hiso : ∀ k, IsIso ((hoPullbackFunctor.lift w).app k) := fun k =>
      isIso_hoPullback_lift_of_isPullback (hasConstantPaths_chainsZero C k)
        (isPullback_enrichedChains C a 1 k)
    have := NatIso.isIso_of_isIso_app (hoPullbackFunctor.lift w)
    refine IsNUpleSegal.of_iso (asIso (hoPullbackFunctor.lift w)).symm fun i k => ?_
    exact isSegalSpace_hoPullbackFunctor (Functor.whiskerLeft (sliceFunctor i k).op f)
      (Functor.whiskerLeft (sliceFunctor i k).op g) (ih i k) (h₀ i k) (h₁ i k)

/-- **The nerve of a category enriched in n-uple Segal spaces is an (n+1)-uple Segal space.** -/
theorem isNUpleSegal_enrichedNerve (h : ∀ x y : C, IsNUpleSegal (enrichedHom (n := n) x y)) :
    IsNUpleSegal (enrichedNerve (n := n) C) := by
  intro i K
  induction i using Fin.cases with
  | zero =>
    refine isSegalSpace_slice_zero_joinFirst _ K
      ⟨fun m => kanComplex_enrichedChains_obj hK m _, fun m j => ?_⟩
    have hk : ∀ a : ℕ, SSet.KanComplex ((enrichedChainsObject C ⋙
        (evaluation _ _).obj (op fun i : Fin n => K i.succ)).obj (op ⦋a⦌)) :=
      fun a => kanComplex_enrichedChains_obj hK a _
    have := hk m
    have := hk j
    have := hk 0
    have sq := isPullback_enrichedChains C m j (op fun i : Fin n => K i.succ)
    exact .of_isWeakEquivalence_lift sq.w (@isWeakEquivalence_of_isIso _ _ _
      (isIso_hoPullback_lift_of_isPullback (hasConstantPaths_chainsZero C _) sq))
  | succ i =>
    exact isSegalSpace_slice_succ_joinFirst _ i K
      (isNUpleSegal_enrichedChains hK h _ i _)

end HigherFusion
