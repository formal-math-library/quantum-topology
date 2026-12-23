/-
Categories of endomorphisms and of double loops in spaces with terminal levels.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.HigherCat.LevelwiseTerminal
import Canon.Lemmas.HigherCat.NaturalSpanTerminal
import Canon.Lemmas.HigherCat.PointGamma
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Defs

/-!
# Loops at the point

In a multiple simplicial space whose levels are terminal the endomorphisms of an object and the
double loops at it form the trivial braided category. A functor from Segal's category with such
a value at `⟨1⟩` need not be symmetric monoidal: the subsets with at least two elements of the
finite sets, smaller ones collapsed, give one.

## Main definitions and results

* `HigherFusion.PointModels.endComparisons`, `HigherFusion.PointModels.loopComparisons`: the
  comparisons with the trivial category.
* `HigherFusion.PointModels.pairsGamma`: a functor with point at `⟨1⟩` whose Segal map at `⟨2⟩`
  is not bijective.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.PointModels

/-- The category with one morphism, as a braided category. -/
abbrev Trivial : Type :=
  Discrete (Multiplicative (Fin 1))

/-- Any two functors to the trivial category are isomorphic. -/
def natIso {A : Type*} [Category A] (F G : A ⥤ Trivial) : F ≅ G :=
  NatIso.ofComponents (fun _ => eqToIso (Subsingleton.elim _ _)) fun _ => Subsingleton.elim _ _

variable {n : ℕ}

/-- The homotopy category of a space with terminal levels is the trivial category. -/
theorem isEquivalence_toTrivial (X : NUpleSimplicialSpace.{0} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) :
    ((Functor.const (hoCat X)).obj (⟨1⟩ : Trivial)).IsEquivalence :=
  have hh := hoCat.subsingleton_hom_of_isTerminal X hX
  have := hoCat.subsingleton_of_isTerminal X hX
  have ⟨x⟩ := nonempty_obj_of_isTerminal X hX
  { faithful := ⟨fun {p q} _ _ _ => (hh p q).elim _ _⟩
    full := ⟨fun {p q} _ => ⟨eqToHom (Subsingleton.elim p q), Subsingleton.elim _ _⟩⟩
    essSurj := ⟨fun _ => ⟨hoCat.mk x, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }

/-- At an object of a space with terminal levels the endomorphisms form the trivial category. -/
def endComparisons (Y : NUpleSimplicialSpace.{0} (n + 2)) (y : Y.Obj)
    (hY : ∀ K, Nonempty (IsTerminal (Y.obj K))) : EndComparisons Y y Trivial where
  realize := (Functor.const _).obj ⟨1⟩
  isEquivalence := isEquivalence_toTrivial _ (nonempty_isTerminal_homSpace_obj Y hY y y)
  tensorIso := natIso _ _
  unitIso := natIso _ _
  associator_eq _ := Subsingleton.elim _ _
  leftUnitor_eq _ := Subsingleton.elim _ _
  rightUnitor_eq _ := Subsingleton.elim _ _

/-- Chains of endomorphisms in a space with terminal levels have terminal levels. -/
theorem nonempty_isTerminal_endChainSpace {Y : NUpleSimplicialSpace.{0} (n + 1)}
    (hY : ∀ K, Nonempty (IsTerminal (Y.obj K))) (y : Y.Obj) (a : SimplexCategory)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : Nonempty (IsTerminal ((endChainSpace Y y a).obj K)) := by
  have h (L) : IsTerminal ((Y.curry.obj (op ⦋0⦌)).obj L) := (hY _).some
  have hF : IsTerminal (∏ᶜ fun _ : Fin (a.len + 1) => Y.curry.obj (op ⦋0⦌)) :=
    IsTerminal.ofUniqueHom
      (fun _ => Pi.lift fun _ =>
        { app := fun L => (h L).from _, naturality := fun _ _ _ => (h _).hom_ext _ _ })
      fun _ _ => Pi.hom_ext _ _ fun _ => NatTrans.ext (funext fun L => (h L).hom_ext _ _)
  exact ⟨hoPullback.isTerminal _ _ (hY _).some SSet.stdSimplex.isTerminalObj₀
    (hF.isTerminalObj ((evaluation _ _).obj K) _)⟩

/-- At an object of a space with terminal levels the double loops form the trivial category. -/
def loopComparisons (X : NUpleSimplicialSpace.{0} (n + 3)) (x : X.Obj)
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) : LoopComparisons X x Trivial where
  toEndComparisons := endComparisons _ _ (nonempty_isTerminal_homSpace_obj X hX x x)
  isNFoldSegal := isNFoldSegal_of_forall_isTerminal X hX
  alongIso := natIso _ _
  alongUnitIso := natIso _ _
  alongAssociator_eq _ := Subsingleton.elim _ _
  alongLeftUnitor_eq _ := Subsingleton.elim _ _
  alongRightUnitor_eq _ := Subsingleton.elim _ _
  interchange_eq _ := Subsingleton.elim _ _

/-- The subsets of `{1, …, m}` that are empty or have at least two elements. -/
def Pairs (m : SegalGamma) : Type :=
  {s : Finset (Fin ((show ℕ from m) + 1)) // 0 ∉ s ∧ s.card ≠ 1}

/-- The image of a subset without the base point, collapsed to the empty set if it is small. -/
def pairsImage {m m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (s : Finset (Fin (m + 1))) :
    Finset (Fin (m' + 1)) :=
  if 2 ≤ ((s.image f).erase 0).card then (s.image f).erase 0 else ∅

/-- The image is again such a subset. -/
theorem pairsImage_mem {m m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (s : Finset (Fin (m + 1))) :
    0 ∉ pairsImage f s ∧ (pairsImage f s).card ≠ 1 := by
  unfold pairsImage
  split_ifs with h
  · exact ⟨Finset.notMem_erase _ _, by omega⟩
  · simp

/-- Images compose. -/
theorem pairsImage_comp {m m' m'' : ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (g : Fin (m' + 1) → Fin (m'' + 1)) (hg : g 0 = 0) (s : Finset (Fin (m + 1))) :
    pairsImage (g ∘ f) s = pairsImage g (pairsImage f s) := by
  have e : (((s.image f).erase 0).image g).erase 0 = (s.image (g ∘ f)).erase 0 := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨hy, _, ⟨-, a, ha, rfl⟩, rfl⟩
      exact ⟨hy, a, ha, rfl⟩
    · rintro ⟨hy, a, ha, rfl⟩
      exact ⟨hy, f a, ⟨fun h => hy (by rw [h, hg]), a, ha, rfl⟩, rfl⟩
  by_cases h : 2 ≤ ((s.image f).erase 0).card
  · conv_rhs => rw [pairsImage, pairsImage, if_pos h, e]
    rfl
  · have hle : ((s.image (g ∘ f)).erase 0).card ≤ 1 := by
      rw [← e]
      exact (Finset.card_erase_le).trans (Finset.card_image_le.trans (by omega))
    simp only [pairsImage, if_neg h, Finset.image_empty, Finset.erase_empty, Finset.card_empty]
    rw [if_neg (by omega), if_neg (by omega)]

/-- A functor from Segal's category with the point as value at `⟨1⟩` and two points at `⟨2⟩`. -/
def pairsGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  let P : SegalGamma ⥤ Type :=
    { obj := Pairs
      map := fun f => ↾fun s => ⟨pairsImage f.hom.toFun s.1, pairsImage_mem _ _⟩
      map_id := fun m => by
        ext s
        refine Subtype.ext ?_
        change pairsImage id s.1 = s.1
        obtain ⟨s, h0, h1⟩ := s
        simp only [pairsImage, Finset.image_id, Finset.erase_eq_of_notMem h0]
        split_ifs with h
        · rfl
        · exact (Finset.card_eq_zero.1 (by omega)).symm
      map_comp := fun f g => by
        ext s
        exact Subtype.ext (pairsImage_comp _ _ g.hom.map_point s.1) }
  P ⋙ discrete ⋙ Functor.const _

/-- The value at `⟨1⟩` has terminal levels. -/
theorem nonempty_isTerminal_pairsGamma_one (K) :
    Nonempty (IsTerminal ((pairsGamma.obj (1 : ℕ)).obj K)) := by
  have : Subsingleton (Pairs (1 : ℕ)) := ⟨fun s t => Subtype.ext <| by
    have h : ∀ s : Pairs (1 : ℕ), s.1 = ∅ := fun s => by
      obtain ⟨s, h0, h1⟩ := s
      have hs : s ⊆ {1} := fun i hi => by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · exact absurd hi h0
        · simp
      rcases Finset.subset_singleton_iff.1 hs with rfl | rfl
      · rfl
      · simp at h1
    rw [h s, h t]⟩
  exact ⟨IsTerminal.ofUniqueHom
    (fun _ => SSet.const (Y := discrete.obj (Pairs (1 : ℕ))) (⟨∅, by simp⟩ : Pairs (1 : ℕ)))
    fun _ φ => discrete_hom_ext fun x => this.elim _ _⟩

/-- That functor is not symmetric monoidal. -/
theorem not_isSymmetricMonoidal_pairsGamma : ¬ IsSymmetricMonoidal pairsGamma := fun h => by
  have hb := ((h.2 2 (op (zeroIndex 3))).bijective_mapπ₀).1
  have hs : Subsingleton ((∏ᶜ fun _ : Fin 2 => (pairsGamma.obj (1 : ℕ)).obj
      (op (zeroIndex 3))) _⦋0⦌) := by
    obtain ⟨ht⟩ := nonempty_isTerminal_pairsGamma_one (op (zeroIndex 3))
    exact subsingleton_vertices_of_isTerminal
      (IsTerminal.ofUniqueHom (fun W => Pi.lift fun _ => ht.from W)
        fun _ _ => Pi.hom_ext _ _ fun _ => ht.hom_ext _ _)
  have e := @hb (SSet.π₀.mk (X := discrete.obj (Pairs (2 : ℕ))) (⟨∅, by simp⟩ : Pairs (2 : ℕ)))
    (SSet.π₀.mk (X := discrete.obj (Pairs (2 : ℕ))) (⟨{1, 2}, by decide⟩ : Pairs (2 : ℕ)))
    (congrArg SSet.π₀.mk (Subsingleton.elim _ _))
  have e' := congrArg Subtype.val ((π₀DiscreteEquiv (Pairs (2 : ℕ))).apply_eq_iff_eq.2 e)
  exact absurd e' (by decide)

end HigherFusion.PointModels
