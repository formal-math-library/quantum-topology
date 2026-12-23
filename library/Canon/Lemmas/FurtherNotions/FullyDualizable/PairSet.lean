import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.FurtherNotions.FullyDualizable.DiscreteTargets

/-!
# The `Γ`-set of pairs of different elements

The pairs of different elements of `{1, …, m}` and a base point form a `Γ`-set with one element at
`⟨1⟩`. So it has duals, but it is not the `Γ`-set of a monoid, and every natural transformation to
it from a symmetric monoidal (∞,n)-category is trivial.

## Main definition and results

* `HigherCat.pairSet`: the `Γ`-set.
* `HigherCat.hasDuals_pairSet`: it has duals.
* `HigherCat.InftyNCat.subsingleton_hom_pairSet`: up to homotopy there is at most one functor to it
  from a symmetric monoidal (∞,n)-category.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A pair of different elements of `{1, …, m}`, or the base point. -/
abbrev DistinctPair (m : ℕ) : Type :=
  {p : Fin (m + 1) × Fin (m + 1) // p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 → p = 0}

namespace DistinctPair

variable {m k l : ℕ}

/-- The image of a pair under a map: the base point when one of the elements goes to the base point
or when both go to the same element. -/
def push (f : Fin (m + 1) → Fin (k + 1)) (p : DistinctPair m) : DistinctPair k :=
  ⟨if f p.1.1 = 0 ∨ f p.1.2 = 0 ∨ f p.1.1 = f p.1.2 then 0 else (f p.1.1, f p.1.2), by
    split_ifs with h <;> simp_all⟩

/-- The identity does not change a pair. -/
theorem push_id (p : DistinctPair m) : push id p = p := by
  refine Subtype.ext ?_
  simp only [push, id]
  split_ifs with h
  · exact (p.2 h).symm
  · rfl

/-- The image under a composite. -/
theorem push_comp (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1)) (hg : g 0 = 0)
    (p : DistinctPair m) : push (g ∘ f) p = push g (push f p) := by
  refine Subtype.ext ?_
  by_cases h : f p.1.1 = 0 ∨ f p.1.2 = 0 ∨ f p.1.1 = f p.1.2
  · have h' : g (f p.1.1) = 0 ∨ g (f p.1.2) = 0 ∨ g (f p.1.1) = g (f p.1.2) := by
      rcases h with h | h | h <;> simp [h, hg]
    simp [push, h, h', hg]
  · simp [push, h]

/-- A pair in `{1, 2, 3}` does not lie both in `{1, 2}` and in `{1, 3}`. -/
theorem push_three : ∀ p : DistinctPair 3, push (k := 2) ![0, 1, 2, 0] p = push ![0, 1, 0, 2] p →
    push (k := 2) ![0, 1, 2, 0] p = ⟨0, fun _ => rfl⟩ := by
  decide

/-- A pair that is not the base point keeps this property under some map to `⟨2⟩`. -/
theorem exists_push_ne_zero (p : DistinctPair m) (hp : p.1 ≠ 0) :
    ∃ f : Fin (m + 1) → Fin 3, f 0 = 0 ∧ (push (k := 2) f p).1 ≠ 0 := by
  have h := mt p.2 hp
  simp only [not_or] at h
  refine ⟨fun j => if j = p.1.1 then 1 else if j = p.1.2 then 2 else 0, ?_, ?_⟩
  · exact (if_neg (Ne.symm h.1)).trans (if_neg (Ne.symm h.2.1))
  · simp [push, Ne.symm h.2.2]

end DistinctPair

/-- The pairs of different elements of `{1, …, m}` and a base point, as a `Γ`-set. -/
def pairSet : SegalGamma ⥤ Type where
  obj m := DistinctPair m
  map f := ↾DistinctPair.push f.hom.toFun
  map_id _ := ConcreteCategory.hom_ext _ _ fun p => DistinctPair.push_id p
  map_comp _ g := ConcreteCategory.hom_ext _ _ fun p =>
    DistinctPair.push_comp _ _ g.hom.map_point p

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Every natural transformation from a symmetric monoidal (∞,n)-category to the `Γ`-set of pairs is
trivial on components. -/
theorem pairSet_eq_zero (hA : IsSymmetricMonoidal A)
    (θ : A ⟶ pairSet ⋙ discrete ⋙ Functor.const _) (K : (Fin n → SimplexCategory)ᵒᵖ) (m : ℕ)
    (c : SSet.π₀ ((A.obj m).obj K)) : (discreteHomEquiv ((θ.app m).app K) c).1 = 0 := by
  have hb := fun m => bijective_π₀_of_pi_lift _ (hA.2 m K)
  have hθ : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (c : SSet.π₀ ((A.obj m).obj K)),
      discreteHomEquiv ((θ.app k).app K) (SSet.mapπ₀ ((A.map f).app K) c) =
        DistinctPair.push f.hom.toFun (discreteHomEquiv ((θ.app m).app K) c) := fun f c => by
    obtain ⟨x, rfl⟩ := c.mk_surjective
    exact congrArg (fun φ => (φ.app K).app (op ⦋0⦌) x) (θ.naturality f)
  -- at `⟨2⟩` a component is the image of one at `⟨3⟩` in two ways
  have h₂ : ∀ c : SSet.π₀ ((A.obj (2 : ℕ)).obj K),
      discreteHomEquiv ((θ.app (2 : ℕ)).app K) c = ⟨0, fun _ => rfl⟩ := fun c => by
    let a := fun i => SSet.mapπ₀ ((A.map (SegalGamma.segalMorphism 2 i)).app K) c
    obtain ⟨d, hd⟩ := (hb 3).2 ![a 0, a 1, a 1]
    have key : ∀ (f : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ)) (σ : Fin 2 → Fin 3),
        (∀ i, f ≫ SegalGamma.segalMorphism 2 i = SegalGamma.segalMorphism 3 (σ i)) →
        (∀ i, ![a 0, a 1, a 1] (σ i) = a i) → SSet.mapπ₀ ((A.map f).app K) d = c :=
      fun f σ h₁ h₂ => (hb 2).1 (funext fun i =>
        ((SSet.mapπ₀_comp_apply _ _ d).symm.trans (congrArg (fun g => SSet.mapπ₀ (g.app K) d)
          ((A.map_comp _ _).symm.trans (congrArg A.map (h₁ i))))).trans
            ((congrFun hd (σ i)).trans (h₂ i)))
    have e₁ := key (SegalGamma.ofFun ![1, 2, 0]) ![0, 1]
      (fun i => SegalGamma.hom_ext (by revert i; decide)) (fun i => by fin_cases i <;> rfl)
    have e₂ := key (SegalGamma.ofFun ![1, 0, 2]) ![0, 2]
      (fun i => SegalGamma.hom_ext (by revert i; decide)) (fun i => by fin_cases i <;> rfl)
    have e := (hθ _ d).symm.trans ((congrArg _ (e₁.trans e₂.symm)).trans (hθ _ d))
    exact (congrArg _ e₁).symm.trans ((hθ _ d).trans (DistinctPair.push_three _ e))
  by_contra hc
  obtain ⟨f, hf, h⟩ := DistinctPair.exists_push_ne_zero _ hc
  exact h (congrArg Subtype.val ((hθ (InducedCategory.homMk ⟨f, hf⟩) c).symm.trans (h₂ _)))

/-- The `Γ`-set of pairs has duals: there is only one object. -/
theorem hasDuals_pairSet :
    HasDuals (pairSet ⋙ discrete ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) := by
  refine ⟨fun f => ?_, fun j _ h => absurd h (Nat.not_lt_zero j)⟩
  let Y := (deloopingSpace
    (pairSet ⋙ discrete ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ)).cells 1
  let x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌ := (⟨0, fun _ => rfl⟩ : DistinctPair 0)
  obtain rfl : f = degenerateSimplex Y 1 x :=
    (by decide : ∀ p q : DistinctPair 1, p = q) f (degenerateSimplex Y 1 x)
  have h := exists_simplex_edges_degenerateSimplex Y x (unitCounitCell_degenerateSimplex x) 1 2 2 3
  exact ⟨⟨_, h⟩, _, h⟩

namespace InftyNCat

open CobordismGeneral.Localisation

/-- In a model every two functors from a symmetric monoidal (∞,n)-category to the `Γ`-set of pairs
agree up to homotopy. -/
theorem subsingleton_hom_pairSet {C : SSet.{1}} [SSet.Quasicategory C]
    {L : nerve (InftyNCat.{0} n) ⟶ C}
    (hL : SSet.IsLocalizationAt (fun e => levelwiseWeakEquivalences.{0} n
      (e : ComposableArrows (InftyNCat.{0} n) 1).hom) L) {A : SegalGamma ⥤ InftyNCat.{0} n}
    (hA : IsSymmetricMonoidal (A ⋙ ObjectProperty.ι _)) :
    Subsingleton ((diagramFunctor SegalGamma L).obj A ⟶
      (diagramFunctor SegalGamma L).obj (pairSet ⋙ ofSet n)) := by
  obtain ⟨ψ, -⟩ := exists_equiv_diagramFunctor (C := ⟨C, inferInstance⟩)
    (L := ObjectProperty.homMk L) hL A
  refine ⟨fun f f' => (ψ _).injective ?_⟩
  ext m : 2
  apply ObjectProperty.hom_ext
  ext K : 2
  exact discreteHomEquiv.injective (funext fun c => Subtype.ext
    ((pairSet_eq_zero hA (Functor.whiskerRight (ψ _ f) (ObjectProperty.ι _)) K m c).trans
      (pairSet_eq_zero hA (Functor.whiskerRight (ψ _ f') (ObjectProperty.ι _)) K m c).symm))

end InftyNCat

end HigherCat
