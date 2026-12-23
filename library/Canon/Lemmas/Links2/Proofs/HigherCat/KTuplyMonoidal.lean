/-
The notions of a k-tuply monoidal complete n-fold Segal space agree.
-/
import Canon.HigherCat.KTuplyMonoidal
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.Links2.Proofs.HigherCat.IteratedMonoid
import Canon.Lemmas.Links2.Proofs.HigherCat.NFoldSegal
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal

/-!
# `E_k`-monoidal `(∞, n)`-categories

A `k`-fold Segal monoid in complete n-fold Segal spaces is the older notion of a k-tuply monoidal
`(∞, n)`-category. It is the same condition on a (k+n)-uple simplicial space as the official one
for the carrier of an `E_k`-monoidal `(∞, n)`-category. Up to levelwise weak equivalence it is the
official one for the delooping in a k-tuply monoidal structure, which has one cell in each of the
first degrees and not only a contractible space of them.

## Main results

* `Published2.Links.HigherCat.isKTuplyMonoidal_iff_isIteratedMonoid`
* `Published2.Links.HigherCat.isKTuplyMonoidal_iff_exists_enMonoidalCategory`
* `Published2.Links.HigherCat.isKTuplyMonoidal_iff_isHybrid`
* `Published2.Links.HigherCat.isKTuplyMonoidal_iff_exists_isKMonoidal`
* `Published2.Links.HigherCat.isKTuplyMonoidal_iff_exists_kTuplyMonoidalStructure`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.Bridge

variable {k n : ℕ}

/-- Weak contractibility of a space, through the two forms of the point. -/
theorem isWeakEquivalence_terminal_from_iff (K : SSet.{u}) :
    Canon.IsWeakEquivalence (terminal.from K) ↔
      IsWeakEquivalence (CartesianMonoidalCategory.toUnit K) := by
  have : IsIso (terminal.from (𝟙_ (SSet.{u}))) :=
    isIso_of_isTerminal SemiCartesianMonoidalCategory.isTerminalTensorUnit terminalIsTerminal _
  rw [isWeakEquivalence_iff, show terminal.from K =
    CartesianMonoidalCategory.toUnit K ≫ terminal.from _ from terminal.hom_ext _ _]
  exact ⟨fun h => .of_comp_right (isWeakEquivalence_of_isIso _) h, fun h =>
    h.comp (isWeakEquivalence_of_isIso _)⟩

/-- **The two notions of an `E_k`-monoidal `(∞, n)`-category agree** as conditions on a (k+n)-uple
simplicial space. -/
theorem isKTuplyMonoidal_iff_isIteratedMonoid {X : NUpleSimplicialSpace.{u} (k + n)} :
    Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X ↔ IsIteratedMonoid k X :=
  ⟨fun h => ⟨fun a => isCompleteNFoldSegalSpace_iff.1 (h.isComplete a),
    fun i x hx => (isWeakEquivalence_terminal_from_iff _).1 (h.contractible i x hx),
    fun i x => isSegalSpace_iff.1 (h.segal i x)⟩, fun h =>
    ⟨fun i x => isSegalSpace_iff.2 (h.2.2 i x),
      fun i x hx => (isWeakEquivalence_terminal_from_iff _).2 (h.2.1 i x hx),
      fun a => isCompleteNFoldSegalSpace_iff.2 (h.1 a)⟩⟩

/-- For `k ≥ 1` the k-tuply monoidal spaces in the older sense are the carriers of the official
`E_k`-monoidal `(∞, n)`-categories; for `k = 0` the official notion has an object as further
datum. -/
theorem isKTuplyMonoidal_iff_exists_enMonoidalCategory {X : NUpleSimplicialSpace.{u} (k + n)}
    (hk : k = 0 → Nonempty X.Obj) :
    Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X ↔
      ∃ C : EnMonoidalCategory.{u} k n, C.carrier = X := by
  rw [isKTuplyMonoidal_iff_isIteratedMonoid]
  refine ⟨fun h => ⟨⟨X, h, fun e => (hk e).some⟩, rfl⟩, ?_⟩
  rintro ⟨C, rfl⟩
  exact C.isIteratedMonoid

/-- In an n-fold Segal space that is `(k - 1)`-connected every level with an index `0` at one of the
first `k` places is weakly contractible, whatever the other indices. -/
theorem isWeakEquivalence_toUnit_of_isNFoldSegal {X : NUpleSimplicialSpace.{u} (k + n)}
    (h : IsNFoldSegal X) (hc : ∀ j : ℕ, j + 1 = k → IsJConnected j X) (i : Fin k)
    (x : Fin (k + n) → SimplexCategory) (hx : x (Fin.castAdd n i) = ⦋0⦌) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (X.obj (op x))) := by
  obtain ⟨k', hk⟩ : ∃ k', k' + 1 = k := ⟨k - 1, Nat.sub_add_cancel i.pos⟩
  suffices H : ∀ d l : ℕ, l + d = i.1 → ∀ x : Fin (k + n) → SimplexCategory,
      x (Fin.castAdd n i) = ⦋0⦌ → (∀ a : Fin (k + n), a.1 < l → x a = ⦋1⦌) →
        IsWeakEquivalence (CartesianMonoidalCategory.toUnit (X.obj (op x))) from
    H i.1 0 (zero_add _) x hx fun a ha => absurd ha (Nat.not_lt_zero _)
  intro d
  induction d with
  | zero =>
    intro l hl x hx h1
    refine isWeakEquivalence_toUnit_of_isJConnected h (hc k' hk) (by omega)
      (i := Fin.castAdd n i) (by rw [Fin.val_castAdd]; omega) hx fun a ha => h1 a ?_
    have := Fin.lt_def.1 ha
    rw [Fin.val_castAdd] at this
    omega
  | succ d ih =>
    intro l hl x hx h1
    let p : Fin (k + n) := ⟨l, by omega⟩
    have hp : Fin.castAdd n i ≠ p := fun e => by
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd, p] at this
      omega
    have hy : ∀ (a : ℕ) (j : Fin (k + n)),
        (sliceFunctor p x).obj ⦋a⦌ j = if j = p then ⦋a⦌ else x j := fun a j => by
      simp only [sliceFunctor, Functor.pi'_obj]
      split <;> rfl
    have h₁ : IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((X.slice p x) _⦋1⦌)) := by
      refine ih (l + 1) (by omega) _ (by rw [hy, if_neg hp, hx]) fun a ha => ?_
      rw [hy]
      split_ifs with hap
      · rfl
      · exact h1 a (lt_of_le_of_ne (Nat.le_of_lt_succ ha) fun e => hap (Fin.ext e))
    have h₀ : IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((X.slice p x) _⦋0⦌)) := by
      refine isWeakEquivalence_toUnit_of_index_retract X (fun j => ?_) h₁
      rw [hy, hy]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hS : IsSegalSpace (X.slice p x) := h.1 p x
    have hZ : ∀ a : ℕ,
        IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((X.slice p x) _⦋a⦌)) := fun a => by
      induction a with
      | zero => exact h₀
      | succ a iha =>
        have := hS.1 a
        have := hS.1 1
        have := hS.1 0
        have : SSet.KanComplex (𝟙_ SSet.{u}) :=
          kanComplex_of_isTerminal SemiCartesianMonoidalCategory.isTerminalTensorUnit
        refine (isWeakEquivalence_toUnit_iff
          (isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit h₀
            (hS.2 a 1))).2 ?_
        rw [CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit _)
          ((CartesianMonoidalCategory.toUnit ((X.slice p x) _⦋a⦌) ⊗ₘ
            CartesianMonoidalCategory.toUnit ((X.slice p x) _⦋1⦌)) ≫ (λ_ (𝟙_ (SSet.{u}))).hom)]
        exact (isWeakEquivalence_tensorHom_of_kanComplex iha h₁).comp
          (isWeakEquivalence_of_isIso _)
    have e : (sliceFunctor p x).obj ⦋(x p).len⦌ = x := funext fun j => by
      rw [hy]
      split_ifs with hj
      · rw [hj]
      · rfl
    have := hZ (x p).len
    change IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit (X.obj (op ((sliceFunctor p x).obj _)))) at this
    rwa [e] at this

/-- The k-fold Segal monoids in complete n-fold Segal spaces are the k-hybrid (k+n)-fold Segal
spaces that are connected in their first `k` directions. -/
theorem isKTuplyMonoidal_iff_isHybrid {X : NUpleSimplicialSpace.{u} (k + n)} :
    Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X ↔
      IsHybrid (0 + k) X ∧ ∀ j : ℕ, j + 1 = k → IsJConnected j X := by
  rw [isKTuplyMonoidal_iff_isIteratedMonoid]
  refine ⟨isHybrid_and_isJConnected_of_isIteratedMonoid, fun ⟨h, hc⟩ => ⟨fun a =>
    isCompleteNFoldSegal_prependIndexFunctor_comp (fun j x => h.1.1 _ x) (fun j x => h.1.2 _ x)
      h.2.1 (fun j => h.2.2.1 _ ?_) a, isWeakEquivalence_toUnit_of_isNFoldSegal h.1 hc,
    fun i x => h.1.1 _ x⟩⟩
  simp

/-- **The k-fold Segal monoids in complete n-fold Segal spaces are the k-monoidal complete n-fold
Segal spaces in delooped form**, up to levelwise weak equivalences of diagrams of Kan complexes. -/
theorem isKTuplyMonoidal_iff_exists_isKMonoidal {X : NUpleSimplicialSpace.{u} (k + n)} :
    Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X ↔
      (∀ K, SSet.KanComplex (X.obj K)) ∧ ∃ (Y : NUpleSimplicialSpace.{u} (k + n)) (φ : X ⟶ Y),
        (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal k 0 Y := by
  rw [isKTuplyMonoidal_iff_isHybrid]
  refine ⟨fun ⟨h, hc⟩ => ⟨fun K => h.2.1 K.unop, exists_isKMonoidal_of_isHybrid h hc⟩,
    fun ⟨kX, Y, φ, hφ, hY⟩ => ⟨?_, fun j hj => ?_⟩⟩
  · exact (isHybrid_iff_of_levelwise φ kX (fun K => hY.1.2.1 K.unop) hφ).2 hY.1
  · exact (isJConnected_iff_of_levelwise φ hφ).2 (hY.2 j hj)

/-- The k-tuply monoidal spaces in the older sense are, up to levelwise weak equivalences of
diagrams of Kan complexes, the deloopings of the official k-tuply monoidal structures. -/
theorem isKTuplyMonoidal_iff_exists_kTuplyMonoidalStructure
    {X : NUpleSimplicialSpace.{u} (k + n)} :
    Canon.MultiSimplicialSpace.IsKTuplyMonoidal (k := k) (n := n) X ↔
      (∀ K, SSet.KanComplex (X.obj K)) ∧ ∃ (D : NUpleSimplicialSpace.{u} n)
        (S : KTuplyMonoidalStructure k D) (φ : X ⟶ S.delooping),
          ∀ K, IsWeakEquivalence (φ.app K) := by
  rw [isKTuplyMonoidal_iff_exists_isKMonoidal]
  exact and_congr_right fun _ => ⟨fun ⟨Y, φ, hφ, hY⟩ => ⟨_, ⟨Y, hY, Iso.refl _⟩, φ, hφ⟩,
    fun ⟨_, S, φ, hφ⟩ => ⟨S.delooping, φ, hφ, S.isKMonoidal⟩⟩

end Published2.Links.HigherCat
