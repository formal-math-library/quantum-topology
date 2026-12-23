/-
The holonomy of a slab as a function of its connection.
-/
import Canon.Lemmas.Kontsevich.Plat.SlabODE
import Canon.Lemmas.Kontsevich.Plat.Dilate
import Canon.Lemmas.StrandChord.PullComp

/-!
# The holonomy of a slab and its connection

The series of the iterated integrals of the words in functions `g q` depends only on the
connection `∑ g_q τ_q`: two systems of letters with the same connection have the same series, a
change of height multiplies the connection by the derivative, and cabling carries the series to
the series of the cabled letters.

* `Kontsevich.Plat.wordSeries_iterInt_comp`: a change of height, possibly reversing it.
* `Kontsevich.Plat.wordSeries_iterInt_congr`: equal connections.
* `Kontsevich.Plat.pull_wordSeries`: cabling of a series of words.
-/

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q Q' : Type*} [Fintype Q] [Fintype Q']

/-- **A change of height in a slab.**  If on an open interval `I` the connection of the functions
`g'` is `φ'` times the connection of the functions `g` at the height `φ`, the series of `g'`
between two heights of `I` is the series of `g` between their images. -/
theorem wordSeries_iterInt_comp (τ : Q → 𝒜 1) (τ' : Q' → 𝒜 1) {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {g : Q → ℝ → ℂ}
    (hg : ∀ q, ContinuousOn (g q) J) {g' : Q' → ℝ → ℂ} (hg' : ∀ q, ContinuousOn (g' q) I)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ I, HasDerivAt φ (φ' t) t) (hmaps : ∀ t ∈ I, φ t ∈ J)
    (hΩ : ∀ t ∈ I, ∑ q, g' q t • τ' q = (φ' t : ℂ) • ∑ q, g q (φ t) • τ q)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (wordSeries τ' fun l => iterInt g' l a b) =
      wordSeries τ fun l => iterInt g l (φ a) (φ b) := by
  set G : ℝ → GradedCompletion 𝒜 := fun t => wordSeries τ fun l => iterInt g l (φ t) (φ b)
    with hG
  have hone : G b = 1 := wordSeries_iterInt_self τ g (φ b)
  have key := wordSeries_iterInt_eq_of_ode τ' hI hIc hg' (G := G) (fun t ht d ℓ => by
    have h1 := HasDerivAt.scomp t
      (dHasDerivAt_wordSeries_iterInt τ hJ hJc hg (hmaps b hb) (hmaps t ht) d ℓ) (hφ t ht)
    refine h1.congr_deriv ?_
    have e : GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, g' q t • τ' q) =
        (φ' t : ℂ) • GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, g q (φ t) • τ q) := by
      rw [hΩ t ht, map_smul]
    rw [e, smul_mul_assoc, map_smul, map_smul, Complex.real_smul, smul_eq_mul]) ha hb
    (by rw [hone, GradedCompletion.component_one, if_pos rfl])
  rw [key, hone, Ring.inverse_one, mul_one]

/-- **Equal connections have equal series.** -/
theorem wordSeries_iterInt_congr (τ : Q → 𝒜 1) (τ' : Q' → 𝒜 1) {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) {g : Q → ℝ → ℂ} (hg : ∀ q, ContinuousOn (g q) I) {g' : Q' → ℝ → ℂ}
    (hg' : ∀ q, ContinuousOn (g' q) I)
    (hΩ : ∀ t ∈ I, ∑ q, g' q t • τ' q = ∑ q, g q t • τ q)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (wordSeries τ' fun l => iterInt g' l a b) = wordSeries τ fun l => iterInt g l a b :=
  wordSeries_iterInt_comp τ τ' hI hIc hI hIc hg hg' (φ := id) (φ' := fun _ => 1)
    (fun t _ => hasDerivAt_id t) (fun _ ht => ht)
    (fun t ht => by rw [Complex.ofReal_one, one_smul]; exact hΩ t ht) ha hb

/-- The series from one height to another is inverse to the series back. -/
theorem wordSeries_iterInt_swap (τ : Q → 𝒜 1) {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {g : Q → ℝ → ℂ} (hg : ∀ q, ContinuousOn (g q) I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (wordSeries τ fun l => iterInt g l b a) =
      Ring.inverse (wordSeries τ fun l => iterInt g l a b) := by
  have key := wordSeries_iterInt_eq_of_ode τ hI hIc hg
    (G := fun s => wordSeries τ fun l => iterInt g l s b)
    (fun t ht => dHasDerivAt_wordSeries_iterInt τ hI hIc hg hb ht) hb ha
    (by
      rw [component_wordSeries]
      simp [wordProd, iterInt_nil])
  rwa [wordSeries_iterInt_self, one_mul] at key

section Pull

open StrandChord

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- A letter, cabled. -/
def pullLetter (f : κ → Option ι) (τ : Q → ChordAlgebra.degreePart ℂ ι 1) (q : Q) :
    ChordAlgebra.degreePart ℂ κ 1 :=
  ⟨ChordAlgebra.pull ℂ f (τ q), ChordAlgebra.pull_mem_degreePart ℂ f 1 _ (τ q).2⟩

/-- **Cabling of a series of words.** -/
theorem pull_wordSeries (f : κ → Option ι) (τ : Q → ChordAlgebra.degreePart ℂ ι 1)
    (c : List Q → ℂ) :
    CompletedChordAlgebra.pull ℂ f (wordSeries τ c) = wordSeries (pullLetter f τ) c := by
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedChordAlgebra.component_pull, component_wordSeries, component_wordSeries, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, wordProd, wordProd, map_list_prod, List.map_map]
  rfl

end Pull

end Plat

end Kontsevich

end
