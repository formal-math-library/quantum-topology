import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Schemes that are put together from locally closed pieces

If a scheme is the disjoint union of finitely many reduced locally closed pieces, and the pieces can
be numbered such that the first `n` of them form an open subset for every `n`, then it is filtered
by reduced closed subschemes, and each of them is the union of the next one and an open piece.

## Main definitions

* `IsPaving`: decompositions into locally closed pieces that can be numbered in this way.

## Main results

* `exists_enumeration`: a criterion for the existence of the numbering.
* `IsPaving.exists_of_mono`: the inverse image of a union of pieces under a monomorphism.
* `IsPaving.exists_closed_filtration`: the filtration.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Scheme IdealSheafData

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X Y : Scheme.{u}}

instance (Z : Closeds X) : IsReduced (vanishingIdeal Z).subscheme :=
  isReduced_subscheme_vanishingIdeal Z

/-- A morphism from a reduced scheme into a closed subset is a morphism into the reduced
subscheme. -/
theorem exists_lift_vanishingIdeal [IsReduced X] (f : X ⟶ Y) (Z : Closeds Y) (h : ∀ x, f x ∈ Z) :
    ∃ g : X ⟶ (vanishingIdeal Z).subscheme, g ≫ (vanishingIdeal Z).subschemeι = f := by
  refine ⟨IsClosedImmersion.lift _ f ?_, IsClosedImmersion.lift_fac _ _ _⟩
  rw [ker_subschemeι]
  refine le_ofIdeals_iff.2 fun U s hs => ?_
  rw [RingHom.mem_ker, ← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
  refine Opens.ext (Set.eq_empty_of_forall_notMem fun x hx => ?_)
  have hU : f x ∈ U.1 := Y.basicOpen_le s hx
  have hp := U.2.fromSpec_primeIdealOf ⟨f x, hU⟩
  have h₁ : U.2.fromSpec (U.2.primeIdealOf ⟨f x, hU⟩) ∈ (Z : Set Y) := by
    rw [hp]
    exact h x
  have h₂ : U.2.primeIdealOf ⟨f x, hU⟩ ∈ U.2.fromSpec ⁻¹ᵁ Y.basicOpen s := by
    change U.2.fromSpec (U.2.primeIdealOf ⟨f x, hU⟩) ∈ Y.basicOpen s
    rw [hp]
    exact hx
  rw [U.2.fromSpec_preimage_basicOpen] at h₂
  exact h₂ ((PrimeSpectrum.mem_vanishingIdeal _ _).1 hs _ h₁)

/-- An immersion with open range into a reduced scheme is an open immersion. -/
theorem isOpenImmersion_of_isImmersion [IsReduced Y] (f : X ⟶ Y) [IsImmersion f]
    (h : IsOpen (Set.range f)) : IsOpenImmersion f := by
  let U : Y.Opens := ⟨Set.range f, h⟩
  have hU : Set.range f ⊆ Set.range U.ι := by simp [U]
  let g := IsOpenImmersion.lift U.ι f hU
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f hU
  have : IsImmersion (g ≫ U.ι) := hg ▸ inferInstance
  have : IsImmersion g := .of_comp g U.ι
  have hsurj : Function.Surjective g := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, Subtype.ext (congrArg (fun f : X ⟶ Y => f x) hg)⟩
  have : Surjective g := ⟨hsurj⟩
  have : IsClosedImmersion g := .of_isPreimmersion g (by simp [hsurj.range_eq])
  have := isIso_of_isClosedImmersion_of_surjective g
  rw [← hg]
  infer_instance

/-- Let `Z` be the union of the parts `R i`, and let each of them lie in an open subset `U i` that
meets, besides `R i`, only parts of smaller height. Then the parts are disjoint, and they can be
numbered such that the first `n` of them form an open subset, for every `n`. -/
theorem exists_enumeration {Z ι α : Type*} [TopologicalSpace Z] [Finite ι] [LinearOrder α]
    {R U : ι → Set Z} {h : ι → α} (hU : ∀ i, IsOpen (U i)) (hRU : ∀ i, R i ⊆ U i)
    (hR : ∀ z, ∃ i, z ∈ R i) (hh : ∀ i j z, z ∈ R i → z ∈ U j → h i < h j ∨ i = j) :
    (∀ i j z, z ∈ R i → z ∈ R j → i = j) ∧ ∃ (r : ℕ) (e : Fin r ≃ ι), ∀ n : ℕ,
      IsOpen {z | ∃ i : Fin r, i < n ∧ z ∈ R (e i)} := by
  refine ⟨fun i j z hi hj => ?_, ?_⟩
  · exact (hh i j z hi (hRU j hj)).elim (fun h₁ => (hh j i z hj (hRU i hi)).elim
      (fun h₂ => absurd h₁ h₂.asymm) Eq.symm) id
  · let e₀ : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
    let e : Fin (Nat.card ι) ≃ ι := (Tuple.sort (h ∘ e₀)).trans e₀
    have he : Monotone (h ∘ e) := Tuple.monotone_sort (h ∘ e₀)
    refine ⟨_, e, fun n => ?_⟩
    have : {z | ∃ i : Fin (Nat.card ι), i < n ∧ z ∈ R (e i)} =
        ⋃ i : {i : Fin (Nat.card ι) // i < n}, U (e i) := by
      ext z
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi, hz⟩
        exact ⟨⟨i, hi⟩, hRU _ hz⟩
      · rintro ⟨⟨i, hi⟩, hz⟩
        obtain ⟨j, hj⟩ := hR z
        obtain ⟨j, rfl⟩ := e.surjective j
        refine ⟨j, ?_, hj⟩
        obtain hlt | heq := hh _ _ z hj hz
        · exact (Fin.lt_def.1 (he.reflect_lt hlt)).trans hi
        · rwa [e.injective heq]
    rw [this]
    exact isOpen_iUnion fun i => hU _

/-- The morphisms `ψ i` are immersions onto the parts of a decomposition of `Z`, and the parts can
be numbered such that the first `n` of them form an open subset, for every `n`. -/
structure IsPaving {Z : Scheme.{u}} {ι : Type*} {C : ι → Scheme.{u}} (ψ : ∀ i, C i ⟶ Z) : Prop where
  isImmersion i : IsImmersion (ψ i)
  exists_mem z : ∃ i, z ∈ Set.range (ψ i)
  eq_of_mem i j z : z ∈ Set.range (ψ i) → z ∈ Set.range (ψ j) → i = j
  exists_isOpen : ∃ (r : ℕ) (c : Fin r ≃ ι), ∀ n : ℕ,
    IsOpen {z | ∃ i : Fin r, i < n ∧ z ∈ Set.range (ψ (c i))}

namespace IsPaving

variable {Z Z' : Scheme.{u}} {ι : Type*} {C : ι → Scheme.{u}} {ψ : ∀ i, C i ⟶ Z}

/-- The source of a monomorphism to `Z` that contains some of the pieces of a paving and does not
meet the others is paved by the former. -/
theorem exists_of_mono (h : IsPaving ψ) (j : Z' ⟶ Z) [Mono j] {S : ι → Prop}
    (hS : ∀ i, S i → ∃ g, g ≫ j = ψ i) (hS' : ∀ i z, j z ∈ Set.range (ψ i) → S i) :
    ∃ ψ' : ∀ i : {i // S i}, C i ⟶ Z', (∀ i, ψ' i ≫ j = ψ i) ∧ IsPaving ψ' := by
  choose ψ' hψ' using fun i : {i // S i} => hS i i.2
  have hmem (i : {i // S i}) (z : Z') : z ∈ Set.range (ψ' i) ↔ j z ∈ Set.range (ψ i) := by
    have hcomp (y) : j (ψ' i y) = ψ i y := congrArg (fun f : C i ⟶ Z => f y) (hψ' i)
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (hcomp y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, j.injective ((hcomp y).trans hy)⟩
  have himm (i : {i // S i}) : IsImmersion (ψ' i) := by
    have := h.isImmersion i
    have : IsImmersion (ψ' i ≫ j) := hψ' i ▸ this
    exact .of_comp (ψ' i) j
  have hcover (z : Z') : ∃ i, z ∈ Set.range (ψ' i) := by
    obtain ⟨i, hi⟩ := h.exists_mem (j z)
    exact ⟨⟨i, hS' i z hi⟩, (hmem _ z).2 hi⟩
  obtain ⟨r, c, hc⟩ := h.exists_isOpen
  have : Finite ι := .of_equiv _ c
  obtain ⟨h₁, h₂⟩ := exists_enumeration (R := fun i => Set.range (ψ' i))
    (U := fun i => j ⁻¹' {z | ∃ l : Fin r, (l : ℕ) < c.symm i + 1 ∧ z ∈ Set.range (ψ (c l))})
    (h := fun i => c.symm i) (fun i => (hc _).preimage j.continuous)
    (fun i z hz => ⟨c.symm i, Nat.lt_succ_self _, by rwa [c.apply_symm_apply, ← hmem]⟩) hcover
    fun i i' z hi ⟨l, hl, hz⟩ => by
      rw [h.eq_of_mem i _ _ ((hmem i z).1 hi) hz, c.symm_apply_apply]
      refine (Nat.lt_succ_iff_lt_or_eq.1 hl).imp Fin.lt_def.2 fun hl => Subtype.ext ?_
      rw [h.eq_of_mem i _ _ ((hmem i z).1 hi) hz, Fin.ext hl, c.apply_symm_apply]
  exact ⟨ψ', hψ', himm, hcover, h₁, h₂⟩

/-- A scheme with a paving by reduced pieces is filtered by reduced closed subschemes in which the
pieces are open. -/
theorem exists_closed_filtration [∀ i, IsReduced (C i)] (h : IsPaving ψ) :
    ∃ (r : ℕ) (c : Fin r ≃ ι) (T : ℕ → Scheme.{u}) (t : ∀ n, T n ⟶ Z) (s : ∀ n, T (n + 1) ⟶ T n)
      (j : ∀ i : Fin r, C (c i) ⟶ T i),
      (∀ n, IsClosedImmersion (t n) ∧ IsClosedImmersion (s n) ∧ s n ≫ t n = t (n + 1)) ∧
      Function.Surjective (t 0) ∧ IsEmpty (T r) ∧
      ∀ i, IsOpenImmersion (j i) ∧ j i ≫ t i = ψ (c i) ∧ Set.range (s i) = (Set.range (j i))ᶜ := by
  obtain ⟨r, c, hopen⟩ := h.exists_isOpen
  let W (n : ℕ) : Closeds Z := ⟨_, (hopen n).isClosed_compl⟩
  have hW (n : ℕ) (z : Z) : z ∈ W n ↔ ∀ i : Fin r, i < n → z ∉ Set.range (ψ (c i)) := by
    change ¬ (∃ i : Fin r, i < n ∧ z ∈ Set.range (ψ (c i))) ↔ _
    push Not
    rfl
  let t (n : ℕ) := (vanishingIdeal (W n)).subschemeι
  have ht (n : ℕ) (z : Z) : z ∈ Set.range (t n) ↔ z ∈ W n := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have hs (n : ℕ) : ∃ s : (vanishingIdeal (W (n + 1))).subscheme ⟶ (vanishingIdeal (W n)).subscheme,
      s ≫ t n = t (n + 1) := by
    refine exists_lift_vanishingIdeal _ _ fun x => (hW _ _).2 fun i hi => ?_
    exact (hW _ _).1 ((ht (n + 1) _).1 ⟨x, rfl⟩) i (hi.trans n.lt_succ_self)
  have hj (i : Fin r) : ∃ j : C (c i) ⟶ (vanishingIdeal (W i)).subscheme, j ≫ t i = ψ (c i) := by
    refine exists_lift_vanishingIdeal _ _ fun x => (hW _ _).2 fun l hl hx => ?_
    rw [c.injective (h.eq_of_mem _ _ _ hx ⟨x, rfl⟩)] at hl
    exact lt_irrefl _ hl
  choose s hs using hs
  choose j hj using hj
  have hcomp {X₁ X₂ X₃ : Scheme.{u}} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {h : X₁ ⟶ X₃} (w : f ≫ g = h)
      (x : X₁) : g (f x) = h x := congrArg (fun h : X₁ ⟶ X₃ => h x) w
  refine ⟨r, c, _, t, s, j, fun n => ⟨inferInstance, ?_, hs n⟩, fun z => ?_, ⟨fun x => ?_⟩,
    fun i => ?_⟩
  · have : IsClosedImmersion (s n ≫ t n) := hs n ▸ inferInstance
    exact .of_comp (s n) (t n)
  · exact (ht 0 z).2 ((hW 0 z).2 fun i hi => absurd hi (Nat.not_lt_zero _))
  · obtain ⟨i, hi⟩ := h.exists_mem (t r x)
    obtain ⟨i, rfl⟩ := c.surjective i
    exact (hW r _).1 ((ht r _).1 ⟨x, rfl⟩) i i.2 hi
  · have := h.isImmersion (c i)
    have : IsImmersion (j i ≫ t i) := hj i ▸ this
    have : IsImmersion (j i) := .of_comp (j i) (t i)
    have hinj : Function.Injective (t i) := (t i).isEmbedding.injective
    have hrange (x) : x ∈ Set.range (j i) ↔ t i x ∉ W (i + 1) := by
      constructor
      · rintro ⟨y, rfl⟩ hy
        exact (hW _ _).1 hy i i.1.lt_succ_self ⟨y, (hcomp (hj i) y).symm⟩
      · intro hx
        rw [hW] at hx
        push Not at hx
        obtain ⟨l, hl, hx⟩ := hx
        have hli : ¬ l < i := fun h => (hW _ _).1 ((ht i _).1 ⟨x, rfl⟩) l h hx
        obtain rfl : l = i := by omega
        obtain ⟨y, hy⟩ := hx
        exact ⟨y, hinj ((hcomp (hj l) y).trans hy)⟩
    refine ⟨isOpenImmersion_of_isImmersion (j i) ?_, hj i, ?_⟩
    · have : Set.range (j i) = t i ⁻¹' (W (i + 1) : Set Z)ᶜ := Set.ext hrange
      rw [this]
      exact (W (i + 1)).isClosed.isOpen_compl.preimage (t i).continuous
    · ext x
      rw [Set.mem_compl_iff, hrange, not_not, ← ht (i + 1)]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, (hcomp (hs i) y).symm⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, hinj ((hcomp (hs i) y).trans hy)⟩

end IsPaving

end ComparisonTheorems.GeometricCanonicalBasis
