/-
The relations of mixed chords from the words of their discs and the numbers of strips.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.PureCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedRelations

/-!
# The relations of mixed chords from the numbers of strips

The differentials of the chords between a thin knot and the origin are combinations of known terms.
If the strips to the chords at the narrow slices have units as their numbers, then they are the
relations of the triple of a thin knot and a point of its axis.

## Main results

* `KnotContact.Thin.exists_hasMixedRelations`: the relations from the terms and the units.
* `KnotContact.Thin.AxisKnot.eventually_hasMixedRelations`: the relations of official data.
-/

open Filter Multiplicative Set Topology

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n m M q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type}

/-- A combination with units at two terms that are seen at different places. -/
private theorem exists_units {A B ι : Type} [Fintype ι] {t : Bool → B →₀ ChordAlgebra A}
    {r : ι → B →₀ ChordAlgebra A} {o : Bool → B} {x : B →₀ ChordAlgebra A}
    (ht : ∀ v v', (forgetClasses (t v (o v'))).coeff 1 = if v = v' then 1 else 0)
    (hr : ∀ j v, r j (o v) = 0) (hx : x ∈ Submodule.span ℤ (range (Sum.elim t r)))
    (h : ∀ v, IsUnit ((forgetClasses (x (o v))).coeff 1)) :
    ∃ (k : Bool → ℤˣ) (ν : ι → ℤ), x = ∑ v, (k v : ℤ) • t v + ∑ j, ν j • r j := by
  obtain ⟨k, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have h1 (v : Bool) : IsUnit (k (.inl v)) := by
    have h2 := h v
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finsupp.add_apply,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, hr, smul_zero, Finset.sum_const_zero, add_zero,
      map_sum, map_zsmul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, ht] at h2
    simpa using h2
  choose u hu using h1
  exact ⟨u, fun j => k (.inr j), by simp [Fintype.sum_sum_type, hu]⟩

variable {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂} {C : AxisChoice n m} {β : Blocks n}
  {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}

private theorem placeAt_inj {s : ZMod (2 * m)} {i i' : Fin n} {v v' : Bool} :
    β.placeAt q s i v = β.placeAt q s i' v' ↔ i = i' ∧ v = v' := by
  have : Nontrivial (ZMod (2 * m)) := ZMod.nontrivial_iff.2 (by omega)
  cases v <;> cases v' <;> simp [Blocks.placeAt]

private theorem coeff_classElement {A : Type} (γ : Multiplicative (ℤ × ℤ)) :
    (forgetClasses (classElement γ : ChordAlgebra A)).coeff 1 = 1 := by
  simp [forgetClasses, classElement, wordElement]

/-- **The relations of the mixed chords** from the words of their discs, if the strips to the chords
at the narrow slices have units as their numbers. -/
theorem exists_hasMixedRelations
    (hto : ∀ s i, ((∀ f, β.letter q s = some f → i ≠ outer f) →
        T.toKnot (N.toWide (s, i)) ∈ Submodule.span ℤ (range (N.toAt C β q s i))) ∧
      ∀ f, β.letter q s = some f → i = outer f →
        T.toKnot (N.toWide (s, i)) ∈ Submodule.span ℤ (range (N.toOuter C β q s f)))
    (hfrom : ∀ s i, ((∀ f, β.letter q s = some f → i ≠ outer f) →
        T.fromKnot (N.fromWide (s, i)) ∈ Submodule.span ℤ (range (N.fromAt C β q s i))) ∧
      ∀ f, β.letter q s = some f → i = outer f →
        T.fromKnot (N.fromWide (s, i)) ∈ Submodule.span ℤ (range (N.fromOuter C β q s f)))
    (hunit : ∀ s i v, IsUnit ((forgetClasses
        (T.toKnot (N.toWide (s, i)) (N.toNarrow (β.placeAt q s i v)))).coeff 1) ∧
      IsUnit ((forgetClasses
        (T.fromKnot (N.fromWide (s, i)) (N.fromNarrow (β.placeAt q s i v)))).coeff 1)) :
    ∃ σ, HasMixedRelations N { C with sign := σ } β q T := by
  classical
  have h1 s i v v' : (forgetClasses (N.toAt C β q s i v
      (N.toNarrow (β.placeAt q s i v')))).coeff 1 = if v = v' then 1 else 0 := by
    rw [AxisNames.toAt_eq, Finsupp.single_apply]
    simp only [N.toNarrow.apply_eq_iff_eq, placeAt_inj, true_and]
    split_ifs <;> simp [coeff_classElement]
  have h2 s i v v' : (forgetClasses (N.fromAt C β q s i v
      (N.fromNarrow (β.placeAt q s i v')))).coeff 1 = if v = v' then 1 else 0 := by
    rw [AxisNames.fromAt_eq, Finsupp.single_apply]
    simp only [N.fromNarrow.apply_eq_iff_eq, placeAt_inj, true_and]
    split_ifs <;> simp [coeff_classElement]
  have h3 {B : Type} (k : Bool → ℤˣ) (t : Bool → B →₀ ChordAlgebra A₀) : ∑ v, (k v : ℤ) • t v =
      (k false : ℤ) • (t false - ((-(k false * k true) : ℤˣ) : ℤ) • t true) := by
    rw [Fintype.sum_bool, smul_sub, smul_smul, ← Units.val_mul, mul_neg, ← mul_assoc,
      Int.units_mul_self, one_mul, Units.val_neg, neg_smul, sub_neg_eq_add, add_comm]
  have h4 s i : ∃ u : ℤˣ,
      let y := N.toAt C β q s i false - (u : ℤ) • N.toAt C β q s i true
      ((∀ f, β.letter q s = some f → i ≠ outer f) →
        ∃ x : ℤˣ, T.toKnot (N.toWide (s, i)) = (x : ℤ) • y) ∧
      ∀ f, β.letter q s = some f → i = outer f → ∃ (x : ℤˣ) (ν : Bool → Bool → ℤ),
        T.toKnot (N.toWide (s, i)) = (x : ℤ) • y +
          ∑ b, ∑ c, ν b c • (N.shortAt C β q s (outward f) b * C.turnAt β q s (outward f) b) •
            N.toAt C β q s (inner f) c := by
    by_cases h : ∃ f, β.letter q s = some f ∧ i = outer f
    · obtain ⟨f, hf, rfl⟩ := h
      obtain ⟨k, ν, hk⟩ := exists_units (o := fun v => N.toNarrow (β.placeAt q s (outer f) v))
        (h1 s _) (fun j v => by
          rw [Finsupp.smul_apply, AxisNames.toAt_eq, Finsupp.single_apply, if_neg, smul_zero]
          simp [placeAt_inj, (outer_ne_inner f).symm]) ((hto s _).2 f hf rfl)
        fun v => (hunit s _ v).1
      refine ⟨_, fun h => (h f hf rfl).elim, fun g hg _ =>
        ⟨k false, fun b c => ν (b, c), hk.trans (congrArg₂ _ (h3 k _) ?_)⟩⟩
      obtain rfl : f = g := Option.some.inj (hf.symm.trans hg)
      exact Fintype.sum_prod_type _
    · push Not at h
      obtain ⟨k, ν, hk⟩ := exists_units (o := fun v => N.toNarrow (β.placeAt q s i v)) (ι := Empty)
        (r := Empty.elim) (h1 s _) (fun j => j.elim)
        (Submodule.span_mono (Sum.elim_range .. ▸ subset_union_left) ((hto s i).1 h))
        fun v => (hunit s _ v).1
      exact ⟨_, fun _ => ⟨k false, (hk.trans (by simp)).trans (h3 k _)⟩,
        fun f hf hi => (h f hf hi).elim⟩
  choose σ hσ using h4
  refine ⟨σ, fun s i h => (hσ s i).1 h, fun s f hf => (hσ s _).2 f hf rfl, fun s i h => ?_,
    fun s f hf => ?_⟩
  · obtain ⟨k, ν, hk⟩ := exists_units (o := fun v => N.fromNarrow (β.placeAt q s i v)) (ι := Empty)
      (r := Empty.elim) (h2 s _) (fun j => j.elim)
      (Submodule.span_mono (Sum.elim_range .. ▸ subset_union_left) ((hfrom s i).1 h))
      fun v => (hunit s _ v).2
    exact ⟨k, hk.trans (by simp; rfl)⟩
  · obtain ⟨k, ν, hk⟩ := exists_units (o := fun v => N.fromNarrow (β.placeAt q s (outer f) v))
      (h2 s _) (fun j v => by
        rw [Finsupp.smul_apply, AxisNames.fromAt_eq, Finsupp.single_apply, if_neg, smul_zero]
        simp [placeAt_inj, (outer_ne_inner f).symm]) ((hfrom s _).2 f hf rfl)
      fun v => (hunit s _ v).2
    exact ⟨k, fun b c => ν (b, c), hk.trans (congrArg _ (Fintype.sum_prod_type _))⟩

/-- **The relations of the chords between a thin knot and the origin**, if the strips to the chords
at the narrow slices have units as their numbers. -/
theorem AxisKnot.eventually_hasMixedRelations (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.IsClosed M → ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε),
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
      ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts),
      let T := LinkChoices.tripleValues hD
      (∀ s i v, IsUnit ((forgetClasses
          (T.toKnot (hA.names.toWide (s, i)) (hA.names.toNarrow (β.placeAt q s i v)))).coeff 1) ∧
        IsUnit ((forgetClasses
          (T.fromKnot (hA.names.fromWide (s, i)) (hA.names.fromNarrow (β.placeAt q s i v)))).coeff
            1)) →
      ∃ σ, HasMixedRelations hA.names (A.choice β σ) β q T := by
  filter_upwards [eventually_toKnot_mem n hM hδ b c, eventually_fromKnot_mem n hM hδ b c]
    with q hto hfrom
  filter_upwards [hto, hfrom] with ε hto hfrom β hβ A hA hnd hR J hJ hreg
  filter_upwards [hto β hβ A hA hnd hR J hJ hreg, hfrom β hβ A hA hnd hR J hJ hreg]
    with j hto hfrom C hD T hunit
  exact exists_hasMixedRelations (C := A.choice β 1) (hto C hD 1) (hfrom C hD 1) hunit

end KnotContact.Thin

end
