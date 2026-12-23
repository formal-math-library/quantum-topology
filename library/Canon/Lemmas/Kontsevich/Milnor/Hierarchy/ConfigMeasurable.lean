/-
Measurability and boundedness of the class of a configuration of chords and marks on a string
picture, as a function of the heights.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Config
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# The class of a configuration as a function of the heights

The class of the diagram of a configuration of chords and marks on a string picture
(`Kontsevich.Milnor.StringPicture.cfgClass`) is defined by listing the feet of each strand in
the order of their places.  It therefore depends on the heights of the chords and of the marks
only through the comparisons of the places of the feet, of which there are finitely many
patterns, and each comparison holds on a measurable set of heights.  Hence the value of a linear
functional on the class is a measurable and bounded function of the heights, and its product
with an integrable function is integrable.

## Main results

* `Kontsevich.Milnor.keyedClass_congr_of_le_iff`: the class of a located family of chords
  depends only on the comparisons of the keys.
* `Kontsevich.Milnor.StringPicture.measurable_apply_cfgClass`: measurability in the heights of
  the chords and of the marks.
* `Kontsevich.Milnor.StringPicture.exists_norm_apply_cfgClass_le`: a bound uniform in the word,
  the heights and the marks.
* `Kontsevich.Milnor.StringPicture.integrableOn_wordIntegrand_mul_apply_cfgClass`: the
  integrand of the Kontsevich integral with marks is integrable when the integrand of the word
  is.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

section Keyed

variable {ι S K K' : Type} [Fintype ι] [DecidableEq ι] [DecidableEq S] [LinearOrder K]
  [LinearOrder K'] {k : Type*} [CommRing k]

/-- The class of the diagram of a located family of chords depends only on the comparisons of
the keys of the feet. -/
theorem keyedClass_congr_of_le_iff (κ : S → SiteKind) (site : ι × Bool → S)
    {key : ι × Bool → K} {key' : ι × Bool → K'}
    (h : ∀ a b, key a ≤ key b ↔ key' a ≤ key' b) :
    keyedClass k κ site key = keyedClass k κ site key' := by
  have h' : (fun a b => decide (key a ≤ key b)) = fun a b => decide (key' a ≤ key' b) := by
    funext a b
    exact decide_eq_decide.2 (h a b)
  unfold keyedClass keyedLegs sortBy
  rw [h']

end Keyed

/-- A function that is constant on the fibres of a measurable map to a countable space with
measurable points is measurable. -/
theorem measurable_of_factorsThrough {X P Y : Type*} [MeasurableSpace X] [MeasurableSpace P]
    [Countable P] [MeasurableSingletonClass P] [MeasurableSpace Y] [Zero Y] {f : X → Y}
    {pat : X → P} (hpat : Measurable pat) (h : ∀ x y, pat x = pat y → f x = f y) :
    Measurable f := by
  have hf : f = Function.extend pat f 0 ∘ pat :=
    funext fun x => (Function.FactorsThrough.extend_apply (fun x y hxy => h x y hxy) 0 x).symm
  rw [hf]
  exact (measurable_of_countable _).comp hpat

/-- The pairs of triples, ordered lexicographically, whose middle entries are measurable
functions of a parameter, are in order on a measurable set of parameters. -/
theorem measurableSet_lex_le {X : Type*} [MeasurableSpace X] {x y : X → ℝ} (hx : Measurable x)
    (hy : Measurable y) (c c' r r' : ℕ) :
    MeasurableSet
      {p : X | (toLex (c, toLex (x p, r)) : ℕ ×ₗ ℝ ×ₗ ℕ) ≤ toLex (c', toLex (y p, r'))} := by
  have h : {p : X | (toLex (c, toLex (x p, r)) : ℕ ×ₗ ℝ ×ₗ ℕ) ≤ toLex (c', toLex (y p, r'))} =
      {p : X | c < c' ∨ (c = c' ∧ (x p < y p ∨ (x p = y p ∧ r ≤ r')))} := by
    ext p
    simp only [mem_ofPred_eq, Prod.Lex.toLex_le_toLex]
  rw [h]
  by_cases h1 : c < c'
  · simp [h1]
  by_cases h2 : c = c'
  · subst h2
    by_cases h3 : r ≤ r'
    · have h4 : {p : X | c < c ∨ (c = c ∧ (x p < y p ∨ (x p = y p ∧ r ≤ r')))} =
          {p | x p < y p} ∪ {p | x p = y p} := by
        ext p
        simp [h3]
      rw [h4]
      exact (measurableSet_lt hx hy).union (measurableSet_eq_fun hx hy)
    · have h4 : {p : X | c < c ∨ (c = c ∧ (x p < y p ∨ (x p = y p ∧ r ≤ r')))} =
          {p | x p < y p} := by
        ext p
        simp [h3]
      rw [h4]
      exact measurableSet_lt hx hy
  · simp [h1, h2]

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m)

/-- The key of each foot of a configuration is a triple whose middle entry is a measurable
function of the heights of the chords and of the marks, the other two entries being
constant. -/
theorem exists_cfgKey_eq (w : Fin d → Fin N.c × Fin N.c) (edge : Fin n → Fin N.c)
    (a : (Fin d ⊕ Fin n) × Bool) :
    ∃ (c r : ℕ) (x : (Fin d → ℝ) × (Fin n → ℝ) → ℝ), Measurable x ∧
      ∀ p, N.cfgKey w p.1 (fun i => (edge i, p.2 i)) a = toLex (c, toLex (x p, r)) := by
  have hd : ∀ j : Fin d, Measurable fun p : (Fin d → ℝ) × (Fin n → ℝ) => p.1 j := fun j =>
    (measurable_pi_apply j).comp measurable_fst
  have hn : ∀ i : Fin n, Measurable fun p : (Fin d → ℝ) × (Fin n → ℝ) => p.2 i := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  obtain ⟨j | i, b⟩ := a
  · refine ⟨(N.footEdge w (j, b) : ℕ), 0,
      fun p => if N.up (N.footEdge w (j, b)) then p.1 j else -p.1 j, ?_, fun p => rfl⟩
    split_ifs
    · exact hd j
    · exact (hd j).neg
  · cases b
    · refine ⟨(edge i : ℕ), (i : ℕ) + 1,
        fun p => if N.up (edge i) then p.2 i else -p.2 i, ?_, fun p => rfl⟩
      split_ifs
      · exact hn i
      · exact (hn i).neg
    · exact ⟨2 * (i : ℕ) + 1, 0, fun _ => 0, measurable_const, fun p => rfl⟩

/-- The sites of the feet of a configuration do not depend on the heights of the marks. -/
theorem cfgSite_eq (w : Fin d → Fin N.c × Fin N.c) {μ μ' : Fin n → Fin N.c × ℝ}
    (h : ∀ i, (μ i).1 = (μ' i).1) : N.cfgSite w μ = N.cfgSite w μ' := by
  funext a
  obtain ⟨j | i, b⟩ := a
  · rfl
  · cases b
    · exact congrArg (fun e => Sum.inl (N.strand e)) (h i)
    · rfl

/-- The value of a linear functional on the class of a configuration is a measurable function
of the heights of the chords and of the marks. -/
theorem measurable_apply_cfgClass (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (w : Fin d → Fin N.c × Fin N.c) (edge : Fin n → Fin N.c) :
    Measurable fun p : (Fin d → ℝ) × (Fin n → ℝ) =>
      ℓ (N.cfgClass w p.1 fun i => (edge i, p.2 i)) := by
  classical
  refine measurable_of_factorsThrough
    (pat := fun (p : (Fin d → ℝ) × (Fin n → ℝ)) (a b : (Fin d ⊕ Fin n) × Bool) =>
      decide (N.cfgKey w p.1 (fun i => (edge i, p.2 i)) a ≤
        N.cfgKey w p.1 (fun i => (edge i, p.2 i)) b)) ?_ fun p p' hpp' => ?_
  · refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => measurable_to_bool ?_
    obtain ⟨c, r, x, hx, hxa⟩ := N.exists_cfgKey_eq w edge a
    obtain ⟨c', r', y, hy, hyb⟩ := N.exists_cfgKey_eq w edge b
    have hset : (fun p : (Fin d → ℝ) × (Fin n → ℝ) =>
        decide (N.cfgKey w p.1 (fun i => (edge i, p.2 i)) a ≤
          N.cfgKey w p.1 (fun i => (edge i, p.2 i)) b)) ⁻¹' {true} =
        {p | (toLex (c, toLex (x p, r)) : ℕ ×ₗ ℝ ×ₗ ℕ) ≤ toLex (c', toLex (y p, r'))} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, decide_eq_true_eq, hxa p, hyb p]
    rw [hset]
    exact measurableSet_lex_le hx hy c c' r r'
  · have hs : N.cfgSite w (fun i => (edge i, p.2 i)) = N.cfgSite w fun i => (edge i, p'.2 i) :=
      N.cfgSite_eq w fun _ => rfl
    unfold cfgClass
    rw [hs]
    exact congrArg ℓ (keyedClass_congr_of_le_iff _ _ fun a b =>
      decide_eq_decide.1 (congrFun (congrFun hpp' a) b))

/-- The value of a linear functional on the class of a configuration with given marks is a
measurable function of the heights of the chords. -/
theorem measurable_apply_cfgClass_left (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (w : Fin d → Fin N.c × Fin N.c) (μ : Fin n → Fin N.c × ℝ) :
    Measurable fun τ : Fin d → ℝ => ℓ (N.cfgClass w τ μ) := by
  have h := (N.measurable_apply_cfgClass ℓ w fun i => (μ i).1).comp
    (measurable_id.prodMk (measurable_const (a := fun i => (μ i).2)))
  simpa [Function.comp_def] using h

/-- The values of a linear functional on the classes of the configurations of `d` chords and
`n` marks are bounded: there are finitely many such classes. -/
theorem exists_norm_apply_cfgClass_le (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (d n : ℕ) :
    ∃ C : ℝ, ∀ (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ) (μ : Fin n → Fin N.c × ℝ),
      ‖ℓ (N.cfgClass w τ μ)‖ ≤ C := by
  classical
  let X := (Fin d → Fin N.c × Fin N.c) × (Fin d → ℝ) × (Fin n → Fin N.c × ℝ)
  let f : X → ℂ := fun x => ℓ (N.cfgClass x.1 x.2.1 x.2.2)
  let pat : X → ((Fin d ⊕ Fin n) × Bool → Fin m ⊕ Unit) ×
      ((Fin d ⊕ Fin n) × Bool → (Fin d ⊕ Fin n) × Bool → Bool) := fun x =>
    (N.cfgSite x.1 x.2.2,
      fun a b => decide (N.cfgKey x.1 x.2.1 x.2.2 a ≤ N.cfgKey x.1 x.2.1 x.2.2 b))
  have hfac : f.FactorsThrough pat := by
    intro x y hxy
    have h1 : N.cfgSite x.1 x.2.2 = N.cfgSite y.1 y.2.2 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    change ℓ (keyedClass ℂ (starKinds m) (N.cfgSite x.1 x.2.2) (N.cfgKey x.1 x.2.1 x.2.2)) =
      ℓ (keyedClass ℂ (starKinds m) (N.cfgSite y.1 y.2.2) (N.cfgKey y.1 y.2.1 y.2.2))
    rw [h1]
    exact congrArg ℓ (keyedClass_congr_of_le_iff _ _ fun a b =>
      decide_eq_decide.1 (congrFun (congrFun h2 a) b))
  obtain ⟨C, hC⟩ := (Set.finite_range fun c => ‖Function.extend pat f 0 c‖).bddAbove
  refine ⟨C, fun w τ μ => ?_⟩
  have h : ℓ (N.cfgClass w τ μ) = Function.extend pat f 0 (pat (w, τ, μ)) :=
    (hfac.extend_apply 0 (w, τ, μ)).symm
  rw [h]
  exact hC (mem_range_self (pat (w, τ, μ)))

/-- If the integrand of a word is integrable over the decreasing heights, so is its product with
the value of a linear functional on the class of the configuration of the word, the heights and
given marks. -/
theorem integrableOn_wordIntegrand_mul_apply_cfgClass (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    {w : Fin d → Fin N.c × Fin N.c}
    (hint : IntegrableOn (N.wordIntegrand w) {τ : Fin d → ℝ | StrictAnti τ})
    (μ : Fin n → Fin N.c × ℝ) :
    IntegrableOn (fun τ => N.wordIntegrand w τ * ℓ (N.cfgClass w τ μ))
      {τ : Fin d → ℝ | StrictAnti τ} := by
  obtain ⟨C, hC⟩ := N.exists_norm_apply_cfgClass_le ℓ d n
  exact Integrable.mul_bdd hint (N.measurable_apply_cfgClass_left ℓ w μ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => hC w τ μ)

end StringPicture

end Milnor

end Kontsevich

end
