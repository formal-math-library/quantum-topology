/-
The trace quotient of a word is spanned and detected by generated maps.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylAppend
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylBraid
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylCountRules
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctor
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylMarkov
import Canon.Lemmas.LinkPoly.FoamEvaluation.WordReduction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Generated maps span and detect the trace quotient

For `1 ≤ N` the trace quotient of the bimodule of a word on `k` strands has the number of
colourings of the closed web as its dimension, it is spanned by the images of `1` under the
generated maps from the empty word, and a class is zero as soon as all generated maps into the
empty word send it to top coefficient zero.  The last two properties are proved for all larger
numbers of strands at once, so that a free strand needs no argument.

* `GlFoam.Vinyl.traceUnit`: the class of `1`.
* `GlFoam.Vinyl.HasVinylRank`, `GlFoam.Vinyl.IsSpannedDetected`: the properties.
* `GlFoam.Vinyl.hasVinylRank_bottSamelson`, `GlFoam.Vinyl.isSpannedDetected_bottSamelson`,
  `GlFoam.Vinyl.exists_generatedValue_eq`.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {N k : ℕ}

/-- Every element of the empty bimodule is invariant. -/
theorem mem_invariants_nil (m : bottSamelson k []) : m ∈ invariants (bottSamelson k []) :=
  mem_invariants.2 fun p => regular_left_smul p m

/-- The class of the polynomial `1` in the trace quotient of the empty word. -/
noncomputable def traceUnit (N k : ℕ) : traceQuotient N (bottSamelson k []) :=
  Submodule.Quotient.mk (unitElement k)

/-- The dimension of the trace quotient is the number of colourings. -/
def HasVinylRank (N k : ℕ) (w : List ℕ) : Prop :=
  Module.Finite ℚ (traceQuotient N (bottSamelson k w)) ∧
    Module.finrank ℚ (traceQuotient N (bottSamelson k w)) = vinylCount N k w

/-- The generated maps from the empty word span the trace quotient and those into it detect it. -/
structure IsSpannedDetected (N k : ℕ) (w : List ℕ) : Prop where
  span : Submodule.span ℚ {x : traceQuotient N (bottSamelson k w) |
    ∃ f, Generated k f ∧ traceMap N f (traceUnit N k) = x} = ⊤
  detect : ∀ z : invariants (bottSamelson k w),
    (∀ g : bottSamelson k w →ₗ[Sides k] bottSamelson k [], Generated k g →
      topCoefficient N k (g z.1) = 0) → z ∈ pairingKernel N (bottSamelson k w)

/-- The trace of a composite is the composite of the traces. -/
theorem traceMap_comp {M M' M'' : Bimodule k} (f : M →ₗ[Sides k] M') (g : M' →ₗ[Sides k] M'')
    (x : traceQuotient N M) : traceMap N (g.comp f) x = traceMap N g (traceMap N f x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Generated maps keep the span of the generated classes. -/
theorem traceMap_mem_span {v w : List ℕ}
    {h : bottSamelson k v →ₗ[Sides k] bottSamelson k w} (hh : Generated k h)
    {x : traceQuotient N (bottSamelson k v)}
    (hx : x ∈ Submodule.span ℚ {x : traceQuotient N (bottSamelson k v) |
      ∃ f, Generated k f ∧ traceMap N f (traceUnit N k) = x}) :
    traceMap N h x ∈ Submodule.span ℚ {x : traceQuotient N (bottSamelson k w) |
      ∃ f, Generated k f ∧ traceMap N f (traceUnit N k) = x} := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Submodule.subset_span ⟨h.comp f, hf.comp hh, traceMap_comp f h _⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul q x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ q hx

/-- The image of a spanned quotient under a generated map is spanned. -/
theorem IsSpannedDetected.traceMap_mem {v w : List ℕ} (hv : IsSpannedDetected N k v)
    {h : bottSamelson k v →ₗ[Sides k] bottSamelson k w} (hh : Generated k h)
    (x : traceQuotient N (bottSamelson k v)) :
    traceMap N h x ∈ Submodule.span ℚ {x : traceQuotient N (bottSamelson k w) |
      ∃ f, Generated k f ∧ traceMap N f (traceUnit N k) = x} :=
  traceMap_mem_span hh (hv.span ▸ Submodule.mem_top)

/-- An undetected class maps to zero in a detected quotient. -/
theorem IsSpannedDetected.traceMap_eq_zero {v w : List ℕ} (hv : IsSpannedDetected N k v)
    {h : bottSamelson k w →ₗ[Sides k] bottSamelson k v} (hh : Generated k h)
    {z : invariants (bottSamelson k w)}
    (hz : ∀ g : bottSamelson k w →ₗ[Sides k] bottSamelson k [], Generated k g →
      topCoefficient N k (g z.1) = 0) :
    traceMap N h (Submodule.Quotient.mk z) = 0 := by
  rw [traceMap_mk, Submodule.Quotient.mk_eq_zero]
  exact hv.detect _ fun g hg => hz (g.comp h) (hh.comp hg)

/-- A word receiving generated maps that are jointly surjective and sending generated maps that
are jointly injective on trace quotients inherits spanning and detection. -/
theorem IsSpannedDetected.of_pair {v₁ v₂ w : List ℕ} (h₁ : IsSpannedDetected N k v₁)
    (h₂ : IsSpannedDetected N k v₂)
    {f₁ : bottSamelson k v₁ →ₗ[Sides k] bottSamelson k w}
    {f₂ : bottSamelson k v₂ →ₗ[Sides k] bottSamelson k w}
    {g₁ : bottSamelson k w →ₗ[Sides k] bottSamelson k v₁}
    {g₂ : bottSamelson k w →ₗ[Sides k] bottSamelson k v₂}
    (hf₁ : Generated k f₁) (hf₂ : Generated k f₂) (hg₁ : Generated k g₁) (hg₂ : Generated k g₂)
    (hsurj : ∀ x, ∃ y₁ y₂, traceMap N f₁ y₁ + traceMap N f₂ y₂ = x)
    (hinj : ∀ x, traceMap N g₁ x = 0 → traceMap N g₂ x = 0 → x = 0) :
    IsSpannedDetected N k w where
  span := Submodule.eq_top_iff'.2 fun x => by
    obtain ⟨y₁, y₂, rfl⟩ := hsurj x
    exact add_mem (h₁.traceMap_mem hf₁ y₁) (h₂.traceMap_mem hf₂ y₂)
  detect z hz := (Submodule.Quotient.mk_eq_zero _).1 <|
    hinj _ (h₁.traceMap_eq_zero hg₁ hz) (h₂.traceMap_eq_zero hg₂ hz)

/-! ### The empty word -/

/-- The empty word is spanned and detected. -/
theorem isSpannedDetected_nil : IsSpannedDetected N k [] where
  span := Submodule.eq_top_iff'.2 fun x => by
    obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨p, rfl⟩ := nilPolynomial.symm.surjective m
    induction p using MvPolynomial.induction_on with
    | C q =>
      have e : nilPolynomial.symm (C q : MvPolynomial (Fin k) ℚ) = q • nilPolynomial.symm 1 := by
        rw [← map_rat_smul, smul_eq_C_mul, mul_one]
      rw [show Submodule.Quotient.mk (⟨_, hm⟩ : invariants (bottSamelson k [])) =
          q • traceUnit N k by
        rw [traceUnit, ← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext e)]
      refine Submodule.smul_mem _ q (Submodule.subset_span ⟨_, .id [], ?_⟩)
      exact traceMap_mk N _ _
    | add p q hp hq =>
      have := add_mem (hp (mem_invariants_nil _)) (hq (mem_invariants_nil _))
      rw [← Submodule.Quotient.mk_add] at this
      convert this using 2
      exact Subtype.ext (map_add _ p q)
    | mul_X p i hp =>
      have := traceMap_mem_span (Generated.variableMul [] (.inl i)) (hp (mem_invariants_nil _))
      rw [traceMap_mk] at this
      convert this using 2
      refine Subtype.ext (nilPolynomial.injective ?_)
      simp [fold, mul_comm]
  detect z hz φ := by
    have key : ∀ (c : MvPolynomial (Fin k) ℚ) (m : bottSamelson k []),
        (∀ g : bottSamelson k [] →ₗ[Sides k] bottSamelson k [], Generated k g →
          topCoefficient N k (g m) = 0) →
        topCoefficient N k (toPolynomial.symm (c * nilPolynomial m)) = 0 := by
      intro c
      induction c using MvPolynomial.induction_on with
      | C q =>
        intro m hm
        rw [← smul_eq_C_mul, map_rat_smul, map_rat_smul]
        exact smul_eq_zero_of_right q (hm _ (.id []))
      | add c d hc hd =>
        intro m hm
        rw [add_mul, map_add, map_add, hc m hm, hd m hm, add_zero]
      | mul_X c i hc =>
        intro m hm
        have := hc ((X (.inl i) : Sides k) • m) fun g hg => by
          rw [map_smul]
          exact hm _ (hg.comp (.variableMul [] (.inl i)))
        simpa [fold, mul_assoc] using this
    have hφ : φ z.1 = toPolynomial.symm (toPolynomial (φ (nilPolynomial.symm 1)) *
        nilPolynomial z.1) := by
      refine toPolynomial.injective ?_
      rw [AddEquiv.apply_symm_apply]
      have e : z.1 = rename (Sum.inl : Fin k → Fin k ⊕ Fin k) (nilPolynomial z.1) •
          nilPolynomial.symm 1 := by
        refine nilPolynomial.injective ?_
        simp [fold, rename_rename]
      conv_lhs => rw [e]
      rw [map_smul, toPolynomial_smul, fold, rename_rename]
      simp [mul_comm]
    rw [hφ]
    exact key _ _ hz

/-- The rule for a letter that is new at the last strands. -/
theorem IsSpannedDetected.markov {w : List ℕ} {a : ℕ} (ha : a + 1 < k)
    (hw : ∀ x ∈ w, x + 1 < a + 1) (h : IsSpannedDetected N k w) :
    IsSpannedDetected N k (a :: w) := by
  set i : Fin k := ⟨a, by omega⟩
  set j : Fin k := ⟨a + 1, ha⟩
  have both : ∀ (v : List ℕ), (∀ x ∈ v, x + 1 < a + 1) → ∀ m : bottSamelson k v,
      (X (.inl j) : Sides k) • m = (X (.inr j) : Sides k) • m := by
    intro v
    induction v with
    | nil => exact fun _ m => regular_left_smul j m
    | cons b v ih =>
      intro hv m
      have hb := hv b (by simp)
      have hbk : b + 1 < k := by omega
      refine (consEquiv v hbk).injective ?_
      rw [map_smul, map_smul, thick.variable_left_of_ne (by simp [j]; omega) (by simp [j]; omega),
        thick.variable_right]
      simp only [ih fun x hx => hv x (List.mem_cons_of_mem b hx)]
  have both' := both w hw
  have hm : ∀ z : invariants (bottSamelson k (a :: w)),
      thick.snd (consEquiv w ha z.1) ∈ invariants (bottSamelson k w) := fun z => by
    obtain ⟨⟨h₁, h₂, -⟩, -⟩ := eq_mk_of_mem_invariants (letter_ne ha)
      (map_mem_invariants (consEquiv w ha).toLinearMap z.2)
    refine mem_invariants.2 fun p => ?_
    by_cases hpj : p = j
    · subst hpj
      exact both' _
    by_cases hpi : p = i
    · subst hpi
      simp only [sumLeft, sumRight, add_smul, LinearEquiv.coe_coe] at h₂
      rw [both' _] at h₂
      exact add_right_cancel h₂
    exact h₁ p hpi hpj
  refine h.of_pair h (.unit ha w) (.unit ha w) (.counit ha w) (.counit ha w) (fun x => ?_)
    fun x hx _ => ?_
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨Submodule.Quotient.mk ⟨_, hm z⟩, 0, ?_⟩
    rw [map_zero, add_zero, traceMap_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ((consEquiv w ha).injective ?_))
    obtain ⟨-, e⟩ := eq_mk_of_mem_invariants (letter_ne ha)
      (map_mem_invariants (consEquiv w ha).toLinearMap z.2)
    rw [LinearEquiv.coe_coe] at e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, unitMap,
      ofVariables_apply]
    conv_rhs => rw [e]
    simp [both', j]
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [traceMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨h₁, e⟩ := eq_mk_of_mem_invariants (letter_ne ha)
      (map_mem_invariants (consEquiv w ha).toLinearMap z.2)
    rw [← map_mem_pairingKernel_iff N (consEquiv w ha) (m := z)
      (z := ⟨_, mk_mem_invariants (letter_ne ha) h₁⟩) e, mk_mem_pairingKernel_iff N (letter_ne ha)
      ⟨_, h₁⟩]
    intro ψ hψ
    have := hx (ofVariables ψ fun x m => by
      rcases x with p | p
      · by_cases hpj : p = j
        · subst hpj
          rw [both', hψ.right, regular_left_smul]
        by_cases hpi : p = i
        · subst hpi
          have e := hψ.sum m
          rw [sumLeft, add_smul, map_add, both', hψ.right, add_smul, regular_left_smul j,
            add_left_inj] at e
          exact e
        exact hψ.left p m hpi hpj
      · exact hψ.right p m)
    have hval : ((counitMap _ _ _ (letter_ne ha)).comp (consEquiv w ha).toLinearMap) z.1 =
        diffRight i j • thick.snd (consEquiv w ha z.1) := by
      show counitMap _ _ _ (letter_ne ha) (consEquiv w ha z.1) = _
      conv_lhs => rw [show consEquiv w ha z.1 = _ from e]
      simp [counitMap, diffRight, sub_smul, mem_invariants.1 (hm z) i, i, j]
      abel
    change topCoefficient N k (ψ (((counitMap _ _ _ (letter_ne ha)).comp
      (consEquiv w ha).toLinearMap) z.1)) = 0 at this
    rw [hval, diffRight, sub_smul, map_sub, hψ.right, hψ.right, ← sub_smul] at this
    exact this

/-- The rule for rotation. -/
theorem IsSpannedDetected.rotate {a : ℕ} {w : List ℕ} (hw : ∀ x ∈ a :: w, x + 1 < k)
    (h : IsSpannedDetected N k (a :: w)) : IsSpannedDetected N k (w ++ [a]) := by
  have ha := hw a (by simp)
  obtain ⟨e, he⟩ := exists_rotationEquiv ha N w
  refine ⟨Submodule.eq_top_iff'.2 fun x => ?_, fun z hz => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    have hy : y ∈ (⊤ : Submodule ℚ _) := trivial
    rw [← h.span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, rfl⟩ := hy
      obtain ⟨f', hf', ef⟩ := exists_rotated_from_nil ha hf
      refine Submodule.subset_span ⟨f', hf', ?_⟩
      exact (he _ _ (ef _ (toPolynomial.apply_symm_apply 1))).symm
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul q x _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx
  · obtain ⟨hm, hfst⟩ := appendFst_of_mem_invariants ha z.2
    let y : invariants (bottSamelson k (a :: w)) := ⟨_, map_mem_invariants
      (consEquiv w ha).symm.toLinearMap (mk_mem_invariants (letter_ne ha) hm)⟩
    have key : e (Submodule.Quotient.mk y) = Submodule.Quotient.mk z :=
      he y z (by simp [y])
    have hy : y ∈ pairingKernel N (bottSamelson k (a :: w)) := h.detect y fun g hg => by
      obtain ⟨g', hg', eg⟩ := exists_rotated_to_nil ha N
        (fun x hx => hw x (List.mem_cons_of_mem a hx)) hg
      exact (eg z.1 _ hfst rfl).symm.trans (hz g' hg')
    rw [← Submodule.Quotient.mk_eq_zero] at hy ⊢
    rw [← key, hy, map_zero]

/-- The rule for distant letters. -/
theorem IsSpannedDetected.comm {a b : ℕ} {w : List ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 < b ∨ b + 1 < a) (h : IsSpannedDetected N k (a :: b :: w)) :
    IsSpannedDetected N k (b :: a :: w) := by
  refine h.of_pair h (.exchange ha hb hab w) (.exchange ha hb hab w) (.exchange hb ha hab.symm w)
    (.exchange hb ha hab.symm w) (fun x => ?_) fun x hx _ => ?_
  · refine ⟨traceMap N ((consEquiv₂ w ha hb).symm.toLinearMap.comp
        ((thickCommEquiv (letter_ne hb) (letter_ne ha) (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) (bottSamelson k w)).toLinearMap.comp
          (consEquiv₂ w hb ha).toLinearMap)) x, 0, ?_⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [map_zero, add_zero, traceMap_mk, traceMap_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ((consEquiv₂ w hb ha).injective ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [traceMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    intro φ
    have := hx (φ.comp ((consEquiv₂ w hb ha).symm.toLinearMap.comp
      ((thickCommEquiv (letter_ne ha) (letter_ne hb) (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (bottSamelson k w)).toLinearMap.comp
          (consEquiv₂ w ha hb).toLinearMap)))
    convert this using 3
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg φ ((consEquiv₂ w hb ha).symm_apply_apply z.1).symm

/-- Two equal neighbours split into two copies of one letter. -/
theorem exists_doubleMaps {a : ℕ} (ha : a + 1 < k) (N : ℕ) (w : List ℕ) :
    ∃ (e : traceQuotient N (bottSamelson k (a :: a :: w)) ≃ₗ[Sides k]
        traceQuotient N (bottSamelson k (a :: w)) × traceQuotient N (bottSamelson k (a :: w)))
      (f₁ f₂ : bottSamelson k (a :: w) →ₗ[Sides k] bottSamelson k (a :: a :: w))
      (g₁ g₂ : bottSamelson k (a :: a :: w) →ₗ[Sides k] bottSamelson k (a :: w)),
      (Generated k f₁ ∧ Generated k f₂ ∧ Generated k g₁ ∧ Generated k g₂) ∧
      (∀ x, e.symm x = traceMap N f₁ x.1 + traceMap N f₂ x.2) ∧
      ∀ x, e x = (-traceMap N g₁ x, traceMap N g₂ x) := by
  let i : Fin k := ⟨a, by omega⟩
  let j : Fin k := ⟨a + 1, ha⟩
  have hS := Generated.split ha w
  have hM := Generated.merge ha w
  have hX := fun p => Generated.cons ha (Generated.variableMul (k := k) (a :: w) (.inl p))
  refine ⟨(traceEquiv N (consEquiv₂ w ha ha)).trans ((doubleTraceEquiv N (letter_ne ha)).trans
      ((traceEquiv N (consEquiv w ha).symm).prodCongr (traceEquiv N (consEquiv w ha).symm))),
    _, _, _, _, ⟨hS, hS.comp (hX i), (hX j).comp hM, hM⟩, fun ⟨x, y⟩ => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp [consMap, consEquiv₂, thickCongr, splitMap, thickMap, i]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine Prod.ext ?_ ?_ <;> refine congrArg Submodule.Quotient.mk (Subtype.ext ?_) <;>
      simp [consMap, consEquiv₂, thickCongr, mergeMap, thickMap, j, sumLeft, add_smul]
    rw [← Prod.neg_mk, map_neg, map_neg]

/-- The rule for two equal neighbours. -/
theorem IsSpannedDetected.double {a : ℕ} {w : List ℕ} (ha : a + 1 < k)
    (h : IsSpannedDetected N k (a :: w)) : IsSpannedDetected N k (a :: a :: w) := by
  obtain ⟨e, f₁, f₂, g₁, g₂, ⟨hf₁, hf₂, hg₁, hg₂⟩, hsymm, happ⟩ := exists_doubleMaps ha N w
  refine h.of_pair h hf₁ hf₂ hg₁ hg₂ (fun x => ?_) fun x h₁ h₂ => ?_
  · exact ⟨(e x).1, (e x).2, (hsymm _).symm.trans (e.symm_apply_apply x)⟩
  · refine e.injective ?_
    rw [happ, h₁, h₂, map_zero, neg_zero, Prod.mk_zero_zero]

/-- The braid decomposition on the words. -/
theorem exists_braidMaps {a : ℕ} (ha : a + 1 + 1 < k) (N : ℕ) (w : List ℕ) :
    ∃ (e : (traceQuotient N (bottSamelson k (a :: (a + 1) :: a :: w)) ×
          traceQuotient N (bottSamelson k ((a + 1) :: w))) ≃ₗ[Sides k]
        traceQuotient N (bottSamelson k ((a + 1) :: a :: (a + 1) :: w)) ×
          traceQuotient N (bottSamelson k (a :: w)))
      (B : bottSamelson k (a :: (a + 1) :: a :: w) →ₗ[Sides k]
        bottSamelson k ((a + 1) :: a :: (a + 1) :: w))
      (B' : bottSamelson k ((a + 1) :: a :: (a + 1) :: w) →ₗ[Sides k]
        bottSamelson k (a :: (a + 1) :: a :: w))
      (S : bottSamelson k (a :: w) →ₗ[Sides k] bottSamelson k (a :: (a + 1) :: a :: w))
      (M : bottSamelson k (a :: (a + 1) :: a :: w) →ₗ[Sides k] bottSamelson k (a :: w))
      (S' : bottSamelson k ((a + 1) :: w) →ₗ[Sides k]
        bottSamelson k ((a + 1) :: a :: (a + 1) :: w))
      (M' : bottSamelson k ((a + 1) :: a :: (a + 1) :: w) →ₗ[Sides k]
        bottSamelson k ((a + 1) :: w)),
      (Generated k B ∧ Generated k B' ∧ Generated k S ∧ Generated k M ∧ Generated k S' ∧
        Generated k M') ∧
      (∀ x, e x = (traceMap N B x.1 + traceMap N S' x.2, traceMap N M x.1)) ∧
      ∀ x, e.symm x = (traceMap N B' x.1 - traceMap N S x.2, -traceMap N M' x.1) := by
  have h₀ : a + 1 < k := by omega
  refine ⟨(((traceEquiv N (consEquiv₃ w h₀ ha h₀)).prodCongr (traceEquiv N (consEquiv w ha))).trans
      (braidTraceEquiv (M := bottSamelson k w) N (by simp) (by simp) (by simp; omega))).trans
      ((traceEquiv N (consEquiv₃ w ha h₀ ha).symm).prodCongr
        (traceEquiv N (consEquiv w h₀).symm)),
    _, _, _, _, _, _, ⟨.braid ha w, .braidBack ha w,
      (Generated.split h₀ w).comp (.cons h₀ (.unit ha (a :: w))),
      (Generated.cons h₀ (.counit ha (a :: w))).comp (.merge h₀ w),
      (Generated.split ha w).comp (.cons ha (.unit h₀ ((a + 1) :: w))),
      (Generated.cons ha (.counit h₀ ((a + 1) :: w))).comp (.merge ha w)⟩,
    fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
  all_goals
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine Prod.ext ?_ ?_ <;> refine congrArg Submodule.Quotient.mk (Subtype.ext ?_) <;>
      simp [bigonSplit, bigonMerge, consMap, consEquiv₃, consEquiv₂, thickCongr, thickMap, unitMap,
        counitMap, splitMap, mergeMap, sub_eq_add_neg]

/-- The braid rule. -/
theorem IsSpannedDetected.braid {a b : ℕ} {w : List ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 = b ∨ b + 1 = a) (h₁ : IsSpannedDetected N k (a :: w))
    (h₂ : IsSpannedDetected N k (b :: w)) (h : IsSpannedDetected N k (a :: b :: a :: w)) :
    IsSpannedDetected N k (b :: a :: b :: w) := by
  rcases hab with rfl | rfl
  · obtain ⟨e, B, B', S, M, S', M', ⟨hB, hB', -, -, hS', hM'⟩, happ, hsymm⟩ :=
      exists_braidMaps hb N w
    refine h.of_pair h₂ hB hS' hB' hM' (fun x => ?_) fun x hx hy => ?_
    · have := congrArg Prod.fst ((happ _).symm.trans (e.apply_symm_apply (x, 0)))
      exact ⟨_, _, this⟩
    · have hxy : e.symm (x, 0) = 0 := by simp [hsymm, hx, hy]
      exact congrArg Prod.fst (e.symm.map_eq_zero_iff.1 hxy)
  · obtain ⟨e, B, B', S, M, S', M', ⟨hB, hB', hS, hM, -, -⟩, happ, hsymm⟩ :=
      exists_braidMaps ha N w
    refine h.of_pair h₂ hB' hS hB hM (fun x => ?_) fun x hx hy => ?_
    · obtain ⟨p, q⟩ : ∃ y, y = e (x, 0) := ⟨_, rfl⟩
      have := congrArg Prod.fst ((hsymm _).symm.trans (e.symm_apply_apply (x, 0)))
      exact ⟨(e (x, 0)).1, -(e (x, 0)).2, by rw [map_neg, ← sub_eq_add_neg]; exact this⟩
    · have hxy : e (x, 0) = 0 := by simp [happ, hx, hy]
      exact congrArg Prod.fst (e.map_eq_zero_iff.1 hxy)

/-! ### The dimension -/

/-- The empty word on no strands has the rank. -/
theorem hasVinylRank_zero : HasVinylRank N 0 [] := by
  let f : invariants (bottSamelson 0 []) →+ ℚ :=
    (topCoefficient N 0).comp (invariants (bottSamelson 0 [])).subtype.toAddMonoidHom
  have hzero : ∀ d : Fin 0 →₀ ℕ, d = 0 := fun d => Finsupp.ext fun p => p.elim0
  have hker : ∀ z, f z = 0 ↔ z ∈ pairingKernel N (bottSamelson 0 []) := by
    refine fun z => ⟨fun hz φ => ?_, fun hz => hz LinearMap.id⟩
    have hz0 : z.1 = 0 := by
      refine nilPolynomial.injective (MvPolynomial.ext _ _ fun d => ?_)
      rw [map_zero, coeff_zero, hzero d]
      have h : coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => N - 1)
          (nilPolynomial z.1) = 0 := hz
      rwa [hzero (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => N - 1)] at h
    rw [hz0, map_zero, map_zero]
  let g := f.toRatLinearMap
  have hsurj : Function.Surjective g := fun q =>
    ⟨⟨nilPolynomial.symm (C q), mem_invariants_nil _⟩, by
      show coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => N - 1) (C q) = q
      rw [hzero (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => N - 1), coeff_C, if_pos rfl]⟩
  have hk : LinearMap.ker g = (pairingKernel N (bottSamelson 0 [])).restrictScalars ℚ :=
    Submodule.ext fun z => hker z
  let e : traceQuotient N (bottSamelson 0 []) ≃ₗ[ℚ] ℚ :=
    (Submodule.Quotient.restrictScalarsEquiv ℚ _).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk.symm).trans (g.quotKerEquivOfSurjective hsurj))
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_self, vinylCount_nil,
    pow_zero]⟩

/-- A further strand keeps the rank property. -/
theorem hasVinylRank_addStrand {w : List ℕ} (hN : 1 ≤ N) (hw : ∀ x ∈ w, x + 1 < k)
    (h : HasVinylRank N k w) : HasVinylRank N (k + 1) w := by
  obtain ⟨e₁⟩ := nonempty_bottSamelson_extend_equiv w hw
  obtain ⟨e₂⟩ := nonempty_traceQuotient_extend_equiv N hN (bottSamelson k w)
  let e := ((traceEquiv N e₁).restrictScalars ℚ).trans e₂
  have := h.1
  have : Module.Free ℚ (traceQuotient N (bottSamelson k w)) := Module.Free.of_divisionRing ℚ _
  exact ⟨Module.Finite.equiv e.symm, by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, h.2, vinylCount_addStrand w hw]⟩

/-- A Markov stabilisation keeps the rank property. -/
theorem hasVinylRank_markov {w : List ℕ} (hN : 1 ≤ N) (hw : ∀ x ∈ w, x + 1 < k + 1)
    (h : HasVinylRank N (k + 1) w) : HasVinylRank N (k + 2) (k :: w) := by
  obtain ⟨e₁⟩ := nonempty_bottSamelson_extend_equiv w hw
  obtain ⟨e₂⟩ := nonempty_traceQuotient_markov_equiv N hN (bottSamelson (k + 1) w)
  let e := ((traceEquiv N ((consEquiv w (show k + 1 < k + 2 by omega)).trans
    (thickCongr _ _ e₁))).restrictScalars ℚ).trans e₂
  have := h.1
  have : Module.Free ℚ (traceQuotient N (bottSamelson (k + 1) w)) := Module.Free.of_divisionRing ℚ _
  exact ⟨Module.Finite.equiv e.symm, by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, h.2, vinylCount_markov w hw]⟩

/-- Moving the first letter to the end keeps the rank property. -/
theorem hasVinylRank_rotate {a : ℕ} {w : List ℕ} (ha : a + 1 < k)
    (h : HasVinylRank N k (a :: w)) : HasVinylRank N k (w ++ [a]) := by
  obtain ⟨e, -⟩ := exists_rotationEquiv ha N w
  have := h.1
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, h.2, vinylCount_append_singleton]⟩

/-- Exchanging distant letters keeps the rank property. -/
theorem hasVinylRank_comm {a b : ℕ} {w : List ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 < b ∨ b + 1 < a) (h : HasVinylRank N k (a :: b :: w)) :
    HasVinylRank N k (b :: a :: w) := by
  let e := (traceEquiv N ((consEquiv₂ w ha hb).trans
    ((thickCommEquiv (letter_ne ha) (letter_ne hb) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (bottSamelson k w)).trans
      (consEquiv₂ w hb ha).symm))).restrictScalars ℚ
  have := h.1
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, h.2, vinylCount_comm ha hb hab]⟩

/-- Doubling a letter keeps the rank property. -/
theorem hasVinylRank_double {a : ℕ} {w : List ℕ} (ha : a + 1 < k)
    (h : HasVinylRank N k (a :: w)) : HasVinylRank N k (a :: a :: w) := by
  obtain ⟨e, -⟩ := exists_doubleMaps ha N w
  have := h.1
  let e' := e.restrictScalars ℚ
  exact ⟨Module.Finite.equiv e'.symm, by
    rw [e'.finrank_eq, Module.finrank_prod, h.2, vinylCount_double ha, two_mul]⟩

/-- A braid move keeps the rank property. -/
theorem hasVinylRank_braid {a b : ℕ} {w : List ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 = b ∨ b + 1 = a) (h₁ : HasVinylRank N k (a :: w))
    (h₂ : HasVinylRank N k (b :: w)) (h : HasVinylRank N k (a :: b :: a :: w)) :
    HasVinylRank N k (b :: a :: b :: w) := by
  have := h.1
  have := h₁.1
  have := h₂.1
  rcases hab with rfl | rfl
  · obtain ⟨e, -⟩ := exists_braidMaps hb N w
    let e' := e.restrictScalars ℚ
    have := Module.Finite.equiv e'
    have hfin := Module.Finite.of_surjective (LinearMap.fst ℚ
      (traceQuotient N (bottSamelson k ((a + 1) :: a :: (a + 1) :: w)))
      (traceQuotient N (bottSamelson k (a :: w)))) LinearMap.fst_surjective
    have key := e'.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, h.2, h₁.2, h₂.2] at key
    exact ⟨hfin, by linarith [vinylCount_braid (N := N) hb w]⟩
  · obtain ⟨e, -⟩ := exists_braidMaps ha N w
    let e' := e.restrictScalars ℚ
    have := Module.Finite.equiv e'.symm
    have hfin := Module.Finite.of_surjective (LinearMap.fst ℚ
      (traceQuotient N (bottSamelson k (b :: (b + 1) :: b :: w)))
      (traceQuotient N (bottSamelson k ((b + 1) :: w)))) LinearMap.fst_surjective
    have key := e'.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, h.2, h₁.2, h₂.2] at key
    exact ⟨hfin, by linarith [vinylCount_braid (N := N) ha w]⟩

/-- The dimension of the trace quotient of a word is the number of colourings of its closed web,
and on at least as many strands the generated maps span and detect it. -/
theorem hasVinylRank_and_isSpannedDetected (hN : 1 ≤ N) (k : ℕ) (w : List ℕ)
    (hw : ∀ x ∈ w, x + 1 < k) :
    HasVinylRank N k w ∧ ∀ K, k ≤ K → IsSpannedDetected N K w := by
  revert hw
  revert k w
  refine positiveWord_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    refine ⟨?_, fun K _ => isSpannedDetected_nil⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [hasVinylRank_zero, hasVinylRank_addStrand hN (by simp) hasVinylRank_zero]
  · intro k w hw h
    exact ⟨hasVinylRank_addStrand hN hw h.1, fun K hK => h.2 K (by omega)⟩
  · intro k w hw h
    exact ⟨hasVinylRank_markov hN hw h.1,
      fun K hK => (h.2 K (by omega)).markov (by omega) hw⟩
  · intro k a w hw h
    have ha := hw a (by simp)
    exact ⟨hasVinylRank_rotate ha h.1,
      fun K hK => (h.2 K hK).rotate fun x hx => lt_of_lt_of_le (hw x hx) hK⟩
  · intro k a b w hw hab h
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    exact ⟨hasVinylRank_comm ha hb hab h.1,
      fun K hK => (h.2 K hK).comm (by omega) (by omega) hab⟩
  · intro k a w hw h
    have ha := hw a (by simp)
    exact ⟨hasVinylRank_double ha h.1, fun K hK => (h.2 K hK).double (by omega)⟩
  · intro k a b w hw hab h₁ h₂ h
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    exact ⟨hasVinylRank_braid ha hb hab h₁.1 h₂.1 h.1, fun K hK =>
      IsSpannedDetected.braid (by omega) (by omega) hab (h₁.2 K hK) (h₂.2 K hK) (h.2 K hK)⟩

/-- The trace quotient of a word has the number of colourings as its dimension. -/
theorem hasVinylRank_bottSamelson (hN : 1 ≤ N) {w : List ℕ} (hw : ∀ x ∈ w, x + 1 < k) :
    HasVinylRank N k w :=
  (hasVinylRank_and_isSpannedDetected hN k w hw).1

/-- Generated maps span and detect the trace quotient of a word. -/
theorem isSpannedDetected_bottSamelson (hN : 1 ≤ N) {w : List ℕ} (hw : ∀ x ∈ w, x + 1 < k) :
    IsSpannedDetected N k w :=
  (hasVinylRank_and_isSpannedDetected hN k w hw).2 k le_rfl

/-- Every class in the trace quotient of a word is that of a combination of generated values. -/
theorem exists_generatedValue_eq (hN : 1 ≤ N) {w : List ℕ} (hw : ∀ x ∈ w, x + 1 < k)
    (x : traceQuotient N (bottSamelson k w)) :
    ∃ m ∈ generatedValues k w, Submodule.Quotient.mk m = x := by
  have hx : x ∈ (⊤ : Submodule ℚ (traceQuotient N (bottSamelson k w))) := trivial
  rw [← (isSpannedDetected_bottSamelson hN hw).span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨invariantsMap f (unitElement k), Submodule.subset_span ⟨f, hf, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨m', hm', rfl⟩ := hy
    exact ⟨m + m', add_mem hm hm', rfl⟩
  | smul q x _ hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨q • m, Submodule.smul_mem _ q hm, rfl⟩

end Vinyl

end GlFoam
