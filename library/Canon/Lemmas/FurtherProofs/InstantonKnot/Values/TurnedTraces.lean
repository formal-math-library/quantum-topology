/-
Traces on the homology of a three-manifold from cylinders whose ends are turned.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.MappingCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SignedNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.BentTraces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TraceLimits

/-!
# Traces from turned cylinders

Let `K` be a three-manifold `N` with the other orientation, and `f` an isomorphism of the bundle of
`N` whose square does not change the numbers of solutions.  Two bent cylinders, one of which is
turned by `f` at its end `K`, are cut from a closed four-manifold.  Their numbers of solutions give
an operator on the homology of `N` whose fourth power is one.  So the numbers of the closed
four-manifold are traces, if their limits are sums over the generators of both ends.

## Main results

* `FurtherProofs.InstantonKnot.SignedNumbers.bentOperator_pow_four`: the fourth power of the
  operator of two bent cylinders.
* `FurtherProofs.InstantonKnot.SignedNumbers.eventually_hasTraces`: numbers of closed
  four-manifolds are traces.
-/

open Module Function Finset Filter InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)
open scoped Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SignedNumbers

variable (D : SignedNumbers) (ρ : ∀ N : FloerSlice, N.Retraction) {K N : FloerSlice}
  (e : SliceIso K N)

/-- The values on the cylinder in which the fibres are turned in the middle. -/
private theorem exists_value_middle {r r'} (hr : Injective r) (hr' : Injective r') {c}
    (hc : D.IsCount e.middle.toBordism r r' c) :
    ∃ a : ℤˣ, ∀ x ξ, c.value ρ x ξ = (a : ℤ) * ξ (.inl ()) (x (.inr ())) := by
  obtain ⟨τ, hs, ht, hm, hτ, hτ', h, h'⟩ := exists_timeChange
  let f := (Equiv.emptySum Empty Unit).symm
  let f' := (Equiv.sumEmpty Unit Empty).symm
  obtain ⟨c₁, h1⟩ := D.exists_isCount (e.middle.toBordism.reindex f f')
    (hr.comp f.injective) (hr'.comp f'.injective)
  obtain ⟨c₀, h0⟩ := D.exists_isCount (SliceIso.straight N).toBordism
    (hr.comp f.injective) (hr'.comp f'.injective)
  obtain ⟨a₀, h2⟩ := (D.isHomotopic_of_isCylinder (SliceIso.isCylinder_straight N)
    h0).exists_isNullHomotopic_sub
  obtain ⟨a₁, h3⟩ := D.exists_value_eq_mul ρ (e.isIsomorphism_middle hs ht hm hτ hτ' h h') h1 h0
  obtain ⟨a, h4⟩ := D.exists_value_eq_mul ρ e.middle.toBordism.isIsomorphism_refl
    (D.isCount_reindex h1) hc
  refine ⟨a * (a₁ * a₀), fun x ξ => (h4 x ξ).trans ?_⟩
  have h5 := evaluation_reindex f f' c₁ (fun i => (ρ _).chain (x i)) fun k => (ρ _).cochain (ξ k)
  have h6 := (h3 (fun i => x (f i)) fun k => ξ (f' k)).symm.trans
    (D.value_eq_mul_apply ρ h2 (fun i => x (f i)) fun k => ξ (f' k))
  have h7 : ((a₁ : ℤ) : ℂ) * (a₁ : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul, mul_assoc, mul_assoc]
  refine congrArg _ (h5.trans ?_)
  refine Eq.trans ?_ (congrArg _ h6)
  rw [← mul_assoc, h7, one_mul]
  rfl

/-- The values on a cylinder which is cut into two bent ones. -/
private theorem exists_value_composite {e' : SliceIso K N} {he : e.HasSign false}
    {he' : e'.HasSign false} {r₁ r₂ r r'} {a : OutEntries N K} {b : InEntries N K}
    (ha : D.IsCount (e.coevaluation he).toBordism r₁ (sumOrder Unit Unit) a)
    (hb : D.IsCount (e'.evaluation he').toBordism (sumOrder Unit Unit) r₂ b)
    {X : Bordism (Sum.elim noSlice fun _ : Unit => N) (Sum.elim (fun _ : Unit => N) noSlice)}
    {left right i i'} (hX : X.IsComposite (e.coevaluation he).toBordism
      (e'.evaluation he').toBordism left right i i') (hr : Injective r) (hr' : Injective r') {c}
    (hc : D.IsCount X r r' c) : ∃ σ : ZMod 2 → ZMod 2 → ℤˣ, ∀ p q, ∀ x ∈ N.part p,
      ∀ ξ ∈ N.dualPart q, c.value ρ (Sum.rec (fun k => k.elim) fun _ => x)
        (Sum.rec (fun _ => ξ) fun k => k.elim) = (σ p q : ℤ) * ξ (bentOperator ρ a b x) := by
  have : Nonempty (e.coevaluation he).toBordism.Space := inferInstanceAs (Nonempty (ℝ × N.Space))
  have : Nonempty (e'.evaluation he').toBordism.Space := inferInstanceAs (Nonempty (ℝ × N.Space))
  obtain ⟨σ, h1⟩ := D.exists_isCount_of_isComposite hX ‹_› ‹_› hr hr' sumOrder_injective
    sumOrder_injective sumOrder_inl_lt sumOrder_inl_lt ha hb
  obtain ⟨u, h2⟩ := D.exists_value_eq_mul ρ X.isIsomorphism_refl h1 hc
  refine ⟨fun p q => u * σ (fun _ => p) fun _ => q, fun p q x hx ξ hξ => (h2 _ _).trans ?_⟩
  rw [FloerSlice.mem_dualPart] at hξ
  have hx' : FloerSlice.HasDegree (N := Sum.elim noSlice fun _ : Unit => N)
    (Sum.rec (fun k => k.elim) fun _ => x) fun _ => p := Sum.rec (fun k => k.elim) fun _ => hx
  have hξ' : FloerSlice.HasDualDegree (N := Sum.elim (fun _ : Unit => N) noSlice)
    (Sum.rec (fun _ => ξ) fun k => k.elim) fun _ => q := Sum.rec (fun _ => hξ) fun k => k.elim
  rw [Units.val_mul, Int.cast_mul, mul_assoc]
  exact congrArg _ ((Entries.value_degree ρ (fun p q => ((σ p q : ℤ) : ℂ)) _ hx' hξ').trans
    (congrArg _ (value_productEntries ρ D.toNumbers (D.isMatrix ha) (D.isMatrix hb) hx' hξ')))

private theorem eq_smul {s t : ℤˣ} {z w : ℂ} (h : ((s : ℤ) : ℂ) * z = (t : ℤ) * w) :
    z = (s * t) • w := by
  have h1 : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul, mul_assoc, ← h, ← mul_assoc, h1,
    one_mul]

variable {f : SliceIso N N} {he : e.HasSign false} {hf : f.HasSign true}

/-- The operator of two bent cylinders which make up a cylinder. -/
private theorem exists_bentOperator_eq {r r'} {a : OutEntries N K} {b : InEntries N K}
    (ha : D.IsCount (e.coevaluation he).toBordism r (sumOrder Unit Unit) a)
    (hb : D.IsCount (e.evaluation he).toBordism (sumOrder Unit Unit) r' b) :
    ∃ σ : ZMod 2 → ZMod 2 → ℤˣ, ∀ p q, ∀ x ∈ N.part p, ∀ ξ ∈ N.dualPart q,
      ξ (bentOperator ρ a b x) = σ p q • ξ x := by
  obtain ⟨c, hc⟩ := D.exists_isCount e.middle.toBordism
    (sumOrder_injective (ι := Empty) (κ := Unit)) (sumOrder_injective (ι := Unit) (κ := Empty))
  obtain ⟨u, h1⟩ := D.exists_value_middle ρ e sumOrder_injective sumOrder_injective hc
  obtain ⟨σ, h2⟩ := D.exists_value_composite ρ e ha hb (e.isComposite he) sumOrder_injective
    sumOrder_injective hc
  exact ⟨fun p q => σ p q * u, fun p q x hx ξ hξ =>
    eq_smul ((h2 p q x hx ξ hξ).symm.trans (h1 _ _))⟩

/-- The operators of two pairs of bent cylinders which make up isomorphic mapping cylinders. -/
private theorem exists_bentOperator_eq_smul {r r'} {a a' : OutEntries N K} {b b' : InEntries N K}
    (ha : D.IsCount (e.coevaluation he).toBordism r (sumOrder Unit Unit) a)
    (hb : D.IsCount ((e.trans f).evaluation (he.trans hf)).toBordism (sumOrder Unit Unit) r' b)
    (ha' : D.IsCount ((e.trans f).coevaluation (he.trans hf)).toBordism r (sumOrder Unit Unit) a')
    (hb' : D.IsCount (((e.trans f).trans f).evaluation ((he.trans hf).trans hf)).toBordism
      (sumOrder Unit Unit) r' b') :
    ∃ (σ : ZMod 2 → ZMod 2 → ℤˣ) (s : ZMod 2), ∀ p q, ∀ x ∈ N.part p, ∀ ξ ∈ N.dualPart q,
      ξ (bentOperator ρ a b x) = σ p q • ξ (bentOperator ρ a' b' x) ∧
        (ξ (bentOperator ρ a b x) ≠ 0 → q = p + s) := by
  obtain ⟨c, hc⟩ := D.exists_isCount (e.mappingCylinder _ he (he.trans hf)).toBordism
    (sumOrder_injective (ι := Empty) (κ := Unit)) (sumOrder_injective (ι := Unit) (κ := Empty))
  obtain ⟨c', hc'⟩ := D.exists_isCount
    ((e.trans f).mappingCylinder _ (he.trans hf) ((he.trans hf).trans hf)).toBordism
    (sumOrder_injective (ι := Empty) (κ := Unit)) (sumOrder_injective (ι := Unit) (κ := Empty))
  obtain ⟨σ, h1⟩ := D.exists_value_composite ρ e ha hb
    (e.isComposite_mappingCylinder _ he (he.trans hf)) sumOrder_injective sumOrder_injective hc
  obtain ⟨σ', h1'⟩ := D.exists_value_composite ρ (e.trans f) ha' hb'
    ((e.trans f).isComposite_mappingCylinder _ (he.trans hf) ((he.trans hf).trans hf))
    sumOrder_injective sumOrder_injective hc'
  obtain ⟨u, h2⟩ := D.exists_value_eq_mul ρ (LineData.isIsomorphism
    (X := e.mappingCylinder _ he (he.trans hf))
    (X' := (e.trans f).mappingCylinder _ (he.trans hf) ((he.trans hf).trans hf)) rfl rfl
    (funext (Sum.rec (fun k => k.elim) fun _ => (e.trans_symm_trans f).trans
      ((e.trans f).trans_symm_trans f).symm)) rfl) hc hc'
  obtain ⟨s, hs⟩ := D.exists_degree (D.isMatrix hc)
  refine ⟨fun p q => u * σ p q * σ' p q, s, fun p q x hx ξ hξ => ⟨eq_smul ?_, fun h0 => ?_⟩⟩
  · rw [Units.val_mul, Int.cast_mul, mul_assoc, ← h1 p q x hx ξ hξ, ← h1' p q x hx ξ hξ, h2]
  · have h3 := h1 p q x hx ξ hξ
    rw [FloerSlice.mem_dualPart] at hξ
    have h4 := Numbers.sum_eq_of_value_ne_zero ρ hs (p := fun _ => p) (q := fun _ => q)
      (Sum.rec (fun k => k.elim) fun _ => hx) (Sum.rec (fun _ => hξ) fun k => k.elim)
      (ne_of_eq_of_ne h3 (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h0))
    simpa using h4

omit D in
private theorem bentOperator_eq_smul (a : OutEntries N K) {b b' : InEntries N K} {u : ℤˣ}
    (h : ∀ x ξ, b'.value ρ x ξ = (u : ℤ) * b.value ρ x ξ) (ξ : Dual ℂ N.homology)
    (x : N.homology) : ξ (bentOperator ρ a b' x) = u • ξ (bentOperator ρ a b x) := by
  have h1 : pairingOf (b'.value ρ) x = (u : ℤ) • pairingOf (b.value ρ) x := by
    refine LinearMap.ext fun y => ?_
    let v : ∀ i, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) i).homology :=
      Sum.rec (fun _ => x) fun _ => y
    refine (pairingOf_apply (b'.value ρ) v 0).trans ((h v 0).trans ?_)
    rw [← pairingOf_apply, ← zsmul_eq_mul]
    rfl
  refine (apply_slant _ _ ξ x).trans ?_
  rw [h1, map_zsmul]
  exact congrArg ((u : ℤ) • ·) (apply_slant _ _ ξ x).symm

variable {r r' : Empty ⊕ Empty → ℕ} {a : OutEntries N K} {b : InEntries N K}
  (ha : D.IsCount (e.coevaluation he).toBordism r (sumOrder Unit Unit) a)
  (hb : D.IsCount ((e.trans f).evaluation (he.trans hf)).toBordism (sumOrder Unit Unit) r' b)
  (hff : ∀ {c c'}, D.IsCount (e.evaluation he).toBordism (sumOrder Unit Unit) r' c →
    D.IsCount (((e.trans f).trans f).evaluation ((he.trans hf).trans hf)).toBordism
      (sumOrder Unit Unit) r' c' → Entries.IsHomotopic (sumOrder Unit Unit) r' c c')
include ha hb hff

/-- **The fourth power** of the operator of two bent cylinders, if the square of `f` does not change
the numbers on the second one. -/
theorem bentOperator_pow_four : bentOperator ρ a b ^ 4 = 1 := by
  have he₁ := he.trans hf
  have hr : Injective r := injective_of_subsingleton r
  have hr' : Injective r' := injective_of_subsingleton r'
  obtain ⟨b₀, hb₀⟩ := D.exists_isCount (e.evaluation he).toBordism
    (sumOrder_injective (ι := Unit) (κ := Unit)) hr'
  obtain ⟨b₂, hb₂⟩ := D.exists_isCount (((e.trans f).trans f).evaluation (he₁.trans hf)).toBordism
    (sumOrder_injective (ι := Unit) (κ := Unit)) hr'
  obtain ⟨a₁, ha₁⟩ := D.exists_isCount ((e.trans f).coevaluation he₁).toBordism hr
    (sumOrder_injective (ι := Unit) (κ := Unit))
  obtain ⟨β, _, v, d, hv, hv'⟩ := N.exists_basis
  obtain ⟨σ, h⟩ := D.exists_bentOperator_eq ρ e ha hb₀
  obtain ⟨σ', h'⟩ := D.exists_bentOperator_eq ρ (e.trans f) ha₁ hb
  obtain ⟨τ, t, hτ⟩ := D.exists_bentOperator_eq_smul ρ e (hf := hf) ha hb ha₁ hb₂
  obtain ⟨u, hu⟩ := (hff hb₀ hb₂).exists_isNullHomotopic_sub
  have h2 : finrank ℂ K.homology = finrank ℂ N.homology := by
    classical
    exact le_antisymm
      (finrank_le_of_separatingLeft ((D.values ρ).separatingLeft_pairing e.symm he.symm))
      (finrank_le_of_separatingLeft ((D.values ρ).separatingLeft_pairing e he))
  have h3 (i) := FloerSlice.mem_dualPart.2 (hv' i)
  exact slant_pow_four_eq_one h2 v d (τ := fun p q => τ p q * u)
    (fun i j => h _ _ _ (hv i) _ (h3 j)) (fun i j => h' _ _ _ (hv i) _ (h3 j))
    (fun i j => (hτ _ _ _ (hv i) _ (h3 j)).1.trans ((congrArg _
      (bentOperator_eq_smul ρ a₁ (D.value_eq_mul ρ hu) _ _)).trans (mul_smul _ _ _).symm))
    fun i j => (hτ _ _ _ (hv i) _ (h3 j)).2

/-- **Numbers of closed four-manifolds are traces**, if their limits are sums over the generators of
both ends and they are constant up to a common sign. -/
theorem eventually_hasTraces {θ : N.Space → ℂ} (hθ : IsCircleMap θ) {ι : Type*} {l : Filter ι}
    {p q : ι → ℝ} {p₀ q₀ : ℝ} (h : ∀ᶠ i in l, ∃ u : ℤˣ, p i = (u : ℤ) * p₀ ∧ q i = (u : ℤ) * q₀)
    {χ : ι → ℤˣ} (x y)
    (hp : Tendsto (fun i => ((χ i : ℤ) * p i : ℂ)) l (𝓝 (2 *
      ∑ u : ∀ k, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).Generator,
        (∑ s, N.pointMatrix s (u (.inl ())) * a x (update u (.inl ()) s)) * b u y)))
    (hq : Tendsto (fun i => ((χ i : ℤ) * q i : ℂ)) l (𝓝 (2 *
      ∑ u : ∀ k, (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).Generator,
        (∑ s, N.surfaceMatrix θ s (u (.inl ())) * a x (update u (.inl ()) s)) *
          ∑ s, N.surfaceMatrix θ (u (.inl ())) s * b (update u (.inl ()) s) y))) :
    ∀ᶠ i in l, HasTraces (N.orientation.muOfMap θ) N.orientation.muPoint (p i) (q i) := by
  have ρ (N : FloerSlice) : N.Retraction := (D.nonempty_retraction N).some
  have ha' := D.isMatrix ha
  have hb' := D.isMatrix hb
  have h1 := sum_mul_eq_trace_mul ρ D.toNumbers ha' hb' (D.commute_pointMatrix N)
    D.parity_of_pointMatrix_ne_zero x y
  have h2 := sum_mul_eq_trace ρ D.toNumbers ha' hb' (D.commute_surfaceMatrix hθ)
    (D.commute_surfaceMatrix hθ) (D.parity_of_surfaceMatrix_ne_zero hθ)
    (D.parity_of_surfaceMatrix_ne_zero hθ) x y
  exact InstantonKnot.eventually_hasTraces
    (D.bentOperator_pow_four ρ e (hf := hf) ha hb hff)
    (commute_muPoint_bentOperator ρ D.toNumbers ha' hb') h (h1 ▸ hp) (h2 ▸ hq)

end SignedNumbers

end FurtherProofs.InstantonKnot
