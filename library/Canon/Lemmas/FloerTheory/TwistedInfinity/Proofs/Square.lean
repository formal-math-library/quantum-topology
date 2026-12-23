/-
Lemmas only: the signed twisted matrix has square zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedSquare
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedTripleModel
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TwistedDiagram
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix

/-!
# The square of the signed twisted differential

Over a class of index two the products of the signs of the pairs of discs add up to zero, and the
weight of a pair depends on its class only.  So the signed differential with twisted coefficients
on a torsion part squares to zero (Ozsváth and Szabó, *Holomorphic disks and three-manifold
invariants: properties and applications*, Section 8).

## Main results

* `FloerTheory.TwistedInfinity.mul_self_of_inputs`: on a set of generators with twisted inputs.
* `FloerTheory.TwistedInfinity.signedTwistedMatrix_mul_self`: on a torsion part of a diagram.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerTheory.TorsionNonvanishing
open FarFloer.Signs.Degeneration (discSign HasSignedPairs signedFull)
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.Weighted (weight weight_add)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {R : Type*} [CommRing R] {l : ℕ}

section Inputs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {os : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {q : Fin l → S}
  {G : Set (Gen α β)}

/-- A signed weighted sum over finitely many points vanishes when the signs over each value of a map
add up to zero and the weights depend on the value. -/
theorem sum_mul_eq_zero_of_fibres {T C : Type*} [Fintype T] (f : T → ℤ) (g : T → C) (w : C → R)
    (h : ∀ c, ∑ᶠ t : {t // g t = c}, f t.1 = 0) : ∑ t, (f t : R) * w (g t) = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image g) (g := g) fun t ht => Finset.mem_image_of_mem g ht]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], ← Finset.sum_mul,
    ← Int.cast_sum]
  have := h c
  rw [finsum_eq_sum_of_fintype] at this
  rw [Finset.sum_subtype _ (p := fun t => g t = c) (fun t => by simp), this, Int.cast_zero,
    zero_mul]

/-- **Square zero** on a set of generators with twisted inputs, when the signs of the pairs cancel
over every class of index two. -/
theorem mul_self_of_inputs (h : TwistedInputs α β q J G)
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) (hpairs : HasSignedPairs α β os J)
    (hfull : ∀ x, signedFull α β os J x = 0) [Fintype G] (u : Fin l → R) :
    signedTwistedMatrix os J q u G * signedTwistedMatrix os J q u G = 0 := by
  classical
  refine Matrix.ext fun v x => ?_
  have := fun a b : G => h.finite a.1 a.2 b.1 b.2
  have := fun a b : G => Fintype.ofFinite (Disc α β J a.1 b.1)
  simp only [Matrix.mul_apply, Matrix.zero_apply, signedTwistedMatrix, Matrix.of_apply,
    finsum_eq_sum_of_fintype]
  let T := Σ y : G, Disc α β J x.1 y.1 × Disc α β J y.1 v.1
  -- all composable pairs from a member pass through members
  let e : T ≃ Composable α β J x.1 v.1 :=
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun t => ⟨⟨t.1, h.closed x.1 t.1 x.2 ⟨t.2.1.1.1⟩⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : T → Option (Cls α β x.1 v.1) := fun t =>
    if x.1 = v.1 ∧ IsFull α β (glue (e t)) then none else some (glue (e t))
  let w : Option (Cls α β x.1 v.1) → R := fun c =>
    c.elim (weight u (ones l)) fun χ => weight u (exponent α β q χ)
  have hw : ∀ t : T, w (g t) =
      weight u (exponent α β q t.2.2.1.1) * weight u (exponent α β q t.2.1.1.1) := fun t => by
    rw [mul_comm, ← weight_add, ← exponent_juxtapose h.off (h.nonneg _ _ _ ⟨_, t.2.1.2.2⟩)
      (h.nonneg _ _ _ ⟨_, t.2.2.2.2⟩)]
    simp only [g]
    split_ifs with hf
    · exact congrArg (weight u) (exponent_of_isFull h.off hf.2).symm
    · rfl
  refine Eq.trans ?_ (sum_mul_eq_zero_of_fibres
    (fun t : T => discSign os J t.2.1 * discSign os J t.2.2) g w fun c => ?_)
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hw ⟨y, t, s⟩, Int.cast_mul]
    simp only [discSign]
    ring
  cases c with
  | none =>
    by_cases hxv : x.1 = v.1
    · obtain rfl : x = v := Subtype.ext hxv
      refine Eq.trans ?_
        ((FarFloer.Signs.Degeneration.finsum_full_eq_signedFull (o := os) x.1).trans (hfull x.1))
      exact finsum_eq_of_bijective (e.subtypeEquiv fun t => by simp [g])
        (Equiv.bijective _) fun t => rfl
    · exact @finsum_of_isEmpty _ _ _ ⟨fun t => by simpa [g, hxv] using t.2⟩ _
  | some χ =>
    by_cases hχ : ¬ (x.1 = v.1 ∧ IsFull α β χ) ∧ IsMaslovIndex (range ∘ α) (range ∘ β) χ 2
    · refine Eq.trans ?_ ((FarFloer.Signs.Degeneration.finsum_glue_eq (o := os) χ).trans
        (hpairs _ _ χ hχ.2 hχ.1))
      refine finsum_eq_of_bijective (e.subtypeEquiv fun t => ⟨fun ht => ?_, fun ht => ?_⟩)
        (Equiv.bijective _) fun t => rfl
      · simp only [g] at ht
        split_ifs at ht
        exact Option.some_injective _ ht
      · simp only [g, ht]
        exact if_neg hχ.1
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨t, ht⟩ => hχ ?_⟩ _
      simp only [g] at ht
      split_ifs at ht with hf
      obtain rfl := Option.some_injective _ ht
      exact ⟨hf, (isMaslovIndex_juxtapose hα hβ hαβ x.1.2 t.1.1.2 v.1.2 t.2.1.1.2 t.2.2.1.2 2).2
        rfl⟩

end Inputs

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : AnalyticData D) (hk : D.k = 1)
  (hadm : D.IsAdmissible) {J : D.target.Path D.d} (hJ : Δ.IsPath J) (hreg : D.IsMinusRegular 3 J)
  (os : TamedSystem D) {x : D.Generator} (hx : IsTorsionAt D x) {q : Fin l → D.Surface}
  (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (u : Fin l → R)
  [Fintype (part D x)]

include hk hadm hJ hreg hx hq in
/-- **The signed differential with twisted coefficients squares to zero** on a torsion part. -/
theorem signedTwistedMatrix_mul_self :
    signedTwistedMatrix os J q u (part D x) * signedTwistedMatrix os J q u (part D x) = 0 := by
  have h𝒥 : ∀ K, Δ.IsPath K → K ∈ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) | FloerAnalysis.Orientation.IsTamedPath
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
    fun _ h => FarFloer.Signs.isTamedPath_of_isPath h
  exact mul_self_of_inputs (twistedInputs_part Δ hk hadm hJ hreg hx hq) D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses
    (FarFloer.Signs.Degeneration.hasSignedPairs_of_isMinusRegular Δ hk (by norm_num)
      ENNReal.ofNat_ne_top hJ hreg h𝒥 os)
    (FarFloer.Signs.Degeneration.signedFull_eq_zero hk Δ hJ hreg h𝒥 os) u

end FloerTheory.TwistedInfinity

end
