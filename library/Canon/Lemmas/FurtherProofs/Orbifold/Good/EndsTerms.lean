/-
Perturbations of the slices with a fixed weight on the ends of a four-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndWeights
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Coefficients
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CriticalSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsSeries
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Ends

/-!
# Generic perturbations of the slices on the ends

A perturbation of the Chern-Simons function on each slice of a four-orbifold with cylindrical ends,
multiplied by a fixed function of the time, is a perturbation of the equation of anti-self-duality.
Vary the functions on the slices by small series of terms which vanish near the critical
connections, and keep the function of the time.  For generic coefficients all solutions are regular
at which the linearised equation is onto together with the terms.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasTerms W φ S P`: on the ends `P` is the term
  `S k` of the slices with the weight `φ`, and elsewhere it is zero.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_hasTerms`: these perturbations exist.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_isOntoWith_empty`: generic
  coefficients.
-/

open scoped ContDiff Quaternion NNReal Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (headForm)

noncomputable section

namespace FurtherProofs.Orbifold

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {φ : ℝ → ℝ}
  {S S' : ∀ k, SliceTerm (N k).bundle} {P Q : Perturbation F}

variable (W φ S P) in
/-- On the ends the perturbation `P` is the term `S k` of the slices with the weight `φ`, a function
of the time.  Elsewhere it is zero. -/
structure HasTerms : Prop where
  isWeightedTerm (k : κ) :
    (W.toEnd k).IsWeightedTerm (S k) (fun t => φ (ε k * t)) {t | 0 < ε k * t} P.toFun
  toFun_eq_zero {A : M → FormSpace} {x : M} : F.IsConnection A → W.time x ≤ 0 → P.toFun A x = 0

namespace HasTerms

/-- The slice terms determine the perturbation. -/
theorem toFun_eq (hP : W.HasTerms φ S P) (hQ : W.HasTerms φ S Q) {A : M → FormSpace}
    (hA : F.IsConnection A) : P.toFun A = Q.toFun A := funext fun x => by
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [hP.toFun_eq_zero hA hx, hQ.toFun_eq_zero hA hx]
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have h1 := ((W.endAt k).mem_source_map p).1 hp
    exact (hP.isWeightedTerm k A hA p.1 h1 p.2).trans (hQ.isWeightedTerm k A hA p.1 h1 p.2).symm

/-- **Far out the perturbation is that of the slices**, if the weight is one there. -/
theorem isAdapted (hP : W.HasTerms φ S P) {r : ℝ} (h1 : ∀ t, r < t → φ t = 1) :
    (P.family Unit).IsAdapted (W.withTerm S) := by
  refine ⟨max r 0, fun k A hA t y ht => ?_⟩
  have ht' : max r 0 < ε k * t := ht
  exact (hP.isWeightedTerm k A hA t ((le_max_right _ _).trans_lt ht') y).trans
    ((congrArg (· • _) (h1 _ ((le_max_left _ _).trans_lt ht'))).trans (one_smul ℝ _))

variable [I.Boundaryless] [J.Boundaryless]

/-- **Terms which vanish near the critical connections.** -/
theorem vanishesWithin (hP : W.HasTerms φ S P) {ρ : ℝ≥0}
    (hρ : ∀ k X A, (N k).term.IsCritical X → (N k).bundle.IsConnection A →
      (∀ y, ‖A y - X y‖ ≤ ρ) → (S k).toFun A = 0) : W.VanishesWithin P ρ 0 :=
  fun k A t X hA ht hX h y => (hP.isWeightedTerm k A hA t ht y).trans <| by
    have h1 := congrFun (hρ k X _ hX ((W.toEnd k).isConnection_slice hA ht) h) y
    exact (congrArg (fun a => φ (ε k * t) • headForm 3 ℍ[ℝ] a) h1).trans
      ((congrArg _ (map_zero (headForm 3 ℍ[ℝ]))).trans (smul_zero _))

/-- **Sums of slice terms.** -/
theorem add (hP : W.HasTerms φ S P) (hQ : W.HasTerms φ S' Q) :
    W.HasTerms φ (fun k => S k + S' k) (P + Q) where
  isWeightedTerm k A hA t ht y := by
    refine (congrArg₂ (· + ·) (hP.isWeightedTerm k A hA t ht y)
      (hQ.isWeightedTerm k A hA t ht y)).trans ((smul_add _ _ _).symm.trans (congrArg _ ?_))
    exact (map_add (headForm 3 ℍ[ℝ]) _ _).symm
  toFun_eq_zero hA hx := (congrArg₂ (· + ·) (hP.toFun_eq_zero hA hx)
    (hQ.toFun_eq_zero hA hx)).trans (add_zero _)

end HasTerms

variable [I.Boundaryless] [J.Boundaryless]

/-- **Series of slice terms.** -/
theorem isSeriesOf_of_hasTerms {R : ∀ k, ℕ → SliceTerm (N k).bundle} {s : ℕ → ℝ≥0}
    {S : lp (fun _ : ℕ => ℝ) 1 → ∀ k, SliceTerm (N k).bundle} {D : ℕ → Perturbation F}
    {V : lp (fun _ : ℕ => ℝ) 1 → Perturbation F} (hD : ∀ i, W.HasTerms φ (fun k => R k i) (D i))
    (hV : ∀ c, W.HasTerms φ (S c) (V c))
    (hS : ∀ c k, SliceTerm.IsSeries (R k) (fun i => c i * s i) (S c k)) :
    Perturbation.IsSeriesOf D s V := fun c A x hA => by
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [(hV c).toFun_eq_zero hA hx]
    exact hasSum_zero.congr_fun fun i => by rw [(hD i).toFun_eq_zero hA hx, smul_zero, smul_zero]
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have ht := ((W.endAt k).mem_source_map p).1 hp
    refine ((hV c).isWeightedTerm k A hA p.1 ht p.2).symm ▸
      (((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasSum ((hS c k).hasSum_toFun p.2
        ((W.toEnd k).isConnection_slice hA ht))).const_smul (φ (ε k * p.1))).congr_fun fun i => ?_
    refine (congrArg (fun a => c i • (s i : ℝ) • a)
      ((hD i).isWeightedTerm k A hA p.1 ht p.2)).trans (Eq.trans ?_
        (congrArg (φ (ε k * p.1) • ·) (map_smul (headForm 3 ℍ[ℝ]) (c i * (s i : ℝ)) _).symm))
    rw [mul_smul, smul_comm (φ _), smul_comm (φ _)]
    rfl

variable [Finite κ]

/-- **Slice terms with a weight on the ends** are a perturbation. -/
theorem exists_hasTerms (W : F.Ends N ε) (hφ : ContDiff ℝ ∞ φ) {δ r c : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t < δ, φ t = 0) (h1 : ∀ t, r < t → φ t = c) (S : ∀ k, SliceTerm (N k).bundle) :
    ∃ P : Perturbation F, W.HasTerms φ S P ∧ ((∀ k, (S k).IsSmoothTerm) → P.HasSmoothBounds) := by
  obtain ⟨P, hP, -, -, hPS, hP'⟩ := W.exists_isWeightedTerm S (fun _ => isClosed_univ)
    (fun _ => _root_.dependsOn_univ _) (φ := fun k t => φ (ε k * t)) (c := c)
    (fun _ => hφ.comp (contDiff_const.mul contDiff_id)) (half_pos hδ)
    (fun k t ht => h0 _ (ht.trans_lt (half_lt_self hδ))) (R' := r + 1)
    fun k t ht => h1 _ ((lt_add_one r).trans_le ht)
  have h2 := W.iUnion_image_subset (Z := fun _ => univ) (φ := fun k t => φ (ε k * t))
    (isClosed_Ici (a := δ)) (fun t ht => hδ.trans_le ht) fun k t ht => not_lt.1 (mt (h0 _) ht)
  exact ⟨P, ⟨hPS, fun _ hx => P.eq_zero fun h => (hδ.trans_le (h2 (hP ▸ h))).not_ge hx⟩, hP'⟩

/-- **Generic coefficients.**  Let countably many terms `R k i` vanish near the critical connections
of the slices.  There are weights `B i` such that for series `S c k` of the terms with the
coefficients `c i * s i`, where the products `s i * B i` are summable, the following holds.  For all
small coefficients off a set of the first category, the equation with the terms of the slices and
these series is regular at all solutions at which it is onto together with the terms. -/
theorem exists_forall_isOntoWith_empty [T2Space M] [SigmaCompactSpace M]
    [∀ k, ConnectedSpace (N k).Slice] (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N k).term.IsSmoothTerm)
    {R : ∀ k, ℕ → SliceTerm (N k).bundle} (hR : ∀ k i, (N k).term.IsDirection (R k i))
    (hφ : ContDiff ℝ ∞ φ) {δ r : ℝ} (hδ : 0 < δ) (h0 : ∀ t < δ, φ t = 0)
    (h1 : ∀ t, r < t → φ t = 1) :
    ∃ B : ℕ → ℝ≥0, ∀ s : ℕ → ℝ≥0, (∀ i, 0 < s i) → (Summable fun i => s i * B i) →
      ∀ S : lp (fun _ : ℕ => ℝ) 1 → ∀ k, SliceTerm (N k).bundle, (∀ c k, (S c k).IsSmoothTerm) →
        (∀ c k, SliceTerm.IsSeries (R k) (fun i => c i * s i) (S c k)) → ∃ δ > 0,
          (∀ c, ‖c‖ < δ → ∀ k, ((N k).term + S c k).IsRegular ∧
            ∀ X, ((N k).term + S c k).IsCritical X ↔ (N k).term.IsCritical X) ∧
          ∃ Z : Set (lp (fun _ : ℕ => ℝ) 1), IsMeagre Z ∧ ∀ c ∉ Z, ‖c‖ < δ →
            ∀ P : Perturbation F, W.HasTerms φ (fun k => (N k).term + S c k) P →
              ∀ A, F.theory.IsField A → F.IsSolution P.toFun A →
                (∃ x, A ∈ (W.withTerm fun k => (N k).term + S c k).withLimits x) →
                  P.IsOntoWith {Q | ∃ i, W.HasTerms φ (fun k => R k i) Q} A →
                    P.IsOntoWith ∅ A := by
  have := Fintype.ofFinite κ
  obtain ⟨P₀, hP₀, hP₀s⟩ := W.exists_hasTerms hφ hδ h0 h1 fun k => (N k).term
  choose D hD hDs using fun i => W.exists_hasTerms hφ hδ h0 h1 fun k => R k i
  -- the weights
  choose r₀ hr0 hr using fun k i => (hR k i).exists_toFun_eq_zero
  have hρ (i : ℕ) : ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ k, ρ ≤ r₀ k i := by
    have h2 : ∀ᶠ ρ : ℝ≥0 in 𝓝[>] 0, ∀ k, (ρ : ℝ) ≤ r₀ k i := eventually_all.2 fun k =>
      nhdsWithin_le_nhds ((NNReal.continuous_coe.tendsto 0).eventually_le_const (hr0 k i))
    exact (h2.and self_mem_nhdsWithin).exists.imp fun ρ h => h.symm
  choose ρ hρ0 hρ using hρ
  choose B hB using fun k => (hN k).exists_forall_isSeries (hR k)
  obtain ⟨K, hK⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨K', hK'⟩ := W.exists_isCurvatureBound_forms
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B', hB'⟩ := Perturbation.exists_forall_isGenericSeries
    (fun i => hDs i fun k => (hR k i).isSmoothTerm) W.isEndSystem.isSecondExhaustion hK hK' hC
  refine ⟨fun i => ∑ k, B k i + B' i + (1 + (ρ i)⁻¹) * ((D i).bound + (D i).majorant.bound),
    fun s hs hsB S hS hSs => ?_⟩
  have hle {b : ℕ → ℝ≥0} (hb : ∀ i, b i ≤ ∑ k, B k i + B' i + (1 + (ρ i)⁻¹) *
      ((D i).bound + (D i).majorant.bound)) : Summable fun i => s i * b i :=
    NNReal.summable_of_le (fun i => mul_le_mul' le_rfl (hb i)) hsB
  choose V hV hVs using fun c => W.exists_hasTerms hφ hδ h0 h1 (S c)
  -- small coefficients
  obtain ⟨δ₁, hδ₁, h2⟩ := exists_forall_tsum_le_one (B := fun i => ∑ k, B k i)
    (hle fun i => le_self_add.trans le_self_add)
  have hreg (c : lp (fun _ : ℕ => ℝ) 1) (hc : ‖c‖ < δ₁) (k : κ) :=
    hB k _ _ (hSs c k) ((ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (ENNReal.coe_le_coe.2
      (Finset.single_le_sum (f := fun k => B k i) (fun _ _ => zero_le) (Finset.mem_univ k)))).trans
        (h2 c hc))
  refine ⟨δ₁, hδ₁, hreg, ?_⟩
  have hadd (c : lp (fun _ : ℕ => ℝ) 1) := hP₀.add (hV c)
  obtain ⟨Z, hZ, h2⟩ := exists_isMeagre_isOntoWith_empty (S := fun c k => (N k).term + S c k)
    (U := {c | ‖c‖ < δ₁}) W hM (hB' s hs (hle fun i => le_add_self.trans le_self_add))
    (isSeriesOf_of_hasTerms hD hV hSs) hρ0 (fun i => (hD i).vanishesWithin fun k X A hX hA h =>
      hr k i X A hX hA fun x => (h x).trans (hρ i k)) (hle fun i => le_add_self)
    (fun c _ => (hP₀s hN').isSmoothTerm.add (hVs c (hS c)).isSmoothTerm)
    (fun c hc k => (hreg c hc k).1) (fun c hc k X => ((hreg c hc k).2 X).1)
    (fun c _ => (hadd c).isAdapted h1) hN
  refine ⟨Z, hZ, fun c hcZ hc P hP A hA hs hx h => ?_⟩
  have h3 (B) (hB : F.IsConnection B) : P.toFun B = (P₀ + V c).toFun B := hP.toFun_eq (hadd c) hB
  refine (h2 c hc hcZ A hA ⟨hs.isConnection, fun i x => by
    rw [← h3 A hA.1, hs.selfDualCurvature_add]⟩ hx (h.congr h3 ?_)).congr
      (fun B hB => (h3 B hB).symm) (by simp)
  rintro Q ⟨i, hQ⟩
  exact ⟨_, mem_range_self i, (hD i).toFun_eq hQ hA.1⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
