/-
The charge of solutions with insertions on twisted spaces with long necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.BothHalves
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedCount
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReversedTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionEnergy

/-!
# General position on long necks

Let the data on both halves of twisted spaces with long necks be in general position.  Then the
number of the conditions which hold at a solution on the whole space is at most half the index,
since it is so on both halves for the limits of solutions on longer and longer necks.

## Main results

* `FurtherProofs.PropertyP.IsQuietHalf.eventually_two_mul_card_le`: the number of the conditions
  on a half.
* `FurtherProofs.PropertyP.TwistedHalf.IsRegularData.exists_forall_lt_charge`: the number of the
  conditions on a union.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {ι ι' κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ]
  {C : Insertions e' G ι κ Φ} {C' : Insertions e G ι' κ Φ} {i : OpenPartialHomeomorph L M}
  {f : ι → ι'} {s : L → ℝ} {r T : ℝ} {A : Fin 4 → M → ℍ[ℝ]}

/-- **Points at which conditions hold** for a connection carried to a half. -/
theorem Insertions.IsImage.exists_value_carry_eq_zero (h : C.IsImage i f C')
    (hw : ∀ a, IsTransportWeight (I := I) (C.path a) (C.weight a))
    (hrun : ∀ a k, (C.path a k).RunsIn (C.region a)) (hd : ∀ a, C.domain a ⊆ C.region a)
    (hr : ∀ a, C.region a ⊆ {x | s x ≤ r}) (hrT : r ≤ 2 * T - 1) {K : Finset ι'} {y : ι' → M}
    (hy : ∀ j ∈ K, y j ∈ C'.domain j ∧ C'.value q A y j = 0) :
    ∃ p : ι → L, ∀ a, f a ∈ K →
      p a ∈ C.domain a ∧ C.value q (fun l => carry i s T (A l)) p a = 0 := by
  have h1 : ∀ a, ∃ z, f a ∈ K → z ∈ C.domain a ∧ y (f a) = i z := fun a => by
    by_cases ha : f a ∈ K
    · obtain ⟨z, hz, hz'⟩ := (h.domain_eq a).subset (hy _ ha).1
      exact ⟨z, fun _ => ⟨hz, hz'.symm⟩⟩
    · exact ⟨C.base a, fun h => absurd h ha⟩
  choose p hp using h1
  refine ⟨p, fun a ha => ⟨(hp a ha).1, ?_⟩⟩
  rw [← h.value_eq hw hrun (fun z hz l => (carry_eq ((hr a hz).trans hrT)).symm)
    (hd a (hp a ha).1) (hp a ha).2]
  exact (hy _ ha).2

end Image

section Half

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {κ : Type*}
  {P : Perturbation (I := I) e q} {s τ τ₁ : M → ℝ} {S : SliceTerm hf q}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ}

/-- **The number of the conditions** which hold at solutions on growing parts of a half is at most
half the index of the part before a late slice. -/
theorem IsQuietHalf.eventually_two_mul_card_le (hH : IsQuietHalf he P τ₁ s τ S x R j) {m : κ → ℝ}
    (hS : S.IsSteep x m) {c : ℝ} (hC : IsGenericHalf he P hf x R j C m c) {ν : Type*}
    {l : Ultrafilter ν} {r b : ν → ℝ} {A : ν → Fin 4 → M → ℍ[ℝ]}
    (hA : IsGrowingSolution he P s l r A) (hb : Tendsto b l atTop) (hbr : ∀ᶠ n in l, b n < r n)
    {k₁ : κ} (hk₁ : ∀ ε > 0, ∀ᶠ n in l, IsNearSlice q hf (productForm R j (A n)) (x k₁) (b n) ε)
    {K : Finset ι} {y : ν → ι → M}
    (hy : ∀ n, ∀ i ∈ K, y n i ∈ C.domain i ∧ C.value q (A n) (y n) i = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, 2 * (K.card : ℝ) - δ ≤ 2 * chargeBefore he s (A n) (b n) + m k₁ - c := by
  classical
  obtain ⟨Z, B, k, hZ, hZG, hB, hBK, hBk, hconv, -, hlim⟩ := hH.exists_limit hS hA hb hbr hk₁
  have ht := hH.isTwist
  -- the points converge
  have hy1 : ∀ i, ∃ z, i ∈ K → z ∈ C.domain i ∧ Tendsto (fun n => y n i) l (𝓝 z) := fun i => by
    by_cases hi : i ∈ K
    · obtain ⟨z, hz, hz'⟩ := (hC.isCompact i).ultrafilter_le_nhds (l.map fun n => y n i)
        (le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' fun n =>
          ⟨(hy n i hi).1, congrArg Prod.snd (hy n i hi).2⟩)))
      exact ⟨z, fun _ => ⟨hz.1, hz'⟩⟩
    · exact ⟨C.base i, fun h => absurd h hi⟩
  choose y' hy' using hy1
  -- the conditions which are not lost
  set K' : Finset ι := {i ∈ K | Disjoint (C.region i) Z} with hK'
  have hKK : K' ⊆ K := Finset.filter_subset _ _
  have hgen := hC.two_mul_card_le hB hBK hBk (K := K') (y := y') fun i hi =>
    ⟨(hy' i (hKK hi)).1, hC.isAdmissible.value_eq_zero he hconv hZ.isClosed.isOpen_compl
      ht.norm_eq_one hA.isConnection hB.isConnection (hy' i (hKK hi)).2
      (hC.isAdmissible.domain_subset i (hy' i (hKK hi)).1)
      (subset_compl_iff_disjoint_right.2 (Finset.mem_filter.1 hi).2) fun n => (hy n i (hKK hi)).2⟩
  have hcard : (K.card : ℝ) ≤ K'.card + Z.ncard := by
    have h1 := Finset.card_sdiff_add_card_eq_card hKK
    rcases Z.eq_empty_or_nonempty with h | h
    · simp [hK', h]
    · have h2 := ht.card_lt_ncard hZ h hZG hC.ncard_lt (J := K \ K') fun i hi => by
        simp only [hK', Finset.mem_sdiff, Finset.mem_filter, not_and] at hi
        simpa [not_disjoint_iff, and_comm] using hi.2 hi.1
      exact_mod_cast (by omega : K.card ≤ K'.card + Z.ncard)
  obtain ⟨c₁, -, hc₁⟩ := hlim (δ / 4) (by positivity)
  filter_upwards [hc₁ c₁ le_rfl] with n ⟨v, hv, _, hv'⟩
  rcases hv' with ⟨rfl, hv1, -⟩ | hv1
  · linarith [(abs_le.1 hv1).1]
  · linarith

end Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {ϑ : Type} [Fintype ϑ]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place L.toPiece)} {l' : List (Place R.toPiece)} {a₁ a₂ : ℝ}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ}

/-- **General position on long necks**: the number of the conditions which hold at a solution is at
most half the index. -/
theorem TwistedHalf.IsRegularData.exists_forall_lt_charge [Finite κ] (hS : S.IsNeckSystem V x m)
    (hL : L.IsRegularData S V x m a₁ l P₁ C₁)
    (hR : R.IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) a₂ l' P₂ C₂)
    (hqL : IsQuietHalf L.toPiece.isLocalFrameOn P₁ L.time L.neckTime L.endTime S x A L.neck)
    (hqR : IsQuietHalf R.toPiece.isLocalFrameOn P₂ R.time R.neckTime R.endTime (S.reverse hf')
      (fun k => -x k) (fun y => -A y) R.neck) :
    ∃ T₀, ∀ (X : TwistedSpace) i k σ T P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin l'.length) ϑ ℂ), T₀ ≤ T →
      L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → ∀ B, IsSolution X.isLocalFrameOn P B →
        ∀ (K : Finset (Fin l.length ⊕ Fin l'.length)) y,
          (∀ j ∈ K, y j ∈ C.domain j ∧ C.value pairTwist B y j = 0) →
            2 * (K.card : ℝ) - 1 < 2 * charge X.isLocalFrameOn B - a₁ - a₂ := by
  suffices H : ∀ K : Finset (Fin l.length ⊕ Fin l'.length), ∃ T₀ : ℝ,
      ∀ (X : TwistedSpace) i k σ T P
        (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin l'.length) ϑ ℂ), T₀ ≤ T →
        L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → ∀ B, IsSolution X.isLocalFrameOn P B →
          ∀ y, (∀ j ∈ K, y j ∈ C.domain j ∧ C.value pairTwist B y j = 0) →
            2 * (K.card : ℝ) - 1 < 2 * charge X.isLocalFrameOn B - a₁ - a₂ by
    choose T₀ hT₀ using H
    obtain ⟨T₁, hT₁⟩ := (finite_range T₀).bddAbove
    exact ⟨T₁, fun X i k σ T P C hT h B hB K =>
      hT₀ K X i k σ T P C ((hT₁ (mem_range_self K)).trans hT) h B hB⟩
  intro K
  by_contra! H
  obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
  obtain ⟨r₁, hr₁⟩ := hL.isCountData.exists_region_subset
  obtain ⟨r₂, hr₂⟩ := hR.isCountData.exists_region_subset
  choose X i k σ T P C hT hD B hB y hy hch using fun n : ℕ => H (max n (max 1 (max r₁ r₂)))
  simp only [max_le_iff] at hT
  have hTt : Tendsto T (hyperfilter ℕ) atTop :=
    (tendsto_atTop_mono (fun n => (hT n).1) tendsto_natCast_atTop_atTop).mono_left
      Nat.hyperfilter_le_atTop
  obtain ⟨E, hE⟩ := TwistedHalf.exists_energy_le hqL hqR hβ ((2 * K.card - 1 + a₁ + a₂) / 2)
  obtain ⟨hG₁, hG₂, b, κ₀, ⟨hb₁, hb₂⟩, ⟨hbr₁, hbr₂⟩, hnear, hnear', hsum⟩ :=
    TwistedHalf.exists_slices hqL hqR hTt (fun n => (hD n).isLongNeck)
      (fun n => (hD n).apply_neck) (fun n => (hD n).isCarriedBy_left)
      (fun n => (hD n).isCarriedBy_right) hB fun n => hE (X n) (i n) (k n) (σ n) (T n) (hT n).2.1
        (hD n).isLongNeck (P n) (hD n).isCarriedBy_left (hD n).isCarriedBy_right (B n) (hB n)
        (by linarith [hch n])
  choose p₁ hp₁ using fun n => (hD n).isImage_left.exists_value_carry_eq_zero
    hL.isCountData.isAdmissible.isTransportWeight hL.isCountData.runsIn
    hL.isCountData.isAdmissible.domain_subset hr₁ (T := T n) (by linarith [hT n]) (hy n)
  choose p₂ hp₂ using fun n => (hD n).isImage_right.exists_value_carry_eq_zero
    hR.isCountData.isAdmissible.isTransportWeight hR.isCountData.runsIn
    hR.isCountData.isAdmissible.domain_subset hr₂ (T := T n) (by linarith [hT n]) (hy n)
  have h₁ := hqL.eventually_two_mul_card_le hS.isSteep hL.isGenericHalf hG₁ hb₁ hbr₁ hnear
    (K := K.toLeft) (fun n j hj => hp₁ n j (Finset.mem_toLeft.1 hj)) (δ := 1 / 4) (by norm_num)
  have h₂ := hqR.eventually_two_mul_card_le (hS.isSteep.neg fun _ => S.reverse_toFun_neg _)
    hR.isGenericHalf hG₂ hb₂ hbr₂ hnear'
    (K := K.toRight) (fun n j hj => hp₂ n j (Finset.mem_toRight.1 hj)) (δ := 1 / 4) (by norm_num)
  obtain ⟨n, h3, h4, h5⟩ := (h₁.and (h₂.and hsum)).exists
  have h6 : (K.toLeft.card : ℝ) + K.toRight.card = K.card := by
    exact_mod_cast K.card_toLeft_add_card_toRight
  linarith [hch n]

end FurtherProofs.PropertyP
