/-
Surfaces of genus greater than one whose labels have an odd product are visible.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Folds
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.HolePairs
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.OddSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StackTail
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.EvenComplexity
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusRemoval
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusTrade

/-!
# Visible surfaces and pairs of holes

Let a twisted space contain a cylinder with pairs of holes along surfaces of genus two.  If copies
of this surface give a number which is not zero, then the numbers grow with the copies.  So every
surface is visible if its labels have an odd product.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsLateSlice.exists_hasGrowth`: the numbers grow.
* `FurtherProofs.PropertyP.SurfaceNeck.isDiscVisible_of_isClosing`: all surfaces are visible.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : SurfaceNeck} {J : K × ℝ → N}
  {a b a' b' : N → ℂ} {q : ℝ × (N → ℂ)} {L : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {v : N → ℍ[ℝ]}

/-- **The numbers grow** with the copies of the surface between the first hole and the others. -/
theorem SurfaceNeck.IsLateSlice.exists_hasGrowth {B : BandedSurface} {R : ℚ}
    (hB : B.neck.HasRate number R) (hR : R ≠ 0) (hK : K.complexity = 2) {H : IsStack a b (q :: L)}
    (hL : (q :: L).Pairwise fun h h' => h.1 < h'.1) (hL0 : L ≠ []) {X : TwistedSpace}
    {j : (H.cylinder hf).piece → X.toPiece} {k : K.piece → (X.relabel swapSigns).toPiece} {s ε : ℝ}
    (h : K.IsLateSlice J hf v H j k s ε) (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I))
    (hLz : ∀ h ∈ L, H.IsPassed hf h.1 h.2 z) (ha : IsCircleMap a') (hb : IsCircleMap b')
    (haa' : IsSquareTimes univ (fun y => a y * q.2 y) a') (hbb' : IsSquareTimes univ b b') :
    ∃ (L' : List (ℝ × (N → ℂ))) (H' : IsStack a' b' L') (j' : (H'.cylinder hf).piece → X.toPiece)
      (hj' : (H'.cylinder hf).IsIn v X j'), L'.map Prod.snd = L.map Prod.snd ∧
        L'.Pairwise (fun h h' => h.1 < h'.1) ∧ HasGrowth (topRate R) fun m =>
          H'.number hf number hj' [] (List.replicate m ⟨z, hJ.isCircleMap hz⟩) := by
  obtain ⟨L', H', m, t, c, hL', hLt', hc, hqt, ht1, hLt, hm, hmv, hmb, hms⟩ := H.exists_tail hL hf
    (hF.contMDiff hJ) (hF.mul_self hJ) ha hb haa' hbb'
  have hj' := h.isIn.comp hm hmv
  refine ⟨L', H', j ∘ m, hj', hL', hLt', ?_⟩
  obtain ⟨m₀, hm₀⟩ := h.exists_number_ne_zero
  have h1 := hasTrades_number.hasGrowth_places isInvariant_number vanishesOnTori_number hB hR hK
    h.isIn_neck.isPart K.isStableFrame.contMDiff_normalField K.isStableFrame.normal_mul_self
    h.isIn_neck.carriesField (h.isConnected.relabel _) (l := []) .nil (by simp) (m := m₀)
    (by rwa [List.append_nil])
  have htc : t - c < t + c := by linarith
  have h0 : 0 ≤ q.1 := (H.hole q List.mem_cons_self).1.1
  have hp : ∀ τ ∈ Ioo (t - c) (t + c), ∀ y, (τ, y) ∈ (H.cylinder hf).part := fun τ hτ y =>
    H.mem_part_of_forall hf (by constructor <;> linarith [hτ.1, hτ.2]) fun h hh _ => by
      rcases List.mem_cons.1 hh with rfl | hh
      · exact (hqt.trans_lt hτ.1).ne'
      · exact (hτ.2.trans_le (hLt h hh)).ne
  have hts : t + c ≤ s - ε := by
    obtain ⟨h', hh'⟩ := List.exists_mem_of_ne_nil L hL0
    exact (hLt h' hh').trans (h.hole_le h' (List.mem_cons_of_mem _ hh'))
  have hT (y : (H.cylinder hf).piece) :
      (((H.cylinder hf).slab htc hp).map h.isIn.isPart).time (j y) =
        (((H.cylinder hf).base y).1 - (t - c)) / (t + c - (t - c)) :=
    h.isIn.isPart.injective.extend_apply _ _ y
  have hT' (y : (H'.cylinder hf).piece) : ((H'.slab hf).map hj'.isPart).time ((j ∘ m) y) =
      (((H'.cylinder hf).base y).1 - -1) / (0 - -1) := hj'.isPart.injective.extend_apply _ _ y
  convert h1 using 2 with r
  rw [List.append_nil, ← h.number_eq hJ hz (hL.imp ne_of_lt) htc hts hp (fun h hh ht => ?_) r]
  · have h2 := isInvariant_number.places_eq_of_slab h.isConnected
      (S := ((H.cylinder hf).slab htc hp).map h.isIn.isPart) (S' := (H'.slab hf).map hj'.isPart)
      (a := 0) (r := 1 / 2) le_rfl (by norm_num) (by norm_num) (fun x => ?_) (fun x hx => ?_)
      (w := List.replicate r ⟨_, ((H.cylinder hf).isAngle_slab htc hp (hJ.isCircleMap hz)).map
        h.isIn.isPart⟩) (w' := (List.replicate r ⟨z, hJ.isCircleMap hz⟩).map (H'.angle hf hj'))
      ?_ (k := 0) (l := []) .nil (by simp [Slab.IsFree]) (by simp [Slab.IsFree])
    · rw [List.append_nil] at h2
      exact congrArg _ h2.symm
    · constructor
      · rintro ⟨y, hy, rfl⟩
        have h3 := congrArg Prod.fst (hmb y hy.2)
        refine ⟨⟨m y, ?_, rfl⟩, ?_⟩
        · constructor <;> nlinarith [hy.1, hy.2]
        · show Slab.time _ (j (m y)) ∈ _
          rw [hT, h3, mem_Ioo, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
          constructor <;> nlinarith [hy.1, hy.2]
      · rintro ⟨⟨y, hy, rfl⟩, h3⟩
        rw [hT, mem_Ioo, div_lt_iff₀ (by linarith)] at h3
        obtain ⟨x, rfl, hx⟩ := hms y ⟨hy.1, by linarith [h3.2]⟩
        exact ⟨x, ⟨(HoledCylinder.base_mem (C := H'.cylinder hf) x).1.1.1, hx⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [hT', Function.comp_apply, hT, hmb y hy.2, show t + c - (t - c) = 2 * c by ring]
      field_simp
      ring
    · rw [List.map_replicate]
      refine List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => ?_⟩
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_replicate, List.getElem_replicate]
      rintro _ ⟨y, hy, rfl⟩
      refine (h.isIn.isPart.injective.extend_apply (fun x => z ((H.cylinder hf).base x).2) 0
        (m y)).trans (Eq.trans ?_ (hj'.isPart.injective.extend_apply
          (fun x => z ((H'.cylinder hf).base x).2) 0 y).symm)
      rw [hmb y hy.2]
  · rcases List.mem_cons.1 hh with rfl | hh
    · linarith
    · exact hLz h hh

/-- The rotation about the plane of `1` and `s` fixes `s`. -/
private theorem sum_mul_normalMatrix {s : ℍ[ℝ]} (hs : s * s = -1) {c : ℂ} (hc : ‖c‖ = 1)
    (j : Fin 3) : ∑ i, ![s.imI, s.imJ, s.imK] i * normalMatrix s c i.succ j.succ =
      ![s.imI, s.imJ, s.imK] j := by
  have h1 := (im_of_mul_self hs).2
  rw [normalMatrix_eq_of hs hc]
  fin_cases j
  · simp [Fin.sum_univ_three]
    linear_combination (1 - c.re) * s.imI * h1
  · simp [Fin.sum_univ_three]
    linear_combination (1 - c.re) * s.imJ * h1
  · simp [Fin.sum_univ_three]
    linear_combination (1 - c.re) * s.imK * h1

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The turned frame gives the fibres of a map which turns along the circles as complex curves. -/
theorem SurfaceNeck.IsTurnedFrame.isNormalField (hF : K.IsTurnedFrame J f v)
    (hJ : IsCircleProduct J) {p : N → K} (hp : ∀ q, p (J q) = q.1) {z : N → ℂ}
    (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) {g : K → ℂ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ s, ‖g s‖ = 1) {k : ℕ} (hk : 0 < k) :
    IsNormalField f (fun x => g (p x) * z x ^ k) v := by
  refine ⟨hF.contMDiff hJ, hF.mul_self hJ, fun y hy => ?_⟩
  obtain ⟨q, rfl⟩ := hJ.surjective y
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
  have h1 : (v (J q)).imI • f 0 (J q) + (v (J q)).imJ • f 1 (J q) + (v (J q)).imK • f 2 (J q) =
      D (0, 1) := by
    let n := fun i => K.normal i q.1
    have hv : ![(v (J q)).imI, (v (J q)).imJ, (v (J q)).imK] = n := by
      rw [hF.field_eq]
      funext i
      fin_cases i <;> rfl
    have h2 : ∑ i, n i • ((K.tangent i q.1, n i) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1) :=
      Prod.ext (Prod.fst_sum.trans (K.isStableFrame.sum_smul q.1))
        (Prod.snd_sum.trans (K.isStableFrame.sum_mul_self q.1))
    let F (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := f i (J q)
    have h3 (i : Fin 3) : D ((K.tangent i q.1, n i) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        ∑ j : Fin 3, normalMatrix (v (J q)) (Complex.exp (q.2 * Complex.I)) i.succ j.succ • F j :=
      hF.mfderiv_eq i q
    have h4 (j : Fin 3) : ∑ i, n i * normalMatrix (v (J q)) (Complex.exp (q.2 * Complex.I)) i.succ
        j.succ = n j := by
      have h5 := sum_mul_normalMatrix (hF.mul_self hJ (J q)) (Complex.norm_exp_ofReal_mul_I q.2) j
      rwa [hv] at h5
    rw [← h2, map_sum]
    simp only [map_smul, h3, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h4]
    exact hv ▸ (Fin.sum_univ_three fun j => n j • F j).symm
  have h2 := hJ.mfderiv_apply hp hz hg hg1 q (k := k)
  rw [hy, mul_one] at h2
  rw [h1]
  refine lt_of_lt_of_eq ?_ (congrArg Complex.im h2).symm
  simpa using hk

/-- Pairs of equal elements. -/
private theorem flatMap_replicate_pair {α : Type*} (x : α) (n : ℕ) :
    ((List.replicate n x).flatMap fun y => [y, y]) = List.replicate (2 * n) x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, mul_add, ih]

/-- **Surfaces whose labels have an odd product are visible.** -/
theorem SurfaceNeck.isDiscVisible_of_isClosing {B : BandedSurface} {R : ℚ}
    (hB : B.neck.HasRate number R) (hR : 0 < R) (hn : ResolvesCrossings number)
    (hn' : HasFourfold number) (hK : K.complexity = 2) (hJ : IsCircleProduct J)
    (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1) {z : N → ℂ}
    (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (hc : PropertyP.IsCrossing K.right K.left)
    (hD : ∀ h, h = z ∨ h = K.right ∘ p * z →
      ∃ (t t' : ℝ) (H : IsStack (K.right ∘ p) (K.left ∘ p * z) [(t, h), (t', h)])
        (X : TwistedSpace) (j : (H.cylinder hf).piece → X.toPiece)
        (k : K.piece → (X.relabel swapSigns).toPiece) (c : ℝ), t < t' ∧ K.IsClosing J hf v H j k c)
    {K' : SurfaceNeck} (hK' : 0 < K'.complexity)
    (hodd : ∃ (o : Manifold.Orientation (𝓡 2) K') (m : ℤ), Odd m ∧
      circlePairing o K'.left K'.right = m) :
    K'.IsDiscVisible ![-1 / 4, 0, 1 / 4] number (topRate R) := by
  obtain ⟨k, hk⟩ := K'.exists_complexity_eq
  have hk1 : 1 ≤ k := by lia
  obtain ⟨o, -⟩ := K.exists_odd
  have hz' := hJ.isCircleMap hz
  have hr' : IsCircleMap (K.right ∘ p) :=
    ⟨K.contMDiff_right.comp (hJ.contMDiff_proj hp), fun _ => K.norm_right _⟩
  have hl' : IsCircleMap (K.left ∘ p * z) :=
    .mul ⟨K.contMDiff_left.comp (hJ.contMDiff_proj hp), fun _ => K.norm_left _⟩ hz'
  have hrefl {F G : N → ℂ} (hFG : ∀ y, F y = G y) : IsSquareTimes univ F G :=
    ⟨fun _ => 1, continuousOn_const, fun y _ => by simp [hFG]⟩
  have hcb : PropertyP.IsCrossing K.right fun s => (K.left ∘ p * z) (J (s, 0)) := by
    simpa [hp, hz] using hc
  obtain ⟨L, H, X, j, κ, s, ε, hL, hLt, h⟩ := SurfaceNeck.exists_isLateSlice_pairs hK hB hR.ne' hJ
    hF hp hz (hrefl fun _ => rfl) (hrefl fun _ => rfl) hcb ⟨hr', hl', by simp⟩ hD
    (w := K.right ∘ p * z :: (List.replicate (k - 1) z ++ K.right ∘ p * z :: List.replicate k z))
    fun h hh => by
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hh
      tauto
  simp only [List.flatMap_cons, List.flatMap_append, flatMap_replicate_pair, List.cons_append,
    List.nil_append] at hL
  obtain ⟨q, L, rfl, hq, hL⟩ := List.map_eq_cons_iff.1 hL
  have hLz : ∀ h ∈ L, H.IsPassed hf h.1 h.2 z := fun h hh => by
    refine hJ.isPassed (u := K.right ∘ p) H hf (hLt.imp ne_of_lt) (fun s t => hz (s, t))
      (fun s t => congrArg K.right (hp (s, t))) hcb (List.mem_cons_of_mem _ hh) ?_ (.inl rfl)
    have h1 : h.2 ∈ L.map Prod.snd := List.mem_map_of_mem hh
    simp only [hL, List.mem_cons, List.mem_append, List.mem_replicate] at h1
    tauto
  have hrr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => K.right s * K.right s :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
      (K.contMDiff_right.prodMk_space K.contMDiff_right)
  have hrr1 (s : K) : ‖K.right s * K.right s‖ = 1 := by rw [norm_mul, K.norm_right, one_mul]
  obtain ⟨L', H', j', hj', hL', hLt', hg⟩ := h.exists_hasGrowth hB hR.ne' hK hLt
    (fun h0 => by simp [h0] at hL) hJ hF hz hLz
    (hJ.isCircleMap_mul hp hz hrr hrr1 (k := 1))
    (hJ.isCircleMap_mul hp hz K.contMDiff_left K.norm_left (k := 1))
    (hrefl fun y => by simp [hq, mul_assoc]) (hrefl fun y => by simp)
  obtain ⟨m, -, hm⟩ := hc.exists_odd K.contMDiff_left K.norm_left o
  have h1 := circlePairing_swap o K.contMDiff_right K.norm_right K.contMDiff_right K.norm_right
  have hK2 : -AlgebraicTopology.eulerCharacteristic K = 2 := hK
  refine hJ.isDiscVisible_of_hasGrowth isInvariant_number hn (hidesFolds isInvariant_number hn')
    vanishesOnTori_number hasBandHoles_number o hp hz hrr hrr1 K.contMDiff_left K.norm_left hc
    (m := m + m) (m' := 0) ?_ ⟨m, rfl⟩ ?_ (by simp) hk1 H' (w := List.replicate k z) ?_ hLt' hf
    (hF.isNormalField hJ hp hz K.contMDiff_right K.norm_right hk1) h.isConnected hj' (P := []) .nil
    (by simp) (F := []) ?_ ?_ hodd
  · rw [circlePairing_mul_left o K.contMDiff_right K.norm_right K.contMDiff_right K.norm_right
      K.contMDiff_left K.norm_left, hm]
    push_cast
    rfl
  · rw [circlePairing_mul_right o K.contMDiff_right K.norm_right K.contMDiff_right K.norm_right
      K.contMDiff_right K.norm_right]
    push_cast
    linarith
  · rw [hL', hL, two_mul k, List.replicate_add]
  · have h2 : topRate R * (-AlgebraicTopology.eulerCharacteristic K : ℤ) / 2 = topRate R := by
      rw [hK2]
      push_cast
      ring
    push_cast at h2
    rwa [h2]
  · rw [hk, hK2, mul_comm]

end FurtherProofs.PropertyP
