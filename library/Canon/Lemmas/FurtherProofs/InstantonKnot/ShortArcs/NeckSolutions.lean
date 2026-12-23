/-
No solutions near the vertices of the projective plane, with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.PinchedOff
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.VertexSolutions

/-!
# Long necks near a vertex

A cylinder and the projective plane are joined along a circle of latitude near a vertex of the
plane.  Then there are no solutions with little energy, also if the metric and the term are changed
on a compact set `K` off the line opposite to the vertex.  On a part `B` of `K` the metric may be
that of a neck of any length, if the solution has nearly no negative charge there.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.exists_eventually_not_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter Manifold MeasureTheory Kirby
open Kirby.ProjectivePlane
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LatitudeSum

open Circuit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  (D : LatitudeSum W) {j : Fin 3}

/-- There is no term on the slices. -/
private theorem liftForm_term_eq_zero (hN : N.term = 0) (B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (y : N.Slice) : liftForm (N.term.toFun B y) = 0 := by
  rw [hN]
  exact PiLp.ext (Fin.cases rfl fun _ => rfl)

/-- Without a term on the slices there is none on the side of the cylinder. -/
private theorem partialTerm_eq_zero_of_mem (hN : N.term = 0) {r : ℝ} (hr : 0 < r) (s c : ℝ)
    {A : M → FormSpace} (hA : F.IsConnection A) {x : M} (hx : x ∈ D.sum.cylinderPart) :
    D.partialTerm r s c A x = 0 := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨B, -, h1, h2⟩ := D.exists_partialTerm_outer hr s c hA hq
  rw [h2, h1, liftForm_term_eq_zero hN]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] in
/-- Connections which are anti-self-dual for some metric have no negative charge. -/
private theorem chargeDensity_nonneg {G : T.Stretch} {A : M → FormSpace} (hA : F.IsConnection A)
    (h : ∀ x m, (F.stretch G).selfDualCurvature (G.components A) m x = 0) (x : M) :
    0 ≤ F.chargeDensity A x := by
  have h1 := F.det_mul_energyDensity G hA x
  have h2 := mul_nonneg (inv_pos.2 (G.det_pos x)).le
    ((F.stretch G).energyDensity_nonneg (G.components A) x)
  simp only [h, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, zero_add] at h1
  linarith

/-- **The term off the neck** is nearly that on the rest of `K`. -/
private theorem exists_setIntegral_le [SigmaCompactSpace M] (hN : N.term = 0) {K Z : Set M}
    (hK : IsCompact K) (hZ : IsCompact Z) (hKZ : K ⊆ Z) :
    ∃ C, (∀ s : ℝ, 0 ≤ latitudeScale s.sigmoid ^ 2 * C) ∧ ∀ (s : ℝ), ∀ r > 0, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ (G : T.Stretch), ∀ B ⊆ K, (∀ x ∉ K, G.toFun x = (D.metric s).toFun x) →
        ∀ A, F.IsConnection A → ∀ q : M → FormSpace, (∀ x ∉ K, q x = D.partialTerm r s c A x) →
          (∀ x (m : Fin 3),
            (F.stretch G).selfDualCurvature (G.components A) m x + q x m.succ = 0) →
          ∫ x in Z \ B, ∑ m : Fin 3, ‖q x m.succ‖ ^ 2 ∂(T.stretch G).volume ≤
            ∫ x in K \ B, ∑ m : Fin 3, ‖q x m.succ‖ ^ 2 ∂(T.stretch G).volume +
              latitudeScale s.sigmoid ^ 2 * C := by
  borelize ProjectivePlane
  obtain ⟨C, h⟩ := D.exists_integral_partialTerm_le
  refine ⟨C, fun s => ?_, fun s r hr c hc G B hB hG A hA q hq hsol => ?_⟩
  · simpa using h s 0 1 1 0 ∅ one_pos ⟨le_rfl, zero_le_one⟩ .empty (empty_disjoint _) (by simp)
      QuaternionBundle.isConnection_zero
  have hf : Continuous fun x => ∑ m : Fin 3, ‖q x m.succ‖ ^ 2 := by
    simp only [fun x m => eq_neg_of_add_eq_zero_right (hsol x m), norm_neg]
    exact QuaternionBundle.continuous_sum_norm_selfDualCurvature_sq
      ((F.isConnection_components G).2 hA)
  have hi {S : Set M} (hS : S ⊆ Z) :
      IntegrableOn (fun x => ∑ m : Fin 3, ‖q x m.succ‖ ^ 2) S (T.stretch G).volume :=
    (hf.continuousOn.integrableOn_compact hZ).mono_set hS
  have hm := hZ.measurableSet.diff hK.measurableSet
  have hm' := hm.diff D.sum.isOpen_cylinderPart.measurableSet
  rw [← sdiff_union_sdiff_cancel hKZ hB, union_comm, setIntegral_union
    (disjoint_left.2 fun x hx hx' => hx'.2 hx.1) hm (hi (sdiff_subset.trans hKZ)) (hi sdiff_subset),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm
      (sdiff_subset (t := D.sum.cylinderPart)) fun x hx => ?_]
  · refine add_le_add le_rfl ((setIntegral_congr_fun hm' fun x hx => ?_).trans_le
      (h s c r G A _ hr hc hm' disjoint_sdiff_left (fun p _ _ hp => hG _ hp.1.2) hA))
    simp only [hq x hx.1.2]
  · have hx' : x ∈ D.sum.cylinderPart := by
      by_contra h
      exact hx.2 ⟨hx.1, h⟩
    simp [hq x hx.1.2, D.partialTerm_eq_zero_of_mem hN hr _ _ hA hx']

/-- **Near a vertex there are no solutions with little energy**, also if the metric and the term are
changed on a compact set `K` off the opposite line, with a neck of any length on a part `B` of it.
There are discs which do not meet the neck. -/
theorem exists_eventually_not_energy_le [ConnectedSpace N.Slice] (hE : Module.finrank ℝ E = 4)
    (hN : N.term.IsRegular) (hN0 : N.term = 0)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hT : ∀ B, N.term.IsCritical B →
      N.bundle.HasTwist (D.sum.tube '' {p | ‖p.2‖ < D.sum.size 2}) B)
    (hj : j ≠ 2) {K L : Set M} (hK : IsCompact K) (hKj : Disjoint K (D.line j))
    (hL : D.HasDiscsOff (D.line j ∪ L)) (b : ℝ) :
    ∃ δ > 0, ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ r > 0, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ (G : T.Stretch) (B : Set M), MeasurableSet B → B ⊆ K ∩ L →
        (∀ x ∉ K, G.toFun x = (D.metric s).toFun x) → (∀ x ∈ K \ B, G.distortion x ≤ b) →
        ∀ A, F.IsConnection A → ∀ q : M → FormSpace, (∀ x ∉ K, q x = D.partialTerm r s c A x) →
          (∀ x (m : Fin 3),
            (F.stretch G).selfDualCurvature (G.components A) m x + q x m.succ = 0) →
          -δ ≤ ∫ x in B, F.chargeDensity A x ∂T.volume →
          ∫ x in K \ B, ∑ m : Fin 3, ‖q x m.succ‖ ^ 2 ∂(T.stretch G).volume ≤ δ →
            ¬ ∀ᶠ R in atTop, W.energy A R ≤ π ^ 2 / 2 := by
  classical
  borelize ProjectivePlane
  by_contra! h
  obtain ⟨U, hU⟩ := (comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ))).exists_antitone_basis
  choose s h hsU using fun n : ℕ =>
    ((h (1 / (n + 1)) (by positivity)).and_eventually (hU.mem n)).exists
  have hs := hU.tendsto hsU
  choose r hr c hc G B hB hBK hG hb A hA q hq hsol hch hqi hAE using h
  have : SigmaCompactSpace M :=
    ⟨⟨fun m => {x | W.time x ≤ m}, fun m => W.isEndSystem.isCompact_le m,
      eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  -- the ends begin after `K`
  obtain ⟨R, hR, hKR⟩ : ∃ R ≥ 0, ∀ x ∈ K, W.time x ≤ R := by
    obtain ⟨R, hR⟩ := (hK.image W.isEndSystem.contMDiff.continuous).bddAbove
    exact ⟨max R 0, le_max_right _ _, fun x hx => (hR (mem_image_of_mem _ hx)).trans
      (le_max_left _ _)⟩
  let W' := QuaternionBundle.Ends.late W hR
  have hcyl {x : M} (hx : 0 < W'.time x) : x ∈ D.sum.cylinderPart ∧ x ∉ K := by
    have hx : R < W.time x := sub_pos.1 hx
    exact ⟨(D.isSplit one_pos 0).mem_cylinderPart (hR.trans_lt hx), fun h => (hKR x h).not_gt hx⟩
  -- the plane is pinched off
  obtain ⟨O, hO, hO', hOj, hOK⟩ := D.exists_isOpen_inner_notMem hj hK hKj
  have hplace {n : ℕ} {x : M} (hx : x ∈ (D.place (s n) hO).target) : x ∉ K :=
    D.sum.inner.right_inv hx.1.1 ▸ hOK _ hx.1.2
  let Q (n : ℕ) (A' : M → FormSpace) : M → FormSpace := if A' = A n then q n else 0
  have he : W'.IsPinchedOff latitudeBundle atTop G Q (fun n => D.place (s n) hO) B
      (chartInv j 0) := by
    refine ⟨fun n => D.exists_isIsometry_place hO hO' fun p hp _ => hG n _ (hOK p hp),
      fun n => D.exists_isCovered_place (s n) hO,
      fun hV => hs.eventually (D.eventually_compl_subset_place hO hO' hOj hj hV),
      fun hx => not_lt.1 fun h => disjoint_left.1 (D.disjoint_place hO) hx (hcyl h).1,
      fun {n x} hx => ?_, fun {n A' x} hA' hx => ?_, hB,
      fun hx => sub_nonpos.2 (hKR _ (hBK _ hx).1),
      fun n => disjoint_left.2 fun x hx hxB => hplace hx (hBK n hxB).1, ?_⟩
    · rw [hG n x (hcyl hx).2]
      obtain ⟨p, hp, rfl⟩ := (hcyl hx).1
      exact (D.isSplit one_pos _).metric_eq_one hp
    · by_cases h : A' = A n
      · rw [show Q n A' = q n from if_pos h]
        rcases hx with hx | hx
        · exact (hq n x (hplace hx)).trans
            (D.partialTerm_place_eq_zero (hr n) _ _ hO hO' (hA n) hx)
        · exact (hq n x (hcyl hx).2).trans
            (D.partialTerm_eq_zero_of_mem hN0 (hr n) _ _ (hA n) (hcyl hx).1)
      · rw [show Q n A' = 0 from if_neg h, Pi.zero_apply]
    obtain ⟨C, hC, h1⟩ := D.exists_setIntegral_le hN0 hK (W'.isEndSystem.isCompact_le 0) fun x hx =>
      sub_nonpos.2 (hKR x hx)
    have hδ (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) + latitudeScale (s n).sigmoid ^ 2 * C :=
      add_nonneg (by positivity) (hC _)
    refine ⟨fun n => 1 / ((n : ℝ) + 1) + latitudeScale (s n).sigmoid ^ 2 * C, ?_,
      fun n A' hA' hsol' => ?_⟩
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
        ((((tendsto_latitudeScale hj).comp (tendsto_comap.comp hs)).pow 2).mul_const C)
    by_cases h : A' = A n
    · subst h
      rw [show Q n (A n) = q n from if_pos rfl]
      exact ⟨(neg_le_neg (le_add_of_nonneg_right (hC _))).trans (hch n),
        (h1 _ _ (hr n) _ (hc n) _ _ ((hBK n).trans inter_subset_left) (hG n) _ (hA n) _ (hq n)
          (hsol n)).trans (add_le_add_left (hqi n) _)⟩
    · have hQ : Q n A' = 0 := if_neg h
      simp only [hQ, Pi.zero_apply, PiLp.zero_apply, add_zero] at hsol' ⊢
      exact ⟨(neg_nonpos.2 (hδ n)).trans (integral_nonneg (chargeDensity_nonneg hA' hsol')),
        by simpa using hδ n⟩
  -- the discs
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (W'.toEnd k).toEnd.Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have hend (k : Fin 1 ⊕ Fin 1) : (W'.toEnd k).IsSliceTermAfter (0 : Perturbation F).toFun 0 := by
    rcases k with k | k <;> exact fun A _ t y _ => (liftForm_term_eq_zero hN0 _ y).symm
  have hfun (k : Fin 1 ⊕ Fin 1) (B) :
      ((Sum.elim (fun _ => N) fun _ => N : Fin 1 ⊕ Fin 1 → _) k).term.function B = 0 := by
    rcases k with k | k <;> exact congrArg (fun S : SliceTerm N.bundle => S.function B) hN0
  obtain ⟨𝓑, h𝓑, h1⟩ := W'.isEndSystem.exists_hasQuietEnds (Φ := W'.toEnd)
    (by rintro (k | k) <;> exact hN) fun V hV hV' =>
      (W.isEndSystem.exists_lt hV (hM V hV hV') R).imp fun x hx => ⟨hx.1, sub_pos.2 hx.2⟩
  obtain ⟨c₀, hc₀, a, h2⟩ := D.exists_discs hE hN hT hL (𝓑 := 𝓑) (R := 1 + R) fun B hB => by
    obtain ⟨x, hx⟩ := h𝓑.exists_eq hB
    refine ⟨x, fun k t y ht => ?_⟩
    have h3 := hx k (t - (W.toEnd k).toEnd.sign * R) y (by
      show 1 < (W.toEnd k).toEnd.sign * (t - (W.toEnd k).toEnd.sign * R)
      rw [mul_sub, ← mul_assoc, (W.toEnd k).toEnd.sign_mul_self, one_mul]
      linarith)
    exact (congrArg (fun t => B ((W.toEnd k).toEnd.map (t, y))) (sub_add_cancel t _)).symm.trans h3
  let p : latitudeFrame.piece (some j) := ⟨chartInv j 0, chartInv_mem_affine j 0⟩
  have h3 := integral_chargeDensity_zero
  have h4 := he.eventually_not_energy_le (p := p) hE (by simp) hasOuterExtension_latitudeFrame
    (h3.trans_lt (by linarith [sq_pos_of_pos Real.pi_pos])) hfun (P := 0)
    ((h1 0 0 hend).mono (singleton_subset_iff.2 hend)) (fun _ _ _ _ => rfl)
    (O := D.freePart (D.line j ∪ L)) (fun L' hL' hL'c => D.isUnpinched_place hO hO' hOj hj hs hL'c
      (disjoint_left.2 fun x hx hx' => (hL' hx).1 (.inl hx')) (b := b) fun n x hx => ?_)
    (fun n => disjoint_left.2 fun x hx hx' => hx.1 (.inr (hBK n hx').2)) hc₀ (a := a) fun t => ?_
  · obtain ⟨n, hn⟩ := h4.exists
    refine hn (A n) (hA n) (fun x m => ?_) ?_
    · rw [show Q n (A n) = q n from if_pos rfl]
      exact hsol n x m
    · filter_upwards [(tendsto_atTop_add_const_right atTop R tendsto_id).eventually (hAE n)]
        with t ht
      rw [h3]
      refine le_of_eq_of_le (congrArg₂ (· - ·) (congrArg (fun S : Set M =>
        ∫ x in S, F.chargeDensity (A n) x ∂T.volume) (ext fun x => ?_)) ?_) ht
      · exact sub_le_iff_le_add (a := W.time x)
      · exact (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hfun k _)).trans
          (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hfun k _)).symm
  · by_cases hxK : x ∈ K
    · exact .inr (hb n x ⟨hxK, fun h => (hL' hx).1 (.inr (hBK n h).2)⟩)
    · exact .inl (hG n x hxK)
  · obtain ⟨T₁, F₁, k, q, h5, h6, h7, h8⟩ := h2 (t + R)
    exact ⟨T₁, F₁, k, q, h5, h6, h7, fun w hw => ⟨fun s => lt_sub_iff_add_lt.2 ((h8 w hw).1 s),
      (h8 w hw).2⟩⟩

end FurtherProofs.InstantonKnot.LatitudeSum
