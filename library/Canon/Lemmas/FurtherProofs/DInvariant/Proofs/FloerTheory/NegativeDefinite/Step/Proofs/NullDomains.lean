import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.ChernSplice
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.FrameTriple
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopLenses
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance
import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.RankOne
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.SquarePeriodic

/-!
# The null domains of a frame

On the triple of the lower circles, the meridian system and the middle family the lenses of the
bands give at the first top discs of index zero that miss the basepoint, so splicing them changes
neither `μ - 2 n_z` nor the class of the four-manifold: their domains are triply periodic, pair to
zero with everything and have Chern value zero.  Over the rationals they are all the domains
without jump across the last circle of the middle family, as the lower circles and the meridian
system present a rational homology sphere.  So every such domain has Chern value zero on every
class of triangles at the first top.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasTriangleChernPairing_zero_of_eqOn_zero`:
  the zero domain.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasTriangleChernPairing_null`: the
  criterion on a pointed triple.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasTriangleChernPairing_frame_null`: the
  null domains of a frame. -/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

/-- A domain without jumps across the third family of a triple whose first two families have
nondegenerate intersection matrix vanishes off the circles. -/
theorem eqOn_zero_of_boundary_third (hT : IsPointedTriple a b c z)
    (hab : (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0) {R : S → ℤ}
    {ja jb : Fin d → ℤ} (hR : HasPeriodicBoundary a b c z R ja jb 0) :
    ∀ p ∈ offTriple a b c, R p = 0 := by
  have := hT.1.compactSpace
  have hsum : ∑ x, (Sum.elim (fun i => (ja i : ℚ)) fun i => (jb i : ℚ)) x •
      Sum.elim (fun i => circleClass ℚ (circleMap (hT.2.1.1 i)))
        (fun i => circleClass ℚ (circleMap (hT.2.2.1.1 i))) x = 0 := by
    refine LinearMap.ext fun u => ?_
    have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hR) u
    simp only [circleSum, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
      sum_smul_circleClass_apply, LinearMap.zero_apply]
    exact_mod_cast h
  have h0 := Fintype.linearIndependent_iff.1
    (linearIndependent_circleClass_sum hT.2.1 hT.2.2.1 hT.2.2.2.2.1 hab) _ hsum
  obtain rfl : ja = 0 := funext fun i => Int.cast_eq_zero.1 (h0 (Sum.inl i))
  obtain rfl : jb = 0 := funext fun i => Int.cast_eq_zero.1 (h0 (Sum.inr i))
  exact hT.eq_zero_of_boundary_zero hR

variable [Nonempty S] {x θ v : SymmetricProductSpace S d}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the triple is off the curves of a pair. -/
theorem mem_offCurves_second {p : S} (hp : p ∈ offTriple a b c) :
    p ∈ offCurves (range ∘ b) (range ∘ c) := fun h =>
  h.elim (fun h => hp (Or.inl (Or.inr h))) fun h => hp (Or.inr h)

omit [Nonempty S] in
/-- A pointed triple has its basepoint off the circles. -/
theorem mem_offTriple_of_isPointedTriple (hT : IsPointedTriple a b c z) :
    z ∈ offTriple a b c := by
  rintro ((h | h) | h)
  exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]

/-- **A domain that vanishes off the circles has Chern value zero.** -/
theorem hasTriangleChernPairing_zero_of_eqOn_zero (hT : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    {R : S → ℤ} (hR : ∀ p ∈ offTriple a b c, R p = 0) :
    HasTriangleChernPairing z ψ R 0 := by
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple (mem_offTriple_of_isPointedTriple hT)
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex hT.2.1.isCurveFamily
    hT.2.2.1.isCurveFamily hT.2.2.2.1.isCurveFamily hT.2.2.2.2.1.crosses
    hT.2.2.2.2.2.2.1.crosses hT.2.2.2.2.2.1.crosses ψ
  have hid : ∀ R : S → ℤ, (∀ p ∈ offTriple a b c, R p = 0) → IsTranslatedBy ψ ψ R :=
    fun R hR => ⟨0, fun p hp => by
      obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
      obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
      exact ⟨m, hm, by rwa [hR p hp, add_zero, add_zero]⟩⟩
  exact ⟨ψ, ψ, μ - 2 * n, μ - 2 * n, hid R hR, hid (-R) fun p hp => by simp [hR p hp],
    ⟨μ, n, hμ, hn, rfl⟩, ⟨μ, n, hμ, hn, rfl⟩, by ring⟩

/-- **The null domains of a pointed triple.**  Let only the last circles of the second and third
families cross algebraically, let one domain have square not zero, and let as many discs of index
zero of these two families as there are other circles miss the basepoint and have independent
domains.  Then every domain without jump across the last circle of the third family has Chern
value zero on every class of triangles at the corner of the discs. -/
theorem hasTriangleChernPairing_null (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (hab : (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0) {l : Fin d}
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    {P : S → ℤ} {qP : ℤ} (hP : HasIntersectionPairing a b c z P P qP) (hne : qP ≠ 0)
    (φ : {j : Fin d // j ≠ l} → WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
    (f : {j : Fin d // j ≠ l} → S → ℤ)
    (hdom : ∀ i, IsDomain (range ∘ b) (range ∘ c) (φ i) (f i))
    (hidx : ∀ i, IsMaslovIndex (range ∘ b) (range ∘ c) (φ i) 0) (hz : ∀ i, f i z = 0)
    (hind : ∀ w : {j : Fin d // j ≠ l} → ℤ,
      (∀ p ∈ offTriple a b c, ∑ i, w i * f i p = 0) → w = 0)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    {R : S → ℤ} {ja jb jc : Fin d → ℤ} (hR : HasPeriodicBoundary a b c z R ja jb jc)
    (hl : jc l = 0) : HasTriangleChernPairing z ψ R 0 := by
  classical
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hab' := hT.2.2.2.2.1.crosses
  have hac' := hT.2.2.2.2.2.1.crosses
  have hbc' := hT.2.2.2.2.2.2.1.crosses
  have hzT := mem_offTriple_of_isPointedTriple hT
  have hS := hasFreeSides_of_isPointedTriple hT
  have hQ := hT.hasQuadraticIndex hd (x := x) (y := θ) (v := v)
  -- the domains of the discs are triply periodic, and splicing translates by them
  have htr : ∀ i, ∃ R' ja' jb' jc', HasPeriodicBoundary a b c z R' ja' jb' jc' ∧
      IsTranslatedBy ψ (spliceSecond (φ i) ψ) R' ∧ EqOn R' (f i) (offTriple a b c) := by
    intro i
    obtain ⟨R', ⟨ja', jb', jc', hb'⟩, k, hk⟩ :=
      exists_isTranslatedBy_of_vertices ha hb hc z ψ (spliceSecond (φ i) ψ)
    have key : ∀ p ∈ offTriple a b c, R' p + k = f i p := fun p hp => by
      obtain ⟨m, hm, hm'⟩ := hk p hp
      obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
      have e := (existsUnique_isTriangleMultiplicity hpa hpb hpc (spliceSecond (φ i) ψ)).unique hm'
        (isTriangleMultiplicity_spliceSecond hpa hpb hpc
          ((hdom i p (mem_offCurves_second hp) _).2 rfl) hm)
      linarith
    have hk0 : k = 0 := by simpa [hb'.2.1, hz i] using key z hzT
    exact ⟨R', ja', jb', jc', hb', ⟨k, hk⟩, fun p hp => by simpa [hk0] using key p hp⟩
  choose R' ja' jb' jc' hb' ht' he' using htr
  have hR' : ∀ i, IsTriplyPeriodicDomain a b c z (R' i) := fun i => ⟨_, _, _, hb' i⟩
  -- they pair to zero with the domain of nonzero square
  obtain ⟨pa, pb, pc, -, -, -, hPb, -⟩ := id hP
  have hPper : IsTriplyPeriodicDomain a b c z P := ⟨_, _, _, hPb⟩
  have hval : ∀ {U V : S → ℤ} {ua ub uc va vb vc : Fin d → ℤ} {q : ℤ},
      HasPeriodicBoundary a b c z U ua ub uc → HasPeriodicBoundary a b c z V va vb vc →
        HasIntersectionPairing a b c z U V q →
          q = ub l * vc l * algebraicIntersection (b l) (c l) :=
    fun hU hV hq => by
      rw [hq.eq_sum hS hU hV (fun _ _ => rfl) fun _ _ => rfl,
        Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun i _ hi =>
          Finset.sum_eq_zero fun j _ => by rw [hbc i j (Or.inl hi), mul_zero],
        Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hj => by
          rw [hbc l j (Or.inr hj), mul_zero]]
  have hlast : ∀ i, jc' i l = 0 := fun i => by
    obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
    obtain ⟨q, hq⟩ := hPper.exists_intersectionPairing (hR' i)
    obtain ⟨q', hq'⟩ := (hR' i).exists_intersectionPairing hPper
    have e := hQ.pairing_translate hS (ht' i) (hR' i) hPper hq hq' ((hL P hPper _).2 rfl)
      (hasTriangleChernPairing_spliceSecond ha hb hc hab' hbc' hac' hzT (φ i)
        ((hL P hPper _).2 rfl))
    have hsym : q' = q := by
      rw [hval (hb' i) hPb hq']
      exact ((hval (hb' i) hPb (hq.symm hT))).symm
    have h0 : pb l * jc' i l * algebraicIntersection (b l) (c l) = 0 := by
      rw [← hval hPb (hb' i) hq]
      linarith
    rw [hval hPb hPb hP] at hne
    obtain ⟨⟨hpb, -⟩, hA⟩ := (mul_ne_zero_iff.1 hne).imp_left mul_ne_zero_iff.1
    simpa [hpb, hA] using h0
  -- the additive Chern value vanishes on them
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  obtain ⟨L', hadd', -, hq'⟩ := hQ.quadratic ψ
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  have hzero : IsTriplyPeriodicDomain a b c z 0 := by simpa using hPper.combination 0 0 hPper
  have hL0 : ∀ i, L (R' i) = 0 := fun i => by
    obtain ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, e⟩ := (hL (R' i) (hR' i) _).2 rfl
    have hb₂ : HasPeriodicBoundary a b c z (-R' i) (-ja' i) (-jb' i) (-jc' i) := by
      simpa using (hb' i).combination (-1) 0 (hb' i)
    obtain ⟨q, hq⟩ := (hR' i).exists_intersectionPairing (hR' i)
    obtain ⟨q₂, hq₂⟩ := (hR' i).neg.exists_intersectionPairing (hR' i).neg
    obtain rfl : q = 0 := (hval (hb' i) (hb' i) hq).trans (by rw [hlast i]; ring)
    obtain rfl : q₂ = 0 := (hval hb₂ hb₂ hq₂).trans (by simp [hlast i])
    have e₁ := hq' ψ₁ _ _ F F₁ (hR' i) t₁ hq hF f₁
    have e₂ := hq' ψ₂ _ _ F F₂ (hR' i).neg t₂ hq₂ hF f₂
    have hFs : HasShiftedIndex z (spliceSecond (φ i) ψ) F := by
      obtain ⟨ν, m, hν, hm, rfl⟩ := hF
      obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
      exact ⟨0 + ν, f i z + m, Polygon.isTriangleIndex_spliceSecond ha hb hc hab' hbc' hac'
        (hidx i) hν, isTriangleMultiplicity_spliceSecond hza hzb hzc
          ((hdom i z (mem_offCurves_second hzT) _).2 rfl) hm, by rw [hz i]; ring⟩
    have e₀ := hq' _ _ _ F F (hR' i) (ht' i) hq hF hFs
    have hneg := hadd' (R' i) (-R' i) (hR' i) (hR' i).neg
    have h00 := hadd' 0 0 hzero hzero
    rw [add_zero] at h00
    rw [add_neg_cancel] at hneg
    linarith
  let W : AddSubgroup (S → ℤ) :=
    { carrier := {U | IsTriplyPeriodicDomain a b c z U}
      add_mem' := IsTriplyPeriodicDomain.add
      zero_mem' := hzero
      neg_mem' := IsTriplyPeriodicDomain.neg }
  let LW : W →+ ℤ := AddMonoidHom.mk' (fun U => L U.1) fun U V => hadd _ _ U.2 V.2
  -- over the rationals they are all the domains without jump across the last circle
  have hzc : ∀ w : {j : Fin d // j ≠ l} → ℤ,
      (∀ j : {j : Fin d // j ≠ l}, ∑ i, w i * jc' i j.1 = 0) → w = 0 := fun w hw => by
    refine hind w fun p hp => ?_
    rw [Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (he' i hp).symm]
    refine eqOn_zero_of_boundary_third hT hab (ja := fun j => ∑ i, w i * ja' i j)
      (jb := fun j => ∑ i, w i * jb' i j) (R := fun q => ∑ i, w i * R' i q) ?_ p hp
    have h := HasPeriodicBoundary.sum w hb'
    rwa [show (fun j => ∑ i, w i * jc' i j) = 0 from funext fun j => by
      by_cases hj : j = l
      · simp [hj, hlast]
      · exact hw ⟨j, hj⟩] at h
  obtain ⟨k, w, hk, hrel⟩ : ∃ (k : ℤ) (w : {j : Fin d // j ≠ l} → ℤ), k ≠ 0 ∧
      ∀ j, k * jc j = ∑ i, w i * jc' i j := by
    let u : Option {j : Fin d // j ≠ l} → {j : Fin d // j ≠ l} → ℤ :=
      fun o j => o.elim (jc j.1) fun i => jc' i j.1
    have hnot : ¬ LinearIndependent ℤ u := fun h => by
      have := h.fintype_card_le_finrank
      rw [Fintype.card_option, Module.finrank_pi] at this
      omega
    obtain ⟨g, hg, o, ho⟩ := Fintype.not_linearIndependent_iff.1 hnot
    have hg' : ∀ j : {j : Fin d // j ≠ l},
        g none * jc j.1 + ∑ i, g (some i) * jc' i j.1 = 0 := fun j => by
      have := congrFun hg j
      simpa [u, Fintype.sum_option, Finset.sum_apply] using this
    have hn : g none ≠ 0 := fun h0 => by
      have hs := hzc (fun i => g (some i)) fun j => by
        simpa [h0] using hg' j
      cases o with
      | none => exact ho h0
      | some i => exact ho (congrFun hs i)
    refine ⟨g none, fun i => -g (some i), hn, fun j => ?_⟩
    by_cases hj : j = l
    · simp [hj, hl, hlast]
    · have := hg' ⟨j, hj⟩
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
  have hsum : IsTriplyPeriodicDomain a b c z (∑ i, w i • R' i) :=
    W.sum_mem fun i _ => W.zsmul_mem (show R' i ∈ W from hR' i) (w i)
  have heq : EqOn (k • R) (∑ i, w i • R' i) (offTriple a b c) := fun p hp => by
    have h := eqOn_zero_of_boundary_third hT hab
      (ja := k • ja + (-1) • fun j => ∑ i, w i * ja' i j)
      (jb := k • jb + (-1) • fun j => ∑ i, w i * jb' i j) (R := k • R + (-1) •
        (fun q => ∑ i, w i * R' i q : S → ℤ)) (by
        have h := hR.combination k (-1) (HasPeriodicBoundary.sum w hb')
        rwa [show (k • jc + (-1) • fun j => ∑ i, w i * jc' i j) = 0 from funext fun j => by
          simp [hrel j]] at h) p hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, Finset.sum_apply] at h ⊢
    linarith
  have hRW : R ∈ W := ⟨_, _, _, hR⟩
  have hkL : k * L R = 0 := by
    have e : LW (k • ⟨R, hRW⟩) = LW (∑ i, w i • (⟨R' i, hR' i⟩ : W)) :=
      hcongr _ _ (W.zsmul_mem hRW k) ((∑ i, w i • (⟨R' i, hR' i⟩ : W)).2)
        (by simpa [AddSubgroup.val_finsetSum] using heq)
    rw [map_zsmul, map_sum, Finset.sum_eq_zero (fun i _ => by
      rw [map_zsmul, show LW ⟨R' i, hR' i⟩ = 0 from hL0 i, zsmul_zero]), smul_eq_mul] at e
    exact e
  exact (hL R ⟨_, _, _, hR⟩ 0).2 ((mul_eq_zero.1 hkL).resolve_left hk).symm

omit [Nonempty S] in
/-- Just above the core, where the sine is one, every band has a point off the three families. -/
theorem exists_band_mem_offTriple {t : ℕ} {ε : ℝ} (F : TriangleFrame S t) (hε : 0 < ε)
    (hlt : ε < 1 / 2) (hr : ε ≤ F.radius) (i : Fin t) : ∃ y : ℝ, 0 < y ∧ y < ε ∧
      F.band i (π / 2, y) ∈ offTriple F.lower F.meridianSystem
        (F.middleSystem hε (by linarith)) := by
  have hcl : IsClosed (circleSet F.lower) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (F.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed
  have hmem : F.band i (π / 2, 0) ∉ circleSet F.lower :=
    F.lower_avoids_phases i _ (Or.inr (Or.inl Real.cos_pi_div_two))
  have hcont : Continuous fun y : ℝ => F.band i (π / 2, y) :=
    (F.isBand i).contMDiff.continuous.comp (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage hcont) 0 hmem
  refine ⟨min δ ε / 2, by positivity, by linarith [min_le_right δ ε, hε], ?_⟩
  set y := min δ ε / 2 with hy_def
  have hy0 : 0 < y := by positivity
  have hy : y < ε := by linarith [min_le_right δ ε, hy_def]
  have hy1 : |((π / 2 : ℝ), y).2| < 1 := by rw [abs_of_pos hy0]; linarith
  have key : ∀ j (s h : ℝ), |h| < 1 → F.band j (s, h) = F.band i (π / 2, y) →
      j = i ∧ h = y ∧ Real.sin s = 1 := fun j s h hh e => by
    obtain rfl := F.band_disjoint j i (s, h) _ hh hy1 e
    obtain ⟨h2, m, hm⟩ := (F.isBand j).injective (s, h) _ hh hy1 e
    refine ⟨rfl, h2, ?_⟩
    simp only at hm
    rw [show s = π / 2 + m * (2 * π) by linarith, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  rintro ((h | h) | h)
  · refine hball ?_ h
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]
    linarith [min_le_left δ ε, hy_def]
  · rw [circleSet_meridianSystem] at h
    rcases h with h | ⟨u, e⟩
    · obtain ⟨j, s, e⟩ := mem_iUnion.1 h
      exact hy0.ne (key j s 0 (by simp) e).2.1
    · exact F.band_ne_torus i _ hy1 _
        (mem_cross.2 (Or.inl ⟨0, by simpa using F.radius_pos⟩)) e.symm
  · rw [circleSet_middleSystem] at h
    rcases h with h | ⟨u, e⟩
    · obtain ⟨j, s, e⟩ := mem_iUnion.1 h
      obtain ⟨-, e2, hs⟩ := key j s _ (by
        rw [abs_mul, abs_of_pos hε]
        nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]) e
      rw [hs, mul_one] at e2
      linarith
    · exact F.band_ne_torus i _ hy1 _ (diagonalHeight_mem_cross (by norm_num) (by norm_num) hε
        (by linarith) (by norm_num) (by norm_num) hr u) e.symm

variable [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **The null domains of a frame** have Chern value zero on every class of triangles at the first
top. -/
theorem hasTriangleChernPairing_frame_null (hs : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε16 : ε < 1 / 16) (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hab : (Matrix.of fun i j => algebraicIntersection (F.lower i) (F.meridianSystem j)).det ≠ 0)
    {P : S → ℤ} {qP : ℤ}
    (hP : HasIntersectionPairing F.lower F.meridianSystem (F.middleSystem hε hε') F.base P P qP)
    (hne : qP ≠ 0) {x v : SymmetricProductSpace S (t + 1)}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.lower))
      (HeegaardFloer.torus (range ∘ F.meridianSystem))
      (HeegaardFloer.torus (range ∘ F.middleSystem hε hε')) x (F.topFirst ε) v)
    {R : S → ℤ} {ja jb jc : Fin (t + 1) → ℤ}
    (hR : HasPeriodicBoundary F.lower F.meridianSystem (F.middleSystem hε hε') F.base R ja jb jc)
    (hl : jc (Fin.last t) = 0) : HasTriangleChernPairing F.base ψ R 0 := by
  classical
  have hT := isPointedTriple_frame hs hS hc
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    obtain rfl : jc = 0 :=
      funext fun j => (congrArg jc (Fin.ext (by simp) : j = Fin.last 0)).trans hl
    exact hasTriangleChernPairing_zero_of_eqOn_zero hT ψ
      (eqOn_zero_of_boundary_third hT hab hR)
  choose φ f hdom hidx hzero hband _hoff using fun i : {j : Fin (t + 1) // j ≠ Fin.last t} =>
    hs.exists_periodicClass_topFirst hε16 hεr hS hc fun k => if k.castSucc = i.1 then 1 else 0
  refine hasTriangleChernPairing_null hT (Nat.succ_le_succ ht) hab (l := Fin.last t)
    (fun i j => algebraicIntersection_meridian_middle_eq_zero F hε hs.lt_half hs.le_radius)
    hP hne φ f hdom hidx hzero (fun w hw => funext fun ⟨j, hj⟩ => ?_) ψ hR hl
  obtain ⟨k, rfl⟩ : ∃ k : Fin t, k.castSucc = j := ⟨j.castPred hj, Fin.castSucc_castPred j hj⟩
  obtain ⟨y, hy0, hy, hy'⟩ := exists_band_mem_offTriple F hε hs.lt_half hs.le_radius k
  have h := hw _ hy'
  rw [Finset.sum_eq_single_of_mem ⟨k.castSucc, hj⟩ (Finset.mem_univ _) fun i _ hi => by
      rw [hband i k _ _ (by rw [abs_of_pos hy0]; linarith),
        if_pos (by rw [Real.sin_pi_div_two, mul_one]; exact ⟨hy0, hy⟩),
        if_neg fun e => hi (Subtype.ext e.symm), mul_zero],
    hband _ k _ _ (by rw [abs_of_pos hy0]; linarith),
    if_pos (by rw [Real.sin_pi_div_two, mul_one]; exact ⟨hy0, hy⟩), if_pos rfl, mul_one] at h
  exact h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
