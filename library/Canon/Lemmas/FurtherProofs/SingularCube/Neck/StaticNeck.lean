/-
Necks in the cylinders over hosts exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EvenSlice
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CollarSlice
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InnerPlace
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.OverBall
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.StillHost
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.StillPlace
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CommonCoefficients
import Canon.Lemmas.FurtherProofs.SplitCircles.Floer

/-!
# Static necks

In the cylinder over a slice which contains the place of the changes of a crossing, a neck goes
round this place.  If the neck meets the link in the ball in small circles, then it is a slice over
split circles.

## Main definition

* `FurtherProofs.SingularCube.IsNeckPicture K ε P A`: links in the ball.

## Main result

* `FurtherProofs.SingularCube.exists_isInnerNeck_of_isNeckPicture`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonKnot.Join (IsCut)
open Orbifold OrbifoldSpace SkeinTriangle SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The link `P` in the ball consists of rays near the boundary.  The neck with the slope `K` at the
scale `ε` meets it in small circles with the centres `A`, up to a diffeomorphism. -/
structure IsNeckPicture (K ε : ℝ) (P : Set (EuclideanSpace ℝ (Fin 3))) (A : Set ℝ) : Prop where
  isStillNearNeck : IsStillNearNeck {x : ℝ × EuclideanSpace ℝ (Fin 3) | x.2 ∈ P}
  exists_diffeomorph : ∃ (r R : ℝ) (g : ℝ × ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)),
    IsRow A r R ∧ IsRowBump A r R g ∧ R < 1 ∧
      (∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2) ∧
      (∀ x, 4 ≤ ‖x‖ → ψ x = x) ∧
      ∀ x, ‖x‖ < 4 → ((ballPoint K (ψ x)).2 ∈ P ↔ x 2 = 0 ∧ g (ε * x 1, ε * x 0) = 1)

/-- The inner part of the place lies inside of the neck. -/
private theorem exists_isClosed {K ε : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)}
    {f : ℝ × (Circle × ℂ) → ℝ} (hj : IsNeckMap K ε j f) (hK : 0 < K)
    (hK' : K ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) : ∃ B : Set (ℝ × (Circle × ℂ)),
      IsClosed B ∧ (∀ p ∈ B, f p < 0) ∧ Icc (-1) 1 ×ˢ innerPlace (√3 * ε) ⊆ B := by
  set e := √3 * ε with he
  have he0 : 0 < e := by positivity
  let T : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ^ 2 + p 2 ^ 2 ≤ 2 ∧ -e⁻¹ ≤ p 1 ∧ p 1 ≤ 2}
  have hT : IsCompact T := by
    refine (isCompact_closedBall 0 (3 + e⁻¹)).of_isClosed_subset ?_ fun p hp => ?_
    · exact .and (isClosed_le (by fun_prop) continuous_const)
        (.and (isClosed_le continuous_const (by fun_prop))
          (isClosed_le (by fun_prop) continuous_const))
    · have h1 : 0 < e⁻¹ := inv_pos.2 he0
      have h2 : p 1 ^ 2 ≤ (2 + e⁻¹) ^ 2 := sq_le_sq' (by linarith [hp.2.1]) (by linarith [hp.2.2])
      refine mem_closedBall_zero_iff.2 (le_of_sq_le_sq ?_ (by positivity))
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      nlinarith [hp.1]
  have hc : Continuous (tonguePoint e) := by
    rw [← funext (tonguePoint_smul e)]
    exact contMDiff_tonguePoint.continuous.comp (continuous_const_smul e)
  refine ⟨Icc (-1) 1 ×ˢ ({x | ‖x.2‖ ≤ 9 / 10} ∪ tonguePoint e '' T), isClosed_Icc.prod
    ((isClosed_le (by fun_prop) continuous_const).union (hT.image hc).isClosed), ?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hx | ⟨p, hp, rfl⟩⟩ <;> have ht2 : t ^ 2 ≤ 1 ^ 2 := sq_le_sq' ht.1 ht.2
    · refine hj.neg_of_sq_lt _ ?_
      have hx : ‖x.2‖ ≤ 9 / 10 := hx
      have h1 : (ε * t) ^ 2 ≤ (1 / 100) ^ 2 * 1 ^ 2 := by
        rw [mul_pow]
        gcongr
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      show (ε * t) ^ 2 + ‖x.2‖ ^ 2 < 1
      linarith
    · have h1 : tonguePoint e p = tonguePoint ε !₂[√3 * p 0, √3 * p 1, √3 * p 2] := by
        rw [← tonguePoint_smul, ← tonguePoint_smul ε]
        congr 1
        ext i
        fin_cases i <;> simp [he] <;> ring
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h4 : ‖!₂[t, √3 * p 0, √3 * p 2]‖ ^ 2 ≤ 7 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        show t ^ 2 + (√3 * p 0) ^ 2 + (√3 * p 2) ^ 2 ≤ 7
        rw [mul_pow, mul_pow, h3]
        linarith [hp.1]
      have h5 : K * (√3 * p 1) < 2 := by
        have h6 : √3 * p 1 ≤ √3 * 2 := by
          gcongr
          exact hp.2.2
        have h7 : √3 < 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < 4) |>.trans_eq
          (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
        rcases le_or_gt (√3 * p 1) 0 with h8 | h8
        · nlinarith
        · nlinarith
      rw [h1]
      exact hj.neg_of_lt !₂[t, √3 * p 0, √3 * p 2] (√3 * p 1)
        (le_of_sq_le_sq (by linarith) (by norm_num)) (by linarith)
  · rintro ⟨t, x⟩ ⟨ht, hx | ⟨p, hp, rfl⟩⟩
    · exact ⟨ht, .inl (show ‖x.2‖ < 9 / 10 from hx).le⟩
    · rcases le_or_gt (-e⁻¹) (p 1) with h1 | h1
      · exact ⟨ht, .inr ⟨p, ⟨hp.1.le, h1, hp.2.le⟩, rfl⟩⟩
      · refine ⟨ht, .inl ?_⟩
        show ‖(tonguePoint e p).2‖ ≤ 9 / 10
        have h2 : e * p 1 < e * -e⁻¹ := by gcongr
        rw [mul_neg, mul_inv_cancel₀ he0.ne'] at h2
        have h3 : Real.exp (1 / 2 + (e • p) 1) ≤ Real.exp (-(1 / 2)) :=
          Real.exp_le_exp.2 (by rw [PiLp.smul_apply, smul_eq_mul]; linarith)
        rw [← tonguePoint_smul, norm_tonguePoint]
        refine h3.trans ?_
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])

/-- A smooth time with values between `-β` and `β`. -/
private theorem exists_time {s β : ℝ} (hs : 0 < s) (hsβ : s < β) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ t, 0 < deriv θ t) ∧ (∀ t, θ t ∈ Ioo (-β) β) ∧ θ 0 = 0 ∧ Icc (-s) s ⊆ θ '' Icc (-1) 1 := by
  have hβ : 0 < β := hs.trans hsβ
  have hpi := Real.pi_pos
  have h1 : Real.pi * s / (2 * β) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hL := Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) h1
  set L := Real.tan (Real.pi * s / (2 * β)) with hLdef
  have h2 : Real.arctan L = Real.pi * s / (2 * β) :=
    Real.arctan_tan (by linarith [show 0 < Real.pi * s / (2 * β) by positivity]) h1
  have hc : 0 < 2 * β / Real.pi := by positivity
  have h3 : 2 * β / Real.pi * (Real.pi / 2) = β := by field_simp
  have h4 : 2 * β / Real.pi * (Real.pi * s / (2 * β)) = s := by field_simp
  have hθ : ContDiff ℝ ∞ fun t : ℝ => 2 * β / Real.pi * Real.arctan (L * t) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))
  refine ⟨fun t => 2 * β / Real.pi * Real.arctan (L * t), hθ, fun t => ?_, fun t => ⟨?_, ?_⟩,
    by simp, ?_⟩
  · refine lt_of_lt_of_eq ?_
      (((hasDerivAt_id t).const_mul L).arctan.const_mul (2 * β / Real.pi)).deriv.symm
    positivity
  · have := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan (L * t)) hc
    linarith
  · have := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (L * t)) hc
    linarith
  · have h5 := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hθ.continuous.continuousOn
    simp only [mul_neg, mul_one, Real.arctan_neg, h2, h4] at h5
    exact h5

/-- Data of instanton homology for a bundle over split circles, with even degrees. -/
private theorem exists_isEven {D : SliceDatum (𝓡 3)} (hD : IsSplitSlice D) {A : Set ℝ} {r R : ℝ}
    {k : ℝ × ℝ × ℝ → RegularPart (𝓡 3) D.Slice} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hA : IsRow A r R) (h : D.bundle.IsSplit (discs A r) k U) :
    ∃ (J : FloerSlice) (T : letI := borel D.Slice; haveI : BorelSpace D.Slice := ⟨rfl⟩;
        SliceTerm D.bundle) (e : J.Generator ≃ Set ↥(A ∩ Ico 0 (2 * Real.pi))),
      J.datum = { Slice := D.Slice, frame := D.frame, bundle := D.bundle, term := T } ∧ J.IsEven ∧
        ∀ d : J.Generator → ZMod 4, J.datum.IsIndexDegree d → ∀ x y,
          d x - d y = 2 * (((e x).ncard : ZMod 4) + (e y).ncard) := by
  have := hD.connectedSpace
  have := hD.isInvolutive
  obtain ⟨w, hw, hw0⟩ := hD.exists_ne_zero
  obtain ⟨N, T, s, hN, hs⟩ := h.exists_floerSlice hA hD.isSlight hw hw0
  obtain ⟨δ, hδ⟩ := N.datum.exists_isIndexDegree N.isRegular N.isLocallyDouble.hasIndexStep dvd_rfl
  obtain ⟨J, hJ, hJe⟩ := N.exists_isEven hδ fun x y => ⟨_, hs δ hδ x y⟩
  have key (P : SliceDatum (𝓡 3)) (hP : P = N.datum) :
      ∃ e : P.CriticalClass ≃ Set ↥(A ∩ Ico 0 (2 * Real.pi)), ∀ d : P.CriticalClass → ZMod 4,
        P.IsIndexDegree d → ∀ x y, d x - d y = 2 * (((e x).ncard : ZMod 4) + (e y).ncard) := by
    subst hP
    exact ⟨s, hs⟩
  obtain ⟨e, he⟩ := key J.datum hJ
  exact ⟨J, T, e, hJ.trans hN, hJe, he⟩

/-- **Static necks exist.**  In the cylinder over a host a neck goes round the core and the ball,
where the link is `P`.  It lies over the set `O`, and from the time `-s` to the time `s` its inside
contains the inner part of the place. -/
theorem exists_isInnerNeck_of_isNeckPicture {K : ℝ} (hK : 0 < K) (hK2 : K ≤ 1 / 2) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {N : FloerSlice}
        {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : N.Space ≃ₜ Y}
        {Ψ : Circle × ℂ → Y}, IsHost N.bundle S C q (√3 * ε) m Ψ →
      ∀ {P : Set (EuclideanSpace ℝ (Fin 3))} {A : Set ℝ}, IsNeckPicture K ε P A →
        (∀ p, ‖p‖ ≤ m → (Ψ (tonguePoint (√3 * ε) p) ∈ C.zeros ↔ p ∈ P)) →
      ∀ {O : Set (Circle × ℂ)}, IsOpen O → place (√3 * ε) m ⊆ O → ∀ {s β : ℝ}, 0 < s → s < β →
        ∃ (J : FloerSlice) (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space))
          (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (f : ℝ × N.Space → ℝ) (δ : ℝ)
          (e : J.Generator ≃ Set ↥(A ∩ Ico 0 (2 * Real.pi))),
          IsInnerNeck N J c n f β δ ∧ J.IsEven ∧
          (∀ d : J.Generator → ZMod 4, J.datum.IsIndexDegree d → ∀ x y,
            d x - d y = 2 * (((e x).ncard : ZMod 4) + (e y).ncard)) ∧
          (∀ t z, q z ∉ Ψ '' O → 1 ≤ f (t, z)) ∧
          ∀ x ∈ innerPlace (√3 * ε), ∀ t, |t| ≤ s → f (t, q.symm (Ψ x)) ≤ -1 := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_isNeckMap hK (by linarith : K ≤ 1)
  have hm₀ : 5 ≤ 27 / K ^ 2 + 6 := by linarith [show 0 < 27 / K ^ 2 by positivity]
  refine ⟨27 / K ^ 2 + 6, hm₀, fun m hm => ?_⟩
  have hm5 : 5 ≤ m := hm₀.trans hm
  refine ⟨min ε₁ (min (1 / 100) (min (K / 32) (1 / (4 * √3 * m)))), by positivity, fun ε hε h => ?_⟩
  simp only [le_min_iff] at h
  obtain ⟨hε', hε100, hεK, hεm⟩ := h
  replace hεm : 2 * (√3 * ε) * m < 1 := by
    rw [le_div_iff₀ (by positivity)] at hεm
    linarith
  obtain ⟨j, f, hj⟩ := h1 ε hε hε'
  have hKm : 27 / K ^ 2 + 6 ≤ m ^ 2 := by nlinarith
  intro Y _ _ _ _ _ N S C q Ψ hΨ P A hPA hP O hO hpO s β hs hsβ
  obtain ⟨r, r', g, ψ, hA, hg, hr', hg', hψ, hψP⟩ := hPA.exists_diffeomorph
  -- a compact set around the inside and a closed set in the inside
  have hin := hj.isCompact hK hε
  obtain ⟨L, hL, hinL, hLO⟩ := exists_compact_between (hin.image continuous_snd) hO (by
    rintro _ ⟨p, hp, rfl⟩
    exact hpO (hj.snd_mem_place hK hK2 hm5 hKm hp))
  obtain ⟨B, hB, hBf, hBp⟩ := exists_isClosed hj hK hK2 hε hε100
  have hS := hΨ.isPlaceSurface hP (by positivity) hm5 hεm
  obtain ⟨c, -, hc, -, hcO, -⟩ := hS.exists_isNeckCollar hm5 hε hK hK2 hPA.isStillNearNeck hKm hj
    hε100 hg hr' hg' ψ hψ hψP (O := {p | p.2 ∈ interior L} ∩ Bᶜ)
    ((isOpen_interior.preimage continuous_snd).inter hB.isOpen_compl) (by
      rintro _ ⟨u, rfl⟩
      have h2 : f (j u) = 0 := hj.preimage_zero.ge (mem_range_self u)
      exact ⟨hinL ⟨_, h2.le, rfl⟩, fun h3 => (hBf _ h3).ne h2⟩)
    isClosed_empty (empty_subset _) fun _ _ _ h => h.elim
  obtain ⟨θ, hθ, hθ', hθβ, hθ0, hθs⟩ := exists_time hs hsβ
  have hsnd (p : ℝ × Y) : Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) Prod.snd p) := fun v => by
    rw [mfderiv_snd]
    exact ⟨(0, v), rfl⟩
  obtain ⟨R, G, i, his, hi, hiG, hG⟩ := hΨ.exists_isHostChange hsnd
  obtain ⟨δ₀, hδ₀, h2⟩ := (hG (-β) β).exists_sliceDatum hε hm5 hεm hΨ hj hA hg hr' hc
    (θ := fun p => θ p.1) (hθ.contMDiff.comp contMDiff_fst) (fun t _ => hθ' t)
    (fun p => ⟨by linarith [(hθβ p.1).1], by linarith [(hθβ p.1).2]⟩)
    (fun p i hp h3 => (hcO p hp).2 i h3) hK hK2 hKm (by linarith) hε100 hg' hS.isConformalAt
    fun p hp hpm h0 => hPA.isStillNearNeck.sq_le (s := 0) (by nlinarith) ((hP p hpm).1 h0)
  set κ := min δ₀ (1 / 2) with hκ
  obtain ⟨D, a, k, U, c', n, hD, hD', h2⟩ :=
    h2 1 κ one_pos (by positivity) ((mul_one _).trans_le (min_le_left _ _))
  obtain ⟨J, T, e, hJ, hJe, hJd⟩ := exists_isEven hD' hA hD
  obtain ⟨a, c', n, hc's, hc'e, hc'p, hn, hn'⟩ : ∃ (a : J.Space ≃ₜ Circle × S2)
      (c' : OpenPartialHomeomorph (ℝ × J.Space) (ConeManifold (C.comap contMDiff_snd hsnd)))
      (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), c'.source = Ioo (-1) 1 ×ˢ univ ∧
        (∀ p ∈ c'.source, c' p = (θ (c (κ * p.1, a p.2)).1, Ψ (c (κ * p.1, a p.2)).2)) ∧
          J.datum.frame.cylinder.IsPositive R c' ∧ (∀ x p q, n x (p * q) = n x p * n x q) ∧
            J.datum.bundle.cylinder.IsCovered G.toMetricBundle c' n := by
    have key (D' : SliceDatum (𝓡 3)) (h : D' =
        { Slice := D.Slice, frame := D.frame, bundle := D.bundle, term := T }) :
        ∃ (a : D'.Slice ≃ₜ Circle × S2)
          (c' : OpenPartialHomeomorph (ℝ × D'.Slice) (ConeManifold (C.comap contMDiff_snd hsnd)))
          (n : ℝ × D'.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), c'.source = Ioo (-1) 1 ×ˢ univ ∧
            (∀ p ∈ c'.source, c' p = (θ (c (κ * p.1, a p.2)).1, Ψ (c (κ * p.1, a p.2)).2)) ∧
              D'.frame.cylinder.IsPositive R c' ∧ (∀ x p q, n x (p * q) = n x p * n x q) ∧
                D'.bundle.cylinder.IsCovered G.toMetricBundle c' n := by
      subst h
      exact ⟨a, c', n, h2⟩
    exact key J.datum hJ
  -- the neck in the cylinder
  let μ (p : ℝ × (Circle × ℂ)) : ℝ × N.Space := (θ p.1, q.symm (Ψ p.2))
  have hμ : Topology.IsOpenEmbedding μ := by
    obtain ⟨τ, hτs, -, hτ, -⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
      hθ.contDiffOn fun t _ => hθ' t
    exact (hτ ▸ τ.isOpenEmbedding hτs : Topology.IsOpenEmbedding θ).prodMap
      (q.symm.isOpenEmbedding.comp
        (hΨ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hΨ.injective))
  have hiμ (p) : i (μ p) = (θ p.1, Ψ p.2) := by
    rw [hi]
    exact Prod.ext rfl (q.apply_symm_apply _)
  have hit : i.target = univ := eq_univ_of_forall fun y => by
    have h4 := i.map_source (his.ge (mem_univ (y.1, q.symm y.2)))
    rw [hi] at h4
    exact (congrArg (fun z => (y.1, z) ∈ i.target) (q.apply_symm_apply y.2)).mp h4
  let c₁ : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space) := c'.trans i.symm
  have hc₁s : c₁.source = Ioo (-1) 1 ×ˢ univ := by simp [c₁, hc's, hit]
  have hc₁ {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y : J.Space) : c₁ (t, y) = μ (c (κ * t, a y)) := by
    show i.symm (c' (t, y)) = _
    rw [hc'e _ (hc's.ge ⟨ht, trivial⟩), ← hiμ]
    exact i.left_inv (his.ge trivial)
  have hκ0 : 0 < κ := by positivity
  have hκt {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : κ * t ∈ Ioo (-1 : ℝ) 1 := by
    have h4 : κ ≤ 1 / 2 := min_le_right _ _
    constructor <;> nlinarith [ht.1, ht.2]
  have hcf {p : ℝ × (Circle × S2)} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) : f (c p) ≤ 0 ↔ p.1 ≤ 0 := by
    have h4 : f (c p) = 0 ↔ p.1 = 0 := by
      refine (show f (c p) = 0 ↔ c p ∈ range fun u => c (0, u) by rw [hc.range_eq]; rfl).trans ?_
      refine ⟨fun ⟨u, hu⟩ => ?_, fun h => ⟨p.2, congrArg c (Prod.ext h.symm rfl)⟩⟩
      exact (congrArg Prod.fst (hc.injOn (x₁ := (0, u)) ⟨by norm_num, trivial⟩ ⟨hp, trivial⟩
        hu)).symm
    rw [le_iff_eq_or_lt, le_iff_eq_or_lt, h4, hc.neg_iff hp]
  have hmark : IsMark N.bundle.cylinder J c₁ n := by
    refine ⟨hc'p.trans hiG.symm.toIsIdentification.isPositive, hn, ?_⟩
    have h4 := hn'.trans hiG.symm.isCovered
    simp only [LinearIsometryEquiv.trans_refl] at h4
    exact h4
  have hcut : IsCut (fun _ : Unit => c₁)
      (fun k => k.elim : ∀ _ : Empty, OpenPartialHomeomorph (ℝ × Unit) (ℝ × N.Space))
        (μ '' {p | f p < 0}) (μ '' {p | f p ≤ 0})ᶜ := by
    refine ⟨hμ.isOpenMap _ (isOpen_lt hj.contMDiff_equation.continuous continuous_const),
      (hin.image hμ.continuous).isClosed.isOpen_compl, disjoint_compl_right_iff_subset.2
        (image_mono fun p (hp : f p < 0) => hp.le), ?_, fun _ => hc₁s, fun k => k.elim,
      fun _ t y ht ht' => ?_, fun _ t y ht ht' => ?_, fun k => k.elim, fun k => k.elim⟩
    · have h0 (y : J.Space) : c₁ (0, y) = μ (c (0, a y)) := by rw [hc₁ (by norm_num), mul_zero]
      refine subset_antisymm (fun x hx => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ : x ∈ μ '' {p | f p ≤ 0} := not_not.1 fun h => hx (.inr h)
        have h4 : f p = 0 := le_antisymm hp (not_lt.1 fun h => hx (.inl ⟨p, h, rfl⟩))
        obtain ⟨u, rfl⟩ : p ∈ range fun u => c (0, u) := hc.range_eq.ge h4
        exact .inl (mem_iUnion.2 ⟨(), a.symm u, (h0 _).trans (by rw [a.apply_symm_apply])⟩)
      · rintro _ (hx | hx)
        · obtain ⟨-, y, rfl⟩ := mem_iUnion.1 hx
          have h4 : f (c (0, a y)) = 0 := hc.range_eq.le (mem_range_self (a y))
          rintro (⟨p, hp, hpe⟩ | h)
          · rw [hμ.injective (hpe.trans (h0 y))] at hp
            exact hp.ne h4
          · exact h ⟨_, h4.le, (h0 y).symm⟩
        · obtain ⟨k, -⟩ := mem_iUnion.1 hx
          exact k.elim
    · have h4 : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht, ht'.trans one_pos⟩
      exact ⟨_, (hc.neg_iff (hκt h4)).2 (mul_neg_of_pos_of_neg hκ0 ht'), (hc₁ h4 y).symm⟩
    · have h4 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht'⟩
      rw [hc₁ h4]
      rintro ⟨p, hp, hpe⟩
      rw [hμ.injective hpe] at hp
      exact ((hcf (hκt h4)).1 hp).not_gt (mul_pos hκ0 ht)
  obtain ⟨f', δ, hf', hfV, hfK⟩ := exists_isInnerNeck (K := q.symm '' (Ψ '' L)) (β := β) hmark hcut
    ((hL.image hΨ.isLocalDiffeomorph.contMDiff.continuous).image q.symm.continuous) (by
      rintro x (⟨p, hp, rfl⟩ | hx)
      · have hp : f p < 0 := hp
        exact ⟨hθβ p.1, _, ⟨p.2, interior_subset (hinL ⟨p, hp.le, rfl⟩), rfl⟩, rfl⟩
      · have h4 := (hc₁s.le (c₁.map_target hx)).1
        rw [← c₁.right_inv hx, ← Prod.mk.eta (p := c₁.symm x), hc₁ h4]
        exact ⟨hθβ _, _, ⟨_, interior_subset (hcO _ (hκt h4)).1.1, rfl⟩, rfl⟩)
    fun t z h => by
      obtain ⟨p, hp, hpe⟩ := not_not.1 h
      exact not_not.2 ⟨(0, p.2), hj.nonpos_zero _ _ hp, Prod.ext hθ0 (Prod.ext_iff.1 hpe).2⟩
  refine ⟨J, c₁, n, f', δ, e, hf', hJe, hJd, fun t z hz => hfK t z ?_, fun x hx t ht => ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hz ⟨x, hLO hx, (q.apply_symm_apply _).symm⟩
  · obtain ⟨t', ht', rfl⟩ := hθs (abs_le.1 ht)
    have h4 : (t', x) ∈ B := hBp ⟨ht', hx⟩
    have h5 : f' (μ (t', x)) ≤ 0 := not_lt.1 fun h5 => (hfV _).1 h5 ⟨_, (hBf _ h4).le, rfl⟩
    by_contra! h6
    have h7 := hf'.mem_target (μ (t', x)) ⟨by linarith, by linarith⟩
    have h8 := (hc₁s.le (c₁.map_target h7)).1
    have h9 := c₁.right_inv h7
    rw [← Prod.mk.eta (p := c₁.symm _), hc₁ h8] at h9
    exact (hcO _ (hκt h8)).1.2 (hμ.injective h9 ▸ h4)

end FurtherProofs.SingularCube
