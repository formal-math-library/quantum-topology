/-
The exterior of a parallel of a knot in a lens space as a link exterior and a solid torus.
-/
import Canon.Lemmas.FloerLinks.Greene.Torsion.GreatCircle
import Canon.Lemmas.FloerLinks.Greene.Torsion.Offset
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeScaleLinking
import Canon.Lemmas.Knot.TubeSnoc
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# A knot in a lens space seen from the great circle

A parallel of a knot in a lens space misses the core of the solid torus about the great circle.
So the exterior of a thin tube about it is the exterior of a link of two components in the
three-sphere, the first the great circle, with a thin solid torus glued to it.

## Main results

* `FloerLinks.Greene.exists_pieces`
-/

open scoped Manifold ContDiff Topology Real
open Metric Set Topology Manifold3 Manifold3.UnknotSurgery Knot.SphereTube

noncomputable section

namespace FloerLinks.Greene

open _root_.Knot (Link Tube)

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
  finrank_real_complexPlane_eq_three_add_one

/-- A periodic family of discs lies in an open set about a curve once it is thin. -/
theorem exists_pos_forall_mem_of_periodic {X : Type*} [TopologicalSpace X] {F : ℝ × ℂ → X}
    (hF : Continuous F) (hper : ∀ (t : ℝ) (k : ℤ) w, F (t + k * (2 * π), w) = F (t, w))
    {O : Set X} (hO : IsOpen O) {z : ℂ} (h : ∀ t, F (t, z) ∈ O) :
    ∃ ε > 0, ∀ (t : ℝ) (w : ℂ), ‖w - z‖ ≤ ε → F (t, w) ∈ O := by
  obtain ⟨u, v, -, hv, hu, hvz, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (isCompact_singleton (x := z)) (hO.preimage hF)
    (by rintro ⟨t, w⟩ ⟨-, rfl⟩; exact h t)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv z (hvz rfl)
  refine ⟨ε / 2, half_pos hε, fun t w hw => ?_⟩
  obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
  rw [hper]
  exact huv ⟨hu (Ico_subset_Icc_self ht'),
    hεv (by rw [mem_ball, dist_eq_norm]; linarith)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The tube about a parallel preserves the orientation that the tube preserves. -/
theorem preservesOrientation_offset {m : ℕ} {C C' : Link (𝓡 3) M m} {U : Tube C} {U' : Tube C'}
    {o : Manifold.Orientation (𝓡 3) M} (hU : U.PreservesOrientation o) {c : Fin m → ℂ}
    {R : Fin m → ℝ}
    (hU' : ∀ i t w, U' i (t, w) = U i (t, c i + Knot.radialShrink (R i) w)) :
    U'.PreservesOrientation o := by
  refine (U'.preservesOrientation_iff_forall_exists o).2 fun i => ⟨0, ?_⟩
  set g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Knot.radialShrink (R i) p.2) + (0, c i) with hg
  have hUg : U' i = U i ∘ g := funext fun p => by
    rw [show p = (p.1, p.2) from rfl, hU']
    simp [hg, add_comm]
  have hd : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℂ)) 0 := by
    have h2 : HasFDerivAt (Prod.map id (Knot.radialShrink (R i)))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)) (0 : ℝ × ℂ) :=
      (hasFDerivAt_id (0 : ℝ)).prodMap (0 : ℝ × ℂ) (Knot.hasFDerivAt_radialShrink_zero (R i))
    have h3 : ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)) =
        ContinuousLinearMap.id ℝ (ℝ × ℂ) := by ext <;> simp
    rw [h3] at h2
    exact h2.add_const (0, c i)
  have hga : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) g 0 :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact one_pos)
  rw [hUg]
  exact (hU i (g 0)).comp hga ((U.contMDiff_self i).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {n : ℕ} {q : ℤ} {π₀ : S3 → L}

/-- **The pieces.**  For a knot `C` of the lens space with a positively oriented tube `U`: a tube
`U'` about a parallel, a positively oriented tube `N` of a link of two components of the sphere,
the first the untwisted great circle, and an embedding `j` of its exterior into that of `U'` onto
the outside of the solid torus of radius `ρ` about the great circle, following the two rules. -/
theorem exists_pieces (hπ : IsLensSpaceProjection (𝓡 3) n q (π₀ ∘ complexCoordinates))
    (hn : 0 < n) {o : Manifold.Orientation (𝓡 3) L}
    (ho : (Manifold.sphereOrientation 3).Preserves o π₀) {a b : ℤ} (hab : q * a + 1 = b * n)
    {C : Link (𝓡 3) L 1} (U : Tube C) (hU : U.PreservesOrientation o) :
    ∃ (c : ℂ) (R : ℝ) (C' : Link (𝓡 3) L 1) (U' : Tube C') (L₂ : Link (𝓡 3) S3 2) (N : Tube L₂)
      (ρ : ℝ) (j : ↥N.exterior → ↥U'.exterior),
      ‖c‖ < 1 ∧ 0 ≤ R ∧ (∀ t w, U' 0 (t, w) = U 0 (t, c + Knot.radialShrink R w)) ∧ 0 < ρ ∧
      N.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ y, commutator (FundamentalGroup (L₂.component 0).complement y) = ⊥) ∧
      (N.corePair 0).sphereLinkingNumber 0 1 = 0 ∧ IsEmbedding j ∧
      (∀ (y : ↥N.exterior) (t θ : ℝ),
        (y : S3) = N 1 (t, Complex.exp ((θ : ℂ) * Complex.I)) →
        (j y : L) = U' 0 (t, Complex.exp ((θ : ℂ) * Complex.I))) ∧
      (∀ (y : ↥N.exterior) (t θ : ℝ),
        (y : S3) = N 0 ((a : ℝ) * θ + (b : ℝ) * t,
          Complex.exp ((((n : ℝ) * θ + (q : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        (j y : L) = coreMap π₀ n q (t, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 3 * ρ → coreMap π₀ n q (t, w) ∈ U'.exterior) ∧
      range j = {x : ↥U'.exterior | (x : L) ∉ coreMap π₀ n q '' (univ ×ˢ ball 0 ρ)} := by
  classical
  have hT2 : T2Space L := hπ.t2Space hn
  obtain ⟨e, he, heo, hes, ⟨oU, hoU, hoe⟩, hcov, hglue⟩ :=
    exists_surgeryMap_greatCircle hn hπ ho hab
  obtain ⟨hhs, -⟩ := contMDiff_and_preserves hπ ho hn ((tube q).contMDiff_self 0)
    (Knot.SphereTube.preserves_sphereOrientation q 0)
  set H := coreMap π₀ n q
  have hHc : Continuous H := hhs.continuous
  have hHper : ∀ (t : ℝ) (k : ℤ) w, H (t + k * (2 * π), w) = H (t, w) := fun t k w =>
    (coreMap_eq_iff hπ hn _ _).2 ⟨rfl, k, by ring⟩
  have hH0 : ∀ t y, H (t, 0) ≠ e y := fun t y h => by
    obtain ⟨p, rfl⟩ := surjective_complMap y
    exact coreMap_core_ne_upMap hπ t a p (h.trans (he p))
  -- the coordinates of the rule
  have habR : (q : ℝ) * a + 1 = b * n := by exact_mod_cast hab
  have hTA : ∀ (φ : ℝ) (v : ℂ), v ≠ 0 → tube 0 0 (φ, v) ∈ greatCircle.complement :=
    fun φ v hv => (greatCircle.mem_complement _).2 fun i t ht => by
      rw [← (tube 0).core, Subsingleton.elim i 0] at ht
      exact hv ((tube 0).injective ht).2.1.symm
  have houter : ∀ (φ : ℝ) (v : ℂ) (hv : v ≠ 0), ∃ (t : ℝ) (w : ℂ), ‖w‖ = ‖v‖ ∧
      e ⟨tube 0 0 (φ, v), hTA φ v hv⟩ = H (t, w) := by
    intro φ v hv
    set α := Complex.arg v
    refine ⟨(n : ℝ) * φ - a * α, Complex.exp ((Real.log ‖v‖ : ℂ) +
      (((b : ℝ) * α - q * φ : ℝ) : ℂ) * Complex.I), ?_, hglue _ _ _ _ ?_⟩
    · simp [Complex.norm_exp, Real.exp_log (norm_pos_iff.2 hv)]
    · refine congrArg (tube 0 0) (Prod.ext ?_ ?_)
      · show φ = _
        linear_combination φ * habR
      · show v = _
        rw [show (n : ℝ) * ((b : ℝ) * α - q * φ) + q * ((n : ℝ) * φ - a * α) = α by
            linear_combination (-α) * habR,
          Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hv),
          Complex.norm_mul_exp_arg_mul_I]
  have hinner : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ∃ (φ : ℝ) (v : ℂ) (hv : v ≠ 0), ‖v‖ = ‖w‖ ∧
      e ⟨tube 0 0 (φ, v), hTA φ v hv⟩ = H (t, w) := by
    intro t w hw
    set θ := Complex.arg w
    refine ⟨(a : ℝ) * θ + b * t, Complex.exp ((Real.log ‖w‖ : ℂ) +
      (((n : ℝ) * θ + q * t : ℝ) : ℂ) * Complex.I), Complex.exp_ne_zero _, ?_, ?_⟩
    · simp [Complex.norm_exp, Real.exp_log (norm_pos_iff.2 hw)]
    · rw [hglue ⟨_, hTA _ _ (Complex.exp_ne_zero _)⟩ t (Real.log ‖w‖) θ rfl, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw), Complex.norm_mul_exp_arg_mul_I]
  -- a parallel which misses the core
  have hcore : IsClosed (range fun t => H (t, 0)) := by
    have : range (fun t => H (t, 0)) = (fun t => H (t, 0)) '' Icc 0 (2 * π) := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
      exact ⟨t', Ico_subset_Icc_self ht', (hHper t' m 0).symm⟩
    rw [this]
    exact (isCompact_Icc.image (hHc.comp (by fun_prop))).isClosed
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℂ, ‖c‖ < 1 ∧ ∀ t, U 0 (t, c) ∉ range fun t => H (t, 0) := by
    set s : Set ℝ := (fun t => H (t, 0)) ⁻¹' range (U 0)
    have hso : IsOpen s :=
      (U.isOpenMap 0).isOpen_range.preimage (hHc.comp (by fun_prop))
    have hfs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t => U.fibreCoord 0 (H (t, 0))) s := by
      rintro t ⟨p, hp⟩
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ => H (t, 0)) t :=
        (hhs.comp (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffAt
      have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (U.fibreCoord 0) (H (t, 0)) := by
        have h3 := U.contMDiffAt_fibreCoord 0 p
        rwa [show U 0 p = H (t, 0) from hp] at h3
      exact ((h2.comp t h1).of_le (ENat.LEInfty.out : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffWithinAt
    have hd := Manifold.dense_compl_image_of_contMDiffOn hso hfs
      (by rw [Module.finrank_self, Complex.finrank_real_complex]; norm_num)
    obtain ⟨c, hc, hc'⟩ := hd.exists_mem_open (isOpen_ball (x := (0 : ℂ)) (ε := 1))
      ⟨0, mem_ball_self one_pos⟩
    refine ⟨c, mem_ball_zero_iff.1 hc', fun t ⟨s', hs'⟩ => hc ⟨s', ⟨(t, c), hs'.symm⟩, ?_⟩⟩
    show U.fibreCoord 0 (H (s', 0)) = c
    rw [show H (s', 0) = U 0 (t, c) from hs', U.fibreCoord_apply]
  obtain ⟨ε, hε, hεU⟩ := exists_pos_forall_mem_of_periodic (U.continuous 0)
    (fun t k w => U.apply_add_int_mul 0 t k w) hcore.isOpen_compl hc
  set K₁ : Set L := U 0 '' (Icc 0 (2 * π) ×ˢ closedBall c ε)
  have hK₁ : IsClosed K₁ :=
    ((isCompact_Icc.prod (isCompact_closedBall c ε)).image (U.continuous 0)).isClosed
  have hmemK₁ : ∀ t w, ‖w - c‖ ≤ ε → U 0 (t, w) ∈ K₁ := fun t w hw => by
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    exact ⟨(t', w), ⟨Ico_subset_Icc_self ht', by rwa [mem_closedBall, dist_eq_norm]⟩,
      (U.apply_add_int_mul 0 t' m w).symm⟩
  obtain ⟨ρ₀, hρ₀, hρU⟩ := exists_pos_forall_mem_of_periodic hHc hHper hK₁.isOpen_compl
    (z := 0) fun t => by
      rintro ⟨⟨t', w⟩, ⟨-, hw⟩, h⟩
      exact hεU t' w (by rwa [mem_closedBall, dist_eq_norm] at hw) ⟨t, h.symm⟩
  set R := (ε ^ 2)⁻¹ with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C', U', hU'⟩ := U.exists_offset (fun _ => c) (fun _ => R) fun _ => hR.le
  have hU'K : ∀ p, U' 0 p ∈ K₁ := fun ⟨t, w⟩ => by
    rw [hU']
    refine hmemK₁ _ _ ?_
    rw [add_sub_cancel_left]
    have h := Knot.mul_normSq_radialShrink_lt hR.le w
    rw [hRdef, inv_mul_lt_iff₀ (by positivity), mul_one, Complex.normSq_eq_norm_sq] at h
    exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h).le
  have hU'e : ∀ p, U' 0 p ∈ range e := fun p => by
    have hp : U' 0 p ∈ range e ∪ range H := hcov ▸ mem_univ _
    refine hp.elim id ?_
    rintro ⟨⟨t, w⟩, hw⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · exact absurd (hw ▸ hU'K p) (hρU t 0 (by simpa using hρ₀.le))
    · obtain ⟨φ, v, hv, -, hev⟩ := hinner t w hw0
      exact ⟨_, hev.trans hw⟩
  have hU'o : U'.PreservesOrientation o :=
    preservesOrientation_offset hU hU'
  -- the pullback of the tube
  obtain ⟨y₀, -⟩ := hU'e (0, 0)
  have : Nonempty greatCircle.complement := ⟨y₀⟩
  set inv := Function.invFun e with hinv
  have heinv : ∀ x ∈ range e, e (inv x) = x := fun x hx => Function.invFun_eq hx
  have hebij : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e y) := fun y => by
    obtain ⟨A, hA, -⟩ := hoe y
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) e y) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  have hinvs := Manifold.contMDiffOn_invFun_of_isOpenEmbedding heo hes hebij
  set G : ℝ × ℂ → S3 := fun p => (inv (U' 0 p) : S3) with hG
  have hG₀ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => inv (U' 0 p) :=
    hinvs.comp_contMDiff (U'.contMDiff_self 0) hU'e
  have hGs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G := contMDiff_subtype_val.comp hG₀
  have hGo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) G := fun p => by
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
        oU (fun p => inv (U' 0 p)) p := by
      refine Manifold.Orientation.PreservesAt.of_comp_left (hoe _) ?_
        (hes.mdifferentiableAt (by simp)) (hG₀.mdifferentiableAt (by simp))
      rw [show e ∘ (fun p => inv (U' 0 p)) = U' 0 from funext fun p => heinv _ (hU'e p)]
      exact hU'o 0 p
    exact Manifold.Orientation.PreservesAt.comp (g := Subtype.val) (hoU _) h1
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hG₀.mdifferentiableAt (by simp))
  obtain ⟨L₁, N₁, hN₁⟩ := Tube.exists_of_family (fun _ : Fin 1 => G)
    (fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hGs)
    (fun _ t w => congrArg (fun x => (inv x : S3)) (U'.periodic 0 t w))
    (fun _ p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      obtain ⟨A, hA, -⟩ := hGo p
      rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G p) = ⇑A from funext fun v => (hA v).symm]
      exact A.injective)
    fun i j s t w w' h => by
      have h' : U' 0 (s, w) = U' 0 (t, w') := by
        rw [← heinv _ (hU'e _), ← heinv _ (hU'e (t, w')),
          show inv (U' 0 (s, w)) = inv (U' 0 (t, w')) from Subtype.ext h]
      exact ⟨Subsingleton.elim i j, (U'.injective h').2⟩
  -- the thin tube of the great circle
  set S : ℝ := max 1 (9 / ρ₀ ^ 2) with hSdef
  have hS1 : 1 ≤ S := le_max_left _ _
  obtain ⟨A', TA, hTA'⟩ := (tube 0).exists_offset (fun _ => 0) (fun _ => S) fun _ => by linarith
  set ρ := (√(1 + S))⁻¹ with hρdef
  have hρ : 0 < ρ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hρ3 : 3 * ρ ≤ ρ₀ := by
    have h9 : (3 / ρ₀) ^ 2 ≤ 1 + S := by
      rw [div_pow]
      linarith [le_max_right 1 (9 / ρ₀ ^ 2), show (3 : ℝ) ^ 2 = 9 by norm_num]
    have h := Real.le_sqrt_of_sq_le h9
    rw [div_le_iff₀ hρ₀] at h
    rw [hρdef, mul_inv_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
    linarith
  have hthin : ∀ w, ‖Knot.radialShrink S w‖ ≤ ρ₀ := fun w => by
    have h := Knot.mul_normSq_radialShrink_lt (s := S) (by linarith) w
    have hS9 : 9 ≤ S * ρ₀ ^ 2 := by
      rw [← div_le_iff₀ (by positivity)]
      exact le_max_right _ _
    rw [Complex.normSq_eq_norm_sq] at h
    exact le_of_lt ((pow_lt_pow_iff_left₀ (norm_nonneg _) hρ₀.le two_ne_zero).1 (by nlinarith))
  have hTA0 : ∀ t, TA 0 (t, 0) = tube 0 0 (t, 0) := fun t => by simp [hTA']
  have hdisj : ∀ i x y, TA i x ≠ N₁ 0 y := by
    rintro i ⟨t, w⟩ y h
    rw [Subsingleton.elim i 0, hTA', zero_add, hN₁] at h
    rcases eq_or_ne (Knot.radialShrink S w) 0 with h0 | h0
    · rw [h0, (tube 0).core] at h
      exact (greatCircle.mem_complement _).1 (inv (U' 0 y)).2 0 t h
    · obtain ⟨t', w', hw', hev⟩ := houter t _ h0
      refine hρU t' w' (by rw [sub_zero, hw']; exact hthin w) ?_
      rw [← hev, show (⟨_, hTA t _ h0⟩ : greatCircle.complement) = inv (U' 0 y) from
        Subtype.ext h, heinv _ (hU'e y)]
      exact hU'K y
  obtain ⟨L₂, N, hN0, hN1, hL0, -⟩ := TA.exists_snoc N₁ hdisj
  have hN0' : ∀ t w, N 0 (t, w) = tube 0 0 (t, Knot.radialShrink S w) := fun t w =>
    (hN0 0 (t, w)).trans (by rw [hTA', zero_add])
  have hN1' : ∀ p, N 1 p = inv (U' 0 p) := fun p => (hN1 p).trans (congrFun (hN₁ 0) p)
  have hNo : N.PreservesOrientation (Manifold.sphereOrientation 3) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [show N 0 = TA 0 from funext (hN0 0)]
      exact preservesOrientation_offset (preserves_sphereOrientation 0) hTA' 0
    · rw [show N 1 = G from funext hN1']
      exact hGo
  -- the exterior
  have hball : ∀ v : ℂ, ‖v‖ < ρ → ∃ w ∈ ball (0 : ℂ) 1, Knot.radialShrink S w = v :=
    fun v hv => by
    have h : v ∈ Knot.radialShrink S '' ball 0 1 := by
      rw [image_radialShrink_ball (by linarith)]
      exact mem_ball_zero_iff.2 hv
    exact h
  have hext : ∀ y ∈ N.exterior, y ∈ greatCircle.complement := fun y hy =>
    (greatCircle.mem_complement _).2 fun i t ht => hy (mem_iUnion.2 ⟨0, (t, 0),
      ⟨mem_univ _, mem_ball_self one_pos⟩, by
        rw [hN0', Knot.radialShrink_zero, (tube 0).core, ← ht, Subsingleton.elim i 0]⟩)
  have hjmem : ∀ y : ↥N.exterior, e ⟨y, hext y y.2⟩ ∈ U'.exterior := fun y hy => by
    obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0] at hpy
    refine y.2 (mem_iUnion.2 ⟨1, p, hp, ?_⟩)
    rw [hN1']
    exact congrArg Subtype.val (heo.injective ((heinv _ (hU'e p)).trans hpy))
  let j : ↥N.exterior → ↥U'.exterior := fun y => ⟨e ⟨y, hext y y.2⟩, hjmem y⟩
  have hjc : Continuous j := (heo.continuous.comp (by fun_prop)).subtype_mk _
  have : CompactSpace ↥N.exterior := isCompact_iff_compactSpace.1 N.isCompact_exterior
  have hjinj : Function.Injective j := fun y y' h =>
    Subtype.ext (congrArg Subtype.val (heo.injective (congrArg Subtype.val h) :) :)
  refine ⟨c, R, C', U', L₂, N, ρ, j, hc1, hR.le, hU' 0, hρ, hNo, ?_, ?_,
    (hjc.isClosedEmbedding hjinj).isEmbedding, ?_, ?_, ?_, ?_⟩
  · have heq : (L₂.component 0).complement = greatCircle.complement := by
      refine TopologicalSpace.Opens.ext (congrArg (·ᶜ) (Set.ext fun x => ?_))
      have hcomp : ∀ t, (L₂.component 0) 0 t = greatCircle 0 t := fun t => by
        show L₂ 0 t = _
        rw [← N.core, hN0', Knot.radialShrink_zero, (tube 0).core]
      simp only [Knot.Link.carrier, mem_iUnion, mem_range, Unique.exists_iff, Fin.default_eq_zero,
        hcomp]
    rw [heq]
    exact commutator_group_eq_bot
  · have hc0 : N.corePair 0 = ((tube 0).scale ρ hρ.ne').corePair 0 :=
      Knot.Link.ext fun i t => by
        show N 0 (t, ((i : ℕ) : ℂ)) = tube 0 0 (t, (ρ : ℂ) * ((i : ℕ) : ℂ))
        rw [hN0']
        fin_cases i <;> simp [Knot.radialShrink, hρdef]
    rw [hc0, Tube.sphereLinkingNumber_corePair_scale _ _ hρ, sphereLinkingNumber_corePair_tube]
  · intro y t θ hy
    show e ⟨y, hext y y.2⟩ = _
    rw [← heinv _ (hU'e (t, Complex.exp ((θ : ℂ) * Complex.I)))]
    exact congrArg e (Subtype.ext (hy.trans (hN1' _)))
  · intro y t θ hy
    show e ⟨y, hext y y.2⟩ = _
    rw [hglue _ t (Real.log ρ) θ ?_, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    rw [hy, hN0', Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    refine congrArg (fun w => tube 0 0 (_, w)) ?_
    rw [Knot.radialShrink, Complex.real_smul, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, hρdef]
    simp
  · intro t w hw hmem
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hmem
    rw [Subsingleton.elim i 0] at hp
    exact hρU t w (by rw [sub_zero]; linarith) (hp ▸ hU'K p)
  · ext x
    constructor
    · rintro ⟨y, rfl⟩ ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · exact hH0 t _ hx
      · obtain ⟨φ, v, hv, hvw, hev⟩ := hinner t w hw0
        obtain ⟨w', hw', hw'v⟩ := hball v (by rw [hvw]; exact mem_ball_zero_iff.1 hw)
        refine y.2 (mem_iUnion.2 ⟨0, (φ, w'), ⟨mem_univ _, hw'⟩, ?_⟩)
        rw [hN0', hw'v]
        exact congrArg Subtype.val (heo.injective (hev.trans hx) :)
    · intro hx
      obtain ⟨y, hy⟩ : (x : L) ∈ range e := by
        have hp : (x : L) ∈ range e ∪ range H := hcov ▸ mem_univ _
        refine hp.elim id ?_
        rintro ⟨⟨t, w⟩, hw⟩
        have hw0 : w ≠ 0 := fun h0 =>
          hx ⟨(t, 0), ⟨mem_univ _, mem_ball_self hρ⟩, by rw [← hw, h0]⟩
        obtain ⟨φ, v, hv, -, hev⟩ := hinner t w hw0
        exact ⟨_, hev.trans hw⟩
      have hyN : (y : S3) ∈ N.exterior := by
        intro hyN
        obtain ⟨i, ⟨φ, w⟩, hw, hp⟩ := mem_iUnion.1 hyN
        fin_cases i
        · change N 0 (φ, w) = _ at hp
          rw [hN0'] at hp
          set v := Knot.radialShrink S w
          have hv : v ≠ 0 := fun h0 => by
            rw [h0, (tube 0).core] at hp
            exact (greatCircle.mem_complement _).1 y.2 0 φ hp
          obtain ⟨t', w', hw', hev⟩ := houter φ v hv
          refine hx ⟨(t', w'), ⟨mem_univ _, ?_⟩, ?_⟩
          · rw [mem_ball_zero_iff, hw', ← mem_ball_zero_iff, hρdef,
              ← image_radialShrink_ball (by linarith : (0 : ℝ) ≤ S)]
            exact mem_image_of_mem _ hw.2
          · rw [← hev, ← hy]
            exact congrArg e (Subtype.ext hp)
        · change N 1 (φ, w) = _ at hp
          rw [hN1'] at hp
          refine x.2 (mem_iUnion.2 ⟨0, (φ, w), hw, ?_⟩)
          rw [← hy, ← show inv (U' 0 (φ, w)) = y from Subtype.ext hp, heinv _ (hU'e _)]
      exact ⟨⟨y, hyN⟩, Subtype.ext hy⟩

end FloerLinks.Greene

end
