import Canon.Lemmas.FloerApplications.Cosmetic.LevelExtension
import Canon.Lemmas.FloerApplications.Cosmetic.TransitionTwist
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.SpinPairing.PairingLifts
import Canon.Lemmas.FloerAnalysis.SpinPairing.PeriodicJumps
import Canon.Lemmas.FloerAnalysis.SpinPairing.SmoothField
import Canon.Lemmas.FloerAnalysis.SpinPairing.TupleBands
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.DualSlab
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.SlabDegree

/-!
# Classes read in degrees along the lower circles

On a diagram of a closed oriented three-manifold lift a field without zeros to spinors below and
above the Heegaard surface.  The degrees along the lower circles of the factor of the lifts form a
vector, which determines the class of the field modulo the span of the columns of the matrix of
intersection numbers.  The first Chern class pairs with a periodic domain to twice the product of
this vector with the jumps of the domain across the lower circles, up to sign, so the vector of a
class that pairs to zero is orthogonal to those jumps.

Turaev, *A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds*; Ozsváth
and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Section 2.6.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_classDegrees`: the vectors and
  their two properties. -/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Matrix PoleDegree EulerVect FloerAnalysis.SpinClass
  FurtherProofs.DInvariant.FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow
  FloerAnalysis.SpinPairing FurtherProofs.DInvariant.FloerAnalysis.SpinPairing HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.IsGeneratorSpinClass FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GenusDetection
  FurtherProofs.DInvariant.FloerAnalysis.GenusDetection FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Classes read in degrees.**  On a diagram with a generator each class of fields has an integer
vector, two classes are equal when their vectors differ by a value of the matrix of intersection
numbers, and a class that pairs to zero with a periodic domain has its vector orthogonal to the
jumps of the domain across the lower circles. -/
theorem exists_classDegrees (D : AnalyticDiagram o) (x₀ : D.Generator) :
    ∃ v : Manifold.VectorFieldClass (𝓡 3) Y → Fin (D.genus + 1 - 1) → ℤ,
      (∀ s t, ∀ w : Fin (D.genus + 1 - 1) → ℤ,
        v t - v s = intersectionMatrix D.lower D.upper *ᵥ w → s = t) ∧
      ∀ (s : Manifold.VectorFieldClass (𝓡 3) Y) (P : D.Surface → ℤ)
        (A : Fin (D.genus + 1 - 1) → ℤ),
        Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
          {D.basepoint} P →
        (∀ i θ, (∀ j, D.lower i (Circle.exp θ) ∉ range (D.upper j)) →
          HasJump P (D.lower i) θ (A i)) →
        HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
          (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s 0 →
        A ⬝ᵥ v s = 0 := by
  classical
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace Y := hsp.connectedSpace
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact R3 Y
  obtain ⟨e, he, ho⟩ := exists_positive_frame o
  have hι := D.isDiagram.complexStructure
  have hemb := hι.isEmbedding
  obtain ⟨hS, hla, hub, hab⟩ := isAttachingFamily_diagram D
  have : ConnectedSpace D.Surface := hS.connectedSpace
  have : CompactSpace D.Surface := hS.compactSpace
  have ha := hla.isCurveFamily
  have hb := hub.isCurveFamily
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  have hH := hsp.union_eq_univ
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hιl : range D.inclusion = F.level := hι.range_eq.trans hFl.symm
  have hlevel : ∀ p, D.inclusion p ∈ F.level := fun p => hιl.le (mem_range_self p)
  -- the maps of the frame
  set L := frameMap he
  have hLi : ∀ q, Injective (L q) := injective_frameMap he
  have hLc := continuous_frameMap he
  have hLi₂ : ∀ q, Injective (-L q) := fun q => neg_injective.comp (hLi q)
  have : Nonempty D.Surface := ⟨D.basepoint⟩
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι.contMDiff hι.injective_mfderiv hLc hLi F.f_smooth
    (fun p => show D.inclusion p ∈ F.level from hlevel p)
    (V := w) (continuous_frame hLc hw.1.continuous)
    fun p => (F.increasing _ (F.ne_zero_of_level (hlevel p))).ne'
  have hsign₂ : ∀ p₀ : D.Surface, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple D.inclusion (fun q => -L q) (fun q => -w q) (chartAt ℂ p₀) u :=
    fun p₀ u hu => by
    refine (hsign p₀ u hu).trans_eq (congrArg _ ?_)
    have hneg : ∀ c : ℂ, chartVel D.inclusion (fun q => -L q) (chartAt ℂ p₀) u c =
        -chartVel D.inclusion L (chartAt ℂ p₀) u c := fun c => rfl
    simp only [surfaceTriple, hneg, LinearMap.neg_apply, map_neg, neg_neg]
    simp [triple]
    ring
  -- the circles and their bands
  have hFc' : ∀ i, range (fun s => D.inclusion (D.lower i s)) = F.circle i := fun i => (hFc i).symm
  have hGc' : ∀ j, range (fun s => D.inclusion (D.upper j s)) = G.circle j := fun j => (hGc j).symm
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc' i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hC' : ∀ j, IsCompact (G.circle j) := fun j =>
    hGc' j ▸ isCompact_range (hemb.continuous.comp (hb.continuous j))
  have hcd : Pairwise fun i j => Disjoint (F.circle i) (F.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd' : Pairwise fun i j => Disjoint (G.circle i) (G.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (G.injective (tendsto_nhds_unique hqi.2 hqj.2))
  obtain ⟨V, hV, hCV, -, hVd⟩ := exists_pairwise_separated hC isCompact_empty hcd
    fun i => disjoint_empty _
  obtain ⟨B, -⟩ := F.exists_bands (L := L) hLc hLi hC (fun i => hFc' i ▸ range_nonempty _)
    hV hCV hVd
  obtain ⟨V', hV', hCV', -, hVd'⟩ := exists_pairwise_separated hC' isCompact_empty hcd'
    fun j => disjoint_empty _
  obtain ⟨B', -⟩ := G.exists_bands (L := fun q => -L q) hLc.neg hLi₂ hC'
    (fun j => hGc' j ▸ range_nonempty _) hV' hCV' hVd'
  have hBl : ∀ i, B.band i ⊆ F.level := fun i => (B.band_spec i (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).2.1
  have hBl' : ∀ j, B'.band j ⊆ F.level := fun j => hlev ▸ (B'.band_spec j (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).2.1
  -- the lifts
  choose u₀ hu₀ hus₀ using fun s : Manifold.VectorFieldClass (𝓡 3) Y =>
    (Quotient.inductionOn s fun v => ⟨v.1, v.2, rfl⟩ :
      ∃ (u : ∀ x : Y, TangentSpace (𝓡 3) x)
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
        Manifold.VectorFieldClass.mk u hu = s)
  set n₀ : Manifold.VectorFieldClass (𝓡 3) Y → Y → ℝ × ℂ :=
    fun s q => frameCoord he q (u₀ s q) with hn₀def
  have hn₀ : ∀ s q, n₀ s q ≠ 0 := fun s q => frameCoord_ne_zero he ((hu₀ s).2.1 q)
  have hn₀c : ∀ s, Continuous (n₀ s) := fun s => continuous_frameCoord he (hu₀ s).1
  choose s₁ hs₁ hs₁p using fun s => F.exists_lift_below (hn₀c s) (hn₀ s)
  have habove : ∀ q, F.c ≤ F.f q → q ∈ G.below := fun q hq => by
    rw [hGb]
    by_cases hqb : q ∈ F.below
    · exact (hFl.le (le_antisymm hqb hq : q ∈ F.level)).2
    · exact ((hH.ge (mem_univ q)).resolve_left (hFb ▸ hqb))
  choose s₂ hs₂ hs₂p using fun s => exists_lift_above F G habove (hn₀c s) (hn₀ s) 3
  have hmono : ∀ q, F.f q ≤ F.f (F.Θ 3 q) := fun q => by
    by_cases hw0 : w q = 0
    · rw [F.flow_of_zero hw0]
    · simpa [F.flow_zero] using (F.strictMono_flow hw0).monotone (show (0 : ℝ) ≤ 3 by norm_num)
  have hGK : G.below ⊆ {q | F.c ≤ F.f (F.Θ 3 q)} := fun q hq => by
    refine le_trans ?_ (hmono q)
    by_cases hqb : q ∈ F.below
    · exact (hFl.ge ⟨hFb ▸ hqb, hGb ▸ hq⟩ : F.f q = F.c).ge
    · exact le_of_not_ge hqb
  have hlK : F.level ⊆ {q | F.c ≤ F.f (F.Θ 3 q)} := fun q hq =>
    le_trans (le_of_eq hq.symm) (hmono q)
  have hlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  -- the factor and its direction
  set φ : Manifold.VectorFieldClass (𝓡 3) Y → Y → ℂ :=
    fun s q => spinorFactor (s₂ s q) (s₁ s q) with hφ
  have hφc : ∀ s, ContinuousOn (φ s) F.level := fun s => continuousOn_spinorFactor
    ((hs₂ s).mono hlK) ((hs₁ s).mono hlb) fun q hq => (hs₂p s q (hlK hq)).2
  have hfac : ∀ s, ∀ q ∈ F.level, s₁ s q = (φ s q * (s₂ s q).1, φ s q * (s₂ s q).2) :=
    fun s q hq => eq_spinorFactor (hn₀ s q) (hs₂p s q (hlK hq)).1 (hs₂p s q (hlK hq)).2
      (hs₁p s q (hlb hq)).1
  have hφ0 : ∀ s, ∀ q ∈ F.level, φ s q ≠ 0 := fun s q hq h0 =>
    (hs₁p s q (hlb hq)).2 (by rw [hfac s q hq, h0]; simp)
  choose c hc using fun s => Circle.exists_direction
    ⟨fun q : F.level => φ s q, (hφc s).domRestrict⟩ fun q => hφ0 s q q.2
  have hcφ : ∀ s (q : F.level), φ s q = ‖φ s q‖ * c s q := fun s q => by
    rw [hc s q]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφ0 s q q.2)))).symm
  let a' : Fin (D.genus + 1 - 1) → C(Circle, F.level) := fun i =>
    ⟨fun r => ⟨D.inclusion (D.lower i r), hlevel _⟩,
      (hemb.continuous.comp (ha.continuous i)).subtype_mk _⟩
  let b' : Fin (D.genus + 1 - 1) → C(Circle, F.level) := fun j =>
    ⟨fun r => ⟨D.inclusion (D.upper j r), hlevel _⟩,
      (hemb.continuous.comp (hb.continuous j)).subtype_mk _⟩
  refine ⟨fun s i => Circle.degree ((c s).comp (a' i)), fun s t m hm => ?_,
    fun s P A hP hA hzero => ?_⟩
  · -- the class is read in the degrees
    let j : D.Surface ≃ₜ F.level :=
      hemb.toHomeomorph.trans (Homeomorph.setCongr hιl)
    choose dual hdual using fun k => exists_isDualMap (hub.1 k)
    have hdeg : ∀ k (γ : C(Circle, D.Surface)) (γ' : C(Circle, F.level)),
        (∀ r, (γ' r : Y) = D.inclusion (γ r)) →
        Circle.degree (((dual k).comp (j.symm : C(F.level, D.Surface))).comp γ') =
          Circle.degree ((dual k).comp γ) := fun k γ γ' h =>
      congrArg Circle.degree (ContinuousMap.ext fun r => congrArg (dual k)
        ((congrArg j.symm (Subtype.ext (h r) : γ' r = j (γ r))).trans (j.symm_apply_apply _)))
    set β : Bruschlinsky.H1 F.level := -∑ k, m k •
      Bruschlinsky.cls ((dual k).comp (j.symm : C(F.level, D.Surface))) with hβ
    obtain ⟨u, hu⟩ : ∃ u, u = c s / c t := ⟨_, rfl⟩
    obtain ⟨v', hv'⟩ := Bruschlinsky.cls_surjective (Bruschlinsky.cls u + β)
    have hva : Bruschlinsky.cls v' ∈ degreeKer a' := by
      rw [hv', degreeKer, LinearMap.mem_ker]
      refine funext fun i => ?_
      have hi := congrFun hm i
      simp only [LinearMap.pi_apply, Pi.zero_apply, map_add, hβ, map_neg, map_sum, map_zsmul, hu,
        Bruschlinsky.cls_div, map_sub, Bruschlinsky.degree_cls, smul_eq_mul]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, intersectionMatrix_apply] at hi
      rw [Finset.sum_congr rfl fun k _ => congrArg (m k * ·)
        ((hdeg k ⟨D.lower i, ha.continuous i⟩ (a' i) fun _ => rfl).trans
          (degree_eq_algebraicIntersection (hub.1 k) (hla.1 i) (isTransversePair_comm hab k i)
            (hdual k)))]
      simp only [algebraicIntersection_swap (D.lower i) (D.upper _), mul_neg,
        Finset.sum_neg_distrib, neg_neg]
      simp only [mul_comm (m _)]
      linarith
    have hvb : Bruschlinsky.cls v' - Bruschlinsky.cls u ∈ degreeKer b' := by
      rw [hv', add_sub_cancel_left, degreeKer, LinearMap.mem_ker]
      refine funext fun i => ?_
      simp only [LinearMap.pi_apply, Pi.zero_apply, hβ, map_neg, map_sum, map_zsmul, neg_eq_zero,
        Bruschlinsky.degree_cls, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hdeg k ⟨D.upper i, hb.continuous i⟩ (b' i) fun _ => rfl]
      rcases eq_or_ne k i with rfl | hki
      · rw [(hdual k).degree_self _, mul_zero]
      · rw [degree_eq_algebraicIntersection (hub.1 k) (hub.1 i) (fun s t e =>
            absurd ⟨t, e.symm⟩ (disjoint_left.1 (hub.2.1 hki) (mem_range_self s))) (hdual k),
          algebraicIntersection_of_disjoint (hub.2.1 hki), mul_zero]
    obtain ⟨f, g, hf, hf0, hg, hg0, hfg, -⟩ := FarFloer.Cosmetic.exists_extensions_quotient F G
      hlev (a := a') (b := b')
      (fun i r r' h => ha.injective i (hemb.injective (congrArg Subtype.val h)))
      (fun i r r' h => hb.injective i (hemb.injective (congrArg Subtype.val h)))
      (fun i => hFc' i) (fun i => hGc' i) (z := D.inclusion D.basepoint) (hlevel _)
      (fun i h => hla.2.2.2 (by
        obtain ⟨r, hr⟩ := (hFc' i).ge h
        exact mem_iUnion.2 ⟨i, r, hemb.injective hr⟩))
      (fun i h => hub.2.2.2 (by
        obtain ⟨r, hr⟩ := (hGc' i).ge h
        exact mem_iUnion.2 ⟨i, r, hemb.injective hr⟩))
      (φ := fun q => φ s q / φ t q) ((hφc s).div (hφc t) (hφ0 t))
      (fun q hq => div_ne_zero (hφ0 s q hq) (hφ0 t q hq)) (u := u) (v := v')
      (fun q => by
        rw [hu, ContinuousMap.div_apply, Circle.coe_div, norm_div, Complex.ofReal_div,
          div_mul_div_comm, ← hcφ, ← hcφ])
      hva hvb
    have hscale : ∀ (r : ℂ) (v : ℂ × ℂ), r ≠ 0 → v ≠ 0 → ((r * v.1, r * v.2) : ℂ × ℂ) ≠ 0 :=
      fun r v hr hv h => hv (Prod.ext
        ((mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hr)
        ((mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hr))
    rw [← hus₀ s, ← hus₀ t]
    refine mk_eq_mk_of_lifts he (hu₀ s) (hu₀ t) F.isClosed_below G.isClosed_below
      (by rw [hFb, hGb, hH]) (hs₁ s) ((hs₂ s).mono hGK)
      (s₁' := fun q => (f q * (s₁ t q).1, f q * (s₁ t q).2))
      (s₂' := fun q => (g q * (s₂ t q).1, g q * (s₂ t q).2))
      ((hf.mul (hs₁ t).fst).prodMk (hf.mul (hs₁ t).snd))
      ((hg.mul ((hs₂ t).mono hGK).fst).prodMk (hg.mul ((hs₂ t).mono hGK).snd))
      (hs₁p s) (fun q hq => hs₂p s q (hGK hq))
      (fun q hq => ⟨(hs₁p t q hq).1.mul _, hscale _ _ (hf0 q hq) (hs₁p t q hq).2⟩)
      (fun q hq => ⟨(hs₂p t q (hGK hq)).1.mul _, hscale _ _ (hg0 q hq) (hs₂p t q (hGK hq)).2⟩)
      fun q hq => ?_
    have hql : q ∈ F.level := hFl.ge ⟨hFb ▸ hq.1, hGb ▸ hq.2⟩
    have hs0 := hφ0 s q hql
    have ht0 := hφ0 t q hql
    have hg' := hg0 q hq.2
    have e1 : ∀ (r : Manifold.VectorFieldClass (𝓡 3) Y),
        s₂ r q = ((φ r q)⁻¹ * (s₁ r q).1, (φ r q)⁻¹ * (s₁ r q).2) := fun r => by
      rw [hfac r q hql]
      simp [inv_mul_cancel_left₀ (hφ0 r q hql)]
    conv_lhs => rw [e1 s]
    have e2 : ((g q * (s₂ t q).1, g q * (s₂ t q).2) : ℂ × ℂ) =
        ((φ s q)⁻¹ * (f q * (s₁ t q).1), (φ s q)⁻¹ * (f q * (s₁ t q).2)) := by
      rw [e1 t, hfg q hql]
      refine Prod.ext ?_ ?_ <;> field_simp
    rw [e2, spinorFactor_mul (hs₁p s q hq.1).2,
      spinorFactor_mul (hscale _ _ (hf0 q hq.1) (hs₁p t q hq.1).2)]
  · -- the pairing
    have hPc := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
    obtain ⟨-, A', -, hA'⟩ := exists_jumps ha hb hab.crosses x₀.2 hP
    obtain ⟨Φ, ρ, hΦ⟩ := exists_band_jumps B hι.contMDiff hemb hι.injective_mfderiv hιl hLc hLi hτ
      hsign ha hb hFc' hPc hA
    obtain ⟨Φ', ρ', hΦ'⟩ := exists_band_jumps B' hι.contMDiff hemb hι.injective_mfderiv
      (hιl.trans hlev.symm) hLc.neg hLi₂ hτ
      hsign₂ hb ha hGc' (fun p hp => by rw [union_comm] at hp ⊢; exact hPc p hp) hA'
    set ψ := extend D.inclusion P 0
    have hψι : ∀ p, ψ (D.inclusion p) = P p := fun p => hemb.injective.extend_apply P 0 p
    have hψ : Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
        (Manifold3.circleSet fun j => D.inclusion ∘ D.upper j)
        (range fun _ : Fin 1 => D.inclusion D.basepoint) ψ := by
      have h := Diag.isPeriodicDomain_image hemb (φ := ψ) (h := by
        rwa [show ψ ∘ D.inclusion = P from funext hψι])
      rwa [image_univ, hι.range_eq, image_iUnion, image_iUnion, image_singleton,
        ← range_const (ι := Fin 1), funext fun i => (range_comp D.inclusion (D.lower i)).symm,
        funext fun j => (range_comp D.inclusion (D.upper j)).symm] at h
    have hread : ∀ {q : Y}, q ∈ F.level → ψ q = P (invFun D.inclusion q) := fun {q} hq => by
      obtain ⟨p, rfl⟩ := hιl.ge hq
      rw [hψι, leftInverse_invFun hemb.injective p]
    have hev : ∀ {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), |δ| ≤ e := fun he' =>
      eventually_of_mem (Ioo_mem_nhdsGT he') fun δ hδ => by rw [abs_of_pos hδ.1]; exact hδ.2.le
    obtain ⟨θ, hθ, hθ1, hdual, hθslab⟩ := exists_dual_slab hD F hFb hFl (fun i => hFc i) G hGb
      (hGl.trans (inter_comm _ _)) (fun j => hGc j) B B' hψ
      (a := fun i => τ * ρ i * B.o i * A i) (b := fun j => τ * ρ' j * B'.o j * A' j)
      (fun i θ hθ => by
        have hl : ∀ d, |d| ≤ B.ε i → ∀ θ, B.param i (d, θ) ∈ F.level := fun d hd θ =>
          hBl i (mem_image_of_mem _ ⟨abs_le.1 hd, mem_univ _⟩)
        obtain ⟨p, hp⟩ := hιl.ge (hl 0 (by simpa using (B.ε_pos i).le) θ)
        have hnot : invFun D.inclusion (B.param i (0, θ)) ∉ ⋃ k, range (D.upper k) :=
            fun h => hθ (by
          rw [← hp, leftInverse_invFun hemb.injective p] at h
          obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
          exact hp ▸ mem_iUnion.2 ⟨k, u, congrArg D.inclusion hu⟩)
        filter_upwards [(hΦ i).2.2.2.2.2 θ hnot, hev (B.ε_pos i)] with δ hδ hδe
        rw [hread (hl δ hδe θ), hread (hl _ ((abs_neg δ).le.trans hδe) θ), hδ])
      (fun j θ hθ => by
        have hl : ∀ d, |d| ≤ B'.ε j → ∀ θ, B'.param j (d, θ) ∈ F.level := fun d hd θ =>
          hBl' j (mem_image_of_mem _ ⟨abs_le.1 hd, mem_univ _⟩)
        obtain ⟨p, hp⟩ := hιl.ge (hl 0 (by simpa using (B'.ε_pos j).le) θ)
        have hnot : invFun D.inclusion (B'.param j (0, θ)) ∉ ⋃ k, range (D.lower k) := fun h =>
          hθ (by
            rw [← hp, leftInverse_invFun hemb.injective p] at h
            obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
            exact hp ▸ mem_iUnion.2 ⟨k, u, congrArg D.inclusion hu⟩)
        filter_upwards [(hΦ' j).2.2.2.2.2 θ hnot, hev (B'.ε_pos j)] with δ hδ hδe
        rw [hread (hl δ hδe θ), hread (hl _ ((abs_neg δ).le.trans hδe) θ), hδ]) 3
    obtain ⟨u, hu, hus, huc, hud⟩ := exists_smooth_field_near he (hu₀ s)
    have hm : ∀ i, Winds (fun r => spinorFactor (s₂ s (B.param i (B.ε i, r)))
        (s₁ s (B.param i (B.ε i, r)))) (ρ i * Circle.degree ((c s).comp (a' i))) := fun i =>
      FarFloer.Cosmetic.winds_edge_of_degree B i (hBl i) (a' i) (hΦ i).1 (hΦ i).2.1 (hΦ i).2.2.1
        (hΦ i).2.2.2.1 (hΦ i).2.2.2.2.1 (hφc s) (hφ0 s) (hcφ s) (abs_of_pos (B.ε_pos i)).le
    have hdeg := degree_eq_sum_slab B o ho hθ hθ1 le_rfl hθslab hus hu.2.1 (hn₀ s)
      (fun q => by simpa only [hn₀def, ← frameMap_apply he] using hud q) (hs₁ s) (hs₁p s)
      (hs₂ s) (hs₂p s) hm
    have hk : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) ψ s
        (-2 * τ * (A ⬝ᵥ fun i => Circle.degree ((c s).comp (a' i)))) := by
      refine ⟨e, he, u, hu, θ, ho, huc.trans (hus₀ s), hus, hθ, hθ1, hdual, ?_⟩
      rw [hdeg]
      simp only [dotProduct, Pi.neg_apply]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases B.o_eq i with h₁ | h₁ <;> rcases (hΦ i).1 with h₂ | h₂ <;> rw [h₁, h₂] <;>
        push_cast <;> ring
    have := SpinAdmissible.hasChernPairing_unique hD hzero hk
    rcases hτ with rfl | rfl <;> linarith

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
