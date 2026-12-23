/-
The band which frees the oval round the vertical line of a crossing.
-/
import Canon.Lemmas.Lasagna.Twist.Winding.Agree
import Canon.Lemmas.Lasagna.Twist.Winding.Bands
import Canon.Lemmas.Lasagna.Twist.Winding.Moves
import Canon.Lemmas.Lasagna.Twist.Winding.Pictures
import Canon.Lemmas.Lasagna.Twist.Winding.SecondChart

/-!
# The second band

In the coordinates of the second plane the link with the oval round its vertical line is reached
by one merge from an isotopic copy of the link together with two linked ovals inside a ball that
the copy does not meet.

## Main results

* `Lasagna.Winding.linkedBall`: the ball of the two ovals.
* `Lasagna.SphereLink.IsCrossingChange.exists_secondBand`: the band.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Winding

/-- The second plane off the straight line. -/
def sideDomain : Set Slice := {p | p.1 ≠ ((-13 / 2 : ℝ) : ℂ)}

/-- The ball of the two linked ovals, in the coordinates of the second plane. -/
def linkedBall : Set Slice := ball ((2 : ℂ), (0 : ℝ)) 5

/-- The domain is open. -/
theorem isOpen_sideDomain : IsOpen sideDomain := isOpen_ne.preimage continuous_fst

/-- The straight line is what lies over `-13/2`. -/
theorem secondMap_mem_range_graphPoint_iff {p : Slice} :
    secondMap p ∈ range (graphPoint 0) ↔ p ∉ sideDomain := by
  constructor
  · rintro ⟨y, hy⟩ hp
    refine hp ?_
    rw [← secondInv_secondMap p, ← hy, secondInv_graphPoint]
  · intro hp
    refine ⟨p.2, ?_⟩
    rw [← secondMap_secondInv (graphPoint 0 p.2), secondInv_graphPoint]
    exact congrArg secondMap (Prod.ext (not_not.1 hp).symm rfl)

/-- The domain without the oval lies in the one without the line. -/
theorem secondDomain_subset_sideDomain : secondDomain ⊆ sideDomain := fun p hp => by
  by_contra h
  exact hp (Or.inl (secondMap_mem_range_graphPoint_iff.2 h))

/-- The second chart read in the first. -/
theorem tangentMap_comp_secondMap {q : Slice → S3} (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (x u : Slice) :
    tangentMap 𝓘(ℝ, Slice) (𝓡 3) (q ∘ secondMap)
        (⟨x, u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
      tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨secondMap x, fderiv ℝ secondMap x u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := by
  rw [tangentMap_comp_at _ (hq.mdifferentiableAt (by simp))
    (contDiff_secondMap.contMDiff.mdifferentiableAt (by simp))]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  exact congrArg (fun φ : Slice →L[ℝ] Slice => φ u) mfderiv_eq_fderiv

/-- The second chart is an immersion. -/
theorem mfderiv_comp_secondMap_injective {q : Slice → S3}
    (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (p : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (q ∘ secondMap) p) := by
  rw [mfderiv_comp p (hq.mdifferentiableAt (by simp))
    (contDiff_secondMap.contMDiff.mdifferentiableAt (by simp))]
  refine (himm _).comp ?_
  rw [mfderiv_eq_fderiv]
  exact fderiv_secondMap_injective p

/-- The velocity of the graph in the second plane is the vertical one. -/
theorem fderiv_secondMap_deriv_graphPoint (r : ℝ) :
    fderiv ℝ secondMap (graphPoint (25 / 4) r) (deriv (graphPoint (25 / 4)) r) =
      ((0 : ℂ), (1 : ℝ)) := by
  have hg : DifferentiableAt ℝ (graphPoint (25 / 4)) r :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
      contDiff_heightBump))).add ((Complex.ofRealCLM.contDiff (n := ∞)).mul
        contDiff_const)).prodMk contDiff_const).differentiable (by simp) r
  have h1 := (contDiff_secondMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    hg.hasDerivAt
  rw [show secondMap ∘ graphPoint (25 / 4) = fun r => ((1 : ℂ), r) from
    funext secondMap_graphPoint] at h1
  exact h1.unique ((hasDerivAt_const r (1 : ℂ)).prodMk (hasDerivAt_id r))

end Winding

namespace SphereLink

open Winding

/-- **The vertical line as the graph of the second plane.** -/
theorem IsCrossingChange.isPlanarLevel_secondMap {q : Slice → S3} {K K' : SphereLink}
    (h : IsCrossingChange q K K') :
    K.IsPlanarLevel (q ∘ secondMap) sideDomain fun w => -graphLevel (25 / 4) w := by
  have hline : ∀ {p}, p ∈ sideDomain → ∀ y, q (secondMap p) ≠ q (graphPoint 0 y) :=
    fun {p} hp y e => secondMap_mem_range_graphPoint_iff.1 ⟨y, (h.injective e).symm⟩ hp
  have hmem : ∀ r, graphPoint (25 / 4) r ∈ sideDomain := fun r e => by
    have h1 := congrArg Complex.re e
    obtain ⟨k0, -⟩ := heightBump_mem r
    simp [graphPoint] at h1
    nlinarith
  refine isPlanarLevel_graph (fun p hp => ?_) (fun v hv => ?_) fun v hv => ?_
  · show q (secondMap p) ∈ K.carrier ↔ _
    rw [h.picture.mem_carrier h.injective]
    constructor
    · rintro (h1 | ⟨y, hy⟩)
      · refine ⟨(secondMap p).2, secondMap_injective ?_⟩
        rw [secondMap_graphPoint]
        exact Prod.ext h1 rfl
      · exact absurd (congrArg q hy) (hline hp y)
    · rintro ⟨r, rfl⟩
      exact Or.inl (by rw [secondMap_graphPoint])
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [h.picture.mem_tangents v ⟨secondMap p, hpv⟩]
    refine exists_congr fun l => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro (⟨r, rfl⟩ | ⟨y, rfl⟩)
      · refine ⟨r, hmem r, ?_⟩
        rw [tangentMap_comp_secondMap h.contMDiff, secondMap_graphPoint, map_smul,
          fderiv_secondMap_deriv_graphPoint]
        simp
      · exact absurd hpv (hline hp y)
    · rintro ⟨r, -, rfl⟩
      refine Or.inl ⟨r, ?_⟩
      rw [tangentMap_comp_secondMap h.contMDiff, secondMap_graphPoint, map_smul,
        fderiv_secondMap_deriv_graphPoint]
      simp
  · obtain ⟨p, hp, hpv⟩ := hv
    rw [h.picture.mem_framing v ⟨secondMap p, hpv⟩]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨y, rfl⟩)
      · refine ⟨r, hmem r, ?_⟩
        rw [tangentMap_comp_secondMap h.contMDiff, secondMap_graphPoint, fderiv_secondMap_normal]
      · exact absurd hpv (hline hp y)
    · rintro ⟨r, -, rfl⟩
      refine Or.inl ⟨r, ?_⟩
      rw [tangentMap_comp_secondMap h.contMDiff, secondMap_graphPoint, fderiv_secondMap_normal]

/-- **The band that frees the oval.**  An isotopic copy `K₁` of the first link misses the closure
of a ball which holds the oval `M` and a linked oval `N`, and the union `T` of all three and the
union `U` of the first link with `M` are carried to the two ends of a merge. -/
theorem IsCrossingChange.exists_secondBand {q : Slice → S3} {K K' M U : SphereLink}
    (h : IsCrossingChange q K K')
    (hMc : M.carrier = q '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)))
    (ht : U.tangents = K.tangents ∪ M.tangents) (hf : U.framing = K.framing ∪ M.framing) :
    ∃ (g d d' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K₁ N H T L L' : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl g ∧ K.IsMappedTo g K₁ ∧ (∀ y ∉ range q, g y = y) ∧
      N.carrier = (q ∘ secondMap) '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
      N.IsPlanarLevel (q ∘ secondMap) ovalPart (fun w => -straightLevel w) ∧
      Disjoint N.carrier M.carrier ∧
      H.tangents = N.tangents ∪ M.tangents ∧ H.framing = N.framing ∪ M.framing ∧
      H.carrier ⊆ (q ∘ secondMap) '' linkedBall ∧
      Disjoint K₁.carrier ((q ∘ secondMap) '' closure linkedBall) ∧
      T.tangents = K₁.tangents ∪ H.tangents ∧ T.framing = K₁.framing ∪ H.framing ∧
      Manifold.IsSmoothlyIsotopicRefl d ∧ T.IsMappedTo d L ∧ (∀ y ∉ range q, d y = y) ∧
      Manifold.IsSmoothlyIsotopicRefl d' ∧ U.IsMappedTo d' L' ∧ (∀ y ∉ range q, d' y = y) ∧
      IsMergeMove (q ∘ secondMap) secondDomain bandFamily L L' := by
  set q₂ := q ∘ secondMap with hq₂
  have hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q₂ :=
    h.contMDiff.comp contDiff_secondMap.contMDiff
  have hinj : Injective q₂ := h.injective.comp secondMap_injective
  have himm := mfderiv_comp_secondMap_injective h.contMDiff h.mfderiv_injective
  have hrange : ∀ {V : Set Slice}, ∀ y ∉ range q, y ∉ q₂ '' V := fun y hy ⟨p, _, e⟩ =>
    hy ⟨_, e⟩
  -- the oval misses the second domain
  have hMV : ∀ p ∈ secondDomain, q₂ p ∉ M.carrier := fun p hp hM => by
    rw [hMc] at hM
    obtain ⟨x, hx, e⟩ := hM
    exact hp (Or.inr (h.injective e ▸ hx))
  have hK := h.isPlanarLevel_secondMap
  -- the vertical line pushed past the second plane's middle
  obtain ⟨θ, hθ, hθs⟩ := exists_isSupportedFamily_graph (a := -4) (c := 25 / 4) (by norm_num)
    (O := {w : ℂ | -6 < w.re}) (isOpen_lt continuous_const Complex.continuous_re)
    (fun w hw => lt_of_lt_of_le (by norm_num) hw.1.1)
  obtain ⟨g, K₁, hg, hKK₁, hK₁, hgo⟩ := hK.exists_moved (h := fun w => -graphLevel 0 w)
    isOpen_sideDomain hq.contMDiffOn hinj.injOn (fun p _ => himm p) hθ
    (fun w (hw : -6 < w.re) (e : w = ((-13 / 2 : ℝ) : ℂ)) => by
      rw [e, Complex.ofReal_re] at hw
      linarith)
    ((contDiff_graphLevel _).differentiable (by simp)).neg
    ((contDiff_graphLevel _).differentiable (by simp)).neg
    (fun w _ _ e => by
      have e1 := congrArg (fun φ : ℂ →L[ℝ] ℝ => φ 1) e
      simp [fderiv_fun_neg, fderiv_graphLevel] at e1)
    (fun w => by
      have e := hθs w
      simp only [graphLevel, zero_mul, sub_zero, Real.sign_neg]
      rw [show (θ 1 w).re + 4 = (θ 1 w).re - -4 by ring, e]
      ring_nf)
  -- the linked oval and the ball
  obtain ⟨N, hNc, hN⟩ := exists_ovalLink hq hinj himm
  have hoval : ∀ θ, ((ovalPoint θ, (0 : ℝ)) : Slice) ∈ secondDomain := fun θ =>
    mem_secondDomain_of_bandLevel (s := 0) (by simp) (mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩).2
  have hNV : N.carrier ⊆ q₂ '' secondDomain := by
    rw [hNc]
    rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    exact ⟨_, hoval θ, rfl⟩
  have hNM : Disjoint N.carrier M.carrier := Set.disjoint_left.2 fun x hx hxM => by
    obtain ⟨p, hp, rfl⟩ := hNV hx
    exact hMV p hp hxM
  obtain ⟨H, hHt, hHf⟩ := N.exists_union M hNM
  have hbox : ∀ θ, (ovalPoint θ).re ∈ Ioc (-1 : ℝ) 3 ∧ |(ovalPoint θ).im| ≤ 1 := fun θ => by
    obtain ⟨h1, h0⟩ := mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩
    rcases mem_box_or_forall_of_bandLevel (by simp) h0 with hb | hall
    · exact ⟨⟨h1, hb.1.2⟩, abs_le.2 hb.2⟩
    · have e0 := hall 0
      have e1 := hall 1
      simp only [bandLevel] at e0 e1
      have := cubic_eq_zero_iff.1 (show cubic (ovalPoint θ).re = 0 by linarith)
      linarith
  have hHB : H.carrier ⊆ q₂ '' linkedBall := by
    rw [carrier_eq_union hHt, hNc, hMc]
    rintro _ (⟨_, ⟨θ, rfl⟩, rfl⟩ | ⟨_, ⟨θ, rfl⟩, rfl⟩)
    · refine ⟨_, ?_, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := hbox θ
      rw [linkedBall, mem_ball, Prod.dist_eq, max_lt_iff, Complex.dist_eq, dist_self]
      refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, by norm_num⟩
      have : |(ovalPoint θ - 2).re| ≤ 3 := by
        rw [Complex.sub_re, abs_le]
        constructor <;> simp <;> linarith
      simp only [Complex.sub_im, Complex.im_ofNat, sub_zero] at this ⊢
      linarith
    · refine ⟨secondInv (ovalPoint θ, 0), ?_, congrArg q (secondMap_secondInv _)⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := hbox θ
      rw [linkedBall, mem_ball, Prod.dist_eq, max_lt_iff, Complex.dist_eq, Real.dist_eq]
      refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, ?_⟩
      · simp [secondInv, heightBump_zero]
        rw [abs_lt]
        constructor <;> linarith
      · simp [secondInv]
        linarith
  have hcl : closure linkedBall ⊆ sideDomain := by
    rw [linkedBall, closure_ball _ (by norm_num)]
    intro p hp e
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Complex.dist_eq, e] at hp
    have := (Complex.abs_re_le_norm _).trans hp.1
    norm_num at this
  have hK₁B : Disjoint K₁.carrier (q₂ '' closure linkedBall) :=
    Set.disjoint_right.2 fun x hx hxK => by
      obtain ⟨p, hp, rfl⟩ := hx
      have h0 := ((hK₁.mem_carrier p (hcl hp)).1 hxK).2
      rw [linkedBall, closure_ball _ (by norm_num), mem_closedBall, Prod.dist_eq, max_le_iff,
        Complex.dist_eq] at hp
      have h1 := (Complex.abs_re_le_norm _).trans hp.1
      simp only [graphLevel, zero_mul, sub_zero, neg_eq_zero] at h0
      rw [Complex.sub_re, show p.1.re = -4 by linarith] at h1
      norm_num at h1
  have hK₁H : ∀ x ∈ H.carrier, x ∉ K₁.carrier := fun x hx hxK =>
    Set.disjoint_left.1 hK₁B hxK (image_mono subset_closure (hHB hx))
  obtain ⟨T, hTt, hTf⟩ := K₁.exists_union H (Set.disjoint_right.2 hK₁H)
  have hHN : N.carrier ⊆ H.carrier := carrier_eq_union hHt ▸ subset_union_left
  have hHM : M.carrier ⊆ H.carrier := carrier_eq_union hHt ▸ subset_union_right
  obtain ⟨T₀, hT₀t, hT₀f⟩ := K₁.exists_union N
    (Set.disjoint_right.2 fun x hx => hK₁H x (hHN hx))
  have hTt' : T.tangents = T₀.tangents ∪ M.tangents := by rw [hTt, hHt, hT₀t, union_assoc]
  have hTf' : T.framing = T₀.framing ∪ M.framing := by rw [hTf, hHf, hT₀f, union_assoc]
  have hT : IsPlanarLevel T q₂ secondDomain fun w => -straightLevel w :=
    ((hK₁.restrict hinj.injOn secondDomain_subset_sideDomain).union_oval isOpen_secondDomain hinj
      hNc hN hT₀t hT₀f).of_mem_iff fun v hv =>
        mem_iff_of_union hTt' hTf' (by obtain ⟨p, hp, e⟩ := hv; exact e ▸ hMV p hp)
  have hU : U.IsPlanarLevel q₂ secondDomain fun w => -graphLevel (25 / 4) w :=
    (hK.restrict hinj.injOn secondDomain_subset_sideDomain).of_mem_iff fun v hv =>
      mem_iff_of_union ht hf (by obtain ⟨p, hp, e⟩ := hv; exact e ▸ hMV p hp)
  have hband : ∀ s, Differentiable ℝ fun w => -bandLevel s w := fun s =>
    ((contDiff_bandLevel.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).neg
  have hreg : ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ w, ((w, 0) : Slice) ∈ secondDomain →
      -bandLevel s w = 0 → fderiv ℝ (fun z => -bandLevel s z) w ≠ 0 := fun s hs w _ h0 => by
    rw [fderiv_fun_neg]
    exact neg_ne_zero.2 (fderiv_bandLevel_ne_zero_of_end hs (neg_eq_zero.1 h0))
  obtain ⟨η, hη, hηs⟩ := exists_isSupportedFamily_straighten
  obtain ⟨η', hη', hinv⟩ := hη.exists_inverse
  obtain ⟨d, L, hd, hTL, hL, hdo⟩ := hT.exists_moved (h := fun w => -bandLevel 0 w)
    isOpen_secondDomain hq.contMDiffOn hinj.injOn (fun p _ => himm p) hη'
    (fun w hw => mem_secondDomain (Or.inr ⟨fun e => by linarith [hw.1.1],
      fun e => by linarith [hw.1.2], by linarith [hw.1.2]⟩))
    ((contDiff_straightLevel.differentiable (by simp)).neg) (hband 0) (hreg 0 (Or.inl rfl))
    (fun w => by
      have e := hηs (η' 1 w)
      rw [(hinv 1 w).2] at e
      rw [Real.sign_neg, Real.sign_neg, e]
      simp [bandLevel])
  obtain ⟨φ, hφ, hφs⟩ := exists_isSupportedFamily_pass
  obtain ⟨φ', hφ', hinv'⟩ := hφ.exists_inverse
  obtain ⟨d', L', hd', hUL, hL', hdo'⟩ := hU.exists_moved (h := fun w => -bandLevel 1 w)
    isOpen_secondDomain hq.contMDiffOn hinj.injOn (fun p _ => himm p) hφ'
    (fun w hw => mem_secondDomain_of_mem_passDomain hw)
    ((contDiff_graphLevel (25 / 4)).differentiable (by simp)).neg (hband 1)
    (hreg 1 (Or.inr rfl))
    (fun w => by
      have e := hφs (φ' 1 w)
      rw [(hinv' 1 w).2] at e
      rw [Real.sign_neg, Real.sign_neg, e]
      norm_num [bandLevel])
  refine ⟨g, d, d', K₁, N, H, T, L, L', hg, hKK₁,
    fun y hy => (hgo y (hrange y hy)).self_of_nhds, hNc, hN, hNM, hHt, hHf, hHB, hK₁B, hTt, hTf,
    hd, hTL, fun y hy => (hdo y (hrange y hy)).self_of_nhds, hd', hUL,
    fun y hy => (hdo' y (hrange y hy)).self_of_nhds,
    isMergeMove_bandLevel isOpen_secondDomain hq.contMDiffOn hinj.injOn (fun p _ => himm p) hL hL'
      (fun s hs w h0 => mem_secondDomain_of_bandLevel hs h0) fun v hv => ?_⟩
  have h1 := mem_iff_of_eventuallyEq hTL (hdo _ hv)
  have h2 := mem_iff_of_eventuallyEq hUL (hdo' _ hv)
  suffices h4 : (v ∈ T.tangents ↔ v ∈ U.tangents) ∧ (v ∈ T.framing ↔ v ∈ U.framing) from
    ⟨h1.1.symm.trans (h4.1.trans h2.1), h1.2.symm.trans (h4.2.trans h2.2)⟩
  have hvN : v.proj ∉ N.carrier := fun hN' => hv (hNV hN')
  by_cases hvM : v.proj ∈ M.carrier
  · have hvK : v.proj ∉ K.carrier := by
      rw [hMc] at hvM
      obtain ⟨_, ⟨θ, rfl⟩, e⟩ := hvM
      rw [← e, h.picture.mem_carrier h.injective]
      obtain ⟨h1, h0⟩ := mem_range_ovalPoint_iff.1 ⟨θ, rfl⟩
      rintro (h1' | ⟨y, hy⟩)
      · refine bandLevel_ne_zero (s := 0) (by simp) (w := ovalPoint θ) ?_
          (Or.inr (Or.inl ⟨?_, ?_⟩)) h0 <;> rw [show ovalPoint θ = 1 from h1'] <;> simp
      · have e' := congrArg (fun p : Slice => p.1.re) hy
        simp [graphPoint] at e'
        linarith
    have hvK₁ : v.proj ∉ K₁.carrier := hK₁H _ (hHM hvM)
    have hvT₀ : v.proj ∉ T₀.carrier := by
      rw [carrier_eq_union hT₀t]
      exact fun h' => h'.elim hvK₁ hvN
    have a1 := mem_iff_of_union (K := M) (M := T₀) (U := T) (by rw [hTt', union_comm])
      (by rw [hTf', union_comm]) hvT₀
    have a2 := mem_iff_of_union (K := M) (M := K) (U := U) (by rw [ht, union_comm])
      (by rw [hf, union_comm]) hvK
    exact ⟨a1.1.symm.trans a2.1, a1.2.symm.trans a2.2⟩
  · have a1 := mem_iff_of_union hTt' hTf' hvM
    have a2 := mem_iff_of_union hT₀t hT₀f hvN
    have a3 := mem_iff_of_union ht hf hvM
    have a4 := mem_iff_of_eventuallyEq hKK₁ (hgo v.proj fun ⟨p, hp, e⟩ => by
      by_cases hp' : p ∈ secondDomain
      · exact hv ⟨p, hp', e⟩
      · rcases not_not.1 hp' with hl | hl
        · exact secondMap_mem_range_graphPoint_iff.1 hl hp
        · exact hvM (hMc ▸ ⟨_, hl, e⟩))
    exact ⟨(a1.1.symm.trans a2.1.symm).trans (a4.1.symm.trans a3.1),
      (a1.2.symm.trans a2.2.symm).trans (a4.2.symm.trans a3.2)⟩

end SphereLink

end Lasagna

end
