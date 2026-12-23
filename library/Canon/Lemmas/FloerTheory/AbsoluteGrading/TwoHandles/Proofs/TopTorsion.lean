/-
Torsion at a point of the pair of the meridians and framings.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.ChernSplice
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.Manifold3.HandleslideDegree
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# Torsion between the meridians and the framings

In a triple subordinate to a framed link the periodic domains of the pair of the last two families
have no jump across a meridian, and a circle that is no meridian has intersection number zero with
its partner.  So these domains pair to zero with every triply periodic domain.  When the square of
the first Chern class of a class of triangles exists, its value on them is therefore zero, and
since splicing a disc moves `μ - 2 n_z` by this value, every class of discs from the vertex between
the two families to itself has `μ = 2 n_z`.

## Main results

* `FloerTheory.AbsoluteGrading.pairing_eq_zero`: the domains of the pair pair to zero.
* `FloerTheory.AbsoluteGrading.eq_two_mul_of_chernSquare`: the discs at the vertex.
* `FloerTheory.AbsoluteGrading.isTorsionAt_of_chernSquare`: the vertex has torsion.
-/

open scoped Manifold ContDiff
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
  FloerTheory.NegativeDefinite

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- A domain of the last pair has no jump across the circles of the first family. -/
theorem eq_zero_of_hasCircleJump_first (hT : IsPointedTriple a b c z) {R f : S → ℤ} {k : ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ b) (range ∘ c),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) p, f q = f p)
    (he : ∀ p ∈ offTriple a b c, R p + k = f p) {i : Fin d} {j : ℤ}
    (hj : HasCircleJump R (otherCircles a (Manifold3.circleSet b ∪ Manifold3.circleSet c) i) (a i)
      j) :
    j = 0 := by
  obtain ⟨-, ha, hb, hc, hab, hac, -, -⟩ := hT
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  have hc' := hc.isCurveFamily
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨s, hs, hv⟩ := exists_notMem_otherCircles ha' (T := Manifold3.circleSet b ∪
    Manifold3.circleSet c) (by
      rw [inter_union_distrib_left]
      exact (finite_curves_inter ha' hb' hab.crosses).union
        (finite_curves_inter ha' hc' hac.crosses)) i
  have hset : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (Manifold3.circleSet g) :=
    fun hg => isClosed_iUnion_of_finite fun l => (isCompact_range (hg.continuous l)).isClosed
  have hclo : IsClosed (otherCircles a (Manifold3.circleSet b ∪ Manifold3.circleSet c) i) :=
    ((hset hb').union (hset hc')).union ((Set.toFinite _).isClosed_biUnion fun l _ =>
      (isCompact_range (ha'.continuous l)).isClosed)
  have hfree : HasFreePoint (offTriple a b c)
      (otherCircles a (Manifold3.circleSet b ∪ Manifold3.circleSet c) i) (a i) := by
    refine hasFreePoint_of_point ?_ hclo (ha'.continuous i) (ha'.injective i) hs hv
    intro p hp h
    rcases h with (h | h) | h
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      rcases eq_or_ne l i with rfl | hne
      exacts [hp (Or.inr hl), hp (Or.inl (Or.inr (mem_iUnion₂.2 ⟨l, hne, hl⟩)))]
    · exact hp (Or.inl (Or.inl (Or.inl h)))
    · exact hp (Or.inl (Or.inl (Or.inr h)))
  refine HasCircleJump.eq_of_eqOn hfree hj (P' := fun p => f p - k) (fun t ht => ?_) fun p hp =>
    eq_sub_iff_add_eq.2 (he p hp)
  have hmem : a i t ∈ offCurves (range ∘ b) (range ∘ c) := fun h => ht (Or.inl h)
  have hside : ∀ w : ℂ, ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0),
      (chartAt ℂ (a i t)).symm (chartAt ℂ (a i t) (a i t) + r * w) ∈
        connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) (a i t) := fun w => by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (ContinuousAt.comp (g := (chartAt ℂ (a i t)).symm)
      (f := fun r : ℝ => chartAt ℂ (a i t) (a i t) + r * w) (x := 0) ?_
        (by fun_prop)).eventually_mem
      ((isOpen_offCurves hb'.isClosed_range hc'.isClosed_range).connectedComponentIn.mem_nhds ?_)
    · simpa using (chartAt ℂ (a i t)).continuousAt_symm
        ((chartAt ℂ (a i t)).map_source (mem_chart_source ℂ (a i t)))
    · simp only [Function.comp_apply]
      rw [Complex.ofReal_zero, zero_mul, add_zero,
        (chartAt ℂ (a i t)).left_inv (mem_chart_source ℂ (a i t))]
      exact mem_connectedComponentIn hmem
  filter_upwards [hside (Complex.I * velocity (a i) t),
    hside (-(Complex.I * velocity (a i) t))] with r h₁ h₂
  simp only [mul_neg, ← sub_eq_add_neg] at h₂
  simp only [hf _ hmem _ h₁, hf _ hmem _ h₂, sub_self]

/-- A periodic domain of the last pair has no jump across a circle that meets only its partner,
once. -/
theorem eq_zero_of_meet_once (hT : IsPointedTriple a b c z) {P : S → ℤ} {jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P 0 jb jc) {i j : Fin d}
    (hne : ∀ l, l ≠ i → Disjoint (range (b l)) (range (c j)))
    (h1 : (range (b i) ∩ range (c j)).ncard = 1) : jb i = 0 := by
  have := hT.1.compactSpace
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 h1
  have hs := sum_smul_degree_eq_zero hT hP
  have hb := hT.2.2.1
  have hc := hT.2.2.2.1
  have hbc := hT.2.2.2.2.2.2.1
  obtain ⟨u, hu, hu0⟩ := exists_isDualClass (hc.1 j)
  have h0 := LinearMap.congr_fun hs u
  obtain ⟨w, rfl⟩ := cls_surjective u
  simp only [LinearMap.add_apply, circleSum_cls, LinearMap.zero_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add] at h0
  have hswap : ∀ l s t, c j s = b l t → crossingSign (c j) (b l) s t ≠ 0 := fun l s t e h => by
    rw [Reflection.crossingSign_swap, neg_eq_zero] at h
    exact hbc l j t s e.symm h
  have hcc : ∀ l, Circle.degree (w.comp ⟨c l, hc.isCurveFamily.continuous l⟩) = 0 := fun l => by
    rcases eq_or_ne l j with rfl | hlj
    · exact hu0
    · have hdis := hc.isCurveFamily.disjoint hlj
      refine (hu (c l) (hc.1 l) fun s t e => ?_).trans (algebraicIntersection_eq_zero_of_disjoint
        hdis.symm)
      exact absurd ⟨s, e⟩ (disjoint_left.1 hdis (mem_range_self t))
  have hcb : ∀ l, Circle.degree (w.comp ⟨b l, hb.isCurveFamily.continuous l⟩) =
      algebraicIntersection (c j) (b l) := fun l => hu (b l) (hb.1 l) (hswap l)
  simp only [hcc, hcb, mul_zero, Finset.sum_const_zero, add_zero] at h0
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun l _ hl => by
    rw [algebraicIntersection_eq_zero_of_disjoint (hne l hl).symm, mul_zero]] at h0
  have hsq := algebraicIntersection_mul_self_of_meet_once (hc.isCurveFamily.injective j)
    (hb.isCurveFamily.injective i) (p := p) (by rw [inter_comm, hp]) (hswap i)
  exact (mul_eq_zero.1 h0).resolve_right fun h => by simp [h] at hsq

/-- Two crossing circles, one homotopic to a simple closed curve on the other, have intersection
number zero. -/
theorem algebraicIntersection_eq_zero_of_homotopic [CompactSpace S] {γ δ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) {F : unitInterval × Circle → S}
    (hF : Continuous F) (hF0 : ∀ u, F (0, u) = γ u) (hinj : Injective fun u => F (1, u))
    (hr : range (fun u => F (1, u)) = range δ) : algebraicIntersection γ δ = 0 := by
  obtain ⟨u, hu, hu0⟩ := exists_isDualClass hγ
  obtain ⟨w, rfl⟩ := cls_surjective u
  have hgc : Continuous fun v => F (1, v) := hF.comp (by fun_prop)
  obtain ⟨ε, hε⟩ := Manifold3.exists_unit_degree_of_range_eq hδ.isEmbedding
    (hgc.isClosedEmbedding hinj).isEmbedding hr.symm (φ := w)
    (a := w.comp (circleMap hδ)) (a' := w.comp ⟨_, hgc⟩) (fun _ => rfl) fun _ => rfl
  have hhom : (circleMap hγ).Homotopic ⟨fun v => F (1, v), hgc⟩ :=
    ⟨⟨⟨F, hF⟩, hF0, fun _ => rfl⟩⟩
  have h := degree_eq_of_homotopic hhom (cls w)
  rw [hu0, degree_cls] at h
  rw [← hu δ hδ htr, degree_cls, hε, ← h, mul_zero]

/-- **The domains of the last pair pair to zero** in a subordinate position. -/
theorem pairing_eq_zero (hT : IsPointedTriple a b c z) {n : ℕ}
    (hs : HasSubordinatePosition b c z n) {P R : S → ℤ} {jb jc ra rb rc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P 0 jb jc) (hR : HasPeriodicBoundary a b c z R ra rb rc)
    {q : ℤ} (hq : HasIntersectionPairing a b c z P R q) : q = 0 := by
  obtain ⟨σ, L, -, hne, h1, h2⟩ := hs
  have := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  have hS := hasFreeSides_of_isPointedTriple hT
  rw [hq.eq_sum hS hP hR (fun _ _ => rfl) fun _ _ => rfl]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j (σ i) with rfl | hj
  · by_cases hi : i ∈ L
    · rw [eq_zero_of_meet_once hT hP (j := σ i)
        (fun l hl => hne l _ fun e => hl (σ.injective e).symm) (h1 i hi), zero_mul, zero_mul]
    · obtain ⟨-, F, hF, hF0, hinj, hr, -⟩ := h2 i hi
      rw [algebraicIntersection_eq_zero_of_homotopic (hT.2.2.1.1 i) (hT.2.2.2.1.1 _)
        (hT.2.2.2.2.2.2.1 i (σ i)) hF hF0 hinj hr, mul_zero]
  · rw [algebraicIntersection_eq_zero_of_disjoint (hne i j hj), mul_zero]

/-- **Torsion at the vertex between the meridians and the framings.** -/
theorem eq_two_mul_of_chernSquare [Nonempty S] {n : ℕ}
    (h : IsTwoHandleTriple a b c z n) {x θ y : SymmetricProductSpace S d}
    (hQd : HasQuadraticIndex a b c z x θ y)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y} {Q : ℚ}
    (hQ : HasTriangleChernSquare z ψ Q)
    (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) {μ m : ℤ}
    (hμ : IsMaslovIndex (range ∘ b) (range ∘ c) φ μ)
    (hm : IsClassMultiplicity (range ∘ b) (range ∘ c) z φ m) : μ = 2 * m := by
  obtain ⟨hT, hs⟩ := h
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hab := hT.2.2.2.2.1.crosses
  have hac := hT.2.2.2.2.2.1.crosses
  have hbc := hT.2.2.2.2.2.2.1.crosses
  have hzT : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hoff : ∀ {p}, p ∈ offTriple a b c → p ∈ offCurves (range ∘ b) (range ∘ c) := fun hp hm' =>
    hm'.elim (fun e => hp (Or.inl (Or.inr e))) fun e => hp (Or.inr e)
  -- splicing translates by a periodic domain of the pair
  obtain ⟨R, ⟨ja, jb, jc, hR⟩, k, hk⟩ :=
    exists_isTranslatedBy_of_vertices ha hb hc z ψ (spliceSecond φ ψ)
  have key : ∀ p ∈ offTriple a b c, R p + k = f p := fun p hp => by
    obtain ⟨l, hl, hl'⟩ := hk p hp
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    have e := (existsUnique_isTriangleMultiplicity hpa hpb hpc (spliceSecond φ ψ)).unique hl'
      (isTriangleMultiplicity_spliceSecond hpa hpb hpc ((hf p (hoff hp) _).2 rfl) hl)
    linarith
  obtain rfl : ja = 0 := funext fun i => eq_zero_of_hasCircleJump_first hT
    (fun p hp q hq => hf.eq_of_mem_connectedComponentIn hb.isClosed_range hc.isClosed_range hp hq)
    key (hR.2.2.1 i)
  have hRper : IsTriplyPeriodicDomain a b c z R := ⟨_, _, _, hR⟩
  -- the value of the first Chern class on it is zero
  obtain ⟨L, -, -, hL⟩ := hQd.exists_pairing ψ
  obtain ⟨L', hadd', -, hq'⟩ := hQd.quadratic ψ
  obtain ⟨R₀, e, Q₀, he, hR₀, hdual, -⟩ := hQ
  obtain ⟨l, hl, hpair⟩ := hdual R hRper
  obtain rfl : l = 0 := by
    obtain ⟨ra, rb, rc, -, -, -, hRb₀, -⟩ := id hR₀
    have h0 := pairing_eq_zero hT hs hR hRb₀ (hpair.symm hT)
    exact (mul_eq_zero.1 h0).resolve_left he.ne'
  obtain ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, e12⟩ := hl
  have hb₂ : HasPeriodicBoundary a b c z (-R) 0 (-jb) (-jc) := by
    simpa using hR.combination (-1) 0 hR
  obtain ⟨q₁, hq₁⟩ := hRper.exists_intersectionPairing hRper
  obtain ⟨q₂, hq₂⟩ := hRper.neg.exists_intersectionPairing hRper.neg
  obtain rfl := pairing_eq_zero hT hs hR hR hq₁
  obtain rfl := pairing_eq_zero hT hs hb₂ hb₂ hq₂
  obtain ⟨F, hF⟩ := hQd.exists_index ψ
  have e₁ := hq' ψ₁ _ _ F F₁ hRper t₁ hq₁ hF f₁
  have e₂ := hq' ψ₂ _ _ F F₂ hRper.neg t₂ hq₂ hF f₂
  have hFs : HasShiftedIndex z (spliceSecond φ ψ) (F + (μ - 2 * m)) := by
    obtain ⟨ν, l, hν, hl', rfl⟩ := hF
    exact ⟨μ + ν, m + l, Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμ hν,
      isTriangleMultiplicity_spliceSecond hza hzb hzc hm hl', by ring⟩
  have e₀ := hq' _ _ _ F (F + (μ - 2 * m)) hRper ⟨k, hk⟩ hq₁ hF hFs
  have hzero : IsTriplyPeriodicDomain a b c z 0 := by simpa using hRper.combination 0 0 hRper
  have hneg := hadd' R (-R) hRper hRper.neg
  have h00 := hadd' 0 0 hzero hzero
  rw [add_zero] at h00
  rw [add_neg_cancel] at hneg
  linarith

/-- **The top generator has torsion** in positive genus, when the square of the Chern class of
a class of triangles at it exists. -/
theorem isTorsionAt_of_chernSquare {B : PointedDiagram} (hk : B.k = 1) (hd : 0 < B.d)
    {a : Fin B.d → Circle → B.Surface} (m : Fin B.k) {n : ℕ}
    (h : IsTwoHandleTriple a B.lower B.upper (B.w m) n)
    {θ : B.Generator} {x y : SymmetricProductSpace B.Surface B.d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      x θ.1 y} {Q : ℚ} (hQ : HasTriangleChernSquare (B.w m) ψ Q) : IsTorsionAt B θ := by
  have : Nonempty B.Surface := ⟨B.w m⟩
  have : Subsingleton (Fin B.k) := by rw [hk]; infer_instance
  rintro e ⟨φ, μ, nw, hμ, hn, rfl⟩
  have he := eq_two_mul_of_chernSquare h (hasQuadraticIndex_of_pos hd h.1) hQ φ hμ (hn m)
  have hsum : maslovDifference μ nw = μ - 2 * nw m := by
    rw [maslovDifference, Finset.sum_eq_single_of_mem m (Finset.mem_univ m) fun l _ hl =>
      absurd (Subsingleton.elim l m) hl]
  rw [hsum, he, sub_self]

end FloerTheory.AbsoluteGrading
