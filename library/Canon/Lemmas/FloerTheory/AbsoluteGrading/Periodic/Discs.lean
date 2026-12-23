/-
Periodic domains of a pointed triple that come from discs at two of its corners.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Periodic
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing

/-!
# Periodic domains from discs

The domain of a disc of the last two families that vanishes at the basepoint is a triply periodic
domain, and a triply periodic domain without jump across the last family is the domain of a disc
of the first two.  So a domain with the jumps of such discs translates a class of triangles by
splicing, and keeps `μ - 2 n_z` when the periodic discs at the two corners do.

## Main results

* `FloerTheory.AbsoluteGrading.hasPeriodicBoundary_of_isDomain`: the periodic domain of a disc.
* `FloerTheory.AbsoluteGrading.exists_isDomain_of_no_third_jump`: the disc of a domain.
* `FloerTheory.AbsoluteGrading.exists_isTranslatedBy_of_discs`: the translate by splicing.
* `FloerTheory.AbsoluteGrading.hasTriangleChernPairing_zero_of_discs`: the Chern value.
* `FloerTheory.AbsoluteGrading.hasTriangleShift_of_pairing_zero`: the number of a class without
  intersections and Chern values.
-/

open scoped Manifold Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y y' v : SymmetricProductSpace S d}

omit [Nonempty S] in
/-- A family of attaching circles is a family of curves. -/
private theorem isCurveFamily_of_isAttachingFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] [Nonempty S] in
/-- Transverse families cross. -/
private theorem crosses_of_isTransversePair {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- **The periodic domain of a disc of the last two families** that vanishes at the basepoint. -/
theorem hasPeriodicBoundary_of_isDomain [CompactSpace S] (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y'}
    {f : S → ℤ} (hf : IsDomain (range ∘ b) (range ∘ c) φ f) (hz : f z = 0) {nb nc : Fin d → ℤ}
    (hjb : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (nb k))
    (hjc : ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump f (c k) t (nc k)) :
    HasPeriodicBoundary a b c z f 0 nb nc := by
  have hoff : ∀ {p : S}, p ∉ circleSet b → p ∉ circleSet c →
      p ∈ offCurves (range ∘ b) (range ∘ c) := fun hpb hpc h => h.elim hpb hpc
  have hjump : ∀ {γ : Circle → S} {T : Set S} {k : ℤ},
      (∀ t, γ (Circle.exp t) ∉ T → HasJump f γ t k) → HasCircleJump f T γ k := fun h s hs => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    filter_upwards [h t hs] with r hr
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hr
  refine ⟨fun p hp q hq => BP.eq_of_mem_connectedComponentIn
    (U' := offTriple a b c) (fun w hw => hf.eventually_eq hb hc
    (hoff (fun h => hw (Or.inl (Or.inr h))) fun h => hw (Or.inr h))) hq, hz, fun i => hjump
    fun t ht => ?_, fun i => hjump fun t ht => hjb i t fun j hj => ?_,
    fun i => hjump fun t ht => hjc i t fun j hj => ?_⟩
  · have ev := (tendsto_sidePoint (a i) t).eventually (hf.eventually_eq hb hc
      (hoff (fun h => ht (Or.inl (Or.inl h))) fun h => ht (Or.inl (Or.inr h))))
    have hneg : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ neg_zero
    filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds (hneg.eventually ev)] with e e₁ e₂
    rw [e₁, e₂, sub_self, Pi.zero_apply]
  · exact ht (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩)))
  · exact ht (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩)))

/-- **The disc of a periodic domain without jump across the last family**, up to a multiple of
the surface. -/
theorem exists_isDomain_of_no_third_jump (hT : IsPointedTriple a b c z)
    (hd : 0 < d) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {P : S → ℤ}
    {ja jb : Fin d → ℤ} (hb' : HasPeriodicBoundary a b c z P ja jb 0) :
    ∃ (φ₀ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (f : S → ℤ) (k₀ : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ₀ f ∧ ∀ p ∈ offTriple a b c, f p = P p + k₀ := by
  have := hT.1.compactSpace
  have := hT.1.connectedSpace
  obtain ⟨hType, ha, hb, hc, hab, hac, hbc, -⟩ := hT
  have hA := isCurveFamily_of_isAttachingFamily ha
  have hB := isCurveFamily_of_isAttachingFamily hb
  have hC := isCurveFamily_of_isAttachingFamily hc
  have hab := crosses_of_isTransversePair hab
  have hac := crosses_of_isTransversePair hac
  have hbc := crosses_of_isTransversePair hbc
  obtain ⟨g, hgP, hg⟩ := SmallTranslate.exists_extension hA hB hC (P := P) (fun y hy =>
    HS.eventually_eq_of_components (((SmallTranslate.isClosed_circleSet hA).union
      (SmallTranslate.isClosed_circleSet hB)).union (SmallTranslate.isClosed_circleSet hC))
      hb'.1 hy) fun k t ht =>
    Translates.hasJump_of_hasCircleJump (hb'.2.2.2.2 k) ((notMem_otherCircles_iff hc.2.1).2 ht)
  have hja : ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump g (a k) t (ja k) :=
    fun k t ht => SmallTranslate.hasJump_extension hA (SmallTranslate.isClosed_circleSet hB)
      (SmallTranslate.isClosed_circleSet hC) (finite_curves_inter hA hC hac)
      (fun y h₁ h₂ => hg y fun h => h.elim h₁ h₂)
      (fun y h₁ h₂ h₃ => hgP fun h => h.elim (fun h => h.elim h₁ h₂) h₃) (P := P)
      (fun s h₁ h₂ => Translates.hasJump_of_hasCircleJump (hb'.2.2.1 k)
        ((notMem_otherCircles_iff ha.2.1).2 fun h => h.elim h₁ h₂))
      fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact ht j hj
  have hjb : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump g (b k) t (jb k) :=
    fun k t ht => SmallTranslate.hasJump_extension hB (SmallTranslate.isClosed_circleSet hA)
      (SmallTranslate.isClosed_circleSet hC) (finite_curves_inter hB hC hbc)
      (fun y h₁ h₂ => hg y fun h => h.elim h₂ h₁)
      (fun y h₁ h₂ h₃ => hgP fun h => h.elim (fun h => h.elim h₂ h₁) h₃) (P := P)
      (fun s h₁ h₂ => Translates.hasJump_of_hasCircleJump (hb'.2.2.2.1 k)
        ((notMem_otherCircles_iff hb.2.1).2 fun h => h.elim h₁ h₂))
      fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact ht j hj
  -- the class of the first pair
  obtain ⟨p, hp, hpx⟩ := hx.1
  obtain ⟨q, hq, hqx⟩ := hx.2
  choose s hs using fun k => (hp k)
  choose s' hs' using fun k => (hq k)
  choose s₀ hs₀ using fun k => Circle.exp_surjective (s k)
  choose s₀' hs₀' using fun k => Circle.exp_surjective (s' k)
  have hturn : ∀ (w : Fin d → ℝ) (j : Fin d → ℤ) (e : Fin d → Circle → S),
      (fun k => e k (Circle.exp (w k + j k * (2 * π)))) = fun k => e k (Circle.exp (w k)) :=
    fun w j e => funext fun k => congrArg (e k) (Circle.exp_eq_exp.2 ⟨j k, rfl⟩)
  have hs1 : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s₀ k))) = x := by
    rw [← hpx]; simp only [hs₀, hs]
  have hs2 : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s₀' k))) = x := by
    rw [← hqx]; simp only [hs₀', hs']
  have hgab : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ w in 𝓝 p, g w = g p := hg
  obtain ⟨φ₀, k₀, hφ₀⟩ : ∃ (φ₀ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (k₀ : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ₀ fun p => g p + k₀ := by
    have key : ∀ {d : ℕ}, d = 1 → Surface.IsOfType S d 0 0 → ∀ {a b : Fin d → Circle → S},
        IsCurveFamily a → IsCurveFamily b → Crosses a b → ∀ {x : SymmetricProductSpace S d}
        {s t s' t' : Fin d → ℝ},
        SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x →
        SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = x →
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = x →
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x →
        (∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ w in 𝓝 p, g w = g p) →
        (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
          HasJump g (a k) θ (crossCount θ (s k) (t k))) →
        (∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
          HasJump g (b k) θ (crossCount θ (s' k) (t' k))) →
        ∃ (φ₀ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (k₀ : ℤ),
          IsDomain (range ∘ a) (range ∘ b) φ₀ fun p => g p + k₀ := by
      intro d hd hS a b ha hb hab x s t s' t' h₁ h₂ h₃ h₄ h₅ h₆ h₇
      subst hd
      exact exists_isDomain_add_of_smallGenus hS le_rfl ha hb hab h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hja' : ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump g (a k) t
        (crossCount t (s₀ k) (s₀ k + ja k * (2 * π))) := fun k t ht => by
      rw [DomainDetermines.crossCount_add_int_mul]; exact hja k t ht
    have hjb' : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump g (b k) t
        (crossCount t (s₀' k) (s₀' k + jb k * (2 * π))) := fun k t ht => by
      rw [DomainDetermines.crossCount_add_int_mul]; exact hjb k t ht
    rcases Nat.lt_or_ge 1 d with h2 | h1
    · obtain ⟨φ₀, hφ₀⟩ := exists_isDomain_of_jumps hA hB hab h2 hs1
        ((congrArg _ (hturn s₀ ja a)).trans hs1) hs2
        ((congrArg _ (hturn s₀' jb b)).trans hs2) hgab hja' hjb'
      exact ⟨φ₀, 0, hφ₀.congr fun p _ => (add_zero _).symm⟩
    · exact key (by omega) hType hA hB hab hs1 ((congrArg _ (hturn s₀ ja a)).trans hs1)
        hs2 ((congrArg _ (hturn s₀' jb b)).trans hs2) hgab hja' hjb'
  refine ⟨φ₀, _, k₀, hφ₀, fun p hp => ?_⟩
  show g p + k₀ = _
  rw [hgP hp]

/-- **A periodic domain with the jumps of discs at the second corner** translates a class of
triangles by splicing, and keeps `μ - 2 n_z` when the periodic discs at the first corner have
index twice their multiplicity at the basepoint. -/
theorem exists_isTranslatedBy_of_discs (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (φT : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y) {fT : S → ℤ}
    (hfT : IsDomain (range ∘ b) (range ∘ c) φT fT)
    (hμT : IsMaslovIndex (range ∘ b) (range ∘ c) φT 0) (hz : fT z = 0) {nb : Fin d → ℤ}
    (hjb : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump fT (b k) t (nb k))
    (hjc : ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump fT (c k) t (jc k))
    {F : ℤ} (hF : HasShiftedIndex z ψ F) :
    ∃ ψ', IsTranslatedBy ψ ψ' P ∧ HasShiftedIndex z ψ' F := by
  have := hT.1.compactSpace
  have hz3 : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have hA := isCurveFamily_of_isAttachingFamily ha
  have hB := isCurveFamily_of_isAttachingFamily hb
  have hC := isCurveFamily_of_isAttachingFamily hc
  have hab := crosses_of_isTransversePair hab
  have hac := crosses_of_isTransversePair hac
  have hbc := crosses_of_isTransversePair hbc
  have hfb : HasPeriodicBoundary a b c z fT 0 nb jc :=
    hasPeriodicBoundary_of_isDomain hB hC hfT hz hjb hjc
  obtain ⟨φ₀, f, k₀, hφ₀, hf⟩ := exists_isDomain_of_no_third_jump hT hd hx
    (P := P - fT) (ja := ja) (jb := jb - nb)
    (by simpa [sub_eq_add_neg] using hP.combination 1 (-1) hfb)
  have hmult : ∀ {p : S}, p ∈ offTriple a b c →
      (∀ k, p ∉ (range ∘ a) k) ∧ (∀ k, p ∉ (range ∘ b) k) ∧ ∀ k, p ∉ (range ∘ c) k := fun hp =>
    ⟨fun k h => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, h⟩))),
      fun k h => hp (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  have hm₀ : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a)
      (range ∘ b) p φ₀ (P p - fT p + k₀) := fun p hp => by
    have h := (hφ₀ p (fun h => hp (Or.inl h)) _).2 rfl
    rwa [hf p hp] at h
  have hmT : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b)
      (range ∘ c) p φT (fT p) := fun p hp => (hfT p (fun h => hp (h.elim
        (fun h => Or.inl (Or.inr h)) Or.inr)) _).2 rfl
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hA hB hab φ₀
  obtain ⟨μ, n, hμ, hn, rfl⟩ := hF
  have h2 := h0 φ₀ μ₀ _ hμ₀ (hm₀ z hz3)
  refine ⟨spliceFirst φ₀ (spliceSecond φT ψ), ⟨k₀, fun p hp => ?_⟩, μ₀ + (0 + μ),
    P z - fT z + k₀ + (fT z + n), Polygon.isTriangleIndex_spliceFirst hA hB hC hab
      hbc hac hμ₀ (Polygon.isTriangleIndex_spliceSecond hA hB hC hab
        hbc hac hμT hμ), ?_, by rw [h2, hz, hP.2.1]; ring⟩
  · obtain ⟨hpa, hpb, hpc⟩ := hmult hp
    obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
    refine ⟨m, hm, ?_⟩
    have := isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm₀ p hp)
      (isTriangleMultiplicity_spliceSecond hpa hpb hpc (hmT p hp) hm)
    rwa [show P p - fT p + k₀ + (fT p + m) = m + P p + k₀ by ring] at this
  · obtain ⟨hpa, hpb, hpc⟩ := hmult hz3
    exact isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm₀ z hz3)
      (isTriangleMultiplicity_spliceSecond hpa hpb hpc (hmT z hz3) hn)

/-- **A periodic domain of discs has Chern value zero**, when both it and its negative have the
jumps of discs at the second corner and the periodic discs at the first corner have index twice
their multiplicity at the basepoint. -/
theorem hasTriangleChernPairing_zero_of_discs (hT : IsPointedTriple a b c z)
    (hd : 0 < d) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (hdisc : ∀ n : Fin d → ℤ, (n = jc ∨ n = -jc) →
      ∃ (φT : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) y y) (fT : S → ℤ)
        (nb : Fin d → ℤ), IsDomain (range ∘ b) (range ∘ c) φT fT ∧
        IsMaslovIndex (range ∘ b) (range ∘ c) φT 0 ∧ fT z = 0 ∧
        (∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump fT (b k) t (nb k)) ∧
        ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump fT (c k) t (n k)) :
    HasTriangleChernPairing z ψ P 0 := by
  obtain ⟨hza, hzb, hzc⟩ : (∀ k, z ∉ (range ∘ a) k) ∧ (∀ k, z ∉ (range ∘ b) k) ∧
      ∀ k, z ∉ (range ∘ c) k :=
    ⟨fun k h => hT.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩), fun k h => hT.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩),
      fun k h => hT.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩)⟩
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex
    (isCurveFamily_of_isAttachingFamily hT.2.1) (isCurveFamily_of_isAttachingFamily hT.2.2.1)
    (isCurveFamily_of_isAttachingFamily hT.2.2.2.1) (crosses_of_isTransversePair hT.2.2.2.2.1)
    (crosses_of_isTransversePair hT.2.2.2.2.2.2.1) (crosses_of_isTransversePair hT.2.2.2.2.2.1) ψ
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ
  have hF : HasShiftedIndex z ψ (μ - 2 * n) := ⟨μ, n, hμ, hn, rfl⟩
  have hN : HasPeriodicBoundary a b c z (-P) (-ja) (-jb) (-jc) := by
    simpa using hP.combination (-1) 0 hP
  obtain ⟨φ₁, f₁, nb₁, hf₁, hμ₁, hz₁, hb₁, hc₁⟩ := hdisc jc (Or.inl rfl)
  obtain ⟨φ₂, f₂, nb₂, hf₂, hμ₂, hz₂, hb₂, hc₂⟩ := hdisc (-jc) (Or.inr rfl)
  obtain ⟨ψ₁, h₁, hF₁⟩ :=
    exists_isTranslatedBy_of_discs hT hd hx h0 ψ hP φ₁ hf₁ hμ₁ hz₁ hb₁ hc₁ hF
  obtain ⟨ψ₂, h₂, hF₂⟩ :=
    exists_isTranslatedBy_of_discs hT hd hx h0 ψ hN φ₂ hf₂ hμ₂ hz₂ hb₂ hc₂ hF
  exact ⟨ψ₁, ψ₂, _, _, h₁, h₂, hF₁, hF₂, by ring⟩

omit [Nonempty S] in
/-- **No signature without intersections.** -/
theorem isTripleSignature_zero_of_pairing (h : IsPointedTriple a b c z)
    (h0 : ∀ P P' ja jb jc ja' jb' jc', HasPeriodicBoundary a b c z P ja jb jc →
      HasPeriodicBoundary a b c z P' ja' jb' jc' →
      ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) = 0) :
    IsTripleSignature a b c z 0 := by
  obtain ⟨N, P, hP, hspan⟩ := h.exists_spanning
  refine ⟨N, P, 0, hP, fun R hR => ?_, fun i j => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hspan R hR
    exact ⟨1, r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩
  · obtain ⟨ja, jb, jc, hi⟩ := hP i
    obtain ⟨ja', jb', jc', hj⟩ := hP j
    exact ⟨_, _, _, _, _, _, hi, hj, by simp [h0 _ _ _ _ _ _ _ _ hi hj]⟩
  · have hp : (Multiset.replicate N (0 : ℝ)).filter (fun x => 0 < x) = 0 :=
      Multiset.filter_eq_nil.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx]
    have hn : (Multiset.replicate N (0 : ℝ)).filter (fun x => x < 0) = 0 :=
      Multiset.filter_eq_nil.2 fun x hx => by simp [Multiset.eq_of_mem_replicate hx]
    simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly_zero,
      Multiset.nsmul_singleton, hp, hn]

/-- **The number of a class without intersections and without Chern values**: `-n / 2` for `n`
components. -/
theorem hasTriangleShift_of_pairing_zero {n : ℕ} (hT : IsTwoHandleTriple a b c z n)
    (h0 : ∀ P P' ja jb jc ja' jb' jc', HasPeriodicBoundary a b c z P ja jb jc →
      HasPeriodicBoundary a b c z P' ja' jb' jc' →
      ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) = 0)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hnull : ∀ P, IsTriplyPeriodicDomain a b c z P → HasTriangleChernPairing z ψ P 0) :
    HasTriangleShift z n ψ (-(n : ℚ) / 2) := by
  have hzero : HasPeriodicBoundary a b c z 0 0 0 0 :=
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _⟩
  refine ⟨hT, 0, 0, ⟨0, 1, 0, one_pos, ⟨_, _, _, _, _, _, hzero, hzero, by simp⟩,
    fun P hP => ⟨0, hnull P hP, ?_⟩, by simp⟩, isTripleSignature_zero_of_pairing hT.1 h0, by ring⟩
  obtain ⟨ja, jb, jc, hP⟩ := hP
  exact ⟨_, _, _, _, _, _, hzero, hP, by simp⟩

end FloerTheory.AbsoluteGrading

end
