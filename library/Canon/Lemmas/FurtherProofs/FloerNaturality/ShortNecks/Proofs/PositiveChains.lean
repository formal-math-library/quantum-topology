/-
Solutions without small squares whose index is at most zero have no multiplicities.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ChainCount
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.PositiveLimits
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TurningChain

/-!
# Chains of discs of positive index

At a path whose non-constant discs have positive index, let solutions be given on the strip without
boundedly many small squares.  They may be the outer parts of discs of necks: only the turns of maps
to the circle and a bound on the crossings of one region are known across the squares.  If these are
those of a domain with a constant added whose index is at most zero, some of the domains are zero:
the limits form a chain of discs, and what the squares take off the index is not negative.

## Main results

* `FurtherProofs.FloerNaturality.exists_mem_moduliSpace_of_strip`: strips as discs.
* `FurtherProofs.FloerNaturality.IsPositivePath.exists_domain_eq_zero`: the domains.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality
open SymmetricProductSpace (points)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {J : D.target.Path D.d}

/-- A solution on the strip between two generators that is not constant is the strip form of a disc
that is not constant. -/
theorem exists_mem_moduliSpace_of_strip (hJ : A.IsPath J) {W : Type*} [PseudoMetricSpace W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsInducing e)
    {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hg : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) univ g) {a b : D.Generator}
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (g z)) (e a.1) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (g z)) (e b.1) < ε)
    (hne : ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g z ≠ a.1) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1 u),
      u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a.1 b.1 (Quot.mk _ ⟨u, hu⟩) ∧
      (∃ z z', u z ≠ u z') ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = g z := by
  obtain ⟨u, hu, hug⟩ := exists_whitneyDisk_of_strip he a.2 b.2
    (hg.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
    (fun t => hg.edge_zero t (mem_univ _)) (fun t => hg.edge_one t (mem_univ _)) hbot htop
  refine ⟨u, hu, ⟨hJ.1, hu, rfl, isHolomorphicDisk_of_strip (A.sq_apply_of_isPath hJ) hug
    (hg.contMDiffOn.mono fun z hz => ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
    fun z hz => hg.equation z ⟨mem_univ _, hz⟩⟩, ?_, hug⟩
  obtain ⟨z, hz, hza⟩ := hne
  refine ⟨StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩), StripPath.bottomPoint, ?_⟩
  rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm, hu.1 StripPath.bottomPoint rfl]
  exact (hug z hz).trans_ne hza

/-- **The domain and the index of a chain.**  When a disc and a chain of discs between the same
generators turn alike for dual maps of the circles, the domain of the disc is the sum of those of
the chain with a constant added, which adds to the index. -/
theorem exists_domain_eq_sum_add (hk : D.k = 1) {V : Fin D.d ⊕ Fin D.d → C(D.Surface, Circle)}
    (hl : ∀ i j, Circle.degree ((V (.inl i)).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hu : ∀ i j, Circle.degree ((V (.inr i)).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {x y : D.Generator} {g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hg : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 g)
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g, hg⟩) f)
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g, hg⟩) μ) {l : ℕ}
    {p : Fin (l + 1) → D.Generator} (hp0 : p 0 = x) (hp1 : p (Fin.last l) = y)
    {u : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p j.castSucc).1 (p j.succ).1 (u j)) {h : Fin l → D.Surface → ℤ} {ν : Fin l → ℤ}
    (hh : ∀ j, IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u j, hW j⟩) (h j))
    (hν : ∀ j, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u j, hW j⟩) (ν j))
    (hturn : ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ)) (Θ' : Fin l → C(closedBall (0 : ℂ) 1, ℝ)),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap (V i) (g z)) →
      (∀ j z, Circle.exp (Θ' j z) = ClassExistence.productMap (V i) (u j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint)) :
    ∃ K : ℤ, μ = ∑ j, ν j + 2 * K ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = ∑ j, h j q + K := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  subst hp0 hp1
  obtain ⟨K, hK⟩ := Bubble.exists_eq_sum_add_const_of_turns (p := fun j => (p j).1)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu hg hf hW hh
    fun W hW' Θ Θ' hΘ hΘ' zb zt hb ht => by
      obtain rfl : zb = StripPath.bottomPoint := Subtype.ext hb
      obtain rfl : zt = StripPath.topPoint := Subtype.ext ht
      rcases hW' with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [hturn _ Θ Θ' hΘ hΘ', hturn _ Θ Θ' hΘ hΘ']
  have h₁ : μ = ∑ j, ν j + 2 * K * D.k := D.index_eq_sum_add_of_chain hμ rfl rfl hν
    fun q hq => ⟨fun j => h j q, fun j => (hh j q hq _).2 rfl, (hf q hq _).2 (hK q hq).symm⟩
  rw [hk, Nat.cast_one, mul_one] at h₁
  exact ⟨K, h₁, hK⟩

/-- **A disc of index at most zero that turns as a chain.**  At a path whose non-constant discs have
positive index let a disc turn as a chain of discs that meet one region at most as often as the
domain of the disc with a constant `m` added says.  If the index, with what `m` adds, is at most
zero, then it is zero and so is this domain, and the two ends are equal. -/
theorem IsPositivePath.domain_eq_zero_of_chain (hpos : IsPositivePath S J) (hk : D.k = 1)
    {V : Fin D.d ⊕ Fin D.d → C(D.Surface, Circle)}
    (hl : ∀ i j, Circle.degree ((V (.inl i)).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hu : ∀ i j, Circle.degree ((V (.inr i)).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {x y : D.Generator} (hx : x ∈ S)
    {g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hg : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 g)
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g, hg⟩) f)
    {μ m : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g, hg⟩) μ)
    (hμ0 : μ + 2 * m ≤ 0) {l : ℕ} {p : Fin (l + 1) → D.Generator} (hp0 : p 0 = x)
    (hp1 : p (Fin.last l) = y)
    {u : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p j.castSucc).1 (p j.succ).1 (u j))
    (hM : ∀ j, u j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (p j.castSucc).1 (p j.succ).1 (Quot.mk _ ⟨u j, hW j⟩))
    (hne : ∀ j, ∃ z z', u j z ≠ u j z')
    (hturn : ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ)) (Θ' : Fin l → C(closedBall (0 : ℂ) 1, ℝ)),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap (V i) (g z)) →
      (∀ j z, Circle.exp (Θ' j z) = ClassExistence.productMap (V i) (u j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint))
    {p₀ : D.Surface} (hp₀ : p₀ ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hcross : ∀ n : Fin l → ℤ, (∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p₀
      (Quot.mk _ ⟨u j, hW j⟩) (n j)) → ∑ j, n j ≤ f p₀ + m) :
    x = y ∧ μ + 2 * m = 0 ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q + m = 0 := by
  have hmem : ∀ j, p j ∈ S := fun j => by
    induction j using Fin.induction with
    | zero => exact hp0 ▸ hx
    | succ j hj => exact hpos.mem _ hj _ ⟨Quot.mk _ ⟨u j, hW j⟩⟩
  choose ν hν _ using fun j => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (Quot.mk _ ⟨u j, hW j⟩ : WhitneyClass
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p j.castSucc).1 (p j.succ).1)
  have hν1 : ∀ j, 1 ≤ ν j := fun j =>
    hpos.one_le _ (hmem _) _ (hmem _) _ _ (hν j) _ (hM j) (hne j)
  choose h hh using fun j => exists_isDomain (Quot.mk _ ⟨u j, hW j⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p j.castSucc).1 (p j.succ).1)
  obtain ⟨K, hK, hKf⟩ := exists_domain_eq_sum_add hk hl hu hg hf hμ hp0 hp1 hW hh hν hturn
  have h0 : 0 ≤ K + m := by
    linarith [hKf p₀ hp₀, hcross (fun j => h j p₀) fun j => (hh j p₀ hp₀ _).2 rfl]
  have h1 : ∑ j : Fin l, (1 : ℤ) ≤ ∑ j, ν j := Finset.sum_le_sum fun j _ => hν1 j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  obtain rfl : l = 0 := by omega
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hK hKf
  exact ⟨hp0.symm.trans hp1, by omega, fun q hq => by rw [hKf q hq]; omega⟩

/-- **Domains of index at most zero.** -/
theorem IsPositivePath.exists_domain_eq_zero (hpos : IsPositivePath S J) (hJ : A.IsPath J)
    (hk : D.k = 1) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator} (hx : x ∈ S)
    -- dual maps of the circles
    {V : Fin D.d ⊕ Fin D.d → C(D.Surface, Circle)}
    (hl : ∀ i j, Circle.degree ((V (.inl i)).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hu : ∀ i j, Circle.degree ((V (.inr i)).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    -- the solutions
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {O : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hO : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ O n)
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) (O n) (v n)) {C : ℝ}
    (hC : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal C)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x.1) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y.1) < ε)
    -- the classes
    {g : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hg : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (g n))
    {f : ℕ → D.Surface → ℤ}
    (hf : ∀ n, IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g n, hg n⟩) (f n))
    {μ m : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g n, hg n⟩) (μ n))
    (hμ0 : ∀ n, μ n + 2 * m n ≤ 0)
    -- the turns
    {G : ℕ → Fin D.d ⊕ Fin D.d → C(closedBall (0 : ℂ) 1, Circle)}
    (hG : ∀ n i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ j, δ n < dist z (Z n j)) →
      stripForm (G n i) z = ClassExistence.productMap (V i) (v n z))
    (hGe : ∀ n i, G n i StripPath.bottomPoint = ClassExistence.productMap (V i) x.1 ∧
      G n i StripPath.topPoint = ClassExistence.productMap (V i) y.1)
    (hGg : ∀ n i (Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = G n i z) →
      (∀ z, Circle.exp (Θ' z) = ClassExistence.productMap (V i) (g n z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint =
        Θ' StripPath.topPoint - Θ' StripPath.bottomPoint)
    -- the crossings
    {p₀ : D.Surface} {W₀ : Set D.Surface} (hW₀ : IsOpen W₀) (hW₀ne : W₀.Nonempty)
    (hW₀w : W₀ ⊆ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p₀)
    (hW₀V : ∀ q ∈ W₀, ∀ t : Fin D.d → D.Surface, (∃ i, t i = q) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal) {k : ℕ} (hfk : ∀ n, f n p₀ + m n = k)
    (hcount : ∀ q ∈ W₀, ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.ncard ≤ k) :
    ∃ n, x = y ∧ μ n + 2 * m n = 0 ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f n q + m n = 0 := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have he := T.isClosedEmbedding.isEmbedding.isInducing
  obtain ⟨ψ, l, c, B, w, p, hψ, hgap, hwin, hp, hp0, hp1, hchain, hturn⟩ :=
    exists_turning_chain T (A.isStructureFamily_const hJ Unit) (fun _ a => ⟨(), by funext z; simp⟩)
      (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz'⟩)
      hδ (r := fun _ => ()) hO hv hC ⟨x.2.2, x.2.1⟩ ⟨y.2.2, y.2.1⟩ hbot htop
      (fun i => ClassExistence.productMap (d := D.d) (V i)) hG hGe
  -- the discs of the chain
  let r : Fin (l + 1) → D.Generator := fun i => ⟨p i, (hp i).2, (hp i).1⟩
  choose u hW huM hne hug using fun j => exists_mem_moduliSpace_of_strip hJ he
    (hwin j).1.choose_spec (a := r j.castSucc) (b := r j.succ) (hchain j).1 (hchain j).2.1
    (hchain j).2.2
  -- the constant
  obtain ⟨n, hn⟩ := (hturn u hug fun j => ⟨(hW j).1 _ rfl, (hW j).2.1 _ rfl⟩).exists
  refine ⟨ψ n, hpos.domain_eq_zero_of_chain hk hl hu hx (hg (ψ n)) (hf (ψ n)) (hμ (ψ n)) (hμ0 (ψ n))
    (p := r) (Subtype.ext hp0) (Subtype.ext hp1) hW huM hne (fun i Θ Θ' hΘ hΘ' => ?_)
    (connectedComponentIn_nonempty_iff.1 (hW₀ne.mono hW₀w)) fun N hN => ?_⟩
  · obtain ⟨Θ₀, hΘ₀⟩ := Bubble.exists_angle_closedBall (G (ψ n) i)
    rw [← hGg (ψ n) i Θ₀ Θ hΘ₀ hΘ]
    exact hn i Θ₀ Θ' hΘ₀ hΘ'
  · rw [hfk]
    exact (PointedDiagram.exists_point_crossings hJ he hW₀ hW₀ne hW₀w hW₀V
      (fun n => hO (ψ n)) (fun n => hv (ψ n))
      (fun q hq => hψ.tendsto_atTop.eventually (hcount q hq)) hgap
      (fun j => ⟨(hwin j).1.choose_spec, (hwin j).2⟩) huM hug hN).1

end FurtherProofs.FloerNaturality
