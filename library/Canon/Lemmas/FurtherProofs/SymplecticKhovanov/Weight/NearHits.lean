/-
The discs over the bigon with one pole of small residue near a hit in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.MovingTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.SmallResidues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HitValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PhasedBlowDown
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalFormula

/-!
# Poles of small residue near a hit, over the bigon

Let a disc over the bigon have no pole, and let the resultant of its first row have a simple zero at
the height that the time of the disc leads to.  Then for every small `δ > 0` there is exactly one
disc near it that satisfies the same conditions and has one pole, of residue `δ`, at the given
height.  It is cut out with the sign of the hit on the segment that moves with the disc.

## Main results

* `SeidelSmith.HasMovingHitSign.hasFieldSign`: the sign of a hit in terms of any means.
* `SeidelSmith.HasHitSign.hasMovingHitSign`: the segment may move if the time is the only condition.
* `SymplecticKhovanov.IsPoleTarget.exists_discs_near_hit`: **the discs near a hit**, in the total
  space.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Function Filter Metric HeegaardFloer FloerAnalysis EmbeddedKahler
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (IsRegularDisc)

noncomputable section

namespace SeidelSmith

section Signs

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {v : C(closedBall (0 : ℂ) 1, X)}
  {T : C(closedBall (0 : ℂ) 1, X) → ℝ} {E : X → ℂ} {a : ℂ} {ε : ℤ}

/-- The sign of a hit is that of the derivatives of all means that the conditions and the time are
near the disc. -/
theorem HasMovingHitSign.hasFieldSign (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
    (h : HasMovingHitSign o J φ G T E a v ε) {m : MeanCondition d X k} {θ : MeanCondition d X 1}
    (hm : m.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G v)
    (hθ : θ.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (fun w _ => T w) v) :
    HasFieldSign o J φ v (fun w => Fin.append (m.slope (stripForm v) w) fun i =>
      hitHeight E (stripForm v) a w + θ.slope (stripForm v) w i) ε := by
  obtain ⟨m', θ', hm', hθ', hs⟩ := h
  have hreg := hT.isRegularOfIndex hJ hJ.complex.1 x.2 y.2 hv hp hp' hs.isCutOutWithIndex
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 y.2 φ
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p x.2 y.2 hv.2.1 hv.2.2.2
  refine hs.congr hT hJ hS hc hv hξ fun w hw => ?_
  rw [hm.slope_eq hT hJ hS hc hv hξ hreg hm' hw, hθ.slope_eq hT hJ hS hc hv hξ hreg hθ' hw]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
/-- If the time is the only condition, a segment that moves with it gives a hit the same sign. -/
theorem HasHitSign.hasMovingHitSign (h : HasHitSign o J φ (fun w => ![T w]) E a v ε) :
    HasMovingHitSign o J φ (fun w => ![T w]) T E a v ε := by
  obtain ⟨m, hm, hs⟩ := h
  refine ⟨m, m, hm, ⟨hm.1, hm.2.mono fun w hw => hw ▸ funext fun i => by fin_cases i; rfl⟩, ?_⟩
  have h1 := hs.mulVec !![1, 0; 1, 1]
  rw [Matrix.det_fin_two_of, one_mul, zero_mul, sub_zero, sign_one, SignType.coe_one, one_mul] at h1
  have h2 : ∀ w, (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec (Fin.append
      (m.slope (stripForm v) w) fun _ : Fin 1 => hitHeight E (stripForm v) a w) =
      Fin.append (m.slope (stripForm v) w) fun i =>
        hitHeight E (stripForm v) a w + m.slope (stripForm v) w i := fun w => by
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.append, Fin.addCases]
    · simp [Matrix.mulVec, dotProduct, Fin.append, Fin.addCases, add_comm]
  exact (funext h2 : _ = _) ▸ h1

end Signs

section Derivatives

variable {d N : ℕ} {M X W : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative of a function of the extension at a point of `M` is that of its restriction. -/
theorem _root_.Manifold.IsChartExtension.derivAt_eq [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : M → X} (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {f : X → W} {g : M → W}
    (hfg : ∀ x, f (j x) = g x) {x : M} (hf : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) f (j x)) :
    derivAt (E := Fin d → ℂ) g x = derivAt (E := Fin d → ℂ) f (j x) := by
  obtain rfl : f ∘ j = g := funext hfg
  exact hj.mfderiv_comp hf

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- A function of the first component whose derivative along a holomorphic disc is not zero has a
differential that is not zero. -/
theorem derivAt_ne_zero_of_deriv_planeForm
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) A u) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1) {f : X → ℂ} (hf : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f
      (stripForm u (Complex.equivRealProdCLM z)).1.1)
    (h : deriv (SymplecticKhovanov.planeForm (fun q => f q.1.1) (stripForm u)) z ≠ 0) :
    derivAt (E := Fin d → ℂ) f (stripForm u (Complex.equivRealProdCLM z)).1.1 ≠ 0 := fun h0 => h (by
  have h1 := ((hf.hasMFDerivAt.comp _ (hasMFDerivAt_joinFst (n := N) _)).comp _
    (hasMFDerivAt_joinFst (n := 1 + 1) _)).comp _
      (SymplecticKhovanov.mdifferentiableAt_stripForm hu hz).hasMFDerivAt
  rw [show mfderiv _ _ f _ = 0 from h0] at h1
  exact (HasFDerivAt.hasDerivAt (hasFDerivAt_of_restrictScalars ℝ (f' := (0 : ℂ →L[ℂ] ℂ))
    (h1.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt) rfl)).deriv)

end Derivatives

end SeidelSmith

namespace SymplecticKhovanov.IsPoleTarget

open SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

section Row

variable {n N : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  {r : X → Fin 2 → Fin n → ℂ}

/-- Where the resultant of the first row has a simple zero along a disc, it is a simple zero of the
resultant on the fibre. -/
theorem derivAt_rowResultant_ne_zero (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hr : IsFirstRow ι κ j i r)
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    {v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) A v) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1)
    (hd : deriv (planeForm (fun q => coeffResultant (r q.1.1)) (stripForm v)) z ≠ 0) {x : M}
    (hx : j x = (stripForm v (Complex.equivRealProdCLM z)).1.1) :
    derivAt (E := Fin (2 * n) → ℂ) (fun x => rowResultant (ι x)) x ≠ 0 := by
  have h1 : MDifferentiable 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℂ) fun x => coeffResultant (r x) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ((contDiff_coeffResultant.restrict_scalars ℝ).contMDiff.mdifferentiable (by simp)).comp
      (hr.contMDiff.mdifferentiable (by simp))
  rw [h.isChartExtension.derivAt_eq (fun x => (congrArg coeffResultant (hr.apply_left x)).trans
    (coeffResultant_rowCoeff _)) (h1 _), hx]
  exact derivAt_ne_zero_of_deriv_planeForm hv hz (h1 _) hd

end Row

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  (h : IsPoleTarget ι κ j i)
  (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
  (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {K : Set M}
  {U : Set (X × (Fin N → ℂ))} (hU : U = {p | p.1 ∈ range i \ j '' K})
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M] {hι : IsKahlerEmbedding (d := 2 * n) ι}
  (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ} (hK : IsClosed (j '' K))
  {C : Set (M × (Fin N → ℂ))} (hCK : ∀ p ∈ C, p.1 ∈ K)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ r, IsTamedStructure (planesEmbedding s N ι) C (J r))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1 ∈ Prod.map j id '' C)
  [T2Space X] {hs : 0 < s} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg)
  (hμ : Injective μ) {D : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hD : D = extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)}
  (hα : Tα = restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
  (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
    h.isChartExtension).extendPath (J r)) O A)
  [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X]
  (hreg : ∀ x y u, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) →
      IsRegularDisc 4 A Tα Tβ x y u)
include hn hY hZ hf hU hκ hK hCK hJ hO hP hμ hD hα hβ hA hreg

/-- **The discs over the bigon with one pole of small residue** near a hit. -/
theorem exists_discs_near_hit {R : Set (ℝ × PlanePair)} (hR : IsOpen R)
    (hAR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (X × (Fin N → ℂ)) × PlanePair, (s, p.2) ∈ R →
      A s p = complexStructurePath (d := 2 * n + N + (1 + 1)) _ s p)
    {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r)
    {E : (X × (Fin N → ℂ)) × PlanePair → ℂ} (hE : E = fun q => coeffResultant (r q.1.1))
    {c : ℂ} (hc : c ≠ 0) {g : X × (Fin N → ℂ) → ℂ} (hg : g = c • f)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
      ((X × (Fin N → ℂ)) × PlanePair))}
    (h𝒥 : ∀ B, IsTamedPath Tα Tβ B → B ∈ 𝒥) {o : CoherentOrientation 𝒥 Tα Tβ}
    {x y : ↥(Tα ∩ Tβ)} (hx : x.1.2 = corners (true, false)) (hy : y.1.2 = corners (true, true))
    {φ : WhitneyClass Tα Tβ (x : (X × (Fin N → ℂ)) × PlanePair) y}
    {v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) A Tα Tβ
      (x : (X × (Fin N → ℂ)) × PlanePair) y φ) (hvj : ∀ z, (v z).1.1 ∈ range j)
    {t : I} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) {τ₀ τ : ℝ} (hτ : τ₀ + bigonTime v = τ)
    (htR : ((t : ℝ), rightCorner, stripForm planeBigon (t, τ)) ∈ R)
    (hne : ((t : ℝ), τ₀) ≠ PointCondition.centre) (h0 : E (stripForm v (t, τ₀)) = 0)
    (hd : deriv (planeForm E (stripForm v)) ⟨t, τ₀⟩ ≠ 0) {k : ℕ} (hk : D x - D y = k + 1)
    {G : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair) → Fin k → ℝ}
    {m : MeanCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair) k} (hmc : m.card = 2)
    (hm : m.IsDefinedAt (stripForm v)) (hmt : ((t : ℝ), τ₀) ∉ m.support)
    (hG : ∀ u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair),
      m.IsDefinedAt (stripForm u) → G u = m.value (stripForm u)) {ε : ℤ} (hε : ε ≠ 0)
    (hsign : HasMovingHitSign o A φ G bigonTime E ⟨t, τ₀⟩ v ε) {T : Set ℝ} (hT : T ∈ 𝓝 (t : ℝ)) :
    (∀ᶠ u in 𝓝 v, ∀ P, u ∉ poleDiscs (Prod.fst ⁻¹' U) (g ∘ Prod.fst) bigonPlace τ P) ∧
    ∃ D : ℝ → C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair),
      (∀ᶠ δ in 𝓝[>] 0, G (D δ) = G v ∧
        D δ ∈ poleDiscs (Prod.fst ⁻¹' U) (g ∘ Prod.fst) bigonPlace τ (T ×ˢ {δ}) ∧
        ∃ φ', D δ ∈ moduliSpace 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) A Tα Tβ
          (x : (X × (Fin N → ℂ)) × PlanePair) y φ' ∧
          HasCutSign o A φ' (fun u => Fin.append (Fin.append (poleConditions (Prod.fst ⁻¹' U)
            (g ∘ Prod.fst) bigonPlace τ u) (G u))
            fun _ : Fin 1 => (residueAlong (Prod.fst ⁻¹' U) (g ∘ Prod.fst) 1 (stripForm u)).re)
              (D δ) ε ∧
          HasCutSign o A φ' (fun u => Fin.append (Fin.append (G u) (poleConditions (Prod.fst ⁻¹' U)
            (g ∘ Prod.fst) bigonPlace τ u))
            fun _ : Fin 1 => (residueAlong (Prod.fst ⁻¹' U) (g ∘ Prod.fst) 1 (stripForm u)).re)
              (D δ) ε) ∧
      (∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) →
        TendstoOff (fun n => D (δ n)) v (StripPath.stripPoint (τ₀, t))) ∧
      ∀ (δ : ℕ → ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)),
        Tendsto δ atTop (𝓝[>] 0) →
        (∀ n, IsDiscBetween Tα Tβ A (x : (X × (Fin N → ℂ)) × PlanePair) y (u n) ∧ G (u n) = G v ∧
          u n ∈ poleDiscs (Prod.fst ⁻¹' U) (g ∘ Prod.fst) bigonPlace τ (univ ×ˢ {δ n})) →
        TendstoOff u v (StripPath.stripPoint (τ₀, t)) → ∀ᶠ n in atTop, u n = D (δ n) := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hTs := isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath h.isChartExtension (fun ζ => hJ (bend ζ)) hA
  obtain ⟨gα, gβ, hν, hdeg⟩ := hP.exists_hasDegrees
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image h.isChartExtension.isOpenEmbedding
  obtain ⟨F, hF⟩ := hP.exists_framedTori_image h.isChartExtension
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hU hκ hK hCK hJ hO
  have hzero := h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc
  have hind := fun {x y u a r} => h.exists_isRegularOfIndex_totalSpace (p := 4) (x := x) (y := y)
    (u := u) (a := a) (r := r) hn hκ hY hZ hf hι hμ hs hP.isStraightPair hP.isExactSubset_snd hν
    hdeg hD hα hβ (hα ▸ hβ ▸ hAt) (O := range i \ j '' K)
    (h.isLocalDiffeomorph.isOpen_range.sdiff hK) sdiff_subset (h.compl_range_subset K) hp hp'
  have hover : ∀ u, IsDiscBetween Tα Tβ A (x : (X × (Fin N → ℂ)) × PlanePair) y u →
      IsOverBigon (bigonTime u) u := by
    subst hα hβ
    exact fun u hu => hA.isOverBigon hu hx hy
  subst hα hβ hg hE
  have hdisc := fun {u} => mem_moduliSpace_iff (u := u) (φ := φ) hAt.1 x.2 y.2
  -- the blow-down
  have hst : ((t : ℝ), τ₀) ∈ HeegaardFloer.strip := ⟨t.2, mem_univ _⟩
  obtain ⟨q, hq⟩ := hvj (GLUB.stripPointIn t τ₀)
  replace hq : j q = (stripForm v (t, τ₀)).1.1 :=
    hq.trans (congrArg (·.1.1) (GLUB.apply_stripPointIn v t τ₀))
  have hrj : ∀ x, coeffResultant (r (j x)) = rowResultant (ι x) := fun x =>
    (congrArg _ (hr.apply_left x)).trans (coeffResultant_rowCoeff _)
  have hq0 : rowResultant (ι q) = 0 := by
    rw [← hrj, hq, ← h0]
  have hq1 := h.derivAt_rowResultant_ne_zero hn hr (hdisc.1 hv).1.isHolomorphicDisk (z := ⟨t, τ₀⟩)
    ht hd hq
  have hvb := hover v (hdisc.1 hv).1
  obtain ⟨S, hS, U', hU', hSU⟩ := mem_nhds_prod_iff.1 (hR.mem_nhds htR)
  obtain ⟨B, hB, hBE, V', hV', hVB⟩ := hr.exists_blowDown_smul h hι hκ hn hμ hY hZ hf hc (x := q)
    (e := stripForm v (t, τ₀)) hq (A := A) (S := S ∩ Icc 0 1) (U := U') hq0 hq1
    (hvb _ hst ▸ hτ ▸ hU') fun s hs p hp w => by
      rw [hAR s hs.2 p (hSU ⟨hs.1, hp⟩)]
      exact hr.derivAt_withPlanes h hι hκ hs.2 p w
  have hBt : B.times ∈ 𝓝 (t : ℝ) := hB ▸ inter_mem hS (Icc_mem_nhds ht.1 ht.2)
  replace hBE := funext hBE
  -- the time
  obtain ⟨θ, -, hθs, hθd, hθ⟩ := exists_value_eq_bigonTime (d := 2 * n + N) (u := v)
    (hvb.bigonPlace_eq PointCondition.centre_mem_strip).1
  refine SeidelSmith.exists_discs_near_hit (K := F) (p := 4) (θ := θ)
    (U := {p | p.2.2 ∈ bigonDomain}) hp hp' (isClosed_restingSet hcl) (movingSet_id ▸ hcl'.prod
      (isClosed_unitCircle.prod isClosed_unitCircle)) hTs hAt hF h𝒥
    (IsSheared.isPoleFunction hA (fun ζ => (hpf (bend ζ)).const_smul hc) hUO) ?_ ?_ ?_ ?_ hv ?_ ht B
    hBt (hBE ▸ hd) hmc hm hθd ?_ (fun u _ => hG u) ?_ ?_ hε ?_ hT ?_ ?_
  · exact h.isLocalDiffeomorph.isOpen_range.preimage (continuous_fst.comp continuous_fst)
  · subst hU
    exact h.mem_and_eq_zero_iff_totalSpace hn hY hZ hf hc
  · exact h.isNumerator_one_totalSpace hn hY hZ hf hc hκ A
  · exact h.isNumerator_bigonPlace hn hY hZ hf hc hκ hA _
  · exact fun z hz h1 => (hzero (v z).1).1 ⟨hz, h1⟩ (hvj z)
  · rintro (h1 | h1)
    · exact hmt h1
    · exact hne (hθs h1)
  · intro u hu q hq
    rw [hθ]
    exact (hover u hu).bigonPlace_eq hq
  · rw [hθ]
    exact hτ
  · rw [hBE]
    refine hsign.hasFieldSign hp hp' (isClosed_restingSet hcl) (movingSet_id ▸ hcl'.prod
      (isClosed_unitCircle.prod isClosed_unitCircle)) hTs hAt hF hv ⟨hm, ?_⟩ ⟨hθd, ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds ((MeanCondition.eventually_isDefinedAt hm).mono hG)
    · exact .of_forall fun u => (funext fun i => by fin_cases i; rfl : _ = _).trans (hθ u).symm
  · refine .of_forall fun δ u hu _ hud => ?_
    obtain ⟨a, s', r', -, hres, -⟩ := hu
    have h1 := hover u hud
    obtain ⟨l, hl, hlr⟩ := hind hud (hreg _ _ u hud h1.exists_notMem_restRegion)
      (hU ▸ hres.of_const_smul hc)
    obtain rfl : l = k + 1 + 2 := by omega
    exact hlr
  · intro u hu hlim
    obtain ⟨ε, hε, h1⟩ := hr.exists_forall_withPlanes_mem h hι hκ hA hR hAR hx hy (hdisc.1 hv).1 ht
      (hτ ▸ htR) hV' hu hlim
    exact ⟨ε, hε, h1.mono fun n hn q hq => hVB (hn q hq)⟩

end SymplecticKhovanov.IsPoleTarget
