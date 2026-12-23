/-
The discs with one pole of small residue near a hit.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.HitDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.HitSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.ConditionOrder
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleSections

/-!
# Discs with a small residue near a hit

A holomorphic disc without a pole meets the zeros of the first coordinate of a blow-down at a given
time, and it is isolated by conditions together with the height of this zero.  Then for each small
positive residue there is one disc nearby with one pole, at the given time, that has this residue
and satisfies the conditions.  Its sign is that of the hit.

## Main results

* `SeidelSmith.BlowDown.exists_isHit`: the charts about a hit.
* `SeidelSmith.exists_discs_near_hit`: the discs with a small residue near a hit.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections linearisation stripMap chartLead)

noncomputable section

namespace SeidelSmith

/-- Discs that converge off a point meet a closed set in the end only near this point, if the limit
does not meet it. -/
theorem TendstoOff.eventually_distFrom_le {X : Type*} [TopologicalSpace X]
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : C(closedBall (0 : ℂ) 1, X)} {t : ℝ × I}
    (h : TendstoOff u v (StripPath.stripPoint t)) {Z : Set X} (hZ : IsClosed Z) (hv : ∀ z, v z ∉ Z)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, ∀ q ∈ HeegaardFloer.strip, stripForm (u n) q ∈ Z →
      StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r := by
  obtain ⟨C, hC, htC, -, hCc⟩ := exists_isClosed_outside t hr
  filter_upwards [h.eventually_mapsTo hC.isCompact htC hZ.isOpen_compl fun z _ => hv z]
    with n hn q hq hqZ
  have h1 : u n (StripPath.stripPoint (q.2, ⟨q.1, hq.1⟩)) = stripForm (u n) q :=
    StripPath.stripArc_eq_stripForm _ _ _
  obtain ⟨p, hp, h2⟩ := hCc _ fun h3 => hn h3 (h1 ▸ hqZ)
  rwa [StripPath.stripPoint_injective h2] at hp

/-- No disc near a disc without a pole has one. -/
theorem eventually_notMem_poleDiscs {X : Type*} [TopologicalSpace X] {O : Set X} {f : X → ℂ}
    (hf : IsClosed {x | x ∈ O ∧ f x = 0}) {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ z, v z ∈ O → f (v z) ≠ 0) (l : X → ℂ) (τ : ℝ) :
    ∀ᶠ u in 𝓝 v, ∀ P, u ∉ poleDiscs O f l τ P := by
  filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hf.isOpen_compl
    fun z _ h => hv z h.1 h.2] with u hu P ⟨a, s, r, _, h, _⟩
  have h1 : stripForm u (Complex.equivRealProdCLM a) ∈ {x | x ∈ O ∧ f x = 0} :=
    (h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl
  have h2 : u (StripPath.stripPoint (a.im, ⟨a.re, Ioo_subset_Icc_self h.re_mem⟩)) =
      stripForm u (Complex.equivRealProdCLM a) := StripPath.stripArc_eq_stripForm _ _ _
  rw [← h2] at h1
  exact hu (mem_univ _) h1

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **A small disc about a hit** in which a disc meets the zeros of the first coordinate only
there. -/
theorem BlowDown.exists_radius {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {v : C(closedBall (0 : ℂ) 1, X)}
    {c : ℝ × ℝ} (B : BlowDown J O f (stripForm v c) F) (hc : c.1 ∈ Ioo (0 : ℝ) 1)
    (hB : B.times ∈ 𝓝 c.1) (hd : deriv (SymplecticKhovanov.planeForm (B.fst ∘ B.toFun)
      (stripForm v)) (Complex.equivRealProdCLM.symm c) ≠ 0) {T : Set X} (hT : IsOpen T)
    (hcT : stripForm v c ∈ T) {S : Set (ℝ × ℝ)} (hS : IsClosed S) (hcS : c ∉ S) :
    ∃ r > 0, ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.1 ∈ B.times ∧
      stripForm v q ∈ T ∧ q ∉ S ∧ (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c) := by
  have hcont : ContinuousAt (stripForm v) c := (StripDisc.continuousOn_stripForm v).continuousAt
    (prod_mem_nhds (Icc_mem_nhds hc.1 hc.2) univ_mem)
  have hne : ∀ᶠ q in 𝓝 c, q ≠ c → B.fst (B.toFun (stripForm v q)) ≠ 0 := by
    have h1 := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne (c := 0) hd
    have h2 := (Complex.equivRealProdCLM.symm.continuous.tendsto c).eventually
      (eventually_nhdsWithin_iff.1 h1)
    filter_upwards [h2] with q h3 h4
    have h5 : B.fst (B.toFun (stripForm v (Complex.equivRealProdCLM
      (Complex.equivRealProdCLM.symm q)))) ≠ 0 :=
        h3 fun h6 => h4 (Complex.equivRealProdCLM.symm.injective h6)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h5
  have hev : ∀ᶠ q in 𝓝 c, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.1 ∈ B.times ∧ stripForm v q ∈ T ∧ q ∉ S ∧
      (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c) := by
    filter_upwards [(continuous_fst.tendsto c).eventually (isOpen_Ioo.mem_nhds hc),
      (continuous_fst.tendsto c).eventually hB, hcont.eventually (hT.mem_nhds hcT),
      hS.isOpen_compl.mem_nhds hcS, hne] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, fun h6 => by_contra fun h7 => h5 h7 h6, fun h6 => h6 ▸ B.fst_eq_zero⟩
  have hc' : Tendsto Complex.equivRealProdCLM (𝓝 (Complex.equivRealProdCLM.symm c)) (𝓝 c) := by
    have h1 := Complex.equivRealProdCLM.continuous.tendsto (Complex.equivRealProdCLM.symm c)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h1
  obtain ⟨R, hR, hRq⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc'.eventually hev)
  refine ⟨R / 3, by positivity, fun q hq => ?_⟩
  rw [mul_div_cancel₀ _ three_ne_zero, distFrom_eq_dist] at hq
  have h1 := hRq (mem_closedBall.2 hq)
  simpa only [mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply] using h1

/-- The conditions, those on the pole, and the residue as one vector. -/
theorem append_poleConditions {X : Type*} [TopologicalSpace X] (O : Set X) (f l : X → ℂ) (τ : ℝ)
    (x : Fin k → ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    (Fin.append x ![(residueAlong O f 1 (stripForm u)).im,
      (residueAlong O f (fun x => l x - τ * Complex.I) (stripForm u)).im,
        (residueAlong O f 1 (stripForm u)).re] : Fin (k + 3) → ℝ) =
      (Fin.append (Fin.append x (poleConditions O f l τ u)) fun _ : Fin 1 =>
        (residueAlong O f 1 (stripForm u)).re : Fin (k + 2 + 1) → ℝ) := by
  funext i
  have h := fun i => Fin.append_left (Fin.append x (poleConditions O f l τ u))
    (fun _ : Fin 1 => (residueAlong O f 1 (stripForm u)).re) i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    exact ((h (Fin.castAdd 2 i)).trans (Fin.append_left _ _ i)).symm
  · rw [Fin.append_right]
    fin_cases i
    · exact ((h (Fin.natAdd k 0)).trans (Fin.append_right _ _ 0)).symm
    · exact ((h (Fin.natAdd k 1)).trans (Fin.append_right _ _ 1)).symm
    · exact (Fin.append_right (Fin.append x (poleConditions O f l τ u))
        (fun _ : Fin 1 => (residueAlong O f 1 (stripForm u)).re) 0).symm

section Hit

variable [T2Space X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X}
  {f : X → ℂ} {x y : X} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {v : C(closedBall (0 : ℂ) 1, X)} {c : ℝ × ℝ}

/-- **The charts about a hit**: a disc without a pole that meets the zeros of the first coordinate
transversally is a section of a chart family which is adapted to the blow-down there. -/
theorem BlowDown.exists_isHit (B : BlowDown J O f (stripForm v c) F) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hv : IsDiscBetween Tα Tβ J x y v) (hv0 : ∀ z, v z ∈ O → f (v z) ≠ 0)
    (hc : c.1 ∈ Ioo (0 : ℝ) 1) (hB : B.times ∈ 𝓝 c.1)
    (hd : deriv (SymplecticKhovanov.planeForm (B.fst ∘ B.toFun) (stripForm v))
      (Complex.equivRealProdCLM.symm c) ≠ 0) {S : Set (ℝ × ℝ)} (hS : IsClosed S) (hcS : c ∉ S) :
    ∃ Θ r Φ Ψ V W ρ R, ∃ ξ : StripSections d p,
      B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ ∧ ∀ q ∈ S, 3 * r < StripRep.distFrom c q := by
  obtain ⟨Θ, hΘ, heΘ, -⟩ := B.exists_isChart isOpen_univ (mem_univ _)
  obtain ⟨r, hr, hrq⟩ := B.exists_radius hc hB hd Θ.open_source heΘ hS hcS
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, -⟩ := hΘ.exists_isHitChart p hT hJ hv hr
    (fun q hq => (hrq q hq).1) (fun q hq => (hrq q hq).2.1) (fun q hq => (hrq q hq).2.2.1)
    fun q hq hq' h0 => by
      rw [(hrq q hq').2.2.2.2.1 h0, StripRep.distFrom, sub_self, norm_zero] at hq
      exact hq.not_gt hr
  exact ⟨Θ, r, Φ, Ψ, V, W, ρ, R, ξ,
    { h with
      isDiscBetween := hv
      isSectionOf := hξ
      eq_zero_iff := fun q hq => (hrq q hq).2.2.2.2
      deriv_ne_zero := hd
      ne_zero := hv0 }, fun q hq => not_le.1 fun h => (hrq q h).2.2.2.1 hq⟩

omit [T2Space X] in
/-- **The solutions of discs with one pole** that converge off a hit. -/
theorem BlowDown.IsHit.exists_solutions {e : X} {B : BlowDown J O f e F}
    {Θ : OpenPartialHomeomorph X F} {r : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
    (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hs : Function.Surjective (linearisation Φ J ξ)) [FiniteDimensional ℝ (linearisation Φ J ξ).ker]
    (hO : IsOpen O) {O' : Set X} (hf : IsPoleFunction J O' f)
    (hO' : ∀ x, x ∈ O ∧ f x = 0 ↔ x ∈ O' ∧ f x = 0) {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ n, IsDiscBetween Tα Tβ J x y (u n)) {t : ℝ × I}
    (hlim : TendstoOff u v (StripPath.stripPoint t)) (hc : ((t.2 : ℝ), t.1) = c)
    (hpole : ∀ n, ∃ a s, HasResidue O' f (stripForm (u n)) a s)
    (hsource : ∃ r' > 0, ∀ᶠ n in atTop, ∀ q, StripRep.distFrom c q ≤ r' →
      stripForm (u n) q ∈ B.source) :
    ∃ b : ℕ → ℂ × StripSections d p, Tendsto b atTop (𝓝 (0, ξ)) ∧ ∀ᶠ n in atTop,
      stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) (b n) = 0 ∧
      B.IsPoleChange Θ c r (poleCut c r) (b n).1 (fun q => Φ (q, CR.rep (b n).2 q))
        (stripForm (u n)) := by
  obtain ⟨r', hr', hsrc⟩ := hsource
  have hmem : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ B.source := fun q hq => by
    rw [h.isSectionOf.2 q (TR.openStrip_subset_strip (h.mem_openStrip hq))]
    exact (h.mem_source hq (h.isSectionOf.mem_ball q)).2
  have hring := hlim.eventually_forall (K := {q | StripRep.distFrom c q ≤ 3 * r} ∩
    {q | r' ≤ StripRep.distFrom c q}) ((isCompact_distFrom_le _ _).inter_right
      (isClosed_le continuous_const (continuous_distFrom _)))
    (fun q hq => TR.openStrip_subset_strip (h.mem_openStrip hq.1)) (fun hq => by
      have := hq.2
      rw [mem_ofPred_eq, hc, StripRep.distFrom, sub_self, norm_zero] at this
      exact this.not_gt hr') (P := fun _ x => x ∈ B.source) fun q hq =>
        (continuous_snd.tendsto (q, stripForm v q)).eventually
          (B.isOpen_source.mem_nhds (hmem q hq.1))
  refine h.toIsHitChart.exists_solutions hp hp' hT hJ h.isDiscBetween h.isSectionOf hs
    h.eq_zero_iff h.deriv_ne_zero hu hlim hc hO ?_
  filter_upwards [hsrc, hring, hlim.eventually_distFrom_le hf.isClosed
    (fun z hz => h.ne_zero z ((hO' _).2 hz).1 hz.2) (show 0 < 3 * r by linarith [h.pos])]
    with n h2 h3 h4
  refine ⟨fun q hq => (le_total (StripRep.distFrom c q) r').elim (h2 q) fun h5 => h3 q ⟨hq, h5⟩, ?_⟩
  obtain ⟨a, s, h5⟩ := hpole n
  have h6 := (h5.eq_zero_iff a (Ioo_subset_Icc_self h5.re_mem)).2 rfl
  exact ⟨_, hc ▸ h4 _ ⟨Ioo_subset_Icc_self h5.re_mem, mem_univ _⟩ h6, ((hO' _).2 h6).1,
    hf.contMDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds h6.1), h6.2⟩

end Hit

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {K : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {O O' U : Set X} {f l : X → ℂ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {v : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ} {t : I}

/-- **The discs with a small residue near a hit.**  The disc `v` without a pole meets the zeros of
the first coordinate of the blow-down `B` at the point `t + i τ` of the strip, which has the place
`t + i τ'`, and has the sign `ε` for the conditions `G` and the time of this zero.  Then for each
small `δ > 0` there is a disc `D δ` near `v` with one pole, at the time `τ'`, that has the residue
`δ` and satisfies the same conditions; the sign of `D δ` is `ε`, and no other disc nearby has these
properties. -/
theorem exists_discs_near_hit (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : K.ExtendsLocally)
    (h𝒥 : ∀ L, IsTamedPath Tα Tβ L → L ∈ 𝒥) (hf : IsPoleFunction J O f) (hO' : IsOpen O')
    (hO : ∀ x, x ∈ O' ∧ f x = 0 ↔ x ∈ O ∧ f x = 0) (h1 : IsNumerator J O' f univ 1) {τ' : ℝ}
    (hl : IsNumerator J O' f U fun x => l x - τ' * Complex.I)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hv0 : ∀ z, v z ∈ O → f (v z) ≠ 0)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) (B : BlowDown J O' f (stripForm v (t, τ)) F)
    (hB : B.times ∈ 𝓝 (t : ℝ))
    (hd : deriv (SymplecticKhovanov.planeForm (fun x => B.fst (B.toFun x)) (stripForm v))
      ⟨t, τ⟩ ≠ 0) {g : MeanCondition d X k} {θ : MeanCondition d X 1} (hgc : g.card = 2)
    (hg : g.IsDefinedAt (stripForm v)) (hθ : θ.IsDefinedAt (stripForm v))
    (hgt : ((t : ℝ), τ) ∉ g.support ∪ θ.support)
    (hG : ∀ u, IsDiscBetween Tα Tβ J (x : X) y u → g.IsDefinedAt (stripForm u) →
      G u = g.value (stripForm u))
    (hplace : ∀ u, IsDiscBetween Tα Tβ J (x : X) y u → ∀ q ∈ HeegaardFloer.strip,
      stripForm u q ∈ U ∧ l (stripForm u q) = q.1 + (q.2 + θ.value (stripForm u) 0) * Complex.I)
    (hτ : τ + θ.value (stripForm v) 0 = τ') {ε : ℤ} (hε : ε ≠ 0)
    (hsign : HasFieldSign o J φ v (fun w => Fin.append (g.slope (stripForm v) w) fun i =>
      hitHeight (fun x => B.fst (B.toFun x)) (stripForm v) ⟨t, τ⟩ w + θ.slope (stripForm v) w i) ε)
    {N : Set ℝ} (hN : N ∈ 𝓝 (t : ℝ))
    (hindex : ∀ᶠ δ in 𝓝[>] 0, ∀ u ∈ poleDiscs O f l τ' (N ×ˢ {δ}), G u = G v →
      IsDiscBetween Tα Tβ J (x : X) y u → IsRegularOfIndex p Tα Tβ J (x : X) y u (k + 1 + 2))
    (hsource : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, X), (∀ n, IsDiscBetween Tα Tβ J (x : X) y (u n)) →
      TendstoOff u v (StripPath.stripPoint (τ, t)) → ∃ r > 0, ∀ᶠ n in atTop, ∀ q,
        StripRep.distFrom (t, τ) q ≤ r → stripForm (u n) q ∈ B.source) :
    (∀ᶠ u in 𝓝 v, ∀ P, u ∉ poleDiscs O f l τ' P) ∧ ∃ D : ℝ → C(closedBall (0 : ℂ) 1, X),
      (∀ᶠ δ in 𝓝[>] 0, G (D δ) = G v ∧ D δ ∈ poleDiscs O f l τ' (N ×ˢ {δ}) ∧
        ∃ φ', D δ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ' ∧
          HasCutSign o J φ' (fun u => Fin.append (Fin.append (poleConditions O f l τ' u) (G u))
            fun _ : Fin 1 => (residueAlong O f 1 (stripForm u)).re) (D δ) ε ∧
          HasCutSign o J φ' (fun u => Fin.append (Fin.append (G u) (poleConditions O f l τ' u))
            fun _ : Fin 1 => (residueAlong O f 1 (stripForm u)).re) (D δ) ε) ∧
      (∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) →
        TendstoOff (fun n => D (δ n)) v (StripPath.stripPoint (τ, t))) ∧
      ∀ (δ : ℕ → ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)), Tendsto δ atTop (𝓝[>] 0) →
        (∀ n, IsDiscBetween Tα Tβ J (x : X) y (u n) ∧ G (u n) = G v ∧
          u n ∈ poleDiscs O f l τ' (univ ×ˢ {δ n})) →
        TendstoOff u v (StripPath.stripPoint (τ, t)) → ∀ᶠ n in atTop, u n = D (δ n) := by
  refine ⟨eventually_notMem_poleDiscs hf.isClosed hv0 l τ', ?_⟩
  have hvd := ((mem_moduliSpace_iff hJ.1 x.2 y.2).1 hv).1
  have hfO' : IsClosed {x | x ∈ O' ∧ f x = 0} := by
    simpa only [hO] using hf.isClosed
  obtain ⟨Θ, r, Φ, Ψ, V, W, ρ, R, ξ, h, hgs⟩ := B.exists_isHit p hT hJ hvd
    (fun z hz h0 => hv0 z ((hO _).1 ⟨hz, h0⟩).1 h0) ht hB hd
      (g.isCompact_support.isClosed.union θ.isCompact_support.isClosed) hgt
  obtain ⟨a, m, ha⟩ := h.exists_isZeroPlace hp hp' hJ.1
  obtain ⟨M, hM⟩ := h.exists_residueMean hJ.1 h1 hl hgc fun q hq => hgs q (.inl hq)
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 y.2
  obtain ⟨hsur, hfin, hbij⟩ := h.bijective_of_hasFieldSign hT hJ (hS φ) hv hε hsign
  obtain ⟨D, b, hb, hD, hDu⟩ := h.exists_discs hp hp' hT hJ hsur ha hg hθ hbij
  have hcond := h.eventually_conditions hp hp' hJ.1 hfO' ha hg hgs hplace τ'
  have hsig := h.eventually_hasFieldSign h𝒥 hT hJ (hS φ) hv hfO' ha hg hθ hgs hplace hM hε hsign
  have hmap : (BlowDown.hitMap Φ g θ a m (0, ξ)).1 = (G v, τ') := by
    have h2 : ∀ {j : ℕ} (q : MeanCondition d X j), q.value (fun z => Φ (z, CR.rep ξ z)) =
        q.value (stripForm v) := fun q => q.value_congr fun z hz =>
      (h.isSectionOf.2 z (q.support_subset_strip hz)).symm
    refine Prod.ext ((h2 g).trans (hG v hvd hg).symm) ?_
    change (a ξ).im + θ.value (fun z => Φ (z, CR.rep ξ z)) 0 = τ'
    rw [h2, ha.place_eq, ← hτ]
    rfl
  have hre : Tendsto (fun δ => (a (b δ).2).re) (𝓝[>] 0) (𝓝 (t : ℝ)) := by
    have h2 := (Complex.continuous_re.tendsto (a ξ)).comp
      (ha.contDiffAt_place.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp hb))
    rwa [ha.place_eq] at h2
  refine ⟨D, ?_, fun δ hδ => h.tendstoOff hp hp' hvd h.isSectionOf h.eq_zero_iff (hb.comp hδ)
    (hδ.eventually (hD.mono fun _ h2 => h2.2.2.2)) rfl, fun δ u hδ hu hlim => ?_⟩
  · filter_upwards [hD, hb.eventually hcond, hb.eventually hsig, hindex, hre.eventually hN,
      self_mem_nhdsWithin] with δ ⟨h2, h3, h4, hu, hpole⟩ h5 h6 h7 h8 hδ
    obtain ⟨⟨hgu, hgv⟩, ⟨h9, hres, hlu⟩, hring, h0⟩ := h5 _ hu hpole
    rw [h3, hmap] at hgv hres hlu
    have hGu : G (D δ) = G v := (hG _ hu hgu).trans hgv
    have hmem : D δ ∈ poleDiscs O f l τ' (N ×ˢ {δ}) := ⟨a (b δ).2, (a (b δ).2).re, δ, ⟨h8, rfl⟩,
      ⟨hres.re_mem, fun z hz => (hO _).symm.trans (hres.eq_zero_iff z hz), hres.ne_zero,
        hres.hasDerivAt⟩, hlu⟩
    let φ' : WhitneyClass Tα Tβ (x : X) y := Quot.mk _ ⟨D δ, hu.isWhitneyDisk⟩
    have huφ := (mem_moduliSpace_iff hJ.1 x.2 y.2 (φ := φ')).2 ⟨hu, rfl⟩
    have hsignD : HasCutSign o J φ' (fun u => Fin.append (Fin.append (G u)
        (poleConditions O f l τ' u)) fun _ : Fin 1 => (residueAlong O f 1 (stripForm u)).re)
          (D δ) ε := by
      refine ⟨M, ?_, ?_⟩
      · have h10 := hM.isGermAt hf hO hJ.1 hl.toIsHolomorphicFunction (M := moduliSpace
          𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y _) (fun _ hw => hw.2.2.2) (G := G)
          (fun w hw => hG w ((mem_moduliSpace_iff hJ.1 x.2 y.2).1 hw).1) huφ hgu hpole hring h0
          (by
            rw [hu.isWhitneyDisk.1 _ rfl, ← hvd.isWhitneyDisk.1 StripPath.bottomPoint rfl,
              hu.isWhitneyDisk.2.1 _ rfl, ← hvd.isWhitneyDisk.2.1 StripPath.topPoint rfl]
            exact ⟨fun h => hv0 _ h.1 h.2, fun h => hv0 _ h.1 h.2⟩)
          (h9.trans (by linarith [h.pos])) hres
        simpa only [append_poleConditions] using h10
      · obtain ⟨Φ', Ψ', V', W', ρ', R', hΦ, ξ', hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem
          hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
        obtain ⟨hs, -, hn⟩ := h7 _ hmem hGu hu Φ' Ψ' V' W' ρ' R' hΦ ξ' hξ
        refine h6 h2 h4 ?_ ?_ ?_ _ _ hu
          ((hT.isCutOutWithIndex_iff hJ hJ.complex.1 hp hp' hu hΦ hξ _).2 ⟨hs, hn⟩) hpole
        all_goals rw [h3]
        · exact Complex.ofReal_im δ
        · exact hδ
        · exact congrArg Prod.snd hmap
    refine ⟨hGu, hmem, φ', huφ, ?_, hsignD⟩
    simpa only [mul_comm 2 k, pow_mul', neg_one_sq, one_pow, one_mul] using
      hsignD.swap_append hT hJ (hS _) huφ
  · obtain ⟨b', hb', hsol⟩ := h.exists_solutions hp hp' hT hJ hsur hO' hf hO (fun n => (hu n).1)
      hlim rfl (fun n => (hu n).2.2.imp fun _ ⟨_, r, _, h2, _⟩ => ⟨r, h2⟩)
        (hsource u (fun n => (hu n).1) hlim)
    filter_upwards [hsol, hb'.eventually hcond, hb'.eventually hDu, hδ.eventually hD,
      hb'.eventually ((TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set ℂ))
        ρ).mem_nhds ⟨mem_univ _, h.isSectionOf.1⟩)] with n h2 h3 h4 h5 ⟨_, ρ', hρ', h6⟩
    obtain ⟨⟨hgu, hgv⟩, ⟨-, hres, hlu⟩, -, -⟩ := h3 _ (hu n).1 h2.2
    obtain ⟨a', s, r', ⟨-, rfl : r' = δ n⟩, hres', hl'⟩ := (hu n).2.2
    obtain ⟨rfl, hr⟩ := hres'.unique ⟨hres.re_mem, fun z hz =>
      (hO _).symm.trans (hres.eq_zero_iff z hz), hres.ne_zero, hres.hasDerivAt⟩
    have h7 : b' n = b (δ n) := h4 h2.1 (δ n) (by
      rw [hmap]
      refine Prod.ext (Prod.ext ?_ ?_) hr.symm
      · rw [← hgv, ← hG _ (hu n).1 hgu, (hu n).2.1]
      · simpa using congrArg Complex.im (hlu.symm.trans hl'))
    exact h.eq_of_isPoleChange (fun q => mem_ball_zero_iff.2 ((h6 q).trans_lt hρ'))
      (hu n).1.isWhitneyDisk h5.2.2.2.1.isWhitneyDisk h2.2 (h7 ▸ h5.2.2.2.2)

end SeidelSmith
