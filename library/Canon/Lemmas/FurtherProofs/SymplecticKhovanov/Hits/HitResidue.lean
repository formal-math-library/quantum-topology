/-
The residues of the discs with a small pole near a hit.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.HitFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleMeans
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Append
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RegularValues

/-!
# Residues near a hit

The solutions of the equation with a parameter near a hit are discs with one pole.  Its place is the
zero of the first coordinate, and the residue is the parameter times a function of the section.
Given conditions on discs, the residue and the place of the pole are together a mean over circles
about the hit.

## Main results

* `SeidelSmith.BlowDown.IsHit.eventually_exists_disc`: the discs.
* `SeidelSmith.BlowDown.IsHit.eventually_hasResidue`: their residues.
* `SeidelSmith.BlowDown.IsHitChart.exists_residueMean`: the mean.
* `SeidelSmith.BlowDown.IsResidueMean.isGermAt`: near a disc it consists of the conditions and the
  residue.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections linearisation stripMap chartLead)

noncomputable section

namespace SeidelSmith.BlowDown

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O U : Set X} {f l : X → ℂ} {e : X} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r τ : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
  {v : C(closedBall (0 : ℂ) 1, X)}


/-- **The discs with a small pole near a hit** exist for all solutions of the equation. -/
theorem IsHit.eventually_exists_disc (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) :
    ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b = 0 →
      b.1 ≠ 0 → ∃ u : C(closedBall (0 : ℂ) 1, X), IsDiscBetween Tα Tβ J x y u ∧
        B.IsPoleChange Θ c r (poleCut c r) b.1 (fun q => Φ (q, CR.rep b.2 q)) (stripForm u) := by
  obtain ⟨ρ', hρ', hξ⟩ := h.isSectionOf.1
  obtain ⟨r₁, h1, h2⟩ := exists_between hρ'
  have hmem : ((0 : ℂ), ξ) ∈ TR.stripDomain univ r₁ := ⟨mem_univ _, ρ', h1, hξ⟩
  filter_upwards [continuousAt_fst.eventually (h.eventually_mem_target h2),
    (TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set ℂ)) r₁).mem_nhds hmem]
      with b h3 h4 h0 hb
  obtain ⟨-, r₂, h4, h5⟩ := h4
  exact h.exists_isPoleChange hT hJ h.isDiscBetween.left_mem h.isDiscBetween.right_mem hp hp' hb h2
    h3 (fun q => (h5 q).trans h4.le) h0

/-- **The pole of a disc near a hit** is the zero of the section, and the residue is the product of
the number and the inverse of the derivative there. -/
theorem IsHit.eventually_hasResidue (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hf : IsClosed {x | x ∈ O ∧ f x = 0}) {a m : StripSections d p → ℂ}
    (ha : B.IsZeroPlace c r Φ ξ a m) :
    ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), ∀ u : C(closedBall (0 : ℂ) 1, X),
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      B.IsPoleChange Θ c r (poleCut c r) b.1 (fun q => Φ (q, CR.rep b.2 q)) (stripForm u) →
        StripRep.distFrom c (Complex.equivRealProdCLM (a b.2)) < r ∧
          HasResidue O f (stripForm u) (a b.2) (b.1 * m b.2) ∧
            ∀ q, StripRep.distFrom c q ≤ 3 * r → B.fst (B.toFun (stripForm u q)) ≠ 0 ∨
              B.snd (B.toFun (stripForm u q)) ≠ 0 := by
  have hs : Tendsto Prod.snd (𝓝 ((0 : ℂ), ξ)) (𝓝 ξ) := continuous_snd.tendsto _
  have hdist : ∀ z : ℂ, StripRep.distFrom c (Complex.equivRealProdCLM z) =
      dist z (Complex.equivRealProdCLM.symm c) := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hball : ∀ᶠ ζ in 𝓝 ξ, a ζ ∈ ball (Complex.equivRealProdCLM.symm c) r :=
    ha.contDiffAt_place.continuousAt.eventually (by
      rw [ha.place_eq]
      exact ball_mem_nhds _ h.pos)
  filter_upwards [hs.eventually (h.eventually_ne_zero hp hp' hf), hs.eventually ha.eventually,
    hs.eventually hball, (TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen
      (univ : Set ℂ)) ρ).mem_nhds ⟨mem_univ _, h.isSectionOf.1⟩] with b h1 h2 h3 h4 u hu hpole
  obtain ⟨h5, h6, h7⟩ := h2 u hu fun q hq => ⟨hpole.mem_source q hq, by
    rw [hpole.toFun_eq q hq, map_add, map_smul, B.fst_vector, smul_zero, add_zero]⟩
  refine ⟨(hdist _).trans_lt h3, h7 ▸ hpole.hasResidue hJ hu h1 h3 h5 h6, fun q hq => ?_⟩
  rw [hpole.toFun_eq q hq]
  obtain ⟨-, r', hr', h8⟩ := h4
  exact h.ne_zero_or hq (mem_ball_zero_iff.2 ((h8 q).trans_lt hr')) hpole.ne_zero

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of a mean along a curve of sections. -/
theorem IsHitChart.hasDerivAt_value (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) {l : ℕ} (q : MeanCondition d X l) {η : StripSections d p}
    (hη : ∀ z ∈ q.support, CR.rep η z ∈ ball (0 : Fin d → ℂ) ρ ∧ (z, Φ (z, CR.rep η z)) ∈ q.source)
    {γ : ℝ → StripSections d p} {w : StripSections d p} (hγ : HasDerivAt γ w 0) (h0 : γ 0 = η) :
    HasDerivAt (fun t => q.value fun z => Φ (z, CR.rep (γ t) z))
      (q.slope (fun z => Φ (z, CR.rep η z)) fun z =>
        GLUB.fibreDeriv Φ (z, CR.rep η z) (CR.rep w z)) 0 := by
  obtain ⟨hO, hs, hd⟩ := q.contDiffOn_value hp hp' h.toIsDiscChart
  have h1 : ∀ z ∈ q.support, (z, CR.rep η z) ∈ V ∧ (z, Φ (z, CR.rep η z)) ∈ q.source :=
    fun z hz => ⟨h.subset_source ⟨q.support_subset_strip hz, (hη z hz).1⟩, (hη z hz).2⟩
  rw [← hd η h1 w]
  exact ((hs.contDiffAt (hO.mem_nhds h1)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A numerator is one on every smaller open set. -/
theorem _root_.SeidelSmith.IsNumerator.mono {q : X → ℂ} (h : IsNumerator J O f U q) {U' : Set X}
    (hU' : IsOpen U') (hU : U' ⊆ U) : IsNumerator J O f U' q where
  isOpen := hU'
  contMDiffOn := h.contMDiffOn.mono hU
  holomorphic s hs x hx := h.holomorphic s hs x (hU hx)
  surjective_div x hx := h.surjective_div x ⟨hx.1, hU hx.2⟩

variable (B) in
/-- The disc `u` meets the ring about the point `c` where the coordinates with the slope are defined
and off the zeros of the first coordinate, and near `c` the function `l` is not `i τ`. -/
structure IsOffRing (Θ : OpenPartialHomeomorph X F) (U : Set X) (l : X → ℂ) (c : ℝ × ℝ) (r τ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop where
  mem : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q ∈ U
  ne : ∀ q, StripRep.distFrom c q ≤ 3 * r → l (stripForm u q) - τ * Complex.I ≠ 0
  mem_source : ∀ q, 2 * r < StripRep.distFrom c q → StripRep.distFrom c q ≤ 3 * r →
    stripForm u q ∈ Θ.source
  fst_ne_zero : ∀ q, 2 * r < StripRep.distFrom c q → StripRep.distFrom c q ≤ 3 * r →
    B.fst (B.toFun (stripForm u q)) ≠ 0

variable (B) in
/-- For the discs with one pole near the point `c` the mean `H` consists of the conditions `g` and
of three forms in the residue: its imaginary part, that of the product with `l - i τ`, and its real
part. -/
structure IsResidueMean (Θ : OpenPartialHomeomorph X F) (U : Set X) (l : X → ℂ) (c : ℝ × ℝ)
    (r τ : ℝ) (g : MeanCondition d X k) (H : MeanCondition d X (k + 3)) : Prop where
  lt_distFrom : ∀ q ∈ H.support, 2 * r < StripRep.distFrom c q
  isDefinedAt : ∀ u : C(closedBall (0 : ℂ) 1, X), g.IsDefinedAt (stripForm u) →
    B.IsOffRing Θ U l c r τ u → H.IsDefinedAt (stripForm u)
  value_eq : ∀ u : C(closedBall (0 : ℂ) 1, X), g.IsDefinedAt (stripForm u) →
    B.IsOffRing Θ U l c r τ u → IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
    (∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q ∈ B.source ∧
      (B.fst (B.toFun (stripForm u q)) ≠ 0 ∨ B.snd (B.toFun (stripForm u q)) ≠ 0)) →
    ∀ a s, StripRep.distFrom c (Complex.equivRealProdCLM a) ≤ 2 * r →
      HasResidue O f (stripForm u) a s → H.value (stripForm u) =
        Fin.append (g.value (stripForm u)) ![s.im,
          (s * (l (stripForm u (Complex.equivRealProdCLM a)) - τ * Complex.I)).im, s.re]

/-- **The conditions together with the residue** are a mean for all discs with one pole near the
hit. -/
theorem IsHitChart.exists_residueMean (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h1 : IsNumerator J O f univ 1)
    (hl : IsNumerator J O f U fun x => l x - τ * Complex.I) {g : MeanCondition d X k}
    (hg : g.card = 2) (hgs : ∀ q ∈ g.support, 3 * r < StripRep.distFrom c q) :
    ∃ H, B.IsResidueMean Θ U l c r τ g H := by
  have hr := h.pos
  have hdist : ∀ z : ℂ, StripRep.distFrom c (Complex.equivRealProdCLM z) =
      dist z (Complex.equivRealProdCLM.symm c) := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hle {t : ℝ} (ht : t ≤ 3) {z : ℂ}
      (hz : z ∈ closedBall (Complex.equivRealProdCLM.symm c) (t * r)) :
      StripRep.distFrom c (Complex.equivRealProdCLM z) ≤ 3 * r :=
    (hdist z).trans_le ((mem_closedBall.1 hz).trans (mul_le_mul_of_nonneg_right ht hr.le))
  have hsph {t : ℝ} {z : ℂ} (hz : z ∈ sphere (Complex.equivRealProdCLM.symm c) (t * r)) :
      StripRep.distFrom c (Complex.equivRealProdCLM z) = t * r := (hdist z).trans (mem_sphere.1 hz)
  set U' := {x ∈ U | l x - τ * Complex.I ≠ 0} with hU'
  have hUo : IsOpen U' := hl.contMDiffOn.continuousOn.isOpen_inter_preimage hl.isOpen
    isOpen_compl_singleton
  obtain ⟨M, hM, hMs, hMd, hMv⟩ := exists_poleMean h.isChart hJ h1 (fun _ _ => one_ne_zero)
    (mul_pos (show (0 : ℝ) < 9 / 4 by norm_num) hr)
    (fun z hz => h.interior _ (hle (by norm_num) hz))
    (fun z hz => h.mem_times _ (hle (by norm_num) hz))
    (ContinuousLinearMap.pi ![Complex.imCLM, Complex.reCLM])
  obtain ⟨N, hN, hNs, hNd, hNv⟩ := exists_poleMean h.isChart hJ (hl.mono hUo (sep_subset _ _))
    (fun _ hx => hx.2) (mul_pos (show (0 : ℝ) < 11 / 4 by norm_num) hr)
    (fun z hz => h.interior _ (hle (by norm_num) hz))
    (fun z hz => h.mem_times _ (hle (by norm_num) hz))
    (ContinuousLinearMap.pi fun _ : Fin 1 => Complex.imCLM)
  obtain ⟨P, hP, hPs, hPv⟩ := MeanCondition.exists_append (hM.trans hN.symm) (by
    rw [hMs, hNs, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    have h2 := hsph hz
    rw [← hzz', hsph hz'] at h2
    linarith)
  have hPr : ∀ q ∈ P.support, 2 * r < StripRep.distFrom c q ∧ StripRep.distFrom c q ≤ 3 * r := by
    rw [hPs, hMs, hNs]
    rintro q (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;> rw [hsph hz] <;> constructor <;> nlinarith
  let L : (Fin (2 + 1) → ℝ) →L[ℝ] Fin 3 → ℝ := .pi fun i => .proj (![0, 2, 1] i)
  obtain ⟨H, hH, hHs, hHv⟩ := MeanCondition.exists_append (h := g) (g := P.map L)
    (hg.trans (hP.trans hM).symm) (Set.disjoint_left.2 fun q hq hq' =>
      (hPr q hq').2.not_gt (hgs q hq))
  have hdef : ∀ u : C(closedBall (0 : ℂ) 1, X), B.IsOffRing Θ U l c r τ u →
      M.IsDefinedAt (stripForm u) ∧ N.IsDefinedAt (stripForm u) := fun u hu => by
    refine ⟨(hMd _).2 fun z hz => ?_, (hNd _).2 fun z hz => ?_⟩ <;>
      have h2 : 2 * r < StripRep.distFrom c (Complex.equivRealProdCLM z) ∧
        StripRep.distFrom c (Complex.equivRealProdCLM z) ≤ 3 * r := by
          rw [hsph hz]
          constructor <;> nlinarith
    · exact ⟨⟨hu.mem_source _ h2.1 h2.2, mem_univ _⟩, hu.fst_ne_zero _ h2.1 h2.2⟩
    · exact ⟨⟨hu.mem_source _ h2.1 h2.2, hu.mem _ h2.2, hu.ne _ h2.2⟩, hu.fst_ne_zero _ h2.1 h2.2⟩
  refine ⟨H, fun q hq => ?_, fun u hgu hu => ?_, fun u hgu hu hJu hus a s ha hs => ?_⟩
  · rw [hHs] at hq
    exact hq.elim (fun hq => by linarith [hgs q hq]) fun hq => (hPr q hq).1
  · exact (hHv u hgu (hPv u (hdef u hu).1 (hdef u hu).2).1).1
  · obtain ⟨hPu, hPu'⟩ := hPv u (hdef u hu).1 (hdef u hu).2
    have hmem {t : ℝ} (ht : 2 < t) : a ∈ ball (Complex.equivRealProdCLM.symm c) (t * r) :=
      mem_ball.2 ((hdist a).symm.trans_lt (ha.trans_lt (mul_lt_mul_of_pos_right ht hr)))
    have h2 := hMv u hJu (hdef u hu).1 (fun z hz => ⟨⟨(hus _ (hle (by norm_num) hz)).1, mem_univ _⟩,
      (hus _ (hle (by norm_num) hz)).2⟩) a (hmem (by norm_num)) s hs
    have h3 := hNv u hJu (hdef u hu).2 (fun z hz => ⟨⟨(hus _ (hle (by norm_num) hz)).1,
      hu.mem _ (hle (by norm_num) hz), hu.ne _ (hle (by norm_num) hz)⟩,
        (hus _ (hle (by norm_num) hz)).2⟩) a (hmem (by norm_num)) s hs
    rw [(hHv u hgu hPu).2, P.value_map L hPu, hPu', h2, h3]
    congr 1
    funext i
    fin_cases i
    · change (s * 1).im = s.im
      rw [mul_one]
    · rfl
    · change (s * 1).re = s.re
      rw [mul_one]

section Germ

variable {O' : Set X} {g : MeanCondition d X k} {H : MeanCondition d X (k + 3)}

/-- **Near a disc with a small pole** the conditions and the forms in the residue are a mean. -/
theorem IsResidueMean.isGermAt (hH : B.IsResidueMean Θ U l c r τ g H) (hf : IsPoleFunction J O' f)
    (hO : ∀ x, x ∈ O ∧ f x = 0 ↔ x ∈ O' ∧ f x = 0) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hl : IsHolomorphicFunction J U fun x => l x - τ * Complex.I)
    {M : Set C(closedBall (0 : ℂ) 1, X)} (hM : ∀ u ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
    (hG : ∀ u ∈ M, g.IsDefinedAt (stripForm u) → G u = g.value (stripForm u))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ M) (hg : g.IsDefinedAt (stripForm u)) {t : ℂ}
    {w : ℝ × ℝ → X} (hpole : B.IsPoleChange Θ c r (poleCut c r) t w (stripForm u))
    (hring : B.IsOffRing Θ U l c r τ u) (h0 : ∀ q, StripRep.distFrom c q ≤ 3 * r →
      B.fst (B.toFun (stripForm u q)) ≠ 0 ∨ B.snd (B.toFun (stripForm u q)) ≠ 0)
    (hends : ¬(u StripPath.bottomPoint ∈ O' ∧ f (u StripPath.bottomPoint) = 0) ∧
      ¬(u StripPath.topPoint ∈ O' ∧ f (u StripPath.topPoint) = 0)) {a s : ℂ}
    (ha : StripRep.distFrom c (Complex.equivRealProdCLM a) < 2 * r)
    (hs : HasResidue O f (stripForm u) a s) :
    H.IsGermAt M (fun u => Fin.append (G u) ![(residueAlong O' f 1 (stripForm u)).im,
      (residueAlong O' f (fun x => l x - τ * Complex.I) (stripForm u)).im,
        (residueAlong O' f 1 (stripForm u)).re]) u := by
  have hr := hpole.radius_pos
  have hn := isNearOff_nhds hf.isClosed hends.1 hends.2
  have hcpt : ∀ t : ℝ, IsCompact {q | StripRep.distFrom c q ≤ t} := fun t => by
    have h1 : {q | StripRep.distFrom c q ≤ t} = Complex.equivRealProdCLM ''
        closedBall (Complex.equivRealProdCLM.symm c) t := by
      ext q
      rw [ContinuousLinearEquiv.image_eq_preimage_symm]
      simp only [mem_ofPred_eq, mem_preimage, mem_closedBall, distFrom_eq_dist]
    exact h1 ▸ (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hstrip : ∀ q, StripRep.distFrom c q ≤ 3 * r → q ∈ HeegaardFloer.strip := fun q hq =>
    ⟨Ioo_subset_Icc_self (hpole.interior q hq), mem_univ _⟩
  have hN : IsOpen {x | x ∈ B.source ∧ (B.fst (B.toFun x) ≠ 0 ∨ B.snd (B.toFun x) ≠ 0)} :=
    B.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage B.isOpen_source
      ((isOpen_ne_fun B.fst.continuous continuous_const).union
        (isOpen_ne_fun B.snd.continuous continuous_const))
  have hN' : IsOpen {x | x ∈ B.source ∧ B.fst (B.toFun x) ≠ 0} :=
    B.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage B.isOpen_source
      (isOpen_ne_fun B.fst.continuous continuous_const)
  have hU : IsOpen {x ∈ U | l x - τ * Complex.I ≠ 0} :=
    hl.contMDiffOn.continuousOn.isOpen_inter_preimage hl.isOpen isOpen_compl_singleton
  have hclosed : IsClosed {q | 2 * r ≤ StripRep.distFrom c q} :=
    isClosed_le continuous_const (continuous_distFrom c)
  have hsrc := hn.eventually_forall_mem (Θ.open_source.inter hN')
    ((hcpt (3 * r)).inter_right hclosed) (fun q hq => hstrip q hq.1) fun q hq => by
      rw [hpole.eq_outside q (hstrip q hq.1) hq.2]
      have h1 := hpole.mem_chart q hq.1
      exact ⟨h1, B.finite_subset (hpole.isChart.subset h1), hpole.fst_ne_zero q
        ((le_mul_of_one_le_left hr.le one_le_two).trans hq.2) hq.1⟩
  refine ⟨hH.isDefinedAt u hg hring, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [MeanCondition.eventually_isDefinedAt hg, hf.eventually_hasResidue hJ (hM u hu) hn
    ⟨hs.re_mem, fun z hz => (hO _).symm.trans (hs.eq_zero_iff z hz), hs.ne_zero, hs.hasDerivAt⟩
      (sub_pos.2 ha), hn.eventually_forall_mem hN (hcpt (3 * r)) hstrip fun q hq =>
        ⟨hpole.mem_source q hq, h0 q hq⟩, hn.eventually_forall_mem hU (hcpt (3 * r)) hstrip
          fun q hq => ⟨hring.mem q hq, hring.ne q hq⟩, hsrc] with u' h1 h2 h3 h4 h5 hu'
  obtain ⟨b, s', hs', hb, -⟩ := h2 (hM u' hu')
  have hbr : StripRep.distFrom c (Complex.equivRealProdCLM b) ≤ 2 * r := by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply] at hb ⊢
    have h6 := dist_triangle b a (Complex.equivRealProdCLM.symm c)
    rw [dist_eq_norm b a] at h6
    linarith
  rw [hH.value_eq u' h1 ⟨fun q hq => (h4 q hq).1, fun q hq => (h4 q hq).2,
    fun q hq hq' => (h5 q ⟨hq', hq.le⟩).1, fun q hq hq' => (h5 q ⟨hq', hq.le⟩).2.2⟩ (hM u' hu') h3
      b s' hbr ⟨hs'.re_mem, fun z hz => (hO _).trans (hs'.eq_zero_iff z hz), hs'.ne_zero,
        hs'.hasDerivAt⟩, hG u' hu' h1, hs'.residueAlong_eq, hs'.residueAlong_eq, Pi.one_apply,
    mul_one]

end Germ

end SeidelSmith.BlowDown
