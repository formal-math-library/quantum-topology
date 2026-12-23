/-
Local isomorphisms of marked bifold bundles as unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoRatios

/-!
# Isomorphisms of marked bundles as unit quaternions

An isomorphism of bifold bundles is the conjugation by unit quaternions, which are unique up to
their signs.  If it lifts to the markings, the signs can be chosen such that the ratios of two such
isomorphisms are smooth sections.  So marked bundles which are isomorphic near each point are
isomorphic if a bundle of quaternion algebras has a section without zeros.

## Main result

* `FurtherProofs.Orbifold.Official.exists_units`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (contDiff_conjTurn isRotation_of_lifts
  liftsRotation_quaternionTurn quaternionTurn quaternionTurn_mul quaternionTurn_of_lifts)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S R : Set M} {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P Q : BifoldBundle A}
  {B : FrameOneForm A} (hB : Q.IsConnection B) {L : SpinLift P R} {L' : SpinLift Q R}

/-- Smooth sections which agree on a dense set are equal. -/
private theorem eq_of_frequently {f f' : Bifold A → ℍ[ℝ]} {m : Bifold A}
    (hf : (quaternionBundle g ho hA hB).IsSmoothAt f m)
    (hf' : (quaternionBundle g ho hA hB).IsSmoothAt f' m)
    (h : ∃ᶠ z : Over A in 𝓝 (lift m), f (proj z) = f' (proj z)) : f m = f' m := by
  have h1 := tendsto_nhds_unique_of_frequently_eq (ContMDiffAt.continuousAt hf).tendsto
    (ContMDiffAt.continuousAt hf').tendsto (h.mono fun z hz =>
      congrArg ((quaternionBundle g ho hA hB).cover.turn _ z) hz)
  simpa only [Function.comp_apply, proj_lift] using
    ((quaternionBundle g ho hA hB).cover.turn _ _).injective h1

section Sections

variable {κ : Type*} {O : κ → Set M} (hO : ∀ k, IsOpen (O k)) (hM : ∀ m, ∃ k, m ∈ O k)
  {τ : κ → FrameZeroForm A} (hτ : ∀ k, IsIsoOver P Q (O k) (τ k))
  {v : κ → A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
  (hv : ∀ k, IsLiftedIso L L' (τ k) (O k ∩ R) (v k)) {c : κ → κ → Bifold A → ℍ[ℝ]}
  (hcv : ∀ k l {p q x y}, p ∈ L.pieces → q ∈ L'.pieces → x ∈ p.2 → y ∈ q.2 →
    A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ O k ∩ O l ∩ R →
      sectionValue Q (c k l) q.1 y = v k p q x y * star (v l p q x y))
  (hcr : ∀ k l {i x}, A.IsRegularPoint i x → A.chart i x ∈ O k ∩ O l →
    LiftsRotation (sectionValue Q (c k l) i x) (τ k i x * star (τ l i x)))

include g ho hA hB hO hM hτ hv hcv hcr in
/-- Sections of norm one over the sets of a cover whose ratios are those of the isomorphisms change
these to a global one. -/
private theorem exists_isBundleIso_of_sections {s : κ → Bifold A → ℍ[ℝ]} (hs1 : ∀ k m, ‖s k m‖ = 1)
    (hs : ∀ k, ∀ m ∈ O k, (quaternionBundle g ho hA hB).IsSmoothAt (s k) m)
    (hsc : ∀ k l, ∀ m ∈ O k ∩ O l, s k m = c k l m * s l m) :
    ∃ ρ, P.IsBundleIso Q ρ ∧ L.IsCompatible L' R ρ := by
  choose κ₀ hκ₀ using hM
  have h1 (k) {i x} : ‖sectionValue Q (s k) i x‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (hs1 _ _)
  have h2 (k l) {i x} (hm : A.chart i x ∈ O k ∩ O l) : sectionValue Q (s k) i x =
      sectionValue Q (c k l) i x * sectionValue Q (s l) i x := by
    rw [sectionValue, hsc k l _ hm, quaternionTurn_mul]
    rfl
  let θ : FrameZeroForm A := fun i x =>
    star (conjTurn (sectionValue Q (s (κ₀ (A.chart i x))) i x)) * τ (κ₀ (A.chart i x)) i x
  have hθ (k) {i x} (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ O k) :
      θ i x = star (conjTurn (sectionValue Q (s k) i x)) * τ k i x := by
    set l := κ₀ (A.chart i x)
    have h3 := hcr k l hx ⟨hm, hκ₀ _⟩
    have h4 := lifts_mul h3 (liftsRotation_conjTurn (h1 l (i := i) (x := x)))
    rw [← h2 k l ⟨hm, hκ₀ _⟩] at h4
    have h5 := (hτ k).isRotation hx.1 hm
    have h6 : star (τ l i x) * τ l i x = 1 := ((hτ l).isRotation hx.1 (hκ₀ _)).1
    rw [eq_of_lifts (liftsRotation_conjTurn (h1 k)) h4, star_mul, star_mul, star_star]
    simp only [mul_assoc]
    rw [h5.1, mul_one]
  -- the global isomorphism
  obtain ⟨ρ, hρ, hρθ⟩ := exists_isIsoOver_of_isFree (P := P) (Q := Q) (O := univ) isOpen_univ
    (θ := θ) (fun i x hx _ => by
      set k := κ₀ (A.chart i x)
      have h3 := (isOpen_inter_preimage_chart A i (hO k)).mem_nhds ⟨hx, hκ₀ _⟩
      obtain ⟨G, hG, hGs⟩ := exists_contDiffAt_sectionValue g ho hA hB hx (hs k _ (hκ₀ _))
      refine ⟨fun r => star (conjTurn (G r)) * τ k i r, (contDiff_star.contDiffAt.comp x
        (contDiff_conjTurn.contDiffAt.comp x hG)).clm_comp
          (((hτ k).contDiffOn i).contDiffAt h3), ?_⟩
      filter_upwards [hGs, h3] with r h4 h5 h6
      rw [hθ k ⟨h5.1, h6⟩ h5.2, h4 h6]) (fun {i x} hx _ => isRotation_mul (isRotation_star
        (isRotation_of_lifts (liftsRotation_conjTurn (h1 _)))) ((hτ _).isRotation hx.1 (hκ₀ _)))
    fun {i j x y} hx hy e _ => by
      set k := κ₀ (A.chart i x)
      have h3 := Q.isRotation _ _ _ _ hx hy e
      have h4 := liftsRotation_quaternionTurn h3 (liftsRotation_conjTurn (h1 k (i := i) (x := x)))
      rw [turn_sectionValue hx hy e] at h4
      rw [hθ k hx (hκ₀ _), hθ k hy (e ▸ hκ₀ _), eq_of_lifts (liftsRotation_conjTurn (h1 k)) h4,
        mul_assoc _ (τ k j y), ← (hτ k).transition_mul hx hy e (hκ₀ _), star_mul, star_mul,
        star_star]
      simp only [mul_assoc]
      rw [← mul_assoc (star (Q.transition i j x y)) (Q.transition i j x y), h3.1, one_mul]
  refine ⟨ρ, ⟨fun i => (hρ.contDiffOn i).mono fun _ hx => ⟨hx, mem_univ _⟩,
    fun i x hx => hρ.isRotation hx (mem_univ _),
    fun i j x y hx hy e => hρ.transition_mul hx hy e (mem_univ _)⟩, ?_⟩
  -- its lifts
  have h3 (k) {p q x y} (hp : p ∈ L.pieces) (hq : q ∈ L'.pieces) (hx : x ∈ p.2) (hy : y ∈ q.2)
      (e : A.chart p.1 x = A.chart q.1 y) (hm : A.chart p.1 x ∈ O k ∩ R) :
      star (sectionValue Q (s (κ₀ (A.chart p.1 x))) q.1 y) * v (κ₀ (A.chart p.1 x)) p q x y =
        star (sectionValue Q (s k) q.1 y) * v k p q x y := by
    set l := κ₀ (A.chart p.1 x)
    have h4 : A.chart p.1 x ∈ O k ∩ O l := ⟨hm.1, hκ₀ _⟩
    rw [h2 k l (e ▸ h4), hcv k l hp hq hx hy e ⟨h4, hm.2⟩, star_mul, star_mul, star_star]
    simp only [mul_assoc]
    rw [(unit_mul_star ((hv k).liftsRotation hp hq hx hy e hm).1).2, mul_one]
  refine isCompatible_iff.2 ⟨fun p q x y =>
    star (sectionValue Q (s (κ₀ (A.chart p.1 x))) q.1 y) * v (κ₀ (A.chart p.1 x)) p q x y,
      fun {p q x y} hp hq hx hy e hm => ?_,
        fun {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm => ?_,
          fun {p q U ψ} hp hq hψ r hr => ?_⟩
  · set k := κ₀ (A.chart p.1 x)
    have h4 := isRegularPoint_piece L hp hx
    have h5 := isRegularPoint_piece L' hq hy
    rw [hρ.transition_mul h4 h5 e (mem_univ _), hρθ h5 (mem_univ _), hθ k h5 (e ▸ hκ₀ _), mul_assoc,
      ← (hτ k).transition_mul h4 h5 e (hκ₀ _)]
    exact lifts_mul (lifts_star (liftsRotation_conjTurn (h1 k))).1
      ((hv k).liftsRotation hp hq hx hy e ⟨hκ₀ _, hm⟩)
  · set k := κ₀ (A.chart p.1 x) with hk
    have h4 := isRegularPoint_piece L' hq hy
    have h5 := isRegularPoint_piece L' hq' hy'
    have e₁ := e'.symm.trans e''
    have h6 := L'.liftsRotation q hq q' hq' y hy y' hy' e₁
    rw [← e, ← hk, mul_assoc, (hv k).mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' ⟨hκ₀ _, hm⟩,
      ← turn_sectionValue h4 h5 e₁, quaternionTurn_of_lifts (Q.isRotation _ _ _ _ h4 h5 e₁) h6,
      star_mul, star_mul, star_star]
    simp only [mul_assoc]
    rw [← mul_assoc (star (L'.lift q q' y y')), (unit_mul_star h6.1).2, one_mul]
  · set k := κ₀ (A.chart p.1 r)
    obtain ⟨G, hG, hGs⟩ := exists_contDiffAt_sectionValue g ho hA hB
      (isRegularPoint_piece L' hq hr.2.1).1
        (hs k _ ((hψ.2.2.2.2 r hr.1.1).symm ▸ hκ₀ (A.chart p.1 r)))
    have h4 : ContinuousAt ψ r := hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hr.1.1)
    have h5 : ∀ᶠ t in 𝓝[{t ∈ U ∩ p.2 | ψ t ∈ q.2 ∧ A.chart p.1 t ∈ R}] r,
        A.chart p.1 t ∈ O k := nhdsWithin_le_nhds <|
      ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain _).mem_nhds
        (isRegularPoint_piece L hp hr.1.2).1)).eventually_mem ((hO k).mem_nhds (hκ₀ _))
    refine ((hG.continuousAt.comp h4).star.continuousWithinAt.mul (((hv k).continuousOn hp hq hψ r
      ⟨hr.1, hr.2.1, hκ₀ _, hr.2.2⟩).mono_of_mem_nhdsWithin ?_)).congr_of_eventuallyEq_of_mem ?_ hr
    · filter_upwards [self_mem_nhdsWithin, h5] with t ht h6 using ⟨ht.1, ht.2.1, h6, ht.2.2⟩
    · filter_upwards [self_mem_nhdsWithin, h5, nhdsWithin_le_nhds (h4.eventually hGs)]
        with t ht h6 h7
      rw [h3 k hp hq ht.1.2 ht.2.1 (hψ.2.2.2.2 t ht.1.1).symm ⟨h6, ht.2.2⟩,
        h7 (isRegularPoint_piece L' hq ht.2.1).2]
      rfl

end Sections

/-- **Local isomorphisms of marked bundles** are given by unit quaternions with smooth ratios.  A
function without zeros which fits to them gives an isomorphism. -/
theorem exists_units (hR : IsSlight 𝓘(ℝ, Coord n)
      (proj ⁻¹' (R : Set (Bifold A)) : Set (Cover 𝓘(ℝ, Coord n) (Bifold A)))ᶜ)
    {κ : Type*} {O : κ → Set M} (hO : ∀ k, IsOpen (O k)) (hM : ∀ m, ∃ k, m ∈ O k)
    {τ : κ → FrameZeroForm A} (hτ : ∀ k, IsIsoOver P Q (O k) (τ k))
    (h : ∀ k, L.IsCompatible L' (O k ∩ R) (τ k)) :
    ∃ u : κ → Bifold A → ℍ[ℝ], (∀ k p, ‖u k p‖ = 1) ∧
      (∀ k l, ∀ p ∈ O k ∩ O l,
        (quaternionBundle g ho hA hB).IsSmoothAt (fun y => u k y * (u l y)⁻¹) p) ∧
      ∀ f : Bifold A → ℍ[ℝ], (∀ p, f p ≠ 0) → (∀ k, ∀ p ∈ O k,
        (quaternionBundle g ho hA hB).IsSmoothAt (fun y => u k y * f y) p) →
          ∃ σ, P.IsBundleIso Q σ ∧ L.IsCompatible L' R σ := by
  classical
  choose v hv using fun k => isCompatible_iff.1 (h k)
  choose c hc hcv hcr using fun k l => exists_ratio (hτ k) (hτ l) (hv k) (hv l) g ho hA hB (hO k)
    (hO l) hR
  choose κ₀ hκ₀ using hM
  have hn (k l) (m : Bifold A) (hm : m ∈ O k ∩ O l) : ‖c k l m‖ = 1 := by
    refine tendsto_nhds_unique_of_frequently_eq (hc k l m hm).continuousAt_norm.tendsto
      tendsto_const_nhds (((mem_closure_iff_frequently.1 (dense_of_isSlight hR m)).and_eventually
        (((hO k).inter (hO l)).mem_nhds hm)).mono fun y hy => ?_)
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece y hy.1
    exact (LinearIsometryEquiv.norm_map _ _).symm.trans
      (hcr k l (isRegularPoint_piece L hp hx) hy.2).1
  have hm (k l j) (m : Bifold A) (hm : m ∈ O k ∩ O l) (hm' : m ∈ O j) :
      c k l m * c l j m = c k j m := by
    have hD := hR.dense_compl
    rw [compl_compl] at hD
    have h1 : (proj : Over A → Bifold A) ⁻¹' (O k ∩ O l ∩ O j) ∈ 𝓝 (lift m) :=
      continuous_proj.continuousAt.preimage_mem_nhds (by
        rw [proj_lift]
        exact (((hO k).inter (hO l)).inter (hO j)).mem_nhds ⟨hm, hm'⟩)
    refine eq_of_frequently g ho hA hB (QuaternionBundle.isSmoothAt_mul (hc k l m hm)
      (hc l j m ⟨hm.2, hm'⟩)) (hc k j m ⟨hm.1, hm'⟩) (((mem_closure_iff_frequently.1
        (hD (lift m))).and_eventually h1).mono fun z hz => ?_)
    obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece _ hz.1
    obtain ⟨q, hq, y, hy, e'⟩ := L'.exists_piece _ hz.1
    have e₁ := e.trans e'.symm
    have hz' : A.chart p.1 x ∈ O k ∩ O l ∩ O j := e.symm ▸ hz.2
    have hzR : A.chart p.1 x ∈ R := e.symm ▸ hz.1
    have h2 := hcv k l hp hq hx hy e₁ ⟨hz'.1, hzR⟩
    have h3 := hcv l j hp hq hx hy e₁ ⟨⟨hz'.1.2, hz'.2⟩, hzR⟩
    have h4 := hcv k j hp hq hx hy e₁ ⟨⟨hz'.1.1, hz'.2⟩, hzR⟩
    have h5 := ((hv l).liftsRotation hp hq hx hy e₁ ⟨hz'.1.2, hzR⟩).1
    rw [← e']
    refine (quaternionTurn (Q.transition (chosen q.1 y).index q.1 (chosen q.1 y).coord y)).injective
      ((quaternionTurn_mul _ _ _).trans ((congrArg₂ (· * ·) h2 h3).trans (Eq.trans ?_ h4.symm)))
    rw [mul_assoc, ← mul_assoc (star _), (unit_mul_star h5).2, one_mul]
  let u (k : κ) (m : Bifold A) : ℍ[ℝ] := if m ∈ O k then c k (κ₀ m) m else 1
  have hu1 (k m) : ‖u k m‖ = 1 := by
    by_cases h1 : m ∈ O k
    · rw [show u k m = c k (κ₀ m) m from if_pos h1]
      exact hn _ _ _ ⟨h1, hκ₀ m⟩
    · rw [show u k m = 1 from if_neg h1, norm_one]
  have hu0 (k m) : u k m ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  have hu (k l) (m : Bifold A) (h1 : m ∈ O k ∩ O l) : u k m * (u l m)⁻¹ = c k l m := by
    rw [mul_inv_eq_iff_eq_mul₀ (hu0 l m), show u k m = c k (κ₀ m) m from if_pos h1.1,
      show u l m = c l (κ₀ m) m from if_pos h1.2, hm k l _ m h1 (hκ₀ m)]
  refine ⟨u, hu1, fun k l m hm => (hc k l m hm).congr_of_eventuallyEq
    (eventually_of_mem (((hO k).inter (hO l)).mem_nhds hm) (hu k l)), fun f hf0 hf => ?_⟩
  have h0 (k m) : ‖u k m * f m‖ = ‖f m‖ := by rw [norm_mul, hu1, one_mul]
  refine exists_isBundleIso_of_sections g ho hA hB hO (fun m => ⟨_, hκ₀ m⟩) hτ hv hcv hcr
    (s := fun k m => ‖u k m * f m‖⁻¹ • (u k m * f m)) (fun k m => ?_) (fun k m hm =>
      (QuaternionBundle.isSmoothAt_inv_norm_smul (hf k m hm) (mul_ne_zero (hu0 k m) (hf0 m))).2)
        fun k l (m : Bifold A) hm => ?_
  · rw [norm_smul, norm_inv, norm_norm, h0, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 m))]
  · show ‖u k m * f m‖⁻¹ • (u k m * f m) = c k l m * ‖u l m * f m‖⁻¹ • (u l m * f m)
    rw [h0, h0, ← hu k l m hm, mul_smul_comm, mul_assoc, inv_mul_cancel_left₀ (hu0 l m)]

end FurtherProofs.Orbifold.Official
