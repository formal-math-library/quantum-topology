/-
The multiplicities at the two basepoints of discs and triangles at a fractional family.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabelPointSum
import Canon.Lemmas.FloerAnalysis.SURG.WindingIdentity
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalLevels
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TwistedPassages

/-!
# The label identities of a fractional family

Let the middles of the strands of a curve of slope `N / q` be a cluster opposite the radius of the
longitude.  The segment between the basepoints then misses the family, so discs without an edge on
the cores have one multiplicity there.  A disc of the family and the cores meets a horizontal
segment over one period of the band once on each residue, so it joins two points of one strand,
does not jump across the curve and has one multiplicity at the basepoints.  A triangle from the
generator on the strand `q (a + turns) + t` over a generator of the knot through the common point
on the strand `q a + t % q` to `v` has the difference `⌊t / q⌋ - A v` of multiplicities less `N`
times its jump across each cut, and with that difference the residue of the common point is
forced.  For any first corner `q` times that difference gives its label modulo `N`.

## Main definitions

* `KnotFloer.SurgeryFormula.IsMiddleCluster`: the middles of the strands opposite the longitude.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.eq_of_family_disc`, `eq_of_translate_disc`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.triangle_sum_identity`, `triangle_identity`: the
  identity at a cut.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.triangle_label`: the label of the first corner.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.triangle_level`: on a class.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.residue_eq`: the residue of the second corner.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isMiddleCluster`: the second curve of a twisted system.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φ : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  {Hb : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
  {a : ℕ}

/-- *A middle cluster*: on `|θ| ≤ 1 / 4` the strands stand at their slots less `2 a + 1` half
turns, strictly within one period left of the longitude. -/
structure IsMiddleCluster (F : WindingFrame S (t₀ + 1)) (q a : ℕ) (ε b : ℝ) (L : ℤ → ℝ → ℝ) :
    Prop where
  width_pos : 0 < ε
  lt_left : F.s₀ - π < b
  le_right : b + ε * q ≤ F.s₀ + π
  middle : ∀ j θ, |θ| ≤ 1 / 4 → L j θ = b + slotLevel q ε j - π * (2 * a + 1)

namespace IsMiddleCluster

omit [RiemannSurface S] in
/-- The slot of a residue. -/
theorem slotLevel_residue {q : ℕ} {ε : ℝ} {r : ℤ} (h0 : 0 ≤ r) (h1 : r < q) :
    slotLevel q ε r = ε * r := by
  rw [slotLevel, Int.ediv_eq_zero_of_lt h0 h1, Int.emod_eq_of_lt h0 h1]
  simp

variable (hmid : IsMiddleCluster F q a ε b L)

include hmid

omit [RiemannSurface S] in
/-- The middle of the strand of a residue moved by whole turns. -/
theorem apply_residue (hq : 0 < q) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < q) (k : ℤ) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 4) :
    L (r + k * q) θ = b + ε * r - π * (2 * a + 1) + k * (2 * π) := by
  rw [hmid.middle _ θ hθ, slotLevel_add_mul hq, slotLevel_residue h0 h1]
  ring

omit [RiemannSurface S] in
/-- The strands are off the radius of the longitude there. -/
theorem radius_ne (hq : 0 < q) (j : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) : F.s₀ ≠ L j θ := by
  intro e
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hr0 := Int.emod_nonneg j hqz.ne'
  have hr1 := Int.emod_lt_of_pos j hqz
  rw [show j = j % q + j / q * q by linarith [Int.mul_ediv_add_emod j q],
    hmid.apply_residue hq hr0 hr1 _ hθ] at e
  have h0 : (0 : ℝ) ≤ (j % q : ℤ) := by exact_mod_cast hr0
  have h1 : ((j % q : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast hr1
  have hε := hmid.width_pos
  set k : ℤ := j / q - a
  have e' : F.s₀ = b + ε * (j % q : ℤ) - π + k * (2 * π) := by
    simp only [k]
    push_cast at e ⊢
    linarith
  have hlo : (0 : ℝ) < k := by nlinarith [hmid.lt_left, hmid.le_right, Real.pi_pos]
  have hhi : (k : ℝ) < 1 := by nlinarith [hmid.lt_left, hmid.le_right, Real.pi_pos]
  have : 0 < k := by exact_mod_cast hlo
  have : k < 1 := by exact_mod_cast hhi
  omega

end IsMiddleCluster

namespace IsFractionalSystem

variable (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)
  (hmid : IsMiddleCluster F q a ε b L)

include D

/-- The family is a curve family. -/
theorem isCurveFamily_family : CurveFamily.IsCurveFamily (fractionalFamily F γ) :=
  D.curve.isCurveFamily D.strands D.frame D.injective D.gap D.slots

omit [RiemannSurface S] in
/-- The cuts are off the cores. -/
theorem cut_notMem_core {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a₀ (a₀ + 2 * π)) (i : ℤ) :
    γ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.core := by
  intro h
  obtain ⟨l, v, hv⟩ := mem_iUnion.1 h
  have hcut : fractionalFamily F γ F.μ (Circle.exp (cutPosition x₀ q i)) = F.core l v := by
    rw [fractionalFamily_self, hv]
  obtain ⟨-, _, r, -, hcase⟩ :=
    D.curve.family_core_cases D.strands D.frame D.injective D.gap D.slots hcut
  rcases hcase with ⟨h, -⟩ | ⟨-, hu, j, hj⟩
  · exact h rfl
  rw [hj, ← D.apply_strandParam j (by norm_num : |(0 : ℝ)| ≤ 3 / 4)] at hu
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (D.curve.isSmoothEmbedding.isEmbedding.injective hu)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  simp only [cutPosition, mul_zero, sub_zero] at hk
  field_simp at hk
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x₀ - a₀ = m * (2 * π) :=
    ⟨strandWindow q N j - i + k * q, by push_cast; linarith⟩
  have hδ := D.frame.pos
  have hlo : (0 : ℝ) < m := by nlinarith [hx₀.1, Real.pi_pos]
  have hhi : (m : ℝ) < 1 := by nlinarith [hx₀.2, Real.pi_pos]
  have : 0 < m := by exact_mod_cast hlo
  have : m < 1 := by exact_mod_cast hhi
  omega

variable [Nonempty S]

include hmid

/-- **Discs of the diagram of the slope** have one value at the two basepoints. -/
theorem eq_of_family_disc {x y : SymmetricProductSpace S (t₀ + 1)}
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F γ)) x y}
    {g : S → ℤ} (hg : IsDomain (range ∘ F.lower) (range ∘ fractionalFamily F γ) ψ g) :
    g F.zPoint = g F.wPoint := by
  set P : ℝ → S := fun r => F.band F.μ (F.s₀, r)
  have hP : IsPreconnected (P '' Icc (-(1 / 4)) (1 / 4)) :=
    isPreconnected_Icc.image _ ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hseg : P '' Icc (-(1 / 4)) (1 / 4) ⊆
      offCurves (range ∘ F.lower) (range ∘ fractionalFamily F γ) := by
    rintro _ ⟨r, hr, rfl⟩ h
    have hr' := abs_le.2 hr
    exact h.elim (F.notMem_lower (hr'.trans_lt (by norm_num)))
      (D.segment_notMem hr' fun j => hmid.radius_ne D.strands.pos j hr')
  have hz : P (1 / 4) ∈ P '' Icc (-(1 / 4)) (1 / 4) :=
    mem_image_of_mem _ ⟨by norm_num, le_rfl⟩
  exact hg.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range
    D.isCurveFamily_family.isClosed_range (hseg (mem_image_of_mem _ ⟨le_rfl, by norm_num⟩))
    (hP.subset_connectedComponentIn (mem_image_of_mem _ ⟨le_rfl, by norm_num⟩) hseg hz)

omit [Nonempty S] in
/-- Across the core of the meridian at the radius of the longitude a function constant off the
three families jumps by its difference at the two basepoints. -/
theorem sub_eq_of_hasJump_core {C : Set S} (hC : IsClosed C) {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u)
    (hsub : C ⊆ circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪ circleSet F.core) {n : ℤ}
    (hn : HasJump g (F.core F.μ) F.s₀ n) : g F.zPoint - g F.wPoint = n := by
  have hfree : ∀ {r : ℝ}, |r| ≤ 1 / 4 → ∀ j, F.s₀ ≠ L j r :=
    fun hr j => hmid.radius_ne D.strands.pos j hr
  refine WindingFrame.sub_eq_of_hasJump_core_segment hC hg hn ?_
    fun r hr h0 h => D.point_notMem hr h0 (hfree hr) (hsub h)
  have hoth : F.band F.μ (F.s₀, 0) ∉ ⋃ j ∈ ({F.μ}ᶜ : Set (Fin (t₀ + 1))), range (F.core j) := by
    intro h
    obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
    obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    exact hj (F.band_disjoint j F.μ (s, 0) (F.s₀, 0) (by simp) (by simp) (hs.symm.trans hu))
  filter_upwards [((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
      (DomainBoundary.isClosed_curves D.isCurveFamily_family)
      |>.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
        F.isCurveFamily_core.isClosed_range j)).isOpen_compl.mem_nhds
      (fun h => h.elim (fun h => h.elim (F.notMem_lower (by simp))
        (D.segment_notMem (by norm_num) (hfree (by norm_num)))) hoth)] with y hy hyC
  rcases hsub hyC with (h | h) | h
  · exact absurd (Or.inl (Or.inl h)) hy
  · exact absurd (Or.inl (Or.inr h)) hy
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hne
    · exact hj
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)) hy

variable {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a₀ (a₀ + 2 * π))
  (hgap : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
  (hM : F.IsBandLifts Hb M) (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw)

omit [RiemannSurface S] [Nonempty S] in
/-- The middle points of two residues on the meridian's curve differ. -/
theorem residue_inj {r r' : ℤ} (hr : 0 ≤ r ∧ r < q) (hr' : 0 ≤ r' ∧ r' < q)
    (e : strandParam a₀ δ₀ q N (q * a + r) 0 = strandParam a₀ δ₀ q N (q * a + r') 0) : r = r' := by
  have hc : ∀ {s : ℤ}, 0 ≤ s ∧ s < q → L (q * a + s) 0 = b + ε * s - π ∧
      b + ε * s - π ∈ Ico (F.s₀ - 2 * π) F.s₀ := fun {s} hs => by
    refine ⟨?_, ?_⟩
    · rw [show (q : ℤ) * a + s = s + a * q by ring,
        hmid.apply_residue D.strands.pos hs.1 hs.2 _ (by norm_num)]
      push_cast
      ring
    · have h0 : (0 : ℝ) ≤ s := by exact_mod_cast hs.1
      have h1 : (s : ℝ) + 1 ≤ q := by exact_mod_cast hs.2
      have := hmid.width_pos
      constructor <;> nlinarith [hmid.lt_left, hmid.le_right]
  have := (D.strandParam_inj (hc hr).2 (hc hr').2 (by norm_num) (by norm_num) (hc hr).1
    (hc hr').1 e).2
  omega

omit [Nonempty S] in
include hx₀ hM hHw in
/-- The two sums at the common point on the middle of the strand of a residue. -/
theorem coreSum_sub_familySum_of_eq {x : SymmetricProductSpace S (t₀ + 1)}
    (hx : x ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)) {r : ℤ}
    (hr : 0 ≤ r ∧ r < q)
    (hu : torusParam (fractionalFamily F γ) x F.μ = strandParam a₀ δ₀ q N (q * a + r) 0) (i : ℤ) :
    F.coreSum M x - familySum F γ M Hw q N x₀ i x =
      (1 - cutTurns q N i (q * a + r) : ℤ) * (2 * π) := by
  obtain ⟨r', h0, h1, hu', h⟩ := D.coreSum_sub_familySum hx₀ hM hHw
    (fun j => hmid.middle j 0 (by norm_num)) hmid.width_pos hmid.lt_left.le hmid.le_right hx
  rw [D.residue_inj hmid hr ⟨h0, h1⟩ (hu.symm.trans hu'), h]

include hx₀ hM hHw in
/-- **Discs of the family and the cores** join points of one strand, do not jump across the cuts
and have one value at the two basepoints. -/
theorem eq_of_translate_disc {x y : SymmetricProductSpace S (t₀ + 1)}
    (hx : x ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core))
    (hy : y ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core))
    {ψ : WhitneyClass (torus (range ∘ fractionalFamily F γ)) (torus (range ∘ F.core)) x y}
    {g : S → ℤ} (hg : IsDomain (range ∘ fractionalFamily F γ) (range ∘ F.core) ψ g) :
    torusParam (fractionalFamily F γ) x F.μ = torusParam (fractionalFamily F γ) y F.μ ∧
      g F.zPoint = g F.wPoint ∧ ∀ i, HasJump g γ (cutPosition x₀ q i) 0 := by
  have hfam := D.isCurveFamily_family
  have hq := D.strands.pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ := Real.pi_pos
  obtain ⟨s, s₁, s', t', hs, hs₁, -, -, hja, hjb⟩ :=
    exists_boundary_jumps hfam F.isCurveFamily_core hg
  have hpar : ∀ {z : SymmetricProductSpace S (t₀ + 1)} {p : Fin (t₀ + 1) → ℝ},
      z ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core) →
      SymmetricProductSpace.mk (fun k => fractionalFamily F γ k (Circle.exp (p k))) = z →
      torusParam (fractionalFamily F γ) z F.μ = Circle.exp (p F.μ) ∧
        ∃ W : ℤ, (q : ℝ) * p F.μ = a₀ + W * (2 * π) := by
    intro z p hz hp
    have he : torusParam (fractionalFamily F γ) z F.μ = Circle.exp (p F.μ) :=
      congrFun ((isClosedEmbedding_mk_curves hfam).injective
        (a₁ := torusParam (fractionalFamily F γ) z) (a₂ := fun k => Circle.exp (p k))
        ((mk_torusParam hz.1).trans hp.symm)) F.μ
    refine ⟨he, ?_⟩
    obtain ⟨e', he'⟩ := mk_mem_torus_iff.1 (hp.symm ▸ hz.2)
    obtain ⟨v, hv⟩ := he' F.μ
    obtain ⟨-, _, r, -, hcase⟩ :=
      D.curve.family_core_cases D.strands D.frame D.injective D.gap D.slots hv.symm
    rcases hcase with ⟨h, -⟩ | ⟨-, hu, j, hj⟩
    · exact absurd rfl h
    rw [hj, ← D.apply_strandParam j (by norm_num : |(0 : ℝ)| ≤ 3 / 4)] at hu
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (D.curve.isSmoothEmbedding.isEmbedding.injective hu)
    refine ⟨strandWindow q N j + k * q, ?_⟩
    simp only [mul_zero, sub_zero] at hk
    field_simp at hk
    push_cast
    linarith
  obtain ⟨hsx, W, hW⟩ := hpar hx hs
  obtain ⟨hsy, W', hW'⟩ := hpar hy hs₁
  -- the horizontal segment over one period
  have hcrit : ∀ r : Fin q, L (r : ℕ) (1 / 4) = b + ε * (r : ℕ) - π * (2 * a + 1) := fun r => by
    have := hmid.apply_residue hq (r := ((r : ℕ) : ℤ)) (Int.natCast_nonneg _)
      (by exact_mod_cast r.2) 0 (θ := 1 / 4) (by norm_num)
    simpa using this
  set A : ℝ := F.s₀ - ((a : ℝ) + 1) * (2 * π) with hA
  set C : Set S := circleSet (fractionalFamily F γ) ∪ circleSet F.core
  set f : ℝ → ℤ := fun s => g (F.band F.μ (s, 1 / 4))
  have hC : IsClosed C := (DomainBoundary.isClosed_curves hfam).union
    (DomainBoundary.isClosed_curves F.isCurveFamily_core)
  have hconst : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u := fun u hu v hv =>
    hg.eq_of_mem_connectedComponentIn hfam.isClosed_range
      F.isCurveFamily_core.isClosed_range hu hv
  have hnocore : ∀ r, F.band F.μ (r, 1 / 4) ∉ circleSet F.core := fun r h => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    obtain ⟨p, -, hp⟩ := F.exists_core_eq j u
    rw [hp] at hu
    obtain rfl := F.band_disjoint j F.μ (p, 0) (r, 1 / 4) (by simp) (by norm_num) hu
    have := ((F.isBand F.μ).injective (p, 0) (r, 1 / 4) (by simp) (by norm_num) hu).1
    norm_num at this
  -- the points of the family on the segment
  have hmem : ∀ r, F.band F.μ (r, 1 / 4) ∈ circleSet (fractionalFamily F γ) →
      ∃ l, r = L l (1 / 4) := fun r h => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self] at hu
      exact (D.curve.band_mem_middle_iff D.strands D.frame D.injective (by norm_num)).1 ⟨u, hu⟩
    · obtain ⟨p, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp γ hj] at hu
      exact absurd (F.band_disjoint j F.μ _ _
        ((translateHeight_spec.2.2 p).trans_lt (by norm_num)) (by norm_num) hu) hj
  set lev : Fin q → ℝ := fun r => L (r : ℕ) (1 / 4) with hlev
  set J : Fin q → ℤ := fun r =>
    crossCount ((a₀ - δ₀ * (1 / 4) + strandWindow q N (r : ℕ) * (2 * π)) / q) (s F.μ) (s₁ F.μ)
  have hinj : Injective lev := fun r r' e => by
    simp only [hlev, hcrit] at e
    have h' : ε * ((r : ℕ) : ℝ) = ε * ((r' : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hmid.width_pos.ne' h')
  have hin : ∀ r : Fin q, lev r ∈ Ioo A (A + 2 * π) := fun r => by
    have h0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
    have h1 : ((r : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast r.2
    have := hmid.width_pos
    simp only [hlev, hcrit, hA]
    constructor <;> nlinarith [hmid.lt_left, hmid.le_right]
  have hsum : ∑ r, J r = 0 := by
    have hseg : ∀ u v, A ≤ u → u ≤ v → v ≤ A + 2 * π →
        (∀ e ∈ Finset.univ.image lev, e ∉ Icc u v) → f v = f u := by
      intro u v hu huv hv he
      set P : ℝ → S := fun r => F.band F.μ (r, 1 / 4)
      have hsub : P '' Icc u v ⊆ Cᶜ := by
        rintro _ ⟨r, hr, rfl⟩ hrC
        obtain ⟨l, rfl⟩ := hmem r (hrC.resolve_right (hnocore r))
        have hqz : (0 : ℤ) < q := by exact_mod_cast hq
        have hr0 := Int.emod_nonneg l hqz.ne'
        have hr1 := Int.emod_lt_of_pos l hqz
        set r₀ : Fin q := ⟨(l % q).toNat, by omega⟩
        have hr₀ : ((r₀ : ℕ) : ℤ) = l % q := Int.toNat_of_nonneg hr0
        have hl : L l (1 / 4) = lev r₀ + ((l / q : ℤ) : ℝ) * (2 * π) := by
          simp only [hlev]
          rw [← D.strands.add_mul, hr₀,
            show l % q + l / q * q = l by linarith [Int.mul_ediv_add_emod l q]]
        obtain ⟨h1, h2⟩ := hin r₀
        rw [hl] at hr
        have hk0 : (-1 : ℝ) < (l / q : ℤ) := by nlinarith [hr.1]
        have hk1 : ((l / q : ℤ) : ℝ) < 1 := by nlinarith [hr.2]
        have hk0' : (-1 : ℤ) < l / q := by exact_mod_cast hk0
        have hk1' : l / q < 1 := by exact_mod_cast hk1
        rw [show l / q = 0 by omega, Int.cast_zero, zero_mul, add_zero] at hr
        exact he _ (Finset.mem_image_of_mem _ (Finset.mem_univ r₀)) hr
      exact hconst _ (hsub (mem_image_of_mem _ (left_mem_Icc.2 huv))) _
        ((isPreconnected_Icc.image P
          ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)
          |>.subset_connectedComponentIn (mem_image_of_mem _ (left_mem_Icc.2 huv)) hsub
            (mem_image_of_mem _ (right_mem_Icc.2 huv)))
    classical
    set J' : ℝ → ℤ := fun e => if h : ∃ r, lev r = e then J h.choose else 0
    have hJ' : ∀ r, J' (lev r) = J r := fun r => by
      have h : ∃ r', lev r' = lev r := ⟨r, rfl⟩
      simp only [J', dif_pos h, hinj h.choose_spec]
    have key := sub_eq_sum_jumps (f := f) (J := J') (Finset.univ.image lev)
      (A := A) (B := A + 2 * π) (by linarith)
      (fun e he => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 he
        exact hin r) hseg
      (fun e he => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 he
        rw [hJ']
        have hjump : HasJump g γ
            ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * (1 / 4)) / q) (J r) := by
          rw [show J r = crossCount ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * (1 / 4)) / q)
            (s F.μ) (s₁ F.μ) by simp only [J]; ring_nf]
          have := hja F.μ ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * (1 / 4)) / q)
            fun l h => ?_
          · rwa [fractionalFamily_self] at this
          · rw [fractionalFamily_self, ← strandParam,
              D.apply_strandParam _ (by norm_num : |(1 / 4 : ℝ)| ≤ 3 / 4)] at h
            exact hnocore _ (mem_iUnion.2 ⟨l, h⟩)
        refine D.eventually_sub_eq hfam (fractionalFamily_self γ) hC hconst (by norm_num) hjump ?_
        obtain ⟨V, hV, hpV, hVc⟩ := exists_isOpen_arc hfam F.μ
          ((a₀ + strandWindow q N (r : ℕ) * (2 * π) - δ₀ * (1 / 4)) / q) (A := univ) univ_mem
        rw [fractionalFamily_self, ← strandParam,
          D.apply_strandParam _ (by norm_num : |(1 / 4 : ℝ)| ≤ 3 / 4)] at hpV
        filter_upwards [hV.mem_nhds hpV, (DomainBoundary.isClosed_curves
          F.isCurveFamily_core).isOpen_compl.mem_nhds (hnocore _)] with p hpV' hpc hp
        obtain ⟨j, u, rfl⟩ := mem_iUnion.1 (hp.resolve_right hpc)
        obtain rfl := (hVc j u hpV').1
        exact ⟨u, (congrFun (fractionalFamily_self γ) u).symm⟩)
    rw [show f (A + 2 * π) = f A from congrArg g ((F.isBand F.μ).periodic A (1 / 4)), sub_self,
      Finset.sum_image fun r _ r' _ e => hinj e] at key
    simpa only [hJ'] using key.symm
  have hWW : W = W' := by
    rw [sum_crossCount_windows hq D.strands.coprime, hW, hW', crossCount_int_mul] at hsum
    linarith
  have hss : s F.μ = s₁ F.μ := mul_left_cancel₀ hqr.ne' (by rw [hW, hW', hWW])
  have hcut : ∀ i, HasJump g γ (cutPosition x₀ q i) 0 := fun i => by
    have := hja F.μ (cutPosition x₀ q i) fun l h => by
      rw [fractionalFamily_self] at h
      exact D.cut_notMem_core hx₀ i (mem_iUnion.2 ⟨l, h⟩)
    rwa [fractionalFamily_self, ← hss, crossCount_self] at this
  refine ⟨by rw [hsx, hsy, hss], ?_, hcut⟩
  obtain ⟨r, hr0, hr1, hru, hrx⟩ := D.coreSum_sub_familySum hx₀ hM hHw
    (fun j => hmid.middle j 0 (by norm_num)) hmid.width_pos hmid.lt_left.le hmid.le_right hx
  have hry := D.coreSum_sub_familySum_of_eq hmid hx₀ hM hHw hy ⟨hr0, hr1⟩
    (show torusParam (fractionalFamily F γ) y F.μ = _ by rw [hsy, ← hss, ← hsx, hru]) 0
  have hoff : ∀ l, F.core F.μ (Circle.exp F.s₀) ∉ range (fractionalFamily F γ l) := fun l h => by
    rw [F.core_exp] at h
    exact D.segment_notMem (by norm_num) (fun j => hmid.radius_ne hq j (by norm_num))
      (mem_iUnion.2 ⟨l, h⟩)
  have hj := hjb F.μ F.s₀ hoff
  have hzw := D.sub_eq_of_hasJump_core hmid hC hconst
    (union_subset (subset_union_right.trans subset_union_left) subset_union_right) hj
  have key := disc_label_identity hfam F.isCurveFamily_core hg F.map
    (Ha := familyLifts F M Hw) (Hb := fun j s => M j (s, 0))
    (isCircleLift_familyLifts hM hHw.isLift) hM.isLift
    (na := familyDegree F N) (nb := F.coreDegree) (familyLifts_add_two_pi hM hHw.degree)
    (fun j s => hM.add_two_pi j s 0)
    (fun _ => cutPosition x₀ q 0) (fun _ => F.s₀) 0
    (fun _ => crossCount F.s₀ (s' F.μ) (t' F.μ))
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · rw [fractionalFamily_self]
        exact fun h => D.cut_notMem_core hx₀ 0 (mem_iUnion.2 ⟨l, h⟩)
      · exact absurd (if_neg hne) hj')
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hoff l
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · rw [fractionalFamily_self]
        exact hcut 0
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (if_neg hne) hj')
  change familySum F γ M Hw q N x₀ 0 y - familySum F γ M Hw q N x₀ 0 x +
    (F.coreSum M x - F.coreSum M y) + _ = 0 at key
  have h1 := hrx 0
  simp only [WindingFrame.coreDegree, Pi.zero_apply, mul_zero, ite_mul, one_mul, zero_mul,
    Int.cast_zero, zero_add, Int.cast_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  have hR : ((crossCount F.s₀ (s' F.μ) (t' F.μ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have := Int.cast_injective hR
  omega

include hx₀ hM hHw in
/-- **The triangle identity at a cut, with the sum.**  A triangle through the common point on the
strand `q a + r` to `v` has, for some jump `J` across the curve at the cut, the difference of its
multiplicities plus the level of `v` less the cut turns of that strand and plus `N J` equal to
minus the sum at its first corner in turns. -/
theorem triangle_sum_identity {x y v : SymmetricProductSpace S (t₀ + 1)}
    (hy : y ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)) {r : ℤ}
    (hr : 0 ≤ r ∧ r < q)
    (hu : torusParam (fractionalFamily F γ) y F.μ = strandParam a₀ δ₀ q N (q * a + r) 0)
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F γ))
      (torus (range ∘ F.core)) x y v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (fractionalFamily F γ) F.core ψ g)
    {i : ℤ} (hoff : γ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower) :
    ∃ J : ℤ, HasJump g γ (cutPosition x₀ q i) J ∧
      (g F.zPoint - g F.wPoint + F.coreGrading Hb v - cutTurns q N i (q * a + r) + N * J : ℤ) *
        (2 * π) + familySum F γ M Hw q N x₀ i x = 0 := by
  induction ψ using Quot.ind with
  | mk u =>
  obtain ⟨u, hu'⟩ := u
  have hwind := hg.hasWindingAt
  have hl := F.isCurveFamily_lower
  have hγ := D.isCurveFamily_family
  have hβ := F.isCurveFamily_core
  obtain ⟨f, hf, hfd⟩ := HS.exists_isTriangleDomain hl hγ hβ hu'
  have hfg : ∀ w, w ∉ circleSet F.lower → w ∉ circleSet (fractionalFamily F γ) →
      w ∉ circleSet F.core → g w = f w := fun w h1 h2 h3 =>
    (hwind w (fun i h => h1 (mem_iUnion.2 ⟨i, h⟩)) (fun i h => h2 (mem_iUnion.2 ⟨i, h⟩))
      (fun i h => h3 (mem_iUnion.2 ⟨i, h⟩))).unique
      (hf w h1 h2 h3)
  have hmid' : ∀ s : ℝ, |s| ≤ 1 / 4 → s ≠ 0 →
      g (F.band F.μ (F.s₀, s)) = f (F.band F.μ (F.s₀, s)) := fun s hs h0 => by
    have := D.point_notMem hs h0 fun j => hmid.radius_ne D.strands.pos j hs
    exact hfg _ (fun h => this (Or.inl (Or.inl h))) (fun h => this (Or.inl (Or.inr h)))
      (fun h => this (Or.inr h))
  obtain ⟨V, hV⟩ := exists_isBoundaryLift hγ fun s hs => HS.mem_torus_second hu' hs
  set J := crossCount (cutPosition x₀ q i) (V F.μ π) (V F.μ (3 * π / 2))
  have hoffc := D.cut_notMem_core hx₀ i
  have hjump : ∀ {χ : S → ℤ}, (∀ w, (∀ i, w ∉ range (F.lower i)) →
      (∀ i, w ∉ range (fractionalFamily F γ i)) → (∀ i, w ∉ range (F.core i)) →
        HasWindingAt w u (χ w)) → HasJump χ (fractionalFamily F γ F.μ) (cutPosition x₀ q i) J :=
    fun hχ => HS.hasJump_second hl hγ hβ hu' hV hχ
      (fun l h => hoff (mem_iUnion.2 ⟨l, by rwa [fractionalFamily_self] at h⟩))
      fun l h => hoffc (mem_iUnion.2 ⟨l, by rwa [fractionalFamily_self] at h⟩)
  refine ⟨J, fractionalFamily_self (F := F) γ ▸ hjump hwind, ?_⟩
  have hcore : F.core F.μ (Circle.exp F.s₀) ∉
      circleSet F.lower ∪ circleSet (fractionalFamily F γ) := by
    rw [F.core_exp]
    exact fun h => h.elim (F.notMem_lower (by simp))
      (D.segment_notMem (by norm_num) fun j => hmid.radius_ne D.strands.pos j (by norm_num))
  obtain ⟨p, p', -, -, hp⟩ := hfd.third
  have hj := hp F.μ F.s₀ hcore
  have hset : (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F γ))) \ circleSet F.core =
      (circleSet F.lower ∪ circleSet (fractionalFamily F γ) ∪ circleSet F.core)ᶜ := by
    rw [sdiff_sdiff, compl_eq_univ_sdiff]
  have hzw := D.sub_eq_of_hasJump_core hmid
    (((DomainBoundary.isClosed_curves hl).union (DomainBoundary.isClosed_curves hγ)).union
      (DomainBoundary.isClosed_curves hβ))
    (fun w hw w' hw' => hfd.const w (hset ▸ hw) w' (hset ▸ hw')) subset_rfl hj
  have key := triangle_label_identity hl hγ hβ hu' hf F.map_lower
    (isCircleLift_familyLifts hM hHw.isLift) hM.isLift
    (familyLifts_add_two_pi hM hHw.degree) (fun j s => hM.add_two_pi j s 0)
    (fun _ => cutPosition x₀ q i) (fun _ => F.s₀) (fun _ => J)
    (fun _ => crossCount F.s₀ (p F.μ) (p' F.μ))
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · rw [fractionalFamily_self]
        exact ⟨fun h => hoff (mem_iUnion.2 ⟨l, h⟩), fun h => hoffc (mem_iUnion.2 ⟨l, h⟩)⟩
      · exact absurd (if_neg hne) hj')
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact ⟨fun h => hcore (Or.inl (mem_iUnion.2 ⟨l, h⟩)),
          fun h => hcore (Or.inr (mem_iUnion.2 ⟨l, h⟩))⟩
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hjump (fun w h1 h2 h3 => hf w (by simpa [circleSet] using h1)
          (by simpa [circleSet] using h2) (by simpa [circleSet] using h3))
      · exact absurd (if_neg hne) hj')
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (if_neg hne) hj')
  change F.coreSum M y - F.coreSum M v +
    (familySum F γ M Hw q N x₀ i x - familySum F γ M Hw q N x₀ i y) + _ = 0 at key
  have hθd := D.coreSum_sub_familySum_of_eq hmid hx₀ hM hHw hy hr hu i
  rw [WindingFrame.coreSum_eq hM hv] at key
  simp only [WindingFrame.coreDegree, familyDegree, ite_mul, one_mul, zero_mul, Int.cast_ite,
    Int.cast_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    add_mul] at key
  rw [WindingFrame.zPoint, WindingFrame.wPoint, hmid' (1 / 4) (by norm_num) (by norm_num),
    hmid' (-(1 / 4)) (by norm_num) (by norm_num),
    show f (F.band F.μ (F.s₀, 1 / 4)) - f (F.band F.μ (F.s₀, -(1 / 4))) = _ from hzw]
  push_cast at key hθd ⊢
  linarith

include hgap hM hHw in
/-- **The triangle identity at a cut.**  A triangle from the point of the strand `j` over `ρ`
through the common point on the strand `q a + r` to `v` has, for some jump `J` across the curve at
the cut, the difference of its multiplicities plus the level of `v`, the turns of `ρ` and the
change of the cut turns equal to `-N J`. -/
theorem triangle_identity {ρ : Fin (t₀ + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4)
    (he : L j θ = coreLevel F.s₀ (ρ F.μ)) {x y v : SymmetricProductSpace S (t₀ + 1)}
    (hx : x = SymmetricProductSpace.mk fun k => fractionalFamily F γ k
      (update ρ F.μ (strandParam a₀ δ₀ q N j θ) k))
    (hy : y ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)) {r : ℤ}
    (hr : 0 ≤ r ∧ r < q)
    (hu : torusParam (fractionalFamily F γ) y F.μ = strandParam a₀ δ₀ q N (q * a + r) 0)
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F γ))
      (torus (range ∘ F.core)) x y v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (fractionalFamily F γ) F.core ψ g)
    {i : ℤ} (hoff : γ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower) :
    ∃ J : ℤ, HasJump g γ (cutPosition x₀ q i) J ∧
      g F.zPoint - g F.wPoint + F.coreGrading Hb v + baseTurns F.s₀ F.μ Hb ρ +
        cutTurns q N i j - cutTurns q N i (q * a + r) + N * J = 0 := by
  obtain ⟨J, hJ, h⟩ := D.triangle_sum_identity hmid
    (by simpa using D.mem_period hgap (θ := 0) (by norm_num)) hM hHw hy hr hu hv hg hoff
  rw [hx, D.familySum_eq hgap hM hHw hρ hθ he, ← add_mul, ← Int.cast_add, mul_eq_zero,
    Int.cast_eq_zero] at h
  exact ⟨J, hJ, by linarith [h.resolve_right Real.two_pi_pos.ne']⟩

include hgap hM hHw in
/-- **The label of the first corner.**  Times `q` it cancels, modulo every divisor of `N`, the
difference of the multiplicities moved by the level of `v` and `a`, plus the residue of the second
corner. -/
theorem triangle_label {x y v : SymmetricProductSpace S (t₀ + 1)}
    (hxm : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F γ))
    (hy : y ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)) {r : ℤ}
    (hr : 0 ≤ r ∧ r < q)
    (hu : torusParam (fractionalFamily F γ) y F.μ = strandParam a₀ δ₀ q N (q * a + r) 0)
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F γ))
      (torus (range ∘ F.core)) x y v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (fractionalFamily F γ) F.core ψ g)
    (hoff : γ (Circle.exp (cutPosition x₀ q 0)) ∉ circleSet F.lower) {N' : ℕ}
    (hN : (N : ZMod N') = 0) :
    ((q * (g F.zPoint - g F.wPoint + F.coreGrading Hb v + a) + r : ℤ) : ZMod N') +
      q * surgeryLabel N' (fractionalFamily F γ) (familyLifts F M Hw) x = 0 := by
  obtain ⟨J, -, h⟩ := D.triangle_sum_identity hmid
    (by simpa using D.mem_period hgap (θ := 0) (by norm_num)) hM hHw hy hr hu hv hg hoff
  obtain ⟨k, hk, hk'⟩ := exists_pointSum_eq_surgeryLabel (a := F.lower) D.isCurveFamily_family
    F.map_lower (isCircleLift_familyLifts hM hHw.isLift) (familyLifts_add_two_pi hM hHw.degree)
    (N := N') (fun l => by rw [familyDegree]; split_ifs <;> simp [hN])
    (fun _ => cutPosition x₀ q 0) hxm
  rw [familySum, hk, ← add_mul, ← Int.cast_add, mul_eq_zero, Int.cast_eq_zero] at h
  have h0 := h.resolve_right Real.two_pi_pos.ne'
  have hs := strandWindow_spec D.strands.coprime (q * (a : ℤ) + r)
  simp only [cutTurns] at h0
  set w := strandWindow q N (q * (a : ℤ) + r)
  set τ := strandTurns q N (q * (a : ℤ) + r)
  have e : ((q * (g F.zPoint - g F.wPoint + F.coreGrading Hb v + a) + r + q * k : ℤ) : ZMod N') =
      ((N * (w - q * J - q * ((w - 0 - 1) / q)) : ℤ) : ZMod N') := by
    congr 1
    linear_combination (q : ℤ) * h0 - hs
  rw [hk']
  push_cast at e ⊢
  rw [hN, zero_mul] at e
  linear_combination e

include hgap hM hHw in
/-- **On a class**: a triangle from the generator of `t` over `ρ` through the common point of the
residue of `t` has at every cut the jump `J` with difference `⌊t / q⌋ - A v - N J`. -/
theorem triangle_level {ρ : Fin (t₀ + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) {t : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4)
    (he : L (classStrand q a t (baseTurns F.s₀ F.μ Hb ρ)) θ = coreLevel F.s₀ (ρ F.μ))
    {x y v : SymmetricProductSpace S (t₀ + 1)}
    (hx : x = SymmetricProductSpace.mk fun k => fractionalFamily F γ k
      (update ρ F.μ (strandParam a₀ δ₀ q N (classStrand q a t (baseTurns F.s₀ F.μ Hb ρ)) θ) k))
    (hy : y ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core))
    (hu : torusParam (fractionalFamily F γ) y F.μ = strandParam a₀ δ₀ q N (q * a + t % q) 0)
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F γ))
      (torus (range ∘ F.core)) x y v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (fractionalFamily F γ) F.core ψ g)
    {i : ℤ} (hoff : γ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower) :
    ∃ J : ℤ, HasJump g γ (cutPosition x₀ q i) J ∧
      g F.zPoint - g F.wPoint = t / q - F.coreGrading Hb v - N * J := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast D.strands.pos
  obtain ⟨J, hJ, h⟩ := D.triangle_identity hmid hgap hM hHw hρ hθ he hx hy
    ⟨Int.emod_nonneg _ hqz.ne', Int.emod_lt_of_pos _ hqz⟩ hu hv hg hoff
  rw [show classStrand q a t (baseTurns F.s₀ F.μ Hb ρ) =
      q * a + t % q + (baseTurns F.s₀ F.μ Hb ρ + t / q) * q by
    rw [classStrand]; linear_combination -(Int.mul_ediv_add_emod t q),
    cutTurns_add_mul D.strands.pos D.strands.coprime] at h
  exact ⟨J, hJ, by linarith⟩

include hgap hM hHw in
/-- **With the selected difference the residue of the second corner is that of the class.** -/
theorem residue_eq (hqN : (q : ℤ) ≤ N) {ρ : Fin (t₀ + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) {t : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4)
    (he : L (classStrand q a t (baseTurns F.s₀ F.μ Hb ρ)) θ = coreLevel F.s₀ (ρ F.μ))
    {x y v : SymmetricProductSpace S (t₀ + 1)}
    (hx : x = SymmetricProductSpace.mk fun k => fractionalFamily F γ k
      (update ρ F.μ (strandParam a₀ δ₀ q N (classStrand q a t (baseTurns F.s₀ F.μ Hb ρ)) θ) k))
    (hy : y ∈ torus (range ∘ fractionalFamily F γ) ∩ torus (range ∘ F.core)) {r : ℤ}
    (hr : 0 ≤ r ∧ r < q)
    (hu : torusParam (fractionalFamily F γ) y F.μ = strandParam a₀ δ₀ q N (q * a + r) 0)
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F γ))
      (torus (range ∘ F.core)) x y v}
    {g : S → ℤ} (hg : HS.IsTriangleMultiplicities F.lower (fractionalFamily F γ) F.core ψ g)
    (hoff : ∀ i : ℤ, γ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower)
    (hsel : g F.zPoint - g F.wPoint = t / q - F.coreGrading Hb v) : r = t % q := by
  have hq := D.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  choose J _ hJ using fun i : ℕ => D.triangle_identity hmid hgap hM hHw hρ hθ he hx hy hr hu hv hg
    (hoff i)
  have hsum := Finset.sum_eq_zero fun (i : ℕ) (_ : i ∈ Finset.range q) => hJ i
  simp only [hsel, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_cutTurns hq D.strands.coprime,
    classStrand] at hsum
  have hdvd : N ∣ t % q - r := ⟨∑ i ∈ Finset.range q, J i, by
    have := Int.mul_ediv_add_emod t q
    linear_combination this - hsum⟩
  have h0 := Int.emod_nonneg t hqz.ne'
  have h1 := Int.emod_lt_of_pos t hqz
  have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  omega

end IsFractionalSystem

omit [RiemannSurface S] in
/-- The second curve of a twisted system has a middle cluster. -/
theorem IsTwistedSystem.isMiddleCluster {φT : Fin t₀ → E3 → Y} {n : ℤ} {m : ℕ} {c ψ : ℝ}
    {δ : Circle → S} (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η ψ γ δ) :
    IsMiddleCluster F q a ε (b + c) (twistLevel q n m a ε (b + c)) where
  width_pos := D.width_pos
  lt_left := by linarith [D.radius_lt, Real.pi_pos]
  le_right := by linarith [D.lt_half, D.neg]
  middle _ _ hθ := twistLevel_middle (abs_le.1 hθ)

end KnotFloer.SurgeryFormula

end
