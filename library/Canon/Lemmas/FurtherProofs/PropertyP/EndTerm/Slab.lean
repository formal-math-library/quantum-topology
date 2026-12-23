/-
Perturbations which are terms of the slices in a slab.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LayerField
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Iterate

/-!
# Slice terms in a slab

Let a part of a framed four-manifold be the product of an interval of times with a closed
three-manifold.  The gradients of the functions of the holonomy round the loops of a layer in the
slices, multiplied by a function of the time with compact support, are a perturbation on the
four-manifold.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.IsSlabTerm P T S τ R j ρ`: the perturbation `P` is the
  slice term `T` multiplied by the function `ρ` of the time.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_slabTerm`,
  `FurtherProofs.PropertyP.IsProductEnd.exists_slabTerm`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rows of the rotation of the self-dual parts are orthonormal. -/
theorem sum_selfDualTurn_mul {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i l : Fin 3) :
    ∑ k, selfDualTurn R i k * selfDualTurn R l k = if i = l then 1 else 0 := by
  have h1 : ∑ k, selfDualTurn R i k * selfDualTurn R l k =
      (∑ k, R 0 k * R 0 k) * (∑ k, R i.succ k * R l.succ k) -
        (∑ k, R 0 k * R i.succ k) * ∑ k, R 0 k * R l.succ k := by
    have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    have e4 : (1 : Fin 3) + 1 = 2 := rfl
    have e5 : (2 : Fin 3) + 1 = 0 := rfl
    have e6 : (1 : Fin 3) + 2 = 0 := rfl
    have e7 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [selfDualTurn, Matrix.of_apply, minor, Fin.sum_univ_three, Fin.sum_univ_four,
      zero_add, e1, e2, e3, e4, e5, e6, e7]
    ring
  rw [h1, sum_row_mul_row hR, sum_row_mul_row hR, sum_row_mul_row hR]
  simp [(Fin.succ_ne_zero i).symm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {S : Set ℝ} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- A function with compact support on the product, carried to the manifold. -/
theorem IsProductPart.exists_extension [T2Space M] (h : IsProductPart G f e S τ R j)
    {v : ℝ × N → ℝ} (hv : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ v) (hvc : HasCompactSupport v)
    (hvS : ∀ p ∈ tsupport v, p.1 ∈ S) : ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ j '' tsupport v ∧ (∀ t ∈ S, ∀ y, w (j (t, y)) = v (t, y)) ∧
      ∀ x, τ x ∉ S → w x = 0 := by
  classical
  have hsub : tsupport v ⊆ j.source := fun p hp => h.mem_source (hvS p hp)
  have hK : IsCompact (j '' tsupport v) := hvc.image_of_continuousOn (j.continuousOn.mono hsub)
  have h0 : ∀ x ∉ j '' tsupport v, j.target.indicator (v ∘ j.symm) x = 0 := fun x hx => by
    by_cases hxt : x ∈ j.target
    · rw [indicator_of_mem hxt]
      exact image_eq_zero_of_notMem_tsupport (f := v) fun h => hx ⟨_, h, j.right_inv hxt⟩
    · exact indicator_of_notMem hxt _
  refine ⟨j.target.indicator (v ∘ j.symm), fun x => ?_, HasCompactSupport.intro hK h0,
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) hK.isClosed, fun t ht y => ?_,
    fun x hx => indicator_of_notMem (fun h1 => hx (h.target_eq.subset h1)) _⟩
  · by_cases hx : x ∈ j.target
    · refine (hv.contMDiffAt.comp x (h.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds hx] with z hz using indicator_of_mem hz _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun ⟨p, hp, hpx⟩ =>
        hx (hpx ▸ j.map_source (hsub hp))] with z hz using h0 z hz
  · have h1 : (t, y) ∈ j.source := h.mem_source ht
    rw [indicator_of_mem (j.map_source h1), Function.comp_apply, j.left_inv h1]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]

/-- On the part of the manifold which is a product with the set `S` of times, the perturbation `P`
is the term `T` of the connections on the slices, multiplied by the function `ρ` of the time; it
vanishes elsewhere. -/
structure Perturbation.IsSlabTerm {hf : IsLocalFrameOn J E' ∞ f univ}
    (P : Perturbation (I := I) e q) (T : SliceTerm hf q) (S : Set ℝ) (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (ρ : ℝ → ℝ) : Prop where
  hasCompactDomain : P.HasCompactDomain
  isLocalOver : P.IsLocalOver τ
  majorant_eq_zero (f : M → ENNReal) {x : M} : τ x ∉ S → P.majorant.toFun f x = 0
  support_subset : P.support ⊆ {x | τ x ∈ S ∧ τ x ∈ tsupport ρ}
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (i : Fin 3) (y : N) : IsConnection I q A → t ∈ S →
    ∑ k, selfDualTurn (R y) i k • P.toFun A k (j (t, y)) =
      ρ t • T.toFun (fun i y => productForm R j A i.succ (t, y)) i y
  deriv_eq {A a : Fin 4 → M → ℍ[ℝ]} {t : ℝ} (i : Fin 3) (y : N) : IsConnection I q A →
    IsConnection I q a → t ∈ S → ∑ k, selfDualTurn (R y) i k • P.deriv A a k (j (t, y)) =
      ρ t • T.deriv (fun i y => productForm R j A i.succ (t, y))
        (fun i y => productForm R j a i.succ (t, y)) i y

namespace Perturbation.IsSlabTerm

variable {hf : IsLocalFrameOn J E' ∞ f univ} {P Q : Perturbation (I := I) e q}
  {T T' : SliceTerm hf q} {ρ : ℝ → ℝ}

theorem zero (hT : ∀ A, T.toFun A = 0) (hT' : ∀ A a, T.deriv A a = 0) :
    (0 : Perturbation (I := I) e q).IsSlabTerm T S τ R j ρ where
  hasCompactDomain := hasCompactDomain_zero
  isLocalOver := isLocalOver_zero
  majorant_eq_zero _ _ _ := rfl
  support_subset := empty_subset _
  toFun_eq i y _ _ := by simp [hT]
  deriv_eq i y _ _ _ := by simp [hT']

theorem smul (hP : P.IsSlabTerm T S τ R j ρ) (c : ℝ) : (c • P).IsSlabTerm (c • T) S τ R j ρ where
  hasCompactDomain := hP.hasCompactDomain.smul c
  isLocalOver := hP.isLocalOver.smul c
  majorant_eq_zero f _ hx := mul_eq_zero_of_right _ (hP.majorant_eq_zero f hx)
  support_subset := hP.support_subset
  toFun_eq i y hA ht := by
    simp only [smul_toFun, SliceTerm.smul_toFun, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum,
      hP.toFun_eq i y hA ht]
  deriv_eq i y hA ha ht := by
    simp only [smul_deriv, SliceTerm.smul_deriv, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum,
      hP.deriv_eq i y hA ha ht]

theorem add [CompactSpace N] (hP : P.IsSlabTerm T S τ R j ρ) (hQ : Q.IsSlabTerm T' S τ R j ρ) :
    (P + Q).IsSlabTerm (T + T') S τ R j ρ where
  hasCompactDomain := hP.hasCompactDomain.add hQ.hasCompactDomain
  isLocalOver := hP.isLocalOver.add hQ.isLocalOver
  majorant_eq_zero f _ hx :=
    (congrArg₂ (· + ·) (hP.majorant_eq_zero f hx) (hQ.majorant_eq_zero f hx)).trans (add_zero 0)
  support_subset := union_subset hP.support_subset hQ.support_subset
  toFun_eq i y hA ht := by
    simp only [add_toFun, SliceTerm.add_toFun, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      hP.toFun_eq i y hA ht, hQ.toFun_eq i y hA ht]
  deriv_eq i y hA ha ht := by
    simp only [add_deriv, SliceTerm.add_deriv, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      hP.deriv_eq i y hA ha ht, hQ.deriv_eq i y hA ha ht]

end Perturbation.IsSlabTerm

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space N] [CompactSpace N]
  [BoundarylessManifold J N] [Fintype G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F → N} {D K : Set F} {b : Fin 3 → F}
  {k : Fin 3} {r : ℝ} {hf : IsLocalFrameOn J E' ∞ f univ} {χ : ℝ → ℝ}

/-- The term of one layer of loops in a slab. -/
theorem IsProductPart.exists_layerTerm (h : IsProductPart G f e S τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hc : IsLoopCoordinates q f c D b k r) (L : LoopLayer hf q) (hL0 : L.speed ≠ 0)
    (hLr : L.region = IsLoopCoordinates.region G c D) (hLd : L.direction = k)
    (hLf : ∀ (g : G), ∀ x ∈ D, ∀ s, L.flow s (g • c x) = g • c (x + (L.speed * s) • b k))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχS : tsupport χ ⊆ S) :
    ∃ P : Perturbation (I := I) e q, P.IsSlabTerm (L.sliceTerm ht') S τ R j χ ∧
      P.support ⊆ j '' (S ×ˢ L.region) := by
  have H := h.isHolonomyField he ht ht' hc L hL0 hLr hLd hLf
  -- the weights on the product
  set v : Fin 3 → ℝ × N → ℝ := fun i p =>
    selfDualTurn (R p.2) L.direction i * (χ p.1 * L.weight p.2) with hv
  have hvs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ (v i) := fun i => by
    have h1 : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ fun p : ℝ × N => R p.2 a b := fun a b =>
      (h.contMDiff_turn a b).comp contMDiff_snd
    have h2 : ∀ a b m l, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ fun p : ℝ × N =>
        minor (R p.2 a) (R p.2 b) m l := fun a b m l =>
      ((h1 a m).mul (h1 b l)).sub ((h1 a l).mul (h1 b m))
    exact ((h2 _ _ _ _).add (h2 _ _ _ _)).mul
      ((hχ.contMDiff.comp contMDiff_fst).mul (L.contMDiff_weight.comp contMDiff_snd))
  have hvt : ∀ i, tsupport (v i) ⊆ tsupport χ ×ˢ tsupport L.weight := fun i => by
    refine closure_minimal (fun p hp => ⟨subset_tsupport _ fun h0 => hp ?_,
      subset_tsupport _ fun h0 => hp ?_⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    · simp only [hv, h0, zero_mul, mul_zero]
    · simp only [hv, h0, mul_zero]
  have hvc : ∀ i, HasCompactSupport (v i) := fun i =>
    (hχc.isCompact.prod (isClosed_tsupport L.weight).isCompact).of_isClosed_subset
      (isClosed_tsupport _) (hvt i)
  choose W hW hWc hWt hWv hW0 using fun i => h.exists_extension (hvs i) (hvc i) fun p hp =>
    hχS (hvt i hp).1
  have hj : ∀ t ∈ S, ∀ y, τ (j (t, y)) = t ∧ j.symm (j (t, y)) = (t, y) := fun t hs y =>
    ⟨h.height (t, y) hs, j.left_inv (h.mem_source (p := (t, y)) hs)⟩
  have hWp : ∀ i, ∀ x ∈ tsupport (W i), ∃ t ∈ tsupport χ, ∃ y ∈ L.region, j (t, y) = x :=
    fun i x hx => by
      obtain ⟨p, hp, hpx⟩ := hWt i hx
      exact ⟨p.1, (hvt i hp).1, p.2, L.tsupport_weight_subset (hvt i hp).2, hpx⟩
  have hWU : ∀ i, tsupport (W i) ⊆ {x | τ x ∈ S ∧ (j.symm x).2 ∈ L.region} := fun i x hx => by
    obtain ⟨t, hts, y, hy, rfl⟩ := hWp i x hx
    rw [mem_ofPred_eq, (hj t (hχS hts) y).1, (hj t (hχS hts) y).2]
    exact ⟨hχS hts, hy⟩
  have hWg0 : ∀ i (g : G), ∀ t ∈ S, ∀ y, W i (g • j (t, y)) = W i (j (t, y)) :=
    fun i g t hts y => by
      rw [← h.smul g t y hts, hWv i t hts, hWv i t hts]
      simp only [hv, h.turn_smul he ht ht' g hts, L.weight_smul]
  have hWg : ∀ i (g : G) x, W i (g • x) = W i x := fun i g x => by
    by_cases hx : x ∈ j.target
    · obtain ⟨p, hp, rfl⟩ := j.image_source_eq_target.superset hx
      rw [h.source_eq] at hp
      exact hWg0 i g p.1 hp.1 p.2
    · by_cases hgx : g • x ∈ j.target
      · obtain ⟨p, hp, hpx⟩ := j.image_source_eq_target.superset hgx
        rw [h.source_eq] at hp
        have h1 := hWg0 i g⁻¹ p.1 hp.1 p.2
        rwa [Prod.mk.eta, hpx, inv_smul_smul, eq_comm] at h1
      · rw [hW0 i x fun h1 => hx (h.target_eq.superset h1),
          hW0 i _ fun h1 => hgx (h.target_eq.superset h1)]
  obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := H.exists_perturbation ht he hW hWc hWU hWg
  have hsum : ∀ t ∈ S, ∀ i y (z : ℍ[ℝ]), ∑ l, selfDualTurn (R y) i l • W l (j (t, y)) • z =
      χ t • if i = L.direction then L.weight y • z else 0 := fun t hts i y z => by
    have h6 : ∀ l, selfDualTurn (R y) i l • W l (j (t, y)) • z =
        (selfDualTurn (R y) i l * selfDualTurn (R y) L.direction l) • χ t • L.weight y • z :=
      fun l => by
        rw [hWv l t hts y]
        simp only [hv, smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl fun l _ => h6 l, ← Finset.sum_smul,
      sum_selfDualTurn_mul (h.turn_mem y)]
    split_ifs <;> simp
  refine ⟨P, ⟨h4, h5, fun f {x} hx => h6 f x fun hU => hx hU.1, ?_, fun {A t} i y hA hts => ?_,
    fun {A a t} i y hA ha hts => ?_⟩, ?_⟩
  · rw [h3]
    rintro x ⟨i, hi⟩
    obtain ⟨t, hts, y, -, rfl⟩ := hWp i x (subset_tsupport _ hi)
    rw [mem_ofPred_eq, (hj t (hχS hts) y).1]
    exact ⟨hχS hts, hts⟩
  · simp only [h1 A _ _ hA, hj t hts, hsum t hts]
    rfl
  · simp only [h2 A a _ _ hA ha, hj t hts, hsum t hts]
    rfl
  · rw [h3]
    rintro x ⟨i, hi⟩
    obtain ⟨t, hts, y, hy, rfl⟩ := hWp i x (subset_tsupport _ hi)
    exact mem_image_of_mem j ⟨hχS hts, hy⟩

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [BoundarylessManifold J N] [Fintype G] in
/-- The term of loops of speed zero vanishes. -/
private theorem LoopLayer.term_eq_zero (L : LoopLayer hf q) (h0 : L.speed = 0)
    (A a : Fin 3 → N → ℍ[ℝ]) : L.term A = 0 ∧ L.termDeriv A a = 0 := by
  have h1 : ∀ (A : Fin 3 → N → ℍ[ℝ]) x, L.along A x = 0 := fun A x =>
    funext fun s => by simp [along, h0]
  have h2 : transport 0 1 = 1 := by
    simpa using (IsImaginaryPath.zero.eq_transport_mul (u := fun _ => 1)
      (fun s => by simpa using hasDerivAt_const s (1 : ℍ[ℝ])) 1).symm
  have h3 : transportDeriv 0 0 = 0 := by simpa using transportDeriv_smul 0 0 0
  constructor <;> funext i x
  · simp [term, holonomy, h1, h2]
  · simp [termDeriv, holonomyDeriv, h1, h3]

variable {W : F → ℝ}

/-- **The terms of a layer of loops in a slab** are perturbations. -/
theorem IsProductPart.exists_slabTerm (h : IsProductPart G f e S τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hc : IsLoopCoordinates q f c D b k r) (hW : IsLoopWeight G c D (b k) K W)
    (a : ℕ →₀ ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχS : tsupport χ ⊆ S) :
    ∃ P : Perturbation (I := I) e q,
      P.IsSlabTerm ((hc.loopLayer hf ht' hW).oddTerm ht' a) S τ R j χ ∧
        P.support ⊆ j '' (S ×ˢ IsLoopCoordinates.region G c D) := by
  set L := hc.loopLayer hf ht' hW
  have h1 : ∀ n : ℕ, ∃ P : Perturbation (I := I) e q,
      P.IsSlabTerm ((L.iterate ht' n).sliceTerm ht') S τ R j χ ∧
        P.support ⊆ j '' (S ×ˢ IsLoopCoordinates.region G c D) := fun n => by
    by_cases h0 : (L.iterate ht' n).speed = 0
    · exact ⟨0, .zero (fun A => (LoopLayer.term_eq_zero _ h0 A A).1)
        fun A a => (LoopLayer.term_eq_zero _ h0 A a).2, empty_subset _⟩
    · refine h.exists_layerTerm he ht ht' hc (L.iterate ht' n) h0 rfl rfl (fun g x hx s => ?_) hχ
        hχc hχS
      refine (hc.loopLayer_flow hf ht' hW g hx (n * s)).trans ?_
      rw [mul_left_comm, ← mul_assoc]
      rfl
  have h2 : ∀ l : List ℕ, ∃ P : Perturbation (I := I) e q, P.IsSlabTerm
      (l.map fun n => a n • (L.iterate ht' n).sliceTerm ht').sum S τ R j χ ∧
        P.support ⊆ j '' (S ×ˢ IsLoopCoordinates.region G c D) := fun l => by
    induction l with
    | nil => exact ⟨0, .zero (fun _ => rfl) fun _ _ => rfl, empty_subset _⟩
    | cons n l ih =>
      obtain ⟨P, hP, hPs⟩ := ih
      obtain ⟨Q, hQ, hQs⟩ := h1 n
      exact ⟨_, (hQ.smul (a n)).add hP, union_subset hQs hPs⟩
  exact h2 _

/-- **The terms of a layer of loops in a slab of a product end.** -/
theorem IsProductEnd.exists_slabTerm (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hc : IsLoopCoordinates q f c D b k r) (hW : IsLoopWeight G c D (b k) K W)
    (a : ℕ →₀ ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : tsupport χ ⊆ Ioi 0) :
    ∃ P : Perturbation (I := I) e q,
      P.IsEndTerm ((hc.loopLayer hf ht' hW).oddTerm ht' a) τ R j χ ∧ P.HasCompactDomain ∧
        P.support ⊆ {x | 0 < τ x ∧ τ x ∈ tsupport χ} ∧ P.IsLocalOver τ ∧
          ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0 := by
  obtain ⟨P, hP, -⟩ := h.isProductPart.exists_slabTerm he hf ht ht' hc hW a hχ hχc hχ0
  exact ⟨P, ⟨hP.isLocalOver.mono fun x y hxy => by rw [hxy], fun i y hA ht => hP.toFun_eq i y hA ht,
    fun i y hA ha ht => hP.deriv_eq i y hA ha ht⟩, hP.hasCompactDomain, hP.support_subset,
    hP.isLocalOver, fun f _ hx => hP.majorant_eq_zero f hx.not_gt⟩

end FurtherProofs.PropertyP
