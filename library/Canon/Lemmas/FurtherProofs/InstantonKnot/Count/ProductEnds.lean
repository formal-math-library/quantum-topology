/-
Metrics and bundles on manifolds with product ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line

/-!
# Manifolds with product ends

Let a four-manifold with a complex line be a product near its ends, and let the slices carry metrics
and bundles of the lines there.  Then the manifold has a metric and a bundle which are those of the
slices on the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.IsProductEnds τ ε e`: the maps `e k` are the ends of a manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsProductEnds.exists_ends`: the metric and the bundle.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The maps `e k` from halves of cylinders are the ends of a manifold: they are disjoint and make
up the part where `τ` is positive, and `τ` is the time on them, up to the sign `ε k`. -/
structure IsProductEnds {M : Type*} [TopologicalSpace M] {κ : Type*} {N : κ → Type*}
    [∀ k, TopologicalSpace (N k)] (τ : M → ℝ) (ε : κ → ℝ)
    (e : ∀ k, OpenPartialHomeomorph (ℝ × N k) M) : Prop where
  sign_mul_self (k : κ) : ε k * ε k = 1
  mem_source_iff (k : κ) (p : ℝ × N k) : p ∈ (e k).source ↔ 0 < ε k * p.1
  isCompact_le (R : ℝ) : IsCompact {x | τ x ≤ R}
  apply_map (k : κ) (p : ℝ × N k) : p ∈ (e k).source → τ (e k p) = ε k * p.1
  iUnion_target : ⋃ k, (e k).target = {x | 0 < τ x}
  disjoint : Pairwise (Function.onFun Disjoint fun k => (e k).target)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {n m m' : ℕ}

/-- The bundle of a line over a slice is that of the same line over the cylinder. -/
theorem QuaternionBundle.IsOfLine.cylinder {T : MetricFrame J N n} {F : QuaternionBundle T}
    {P : N → Matrix (Fin m) (Fin m) ℂ} (h : F.IsOfLine P) :
    F.cylinder.IsOfLine fun p : ℝ × N => P p.2 := by
  obtain ⟨U, s, hU, hs, hi, hf⟩ := h
  have key {f : N → Quaternion ℝ} (hf : F.IsSmooth f) :
      F.cylinder.IsSmooth fun p : ℝ × N => f p.2 := fun k =>
    (hf k).comp contMDiff_snd.contMDiffOn fun _ hp => hp
  exact ⟨fun p => U p.2, fun p => s p.2, fun p => hU p.2, fun p => hs p.2, key hi,
    fun a => key (hf a)⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : M → Matrix (Fin m) (Fin m) ℂ}

/-- **Metrics and bundles on manifolds with product ends.** -/
theorem IsProductEnds.exists_ends [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {τ : M → ℝ} {ε : κ → ℝ}
    {e : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) M} (he : IsProductEnds τ ε e)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (T : MetricFrame I M 4)
    (hpos : ∀ k, (N k).frame.cylinder.IsPositive T (e k)) (h : IsLineField I P)
    {Q : ∀ k, (N k).Slice → Matrix (Fin m') (Fin m') ℂ} (hQ : ∀ k, (N k).bundle.IsOfLine (Q k))
    {R : ∀ k, ℝ × (N k).Slice → Matrix (Fin m') (Fin m) ℂ}
    (hR : ∀ k a b, ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℂ) ∞ (fun x => R k x a b) (e k).source)
    (hR' : ∀ k, ∀ p ∈ (e k).source, MapsLine (R k p) (P (e k p)) (Q k p.2)) :
    ∃ (T₁ : MetricFrame I M 4) (F : QuaternionBundle T₁) (W : F.Ends N ε),
      T₁.IsPositive T (.refl M) ∧ F.IsOfLine P ∧
        ∀ k p, 0 < ε k * p.1 → (W.endAt k).map p = e k (p.1 + ε k, p.2) := by
  have hC (k : κ) : {x | 1 ≤ τ x} ∩ (⋃ l ∈ {l | l ≠ k}, (e l).target)ᶜ ⊆ (e k).target := by
    rintro x ⟨hx, hx'⟩
    have hx₀ : x ∈ {x | 0 < τ x} := zero_lt_one.trans_le (show 1 ≤ τ x from hx)
    obtain ⟨l, hl⟩ := mem_iUnion.1 (he.iUnion_target.symm ▸ hx₀)
    rcases eq_or_ne l k with rfl | hlk
    · exact hl
    · exact absurd (mem_biUnion (show l ∈ {l | l ≠ k} from hlk) hl) hx'
  obtain ⟨T₁, F, hT₁, hF, hid⟩ := h.exists_extension T hpos he.disjoint (fun k => (hQ k).cylinder)
    hR hR' (fun k => (isClosed_le continuous_const hτ.continuous).inter
      (isOpen_biUnion fun l _ => (e l).open_target).isClosed_compl) hC
  choose s hs hCs hid using hid
  have hsrc (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      (p.1 + ε k, p.2) ∈ (e k).source := by
    rw [he.mem_source_iff, mul_add, he.sign_mul_self]
    exact add_pos hp zero_lt_one
  have hτe (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      τ (e k (p.1 + ε k, p.2)) - 1 = ε k * p.1 := by
    rw [he.apply_map k _ (hsrc k p hp), mul_add, he.sign_mul_self, add_sub_cancel_right]
  have hmem (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      (p.1 + ε k, p.2) ∈ ((e k).restrOpen (s k) (hs k)).source := by
    refine ⟨hsrc k p hp, ?_⟩
    have h1 := hCs k (a := e k (p.1 + ε k, p.2)) ⟨by
      show 1 ≤ τ _
      linarith [hτe k p hp], fun h2 => ?_⟩
    · simpa [(e k).left_inv (hsrc k p hp)] using h1.2
    · obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h2
      exact disjoint_left.1 (he.disjoint hl) hl' ((e k).map_source (hsrc k p hp))
  let j (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
    ((translate (N k).Slice (ε k)).trans ((e k).restrOpen (s k) (hs k))).restrOpen
      {p | 0 < ε k * p.1} (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hj (k : κ) (p : ℝ × (N k).Slice) : p ∈ (j k).source ↔ 0 < ε k * p.1 :=
    ⟨fun hp => hp.2, fun hp => ⟨⟨mem_univ p, hmem k p hp⟩, hp⟩⟩
  refine ⟨T₁, F, ⟨fun k => ⟨j k, hj k, (((N k).bundle.toMetricBundle.isIdentification_translate
    (ε k)).trans (hid k)).restrOpen _⟩, he.sign_mul_self, fun x => τ x - 1, hτ.sub contMDiff_const,
      fun R => ?_, fun k p hp => hτe k p ((hj k p).1 hp), ?_, fun k l hkl => ?_⟩, hT₁, hF,
    fun k p _ => rfl⟩
  · simpa only [sub_le_iff_le_add] using he.isCompact_le (R + 1)
  · refine Subset.antisymm (iUnion_subset fun k x hx => ?_) fun x hx => ?_
    · obtain ⟨p, hp, rfl⟩ := (j k).image_source_eq_target.symm ▸ hx
      exact ((hj k p).1 hp).trans_eq (hτe k p ((hj k p).1 hp)).symm
    · have hx₀ : x ∈ {x | 0 < τ x} := zero_lt_one.trans (sub_pos.1 (show 0 < τ x - 1 from hx))
      obtain ⟨k, hk⟩ := mem_iUnion.1 (he.iUnion_target.symm ▸ hx₀)
      obtain ⟨p, hp, rfl⟩ := (e k).image_source_eq_target.symm ▸ hk
      have h1 : 0 < ε k * (p.1 - ε k) := by
        rw [mul_sub, he.sign_mul_self, ← he.apply_map k p hp]
        exact hx
      refine mem_iUnion.2 ⟨k, ?_⟩
      have h2 := (j k).map_source ((hj k (p.1 - ε k, p.2)).2 h1)
      rwa [show j k (p.1 - ε k, p.2) = e k (p.1 - ε k + ε k, p.2) from rfl, sub_add_cancel] at h2
  · exact (he.disjoint hkl).mono (fun _ hx => hx.1.1.1) fun _ hx => hx.1.1.1

end FurtherProofs.InstantonKnot
