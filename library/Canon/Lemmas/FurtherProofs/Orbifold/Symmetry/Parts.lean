/-
Symmetries of bordisms which are parts of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms

/-!
# Symmetries of parts

Automorphisms of the bundle of a four-orbifold give automorphisms over the bordisms which are parts
of it.  These are symmetries of a bordism if they are so on its ends, where it is enough to know
them at the regular points.  Symmetries are carried back along isomorphisms of bordisms.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsPart.isSymmetry`: parts of four-orbifolds.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.isSymmetry`: isomorphisms.
* `FurtherProofs.Orbifold.Bordism.isSymmetry_comp`: bordisms which lie in another one.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Γ : Type*} {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}
  {X X' : Bordism N N'} {u : ∀ e, (slice N N' e).Symmetries Γ}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {O : Set M}
  {e : ∀ i, ℝ × (datum (N i)).Slice → M} {e' : ∀ k, ℝ × (datum (N' k)).Slice → M}
  {m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a : OpenPartialHomeomorph X.Space M}
  {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The values of an automorphism on an end are known if they are so at the regular points. -/
private theorem IsPart.conj_eq_turn (h : X.IsPart F O e e' m m' a R) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ F.automorphisms) {K : 𝒮} {j : OpenPartialHomeomorph (ℝ × (datum K).Slice) X.Space}
    (hj : (datum K).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle j)
    (v : (datum K).Symmetries Γ) (g : Γ) {s : Set ℝ} (hs : ∀ p : ℝ × _, p.1 ∈ s → p ∈ j.source)
    {f : ℝ × (datum K).Slice → M} {n : ℝ × (datum K).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hf : ∀ p : ℝ × _, p.1 ∈ s → a (j p) = f p)
    (hn : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => R (j p)) n {p | p.1 ∈ s})
    {p : ℝ × (datum K).Slice} (hp : p.1 ∈ s)
    (hv : ∀ y q, U (f (p.1, y)) (n (p.1, y) q) = n (p.1, y) (v.turn g y q)) :
    (R (j p)).trans ((U (a (j p))).trans (R (j p)).symm) = v.turn g p.2 := by
  obtain ⟨b, hb⟩ := QuaternionBundle.slice_mem_automorphisms hj.isCovered
    (fun y => hs (p.1, y) hp)
    (QuaternionBundle.conj_mem_automorphisms h.isCovered h.source_eq h.map_mul hU)
  refine congrFun (hb.ext_of_regular (v.isTurn g).isBundleMap fun z hz =>
    LinearIsometryEquiv.ext fun q => ?_) p.2
  have h1 : R (j (p.1, proj z)) = n (p.1, proj z) := hn (p.1, z) ⟨trivial, hz⟩ hp
  have h2 := hf (p.1, proj z) hp
  show (R _).symm (U (a _) (R _ q)) = _
  rw [h1, h2, hv, LinearIsometryEquiv.symm_apply_apply]

/-- **Automorphisms over a four-orbifold** give symmetries of its parts. -/
theorem IsPart.isSymmetry (h : X.IsPart F O e e' m m' a R) {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ g, U g ∈ F.automorphisms)
    (hin : ∀ i, ∃ r, ∀ g p q, p.1 < -r → U g (e i p) (m i p q) = m i p ((u (.inl i)).turn g p.2 q))
    (hout : ∀ k, ∃ r, ∀ g p q, r < p.1 →
      U g (e' k p) (m' k p q) = m' k p ((u (.inr k)).turn g p.2 q)) :
    X.IsSymmetry (fun g x => (R x).trans ((U g (a x)).trans (R x).symm)) u := by
  refine ⟨fun g => QuaternionBundle.conj_mem_automorphisms h.isCovered h.source_eq h.map_mul (hU g),
    fun i => ?_, fun k => ?_⟩
  · obtain ⟨r, hr⟩ := hin i
    refine ⟨max r 1, fun g p hp => ?_⟩
    have hp' := max_lt_iff.1 (lt_neg.1 hp)
    exact h.conj_eq_turn (hU g) (X.agreesAlong_incoming i) (u (.inl i)) g (s := Iio (-1))
      (fun q hq => (X.source_incoming i).ge (show q.1 < 0 from hq.out.trans (by norm_num)))
      (h.incoming i)
      (h.eqOn_incoming i) (lt_neg.1 hp'.2) fun y q => hr g _ q (lt_neg.1 hp'.1)
  · obtain ⟨r, hr⟩ := hout k
    refine ⟨max r 1, fun g p hp => ?_⟩
    have hp' := max_lt_iff.1 hp
    exact h.conj_eq_turn (hU g) (X.agreesAlong_outgoing k) (u (.inr k)) g (s := Ioi 1)
      (fun q hq => (X.source_outgoing k).ge (show 0 < q.1 from one_pos.trans hq)) (h.outgoing k)
      (h.eqOn_outgoing k) hp'.2 fun y q => hr g _ q hp'.1

end

/-- **Symmetries are carried back** along isomorphisms of bordisms. -/
theorem IsIsomorphism.isSymmetry {j : OpenPartialHomeomorph X.Space X'.Space}
    {S : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : X.IsIsomorphism X' j S)
    {U : Γ → X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : X'.IsSymmetry U u) :
    X.IsSymmetry (fun g x => (S x).trans ((U g (j x)).trans (S x).symm)) u := by
  refine ⟨fun g => QuaternionBundle.conj_mem_automorphisms h.isCovered h.source_eq h.map_mul
    (hU.exists_isBundleMap g), fun i => ?_, fun k => ?_⟩
  · obtain ⟨r, hr⟩ := h.exists_incoming i
    obtain ⟨r', hr'⟩ := hU.exists_incoming i
    refine ⟨max r r', fun g p hp => ?_⟩
    have hp' := max_lt_iff.1 (lt_neg.1 hp)
    obtain ⟨h1, h2⟩ := hr p (lt_neg.1 hp'.1)
    simp only [h1, h2, hr' g p (lt_neg.1 hp'.2)]
    rfl
  · obtain ⟨r, hr⟩ := h.exists_outgoing k
    obtain ⟨r', hr'⟩ := hU.exists_outgoing k
    refine ⟨max r r', fun g p hp => ?_⟩
    have hp' := max_lt_iff.1 hp
    obtain ⟨h1, h2⟩ := hr p hp'.1
    simp only [h1, h2, hr' g p hp'.2]
    rfl

/-- **Automorphisms of a bordism** give symmetries of the bordisms which lie in it. -/
theorem isSymmetry_comp {ι' κ' : Type} {P : ι' → 𝒮} {P' : κ' → 𝒮} {L : Bordism P P'}
    {l : OpenPartialHomeomorph L.Space X.Space} (hs : l.source = univ)
    (hl : L.bundle.AgreesAlong X.bundle.toMetricBundle l) {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ g, U g ∈ X.bundle.automorphisms) {v : ∀ e, (slice P P' e).Symmetries Γ}
    (hin : ∀ i, ∃ r, ∀ g, ∀ p : ℝ × (datum (P i)).Slice, p.1 < -r →
      U g (l (L.incoming i p)) = (v (.inl i)).turn g p.2)
    (hout : ∀ k, ∃ r, ∀ g, ∀ p : ℝ × (datum (P' k)).Slice, r < p.1 →
      U g (l (L.outgoing k p)) = (v (.inr k)).turn g p.2) :
    L.IsSymmetry (fun g x => U g (l x)) v :=
  ⟨fun g => QuaternionBundle.conj_mem_automorphisms hl.isCovered hs (fun _ _ _ => rfl) (hU g), hin,
    hout⟩

end FurtherProofs.Orbifold.Bordism
