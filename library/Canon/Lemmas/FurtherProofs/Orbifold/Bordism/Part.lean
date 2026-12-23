/-
Open parts of four-orbifolds as bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Region
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Basic

/-!
# Parts of four-orbifolds

An open part of a four-orbifold with a bundle is a bordism if it looks like half cylinders near its
ends.

## Main definitions

* `FurtherProofs.Orbifold.IsFragment F U e e'`: the part `U` with its ends.
* `FurtherProofs.Orbifold.Bordism.IsEmbedded X F U e e' a`: the bordism is this part.

## Main results

* `FurtherProofs.Orbifold.IsFragment.exists_isEmbedded`: parts are bordisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- The open part `U` of a four-orbifold has the ends `e` at negative and `e'` at positive times. -/
structure IsFragment (F : QuaternionBundle T) (U : Set M)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M) : Prop
    extends InstantonKnot.Join.IsRegion U e e' where
  /-- Each component of a stratum has an end. -/
  exists_mem_target (V : Set M) : (∀ x ∈ U, IsClopenOnStratumAt I V x) → (V ∩ U).Nonempty →
    ∃ y ∈ V, (∃ i, y ∈ (e i).target) ∨ ∃ k, y ∈ (e' k).target
  agreesAlong_incoming (i : ι) : (datum (N i)).bundle.cylinder.AgreesAlong F.toMetricBundle (e i)
  agreesAlong_outgoing (k : κ) : (datum (N' k)).bundle.cylinder.AgreesAlong F.toMetricBundle (e' k)

/-- The bordism `X` is the open part `U` of a four-orbifold, with the ends `e` and `e'`. -/
structure Bordism.IsEmbedded (X : Bordism N N') (F : QuaternionBundle T) (U : Set M)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M)
    (a : OpenPartialHomeomorph X.Space M) : Prop where
  source_eq : a.source = univ
  target_eq : a.target = U
  agreesAlong : X.bundle.AgreesAlong F.toMetricBundle a
  incoming (i : ι) (p : ℝ × (datum (N i)).Slice) : p.1 < 0 → a (X.incoming i p) = e i p
  outgoing (k : κ) (p : ℝ × (datum (N' k)).Slice) : 0 < p.1 → a (X.outgoing k p) = e' k p

variable {F : QuaternionBundle T} {U : Set M}
  {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}

theorem Bordism.IsEmbedded.preconnectedSpace {X : Bordism N N'}
    {a : OpenPartialHomeomorph X.Space M} (h : X.IsEmbedded F U e e' a) (hU : IsPreconnected U) :
    PreconnectedSpace X.Space := ⟨by
  have h1 := hU.image a.symm (h.target_eq ▸ a.continuousOn_symm)
  rwa [← h.target_eq, a.symm_image_target_eq_source, h.source_eq] at h1⟩

end

/-- **Parts of four-orbifolds are bordisms.** -/
theorem IsFragment.exists_isEmbedded {M : Type} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [T2Space M]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {U : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
    (hM : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (h : IsFragment F U e e')
    (hU : U.Nonempty) :
    ∃ (X : Bordism N N') (a : OpenPartialHomeomorph X.Space M), X.IsEmbedded F U e e' a := by
  let O : TopologicalSpace.Opens M := ⟨U, h.isOpen⟩
  have : Nonempty O := ⟨⟨_, hU.some_mem⟩⟩
  have hjo : Topology.IsOpenEmbedding (Subtype.val : O → M) := O.isOpenEmbedding'
  let a : OpenPartialHomeomorph O M := hjo.toOpenPartialHomeomorph Subtype.val
  have hi := F.toMetricBundle.isIdentification_onPart (O := O) (j := a) fun _ _ => rfl
  have ha : (F.onPart O).AgreesAlong F.toMetricBundle a :=
    ⟨MetricFrame.IsIdentification.isPositive fun x hx => (hi x hx).imp fun _ he => he.toFrameLift,
      hi.isCovered⟩
  have hat : a.target = U := (hjo.toOpenPartialHomeomorph_target _).trans Subtype.range_val
  have hsource {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} (hf : f.target ⊆ U) :
      (f.trans a.symm).source = f.source :=
    inter_eq_left.2 fun p hp => by
      rw [a.symm_source, mem_preimage, hat]
      exact hf (f.map_source hp)
  have htarget {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} :
      (f.trans a.symm).target = Subtype.val ⁻¹' f.target := univ_inter _
  have happly {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} (hf : f.target ⊆ U)
      {p : Q} (hp : p ∈ f.source) : a (a.symm (f p)) = f p :=
    a.right_inv (hat ▸ hf (f.map_source hp))
  have himage {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} (hf : f.target ⊆ U)
      {s : Set Q} (hs : s ⊆ f.source) : (f.trans a.symm) '' s = Subtype.val ⁻¹' (f '' s) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (happly hf (hs hp)).symm⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, hjo.injective ((happly hf (hs hp)).trans hpx)⟩
  refine ⟨{
    Space := O
    hasIndexStep := hM.openPart O
    frame := T.onPart O
    bundle := F.onPart O
    incoming := fun i => (e i).trans a.symm
    outgoing := fun k => (e' k).trans a.symm
    source_incoming := fun i => (hsource (h.target_incoming i)).trans (h.source_incoming i)
    source_outgoing := fun k => (hsource (h.target_outgoing k)).trans (h.source_outgoing k)
    agreesAlong_incoming := fun i => (h.agreesAlong_incoming i).trans ha.symm
    agreesAlong_outgoing := fun k => (h.agreesAlong_outgoing k).trans ha.symm
    isClosed_incoming := fun i => by
      rw [himage (h.target_incoming i) (s := {p | p.1 ≤ -1}) fun p (hp : p.1 ≤ -1) =>
        h.source_incoming i ▸ hp.trans_lt (neg_lt_zero.2 one_pos)]
      exact h.isClosed_incoming i
    isClosed_outgoing := fun k => by
      rw [himage (h.target_outgoing k) (s := {p | 1 ≤ p.1}) fun p (hp : 1 ≤ p.1) =>
        h.source_outgoing k ▸ one_pos.trans_le hp]
      exact h.isClosed_outgoing k
    disjoint := fun i k hik => by
      have h1 := (h.disjoint hik).preimage (Subtype.val : O → M)
      rcases i with i | i <;> rcases k with k | k <;> simpa only [onFun, Sum.elim_inl,
        Sum.elim_inr, htarget] using h1
    isCompact := fun r hr => by
      rw [hjo.isInducing.isCompact_iff]
      have h1 (i : ι) := himage (h.target_incoming i) (s := {p | p.1 < -r}) fun p (hp : p.1 < -r) =>
        h.source_incoming i ▸ hp.trans_le (neg_nonpos.2 hr)
      have h2 (k : κ) := himage (h.target_outgoing k) (s := {p | r < p.1}) fun p (hp : r < p.1) =>
        h.source_outgoing k ▸ hr.trans_lt hp
      simp only [h1, h2, ← preimage_iUnion, ← preimage_union, ← preimage_compl]
      rw [image_preimage_eq_range_inter, Subtype.range_val]
      exact h.isCompact r hr
    exists_mem_target := fun V hV ⟨x, hx⟩ => by
      obtain ⟨y, hy, h1⟩ := h.exists_mem_target (a.symm ⁻¹' V) (fun z hz => by
        obtain ⟨e, he⟩ := hi ⟨z, hz⟩ trivial
        exact (hV _).preimage he.toIsLift.symm) ⟨x, by
          rwa [mem_preimage, show a.symm x = x from a.left_inv trivial], x.2⟩
      have hyU : y ∈ a.target := hat.ge (h1.elim (fun ⟨i, hi⟩ => h.target_incoming i hi)
        fun ⟨k, hk⟩ => h.target_outgoing k hk)
      refine ⟨a.symm y, hy, ?_⟩
      simp only [htarget, mem_preimage]
      rw [show ((a.symm y : O) : M) = y from a.right_inv hyU]
      exact h1 }, a, ?_⟩
  refine ⟨rfl, hat, ha, fun i p hp => ?_, fun k p hp => ?_⟩
  · exact happly (h.target_incoming i) (h.source_incoming i ▸ hp)
  · exact happly (h.target_outgoing k) (h.source_outgoing k ▸ hp)

/-- Equal models give the same bordisms. -/
private theorem IsFragment.exists_isEmbedded_of_eq
    {I : ModelWithCorners ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) (ModelProd ℝ (EuclideanSpace ℝ (Fin 3)))}
    (hI : I = 𝓘(ℝ, ℝ).prod (𝓡 3)) {M : Type} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {U : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
    (hM : HasIndexStep (indexStep 𝒮) I M) (h : IsFragment F U e e') (hU : U.Nonempty) :
    ∃ (X : Bordism N N') (a : OpenPartialHomeomorph X.Space M), X.IsEmbedded F U e e' a := by
  subst hI
  exact h.exists_isEmbedded hM hU

/-- Parts of four-orbifolds whose model is a vector space are bordisms. -/
theorem IsFragment.exists_isEmbedded_self {M : Type} [TopologicalSpace M]
    [OrbifoldSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) M 4} {F : QuaternionBundle T} {U : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
    (hM : HasIndexStep (indexStep 𝒮) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) M)
    (h : IsFragment F U e e') (hU : U.Nonempty) :
    ∃ (X : Bordism N N') (a : OpenPartialHomeomorph X.Space M), X.IsEmbedded F U e e' a :=
  IsFragment.exists_isEmbedded_of_eq modelWithCornersSelf_prod hM h hU

end FurtherProofs.Orbifold
