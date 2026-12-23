/-
Open parts of four-manifolds as bordisms.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Manifold.ModelChange

/-!
# Parts of four-manifolds

An open part of a four-manifold with a bundle is a bordism if it looks like half cylinders near its
ends.  The bordism is determined by the part and the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.IsFragment F U e e'`: the part `U` with its ends.
* `FurtherProofs.InstantonKnot.Bordism.IsEmbedded X F U e e' a`: the bordism is this part.

## Main results

* `FurtherProofs.InstantonKnot.IsFragment.exists_isEmbedded`: parts are bordisms.
* `FurtherProofs.InstantonKnot.Bordism.IsEmbedded.isIsomorphism`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A manifold over a boundaryless model is diffeomorphic to one over any other such model on an
isomorphic space. -/
theorem exists_diffeomorph_of_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    (J : ModelWithCorners ℝ E' H') [J.Boundaryless] (e : E ≃L[ℝ] E') (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace H' M') (_ : IsManifold J ∞ M'),
      Nonempty (M ≃ₘ^∞⟮I, J⟯ M') := by
  let ψ := (I.toHomeomorph.trans
    (e.toHomeomorph.trans J.toHomeomorph.symm)).toOpenPartialHomeomorph
  have hψ : ContMDiffOn I J ∞ ψ ψ.source :=
    contMDiffOn_of_model_eq ψ.continuousOn e.contDiff.contDiffOn (subset_univ _)
      fun _ _ => J.right_inv (by simp [J.range_eq_univ])
  have hψ' : ContMDiffOn J I ∞ ψ.symm ψ.target :=
    contMDiffOn_of_model_eq ψ.continuousOn_symm e.symm.contDiff.contDiffOn (subset_univ _)
      fun _ _ => I.right_inv (by simp [I.range_eq_univ])
  have h (x : M) : chartAt H x x ∈ ψ.source := mem_univ _
  have : IsManifold J ∞ (ModelChange ψ M h) := ModelChange.isManifold I J hψ hψ' M h
  exact ⟨ModelChange ψ M h, inferInstance, inferInstance, this,
    ⟨ModelChange.diffeomorph I J hψ hψ' M h⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ι κ : Type} {N : ι → FloerSlice}
  {N' : κ → FloerSlice}

/-- The open part `U` of a four-manifold has the ends `e` at negative and `e'` at positive times. -/
structure IsFragment (F : QuaternionBundle T) (U : Set M)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M) : Prop where
  isOpen : IsOpen U
  source_incoming (i : ι) : (e i).source = {p | p.1 < 0}
  source_outgoing (k : κ) : (e' k).source = {p | 0 < p.1}
  agreesAlong_incoming (i : ι) : (N i).bundle.cylinder.AgreesAlong F.toMetricBundle (e i)
  agreesAlong_outgoing (k : κ) : (N' k).bundle.cylinder.AgreesAlong F.toMetricBundle (e' k)
  target_incoming (i : ι) : (e i).target ⊆ U
  target_outgoing (k : κ) : (e' k).target ⊆ U
  isClosed_incoming (i : ι) : IsClosed (Subtype.val ⁻¹' (e i '' {p | p.1 ≤ -1}) : Set U)
  isClosed_outgoing (k : κ) : IsClosed (Subtype.val ⁻¹' (e' k '' {p | 1 ≤ p.1}) : Set U)
  disjoint : Pairwise (onFun Disjoint (Sum.elim (fun i => (e i).target) fun k => (e' k).target))
  isCompact (r : ℝ) : 0 ≤ r → IsCompact (U \ ((⋃ i, e i '' {p | p.1 < -r}) ∪
    ⋃ k, e' k '' {p | r < p.1}))
  exists_mem_target (x : M) : x ∈ U → ∃ y ∈ connectedComponentIn U x,
    (∃ i, y ∈ (e i).target) ∨ ∃ k, y ∈ (e' k).target

/-- The bordism `X` is the open part `U` of a four-manifold, with the ends `e` and `e'`. -/
structure Bordism.IsEmbedded (X : Bordism N N') (F : QuaternionBundle T) (U : Set M)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M)
    (a : OpenPartialHomeomorph X.Space M) : Prop where
  source_eq : a.source = univ
  target_eq : a.target = U
  agreesAlong : X.bundle.AgreesAlong F.toMetricBundle a
  incoming (i : ι) (p : ℝ × (N i).Space) : p.1 < 0 → a (X.incoming i p) = e i p
  outgoing (k : κ) (p : ℝ × (N' k).Space) : 0 < p.1 → a (X.outgoing k p) = e' k p

variable {F : QuaternionBundle T} {U : Set M} {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M}

theorem Bordism.isEmbedded_refl (X : Bordism N N') :
    X.IsEmbedded X.bundle univ X.incoming X.outgoing (.refl X.Space) :=
  ⟨rfl, rfl, .refl _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The part determines the bordism. -/
theorem Bordism.IsEmbedded.isIsomorphism {X X' : Bordism N N'} {a : OpenPartialHomeomorph X.Space M}
    {a' : OpenPartialHomeomorph X'.Space M} (h : X.IsEmbedded F U e e' a)
    (h' : X'.IsEmbedded F U e e' a') :
    X.IsIsomorphism X' (a.trans a'.symm) fun _ => .refl ℝ ℍ[ℝ] := by
  have h1 := h.agreesAlong.trans h'.agreesAlong.symm
  have hx (x : X.Space) : x ∈ a.source := h.source_eq ▸ mem_univ x
  refine ⟨?_, ?_, h1.isPositive, fun _ _ _ => rfl, h1.isCovered,
    fun i => ⟨0, fun p hp => ⟨?_, rfl⟩⟩, fun k => ⟨0, fun p hp => ⟨?_, rfl⟩⟩⟩
  · exact eq_univ_of_forall fun x => ⟨hx x, by
      rw [a'.symm_source, mem_preimage, h'.target_eq, ← h.target_eq]
      exact a.map_source (hx x)⟩
  · refine eq_univ_of_forall fun x => ⟨?_, ?_⟩
    · rw [a'.symm_target, h'.source_eq]
      exact mem_univ x
    · show a' x ∈ a.target
      rw [h.target_eq, ← h'.target_eq]
      exact a'.map_source (h'.source_eq ▸ mem_univ x)
  · rw [neg_zero] at hp
    show a'.symm (a (X.incoming i p)) = _
    rw [h.incoming i p hp, ← h'.incoming i p hp, a'.left_inv (h'.source_eq ▸ mem_univ _)]
  · show a'.symm (a (X.outgoing k p)) = _
    rw [h.outgoing k p hp, ← h'.outgoing k p hp, a'.left_inv (h'.source_eq ▸ mem_univ _)]

theorem Bordism.IsEmbedded.preconnectedSpace {X : Bordism N N'}
    {a : OpenPartialHomeomorph X.Space M} (h : X.IsEmbedded F U e e' a) (hU : IsPreconnected U) :
    PreconnectedSpace X.Space := ⟨by
  have h1 := hU.image a.symm (h.target_eq ▸ a.continuousOn_symm)
  rwa [← h.target_eq, a.symm_image_target_eq_source, h.source_eq] at h1⟩

/-- **Parts of four-manifolds are bordisms.** -/
theorem IsFragment.exists_isEmbedded [T2Space M] [I.Boundaryless] (hE : finrank ℝ E = 4)
    (h : IsFragment F U e e') (hU : U.Nonempty) :
    ∃ (X : Bordism N N') (a : OpenPartialHomeomorph X.Space M), X.IsEmbedded F U e e' a := by
  let O : TopologicalSpace.Opens M := ⟨U, h.isOpen⟩
  have : FiniteDimensional ℝ E := .of_finrank_pos (hE ▸ four_pos)
  obtain ⟨O', _, _, _, ⟨g⟩⟩ := exists_diffeomorph_of_equiv I (𝓘(ℝ, ℝ).prod (𝓡 3))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [hE])) O
  have : T2Space O' := g.symm.toHomeomorph.isEmbedding.t2Space
  have : Nonempty O' := ⟨g ⟨_, hU.some_mem⟩⟩
  let j (x : O') : M := g.symm x
  have hj : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ j := fun x =>
    (g.symm.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorph_subtype_val O _)
  have hjo : Topology.IsOpenEmbedding j :=
    O.isOpenEmbedding'.comp g.symm.toHomeomorph.isOpenEmbedding
  let a : OpenPartialHomeomorph O' M := hjo.toOpenPartialHomeomorph j
  have he : EqOn a j a.source := fun _ _ => rfl
  have ha : (F.pull hj).AgreesAlong F.toMetricBundle a :=
    ⟨(T.isIdentification_pull hj he).isPositive,
      (F.toMetricBundle.isIdentification_pull hj he).isCovered⟩
  have hjU : range j = U := (g.symm.surjective.range_comp _).trans Subtype.range_val
  have hat : a.target = U := (hjo.toOpenPartialHomeomorph_target j).trans hjU
  have hsource {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} (hf : f.target ⊆ U) :
      (f.trans a.symm).source = f.source :=
    inter_eq_left.2 fun p hp => by
      rw [a.symm_source, mem_preimage, hat]
      exact hf (f.map_source hp)
  have htarget {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} :
      (f.trans a.symm).target = j ⁻¹' f.target := univ_inter _
  have happly {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} (hf : f.target ⊆ U)
      {p : Q} (hp : p ∈ f.source) : a (a.symm (f p)) = f p :=
    a.right_inv (hat ▸ hf (f.map_source hp))
  have himage {Q : Type} [TopologicalSpace Q] {f : OpenPartialHomeomorph Q M} (hf : f.target ⊆ U)
      {s : Set Q} (hs : s ⊆ f.source) : (f.trans a.symm) '' s = j ⁻¹' (f '' s) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (happly hf (hs hp)).symm⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, hjo.injective ((happly hf (hs hp)).trans hpx)⟩
  refine ⟨{
    Space := O'
    frame := T.pull hj
    bundle := F.pull hj
    incoming := fun i => (e i).trans a.symm
    outgoing := fun k => (e' k).trans a.symm
    source_incoming := fun i => (hsource (h.target_incoming i)).trans (h.source_incoming i)
    source_outgoing := fun k => (hsource (h.target_outgoing k)).trans (h.source_outgoing k)
    agreesAlong_incoming := fun i => (h.agreesAlong_incoming i).trans ha.symm
    agreesAlong_outgoing := fun k => (h.agreesAlong_outgoing k).trans ha.symm
    isClosed_incoming := fun i => by
      rw [himage (h.target_incoming i) (s := {p | p.1 ≤ -1}) fun p (hp : p.1 ≤ -1) =>
        h.source_incoming i ▸ hp.trans_lt (neg_lt_zero.2 one_pos)]
      exact (h.isClosed_incoming i).preimage g.symm.continuous
    isClosed_outgoing := fun k => by
      rw [himage (h.target_outgoing k) (s := {p | 1 ≤ p.1}) fun p (hp : 1 ≤ p.1) =>
        h.source_outgoing k ▸ one_pos.trans_le hp]
      exact (h.isClosed_outgoing k).preimage g.symm.continuous
    disjoint := fun i k hik => by
      have h1 := (h.disjoint hik).preimage j
      rcases i with i | i <;> rcases k with k | k <;> simpa only [onFun, Sum.elim_inl,
        Sum.elim_inr, htarget] using h1
    isCompact := fun r hr => by
      rw [hjo.isInducing.isCompact_iff]
      have h1 (i : ι) := himage (h.target_incoming i) (s := {p | p.1 < -r}) fun p (hp : p.1 < -r) =>
        h.source_incoming i ▸ hp.trans_le (neg_nonpos.2 hr)
      have h2 (k : κ) := himage (h.target_outgoing k) (s := {p | r < p.1}) fun p (hp : r < p.1) =>
        h.source_outgoing k ▸ hr.trans_lt hp
      simp only [h1, h2, ← preimage_iUnion, ← preimage_union, ← preimage_compl]
      rw [image_preimage_eq_range_inter, hjU]
      exact h.isCompact r hr
    exists_mem_target := fun x => by
      obtain ⟨y, hy, h1⟩ := h.exists_mem_target (j x) (g.symm x).2
      rw [connectedComponentIn_eq_image (show j x ∈ U from (g.symm x).2)] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      refine ⟨g y, (isPreconnected_connectedComponent.image g
        g.continuous.continuousOn).subset_connectedComponent ⟨g.symm x, mem_connectedComponent,
          g.apply_symm_apply x⟩ (mem_image_of_mem g hy), ?_⟩
      simp only [htarget, mem_preimage, j, g.symm_apply_apply]
      exact h1 }, a, ?_⟩
  refine ⟨rfl, hat, ha, fun i p hp => ?_, fun k p hp => ?_⟩
  · exact happly (h.target_incoming i) (h.source_incoming i ▸ hp)
  · exact happly (h.target_outgoing k) (h.source_outgoing k ▸ hp)

end FurtherProofs.InstantonKnot
