/-
Parts of four-orbifolds with ends and necks whose fibres are identified.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.CutRegion
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Cut
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global

/-!
# Marked parts of four-orbifolds

A bordism is often a part of a given four-orbifold with a bundle.  Its ends are pieces of cylinders,
and there the fibres of both bundles are identified by marks.  This determines the bordism up to
isomorphism.  If the four-orbifold is cut along slices with such identifications, then its bordism
is a composite.  At singular points the identifications are not unique, so they are compared at the
other ones.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.IsPart X F U e e' m m' a R`: the bordism of a part.
* `FurtherProofs.Orbifold.IsMark F K c m`: pieces of a cylinder.
* `FurtherProofs.Orbifold.IsMarkedSpace F e e' m m'`: four-orbifolds with ends.
* `FurtherProofs.Orbifold.IsMarkedCut F e e' m m' c n U V`: necks and the two parts.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsPart.isIsomorphism`: uniqueness.
* `FurtherProofs.Orbifold.IsMarkedCut.exists_isComposite`: cutting.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut IsRegion earlyEnd lateEnd mem_target_earlyEnd mem_target_lateEnd
  source_earlyEnd source_lateEnd)
open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

/-- The empty family. -/
abbrev noSlice : Empty → 𝒮 := Empty.elim

variable {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- The bordism `X` is the part `U` of a four-orbifold with the bundle `F`, by the map `a` and the
isomorphisms `R` of the fibres.  From the time one on its ends are `e` and `e'`, and there the
isomorphisms are the marks `m` and `m'`. -/
structure Bordism.IsPart (X : Bordism N N') (F : QuaternionBundle T) (U : Set M)
    (e : ∀ i, ℝ × (datum (N i)).Slice → M) (e' : ∀ k, ℝ × (datum (N' k)).Slice → M)
    (m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a : OpenPartialHomeomorph X.Space M)
    (R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : a.source = univ
  target_eq : a.target = U
  isPositive : X.frame.IsPositive T a
  map_mul (x : X.Space) (p q : ℍ[ℝ]) : R x (p * q) = R x p * R x q
  isCovered : X.bundle.IsCovered F.toMetricBundle a R
  incoming (i : ι) (p : ℝ × (datum (N i)).Slice) : p.1 < -1 → a (X.incoming i p) = e i p
  outgoing (k : κ) (p : ℝ × (datum (N' k)).Slice) : 1 < p.1 → a (X.outgoing k p) = e' k p
  eqOn_incoming (i : ι) : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => R (X.incoming i p)) (m i)
    {p | p.1 < -1}
  eqOn_outgoing (k : κ) : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => R (X.outgoing k p)) (m' k)
    {p | 1 < p.1}

/-- Parts whose ends agree with the bundle have trivial marks. -/
theorem Bordism.IsEmbedded.isPart_refl {X : Bordism N N'} {F : QuaternionBundle T} {U : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
    {a : OpenPartialHomeomorph X.Space M} (h : X.IsEmbedded F U e e' a) :
    X.IsPart F U (fun i => e i) (fun k => e' k) (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ])
      a fun _ => .refl ℝ ℍ[ℝ] where
  source_eq := h.source_eq
  target_eq := h.target_eq
  isPositive := h.agreesAlong.isPositive
  map_mul _ _ _ := rfl
  isCovered := h.agreesAlong.isCovered
  incoming i p hp := h.incoming i p (hp.trans (neg_lt_zero.2 one_pos))
  outgoing k p hp := h.outgoing k p (one_pos.trans hp)
  eqOn_incoming _ _ _ _ := rfl
  eqOn_outgoing _ _ _ _ := rfl

/-- Two bordisms are identified with parts of a four-orbifold, and the sets `f q '' s q` and
`f' q '' s q` with the same sets and the same fibres.  Then the fibres of the bordisms can be
identified such that they are the same over these sets. -/
theorem Bordism.exists_isCovered {ι' κ' : Type} {P : ι' → 𝒮} {P' : κ' → 𝒮} {X : Bordism N N'}
    {X' : Bordism P P'} {F : QuaternionBundle T} {a : OpenPartialHomeomorph X.Space M}
    {a' : OpenPartialHomeomorph X'.Space M} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {R' : X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : X.bundle.IsCovered F.toMetricBundle a R)
    (h' : X'.bundle.IsCovered F.toMetricBundle a' R')
    (hR : ∀ x p q, R x (p * q) = R x p * R x q) (hR' : ∀ x p q, R' x (p * q) = R' x p * R' x q)
    {Q : Type} {K : Q → 𝒮} {f : ∀ q, OpenPartialHomeomorph (ℝ × (datum (K q)).Slice) X.Space}
    {f' : ∀ q, OpenPartialHomeomorph (ℝ × (datum (K q)).Slice) X'.Space}
    {s : ∀ q, Set (ℝ × (datum (K q)).Slice)}
    (hf : ∀ q, (datum (K q)).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle (f q))
    (hf' : ∀ q, (datum (K q)).bundle.cylinder.AgreesAlong X'.bundle.toMetricBundle (f' q))
    (hs : ∀ q, IsOpen (s q)) (hsf : ∀ q, s q ⊆ (f q).source) (hsf' : ∀ q, s q ⊆ (f' q).source)
    (hj : ∀ q, ∀ p ∈ s q, a'.symm (a (f q p)) = f' q p)
    (hu : ∀ q, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => R (f q p)) (fun p => R' (f' q p))
      (s q)) :
    ∃ S : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, S x (p * q) = S x p * S x q) ∧
      X.bundle.IsCovered X'.bundle.toMetricBundle (a.trans a'.symm) S ∧
        ∀ q, ∀ p ∈ s q, S (f q p) = .refl ℝ ℍ[ℝ] := by
  classical
  let O : Set X.Space := ⋃ q, f q '' s q
  let S₀ (x : X.Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (R x).trans (R' (a'.symm (a x))).symm
  let S (x : X.Space) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ O then .refl ℝ ℍ[ℝ] else S₀ x
  have hS {x : X.Space} (hx : x ∈ O) : S x = .refl ℝ ℍ[ℝ] := if_pos hx
  have hS' {x : X.Space} (hx : x ∉ O) : S x = S₀ x := if_neg hx
  have hS₀ (x : X.Space) (hr : lift x ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space))) :
      S₀ x = S x := by
    by_cases hx : x ∈ O
    · rw [hS hx]
      obtain ⟨q, p, hp, rfl⟩ := mem_iUnion.1 hx
      have h1 := (hu q).apply hp (((hf q).isPositive.lift_mem_regular_iff (hsf q hp)).1 hr)
      rw [← hj q p hp] at h1
      show (R _).trans (R' _).symm = _
      rw [h1]
      exact LinearIsometryEquiv.self_trans_symm _
    · exact (hS' hx).symm
  refine ⟨S, fun x p q => ?_, .of_regular fun x hx' => ?_,
    fun q p hp => hS (mem_iUnion.2 ⟨q, p, hp, rfl⟩)⟩
  · by_cases hx : x ∈ O
    · rw [hS hx]
      rfl
    · rw [hS' hx]
      refine (R' (a'.symm (a x))).injective ?_
      simp [S₀, hR, hR']
  · by_cases hx : x ∈ O
    · obtain ⟨q, p, hp, rfl⟩ := mem_iUnion.1 hx
      have h1 : f q '' s q ∈ 𝓝 (f q p) :=
        ((f q).isOpen_image_of_subset_source (hs q) (hsf q)).mem_nhds (mem_image_of_mem _ hp)
      refine ⟨(f q).symm.trans (f' q), _, ((hf q).symm.trans (hf' q)).isCovered,
        ⟨(f q).map_source (hsf q hp), ?_⟩, ?_, (hS hx).symm, ?_⟩
      · exact (congrArg (· ∈ (f' q).source) ((f q).left_inv (hsf q hp))).mpr (hsf' q hp)
      · filter_upwards [h1]
        rintro _ ⟨y, hy, rfl⟩
        exact (congrArg (f' q) ((f q).left_inv (hsf q hy))).trans (hj q y hy).symm
      · filter_upwards [h1] with y hy _ using (hS (mem_iUnion.2 ⟨q, hy⟩)).symm
    · exact ⟨_, _, h.trans h'.symm, hx', .rfl, (hS' hx).symm, .of_forall hS₀⟩

namespace Bordism.IsPart

variable {X X' : Bordism N N'} {F : QuaternionBundle T} {U : Set M}
  {e : ∀ i, ℝ × (datum (N i)).Slice → M} {e' : ∀ k, ℝ × (datum (N' k)).Slice → M}
  {m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {a : OpenPartialHomeomorph X.Space M} {a' : OpenPartialHomeomorph X'.Space M}
  {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R' : X'.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Uniqueness**: the bordism is determined by the part, its ends and the marks from some time
on. -/
theorem isIsomorphism_of_eqOn (h : X.IsPart F U e e' m m' a R)
    {f : ∀ i, ℝ × (datum (N i)).Slice → M} {f' : ∀ k, ℝ × (datum (N' k)).Slice → M}
    {n : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {n' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h' : X'.IsPart F U f f' n n' a' R')
    {r : ℝ} (hr : 1 ≤ r) (he : ∀ i, EqOn (e i) (f i) {p | p.1 < -r})
    (he' : ∀ k, EqOn (e' k) (f' k) {p | r < p.1})
    (hm : ∀ i, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (m i) (n i) {p | p.1 < -r})
    (hm' : ∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (m' k) (n' k) {p | r < p.1}) :
    ∃ S, X.IsIsomorphism X' (a.trans a'.symm) S := by
  have hau (x : X.Space) : a x ∈ a'.target := by
    rw [h'.target_eq, ← h.target_eq]
    exact a.map_source (h.source_eq ▸ mem_univ x)
  have hau' (x : X'.Space) : a' x ∈ a.target := by
    rw [h.target_eq, ← h'.target_eq]
    exact a'.map_source (h'.source_eq ▸ mem_univ x)
  have hj {x : X.Space} {y : X'.Space} {z : M} (h1 : a x = z) (h2 : a' y = z) :
      a'.symm (a x) = y := by
    rw [h1, ← h2, a'.left_inv (h'.source_eq ▸ mem_univ y)]
  have h1 {p : ℝ} (hp : p < -r) : p < -1 := hp.trans_le (neg_le_neg hr)
  have h0 {p : ℝ} (hp : r < p) : 1 < p := hr.trans_lt hp
  have hin (i : ι) (p : ℝ × (datum (N i)).Slice) (hp : p.1 < -r) :=
    hj (h.incoming i p (h1 hp)) ((h'.incoming i p (h1 hp)).trans (he i hp).symm)
  have hout (k : κ) (p : ℝ × (datum (N' k)).Slice) (hp : r < p.1) :=
    hj (h.outgoing k p (h0 hp)) ((h'.outgoing k p (h0 hp)).trans (he' k hp).symm)
  obtain ⟨S, hS, hS', h2⟩ := exists_isCovered (K := Sum.elim N N')
    (f := Sum.rec X.incoming X.outgoing) (f' := Sum.rec X'.incoming X'.outgoing)
    (s := Sum.rec (fun _ => {p | p.1 < -r}) fun _ => {p | r < p.1}) h.isCovered h'.isCovered
    h.map_mul h'.map_mul (Sum.rec X.agreesAlong_incoming X.agreesAlong_outgoing)
    (Sum.rec X'.agreesAlong_incoming X'.agreesAlong_outgoing)
    (Sum.rec (fun _ => isOpen_lt continuous_fst continuous_const)
      fun _ => isOpen_lt continuous_const continuous_fst)
    (Sum.rec (fun i p hp => (X.source_incoming i).ge ((h1 hp).trans (neg_lt_zero.2 one_pos)))
      fun k p hp => (X.source_outgoing k).ge (one_pos.trans (h0 hp)))
    (Sum.rec (fun i p hp => (X'.source_incoming i).ge ((h1 hp).trans (neg_lt_zero.2 one_pos)))
      fun k p hp => (X'.source_outgoing k).ge (one_pos.trans (h0 hp))) (Sum.rec hin hout)
    (Sum.rec (fun i z hz hp => (h.eqOn_incoming i z hz (h1 hp)).trans ((hm i z hz hp).trans
        (h'.eqOn_incoming i z hz (h1 hp)).symm))
      fun k z hz hp => (h.eqOn_outgoing k z hz (h0 hp)).trans ((hm' k z hz hp).trans
        (h'.eqOn_outgoing k z hz (h0 hp)).symm))
  exact ⟨S, eq_univ_of_forall fun x => ⟨h.source_eq.ge trivial, hau x⟩,
    eq_univ_of_forall fun x => ⟨h'.source_eq.ge trivial, hau' x⟩,
    h.isPositive.trans h'.isPositive.symm, hS, hS',
    fun i => ⟨r, fun p hp => ⟨hin i p hp, h2 (.inl i) p hp⟩⟩,
    fun k => ⟨r, fun p hp => ⟨hout k p hp, h2 (.inr k) p hp⟩⟩⟩

/-- **Uniqueness**: the bordism is determined by the part, its ends and the marks. -/
theorem isIsomorphism (h : X.IsPart F U e e' m m' a R) (h' : X'.IsPart F U e e' m m' a' R') :
    ∃ S, X.IsIsomorphism X' (a.trans a'.symm) S :=
  h.isIsomorphism_of_eqOn h' le_rfl (fun _ => eqOn_refl _ _) (fun _ => eqOn_refl _ _)
    (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

/-- The four-orbifold may be replaced by another one which contains the part. -/
theorem trans (h : X.IsPart F U e e' m m' a R) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M'] [OrbifoldSpace I' M']
    {T' : MetricFrame I' M' 4} {F' : QuaternionBundle T'} {b : OpenPartialHomeomorph M M'}
    {S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hb : T.IsPositive T' b) (hS : ∀ x p q, S x (p * q) = S x p * S x q)
    (hF : F.IsCovered F'.toMetricBundle b S) (hU : U ⊆ b.source) :
    X.IsPart F' (b '' U) (fun i p => b (e i p)) (fun k p => b (e' k p))
      (fun i p => (m i p).trans (S (e i p))) (fun k p => (m' k p).trans (S (e' k p))) (a.trans b)
      fun x => (R x).trans (S (a x)) := by
  have h1 : (a.trans b).source = univ := eq_univ_of_forall fun x => ⟨h.source_eq.ge trivial,
    hU (h.target_eq ▸ a.map_source (h.source_eq.ge trivial))⟩
  refine ⟨h1, ?_, h.isPositive.trans hb, fun x p q => by simp [h.map_mul, hS],
    h.isCovered.trans hF, fun i p hp => congrArg b (h.incoming i p hp),
    fun k p hp => congrArg b (h.outgoing k p hp), fun i z hz hp => ?_, fun k z hz hp => ?_⟩
  · rw [← (a.trans b).image_source_eq_target, h1, ← h.source_eq, OpenPartialHomeomorph.coe_trans,
      image_comp, a.image_source_eq_target, h.target_eq]
  · have h2 : R _ = m i _ := h.eqOn_incoming i z hz hp
    exact congrArg₂ (fun f x => f.trans (S x)) h2 (h.incoming i _ hp)
  · have h2 : R _ = m' k _ := h.eqOn_outgoing k z hz hp
    exact congrArg₂ (fun f x => f.trans (S x)) h2 (h.outgoing k _ hp)

/-- The ends may be numbered in another way. -/
theorem reindex (h : X.IsPart F U e e' m m' a R) {ι' κ' : Type} (f : ι' ≃ ι) (f' : κ' ≃ κ) :
    (X.reindex f f').IsPart F U (fun i => e (f i)) (fun k => e' (f' k)) (fun i => m (f i))
      (fun k => m' (f' k)) a R where
  __ := h
  incoming i := h.incoming (f i)
  outgoing k := h.outgoing (f' k)
  eqOn_incoming i := h.eqOn_incoming (f i)
  eqOn_outgoing k := h.eqOn_outgoing (f' k)

end Bordism.IsPart

/-- The map `c` is a piece of the cylinder over the slice `K` in a four-orbifold with the bundle
`F`, where the fibres are identified by the mark `m`. -/
structure IsMark (F : QuaternionBundle T) (K : 𝒮)
    (c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M)
    (m : ℝ × (datum K).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  isPositive : (datum K).frame.cylinder.IsPositive T c
  map_mul (x : ℝ × (datum K).Slice) (p q : ℍ[ℝ]) : m x (p * q) = m x p * m x q
  isCovered : (datum K).bundle.cylinder.IsCovered F.toMetricBundle c m

end

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

/-- The four-orbifold with the bundle `F` has the ends `e` at negative times and `e'` at positive
times, where the fibres are identified by the marks. -/
structure IsMarkedSpace (F : QuaternionBundle T)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M)
    (m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  hasIndexStep : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) M
  source_incoming (i : ι) : (e i).source = {p | p.1 < 0}
  source_outgoing (k : κ) : (e' k).source = {p | 0 < p.1}
  isMark_incoming (i : ι) : IsMark F (N i) (e i) (m i)
  isMark_outgoing (k : κ) : IsMark F (N' k) (e' k) (m' k)
  isClosed_incoming (i : ι) : IsClosed (e i '' {p | p.1 ≤ -1})
  isClosed_outgoing (k : κ) : IsClosed (e' k '' {p | 1 ≤ p.1})
  disjoint : Pairwise (onFun Disjoint (Sum.elim (fun i => (e i).target) fun k => (e' k).target))
  isCompact (r : ℝ) : 0 ≤ r → IsCompact ((⋃ i, e i '' {p | p.1 < -r}) ∪
    ⋃ k, e' k '' {p | r < p.1})ᶜ
  exists_mem_target (V : Set M) : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) V → V.Nonempty →
    ∃ y ∈ V, (∃ i, y ∈ (e i).target) ∨ ∃ k, y ∈ (e' k).target

variable {ι₁ ι₂ κ₁ κ₂ η : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮}
  {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮} {K : η → 𝒮}

/-- The four-orbifold has necks `c` which lead from the open part `U` to the open part `V`.  The
slices in their middles are the rest, and the fibres over the necks are identified by the marks
`n`. -/
structure IsMarkedCut (F : QuaternionBundle T)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M)
    (m : ∀ i, ℝ × (datum (Sum.elim N₁ N₂ i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : ∀ k, ℝ × (datum (Sum.elim N₁' N₂' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M)
    (n : ∀ k, ℝ × (datum (K k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (U V : Set M) : Prop
    extends IsMarkedSpace F e e' m m' where
  isCut : IsCut c
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) M) U V
  nonempty_left : U.Nonempty
  nonempty_right : V.Nonempty
  isMark (k : η) : IsMark F (K k) (c k) (n k)
  /-- The necks and the ends are disjoint. -/
  disjoint_neck : Pairwise (onFun Disjoint (Sum.elim (fun k => (c k).target)
    (Sum.elim (fun i => (e i).target) fun k => (e' k).target)))
  incoming_inl (i : ι₁) : (e (.inl i)).target ⊆ U
  incoming_inr (i : ι₂) : (e (.inr i)).target ⊆ V
  outgoing_inl (k : κ₁) : (e' (.inl k)).target ⊆ U
  outgoing_inr (k : κ₂) : (e' (.inr k)).target ⊆ V

/-- A part of a four-orbifold whose fibres are then identified in another way. -/
theorem Bordism.IsEmbedded.isPart {X : Bordism N N'} {F : QuaternionBundle T}
    {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F₁ : QuaternionBundle T₁} {U : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
    {g : ∀ i, ℝ × (datum (N i)).Slice → M}
    {g' : ∀ k, ℝ × (datum (N' k)).Slice → M} {m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a : OpenPartialHomeomorph X.Space M}
    (h : X.IsEmbedded F₁ U e e' a) {S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hT : T₁.IsPositive T (.refl M))
    (hSm : ∀ x p q, S x (p * q) = S x p * S x q) (hS : F₁.IsCovered F.toMetricBundle (.refl M) S)
    (hg : ∀ i, e i = g i) (hg' : ∀ k, e' k = g' k)
    (hm : ∀ i, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (e i p)) (m i) {p | p.1 < -1})
    (hm' : ∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (e' k p)) (m' k) {p | 1 < p.1}) :
    X.IsPart F U g g' m m' a fun x => S (a x) := by
  have hin (i : ι) (p : ℝ × (datum (N i)).Slice) (hp : p.1 < -1) : a (X.incoming i p) = e i p :=
    h.incoming i p (hp.trans (neg_lt_zero.2 one_pos))
  have hout (k : κ) (p : ℝ × (datum (N' k)).Slice) (hp : 1 < p.1) : a (X.outgoing k p) = e' k p :=
    h.outgoing k p (one_pos.trans hp)
  have h1 := h.agreesAlong.isPositive.trans hT
  have h2 := h.agreesAlong.isCovered.trans hS
  rw [OpenPartialHomeomorph.trans_refl] at h1 h2
  exact ⟨h.source_eq, h.target_eq, h1, fun x => hSm (a x), h2,
    fun i p hp => (hin i p hp).trans (congrFun (hg i) p),
    fun k p hp => (hout k p hp).trans (congrFun (hg' k) p),
    fun i z hz hp => (congrArg S (hin i _ hp)).trans (hm i z hz hp),
    fun k z hz hp => (congrArg S (hout k _ hp)).trans (hm' k z hz hp)⟩

variable {F : QuaternionBundle T}
  {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M}
  {m : ∀ i, ℝ × (datum (Sum.elim N₁ N₂ i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : ∀ k, ℝ × (datum (Sum.elim N₁' N₂' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M}
  {n : ∀ k, ℝ × (datum (K k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U V : Set M}

/-- A set which is open and closed in the strata of a part and does not meet the necks. -/
private theorem _root_.FurtherProofs.InstantonKnot.Join.IsCut.isClopenOnStrata {η η' : Type*}
    {Z : η → Type*} {Z' : η' → Type*} [∀ k, TopologicalSpace (Z k)] [∀ k, TopologicalSpace (Z' k)]
    {c : ∀ k, OpenPartialHomeomorph (ℝ × Z k) M} {c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) M}
    {U V W : Set M} (h : IsCut c c' U V)
    (hW : ∀ x ∈ U, IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) W x)
    (hc : ∀ k, Disjoint W (lateEnd (c k)).target) (hc' : ∀ k, Disjoint W (earlyEnd (c' k)).target) :
    IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) (W ∩ U) := fun x => by
  by_cases hx : x ∈ U
  · exact (hW x hx).congr ((h.isOpen_left.eventually_mem hx).mono fun y hy =>
      (and_iff_left hy).symm)
  · suffices h1 : ∀ᶠ y in 𝓝 x, y ∉ W ∩ U from
      isClopenOnStratumAt (h1.mono fun y hy => iff_of_false hy fun h2 => hx h2.2)
    rcases h.mem_or x with h1 | h1 | ⟨k, y, rfl⟩ | ⟨k, y, rfl⟩
    · exact absurd h1 hx
    · exact (h.isOpen_right.eventually_mem h1).mono fun y hy h2 =>
        disjoint_left.1 h.disjoint h2.2 hy
    · have h0 : ((0 : ℝ), y) ∈ (c k).source := by simp [h.source_eq]
      filter_upwards [(c k).open_target.eventually_mem ((c k).map_source h0)] with z hz h2
      obtain ⟨p, hp, rfl⟩ := (c k).image_source_eq_target.ge hz
      rw [h.source_eq] at hp
      exact disjoint_left.1 (hc k) h2.1 ((mem_target_lateEnd (h.source_eq k)).2
        ⟨p.1, p.2, hp.1.1, (h.mem_left_iff hp.1).1 h2.2, rfl⟩)
    · have h0 : ((0 : ℝ), y) ∈ (c' k).source := by simp [h.source_eq']
      filter_upwards [(c' k).open_target.eventually_mem ((c' k).map_source h0)] with z hz h2
      obtain ⟨p, hp, rfl⟩ := (c' k).image_source_eq_target.ge hz
      rw [h.source_eq'] at hp
      exact disjoint_left.1 (hc' k) h2.1 ((mem_target_earlyEnd (h.source_eq' k)).2
        ⟨p.1, p.2, (h.mem_left_iff' hp.1).1 h2.2, hp.1.2, rfl⟩)

/-- The ends of the part at the beginning of the necks. -/
private theorem IsMarkedCut.isRegion_left [T2Space M] (h : IsMarkedCut F e e' m m' c n U V) :
    IsRegion U (N := fun i => (datum (Sum.elim N₁ noSlice i)).Slice)
      (N' := fun k => (datum (Sum.elim N₁' K k)).Slice)
      (Sum.rec (fun i => e (.inl i)) fun k => earlyEnd k.elim)
      (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) := by
  refine h.isCut.isRegion (d := fun i => e (.inr i)) (d' := fun k => e' (.inr k)) (fun k => k.elim)
    (fun _ => rfl) (fun i => h.source_incoming (.inl i)) (fun k => h.source_outgoing (.inl k))
    (fun i => h.source_incoming (.inr i)) (fun k => h.source_outgoing (.inr k)) h.incoming_inl
    h.outgoing_inl h.incoming_inr h.outgoing_inr (fun i => h.isClosed_incoming (.inl i))
    (fun k => h.isClosed_outgoing (.inl k)) ?_ fun r hr => ?_
  · let f : (ι₁ ⊕ Empty) ⊕ (κ₁ ⊕ η) → η ⊕ ((ι₁ ⊕ ι₂) ⊕ (κ₁ ⊕ κ₂)) :=
      Sum.elim (Sum.elim (fun i => .inr (.inl (.inl i))) Empty.elim)
        (Sum.elim (fun k => .inr (.inr (.inl k))) .inl)
    have hf : Injective f := by
      clear * -
      rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;>
        first | exact i.elim | exact j.elim | simp_all [f]
    intro i j hij
    have h1 := h.disjoint_neck (hf.ne hij)
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      first | exact h1 | exact i.elim | exact j.elim
  · have h1 := h.isCompact r hr
    rw [iUnion_sum, iUnion_sum] at h1
    exact h1

/-- The ends of the part at the end of the necks. -/
private theorem IsMarkedCut.isRegion_right [T2Space M] (h : IsMarkedCut F e e' m m' c n U V) :
    IsRegion V (N := fun i => (datum (Sum.elim N₂ K i)).Slice)
      (N' := fun k => (datum (Sum.elim N₂' noSlice k)).Slice)
      (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
      (Sum.rec (fun k => e' (.inr k)) fun k => lateEnd k.elim) := by
  refine h.isCut.symm.isRegion (d := fun i => e (.inl i)) (d' := fun k => e' (.inl k))
    (fun _ => rfl) (fun k => k.elim) (fun i => h.source_incoming (.inr i))
    (fun k => h.source_outgoing (.inr k)) (fun i => h.source_incoming (.inl i))
    (fun k => h.source_outgoing (.inl k)) h.incoming_inr h.outgoing_inr h.incoming_inl
    h.outgoing_inl (fun i => h.isClosed_incoming (.inr i))
    (fun k => h.isClosed_outgoing (.inr k)) ?_ fun r hr => ?_
  · let f : (ι₂ ⊕ η) ⊕ (κ₂ ⊕ Empty) → η ⊕ ((ι₁ ⊕ ι₂) ⊕ (κ₁ ⊕ κ₂)) :=
      Sum.elim (Sum.elim (fun i => .inr (.inl (.inr i))) .inl)
        (Sum.elim (fun k => .inr (.inr (.inr k))) Empty.elim)
    have hf : Injective f := by
      clear * -
      rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;>
        first | exact i.elim | exact j.elim | simp_all [f]
    intro i j hij
    have h1 := h.disjoint_neck (hf.ne hij)
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      first | exact h1 | exact i.elim | exact j.elim
  · have h1 := h.isCompact r hr
    rw [iUnion_sum, iUnion_sum, union_comm (⋃ i, e (.inl i) '' _),
      union_comm (⋃ k, e' (.inl k) '' _)] at h1
    exact h1

section

variable {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F₁ : QuaternionBundle T₁}

/-- The left part has the halves of the necks as ends, if the bundle `F₁` agrees with those of the
slices. -/
private theorem IsMarkedCut.isFragment_left [T2Space M] (h : IsMarkedCut F e e' m m' c n U V)
    (hin : ∀ i, (datum (Sum.elim N₁ N₂ i)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e i))
    (hout : ∀ k, (datum (Sum.elim N₁' N₂' k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e' k))
    (hc : ∀ k, (datum (K k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (c k)) :
    IsFragment F₁ U (N := Sum.elim N₁ noSlice) (N' := Sum.elim N₁' K)
      (Sum.rec (fun i => e (.inl i)) fun k => earlyEnd k.elim)
      (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) where
  toIsRegion := h.isRegion_left
  exists_mem_target := fun V hV hne => by
    by_contra! h2
    obtain ⟨y, hy, h3⟩ := h.exists_mem_target _ (h.isCut.isClopenOnStrata hV
      (fun k => disjoint_left.2 fun y hy h3 => (h2 y hy).2 (.inr k) h3) fun k => k.elim) hne
    rcases h3 with ⟨i | i, h3⟩ | ⟨k | k, h3⟩
    · exact (h2 y hy.1).1 (.inl i) h3
    · exact disjoint_left.1 h.isCut.disjoint hy.2 (h.incoming_inr i h3)
    · exact (h2 y hy.1).2 (.inl k) h3
    · exact disjoint_left.1 h.isCut.disjoint hy.2 (h.outgoing_inr k h3)
  agreesAlong_incoming := Sum.rec (fun i => hin (.inl i)) fun k => k.elim
  agreesAlong_outgoing := Sum.rec (fun k => hout (.inl k)) fun k => agreesAlong_lateEnd (hc k)

/-- The right part has the halves of the necks as ends, if the bundle `F₁` agrees with those of the
slices. -/
theorem IsMarkedCut.isFragment_right [T2Space M] (h : IsMarkedCut F e e' m m' c n U V)
    (hin : ∀ i, (datum (Sum.elim N₁ N₂ i)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e i))
    (hout : ∀ k, (datum (Sum.elim N₁' N₂' k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e' k))
    (hc : ∀ k, (datum (K k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (c k)) :
    IsFragment F₁ V (N := Sum.elim N₂ K) (N' := Sum.elim N₂' noSlice)
      (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
      (Sum.rec (fun k => e' (.inr k)) fun k => lateEnd k.elim) where
  toIsRegion := h.isRegion_right
  exists_mem_target := fun V hV hne => by
    by_contra! h2
    obtain ⟨y, hy, h3⟩ := h.exists_mem_target _ (h.isCut.symm.isClopenOnStrata hV
      (fun k => k.elim) fun k => disjoint_left.2 fun y hy h3 => (h2 y hy).1 (.inr k) h3) hne
    rcases h3 with ⟨i | i, h3⟩ | ⟨k | k, h3⟩
    · exact disjoint_left.1 h.isCut.disjoint (h.incoming_inl i h3) hy.2
    · exact (h2 y hy.1).1 (.inl i) h3
    · exact disjoint_left.1 h.isCut.disjoint (h.outgoing_inl k h3) hy.2
    · exact (h2 y hy.1).2 (.inl k) h3
  agreesAlong_incoming := Sum.rec (fun i => hin (.inr i)) fun k => agreesAlong_earlyEnd (hc k)
  agreesAlong_outgoing := Sum.rec (fun k => hout (.inr k)) fun k => k.elim

/-- **The bordism of an orbifold with necks is a composite** of those of the two parts.  Here the
bundle `F₁` agrees with those of the slices along the ends and the necks. -/
theorem IsMarkedCut.exists_isEmbedded [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
    [T2Space M] (h : IsMarkedCut F e e' m m' c n U V)
    (hin : ∀ i, (datum (Sum.elim N₁ N₂ i)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e i))
    (hout : ∀ k, (datum (Sum.elim N₁' N₂' k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e' k))
    (hc : ∀ k, (datum (K k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (c k)) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)) (a : _) (a₁ : _) (a₂ : _) (b : _),
      X.IsComposite L R (a₁.trans a.symm) (a₂.trans a.symm) (fun k => (c k).trans a.symm) b ∧
      X.IsEmbedded F₁ univ e e' a ∧
      L.IsEmbedded F₁ U (Sum.rec (fun i => e (.inl i)) fun k => earlyEnd k.elim)
        (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) a₁ ∧
      R.IsEmbedded F₁ V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
        (Sum.rec (fun k => e' (.inr k)) fun k => lateEnd k.elim) a₂ := by
  have hX : IsFragment F₁ univ e e' := {
    isOpen := isOpen_univ
    source_incoming := h.source_incoming
    source_outgoing := h.source_outgoing
    target_incoming := fun _ => subset_univ _
    target_outgoing := fun _ => subset_univ _
    isClosed_incoming := fun i => (h.isClosed_incoming i).preimage continuous_subtype_val
    isClosed_outgoing := fun k => (h.isClosed_outgoing k).preimage continuous_subtype_val
    disjoint := h.disjoint
    isCompact := fun r hr => by
      rw [← compl_eq_univ_sdiff]
      exact h.isCompact r hr
    exists_mem_target := fun V hV ⟨x, hx⟩ => h.exists_mem_target V (fun x => hV x trivial) ⟨x, hx.1⟩
    agreesAlong_incoming := hin
    agreesAlong_outgoing := hout }
  obtain ⟨X, a, hX⟩ := hX.exists_isEmbedded h.hasIndexStep
    (h.nonempty_left.mono (subset_univ U))
  obtain ⟨L, a₁, hL⟩ := (h.isFragment_left hin hout hc).exists_isEmbedded h.hasIndexStep
    h.nonempty_left
  obtain ⟨R, a₂, hR⟩ := (h.isFragment_right hin hout hc).exists_isEmbedded h.hasIndexStep
    h.nonempty_right
  refine ⟨X, L, R, a, a₁, a₂, _, hX.isComposite hL hR h.isCut hc (fun k => k.elim) ?_, hX, hL, hR⟩
  rintro (i | i) (k | k) hik
  exacts [h.disjoint_neck fun h2 => hik (congrArg _ (Sum.inl_injective h2)), k.elim, i.elim, i.elim]

end

/-- The fibres may be identified anew such that they are the same as those of the slices on the ends
and on the necks. -/
theorem IsMarkedCut.exists_agreesAlong [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
    [T2Space M] (h : IsMarkedCut F e e' m m' c n U V) :
    ∃ (F₁ : QuaternionBundle T) (S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ x p q, S x (p * q) = S x p * S x q) ∧ F₁.IsCovered F.toMetricBundle (.refl M) S ∧
      (∀ i, (datum (Sum.elim N₁ N₂ i)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e i)) ∧
      (∀ k, (datum (Sum.elim N₁' N₂' k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (e' k)) ∧
      (∀ k, (datum (K k)).bundle.cylinder.AgreesAlong F₁.toMetricBundle (c k)) ∧
      (∀ i, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (e i p)) (m i) {p | p.1 < -1}) ∧
      (∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (e' k p)) (m' k) {p | 1 < p.1}) ∧
      (∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (lateEnd (c k) p))
        (fun p => n k (-(1 + p.1)⁻¹, p.2)) {p | 1 < p.1}) ∧
      ∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (earlyEnd (c k) p))
        (fun p => n k ((1 - p.1)⁻¹, p.2)) {p | p.1 < -1} := by
  obtain ⟨F₁, S, hSm, hS, h1⟩ := F.exists_withFibres
    (fun q =>
      (datum (Sum.elim K (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')) q)).bundle.cylinder)
    (c := Sum.rec c (Sum.rec e e')) (m := Sum.rec n (Sum.rec m m'))
    (Sum.rec (fun k => (h.isMark k).isPositive) (Sum.rec (fun i => (h.isMark_incoming i).isPositive)
      fun k => (h.isMark_outgoing k).isPositive))
    (Sum.rec (fun k => (h.isMark k).map_mul) (Sum.rec (fun i => (h.isMark_incoming i).map_mul)
      fun k => (h.isMark_outgoing k).map_mul))
    (Sum.rec (fun k => (h.isMark k).isCovered) (Sum.rec (fun i => (h.isMark_incoming i).isCovered)
      fun k => (h.isMark_outgoing k).isCovered)) (by
        rintro (i | i | i) (k | k | k) hik <;> exact h.disjoint_neck hik)
  have hs (i : ι₁ ⊕ ι₂) : {p | p.1 < -1} ⊆ (e i).source := fun p hp => (h.source_incoming i).ge
    ((show p.1 < -1 from hp).trans (neg_lt_zero.2 one_pos))
  have hs' (k : κ₁ ⊕ κ₂) : {p | 1 < p.1} ⊆ (e' k).source := fun p hp => (h.source_outgoing k).ge
    (one_pos.trans (show 1 < p.1 from hp))
  have hc (k : η) := (h1 (.inl k)).1
  have hlate (k : η) : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (lateEnd (c k) p))
      (fun p => n k (-(1 + p.1)⁻¹, p.2)) {p | 1 < p.1} :=
    ((h1 (.inl k)).2.comp (agreesAlong_lateTime (K k)).isPositive).mono fun p hp =>
      (source_lateEnd (h.isCut.source_eq k)).ge (one_pos.trans (show 1 < p.1 from hp))
  have hearly (k : η) : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (earlyEnd (c k) p))
      (fun p => n k ((1 - p.1)⁻¹, p.2)) {p | p.1 < -1} :=
    ((h1 (.inl k)).2.comp (agreesAlong_earlyTime (K k)).isPositive).mono fun p hp =>
      (source_earlyEnd (h.isCut.source_eq k)).ge
        ((show p.1 < -1 from hp).trans (neg_lt_zero.2 one_pos))
  have hin (i : ι₁ ⊕ ι₂) := (h1 (.inr (.inl i))).1
  have hout (k : κ₁ ⊕ κ₂) := (h1 (.inr (.inr k))).1
  have hin' (i : ι₁ ⊕ ι₂) := (h1 (.inr (.inl i))).2.mono (hs i)
  have hout' (k : κ₁ ⊕ κ₂) := (h1 (.inr (.inr k))).2.mono (hs' k)
  exact ⟨F₁, S, hSm, hS, hin, hout, hc, hin', hout', hlate, hearly⟩

/-- **The bordism of an orbifold with necks is a composite** of those of the two parts.  The three
bordisms lie in the orbifold by maps which fit together, with the isomorphisms `S` of the fibres. -/
theorem IsMarkedCut.exists_isComposite_trans [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂]
    [Finite η] [T2Space M] (h : IsMarkedCut F e e' m m' c n U V) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)) (b : _) (b' : _) (a : _) (a₁ : _)
      (a₂ : _) (S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      X.IsComposite L R (a₁.trans a.symm) (a₂.trans a.symm) b b' ∧
      X.IsPart F univ (fun i => e i) (fun k => e' k) m m' a (fun x => S (a x)) ∧
      L.IsPart F U (Sum.rec (fun i => e (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k))
        (Sum.rec (fun i => m (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => m' (.inl k)) fun k p => n k (-(1 + p.1)⁻¹, p.2)) a₁
        (fun x => S (a₁ x)) ∧
      R.IsPart F V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
        (Sum.rec (fun k => e' (.inr k)) fun k => k.elim)
        (Sum.rec (fun i => m (.inr i)) fun k p => n k ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun k => m' (.inr k)) fun k => k.elim) a₂ fun x => S (a₂ x) := by
  obtain ⟨F₁, S, hSm, hS, hin, hout, hc, hin', hout', hlate, hearly⟩ := h.exists_agreesAlong
  have hT := (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive
  obtain ⟨X, L, R, a, a₁, a₂, b, h2, hX, hL, hR⟩ := h.exists_isEmbedded hin hout hc
  exact ⟨X, L, R, _, _, a, a₁, a₂, S, h2,
    hX.isPart hT hSm hS (fun _ => rfl) (fun _ => rfl) hin' hout',
    hL.isPart hT hSm hS (Sum.rec (fun _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun i => hin' (.inl i)) fun k => k.elim)
      (Sum.rec (fun k => hout' (.inl k)) hlate),
    hR.isPart hT hSm hS (Sum.rec (fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) fun k => k.elim) (Sum.rec (fun i => hin' (.inr i)) hearly)
      (Sum.rec (fun k => hout' (.inr k)) fun k => k.elim)⟩

/-- **The bordism of an orbifold with necks is a composite** of those of the two parts. -/
theorem IsMarkedCut.exists_isComposite [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
    [T2Space M] (h : IsMarkedCut F e e' m m' c n U V) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)) (left : _) (right : _) (b : _) (b' : _)
      (a : _) (a₁ : _) (a₂ : _) (S : _) (S₁ : _) (S₂ : _), X.IsComposite L R left right b b' ∧
      X.IsPart F univ (fun i => e i) (fun k => e' k) m m' a S ∧
      L.IsPart F U (Sum.rec (fun i => e (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k))
        (Sum.rec (fun i => m (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => m' (.inl k)) fun k p => n k (-(1 + p.1)⁻¹, p.2)) a₁ S₁ ∧
      R.IsPart F V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
        (Sum.rec (fun k => e' (.inr k)) fun k => k.elim)
        (Sum.rec (fun i => m (.inr i)) fun k p => n k ((1 - p.1)⁻¹, p.2))
        (Sum.rec (fun k => m' (.inr k)) fun k => k.elim) a₂ S₂ := by
  obtain ⟨X, L, R, b, b', a, a₁, a₂, S, h⟩ := h.exists_isComposite_trans
  exact ⟨X, L, R, _, _, b, b', a, a₁, a₂, _, _, _, h⟩

end FurtherProofs.Orbifold
