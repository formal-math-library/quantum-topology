/-
Bordisms over orbifolds which consist of copies of one bordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks

/-!
# Pieces and copies

A bordism may be a piece of another one, with some of its ends.  Parts of a four-orbifold give such
pieces.  A bordism may be the disjoint union of several copies of a bordism from a slice `H` to `H`
and `K`.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.IsPiece L X f f' a S`: pieces.
* `FurtherProofs.Orbifold.Bordism.IsCopies Q L a S`: disjoint unions of copies.

## Main results

* `FurtherProofs.Orbifold.Bordism.exists_isPiece`: **pieces from parts of a four-orbifold**.
* `FurtherProofs.Orbifold.Bordism.IsPart.exists_isCopies`: copies from parts.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

namespace Bordism

variable {ι κ ι' κ' : Type} {P : ι → 𝒮} {P' : κ → 𝒮} {N : ι' → 𝒮} {N' : κ' → 𝒮}

/-- The bordism `L` is a piece of the bordism `X` by the map `a` and the isomorphisms `S` of the
fibres.  Far out its ends are the ends `f` and `f'` of `X`, with the same fibres. -/
structure IsPiece (L : Bordism P P') (X : Bordism N N')
    (f : ∀ i, OpenPartialHomeomorph (ℝ × (datum (P i)).Slice) X.Space)
    (f' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (P' k)).Slice) X.Space)
    (a : OpenPartialHomeomorph L.Space X.Space) (S : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : a.source = univ
  isPositive : L.frame.IsPositive X.frame a
  map_mul (x : L.Space) (p q : ℍ[ℝ]) : S x (p * q) = S x p * S x q
  isCovered : L.bundle.IsCovered X.bundle.toMetricBundle a S
  exists_incoming (i : ι) : ∃ r, ∀ p : ℝ × (datum (P i)).Slice, p.1 < -r →
    a (L.incoming i p) = f i p ∧ S (L.incoming i p) = .refl ℝ ℍ[ℝ]
  exists_outgoing (k : κ) : ∃ r, ∀ p : ℝ × (datum (P' k)).Slice, r < p.1 →
    a (L.outgoing k p) = f' k p ∧ S (L.outgoing k p) = .refl ℝ ℍ[ℝ]

variable {L : Bordism P P'} {X : Bordism N N'}
  {f : ∀ i, OpenPartialHomeomorph (ℝ × (datum (P i)).Slice) X.Space}
  {f' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (P' k)).Slice) X.Space}
  {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}

/-- **Pieces from parts of a four-orbifold.**  If the bordism `X` is a part of a four-orbifold and
this part contains the bordism `L`, then `L` is a piece of `X`. -/
theorem exists_isPiece {U : Set M} {e : ∀ i, ℝ × (datum (N i)).Slice → M}
    {e' : ∀ k, ℝ × (datum (N' k)).Slice → M} {m m'} {a : OpenPartialHomeomorph X.Space M}
    {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : X.IsPart F U e e' m m' a R)
    {b : OpenPartialHomeomorph L.Space M} {S : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hb : b.source = univ)
    (hU : b.target ⊆ U) (hT : L.frame.IsPositive T b) (hS : ∀ x p q, S x (p * q) = S x p * S x q)
    (hF : L.bundle.IsCovered F.toMetricBundle b S)
    (hf : ∀ i, (datum (P i)).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle (f i))
    (hf' : ∀ k, (datum (P' k)).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle (f' k))
    (hs : ∀ i, (f i).source = {p | p.1 < 0}) (hs' : ∀ k, (f' k).source = {p | 0 < p.1})
    (hi : ∀ i, ∃ r, (∀ p : ℝ × (datum (P i)).Slice, p.1 < -r → b (L.incoming i p) = a (f i p)) ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (L.incoming i p)) (fun p => R (f i p))
        {p | p.1 < -r})
    (hk : ∀ k, ∃ r, (∀ p : ℝ × (datum (P' k)).Slice, r < p.1 → b (L.outgoing k p) = a (f' k p)) ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => S (L.outgoing k p)) (fun p => R (f' k p))
        {p | r < p.1}) : ∃ S', L.IsPiece X f f' (b.trans a.symm) S' := by
  choose r hr hu using hi
  choose r' hr' hu' using hk
  have hj {x : L.Space} {y : X.Space} (h1 : b x = a y) : a.symm (b x) = y := by
    rw [h1, a.left_inv (h.source_eq ▸ mem_univ y)]
  have h1 {t r : ℝ} (ht : t < -max r 0) : t < -r ∧ t < 0 :=
    ⟨ht.trans_le (neg_le_neg (le_max_left r 0)), ht.trans_le (neg_nonpos.2 (le_max_right r 0))⟩
  have h2 {t r : ℝ} (ht : max r 0 < t) : r < t ∧ 0 < t := max_lt_iff.1 ht
  obtain ⟨S', hS', hS'', h3⟩ := exists_isCovered (K := Sum.elim P P')
    (f := Sum.rec L.incoming L.outgoing) (f' := Sum.rec f f')
    (s := Sum.rec (fun i => {p | p.1 < -max (r i) 0}) fun k => {p | max (r' k) 0 < p.1}) hF
    h.isCovered hS h.map_mul (Sum.rec L.agreesAlong_incoming L.agreesAlong_outgoing)
    (Sum.rec hf hf') (Sum.rec (fun _ => isOpen_lt continuous_fst continuous_const)
      fun _ => isOpen_lt continuous_const continuous_fst)
    (Sum.rec (fun i p hp => (L.source_incoming i).ge (h1 hp).2)
      fun k p hp => (L.source_outgoing k).ge (h2 hp).2)
    (Sum.rec (fun i p hp => (hs i).ge (h1 hp).2) fun k p hp => (hs' k).ge (h2 hp).2)
    (Sum.rec (fun i p hp => hj (hr i p (h1 hp).1)) fun k p hp => hj (hr' k p (h2 hp).1))
    (Sum.rec (fun i z hz hp => hu i z hz (h1 hp).1) fun k z hz hp => hu' k z hz (h2 hp).1)
  exact ⟨S', eq_univ_of_forall fun x =>
      ⟨hb.ge trivial, h.target_eq.ge (hU (b.map_source (hb.ge trivial)))⟩,
    hT.trans h.isPositive.symm, hS', hS'',
    fun i => ⟨_, fun p hp => ⟨hj (hr i p (h1 hp).1), h3 (.inl i) p hp⟩⟩,
    fun k => ⟨_, fun p hp => ⟨hj (hr' k p (h2 hp).1), h3 (.inr k) p hp⟩⟩⟩

end Bordism

/-- The bordism `Q` is the disjoint union of copies of the bordism `L`, which goes from `H` to `H`
and `K`.  The copies lie in `Q` by the maps `a i` and the isomorphisms `S i` of the fibres. -/
structure Bordism.IsCopies {I : Type} {H K : 𝒮}
    (Q : Bordism (Sum.elim (fun _ : I => H) noSlice) (Sum.elim (fun _ : I => H) fun _ : I => K))
    (L : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => K))
    (a : I → OpenPartialHomeomorph L.Space Q.Space) (S : I → L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Prop where
  isPiece (i : I) : L.IsPiece Q (Sum.rec (fun _ => Q.incoming (.inl i)) fun k => k.elim)
    (Sum.rec (fun _ => Q.outgoing (.inl i)) fun _ => Q.outgoing (.inr i)) (a i) (S i)
  disjoint : Pairwise fun i j => Disjoint (a i).target (a j).target
  iUnion_target : ⋃ i, (a i).target = univ

/-- **A part of a four-orbifold** consists of copies of `L` if `L` is each of its pieces. -/
theorem Bordism.IsPart.exists_isCopies {M : Type} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {F : QuaternionBundle T} {I : Type} {H K : 𝒮}
    {Q : Bordism (Sum.elim (fun _ : I => H) noSlice) (Sum.elim (fun _ : I => H) fun _ : I => K)}
    {U : Set M} {e e' m m' a R} (h : Q.IsPart F U e e' m m' a R)
    {L : Bordism (Sum.elim (fun _ : Unit => H) noSlice)
      (Sum.elim (fun _ : Unit => H) fun _ : Unit => K)} {V : I → Set M}
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) (hU : ⋃ i, V i = U)
    {b : I → OpenPartialHomeomorph L.Space M} {S : I → L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hL : ∀ i, L.IsPart F (V i) (Sum.rec (fun _ => e (.inl i)) fun k => k.elim)
      (Sum.rec (fun _ => e' (.inl i)) fun _ => e' (.inr i))
      (Sum.rec (fun _ => m (.inl i)) fun k => k.elim)
      (Sum.rec (fun _ => m' (.inl i)) fun _ => m' (.inr i)) (b i) (S i)) :
    ∃ S', Q.IsCopies L (fun i => (b i).trans a.symm) S' := by
  have h1 (i : I) := Bordism.exists_isPiece h (hL i).source_eq
    ((hL i).target_eq.trans_subset (hU ▸ subset_iUnion V i)) (hL i).isPositive (hL i).map_mul
    (hL i).isCovered (f := Sum.rec (fun _ => Q.incoming (.inl i)) fun k => k.elim)
    (f' := Sum.rec (fun _ => Q.outgoing (.inl i)) fun _ => Q.outgoing (.inr i))
    (Sum.rec (fun _ => Q.agreesAlong_incoming (.inl i)) fun k => k.elim)
    (Sum.rec (fun _ => Q.agreesAlong_outgoing (.inl i)) fun _ => Q.agreesAlong_outgoing (.inr i))
    (Sum.rec (fun _ => Q.source_incoming (.inl i)) fun k => k.elim)
    (Sum.rec (fun _ => Q.source_outgoing (.inl i)) fun _ => Q.source_outgoing (.inr i))
    (Sum.rec (fun x => ⟨1, fun p hp => ((hL i).incoming (.inl x) p hp).trans
      (h.incoming (.inl i) p hp).symm, fun z hz hp => ((hL i).eqOn_incoming (.inl x) z hz hp).trans
        (h.eqOn_incoming (.inl i) z hz hp).symm⟩) fun k => k.elim)
    (Sum.rec (fun x => ⟨1, fun p hp => ((hL i).outgoing (.inl x) p hp).trans
      (h.outgoing (.inl i) p hp).symm, fun z hz hp => ((hL i).eqOn_outgoing (.inl x) z hz hp).trans
        (h.eqOn_outgoing (.inl i) z hz hp).symm⟩) fun x => ⟨1, fun p hp =>
          ((hL i).outgoing (.inr x) p hp).trans (h.outgoing (.inr i) p hp).symm, fun z hz hp =>
            ((hL i).eqOn_outgoing (.inr x) z hz hp).trans (h.eqOn_outgoing (.inr i) z hz hp).symm⟩)
  choose S' hS' using h1
  refine ⟨S', hS', fun i j hij => ?_, eq_univ_of_forall fun x => ?_⟩
  · have h2 := hd hij
    simp only [← (hL _).target_eq] at h2
    exact (h2.preimage a).mono inter_subset_right inter_subset_right
  · obtain ⟨i, hi⟩ := mem_iUnion.1
      (hU.ge (h.target_eq.le (a.map_source (h.source_eq.ge (mem_univ x)))))
    exact mem_iUnion.2 ⟨i, h.source_eq.ge trivial, (hL i).target_eq.ge hi⟩

end FurtherProofs.Orbifold
