/-
Parts of unions of manifolds along their common boundary.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Part
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.DiagonalDominance

/-!
# Parts of a union

Locally constant functions on two `S`-manifolds with the same restriction to `S` give one on their
union, and the parts of the union are the unions of the parts.  A function of closed manifolds which
is additive for disjoint unions is the sum of its values on the parts.

## Main results

* `UniversalPairing.exists_locallyConstant_union`: the function on the union.
* `UniversalPairing.part_isUnion`: the parts of a union are unions.
* `UniversalPairing.additive_eq_sum`: additive functions.
* `UniversalPairing.additive_unionClass_eq_sum`: the same for a union.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {κ : Type*}

section Closed

variable {n : ℕ} (X : ClosedOrientedManifold n)

/-- The inclusion of an open subset in a larger one is a local diffeomorphism that preserves
orientation. -/
theorem isLocalDiffeomorph_inclusion {U W : Opens X.carrier} (h : U ≤ W) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Opens.inclusion h) ∧
      (X.orientation.restrictOpens U).Preserves (X.orientation.restrictOpens W)
        (Opens.inclusion h) := by
  have hloc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Opens.inclusion h) := fun u =>
    IsLocalDiffeomorphAt.of_comp_left (continuous_inclusion h).continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val W _) (Manifold.isLocalDiffeomorph_subtype_val U u)
  exact ⟨hloc, Manifold.Orientation.preserves_restrictOpens_of_comp (j := id) (fun _ => rfl)
    (hloc.mdifferentiable (by simp)) (fun _ _ => mdifferentiableAt_id)
    fun x _ => X.orientation.preservesAt_id x⟩

/-- An open and closed subset which consists of two disjoint ones is their disjoint union. -/
theorem mk_restrictOpens_eq_disjointUnion {U V W : Opens X.carrier}
    (hU : IsClosed (U : Set X.carrier)) (hV : IsClosed (V : Set X.carrier))
    (hW : IsClosed (W : Set X.carrier)) (hd : Disjoint (U : Set X.carrier) V)
    (h : (W : Set X.carrier) = (U : Set X.carrier) ∪ V) :
    DiffeoClass.mk (X.restrictOpens W hW) =
      (DiffeoClass.mk (X.restrictOpens U hU)).disjointUnion
        (DiffeoClass.mk (X.restrictOpens V hV)) := by
  refine DiffeoClass.componentCount_injective ?_
  rw [DiffeoClass.componentCount_disjointUnion]
  have hUW : U ≤ W := fun z hz => h.symm.subset (Or.inl hz)
  have hVW : V ≤ W := fun z hz => h.symm.subset (Or.inr hz)
  exact ClosedOrientedManifold.componentCount_eq_add
    (A := X.restrictOpens U hU) (B := X.restrictOpens V hV) (M := X.restrictOpens W hW)
    (isLocalDiffeomorph_inclusion X hUW).1 (inclusion_injective hUW)
    (isLocalDiffeomorph_inclusion X hUW).2 (isLocalDiffeomorph_inclusion X hVW).1
    (inclusion_injective hVW) (isLocalDiffeomorph_inclusion X hVW).2
    (disjoint_left.2 fun _ ⟨u, hu⟩ ⟨v, hv⟩ => disjoint_left.1 hd u.2
      (congrArg Subtype.val (hv.trans hu.symm) ▸ v.2))
    (eq_univ_of_forall fun w : W => (h.subset w.2).imp (fun hw => ⟨⟨w, hw⟩, rfl⟩)
      fun hw => ⟨⟨w, hw⟩, rfl⟩)

/-- A manifold without points is the empty one. -/
theorem mk_eq_mk_empty [IsEmpty X.carrier] :
    DiffeoClass.mk X = DiffeoClass.mk (ClosedOrientedManifold.empty n) :=
  DiffeoClass.componentCount_injective <|
    ClosedOrientedManifold.componentCount_of_isEmpty.trans
      (ClosedOrientedManifold.componentCount_of_isEmpty (M := .empty n)).symm

/-- **An additive function of closed manifolds is the sum of its values on the parts.** -/
theorem additive_eq_sum [Fintype κ] {M : Type*} [AddCommMonoid M] {F : DiffeoClass n → M}
    (h0 : F (DiffeoClass.mk (.empty n)) = 0) (hF : ∀ P Q, F (P.disjointUnion Q) = F P + F Q)
    (x : LocallyConstant X.carrier κ) :
    F (DiffeoClass.mk X) = ∑ k, F (DiffeoClass.mk (closedPart X x k)) := by
  classical
  let W : Finset κ → Opens X.carrier := fun t =>
    ⟨x ⁻¹' (t : Set κ), x.isLocallyConstant _⟩
  have hW : ∀ t, IsClosed (W t : Set X.carrier) := fun t =>
    ⟨x.isLocallyConstant (t : Set κ)ᶜ⟩
  have key : ∀ t : Finset κ, F (DiffeoClass.mk (X.restrictOpens (W t) (hW t))) =
      ∑ k ∈ t, F (DiffeoClass.mk (closedPart X x k)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have : IsEmpty (X.restrictOpens (W ∅) (hW ∅)).carrier :=
        ⟨fun z : W ∅ => Finset.notMem_empty _ z.2⟩
      rw [mk_eq_mk_empty, h0, Finset.sum_empty]
    | insert k t hk ih =>
      rw [Finset.sum_insert hk, ← ih, ← hF]
      refine congrArg F (mk_restrictOpens_eq_disjointUnion X _ _ _ ?_ ?_)
      · exact disjoint_left.2 fun z (hz : x z = k) hz' => hk (hz ▸ hz')
      · ext z
        exact Finset.mem_insert
  have hbij : Bijective (Subtype.val : W Finset.univ → X.carrier) :=
    ⟨Subtype.val_injective, fun z => ⟨⟨z, Finset.mem_univ _⟩, rfl⟩⟩
  have hX : DiffeoClass.mk (X.restrictOpens _ (hW Finset.univ)) = DiffeoClass.mk X :=
    DiffeoClass.mk_eq_mk.2
      ⟨(Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _).diffeomorphOfBijective hbij,
        X.orientation.restrictOpens_preserves _⟩
  rw [← key, hX]

end Closed

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S}
  {a : LocallyConstant A.carrier κ} {b : LocallyConstant B.carrier κ}
  {s : LocallyConstant S.carrier κ}

/-- Along a collar a locally constant function has the value of the boundary. -/
theorem apply_collar (ha : ∀ p, a (A.boundaryMap p) = s p)
    {c : EuclideanHalfSpace 1 × S.carrier → A.carrier} (hc : A.IsCollar c)
    (q : EuclideanHalfSpace 1 × S.carrier) : a (c q) = s q.2 := by
  have h := (a.comap ⟨fun t => c (t, q.2), hc.1.contMDiff.continuous.comp
    (by fun_prop)⟩).apply_eq_of_preconnectedSpace q.1 (Manifold.halfLineMk 0)
  exact h.trans ((congrArg a (hc.2.2 q.2)).trans (ha q.2))

/-- A map which agrees with a local diffeomorphism after the inclusion of open parts on both sides
is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H' W] {T : Opens S.carrier} {U : Opens W} {f : P × S.carrier → W} {g : P × T → U}
    (h : ∀ q, (g q : W) = f (q.1, q.2)) {q : P × T}
    (hf : IsLocalDiffeomorphAt (I.prod (𝓡 m)) J ∞ f (q.1, q.2)) :
    IsLocalDiffeomorphAt (I.prod (𝓡 m)) J ∞ g q := by
  have hcomp : (Subtype.val : U → W) ∘ g = f ∘ Prod.map id (Subtype.val : T → S.carrier) :=
    funext h
  have h1 : IsLocalDiffeomorphAt (I.prod (𝓡 m)) J ∞ ((Subtype.val : U → W) ∘ g) q := by
    rw [hcomp]
    exact ((Diffeomorph.refl I P ∞).isLocalDiffeomorph q.1).prodMap
      (Manifold.isLocalDiffeomorph_subtype_val T q.2) |>.comp J W hf
  exact IsLocalDiffeomorphAt.of_comp_left
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt)
    (Manifold.isLocalDiffeomorph_subtype_val U (g q)) h1

variable {X : ClosedOrientedManifold (m + 1)} {c : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {d : EuclideanHalfSpace 1 × S.carrier → B.carrier} {i : A.carrier → X.carrier}
  {j : B.carrier → X.carrier}

/-- Locally constant functions on two `S`-manifolds with the same restriction to `S` fit together
on a union. -/
theorem exists_locallyConstant_union (ha : ∀ p, a (A.boundaryMap p) = s p)
    (hb : ∀ p, b (B.boundaryMap p) = s p) (h : A.IsUnionAlong B c d X i j) :
    ∃ x : LocallyConstant X.carrier κ, (∀ u, x (i u) = a u) ∧ ∀ v, x (j v) = b v := by
  obtain ⟨-, -, hi, hj, hi', hj', hcov, hmeet, -⟩ := h
  let q : A.carrier ⊕ B.carrier → X.carrier := Sum.elim i j
  have hq : Surjective q := range_eq_univ.1 ((Sum.elim_range i j).trans hcov)
  have hqc : Continuous q := hi.continuous.sumElim hj.continuous
  have hquot : Topology.IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hq
  let g : X.carrier → κ := fun z => Sum.elim a b (surjInv hq z)
  have hab : ∀ u v, i u = j v → a u = b v := fun u v huv => by
    obtain ⟨p, rfl, rfl⟩ := (hmeet u v).1 huv
    exact (ha p).trans (hb p).symm
  have hgq : g ∘ q = Sum.elim a b := funext fun w => by
    have hw : q (surjInv hq (q w)) = q w := surjInv_eq hq _
    change Sum.elim a b (surjInv hq (q w)) = _
    generalize surjInv hq (q w) = w' at hw
    rcases w' with u | v <;> rcases w with u' | v'
    exacts [congrArg a (hi' hw), hab _ _ hw, (hab _ _ hw.symm).symm, congrArg b (hj' hw)]
  let : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  refine ⟨⟨g, (IsLocallyConstant.iff_continuous g).2 (hquot.continuous_iff.2 ?_)⟩,
    fun u => congrFun hgq (Sum.inl u), fun v => congrFun hgq (Sum.inr v)⟩
  rw [hgq]
  exact a.continuous.sumElim b.continuous

/-- **The parts of a union are the unions of the parts.** -/
theorem part_isUnion (ha : ∀ p, a (A.boundaryMap p) = s p) (hb : ∀ p, b (B.boundaryMap p) = s p)
    (h : A.IsUnionAlong B c d X i j) {x : LocallyConstant X.carrier κ} (hx : ∀ u, x (i u) = a u)
    (hx' : ∀ v, x (j v) = b v) (k : κ) :
    (part A a s ha k).IsUnion (part B b s hb k) (closedPart X x k) := by
  obtain ⟨hc, hd, hi, hj, hi', hj', hcov, hmeet, hio, hjo, hij⟩ := h
  have hcs := apply_collar ha hc
  have hds := apply_collar hb hd
  let c' : EuclideanHalfSpace 1 × fibreOpens s k → fibreOpens a k :=
    fun q => ⟨c (q.1, q.2), (hcs _).trans q.2.2⟩
  let d' : EuclideanHalfSpace 1 × fibreOpens s k → fibreOpens b k :=
    fun q => ⟨d (q.1, q.2), (hds _).trans q.2.2⟩
  let i' : fibreOpens a k → fibreOpens x k := fun u => ⟨i u, (hx u).trans u.2⟩
  let j' : fibreOpens b k → fibreOpens x k := fun v => ⟨j v, (hx' v).trans v.2⟩
  have hcol : ∀ (C : SigmaManifold S) (e : LocallyConstant C.carrier κ)
      (he : ∀ p, e (C.boundaryMap p) = s p) (w : EuclideanHalfSpace 1 × S.carrier → C.carrier)
      (hw : C.IsCollar w),
      (part C e s he k).IsCollar fun q : EuclideanHalfSpace 1 × fibreOpens s k =>
        (⟨w (q.1, q.2), (apply_collar he hw _).trans q.2.2⟩ : fibreOpens e k) :=
    fun C e he w hw => ⟨fun q => isLocalDiffeomorphAt_part (f := w) (fun _ => rfl) (hw.1 _),
      fun q q' hq => by
        have h1 := hw.2.1 (congrArg Subtype.val hq)
        exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2),
      fun p => Subtype.ext (hw.2.2 _)⟩
  refine ⟨c', d', i', j', hcol A a ha c hc, hcol B b hb d hd,
    (ContMDiff.subtypeVal_comp_iff (fibreOpens x k) i').1 (hi.comp contMDiff_subtype_val),
    (ContMDiff.subtypeVal_comp_iff (fibreOpens x k) j').1 (hj.comp contMDiff_subtype_val),
    fun u u' hu => Subtype.ext (hi' (congrArg Subtype.val hu)),
    fun v v' hv => Subtype.ext (hj' (congrArg Subtype.val hv)), ?_, fun u v => ?_, ?_, ?_,
    fun p => ?_⟩
  · refine eq_univ_of_forall fun z : fibreOpens x k => ?_
    rcases hcov.symm.subset (mem_univ z.1) with ⟨u, hu⟩ | ⟨v, hv⟩
    · exact Or.inl ⟨⟨u, (hx u).symm.trans ((congrArg x hu).trans z.2)⟩, Subtype.ext hu⟩
    · exact Or.inr ⟨⟨v, (hx' v).symm.trans ((congrArg x hv).trans z.2)⟩, Subtype.ext hv⟩
  · refine Subtype.ext_iff.trans ((hmeet u.1 v.1).trans ⟨?_, ?_⟩)
    · rintro ⟨p, hu, hv⟩
      exact ⟨⟨p, (ha p).symm.trans ((congrArg a hu.symm).trans u.2)⟩, Subtype.ext hu,
        Subtype.ext hv⟩
    · rintro ⟨p, hu, hv⟩
      exact ⟨p.1, congrArg Subtype.val hu, congrArg Subtype.val hv⟩
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp (j := i) (fun _ => rfl)
      (fun u => ((ContMDiff.subtypeVal_comp_iff (fibreOpens x k) i').1
        (hi.comp contMDiff_subtype_val) u).mdifferentiableAt (by simp))
      (fun u _ => hi.mdifferentiable (by simp) u) fun u _ => hio u
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp (o' := -X.orientation) (j := j)
      (fun _ => rfl) (fun v => ((ContMDiff.subtypeVal_comp_iff (fibreOpens x k) j').1
        (hj.comp contMDiff_subtype_val) v).mdifferentiableAt (by simp))
      (fun v _ => hj.mdifferentiable (by simp) v) fun v _ => hjo v
  · exact isLocalDiffeomorphAt_part (f := SigmaManifold.unionBicollar c d i j)
      (fun q => apply_ite Subtype.val _ _ _) (hij p.1)

/-- **An additive function of a union is the sum of its values on the unions of the parts.** -/
theorem additive_unionClass_eq_sum [Fintype κ] {M : Type*} [AddCommMonoid M]
    {F : DiffeoClass (m + 1) → M} (h0 : F (DiffeoClass.mk (.empty (m + 1))) = 0)
    (hF : ∀ P Q, F (P.disjointUnion Q) = F P + F Q) (ha : ∀ p, a (A.boundaryMap p) = s p)
    (hb : ∀ p, b (B.boundaryMap p) = s p) :
    F (unionClass (.mk A) (.mk B)) =
      ∑ k, F (unionClass (.mk (part A a s ha k)) (.mk (part B b s hb k))) := by
  obtain ⟨X, c, d, i, j, hX⟩ := SigmaManifold.exists_isUnion A B
  obtain ⟨x, hx, hx'⟩ := exists_locallyConstant_union ha hb hX
  rw [unionClass_mk ⟨c, d, i, j, hX⟩, additive_eq_sum X h0 hF x]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg F (unionClass_mk (part_isUnion ha hb hX hx hx' k)).symm

end UniversalPairing
