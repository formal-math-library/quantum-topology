/-
Standard cobordisms as four-orbifolds with ends and a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Datum
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StandardCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticMetric
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticPerturbation

/-!
# The static part of a standard cobordism

The standard cobordism from a closed three-orbifold to its crossing has a metric and a connection
which are products on its ends and on the static part.  The slices of the ends are the components of
these two orbifolds.  A perturbation of one component which only depends on the connection on a
closed part away from the collars is the same at all times.

## Main definitions

* `FurtherProofs.Orbifold.Join.staticEnds`, `FurtherProofs.Orbifold.Join.staticMaps`: the two
  ends of the static part.

## Main results

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_hasStaticPart_of_components`
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_hasStaticPart`: a connected orbifold at
  the incoming end.
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_hasStaticPart_reverse`: the cobordism
  back to it.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Join

open Bordism (endSign)

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {κ : Type} {N : κ → SliceDatum I} {Y : Type} [TopologicalSpace Y] {M : Type} [TopologicalSpace M]
  {e : OpenPartialHomeomorph (ℝ × Y) M} {p : ∀ l, OpenPartialHomeomorph (N l).Slice Y}

/-- The part of an end over a component. -/
private def partMap (e : OpenPartialHomeomorph (ℝ × Y) M)
    (p : ∀ l, OpenPartialHomeomorph (N l).Slice Y) (l : κ) :
    OpenPartialHomeomorph (ℝ × (N l).Slice) M :=
  ((OpenPartialHomeomorph.refl ℝ).prod (p l)).trans e

variable {c : ℝ} (he : ∀ q, q ∈ e.source ↔ 0 < c * q.1) (hp : ∀ l, (p l).source = univ)
include hp

private theorem image_partMap (l : κ) (s : Set ℝ) : partMap e p l '' {q | c * q.1 ∈ s} =
    e '' ({q | c * q.1 ∈ s} ∩ {q | q.2 ∈ (p l).target}) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1, p l q.2), ⟨hq, (p l).map_source (hp l ▸ mem_univ q.2)⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1, (p l).symm q.2), hq.1, congrArg e (Prod.ext rfl ((p l).right_inv hq.2))⟩

include he

private theorem mem_source_partMap (l : κ) (q) : q ∈ (partMap e p l).source ↔ 0 < c * q.1 := by
  rw [partMap, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source, hp]
  exact ⟨fun h1 => (he _).1 h1.2, fun h1 => ⟨⟨mem_univ _, mem_univ _⟩, (he _).2 h1⟩⟩

private theorem target_partMap (l : κ) :
    (partMap e p l).target = e '' (e.source ∩ {q | q.2 ∈ (p l).target}) := by
  rw [← OpenPartialHomeomorph.image_source_eq_target, ext he]
  exact (congrArg _ (ext (mem_source_partMap he hp l))).trans (image_partMap hp l (Ioi 0))

variable (hpd : Pairwise (onFun Disjoint fun l => (p l).target)) (hpu : ⋃ l, (p l).target = univ)
include hpd

private theorem disjoint_partMap : Pairwise (onFun Disjoint fun l => (partMap e p l).target) := by
  intro l l' hl
  rw [onFun, target_partMap he hp, target_partMap he hp]
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq'⟩
  obtain rfl := e.injOn hq'.1 hq.1 hqq'
  exact disjoint_left.1 (hpd hl) hq.2 hq'.2

include hpu

private theorem isClosed_image_partMap (hc : IsClosed (e '' {q | 1 ≤ c * q.1})) (l : κ) :
    IsClosed (partMap e p l '' {q | 1 ≤ c * q.1}) := by
  have h1 : IsOpen (p l).targetᶜ := by
    convert isOpen_iUnion fun l' : {l' // l' ≠ l} => (p l').open_target using 1
    refine compl_unique ?_ ?_
    · exact disjoint_iff_inter_eq_empty.1 (disjoint_iUnion_right.2 fun l' => hpd l'.2.symm)
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨l', hl'⟩ := mem_iUnion.1 (hpu.ge (mem_univ x))
      by_cases h1 : l' = l
      exacts [.inl (h1 ▸ hl'), .inr (mem_iUnion.2 ⟨⟨l', h1⟩, hl'⟩)]
  have hq {q : ℝ × Y} (hq : 1 ≤ c * q.1) : q ∈ e.source := (he q).2 (one_pos.trans_le hq)
  have h2 : partMap e p l '' {q | 1 ≤ c * q.1} =
      e '' {q | 1 ≤ c * q.1} ∩ (e '' (e.source ∩ {q | q.2 ∈ (p l).targetᶜ}))ᶜ := by
    refine (image_partMap hp l (Ici 1)).trans ?_
    ext x
    constructor
    · rintro ⟨q, hq', rfl⟩
      refine ⟨⟨q, hq'.1, rfl⟩, ?_⟩
      rintro ⟨q', hq'', h4⟩
      obtain rfl := e.injOn hq''.1 (hq hq'.1) h4
      exact hq''.2 hq'.2
    · rintro ⟨⟨q, hq', rfl⟩, h4⟩
      exact ⟨q, ⟨hq', not_not.1 fun h5 => h4 ⟨q, ⟨hq hq', h5⟩, rfl⟩⟩, rfl⟩
  rw [h2]
  exact hc.inter (e.isOpen_image_of_subset_source
    (e.open_source.inter (h1.preimage continuous_snd)) inter_subset_left).isClosed_compl

omit he hpd in
private theorem iUnion_image_partMap (r : ℝ) :
    ⋃ l, partMap e p l '' {q | r < c * q.1} = e '' {q | r < c * q.1} := by
  refine (iUnion_congr fun l => image_partMap hp l (Ioi r)).trans ?_
  rw [← image_iUnion, ← inter_iUnion]
  refine congrArg (e '' ·) (inter_eq_left.2 fun q _ => ?_)
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hpu.ge (mem_univ q.2))
  exact mem_iUnion.2 ⟨l, hl⟩

end End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : SliceDatum I} {ι κ : Type} {N : ι → SliceDatum I} {N' : κ → SliceDatum I} {l : ι} {l' : κ}

/-- The ends of the static part: the incoming end `l` and the outgoing end `l'`. -/
def staticEnds (l : ι) (l' : κ) : Bool → ι ⊕ κ
  | false => .inl l
  | true => .inr l'

/-- The static part on the slices of its two ends. -/
def staticMaps (i : OpenPartialHomeomorph Y.Slice (N l).Slice)
    (i' : OpenPartialHomeomorph Y.Slice (N' l').Slice) : ∀ b,
    OpenPartialHomeomorph Y.Slice (Sum.elim N N' (staticEnds l l' b)).Slice
  | false => i
  | true => i'

/-- The ends of the static part if the incoming end is connected. -/
def staticEnd (l' : κ) : Bool → Unit ⊕ κ :=
  staticEnds () l'

/-- The static part on the slices of its ends if it is part of the incoming one. -/
def staticMap (i : OpenPartialHomeomorph Y.Slice (N' l').Slice) (b : Bool) :
    OpenPartialHomeomorph Y.Slice (Sum.elim (fun _ : Unit => Y) N' (staticEnd l' b)).Slice :=
  staticMaps (.refl Y.Slice) i b

variable {X X' : Type} [TopologicalSpace X] [OrbifoldSpace I X] [TopologicalSpace X']
  [OrbifoldSpace I X'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S : Type} [TopologicalSpace S] [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄]
  {I₄ : ModelWithCorners ℝ E₄ H₄} {M : Type} [TopologicalSpace M] [OrbifoldSpace I₄ M]
  {T : MetricFrame I X 3} {T' : MetricFrame I X' 3} {TS : MetricFrame I' S 2}
  {TM : MetricFrame I₄ M 4} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₄ : QuaternionBundle TM}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) X} {v : Bool → OpenPartialHomeomorph (ℝ × S) X'}
  {Ψ : X ≃ X'} {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × X) M}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) M} {a : OpenPartialHomeomorph (ℝ × X) M}
  {d : OpenPartialHomeomorph (ℝ × X') M} {p : ∀ l, OpenPartialHomeomorph (N l).Slice X}
  {p' : ∀ l, OpenPartialHomeomorph (N' l).Slice X'}

/-- The ends of the standard cobordism, one for each component. -/
private def endMap (a : OpenPartialHomeomorph (ℝ × X) M) (d : OpenPartialHomeomorph (ℝ × X') M)
    (p : ∀ l, OpenPartialHomeomorph (N l).Slice X)
    (p' : ∀ l, OpenPartialHomeomorph (N' l).Slice X') :
    ∀ l, OpenPartialHomeomorph (ℝ × (Sum.elim N N' l).Slice) M
  | .inl l => partMap a p l
  | .inr l => partMap d p' l

private theorem agreesAlong_partMap {e : OpenPartialHomeomorph (ℝ × X) M}
    (he : F.cylinder.AgreesAlong F₄.toMetricBundle e)
    (hpF : ∀ l, (N l).bundle.AgreesAlong F.toMetricBundle (p l)) (l : ι) :
    (N l).bundle.cylinder.AgreesAlong F₄.toMetricBundle (partMap e p l) :=
  ((hpF l).prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ => by
    show 0 < deriv id t
    simp).trans he

namespace IsStandardCobordism

variable [MeasurableSpace E₄] [BorelSpace E₄] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [I.Boundaryless] [I₄.Boundaryless] [Finite ι] [Finite κ]

/-- **The static part of a standard cobordism** between orbifolds with the components `N` and `N'`.
The slice `Y` is part of the component `l` and part of the component `l'`, by the maps `i` and `i'`.
Its term is carried to them.  The other components have the term zero. -/
theorem exists_hasStaticPart_of_components (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
    (hp : ∀ l, (p l).source = univ) (hpd : Pairwise (onFun Disjoint fun l => (p l).target))
    (hpu : ⋃ l, (p l).target = univ)
    (hpF : ∀ l, (N l).bundle.AgreesAlong F.toMetricBundle (p l))
    (hp' : ∀ l, (p' l).source = univ) (hpd' : Pairwise (onFun Disjoint fun l => (p' l).target))
    (hpu' : ⋃ l, (p' l).target = univ)
    (hpF' : ∀ l, (N' l).bundle.AgreesAlong F'.toMetricBundle (p' l))
    {ψ : OpenPartialHomeomorph Y.Slice X} (hψ : Y.bundle.AgreesAlong F.toMetricBundle ψ)
    (hψu : ∀ y ∈ ψ.source, ∀ b s, u b (0, s) ≠ ψ y)
    {i : OpenPartialHomeomorph Y.Slice (N l).Slice}
    (hi : Y.bundle.IsIdentification (N l).bundle.toMetricBundle i) (hψi : ψ.source ⊆ i.source)
    (hip : ∀ y ∈ ψ.source, p l (i y) = ψ y)
    {i' : OpenPartialHomeomorph Y.Slice (N' l').Slice}
    (hi' : Y.bundle.IsIdentification (N' l').bundle.toMetricBundle i') (hψi' : ψ.source ⊆ i'.source)
    (hip' : ∀ y ∈ ψ.source, p' l' (i' y) = Ψ (ψ y))
    {O K : Set Y.Slice} (hO : IsOpen O) (hKO : K ⊆ O) (hOψ : closure O ⊆ ψ.source)
    (hK : Y.term.IsCarried (N l).term i K) (hK' : Y.term.IsCarried (N' l').term i' K)
    (h0 : ∀ r ≠ l, ∀ A, (N r).bundle.IsConnection A →
      (N r).term.function A = 0 ∧ (N r).term.toFun A = 0)
    (h0' : ∀ r ≠ l', ∀ A, (N' r).bundle.IsConnection A →
      (N' r).term.function A = 0 ∧ (N' r).term.toFun A = 0) :
    ∃ (T₁ : MetricFrame I₄ M 4) (F₁ : QuaternionBundle T₁)
      (W : F₁.Ends (Sum.elim N N') (endSign ι κ)) (P : Perturbation F₁)
      (j₁ : OpenPartialHomeomorph (ℝ × Y.Slice) M) (γ : ℝ → ℝ) (r : ℝ),
      F₄.AgreesAlong F₁.toMetricBundle (.refl M) ∧
      W.HasStaticPart P.toFun Y j₁ O K (staticEnds l l') (fun b => staticMaps i i' b) ∧
      (∃ R, P.IsLocalOver fun x => max R (W.time x)) ∧
      (∀ l, (W.toEnd l).IsSliceTermAfter P.toFun 0) ∧
      ContDiff ℝ ∞ γ ∧ (∀ t, 0 < deriv γ t) ∧ range γ = univ ∧
      (∀ t y, j₁ (t, y) = j (γ t, ψ y)) ∧ 0 ≤ r ∧
      (∀ l t y, t < 0 → (W.endAt (.inl l)).map (t, y) = a (t - r, p l y)) ∧
      ∀ l t y, 0 < t → (W.endAt (.inr l)).map (t, y) = d (t + r, p' l y) := by
  have hl (b : Bool) : endSign ι κ (staticEnds l l' b) = cond b 1 (-1) := by cases b <;> rfl
  have ha (q : ℝ × X) : q ∈ a.source ↔ 0 < -1 * q.1 := by
    rw [h.source_incoming, neg_one_mul, neg_pos]
    exact and_iff_left (mem_univ q.2)
  have hd (q : ℝ × X') : q ∈ d.source ↔ 0 < 1 * q.1 := by
    rw [h.source_outgoing, one_mul]
    exact and_iff_left (mem_univ q.2)
  have ha1 (r : ℝ) : {q : ℝ × X | r < -1 * q.1} = {q | q.1 < -r} := ext fun q => by
    rw [mem_ofPred, mem_ofPred, neg_one_mul, lt_neg]
  have hd1 (r : ℝ) : {q : ℝ × X' | r < 1 * q.1} = {q | r < q.1} := ext fun q => by
    rw [mem_ofPred, mem_ofPred, one_mul]
  obtain ⟨T₁, F₁, W, O₁, j₁, γ, r, hF₁, -, hO₁, -, hjs, hj, hγ, hγ', hγr, hjγ, hij, hj0, -, hr,
      hW⟩ := QuaternionBundle.exists_staticEnds (F := F₄) (ε := endSign ι κ)
    (e := endMap a d p p') (by
      rintro (l | l)
      exacts [neg_mul_neg (1 : ℝ) 1 |>.trans (one_mul 1), one_mul 1]) (by
      rintro (l | l)
      exacts [mem_source_partMap ha hp l, mem_source_partMap hd hp' l]) (by
      rintro (l | l)
      exacts [agreesAlong_partMap h.agreesAlong_incoming hpF l,
        agreesAlong_partMap h.agreesAlong_outgoing hpF' l]) (by
      rintro (l | l)
      · refine isClosed_image_partMap ha hp hpd hpu ?_ l
        refine (congrArg (fun s => IsClosed (a '' s)) (ext fun q => ?_)).mpr h.isClosed_incoming
        rw [mem_ofPred, mem_ofPred, neg_one_mul, le_neg]
      · refine isClosed_image_partMap hd hp' hpd' hpu' ?_ l
        simpa only [one_mul] using h.isClosed_outgoing) (by
      have h1 (l : ι) (l' : κ) : Disjoint (partMap a p l).target (partMap d p' l').target :=
        h.disjoint.mono inter_subset_left inter_subset_left
      rintro (l | l) (l' | l') hl
      exacts [disjoint_partMap ha hp hpd fun h => hl (congrArg _ h), h1 l l', (h1 l' l).symm,
        disjoint_partMap hd hp' hpd' fun h => hl (congrArg _ h)]) (fun r hr => by
      refine (congrArg (fun s => IsCompact sᶜ) (iUnion_sum.trans (congrArg₂ (· ∪ ·)
        ((iUnion_image_partMap (e := a) hp hpu r).trans (congrArg _ (ha1 r)))
        ((iUnion_image_partMap (e := d) hp' hpu' r).trans (congrArg _ (hd1 r)))))).mpr
          (h.isCompact hr))
    (j := ((OpenPartialHomeomorph.refl ℝ).prod ψ).trans j) (ext fun q =>
      ⟨fun hq => ⟨mem_univ _, hq.1.2⟩, fun hq => ⟨⟨mem_univ _, hq.2⟩,
        h.isCobordism.source_left.ge (hψu q.2 hq.2)⟩⟩)
    ((hψ.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ => by
      show 0 < deriv id t
      simp).trans h.agreesAlong) hl (i := staticMaps i i') (by
      rintro (_ | _)
      exacts [hψi, hψi']) (by
      rintro (_ | _)
      exacts [hi, hi']) (by
      rintro (_ | _) t y hy ht
      · have ht' : 0 < -1 * t := ht
        exact (congrArg (fun z => a (t, z)) (hip y hy)).trans
          (h.incoming_apply (by linarith) (hψu y hy))
      · have ht' : 0 < 1 * t := ht
        exact (congrArg (fun z => d (t, z)) (hip' y hy)).trans
          (h.outgoing_apply (by linarith) (hψu y hy))) (by
      rintro t y hy ht (l | l) h1
      · exact h.notMem ht (hψu y hy) (.inl h1.1)
      · exact h.notMem ht (hψu y hy) (.inr h1.1)) isClosed_closure hOψ
  have hO₁' {y : Y.Slice} (hy : y ∈ O) : y ∈ O₁ := hO₁ (subset_closure hy)
  obtain ⟨P, hP, hPl, hPe⟩ := W.exists_hasStaticPart
    (hj.restrOpen (isOpen_univ.prod hO)) (inter_eq_right.2 fun q hq =>
      hjs.ge ⟨mem_univ q.1, hO₁' hq.2⟩) hKO hl (fun b t y hy => hij b t y (hO₁' hy))
    (fun t y hy => hj0 t y (hO₁' hy)) (by
      rintro (_ | _)
      exacts [hK, hK']) (by
      rintro (r | r) hr
      · exact h0 r fun h1 => hr ⟨false, congrArg _ h1.symm⟩
      · exact h0' r fun h1 => hr ⟨true, congrArg _ h1.symm⟩)
  refine ⟨T₁, F₁, W, P, _, γ, r, hF₁, hP, hPl, hPe, hγ, hγ', hγr, hjγ, hr, fun l t y ht => ?_,
    fun l t y ht => ?_⟩
  · have h1 : 0 < -1 * t := by linarith
    refine (hW (.inl l) t y h1).trans (congrArg (fun s => a (s, p l y)) ?_)
    show t + -1 * r = t - r
    ring
  · have h1 : 0 < 1 * t := by linarith
    exact (hW (.inr l) t y h1).trans (congrArg (fun s => d (t + s, p' l y)) (one_mul r))

omit [Finite ι] in
/-- **The static part of a standard cobordism** from `Y`.  The components of the crossing are the
slices `N'`.  Off the middles of the collars the map `i` identifies `Y` with part of the component
`l'`, and the term of `Y` is carried to it.  The other components have the term zero. -/
theorem exists_hasStaticPart {u : Bool → OpenPartialHomeomorph (ℝ × S) Y.Slice} {Ψ : Y.Slice ≃ X'}
    {j a : OpenPartialHomeomorph (ℝ × Y.Slice) M}
    (h : IsStandardCobordism G Y.bundle F' F₄ u v Ψ m j k a d)
    (hp : ∀ l, (p' l).source = univ) (hpd : Pairwise (onFun Disjoint fun l => (p' l).target))
    (hpu : ⋃ l, (p' l).target = univ)
    (hpF : ∀ l, (N' l).bundle.AgreesAlong F'.toMetricBundle (p' l))
    {i : OpenPartialHomeomorph Y.Slice (N' l').Slice}
    (hi : Y.bundle.IsIdentification (N' l').bundle.toMetricBundle i)
    (hiΨ : ∀ y ∈ i.source, p' l' (i y) = Ψ y) (hiu : ∀ b s, u b (0, s) ∉ i.source)
    {O K : Set Y.Slice} (hO : IsOpen O) (hKO : K ⊆ O) (hOi : closure O ⊆ i.source)
    (hK : Y.term.IsCarried (N' l').term i K)
    (h0 : ∀ l ≠ l', ∀ A, (N' l).bundle.IsConnection A →
      (N' l).term.function A = 0 ∧ (N' l).term.toFun A = 0) :
    ∃ (T₁ : MetricFrame I₄ M 4) (F₁ : QuaternionBundle T₁)
      (W : F₁.Ends (Sum.elim (fun _ : Unit => Y) N') (endSign Unit κ)) (P : Perturbation F₁)
      (j₁ : OpenPartialHomeomorph (ℝ × Y.Slice) M) (γ : ℝ → ℝ) (r : ℝ),
      F₄.AgreesAlong F₁.toMetricBundle (.refl M) ∧
      W.HasStaticPart P.toFun Y j₁ O K (staticEnd l') (fun b => staticMap i b) ∧
      (∃ R, P.IsLocalOver fun x => max R (W.time x)) ∧
      (∀ l, (W.toEnd l).IsSliceTermAfter P.toFun 0) ∧
      ContDiff ℝ ∞ γ ∧ (∀ t, 0 < deriv γ t) ∧ range γ = univ ∧
      (∀ t y, j₁ (t, y) = j (γ t, y)) ∧ 0 ≤ r ∧
      (∀ t y, t < 0 → (W.endAt (.inl ())).map (t, y) = a (t - r, y)) ∧
      ∀ l t y, 0 < t → (W.endAt (.inr l)).map (t, y) = d (t + r, p' l y) := by
  obtain ⟨T₁, F₁, W, P, j₁, γ, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    h.exists_hasStaticPart_of_components (l := ()) (l' := l') (p := fun _ => .refl Y.Slice)
      (fun _ => rfl) (fun _ _ hl => (hl rfl).elim) (iUnion_const univ)
      (fun _ => MetricBundle.AgreesAlong.refl _) hp hpd hpu hpF
      (ψ := (OpenPartialHomeomorph.refl Y.Slice).restrOpen i.source i.open_source)
      ((MetricBundle.AgreesAlong.refl _).of_eqOn (subset_univ _) fun _ _ => rfl)
      (fun y hy b s h1 => hiu b s (h1 ▸ hy.2)) Y.bundle.toMetricBundle.isIdentification_refl
      (subset_univ _) (fun _ _ => rfl) hi (fun y hy => hy.2) (fun y hy => hiΨ y hy.2) hO hKO
      (hOi.trans fun y hy => ⟨mem_univ y, hy⟩)
      (Y.term.isCarried_refl hK.isClosed hK.dependsOn) hK (fun _ h1 => (h1 rfl).elim) h0
  exact ⟨T₁, F₁, W, P, j₁, γ, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10 (), h11⟩

omit [Finite κ] in
/-- **The static part of the cobordism back** to `Y` from its crossing with the components `N`. -/
theorem exists_hasStaticPart_reverse [CompactSpace S] [Nonempty S]
    {u : Bool → OpenPartialHomeomorph (ℝ × S) Y.Slice} {v : Bool → OpenPartialHomeomorph (ℝ × S) X}
    {Ψ : Y.Slice ≃ X} {d : OpenPartialHomeomorph (ℝ × Y.Slice) M}
    (h : IsStandardCobordism G F Y.bundle F₄ v u Ψ.symm m j k a d)
    (hp : ∀ l, (p l).source = univ) (hpd : Pairwise (onFun Disjoint fun l => (p l).target))
    (hpu : ⋃ l, (p l).target = univ)
    (hpF : ∀ l, (N l).bundle.AgreesAlong F.toMetricBundle (p l))
    {i : OpenPartialHomeomorph Y.Slice (N l).Slice}
    (hi : Y.bundle.IsIdentification (N l).bundle.toMetricBundle i)
    (hiΨ : ∀ y ∈ i.source, p l (i y) = Ψ y) (hiu : ∀ b s, u b (0, s) ∉ i.source)
    {O K : Set Y.Slice} (hO : IsOpen O) (hKO : K ⊆ O) (hOi : closure O ⊆ i.source)
    (hK : Y.term.IsCarried (N l).term i K)
    (h0 : ∀ r ≠ l, ∀ A, (N r).bundle.IsConnection A →
      (N r).term.function A = 0 ∧ (N r).term.toFun A = 0) :
    ∃ (T₁ : MetricFrame I₄ M 4) (F₁ : QuaternionBundle T₁)
      (W : F₁.Ends (Sum.elim N fun _ : Unit => Y) (endSign ι Unit)) (P : Perturbation F₁)
      (j₁ : OpenPartialHomeomorph (ℝ × Y.Slice) M) (γ : ℝ → ℝ) (r : ℝ),
      F₄.AgreesAlong F₁.toMetricBundle (.refl M) ∧
      W.HasStaticPart P.toFun Y j₁ O K (staticEnds l ())
        (fun b => staticMaps i (.refl Y.Slice) b) ∧
      (∃ R, P.IsLocalOver fun x => max R (W.time x)) ∧
      (∀ l, (W.toEnd l).IsSliceTermAfter P.toFun 0) ∧
      ContDiff ℝ ∞ γ ∧ (∀ t, 0 < deriv γ t) ∧ range γ = univ ∧
      (∀ t y, j₁ (t, y) = j (γ t, Ψ y)) ∧ 0 ≤ r ∧
      (∀ l t y, t < 0 → (W.endAt (.inl l)).map (t, y) = a (t - r, p l y)) ∧
      ∀ t y, 0 < t → (W.endAt (.inr ())).map (t, y) = d (t + r, y) := by
  obtain ⟨r₁, r₂, hc, -⟩ := h.exists_isCoveredCrossing
  have hc := hc.symm
  have hΨ : IsFrameCrossing TS Y.frame T u v Ψ := hc.isFrameCrossing
  have : Nonempty Y.Slice := ⟨u true (0, Classical.arbitrary S)⟩
  obtain ⟨ψ, hψ, hψΨ, hψF⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    hΨ.isPair.isOpen_compl_middles Ψ.injective.injOn fun _ => hc.agreesAt
  obtain ⟨T₁, F₁, W, P, j₁, γ, r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    h.exists_hasStaticPart_of_components (l := l) (l' := ()) hp hpd hpu hpF
      (N' := fun _ => Y) (p' := fun _ => .refl Y.Slice) (fun _ => rfl) (fun _ _ hl => (hl rfl).elim)
      (iUnion_const univ) (fun _ => MetricBundle.AgreesAlong.refl _)
      (ψ := ψ.restrOpen i.source i.open_source) (hψF.of_eqOn inter_subset_left fun _ _ => rfl)
      (fun y hy b s h1 => hψ.le hy.1 b s (Ψ.injective
        ((hΨ.apply_of_nonpos b 0 s le_rfl).trans (h1.trans (hψΨ y)))))
      hi inter_subset_right (fun y hy => (hiΨ y hy.2).trans (hψΨ y).symm)
      (i' := .refl Y.Slice) Y.bundle.toMetricBundle.isIdentification_refl (subset_univ _)
      (fun y hy => (Ψ.symm_apply_eq.2 (hψΨ y)).symm) hO hKO
      (fun y hy => ⟨hψ.ge fun b s h1 => hiu b s (h1 ▸ hOi hy), hOi hy⟩) hK
      (Y.term.isCarried_refl hK.isClosed hK.dependsOn) h0 fun _ h1 => (h1 rfl).elim
  exact ⟨T₁, F₁, W, P, j₁, γ, r, h1, h2, h3, h4, h5, h6, h7,
    fun t y => (h8 t y).trans (congrArg (fun y => j (γ t, y)) (hψΨ y)), h9, h10, h11 ()⟩

end IsStandardCobordism

end FurtherProofs.Orbifold.Join
