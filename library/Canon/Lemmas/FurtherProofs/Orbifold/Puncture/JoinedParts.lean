/-
Four-orbifolds which consist of two others, without some points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Parts

/-!
# Joined four-orbifolds without some points

Let a four-orbifold consist of two parts with necks between them, and let it have cylindrical ends
in the place of some points of the parts.  Without these points it consists of the two parts without
them, which have these ends as well, and the necks are the same.

## Main result

* `FurtherProofs.Orbifold.IsJoin.exists_puncture`
-/

open scoped Manifold Quaternion Topology
open Set TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' L R : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  [TopologicalSpace L] [OrbifoldSpace I L] [TopologicalSpace R] [OrbifoldSpace I R] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ κ₁ κ₂ ι ι₁ ι₂ η : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {N₁ : κ₁ → SliceDatum J} {N₂ : κ₂ → SliceDatum J} {C : η → SliceDatum J} {ε : κ → ℝ}
  {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {T₁ : MetricFrame I L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F₁ : QuaternionBundle T₁} {W : F.Ends N ε}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {j : OpenPartialHomeomorph M' M}
  {q : ι → M} {K V : Set M} {a : OpenPartialHomeomorph L M} {q₁ : ι₁ → L} {e : ι₁ → ι} {O : Opens L}

section Part

variable {W₁ : F₁.Ends N₁ ε₁} {j₁ : OpenPartialHomeomorph O L} {T₁' : MetricFrame I O 4}
  {F₁' : QuaternionBundle T₁'}
  {W₁' : F₁'.Ends (Sum.elim N₁ fun i => N₀ (e i)) (Sum.elim ε₁ fun _ => 1)}

/-- A part without the points lies in the orbifold without them. -/
private theorem source_eq_univ (p : Puncture W' W j q K) (p₁ : Puncture W₁' W₁ j₁ q₁ (a ⁻¹' K))
    (ha : a.source = univ) (hq : ∀ i, q (e i) = a (q₁ i))
    (hqa : ∀ i, q i ∈ a.target → i ∈ range e) : ((j₁.trans a).trans j.symm).source = univ := by
  refine eq_univ_of_forall fun y => ⟨⟨p₁.source_eq.ge (mem_univ y), ha.ge (mem_univ _)⟩,
    p.target_eq.ge ?_⟩
  rintro ⟨i, hi⟩
  have h1 : a (j₁ y) ∈ a.target := a.map_source (ha.ge (mem_univ _))
  obtain ⟨l, rfl⟩ := hqa i (hi ▸ h1)
  exact p₁.target_eq.le (j₁.map_source (p₁.source_eq.ge (mem_univ y)))
    ⟨l, a.injOn (ha.ge (mem_univ _)) (ha.ge (mem_univ _)) ((hq l).symm.trans hi)⟩

/-- The place of a part without the points. -/
private theorem mem_target_iff (p : Puncture W' W j q K) (p₁ : Puncture W₁' W₁ j₁ q₁ (a ⁻¹' K))
    (hq : ∀ i, q (e i) = a (q₁ i)) (z : M') :
    z ∈ ((j₁.trans a).trans j.symm).target ↔ j z ∈ a.target := by
  refine ⟨fun h => h.2.1, fun h => ⟨p.source_eq.ge (mem_univ z), h, p₁.target_eq.ge ?_⟩⟩
  rintro ⟨l, hl⟩
  refine p.target_eq.le (j.map_source (p.source_eq.ge (mem_univ z))) ⟨e l, (hq l).trans ?_⟩
  exact (congrArg a hl).trans (a.right_inv h)

/-- A part without the points agrees with the orbifold without them. -/
private theorem agreesAlong_part [I.Boundaryless] (p : Puncture W' W j q K)
    (p₁ : Puncture W₁' W₁ j₁ q₁ (a ⁻¹' K)) (hV : IsOpen V) (hKV : K ⊆ V)
    (h : F₁.AgreesAlong F.toMetricBundle a)
    (h₂ : F₁'.toMetricBundle.IsIdentification F'.toMetricBundle
      (((j₁.trans a).trans (.ofSet V hV)).trans j.symm)) :
    F₁'.AgreesAlong F'.toMetricBundle ((j₁.trans a).trans j.symm) := by
  refine .of_forall fun y hy => ?_
  by_cases hyV : a (j₁ y) ∈ V
  · simpa using h₂.agreesAlong.agreesAt (x := y) ⟨⟨hy.1, hyV⟩, hy.2⟩
  · have hyK : a (j₁ y) ∉ K := fun h => hyV (hKV h)
    simpa using ((p₁.isIdentification.agreesAlong.trans h).trans
      p.isIdentification.symm.agreesAlong).agreesAt (x := y)
        ⟨⟨⟨hy.1.1, hyK⟩, hy.1.2⟩, hyK, hy.2⟩

/-- The part of a compact set in one of two disjoint open sets is compact. -/
theorem isCompact_preimage_of_disjoint [T2Space M] {C : Set M} (hK : IsCompact K) (hC : IsOpen C)
    (hKa : K ⊆ a.target ∪ C) (hd : Disjoint a.target C) (ha : a.source = univ) :
    IsCompact (a ⁻¹' K) := by
  have h1 : IsCompact (K \ C) := hK.diff hC
  have h2 : K \ C ⊆ a.target := fun x hx => (hKa hx.1).resolve_right hx.2
  have h3 := h1.image_of_continuousOn (a.continuousOn_symm.mono h2)
  refine h3.of_isClosed_subset ?_ fun x hx => ?_
  · exact hK.isClosed.preimage (continuousOn_univ.1 (ha ▸ a.continuousOn))
  · have h4 : a x ∈ a.target := a.map_source (ha.ge (mem_univ _))
    exact ⟨a x, ⟨hx, disjoint_left.1 hd h4⟩, a.left_inv (ha.ge (mem_univ _))⟩

end Part

variable [I.Boundaryless] [T2Space M] [T2Space L] [T2Space R] {T₂ : MetricFrame I R 4}
  {F₂ : QuaternionBundle T₂} {W₁ : F₁.Ends (Sum.elim C N₁) (Sum.elim (fun _ => 1) ε₁)}
  {W₂ : F₂.Ends (Sum.elim C N₂) (Sum.elim (fun _ => -1) ε₂)} {a' : OpenPartialHomeomorph R M}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (C k).Slice) M} {q₂ : ι₂ → R} {e' : ι₂ → ι} {O' : Opens R}

/-- **Composites without some points** consist of their parts without these points: near the points
the bundles over the parts are those over the orbifold. -/
theorem IsJoin.exists_puncture [Finite ι] (h : IsJoin F W₁ W₂ a a' c) (p : Puncture W' W j q K)
    (he : e.Injective) (hq : ∀ i, q (e i) = a (q₁ i)) (he' : e'.Injective)
    (hq' : ∀ i, q (e' i) = a' (q₂ i)) (hee' : range e ∪ range e' = univ)
    (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q₁ i) (hO' : ∀ x, x ∈ O' ↔ ∀ i, x ≠ q₂ i) (hV : IsOpen V)
    (hKV : K ⊆ V) (hKa : K ⊆ a.target ∪ a'.target)
    (hF : F₁.toMetricBundle.IsIdentification F.toMetricBundle (a.trans (.ofSet V hV)))
    (hF' : F₂.toMetricBundle.IsIdentification F.toMetricBundle (a'.trans (.ofSet V hV)))
    (hW : ∀ x ∈ V, W.time x ≤ 0) (hW₁ : ∀ x, a x ∈ V → W₁.time x ≤ 0)
    (hW₂ : ∀ x, a' x ∈ V → W₂.time x ≤ 0) :
    ∃ (j₁ : OpenPartialHomeomorph O L) (j₂ : OpenPartialHomeomorph O' R) (T₁' : MetricFrame I O 4)
      (T₂' : MetricFrame I O' 4) (F₁' : QuaternionBundle T₁') (F₂' : QuaternionBundle T₂')
      (V₁ : F₁'.Ends (Sum.elim (Sum.elim C N₁) fun i => N₀ (e i))
        (Sum.elim (Sum.elim (fun _ => 1) ε₁) fun _ => 1))
      (V₂ : F₂'.Ends (Sum.elim (Sum.elim C N₂) fun i => N₀ (e' i))
        (Sum.elim (Sum.elim (fun _ => -1) ε₂) fun _ => 1)),
      (∀ y, j₁ y = y) ∧ (∀ y, j₂ y = y) ∧ Nonempty (Puncture V₁ W₁ j₁ q₁ (a ⁻¹' K)) ∧
        Nonempty (Puncture V₂ W₂ j₂ q₂ (a' ⁻¹' K)) ∧
        (∀ i x, 0 < x.1 → a (j₁ ((V₁.endAt (.inr i)).map x)) = j ((W'.endAt (.inr (e i))).map x)) ∧
        (∀ i x, 0 < x.1 →
          a' (j₂ ((V₂.endAt (.inr i)).map x)) = j ((W'.endAt (.inr (e' i))).map x)) ∧
        ∀ {V₁' : F₁'.Ends (Sum.elim C (Sum.elim N₁ fun i => N₀ (e i)))
            (Sum.elim (fun _ => 1) (Sum.elim ε₁ fun _ => 1))}
          {V₂' : F₂'.Ends (Sum.elim C (Sum.elim N₂ fun i => N₀ (e' i)))
            (Sum.elim (fun _ => -1) (Sum.elim ε₂ fun _ => 1))},
          V₁'.IsReindexed V₁ (Equiv.sumAssoc η κ₁ ι₁).symm →
            V₂'.IsReindexed V₂ (Equiv.sumAssoc η κ₂ ι₂).symm →
              IsJoin F' V₁' V₂' ((j₁.trans a).trans j.symm) ((j₂.trans a').trans j.symm)
                fun k => ((c k).trans (.ofSet Kᶜ p.isClosed.isOpen_compl)).trans j.symm := by
  have := Finite.of_injective e he
  have := Finite.of_injective e' he'
  have hqa (i : ι) (hi : q i ∈ a.target) : i ∈ range e := by
    refine (hee'.ge (mem_univ i)).resolve_right ?_
    rintro ⟨l, rfl⟩
    exact disjoint_left.1 h.disjoint hi
      (hq' l ▸ a'.map_source (h.source_right.ge (mem_univ _)))
  have hqa' (i : ι) (hi : q i ∈ a'.target) : i ∈ range e' := by
    refine (hee'.ge (mem_univ i)).resolve_left ?_
    rintro ⟨l, rfl⟩
    exact disjoint_left.1 h.disjoint (hq l ▸ a.map_source (h.source_left.ge (mem_univ _))) hi
  obtain ⟨j₁, T₁', F₁', V₁, hj₁, ⟨p₁⟩, h₁, h₁'⟩ := p.exists_part (W₁ := W₁) h.source_left he hq hqa
    hO hV hKV hF (isCompact_preimage_of_disjoint p.isCompact a'.open_target hKa h.disjoint
      h.source_left) hW hW₁
  obtain ⟨j₂, T₂', F₂', V₂, hj₂, ⟨p₂⟩, h₂, h₂'⟩ := p.exists_part (W₁ := W₂) h.source_right he' hq'
    hqa' hO' hV hKV hF' (isCompact_preimage_of_disjoint p.isCompact a.open_target
      (union_comm _ _ ▸ hKa) h.disjoint.symm h.source_right) hW hW₂
  refine ⟨j₁, j₂, T₁', T₂', F₁', F₂', V₁, V₂, hj₁, hj₂, ⟨p₁⟩, ⟨p₂⟩, h₁', h₂',
    fun {V₁' V₂'} hV₁ hV₂ => ?_⟩
  have ht₁ := mem_target_iff p p₁ hq
  have ht₂ := mem_target_iff p p₂ hq'
  have hcK (k : η) (y : (C k).Slice) : c k (0, y) ∉ K := fun h' =>
    h.compl_eq.ge (mem_iUnion.2 ⟨k, y, rfl⟩) (hKa h')
  have hKj {x : M} (hx : x ∉ K) : x ∈ j.target := p.target_eq.ge fun ⟨i, hi⟩ =>
    hx (hi ▸ mem_of_mem_nhds (p.mem_nhds i))
  exact
    { source_left := source_eq_univ p p₁ h.source_left hq hqa
      source_right := source_eq_univ p p₂ h.source_right hq' hqa'
      agreesAlong_left := agreesAlong_part p p₁ hV hKV h.agreesAlong_left h₁
      agreesAlong_right := agreesAlong_part p p₂ hV hKV h.agreesAlong_right h₂
      disjoint := disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 h.disjoint ((ht₁ z).1 hz) ((ht₂ z).1 hz')
      mem_source_neck := fun k y => ⟨⟨h.mem_source_neck k y, hcK k y⟩, hKj (hcK k y)⟩
      agreesAlong_neck := fun k => ((h.agreesAlong_neck k).trans
        p.isIdentification.symm.agreesAlong).of_eqOn (fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩)
          fun x hx => rfl
      exists_neck_left := fun k => by
        obtain ⟨r, hr⟩ := h.exists_neck_left k
        have h3 : V₁'.endAt (.inl k) = V₁.endAt (.inl (.inl k)) :=
          eq_of_heq (hV₁.endAt_heq (.inl k))
        refine ⟨max r 0, fun t ht y => congrArg j.symm
          ((hr t ((le_max_left r 0).trans_lt ht) y).trans (congrArg a ?_))⟩
        rw [h3]
        exact (p₁.apply_inl (.inl k) (t, y) (((le_max_right r 0).trans_lt ht).trans_eq
          (one_mul t).symm)).symm
      exists_neck_right := fun k => by
        obtain ⟨r, hr⟩ := h.exists_neck_right k
        have h3 : V₂'.endAt (.inl k) = V₂.endAt (.inl (.inl k)) :=
          eq_of_heq (hV₂.endAt_heq (.inl k))
        refine ⟨max r 0, fun t ht y => congrArg j.symm
          ((hr t ((le_max_left r 0).trans_lt ht) y).trans (congrArg a' ?_))⟩
        rw [h3]
        exact (p₂.apply_inl (.inl k) (-t, y) (((le_max_right r 0).trans_lt ht).trans_eq
          (by simp))).symm
      injective_neck := fun x y hxy =>
        h.injective_neck (j.symm.injOn (hKj (hcK x.1 x.2)) (hKj (hcK y.1 y.2)) hxy)
      compl_eq := by
        ext z
        rw [mem_compl_iff, mem_union, ht₁, ht₂, ← mem_union, ← mem_compl_iff, h.compl_eq]
        simp only [mem_iUnion, mem_range]
        exact exists_congr fun k => exists_congr fun y =>
          ⟨fun h => (congrArg j.symm h).trans (j.left_inv (p.source_eq.ge (mem_univ z))),
            fun h => (j.right_inv (hKj (hcK k y))).symm.trans (congrArg j h)⟩ }

end FurtherProofs.Orbifold
