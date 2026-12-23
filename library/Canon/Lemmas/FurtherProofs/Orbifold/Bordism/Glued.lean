/-
Gluing four-orbifolds along necks.
-/
import Canon.Lemmas.Manifold.PartialGluing
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExactPart
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# Gluing four-orbifolds along necks

Two four-orbifolds have necks over the same slice.  Of the first one take the part before its neck,
of the second one the part after its neck.  They are glued along the necks.

## Main result

* `FurtherProofs.Orbifold.IsMarkedCut.exists_glued`: the glued four-orbifold.
-/

open scoped Manifold Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (IsCut)
open OrbifoldSpace SliceType

section Topology

variable {M₁ M₂ Z : Type} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Z]
  {η : Type} {Z₁ Z₂ : η → Type*} [∀ k, TopologicalSpace (Z₁ k)] [∀ k, TopologicalSpace (Z₂ k)]
  {c₁ : OpenPartialHomeomorph (ℝ × Z) M₁} {c₂ : OpenPartialHomeomorph (ℝ × Z) M₂}
  {c₁' : ∀ k, OpenPartialHomeomorph (ℝ × Z₁ k) M₁} {c₂' : ∀ k, OpenPartialHomeomorph (ℝ × Z₂ k) M₂}
  {U₁ V₁ : Set M₁} {U₂ V₂ : Set M₂}

/-- The part of a space before a neck and that of another one after a neck are glued. -/
private theorem exists_space [T2Space M₁] [T2Space M₂]
    (h₁ : IsCut (fun _ : Unit => c₁) c₁' U₁ V₁) (h₂ : IsCut (fun _ : Unit => c₂) c₂' U₂ V₂)
    (hU : U₁.Nonempty) (hV : V₂.Nonempty) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (j₁ : OpenPartialHomeomorph M₁ M)
      (j₂ : OpenPartialHomeomorph M₂ M), j₁.source = U₁ ∪ c₁.target ∧ j₂.source = V₂ ∪ c₂.target ∧
      j₁.target ∪ j₂.target = univ ∧ ∀ x ∈ j₁.source, ∀ y ∈ j₂.source,
        j₁ x = j₂ y ↔ ∃ p ∈ c₁.source, c₁ p = x ∧ c₂ p = y := by
  have hc : c₁.source = c₂.source := (h₁.source_eq ()).trans (h₂.source_eq ()).symm
  have hs : (c₁.symm.trans c₂).source = c₁.target :=
    inter_eq_left.2 fun x hx => hc ▸ c₁.map_target hx
  have ht : (c₁.symm.trans c₂).target = c₂.target :=
    inter_eq_left.2 fun x hx => (hc.ge (c₂.map_target hx) : c₂.symm x ∈ c₁.source)
  obtain ⟨M, _, _, j₁, j₂, h3, h4, h5, h6⟩ := Topology.exists_glued
    (h₁.isOpen_left.union c₁.open_target) (h₂.isOpen_right.union c₂.open_target)
    (hU.mono subset_union_left) (hV.mono subset_union_left) (e := c₁.symm.trans c₂)
    (hs.le.trans subset_union_right) (ht.le.trans subset_union_right) fun x hx hx' y hy hy' => by
      rw [hs] at hx'
      rw [ht] at hy'
      refine ⟨U₁, h₁.isOpen_left.mem_nhds (hx.resolve_right hx'), V₂,
        h₂.isOpen_right.mem_nhds (hy.resolve_right hy'), fun z hz hz' h7 => ?_⟩
      rw [hs] at hz'
      have h8 := ((h₁.source_eq ()).le (c₁.map_target hz')).1
      have h9 : c₁ ((c₁.symm z).1, (c₁.symm z).2) ∈ U₁ := (c₁.right_inv hz').symm ▸ hz
      exact disjoint_left.1 h₂.disjoint
        (h₂.mem_left () _ (c₁.symm z).2 h8.1 ((h₁.mem_left_iff (k := ()) h8).1 h9)) h7
  refine ⟨M, _, ‹_›, j₁, j₂, h3, h4, h5, fun x hx y hy => ?_⟩
  rw [h6 x (h3 ▸ hx) y (h4 ▸ hy), hs]
  constructor
  · rintro ⟨h7, h8⟩
    exact ⟨c₁.symm x, c₁.map_target h7, c₁.right_inv h7, h8⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨c₁.map_source hp, congrArg c₂ (c₁.left_inv hp)⟩

variable {M : Type} [TopologicalSpace M] {j₁ : OpenPartialHomeomorph M₁ M}
  {j₂ : OpenPartialHomeomorph M₂ M}

private theorem source_trans {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] {g : OpenPartialHomeomorph X Y} {j : OpenPartialHomeomorph Y Y'}
    (h : g.target ⊆ j.source) : (g.trans j).source = g.source :=
  inter_eq_left.2 fun _ hp => h (g.map_source hp)

private theorem target_trans_subset {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] {g : OpenPartialHomeomorph X Y} {j : OpenPartialHomeomorph Y Y'}
    {A : Set Y} (h : g.target ⊆ A) : (g.trans j).target ⊆ j '' A :=
  fun _ hz => ⟨_, h hz.2, j.right_inv hz.1⟩

private theorem mem_target_trans {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] {g : OpenPartialHomeomorph X Y} {j : OpenPartialHomeomorph Y Y'} {y : Y}
    (h : y ∈ g.target) (hj : y ∈ j.source) : j y ∈ (g.trans j).target :=
  ⟨j.map_source hj, (congrArg (· ∈ g.target) (j.left_inv hj)).mpr h⟩

/-- A closed set in an open part which does not meet the other part is closed. -/
private theorem isClosed_image_trans {S : Type*} [TopologicalSpace S] {O : Set M} (hO : IsOpen O)
    (hM : j₁.target ∪ O = univ) {g : OpenPartialHomeomorph S M₁} {s : Set S} (hs : s ⊆ g.source)
    (hg : IsClosed (g '' s)) (hj : g.target ⊆ j₁.source) (hgO : ∀ x ∈ g.target, j₁ x ∉ O) :
    IsClosed (g.trans j₁ '' s) := by
  have h0 {p : S} (hp : p ∈ s) : g p ∈ g.target := g.map_source (hs hp)
  have h1 : (g.trans j₁ '' s)ᶜ = (j₁.target ∩ j₁.symm ⁻¹' (g '' s)ᶜ) ∪ O := by
    ext z
    constructor
    · refine fun hz => (hM.ge (mem_univ z)).imp_left fun h1 => ⟨h1, ?_⟩
      rintro ⟨p, hp, h2⟩
      exact hz ⟨p, hp, (congrArg j₁ h2).trans (j₁.right_inv h1)⟩
    · rintro (⟨h1, h2⟩ | h1) ⟨p, hp, rfl⟩
      · exact h2 ⟨p, hp, (j₁.left_inv (hj (h0 hp))).symm⟩
      · exact hgO _ (h0 hp) h1
  exact isOpen_compl_iff.1 (h1 ▸ (j₁.isOpen_inter_preimage_symm hg.isOpen_compl).union hO)

/-- A space is normal if it is the union of the images of two closed sets. -/
private theorem t4Space [T2Space M] [LocallyCompactSpace M₁] [LocallyCompactSpace M₂]
    [SigmaCompactSpace M₁] [SigmaCompactSpace M₂] {A : Set M₁} {B : Set M₂} (hA : IsClosed A)
    (hB : IsClosed B) (hA' : A ⊆ j₁.source) (hB' : B ⊆ j₂.source) (hM : j₁ '' A ∪ j₂ '' B = univ) :
    T4Space M := by
  have h1 {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] {j : OpenPartialHomeomorph X M}
      {C : Set X} (hC : C ⊆ j.source) {z : M} (hz : z ∈ j '' C) : ∃ s, IsCompact s ∧ s ∈ 𝓝 z := by
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (j.open_source.mem_nhds (hC hx))
    exact ⟨_, hKc.image_of_continuousOn (j.continuousOn.mono hKs), j.image_mem_nhds (hC hx) hK⟩
  have h2 {X : Type} [TopologicalSpace X] [SigmaCompactSpace X] {j : OpenPartialHomeomorph X M}
      {C : Set X} (hC : IsClosed C) (hC' : C ⊆ j.source) : IsSigmaCompact (j '' C) :=
    (isSigmaCompact_univ.of_isClosed_subset hC (subset_univ _)).image_of_continuousOn
      (j.continuousOn.mono hC')
  have : WeaklyLocallyCompactSpace M := ⟨fun z => (hM.ge (mem_univ z)).elim (h1 hA') (h1 hB')⟩
  have : SigmaCompactSpace M := isSigmaCompact_univ_iff.1 <| by
    rw [← hM, union_eq_iUnion]
    exact isSigmaCompact_iUnion _ (Bool.forall_bool.2 ⟨h2 hB hB', h2 hA hA'⟩)
  infer_instance

variable (hs₁ : j₁.source = U₁ ∪ c₁.target) (hs₂ : j₂.source = V₂ ∪ c₂.target)
  (hM : j₁.target ∪ j₂.target = univ) (hj : ∀ x ∈ j₁.source, ∀ y ∈ j₂.source,
    j₁ x = j₂ y ↔ ∃ p ∈ c₁.source, c₁ p = x ∧ c₂ p = y)
  (h₁ : IsCut (fun _ : Unit => c₁) c₁' U₁ V₁) (h₂ : IsCut (fun _ : Unit => c₂) c₂' U₂ V₂)

include h₁ in
private theorem mem_or_mem_target [IsEmpty η] (x : M₁) : x ∈ U₁ ∨ x ∈ V₁ ∨ x ∈ c₁.target := by
  rcases h₁.mem_or x with h3 | h3 | ⟨-, y, rfl⟩ | ⟨k, -⟩
  · exact .inl h3
  · exact .inr (.inl h3)
  · exact .inr (.inr (c₁.map_source ((h₁.source_eq ()).ge ⟨by norm_num, trivial⟩)))
  · exact isEmptyElim k

include hs₁ hs₂ hj h₁ h₂ in
private theorem apply_eq {p : ℝ × Z} (hp : p ∈ c₁.source) : j₁ (c₁ p) = j₂ (c₂ p) :=
  (hj _ (hs₁.ge (.inr (c₁.map_source hp))) _ (hs₂.ge (.inr (c₂.map_source
    (((h₁.source_eq ()).trans (h₂.source_eq ()).symm).le hp))))).2 ⟨p, hp, rfl, rfl⟩

include hs₁ hs₂ hM hj h₁ h₂ in
private theorem mem_or (z : M) : z ∈ j₁ '' U₁ ∨ z ∈ j₂ '' V₂ ∨ ∃ y, j₁ (c₁ (0, y)) = z := by
  have hc (p : ℝ × Z) (hp : p ∈ c₁.source) :
      j₁ (c₁ p) ∈ j₁ '' U₁ ∨ j₁ (c₁ p) ∈ j₂ '' V₂ ∨ ∃ y, j₁ (c₁ (0, y)) = j₁ (c₁ p) := by
    have h3 := ((h₁.source_eq ()).le hp).1
    rcases lt_trichotomy p.1 0 with h4 | h4 | h4
    · exact .inl (mem_image_of_mem _ (h₁.mem_left () p.1 p.2 h3.1 h4))
    · exact .inr (.inr ⟨p.2, by rw [← h4]⟩)
    · rw [apply_eq hs₁ hs₂ hj h₁ h₂ hp]
      exact .inr (.inl (mem_image_of_mem _ (h₂.mem_right () p.1 p.2 h4 h3.2)))
  rcases hM.ge (mem_univ z) with hz | hz
  · obtain ⟨x, hx, rfl⟩ := j₁.image_source_eq_target.ge hz
    rcases hs₁.le hx with hx | hx
    · exact .inl (mem_image_of_mem _ hx)
    · obtain ⟨p, hp, rfl⟩ := c₁.image_source_eq_target.ge hx
      exact hc p hp
  · obtain ⟨y, hy, rfl⟩ := j₂.image_source_eq_target.ge hz
    rcases hs₂.le hy with hy | hy
    · exact .inr (.inl (mem_image_of_mem _ hy))
    · obtain ⟨p, hp, rfl⟩ := c₂.image_source_eq_target.ge hy
      have hp' : p ∈ c₁.source := ((h₁.source_eq ()).trans (h₂.source_eq ()).symm).ge hp
      exact apply_eq hs₁ hs₂ hj h₁ h₂ hp' ▸ hc p hp'

include hs₁ hs₂ hM hj h₁ h₂ in
private theorem union_image_compl : j₁ '' V₁ᶜ ∪ j₂ '' U₂ᶜ = univ := eq_univ_of_forall fun z => by
  rcases mem_or hs₁ hs₂ hM hj h₁ h₂ z with h3 | h3 | ⟨y, rfl⟩
  · exact .inl (image_mono h₁.disjoint.subset_compl_right h3)
  · exact .inr (image_mono h₂.disjoint.subset_compl_left h3)
  · exact .inl (mem_image_of_mem _ (h₁.symm.notMem' () y))

include hs₁ hs₂ hM hj h₁ h₂ in
private theorem isCut_trans [IsEmpty η] {Z₃ : η → Type*} [∀ k, TopologicalSpace (Z₃ k)]
    (c : ∀ k, OpenPartialHomeomorph (ℝ × Z₃ k) M) :
    IsCut (fun _ : Unit => c₁.trans j₁) c (j₁ '' U₁) (j₂ '' V₂) := by
  have hU : U₁ ⊆ j₁.source := subset_union_left.trans hs₁.ge
  have hV : V₂ ⊆ j₂.source := subset_union_left.trans hs₂.ge
  have hcs : c₁.target ⊆ j₁.source := subset_union_right.trans hs₁.ge
  have h0 (y : Z) : (0, y) ∈ c₁.source := (h₁.source_eq ()).ge ⟨by norm_num, trivial⟩
  have hd {x : M₁} (hx : x ∈ U₁) {y : M₂} (hy : y ∈ V₂) : j₁ x ≠ j₂ y := fun h3 => by
    obtain ⟨p, hp, rfl, rfl⟩ := (hj x (hU hx) y (hV hy)).1 h3
    have h4 := ((h₁.source_eq ()).le hp).1
    exact lt_asymm ((h₁.mem_left_iff (k := ()) h4).1 hx)
      ((h₂.symm.mem_left_iff' (k := ()) h4).1 hy)
  refine ⟨j₁.isOpen_image_of_subset_source h₁.isOpen_left hU,
    j₂.isOpen_image_of_subset_source h₂.isOpen_right hV, disjoint_left.2 ?_, ?_, fun _ => ?_,
    fun k => isEmptyElim k, fun _ t y h3 h4 => mem_image_of_mem _ (h₁.mem_left () t y h3 h4),
    fun _ t y h3 h4 => ?_, fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h3⟩
    exact hd hx hy h3.symm
  · rw [iUnion_of_empty fun k => range fun y => c k (0, y), union_empty, iUnion_const]
    ext z
    constructor
    · intro hz
      exact ((mem_or hs₁ hs₂ hM hj h₁ h₂ z).resolve_left fun h3 => hz (.inl h3)).resolve_left
        fun h3 => hz (.inr h3)
    · rintro ⟨y, rfl⟩ (⟨x, hx, h3⟩ | ⟨x, hx, h3⟩)
      · rw [j₁.injOn (hU hx) (hcs (c₁.map_source (h0 y))) h3] at hx
        exact h₁.notMem () y hx
      · obtain ⟨p, hp, h4, rfl⟩ := (hj _ (hcs (c₁.map_source (h0 y))) x (hV hx)).1 h3.symm
        obtain rfl := c₁.injOn hp (h0 y) h4
        exact h₂.symm.notMem' () y hx
  · rw [← h₁.source_eq ()]
    exact inter_eq_left.2 fun p hp => hcs (c₁.map_source hp)
  · have h5 : (t, y) ∈ c₁.source :=
      (h₁.source_eq ()).ge ⟨⟨(neg_lt_zero.2 one_pos).trans h3, h4⟩, trivial⟩
    exact ⟨_, h₂.mem_right () t y h3 h4, (apply_eq hs₁ hs₂ hj h₁ h₂ h5).symm⟩

end Topology

variable {𝒮 : Type*} [SliceType 𝒮] {ι₁ ι₂ κ₁ κ₂ : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮}
  {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮} {K : 𝒮} {M₁ M₂ : Type} [TopologicalSpace M₁]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁] [TopologicalSpace M₂]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁ 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂ 4} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {e₁ : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ noSlice i)).Slice) M₁}
  {e₁' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' noSlice k)).Slice) M₁}
  {e₂ : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim noSlice N₂ i)).Slice) M₂}
  {e₂' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim noSlice N₂' k)).Slice) M₂}
  {m₁ m₁' m₂ m₂'} {c₁ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₁}
  {c₂ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₂} {n} {U₁ V₁ : Set M₁} {U₂ V₂ : Set M₂}

/-- A piece of a cylinder in an open part. -/
private theorem IsMark.trans_agreesAlong {M : Type} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {F : QuaternionBundle T} {j : OpenPartialHomeomorph M₁ M} (h : IsMark F₁ K c₁ n)
    (hj : F₁.AgreesAlong F.toMetricBundle j) : IsMark F K (c₁.trans j) n := by
  simpa using h.trans hj.isPositive (fun _ _ _ => rfl) hj.isCovered

/-- **Two four-orbifolds are glued** along a neck.  The ends of the first one lie before its neck
`c₁`, those of the second one after its neck `c₂`. -/
theorem IsMarkedCut.exists_glued [T2Space M₁] [T2Space M₂]
    (h₁ : IsMarkedCut F₁ e₁ e₁' m₁ m₁' (fun _ : Unit => c₁) (fun _ => n) U₁ V₁)
    (h₂ : IsMarkedCut F₂ e₂ e₂' m₂ m₂' (fun _ : Unit => c₂) (fun _ => n) U₂ V₂)
    -- each component of a stratum of the first part has an end
    (hs : ∀ V : Set M₁, (∀ x ∈ U₁ ∪ c₁.target, IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V x) →
      (V ∩ (U₁ ∪ c₁.target)).Nonempty →
        ∃ y ∈ V, (∃ i, y ∈ (e₁ i).target) ∨ ∃ k, y ∈ (e₁' k).target) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4)
      (F : QuaternionBundle T) (j₁ : OpenPartialHomeomorph M₁ M) (j₂ : OpenPartialHomeomorph M₂ M),
      j₁.source = U₁ ∪ c₁.target ∧ j₂.source = V₂ ∪ c₂.target ∧
      F₁.AgreesAlong F.toMetricBundle j₁ ∧ F₂.AgreesAlong F.toMetricBundle j₂ ∧
      j₁.target ∪ j₂.target = univ ∧ (∀ x ∈ j₁.source, ∀ y ∈ j₂.source,
        j₁ x = j₂ y ↔ ∃ p ∈ c₁.source, c₁ p = x ∧ c₂ p = y) ∧
      IsMarkedCut (N₁ := N₁) (N₂ := N₂) (N₁' := N₁') (N₂' := N₂') F
        (Sum.rec (fun i => (e₁ (.inl i)).trans j₁) fun i => (e₂ (.inr i)).trans j₂)
        (Sum.rec (fun k => (e₁' (.inl k)).trans j₁) fun k => (e₂' (.inr k)).trans j₂)
        (Sum.rec (fun i => m₁ (.inl i)) fun i => m₂ (.inr i))
        (Sum.rec (fun k => m₁' (.inl k)) fun k => m₂' (.inr k))
        (fun _ : Unit => c₁.trans j₁) (fun _ => n) (j₁ '' U₁) (j₂ '' V₂) := by
  obtain ⟨M, _, _, j₁, j₂, hs₁, hs₂, hM, hj⟩ := exists_space h₁.isCut h₂.isCut h₁.nonempty_left
    h₂.nonempty_right
  have := locallyCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁
  have := locallyCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂
  have := sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁
  have := sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂
  have hU' : V₁ᶜ ⊆ j₁.source := fun x hx =>
    hs₁.ge ((mem_or_mem_target h₁.isCut x).imp_right fun h3 => h3.resolve_left hx)
  have hV' : U₂ᶜ ⊆ j₂.source := fun x hx =>
    hs₂.ge ((mem_or_mem_target h₂.isCut x).resolve_left hx)
  have hUV := union_image_compl hs₁ hs₂ hM hj h₁.isCut h₂.isCut
  have := t4Space h₁.isCut.isOpen_right.isClosed_compl h₂.isCut.isOpen_left.isClosed_compl hU' hV'
    hUV
  have hc : c₁.source = c₂.source := (h₁.isCut.source_eq ()).trans (h₂.isCut.source_eq ()).symm
  have hagree : F₂.AgreesAlong F₁.toMetricBundle (j₂.trans j₁.symm) := by
    have h3 : F₂.AgreesAlong F₁.toMetricBundle (c₂.symm.trans c₁) :=
      ⟨(h₂.isMark ()).isPositive.symm.trans (h₁.isMark ()).isPositive, by
        simpa using (h₂.isMark ()).isCovered.symm.trans (h₁.isMark ()).isCovered⟩
    have h4 {x : M₂} (hx : x ∈ (j₂.trans j₁.symm).source) :
        ∃ p ∈ c₁.source, c₂ p = x ∧ j₁.symm (j₂ x) = c₁ p := by
      obtain ⟨p, hp, h4, h5⟩ := (hj _ (j₁.map_target hx.2) x hx.1).1 (j₁.right_inv hx.2)
      exact ⟨p, hp, h5, h4.symm⟩
    refine h3.of_eqOn (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨p, hp, rfl, -⟩ := h4 hx
      exact ⟨c₂.map_source (hc.le hp),
        (congrArg (· ∈ c₁.source) (c₂.left_inv (hc.le hp))).mpr hp⟩
    · obtain ⟨p, hp, rfl, h5⟩ := h4 hx
      exact h5.trans (congrArg c₁ (c₂.left_inv (hc.le hp)).symm)
  obtain ⟨O, T, F, hF₁, hF₂⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty (a := j₁) (a' := j₂)
    (hs₁ ▸ h₁.nonempty_left.mono subset_union_left)
    (hs₂ ▸ h₂.nonempty_right.mono subset_union_left) hM hagree
  refine ⟨M, _, ‹_›, O, T, F, j₁, j₂, hs₁, hs₂, hF₁, hF₂, hM, hj, ?_⟩
  have hU : U₁ ⊆ j₁.source := subset_union_left.trans hs₁.ge
  have hV : V₂ ⊆ j₂.source := subset_union_left.trans hs₂.ge
  have hM' : j₂.target ∪ j₁.target = univ := (union_comm _ _).trans hM
  have hL {x : M₁} (hx : x ∈ U₁) (hxc : x ∉ c₁.target) : j₁ x ∉ j₂.target := fun h3 => by
    obtain ⟨p, hp, rfl, -⟩ := (hj x (hU hx) _ (j₂.map_target h3)).1 (j₂.right_inv h3).symm
    exact hxc (c₁.map_source hp)
  have hR {y : M₂} (hy : y ∈ V₂) (hyc : y ∉ c₂.target) : j₂ y ∉ j₁.target := fun h3 => by
    obtain ⟨p, hp, -, rfl⟩ := (hj _ (j₁.map_target h3) y (hV hy)).1 (j₁.right_inv h3)
    exact hyc (c₂.map_source (hc.le hp))
  let e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M :=
    Sum.rec (fun i => (e₁ (.inl i)).trans j₁) fun i => (e₂ (.inr i)).trans j₂
  let e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M :=
    Sum.rec (fun k => (e₁' (.inl k)).trans j₁) fun k => (e₂' (.inr k)).trans j₂
  have hin₁ (i : ι₁) (x : M₁) (hx : x ∈ (e₁ (.inl i)).target) : j₁ x ∉ j₂.target :=
    hL (h₁.incoming_inl i hx) (disjoint_right.1
      (h₁.disjoint_neck (i := .inl ()) (j := .inr (.inl (.inl i))) Sum.inl_ne_inr) hx)
  have hout₁ (k : κ₁) (x : M₁) (hx : x ∈ (e₁' (.inl k)).target) : j₁ x ∉ j₂.target :=
    hL (h₁.outgoing_inl k hx) (disjoint_right.1
      (h₁.disjoint_neck (i := .inl ()) (j := .inr (.inr (.inl k))) Sum.inl_ne_inr) hx)
  have hin₂ (i : ι₂) (y : M₂) (hy : y ∈ (e₂ (.inr i)).target) : j₂ y ∉ j₁.target :=
    hR (h₂.incoming_inr i hy) (disjoint_right.1
      (h₂.disjoint_neck (i := .inl ()) (j := .inr (.inl (.inr i))) Sum.inl_ne_inr) hy)
  have hout₂ (k : κ₂) (y : M₂) (hy : y ∈ (e₂' (.inr k)).target) : j₂ y ∉ j₁.target :=
    hR (h₂.outgoing_inr k hy) (disjoint_right.1
      (h₂.disjoint_neck (i := .inl ()) (j := .inr (.inr (.inr k))) Sum.inl_ne_inr) hy)
  have hsi : ∀ i, (e i).source = {p | p.1 < 0} := Sum.rec
    (fun i => (source_trans ((h₁.incoming_inl i).trans hU)).trans (h₁.source_incoming (.inl i)))
    fun i => (source_trans ((h₂.incoming_inr i).trans hV)).trans (h₂.source_incoming (.inr i))
  have hso : ∀ k, (e' k).source = {p | 0 < p.1} := Sum.rec
    (fun k => (source_trans ((h₁.outgoing_inl k).trans hU)).trans (h₁.source_outgoing (.inl k)))
    fun k => (source_trans ((h₂.outgoing_inr k).trans hV)).trans (h₂.source_outgoing (.inr k))
  -- the ends and the neck are disjoint
  have hd : Pairwise (onFun Disjoint (Sum.elim (fun _ : Unit => (c₁.trans j₁).target)
      (Sum.elim (fun i => (e i).target) fun k => (e' k).target))) := fun q q' hq => by
    have h3 (q) {z : M} (hz : z ∈ Sum.elim (fun _ : Unit => (c₁.trans j₁).target)
        (Sum.elim (fun i => (e i).target) fun k => (e' k).target) q) (hz' : z ∈ j₁.target) :
        ∃ a, Sum.map id (Sum.map (Sum.map id Empty.elim) (Sum.map id Empty.elim)) a = q ∧
          j₁.symm z ∈ Sum.elim (fun _ : Unit => c₁.target)
            (Sum.elim (fun i => (e₁ i).target) fun k => (e₁' k).target) a := by
      rcases q with q | (q | q) | (q | q)
      · exact ⟨.inl q, rfl, hz.2⟩
      · exact ⟨.inr (.inl (.inl q)), rfl, hz.2⟩
      · exact absurd hz' (j₂.right_inv hz.1 ▸ hin₂ q _ hz.2)
      · exact ⟨.inr (.inr (.inl q)), rfl, hz.2⟩
      · exact absurd hz' (j₂.right_inv hz.1 ▸ hout₂ q _ hz.2)
    have h4 (q) {z : M} (hz : z ∈ Sum.elim (fun _ : Unit => (c₁.trans j₁).target)
        (Sum.elim (fun i => (e i).target) fun k => (e' k).target) q) (hz' : z ∉ j₁.target) :
        ∃ a, Sum.map id (Sum.map (Sum.map Empty.elim id) (Sum.map Empty.elim id)) a = q ∧
          j₂.symm z ∈ Sum.elim (fun _ : Unit => c₂.target)
            (Sum.elim (fun i => (e₂ i).target) fun k => (e₂' k).target) a := by
      rcases q with q | (q | q) | (q | q)
      · exact absurd hz.1 hz'
      · exact absurd hz.1 hz'
      · exact ⟨.inr (.inl (.inr q)), rfl, hz.2⟩
      · exact absurd hz.1 hz'
      · exact ⟨.inr (.inr (.inr q)), rfl, hz.2⟩
    refine disjoint_left.2 fun z hz hz' => ?_
    by_cases h5 : z ∈ j₁.target
    · obtain ⟨a, rfl, ha⟩ := h3 q hz h5
      obtain ⟨b, rfl, hb⟩ := h3 q' hz' h5
      exact disjoint_left.1 (h₁.disjoint_neck fun h6 => hq (congrArg _ h6)) ha hb
    · obtain ⟨a, rfl, ha⟩ := h4 q hz h5
      obtain ⟨b, rfl, hb⟩ := h4 q' hz' h5
      exact disjoint_left.1 (h₂.disjoint_neck fun h6 => hq (congrArg _ h6)) ha hb
  have h0 {S : Type} : {p : ℝ × S | p.1 ≤ -1} ⊆ {p | p.1 < 0} :=
    fun p hp => (show p.1 ≤ -1 from hp).trans_lt (neg_lt_zero.2 one_pos)
  have h0' {S : Type} : {p : ℝ × S | 1 ≤ p.1} ⊆ {p | 0 < p.1} :=
    fun p hp => one_pos.trans_le (show 1 ≤ p.1 from hp)
  refine {
    hasIndexStep := ⟨h₁.hasIndexStep.dvd, fun y => (hM.ge (mem_univ (proj y))).elim
      (hF₁.isPositive.hasOrderAt h₁.hasIndexStep.hasOrder)
      (hF₂.isPositive.hasOrderAt h₂.hasIndexStep.hasOrder)⟩
    source_incoming := hsi
    source_outgoing := hso
    isMark_incoming := Sum.rec (fun i => (h₁.isMark_incoming (.inl i)).trans_agreesAlong hF₁)
      fun i => (h₂.isMark_incoming (.inr i)).trans_agreesAlong hF₂
    isMark_outgoing := Sum.rec (fun k => (h₁.isMark_outgoing (.inl k)).trans_agreesAlong hF₁)
      fun k => (h₂.isMark_outgoing (.inr k)).trans_agreesAlong hF₂
    isClosed_incoming := Sum.rec
      (fun i => isClosed_image_trans j₂.open_target hM (h0.trans (h₁.source_incoming (.inl i)).ge)
        (h₁.isClosed_incoming (.inl i)) ((h₁.incoming_inl i).trans hU) (hin₁ i))
      fun i => isClosed_image_trans j₁.open_target hM' (h0.trans (h₂.source_incoming (.inr i)).ge)
        (h₂.isClosed_incoming (.inr i)) ((h₂.incoming_inr i).trans hV) (hin₂ i)
    isClosed_outgoing := Sum.rec
      (fun k => isClosed_image_trans j₂.open_target hM (h0'.trans (h₁.source_outgoing (.inl k)).ge)
        (h₁.isClosed_outgoing (.inl k)) ((h₁.outgoing_inl k).trans hU) (hout₁ k))
      fun k => isClosed_image_trans j₁.open_target hM' (h0'.trans (h₂.source_outgoing (.inr k)).ge)
        (h₂.isClosed_outgoing (.inr k)) ((h₂.outgoing_inr k).trans hV) (hout₂ k)
    disjoint := hd.comp_of_injective Sum.inr_injective
    isCompact := fun r hr => by
      have h3 (i) : IsOpen (e i '' {p | p.1 < -r}) := (e i).isOpen_image_of_subset_source
        (isOpen_lt continuous_fst continuous_const) fun p hp =>
          (hsi i).ge ((show p.1 < -r from hp).trans_le (neg_nonpos.2 hr))
      have h4 (k) : IsOpen (e' k '' {p | r < p.1}) := (e' k).isOpen_image_of_subset_source
        (isOpen_lt continuous_const continuous_fst) fun p hp => (hso k).ge (hr.trans_lt hp)
      refine ((((h₁.isCompact r hr).diff h₁.isCut.isOpen_right).image_of_continuousOn
        (j₁.continuousOn.mono fun x hx => hU' hx.2)).union
          (((h₂.isCompact r hr).diff h₂.isCut.isOpen_left).image_of_continuousOn
            (j₂.continuousOn.mono fun x hx => hV' hx.2))).of_isClosed_subset
              ((isOpen_iUnion h3).union (isOpen_iUnion h4)).isClosed_compl fun z hz => ?_
      rcases hUV.ge (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · refine .inl ⟨x, ⟨fun h5 => hz (h5.imp (fun h6 => ?_) fun h6 => ?_), hx⟩, rfl⟩ <;>
          obtain ⟨i | i, p, hp, rfl⟩ := mem_iUnion.1 h6
        exacts [mem_iUnion.2 ⟨.inl i, p, hp, rfl⟩, i.elim, mem_iUnion.2 ⟨.inl i, p, hp, rfl⟩,
          i.elim]
      · refine .inr ⟨x, ⟨fun h5 => hz (h5.imp (fun h6 => ?_) fun h6 => ?_), hx⟩, rfl⟩ <;>
          obtain ⟨i | i, p, hp, rfl⟩ := mem_iUnion.1 h6
        exacts [i.elim, mem_iUnion.2 ⟨.inr i, p, hp, rfl⟩, i.elim,
          mem_iUnion.2 ⟨.inr i, p, hp, rfl⟩]
    exists_mem_target := fun V hVs hne => by
      have h3 {x : M₁} (hx : x ∈ j₁.source) :
          IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (j₁ ⁻¹' V) x := by
        obtain ⟨d, hd, -⟩ := hF₁.isPositive x hx
        exact (hVs (j₁ x)).preimage hd
      have h4 {y : M₂} (hy : y ∈ j₂.source) :
          IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (j₂ ⁻¹' V) y := by
        obtain ⟨d, hd, -⟩ := hF₂.isPositive y hy
        exact (hVs (j₂ y)).preimage hd
      by_cases h5 : (V ∩ j₁.target).Nonempty
      · obtain ⟨z, hz, hz'⟩ := h5
        obtain ⟨x, hx, rfl⟩ := j₁.image_source_eq_target.ge hz'
        obtain ⟨y, hy, ⟨i | i, h6⟩ | ⟨i | i, h6⟩⟩ :=
          hs (j₁ ⁻¹' V) (fun x hx => h3 (hs₁.ge hx)) ⟨x, hz, hs₁.le hx⟩
        exacts [⟨_, hy, .inl ⟨.inl i, mem_target_trans h6 (hU (h₁.incoming_inl i h6))⟩⟩, i.elim,
          ⟨_, hy, .inr ⟨.inl i, mem_target_trans h6 (hU (h₁.outgoing_inl i h6))⟩⟩, i.elim]
      · have h6 : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) (j₂.source ∩ j₂ ⁻¹' V) := fun x => by
          by_cases hx : x ∈ j₂.source
          · exact (h4 hx).congr ((j₂.open_source.eventually_mem hx).mono fun y hy =>
              (and_iff_right hy).symm)
          refine isClopenOnStratumAt ((h₂.isCut.isOpen_left.eventually_mem
            (not_not.1 fun h6 => hx (hV' h6))).mono fun y hy =>
              iff_of_false (fun h6 => ?_) fun h6 => hx h6.1)
          obtain ⟨p, hp, rfl⟩ := c₂.image_source_eq_target.ge
            ((hs₂.le h6.1).resolve_left (disjoint_left.1 h₂.isCut.disjoint hy))
          refine h5 ⟨_, h6.2, ?_⟩
          rw [← apply_eq hs₁ hs₂ hj h₁.isCut h₂.isCut (hc.ge hp)]
          exact j₁.map_source (hs₁.ge (.inr (c₁.map_source (hc.ge hp))))
        obtain ⟨z, hz⟩ := hne
        obtain ⟨y, hy, rfl⟩ := j₂.image_source_eq_target.ge
          ((hM.ge (mem_univ z)).resolve_left fun h7 => h5 ⟨z, hz, h7⟩)
        obtain ⟨y, hy, ⟨i | i, h7⟩ | ⟨i | i, h7⟩⟩ := h₂.exists_mem_target _ h6 ⟨y, hy, hz⟩
        exacts [i.elim, ⟨_, hy.2, .inl ⟨.inr i, mem_target_trans h7 hy.1⟩⟩,
          i.elim, ⟨_, hy.2, .inr ⟨.inr i, mem_target_trans h7 hy.1⟩⟩]
    isCut := isCut_trans hs₁ hs₂ hM hj h₁.isCut h₂.isCut _
    nonempty_left := h₁.nonempty_left.image j₁
    nonempty_right := h₂.nonempty_right.image j₂
    isMark := fun _ => (h₁.isMark ()).trans_agreesAlong hF₁
    disjoint_neck := hd
    incoming_inl := fun i => target_trans_subset (h₁.incoming_inl i)
    incoming_inr := fun i => target_trans_subset (h₂.incoming_inr i)
    outgoing_inl := fun k => target_trans_subset (h₁.outgoing_inl k)
    outgoing_inr := fun k => target_trans_subset (h₂.outgoing_inr k) }

end FurtherProofs.Orbifold
