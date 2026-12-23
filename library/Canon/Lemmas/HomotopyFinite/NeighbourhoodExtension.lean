/-
Compact manifolds are retracts of grid complexes.
-/
import Canon.Lemmas.HomotopyFinite.GridComplex
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.PartitionOfUnity

/-!
# Neighbourhood extension and retracts of grid complexes

A set `V` of a space `Y` has the neighbourhood extension property when maps into `V` from the
relatively closed subsets of open sets of completely normal spaces extend to open neighbourhoods.
An open set homeomorphic to an open set of a space with the Tietze extension property has it, and
so has, by Hanner's argument, a union of two open sets that have it.  Hence a compact Hausdorff
space with charts in such a model is a retract of a grid complex.

## Main results

* `HomotopyFinite.HasNeighbourhoodExtension.union`: Hanner's theorem for two open sets.
* `HomotopyFinite.exists_retract_gridComplex`: the retraction.
* `HomotopyFinite.exists_retract_gridComplex_euclidean`,
  `HomotopyFinite.exists_retract_gridComplex_halfSpace`: compact manifolds without and with
  boundary.
-/

open Set Topology Filter
open scoped Manifold

noncomputable section

universe u v w

namespace HomotopyFinite

variable {Y : Type v} [TopologicalSpace Y]

/-- Maps into an open subset of `V` from a closed subset of an open subset of `E` extend to an
open neighbourhood. -/
def HasNeighbourhoodExtension (E : Type u) [TopologicalSpace E] (V : Set Y) : Prop :=
  ∀ V' : Set Y, IsOpen V' → V' ⊆ V → ∀ (W F : Set E) (f : E → Y), IsOpen W → IsClosed F →
    ContinuousOn f (F ∩ W) → MapsTo f (F ∩ W) V' →
      ∃ (U : Set E) (g : E → Y), IsOpen U ∧ F ∩ W ⊆ U ∧ U ⊆ W ∧ ContinuousOn g U ∧
        MapsTo g U V' ∧ EqOn g f (F ∩ W)

variable {E : Type u} [TopologicalSpace E]

/-- The empty set has the property. -/
theorem hasNeighbourhoodExtension_empty : HasNeighbourhoodExtension E (∅ : Set Y) := by
  intro V' _ hV W F f _ _ _ hf
  have hempty : F ∩ W = ∅ := eq_empty_of_forall_notMem fun x hx => hV (hf hx)
  exact ⟨∅, f, isOpen_empty, hempty.subset, empty_subset _, continuousOn_empty _,
    mapsTo_empty _ _, fun _ _ => rfl⟩

/-- The source of a chart in a space with the Tietze extension property has it. -/
theorem hasNeighbourhoodExtension_source [T5Space E] {H : Type w} [TopologicalSpace H] [Nonempty H]
    [TietzeExtension.{u} H] (φ : OpenPartialHomeomorph Y H) :
    HasNeighbourhoodExtension E φ.source := by
  classical
  intro V' hV'o hV' W F f hW hF hf hfV
  let s : Set W := Subtype.val ⁻¹' F
  let f' : C(s, H) := ⟨fun x => φ (f x.1.1),
    φ.continuousOn.comp_continuous (hf.comp_continuous (continuous_subtype_val.comp
      continuous_subtype_val) fun x => ⟨x.2, x.1.2⟩) fun x => hV' (hfV ⟨x.2, x.1.2⟩)⟩
  obtain ⟨G, hG⟩ := f'.exists_restrict_eq (hF.preimage continuous_subtype_val)
  let G' : E → H := fun x => if h : x ∈ W then G ⟨x, h⟩ else Classical.arbitrary H
  have hGc : ContinuousOn G' W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr fun x => by simp [G']
  have hGf : ∀ x ∈ F ∩ W, G' x = φ (f x) := fun x hx => by
    simp only [G', dif_pos hx.2]
    exact DFunLike.congr_fun hG ⟨⟨x, hx.2⟩, hx.1⟩
  have hOpen : IsOpen (φ.target ∩ φ.symm ⁻¹' V') := φ.isOpen_inter_preimage_symm hV'o
  refine ⟨W ∩ G' ⁻¹' (φ.target ∩ φ.symm ⁻¹' V'), fun x => φ.symm (G' x),
    hGc.isOpen_inter_preimage hW hOpen, fun x hx => ⟨hx.2, ?_⟩, inter_subset_left,
    φ.continuousOn_symm.comp (hGc.mono inter_subset_left) fun x hx => hx.2.1,
    fun x hx => hx.2.2, fun x hx => ?_⟩
  · rw [mem_preimage, hGf x hx]
    exact ⟨φ.map_source (hV' (hfV hx)), by
      rw [mem_preimage, φ.left_inv (hV' (hfV hx))]; exact hfV hx⟩
  · change φ.symm (G' x) = f x
    rw [hGf x hx, φ.left_inv (hV' (hfV hx))]

/-- **Hanner's theorem.**  A union of two open sets with the property has it. -/
theorem HasNeighbourhoodExtension.union [T5Space E] {V₁ V₂ : Set Y} (h₁ : IsOpen V₁)
    (h₂ : IsOpen V₂) (hV₁ : HasNeighbourhoodExtension E V₁)
    (hV₂ : HasNeighbourhoodExtension E V₂) : HasNeighbourhoodExtension E (V₁ ∪ V₂) := by
  classical
  intro V' hV'o hV' W F f hW hF hf hfV
  obtain ⟨u₁, hu₁, hu₁A⟩ := continuousOn_iff_isClosed.1 hf _ h₂.isClosed_compl
  obtain ⟨u₂, hu₂, hu₂A⟩ := continuousOn_iff_isClosed.1 hf _ h₁.isClosed_compl
  -- the parts that must go into one of the two sets
  let A₁ : Set E := u₁ ∩ F ∩ W
  let A₂ : Set E := u₂ ∩ F ∩ W
  have hA₁ : ∀ x, x ∈ A₁ ↔ x ∈ F ∩ W ∧ f x ∉ V₂ := fun x => by
    have : x ∈ u₁ ∩ (F ∩ W) ↔ x ∈ f ⁻¹' V₂ᶜ ∩ (F ∩ W) := by rw [hu₁A]
    simp only [A₁, mem_inter_iff, mem_preimage, mem_compl_iff] at this ⊢
    tauto
  have hA₂ : ∀ x, x ∈ A₂ ↔ x ∈ F ∩ W ∧ f x ∉ V₁ := fun x => by
    have : x ∈ u₂ ∩ (F ∩ W) ↔ x ∈ f ⁻¹' V₁ᶜ ∩ (F ∩ W) := by rw [hu₂A]
    simp only [A₂, mem_inter_iff, mem_preimage, mem_compl_iff] at this ⊢
    tauto
  have hA₁₂ : ∀ x, x ∈ A₁ → x ∉ A₂ := fun x h h' =>
    (hV' (hfV ((hA₁ x).1 h).1)).elim ((hA₂ x).1 h').2 ((hA₁ x).1 h).2
  have hcl : ∀ {u : Set E}, IsClosed u → closure (u ∩ F ∩ W) ∩ W ⊆ u ∩ F ∩ W := fun {u} hu x hx =>
    ⟨(hu.inter hF).closure_subset_iff.2 inter_subset_left hx.1, hx.2⟩
  obtain ⟨O₁, O₂, hO₁, hO₂, hAO₁, hAO₂, hO₁₂⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal (s := A₁) (t := A₂)
      (disjoint_left.2 fun x hx hx' => hA₁₂ x (hcl hu₁ ⟨hx, hx'.2⟩) hx')
      (disjoint_left.2 fun x hx hx' => hA₁₂ x hx (hcl hu₂ ⟨hx', hx.2⟩)))
  -- into the intersection
  obtain ⟨U₀, g₀, hU₀, hFU₀, hU₀W, hg₀, hg₀V, hg₀f⟩ := hV₁ (V' ∩ V₁ ∩ V₂)
    ((hV'o.inter h₁).inter h₂) (inter_subset_left.trans inter_subset_right) W
    (F ∩ (O₁ ∪ O₂)ᶜ) f hW (hF.inter (hO₁.union hO₂).isClosed_compl)
    (hf.mono (inter_subset_inter_left _ inter_subset_left)) fun x hx => by
      have hxA : x ∈ F ∩ W := ⟨hx.1.1, hx.2⟩
      refine ⟨⟨hfV hxA, ?_⟩, ?_⟩
      · exact by_contra fun h => hx.1.2 (Or.inr (hAO₂ ((hA₂ x).2 ⟨hxA, h⟩)))
      · exact by_contra fun h => hx.1.2 (Or.inl (hAO₁ ((hA₁ x).2 ⟨hxA, h⟩)))
  let A₀ : Set E := F ∩ (O₁ ∪ O₂)ᶜ ∩ W
  obtain ⟨P, Q, hP, hQ, hA₀P, hWQ, hPQ⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal (s := A₀) (t := W \ U₀)
      (disjoint_left.2 fun x hx hx' => hx'.2 (hFU₀
        ⟨(hF.inter (hO₁.union hO₂).isClosed_compl).closure_subset_iff.2 inter_subset_left hx,
          hx'.1⟩))
      (disjoint_left.2 fun x hx hx' => by
        have : U₀ ∩ closure (W \ U₀) ⊆ ∅ := hU₀.inter_closure.trans (by simp)
        exact this ⟨hFU₀ hx, hx'⟩))
  let C₀ : Set E := closure P ∩ (O₁ ∪ O₂)ᶜ ∩ W
  have hC₀U : C₀ ⊆ U₀ := fun x hx => by_contra fun h => by
    have : Q ∩ closure P ⊆ ∅ := hQ.inter_closure.trans (by simp [hPQ.symm.inter_eq])
    exact this ⟨hWQ ⟨hx.2, h⟩, hx.1.1⟩
  have hg₀A : ∀ x ∈ C₀, x ∈ F → g₀ x = f x := fun x hx hxF =>
    hg₀f ⟨⟨hxF, hx.1.2⟩, hx.2⟩
  -- extension on each side
  have side : ∀ {O : Set E} {T : Set Y}, IsOpen T → HasNeighbourhoodExtension E T →
      IsOpen O → (∀ x ∈ F ∩ W, x ∉ O → f x ∈ T) → (∀ x ∈ C₀, g₀ x ∈ T) →
      ∃ (U : Set E) (g : E → Y), IsOpen U ∧ (F ∩ Oᶜ ∩ W) ∪ C₀ ⊆ U ∧ ContinuousOn g U ∧
        MapsTo g U V' ∧ (∀ x ∈ F ∩ W, x ∉ O → g x = f x) ∧ EqOn g g₀ C₀ := by
    intro O T hTo hT hO hfT hgT
    let b : E → Y := fun x => if x ∈ F then f x else g₀ x
    let B : Set E := (F ∩ Oᶜ) ∪ (closure P ∩ (O₁ ∪ O₂)ᶜ)
    have hBW : B ∩ W = (F ∩ Oᶜ ∩ W) ∪ C₀ := union_inter_distrib_right _ _ _
    have hb₁ : EqOn b f (F ∩ Oᶜ ∩ W) := fun x hx => if_pos hx.1.1
    have hb₀ : EqOn b g₀ C₀ := fun x hx => by
      simp only [b]
      split_ifs with h
      exacts [(hg₀A x hx h).symm, rfl]
    have hbc : ContinuousOn b (B ∩ W) := by
      refine ContinuousOn.mono (s := (F ∩ Oᶜ ∩ W) ∪ C₀) ?_ hBW.subset
      intro x hx
      have hxW : x ∈ W := hx.elim (fun h => h.2) fun h => h.2
      refine ContinuousWithinAt.union ?_ ?_
      · by_cases h : x ∈ F ∩ Oᶜ ∩ W
        · exact (((hf.mono fun y hy => ⟨hy.1.1, hy.2⟩) x h).congr (fun y hy => hb₁ hy) (hb₁ h))
        · refine continuousWithinAt_of_notMem_closure fun hc => h ⟨?_, hxW⟩
          exact (hF.inter hO.isClosed_compl).closure_subset_iff.2 inter_subset_left hc
      · by_cases h : x ∈ C₀
        · exact (((hg₀.mono hC₀U) x h).congr (fun y hy => hb₀ hy) (hb₀ h))
        · refine continuousWithinAt_of_notMem_closure fun hc => h ⟨?_, hxW⟩
          exact (isClosed_closure.inter (hO₁.union hO₂).isClosed_compl).closure_subset_iff.2
            inter_subset_left hc
    obtain ⟨U, g, hU, hBU, -, hg, hgV, hgb⟩ := hT (V' ∩ T) (hV'o.inter hTo) inter_subset_right
      W B b hW ((hF.inter hO.isClosed_compl).union (isClosed_closure.inter
        (hO₁.union hO₂).isClosed_compl)) hbc fun x hx => by
        rcases hBW.subset hx with h | h
        · rw [hb₁ h]
          exact ⟨hfV ⟨h.1.1, h.2⟩, hfT x ⟨h.1.1, h.2⟩ h.1.2⟩
        · rw [hb₀ h]
          exact ⟨(hg₀V (hC₀U h)).1.1, hgT x h⟩
    exact ⟨U, g, hU, hBW.symm.subset.trans hBU, hg, fun x hx => (hgV hx).1,
      fun x hx hxO => (hgb ⟨Or.inl ⟨hx.1, hxO⟩, hx.2⟩).trans (hb₁ ⟨⟨hx.1, hxO⟩, hx.2⟩),
      fun x hx => (hgb ⟨Or.inr hx.1, hx.2⟩).trans (hb₀ hx)⟩
  obtain ⟨U₁, g₁, hU₁, hBU₁, hg₁, hg₁V, hg₁f, hg₁₀⟩ := side h₁ hV₁ hO₂
    (fun x hx hxO => by_contra fun h => hxO (hAO₂ ((hA₂ x).2 ⟨hx, h⟩)))
    (fun x hx => (hg₀V (hC₀U hx)).1.2)
  obtain ⟨U₂, g₂, hU₂, hBU₂, hg₂, hg₂V, hg₂f, hg₂₀⟩ := side h₂ hV₂ hO₁
    (fun x hx hxO => by_contra fun h => hxO (hAO₁ ((hA₁ x).2 ⟨hx, h⟩)))
    (fun x hx => (hg₀V (hC₀U hx)).2)
  let U : Set E := W ∩ ((O₁ ∩ U₁) ∪ (O₂ ∩ U₂) ∪ (P ∩ U₁ ∩ U₂))
  have hU : IsOpen U :=
    hW.inter (((hO₁.inter hU₁).union (hO₂.inter hU₂)).union ((hP.inter hU₁).inter hU₂))
  have hnot : ∀ x, x ∈ O₁ → x ∉ O₂ := fun x h h' => disjoint_left.1 hO₁₂ h h'
  refine ⟨U, fun x => if x ∈ O₂ then g₂ x else g₁ x, hU, fun x hx => ⟨hx.2, ?_⟩,
    inter_subset_left, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h₁' : x ∈ O₁
    · exact Or.inl (Or.inl ⟨h₁', hBU₁ (Or.inl ⟨⟨hx.1, hnot x h₁'⟩, hx.2⟩)⟩)
    by_cases h₂' : x ∈ O₂
    · exact Or.inl (Or.inr ⟨h₂', hBU₂ (Or.inl ⟨⟨hx.1, h₁'⟩, hx.2⟩)⟩)
    exact Or.inr ⟨⟨hA₀P ⟨⟨hx.1, by simp [h₁', h₂']⟩, hx.2⟩, hBU₁ (Or.inl ⟨⟨hx.1, h₂'⟩, hx.2⟩)⟩,
      hBU₂ (Or.inl ⟨⟨hx.1, h₁'⟩, hx.2⟩)⟩
  · obtain ⟨hxW, hx⟩ := hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h₂' : x ∈ O₂
    · have hxU : x ∈ U₂ := by
        rcases hx with (h | h) | h
        exacts [absurd h₂' (hnot x h.1), h.2, h.2]
      refine (hg₂.continuousAt (hU₂.mem_nhds hxU)).congr ?_
      filter_upwards [hO₂.mem_nhds h₂'] with y hy using (if_pos hy).symm
    have hxU : x ∈ U₁ := by
      rcases hx with (h | h) | h
      exacts [h.2, absurd h.1 h₂', h.1.2]
    by_cases h₁' : x ∈ O₁
    · refine (hg₁.continuousAt (hU₁.mem_nhds hxU)).congr ?_
      filter_upwards [hO₁.mem_nhds h₁'] with y hy using (if_neg (hnot y hy)).symm
    obtain ⟨⟨hxP, -⟩, hxU₂⟩ : x ∈ P ∩ U₁ ∩ U₂ := by
      rcases hx with (h | h) | h
      exacts [absurd h.1 h₁', absurd h.1 h₂', h]
    have hxC : x ∈ C₀ := ⟨⟨subset_closure hxP, by simp [h₁', h₂']⟩, hxW⟩
    change Tendsto _ (𝓝 x) (𝓝 (if x ∈ O₂ then g₂ x else g₁ x))
    rw [if_neg h₂']
    refine Tendsto.if' ?_ (hg₁.continuousAt (hU₁.mem_nhds hxU))
    rw [(hg₁₀ hxC).trans (hg₂₀ hxC).symm]
    exact hg₂.continuousAt (hU₂.mem_nhds hxU₂)
  · obtain ⟨-, hx⟩ := hx
    dsimp only
    split_ifs with h₂'
    · rcases hx with (h | h) | h
      exacts [absurd h₂' (hnot x h.1), hg₂V h.2, hg₂V h.2]
    · rcases hx with (h | h) | h
      exacts [hg₁V h.2, absurd h.1 h₂', hg₁V h.1.2]
  · dsimp only
    split_ifs with h₂'
    · exact hg₂f x hx fun h => hnot x h h₂'
    · exact hg₁f x hx h₂'

/-- A union of finitely many open sets with the property has it. -/
theorem hasNeighbourhoodExtension_biUnion [T5Space E] {α : Type*} (t : Finset α) (V : α → Set Y)
    (ho : ∀ a, IsOpen (V a)) (h : ∀ a, HasNeighbourhoodExtension E (V a)) :
    HasNeighbourhoodExtension E (⋃ a ∈ t, V a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasNeighbourhoodExtension_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a).union (ho a) (isOpen_biUnion fun b _ => ho b) ih

/-- **Retracts of grid complexes.**  A compact Hausdorff space with charts in a space which has
the Tietze extension property and embeds in a coordinate space is a retract of a grid complex. -/
theorem exists_retract_gridComplex (M : Type v) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {H : Type w} [TopologicalSpace H] [Nonempty H] [TietzeExtension.{0} H] [ChartedSpace H M]
    {d : ℕ} (j : C(H, Fin d → ℝ)) (hj : Function.Injective j) :
    ∃ (N : ℕ) (K : Finset (GridCell (Fin N))) (_ : IsComplex K) (e : C(M, support K))
      (r : C(support K, M)), ∀ m, r (e m) = m := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have : IsEmpty (support (∅ : Finset (GridCell (Fin 0)))) :=
      ⟨fun x => by simpa [support] using x.2⟩
    exact ⟨0, ∅, isComplex_empty, ⟨isEmptyElim, continuous_of_discreteTopology⟩,
      ⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim⟩
  | inr hM =>
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  obtain ⟨lam, hlam⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun i : t => (chartAt H i.1).source) (fun i => (chartAt H i.1).open_source)
    (locallyFinite_of_finite _) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  -- the coordinates of the embedding
  let q : t × Option (Fin d) → M → ℝ := fun p m =>
    p.2.elim (lam p.1 m) fun k => lam p.1 m * j (chartAt H p.1.1 m) k
  have hq : ∀ p, Continuous (q p) := by
    rintro ⟨i, - | k⟩
    · exact (lam i).continuous
    · refine continuous_iff_continuousAt.2 fun m => ?_
      by_cases hm : m ∈ tsupport (lam i)
      · exact (lam i).continuous.continuousAt.mul (((continuous_apply k).comp
          j.continuous).continuousAt.comp ((chartAt H i.1).continuousAt (hlam i hm)))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hm] with y hy
        simp [q, hy]
  let σ := Fintype.equivFin (t × Option (Fin d))
  let e₀ : C(M, Fin (Fintype.card (t × Option (Fin d))) → ℝ) :=
    ⟨fun m c => q (σ.symm c) m, continuous_pi fun c => hq _⟩
  have he₀ : Function.Injective e₀ := by
    intro m m' h
    have hp : ∀ p, q p m = q p m' := fun p => by simpa [e₀] using congrFun h (σ p)
    obtain ⟨i, hi⟩ := lam.exists_pos (mem_univ m)
    have hii : lam i m = lam i m' := hp (i, none)
    have hjj : j (chartAt H i.1 m) = j (chartAt H i.1 m') := funext fun k => by
      have := hp (i, some k)
      simp only [q, Option.elim_some, ← hii] at this
      exact mul_left_cancel₀ hi.ne' this
    exact (chartAt H i.1).injOn (hlam i (subset_tsupport _ hi.ne'))
      (hlam i (subset_tsupport _ (hii ▸ hi.ne' : lam i m' ≠ 0))) (hj hjj)
  have hemb : IsClosedEmbedding e₀ := e₀.continuous.isClosedEmbedding he₀
  have hcont : ContinuousOn (Function.invFun e₀) (range e₀) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hemb.isEmbedding.toHomeomorph.symm.continuous.congr fun y => ?_
    obtain ⟨m, hm⟩ := hemb.isEmbedding.toHomeomorph.surjective y
    subst hm
    rw [Homeomorph.symm_apply_apply]
    exact (Function.leftInverse_invFun he₀ m).symm
  obtain ⟨U, g, hU, hrU, -, hg, -, hgf⟩ := (hasNeighbourhoodExtension_biUnion
      (E := Fin (Fintype.card (t × Option (Fin d))) → ℝ) t (fun x : M => (chartAt H x).source)
      (fun x => (chartAt H x).open_source) fun x => hasNeighbourhoodExtension_source (chartAt H x))
    univ isOpen_univ ht univ (range e₀) (Function.invFun e₀) isOpen_univ hemb.isClosed_range
    (hcont.mono inter_subset_left) (mapsTo_univ _ _)
  rw [inter_univ] at hrU hgf
  obtain ⟨s, K, hs, hK, hAK, hKU⟩ :=
    exists_isComplex_of_isCompact (isCompact_range e₀.continuous) hU hrU
  refine ⟨_, K, hK, ⟨fun m => ⟨s • e₀ m, hAK _ ⟨m, rfl⟩⟩,
      (e₀.continuous.const_smul s).subtype_mk _⟩,
    ⟨fun y => g (s⁻¹ • (y : Fin _ → ℝ)),
      hg.comp_continuous (by fun_prop) fun y => hKU y y.2⟩, fun m => ?_⟩
  change g (s⁻¹ • s • e₀ m) = m
  rw [inv_smul_smul₀ hs.ne', hgf ⟨m, rfl⟩]
  exact Function.leftInverse_invFun he₀ m

/-- A compact manifold is a retract of a grid complex. -/
theorem exists_retract_gridComplex_euclidean (M : Type v) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ∃ (N : ℕ) (K : Finset (GridCell (Fin N))) (_ : IsComplex K) (e : C(M, support K))
      (r : C(support K, M)), ∀ m, r (e m) = m :=
  exists_retract_gridComplex M (H := EuclideanSpace ℝ (Fin n))
    ⟨fun x i => x i, by fun_prop⟩ fun x y h => PiLp.ext (congrFun h)

/-- A compact manifold with boundary is a retract of a grid complex. -/
theorem exists_retract_gridComplex_halfSpace (M : Type v) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] (n : ℕ) [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] :
    ∃ (N : ℕ) (K : Finset (GridCell (Fin N))) (_ : IsComplex K) (e : C(M, support K))
      (r : C(support K, M)), ∀ m, r (e m) = m := by
  have : TietzeExtension.{0} (EuclideanHalfSpace n) :=
    TietzeExtension.of_retract (Z := EuclideanSpace ℝ (Fin n))
      ⟨𝓡∂ n, (𝓡∂ n).continuous⟩ ⟨(𝓡∂ n).symm, (𝓡∂ n).continuous_symm⟩
      (ContinuousMap.ext (𝓡∂ n).left_inv)
  exact exists_retract_gridComplex M (H := EuclideanHalfSpace n)
    ⟨fun x i => x.1 i, by fun_prop⟩ fun x y h => Subtype.ext (PiLp.ext (congrFun h))

end HomotopyFinite
