/-
A filling cut along a ball whose sphere it crosses.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.Cutting.Outside

/-!
# Cutting a filling along a ball

If some balls of a filling lie in the interior of a ball, the others are disjoint from it and the
surface crosses its sphere along a link, then the filling arises by inserting the diagram inside
the ball into the filling outside, which has the ball as an input ball with that link.  The
surface outside is the surface with the open ball taken away.

## Main results

* `Lasagna.Filling.exists_insertion_of_crosses`: a filling cut along a crossed ball.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} [FiniteDimensional ℝ E]
  {bd : OrientedFramedLink I W}

/-- **Cutting along a ball.**  A filling whose first balls lie in the interior of a ball and whose
other balls are disjoint from it, with surface crossing the sphere along a link, is the insertion
of a diagram into a filling with this ball as an input ball. -/
theorem Filling.exists_insertion_of_crosses {κ₁ κ₂ : Type} [Finite κ₁] [Finite κ₂]
    {L₁ : κ₁ → SphereLink} {L₂ : κ₂ → SphereLink} (F : Filling o bd (Sum.elim L₁ L₂)) (b : Ball o)
    (K : SphereLink) (hbd : ∀ x ∈ bd.carrier, x ∉ b.image)
    (hin : ∀ j, (F.ball (.inl j)).image ⊆ b.toFun '' Metric.ball 0 1)
    (hout : ∀ i, Disjoint (F.ball (.inr i)).image b.image) (hK : F.surface.Crosses b K) :
    ∃ (D : Diagram L₁ K) (F₂ : Filling o bd fun i : Option κ₂ => i.elim K L₂),
      IsInsertion D F₂.ball F₂.surface F.ball F.surface ∧ F₂.ball none = b ∧
        (∀ i, F₂.ball (some i) = F.ball (.inr i)) ∧
        F₂.surface.carrier = F.surface.carrier \ b.toFun '' Metric.ball 0 1 ∧
        F₂.surface.frames =
          {q | q ∈ F.surface.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1} ∧
        F₂.surface.normal =
          {v | v ∈ F.surface.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1} ∧
        b.toFun '' D.surface.carrier = F.surface.carrier ∩ b.image := by
  set e : κ₁ ↪ κ₁ ⊕ κ₂ := ⟨Sum.inl, Sum.inl_injective⟩
  have hout' : ∀ i, i ∉ range e → Disjoint (F.ball i).image b.image := fun i hi => match i with
    | .inl j => absurd ⟨j, rfl⟩ hi
    | .inr k => hout k
  have hb := F.boundary_inter_image e b hbd hin hout'
  obtain ⟨D, hDb, hDc, hDf, hDn⟩ := F.exists_diagram_of_crosses_subfamily e b K hbd hin hout' hK
  have hrange : ∀ i, range (F.ball i).sphereMap ⊆ (F.ball i).image := fun i =>
    range_subset_iff.2 fun p => mem_image_of_mem _ (sphere_subset_closedBall p.2)
  obtain ⟨S, hSc, hSb, hSf, hSn, hSK, hSX⟩ := F.surface.exists_cut_outside b K
    (hb ▸ iUnion_subset fun j => (image_subset_range _ _).trans ((hrange _).trans (hin j))) hK
  have hBb : b.toFun '' Metric.ball 0 1 ⊆ b.image := image_mono ball_subset_closedBall
  have houtB : ∀ i, (F.ball (.inr i)).image ⊆ (b.toFun '' Metric.ball 0 1)ᶜ := fun i x hx hxB =>
    disjoint_left.1 (hout i) hx (hBb hxB)
  have hbdB : bd.carrier ⊆ (b.toFun '' Metric.ball 0 1)ᶜ := fun x hx hxB => hbd x hx (hBb hxB)
  refine ⟨D, {
    ball := fun i => i.elim b fun k => F.ball (.inr k)
    surface := S
    disjoint' := fun i k hik => match i, k with
      | none, none => (hik rfl).elim
      | none, some k => (hout k).symm
      | some i, none => hout i
      | some i, some k => F.disjoint' fun h => hik (congrArg some (Sum.inr_injective h))
    inter_image' := fun i => match i with
      | none => hSK
      | some i => ?_
    crosses' := fun i => match i with
      | none => hSX
      | some i => (F.crosses' (.inr i)).of_cut (hSc.trans (Set.sdiff_eq _ _)) hSf hSn
          ((hrange _).trans (houtB i))
    inter_boundary' := ?_
    crosses_boundary' := fun v hv => ?_
    framing_boundary' := fun v hv => ?_
    boundary_eq' := ?_ }, ⟨hDb, fun j p _ => rfl,
      Surface.isUnionAlong_of_cut b hSc hSf hSn hDc hDf hDn⟩, rfl, fun i => rfl, hSc, hSf, hSn,
    hDc⟩
  · show S.carrier ∩ (F.ball (.inr i)).image = _
    rw [hSc, Set.sdiff_eq, inter_assoc, inter_eq_self_of_subset_right (houtB i)]
    exact F.inter_image' (.inr i)
  · rw [hSc, Set.sdiff_eq, inter_right_comm, F.inter_boundary', inter_eq_left.2 hbdB]
  · obtain ⟨a, ha, hf⟩ := F.crosses_boundary' v hv
    exact ⟨a, ha, hSf ▸ ⟨hf, hbdB ⟨v, hv, rfl⟩⟩⟩
  · refine ⟨hSn ▸ ⟨(F.framing_boundary' hv).1, hbdB ?_⟩, (F.framing_boundary' hv).2⟩
    obtain ⟨n, Kl, ν, -, -, hνp, -, ht, hf⟩ := bd.exists_parametrization'
    rw [hf] at hv
    obtain ⟨i, t, rfl⟩ := hv
    refine ⟨⟨Kl i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I (Kl i) t (1 : ℝ)⟩, ?_, (hνp i t).symm⟩
    rw [ht]
    exact ⟨i, t, 1, one_pos, rfl⟩
  · rw [hSb, F.boundary_eq']
    ext x
    constructor
    · rintro (⟨hx | hx, hxb⟩ | hx)
      · exact Or.inl hx
      · obtain ⟨j | k, q, hq, rfl⟩ := mem_iUnion.1 hx
        · exact absurd (hBb (hin j (hrange _ (mem_range_self q)))) hxb
        · exact Or.inr (mem_iUnion.2 ⟨some k, q, hq, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨none, hx⟩)
    · rintro (hx | hx)
      · exact Or.inl ⟨Or.inl hx, hbd x hx⟩
      · obtain ⟨_ | k, hk⟩ := mem_iUnion.1 hx
        · exact Or.inr hk
        · obtain ⟨q, hq, rfl⟩ := hk
          exact Or.inl ⟨Or.inr (mem_iUnion.2 ⟨.inr k, q, hq, rfl⟩),
            fun h => disjoint_left.1 (hout k) (hrange _ (mem_range_self q)) h⟩

end Lasagna

end
