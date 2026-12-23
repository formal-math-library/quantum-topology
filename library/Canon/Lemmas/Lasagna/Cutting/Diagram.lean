/-
A diagram cut along a ball whose sphere it crosses.
-/
import Canon.Lemmas.Lasagna.Cutting.Outside
import Canon.Lemmas.Lasagna.DiagramReindex

/-!
# Cutting a diagram along a ball

If a ball lies in the open unit ball, some balls of a diagram lie in its interior, the others are
disjoint from it and the surface crosses its sphere along a link, then the diagram arises by
inserting the diagram inside the ball into the diagram outside, which has the ball as an input
ball with that link.

## Main results

* `Lasagna.Diagram.exists_insertion_of_crosses`: a diagram cut along a crossed ball.
* `Lasagna.Diagram.exists_insertion_of_crosses_outer`: the same if all balls are outside.
* `Lasagna.Theory.of_evaluate_eq_of_insertion_outer`: the value of the cut diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **Cutting a diagram along a ball.**  A diagram whose first balls lie in the interior of a ball
of the open unit ball and whose other balls are disjoint from it, with surface crossing the
sphere along a link, is the insertion of a diagram into a diagram with this ball as an input
ball. -/
theorem Diagram.exists_insertion_of_crosses {κ₁ κ₂ : Type} [Finite κ₁] [Finite κ₂]
    {L₁ : κ₁ → SphereLink} {L₂ : κ₂ → SphereLink} {T : SphereLink}
    (D : Diagram (Sum.elim L₁ L₂) T) (b : Ball (Manifold.Orientation.euclidean 4)) (K : SphereLink)
    (hb : b.image ⊆ Metric.ball 0 1)
    (hin : ∀ j, (D.ball (.inl j)).image ⊆ b.toFun '' Metric.ball 0 1)
    (hout : ∀ i, Disjoint (D.ball (.inr i)).image b.image) (hK : D.surface.Crosses b K) :
    ∃ (D₁ : Diagram L₁ K) (D₂ : Diagram (fun i : Option κ₂ => i.elim K L₂) T),
      IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface ∧ D₂.ball none = b ∧
        (∀ i, D₂.ball (some i) = D.ball (.inr i)) ∧
        D₂.surface.carrier = D.surface.carrier \ b.toFun '' Metric.ball 0 1 ∧
        D₂.surface.frames =
          {q | q ∈ D.surface.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1} ∧
        D₂.surface.normal =
          {v | v ∈ D.surface.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1} ∧
        b.toFun '' D₁.surface.carrier = D.surface.carrier ∩ b.image ∧
        Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
            D₁.surface.frames = {q | q ∈ D.surface.frames ∧ q.1.proj ∈ b.image} ∧
        tangentMap (𝓡 4) (𝓡 4) b.toFun '' D₁.surface.normal =
          {v | v ∈ D.surface.normal ∧ v.proj ∈ b.image} := by
  set B := b.toFun '' Metric.ball 0 1
  have hBb : B ⊆ b.image := image_mono ball_subset_closedBall
  have hrange : ∀ i, range (D.ball i).sphereMap ⊆ (D.ball i).image := fun i =>
    range_subset_iff.2 fun p => mem_image_of_mem _ (sphere_subset_closedBall p.2)
  have hstd : ∀ p, Ball.standard.sphereMap p ∉ b.image := fun p hp => by
    have h : (p : E4) ∈ Metric.ball (0 : E4) 1 := hb hp
    rw [mem_ball_zero_iff, norm_eq_of_mem_sphere] at h
    exact lt_irrefl _ h
  have houtB : ∀ i, (D.ball (.inr i)).image ⊆ Bᶜ := fun i x hx hxB =>
    disjoint_left.1 (hout i) hx (hBb hxB)
  have hstdB : range Ball.standard.sphereMap ⊆ Bᶜ :=
    range_subset_iff.2 fun p hp => hstd p (hBb hp)
  -- the boundary inside the ball
  have hbd : D.surface.boundary ∩ b.image =
      ⋃ j, (D.ball (.inl j)).sphereMap '' (L₁ j).carrier := by
    rw [D.boundary_eq']
    refine Subset.antisymm ?_ (iUnion_subset fun j => ?_)
    · rintro x ⟨⟨p, -, rfl⟩ | hx, hxb⟩
      · exact absurd hxb (hstd p)
      · obtain ⟨j | k, q, hq, rfl⟩ := mem_iUnion.1 hx
        · exact mem_iUnion.2 ⟨j, q, hq, rfl⟩
        · exact (disjoint_left.1 (hout k) (hrange _ (mem_range_self q)) hxb).elim
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨.inl j, q, hq, rfl⟩),
        hBb (hin j (hrange _ (mem_range_self q)))⟩
  obtain ⟨D₁, hDb, hDc, hDf, hDn⟩ := D.surface.exists_diagram_of_crosses
    (fun j => D.ball (.inl j)) b K (fun _ _ h => D.disjoint' (Sum.inl_injective.ne h))
    (fun j => D.inter_image' (.inl j)) (fun j => D.crosses' (.inl j)) hin hbd hK
  obtain ⟨S, hSc, hSb, hSf, hSn, hSK, hSX⟩ := D.surface.exists_cut_outside b K
    (hbd ▸ iUnion_subset fun j => (image_subset_range _ _).trans ((hrange _).trans (hin j))) hK
  refine ⟨D₁, {
    ball := fun i => i.elim b fun k => D.ball (.inr k)
    surface := S
    disjoint' := fun i k hik => match i, k with
      | none, none => (hik rfl).elim
      | none, some k => (hout k).symm
      | some i, none => hout i
      | some i, some k => D.disjoint' fun h => hik (congrArg some (Sum.inr_injective h))
    inter_image' := fun i => match i with
      | none => hSK
      | some i => ?_
    crosses' := fun i => match i with
      | none => hSX
      | some i => (D.crosses' (.inr i)).of_cut (hSc.trans (Set.sdiff_eq _ _)) hSf hSn
          ((hrange _).trans (houtB i))
    image_subset' := fun i => match i with
      | none => hb
      | some i => D.image_subset' (.inr i)
    carrier_subset' := hSc.trans_subset (Set.sdiff_subset.trans D.carrier_subset')
    crosses_standard' := D.crosses_standard'.of_cut (hSc.trans (Set.sdiff_eq _ _)) hSf hSn hstdB
    boundary_eq' := ?_ }, ⟨hDb, fun j p _ => rfl,
      Surface.isUnionAlong_of_cut b hSc hSf hSn hDc hDf hDn⟩, rfl, fun i => rfl, hSc, hSf, hSn,
    hDc, hDf, hDn⟩
  · show S.carrier ∩ (D.ball (.inr i)).image = _
    rw [hSc, Set.sdiff_eq, inter_assoc, inter_eq_self_of_subset_right (houtB i)]
    exact D.inter_image' (.inr i)
  · rw [hSb, D.boundary_eq']
    ext x
    constructor
    · rintro (⟨hx | hx, hxb⟩ | hx)
      · exact Or.inl hx
      · obtain ⟨j | k, q, hq, rfl⟩ := mem_iUnion.1 hx
        · exact absurd (hBb (hin j (hrange _ (mem_range_self q)))) hxb
        · exact Or.inr (mem_iUnion.2 ⟨some k, q, hq, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨none, hx⟩)
    · rintro (⟨p, hp, rfl⟩ | hx)
      · exact Or.inl ⟨Or.inl ⟨p, hp, rfl⟩, hstd p⟩
      · obtain ⟨_ | k, hk⟩ := mem_iUnion.1 hx
        · exact Or.inr hk
        · obtain ⟨q, hq, rfl⟩ := hk
          exact Or.inl ⟨Or.inr (mem_iUnion.2 ⟨.inr k, q, hq, rfl⟩),
            fun h => disjoint_left.1 (hout k) (hrange _ (mem_range_self q)) h⟩

/-- **Cutting a diagram along a ball off its balls.**  A diagram whose balls are disjoint from a
ball of the open unit ball, with surface crossing its sphere along a link, is the insertion of a
diagram without balls into a diagram with this ball as an additional input ball. -/
theorem Diagram.exists_insertion_of_crosses_outer {κ : Type} [Finite κ] {L : κ → SphereLink}
    {T : SphereLink} (D : Diagram L T) (b : Ball (Manifold.Orientation.euclidean 4))
    (K : SphereLink) (hb : b.image ⊆ Metric.ball 0 1)
    (hout : ∀ i, Disjoint (D.ball i).image b.image) (hK : D.surface.Crosses b K) :
    ∃ (D₁ : Diagram (fun e : Empty => e.elim) K)
      (D₂ : Diagram (fun i : Option κ => i.elim K L) T),
      IsInsertion D₁ D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface ∧
        D₂.ball none = b ∧ (∀ i, D₂.ball (some i) = D.ball i) ∧
        D₂.surface.carrier = D.surface.carrier \ b.toFun '' Metric.ball 0 1 ∧
        D₂.surface.frames =
          {q | q ∈ D.surface.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1} ∧
        D₂.surface.normal =
          {v | v ∈ D.surface.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1} ∧
        b.toFun '' D₁.surface.carrier = D.surface.carrier ∩ b.image ∧
        Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
            D₁.surface.frames = {q | q ∈ D.surface.frames ∧ q.1.proj ∈ b.image} ∧
        tangentMap (𝓡 4) (𝓡 4) b.toFun '' D₁.surface.normal =
          {v | v ∈ D.surface.normal ∧ v.proj ∈ b.image} := by
  obtain ⟨D', hb', hS⟩ := D.exists_relabel_emptySum
  obtain ⟨D₁, D₂, h, hn, hs, h'⟩ := D'.exists_insertion_of_crosses b K hb (fun e => e.elim)
    (fun i => hb' ▸ hout i) (hS ▸ hK)
  refine ⟨D₁, D₂, hb' ▸ hS ▸ h, hn, fun i => (hs i).trans (congrFun hb' (.inr i)), ?_⟩
  rwa [hS] at h'

/-- **The value of a diagram cut along a ball off its balls.**  It is the value of the diagram
outside, the new ball being labelled by the value of the diagram inside. -/
theorem Theory.of_evaluate_eq_of_insertion_outer {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}
    {K T : SphereLink} (D₁ : Diagram (fun e : Empty => e.elim) K)
    (D₂ : Diagram (fun i : Option κ => i.elim K L) T) (D : Diagram L T)
    (hins : IsInsertion D₁ D₂.ball D₂.surface (Sum.elim (fun e : Empty => e.elim) D.ball) D.surface)
    (d : κ → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    letI := optionOrder κ
    DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) =
      DirectSum.of (fun p => A.space T p)
        (D₂.surface.degree N fun i : Option κ =>
          i.elim (D₁.surface.degree N fun e : Empty => e.elim) d)
        (A.evaluate D₂ (fun i : Option κ => i.elim (D₁.surface.degree N fun e : Empty => e.elim) d)
          fun i => match i with
          | none => A.evaluate D₁ (fun e : Empty => e.elim) fun e => e.elim
          | some j => v j) := by
  let _ := sumOrder Empty κ
  let _ := optionOrder κ
  obtain ⟨D', hb, hS⟩ := D.exists_relabel_emptySum
  refine Eq.trans ?_ (A.evaluate_comp' D₁ D₂ D' (hb.symm ▸ hS.symm ▸ hins)
    (fun e : Empty => e.elim) d (fun e => e.elim) v)
  set e := Equiv.emptySum Empty κ
  have he : ∀ i j, (sumOrder Empty κ).lt i j → e i < e j := by
    rintro (i | i) (j | j) h
    · exact i.elim
    · exact i.elim
    · exact j.elim
    · exact Sum.lex_inr_inr.1 h
  refine (A.of_evaluate_eq_of_isCarriedTo D' D (f := Diffeomorph.refl _ _ ∞) (e := e)
    (g := fun _ => Diffeomorph.refl _ _ ∞)
    ⟨by simp [hS, Diffeomorph.coe_refl],
      by simp [hS, tangentMap_id, Prod.map, Diffeomorph.coe_refl],
      by simp [hS, tangentMap_id, Diffeomorph.coe_refl],
      fun i => match i with
        | .inl i => i.elim
        | .inr i => by simp [hb, e, Diffeomorph.coe_refl],
      fun i p => match i with
        | .inl i => i.elim
        | .inr i => by simp [hb, e, Diffeomorph.coe_refl],
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun i => match i with
        | .inl i => i.elim
        | .inr i => (L i).isMappedTo_refl⟩
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p _ => rfl) (d := Sum.elim (fun e : Empty => e.elim) d) (v := fun i => match i with
        | .inl i => i.elim
        | .inr i => v i) fun i => match i with
        | .inl i => i.elim
        | .inr i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans ?_
  rw [koszulSign_of_strictMono (e := e) (fun _ _ h => he _ _ h), Units.val_one, one_smul]
  congr 2
  funext i
  match i with
  | .inl i => exact i.elim
  | .inr i => rfl

end Lasagna

end
