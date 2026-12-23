/-
Arcs of a punctured bordered surface that are homotopic into the boundary or to a corner arc.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.CornerArcs
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCusp
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Ideal
import Canon.Bridge.Proofs.MullerBasisProof.Reduction.Assembly
import Canon.Lemmas.Links2.Proofs.StatedTangle.ParallelArc
import Canon.Lemmas.Skein.CornerChartEnds

/-!
# Trivial arcs and corner arcs up to homotopy

In the proofs the trivial arcs and the arcs around a corner are told by homotopies.  Officially they
are told by what they cut off from the surface: a half-disc (`Skein.IsTrivialArc`), or a
neighbourhood of a boundary puncture (`Skein.IsCornerCurveAt`).  On a punctured bordered surface the
homotopies give the official conditions, since each component with boundary is the half-plane, the
half-plane without a boundary point, or glued from ideal triangles.

## Main results

* `Published2.Links.StatedTangle.isTrivialArc_of_homotopy`: a simple arc homotopic into the boundary
  is a trivial arc.
* `Published2.Links.StatedTangle.exists_forall_isCornerCurveAt`: the simple arcs that are not
  trivial and are parallel to the standard curve of a chart at a puncture are corner arcs at one
  puncture.
-/

open Set Topology Skein Surface
open Skein.PuncturedHalfPlane Surface.IdealRealization
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published2.Links.StatedTangle

section Component

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- A boundary point of a punctured bordered surface lies in a component that is the half-plane, the
half-plane without a boundary point, or glued from ideal triangles. -/
theorem exists_component
    {P : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M], Prop}
    (h₁ : ∀ (A E : Type) [Finite A] [Nonempty A] (side : A → Fin 3 → E) [Fact (SideLeTwo side)],
      (∀ e, ∃ f k, side f k = e) → P (IdealRealization side))
    (h₂ : P (EuclideanHalfSpace 2)) (h₃ : P puncturedHalfPlane)
    (hF : Surface.IsPuncturedBordered o) {x : F} (hx : x ∈ (𝓡∂ 2).boundary F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M) (j : M → F),
      P M ∧ IsEmbedding j ∧ IsClopen (range j) ∧
        (∀ y, j y ∈ (𝓡∂ 2).boundary F ↔ y ∈ (𝓡∂ 2).boundary M) ∧ x ∈ range j := by
  let C : TopologicalSpace.Opens F :=
    ⟨connectedComponent x, (Surface.isClopen_connectedComponent x).isOpen⟩
  have hC : IsClopen (C : Set F) := Surface.isClopen_connectedComponent x
  have hxC : x ∈ (C : Set F) := mem_connectedComponent
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hCb : ∀ y : C, (y : F) ∈ (𝓡∂ 2).boundary F ↔ y ∈ (𝓡∂ 2).boundary C := fun y => by
    rw [ModelWithCorners.boundary_open]
    rfl
  have hbord := hF.restrictOpens_of_isClosed C hC.isClosed ⟨x, hxC, hx⟩
  have key (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
      [IsManifold (𝓡∂ 2) ∞ M] (hP : P M) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ C) :
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
        (j : M → F), P M ∧ IsEmbedding j ∧ IsClopen (range j) ∧
        (∀ y, j y ∈ (𝓡∂ 2).boundary F ↔ y ∈ (𝓡∂ 2).boundary M) ∧ x ∈ range j := by
    have hr : range (fun y => (Φ y : F)) = C := by
      rw [← Subtype.range_coe (s := (C : Set F))]
      exact Function.Surjective.range_comp (f := Φ) Φ.surjective Subtype.val
    refine ⟨M, _, _, fun y => (Φ y : F), hP, IsEmbedding.subtypeVal.comp Φ.toHomeomorph.isEmbedding,
      hr ▸ hC, fun y => (hCb _).trans ?_, hr ▸ hxC⟩
    rw [← Φ.isLocalDiffeomorph.preimage_boundary (by simp)]
    rfl
  rcases hbord.exists_idealTriangulation_isSmooth_or_halfPlane ⟨⟨x, hxC⟩, (hCb _).1 hx⟩
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) with
    ⟨A, E, lam, hlam⟩ | ⟨Φ, -⟩ | ⟨V, Φ, hV, -⟩
  · have : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
    have := lam.finite_faces
    obtain ⟨Θ, -, -⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
    obtain ⟨f, -⟩ := IdealRealization.exists_rep (Θ.symm ⟨x, hxC⟩)
    have : Nonempty A := ⟨f⟩
    exact key _ (h₁ A E lam.side lam.side_surjective) Θ
  · exact key _ h₂ Φ.symm
  · obtain rfl : V = puncturedHalfPlane := SetLike.coe_injective hV
    exact key _ h₃ Φ.symm

end Component

/-- A curve in a surface that starts in a part that is open and closed lies in this part. -/
theorem exists_lift {F M X : Type*} [TopologicalSpace F] [TopologicalSpace M] [TopologicalSpace X]
    {j : M → F} (hj : IsEmbedding j) (hcl : IsClopen (range j)) {f : X → F} {s : Set X}
    (hf : ContinuousOn f s) (hs : IsPreconnected s) {x : X} (hx : x ∈ s) (hxj : f x ∈ range j) :
    ∃ g : X → M, ContinuousOn g s ∧ ∀ y ∈ s, j (g y) = f y := by
  have hsub : f '' s ⊆ range j :=
    (hs.image f hf).subset_isClopen hcl ⟨_, mem_image_of_mem f hx, hxj⟩
  have : Nonempty M := hxj.nonempty
  choose! g hg using fun y (hy : y ∈ s) => hsub (mem_image_of_mem f hy)
  exact ⟨g, hj.isInducing.continuousOn_iff.2 (hf.congr hg), hg⟩

/-- A curve that goes to a simple arc in an open and closed part is a simple arc. -/
theorem IsSimpleArc.of_comp {F M : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {γ : ℝ → F} (hγ : IsSimpleArc γ) {j : M → F}
    (hb : ∀ y, j y ∈ (𝓡∂ 2).boundary F ↔ y ∈ (𝓡∂ 2).boundary M) {γ' : ℝ → M}
    (hc : ContinuousOn γ' (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, j (γ' t) = γ t) :
    IsSimpleArc γ' :=
  ⟨hc, fun s hs t ht e => hγ.injOn hs ht (by rw [← h s hs, ← h t ht, e]),
    fun t ht => by rw [← hb, h t ht]; exact hγ.mem_boundary_iff t ht⟩

section Trivial

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- In the half-plane every simple arc is trivial. -/
theorem isTrivialArc_halfPlane {γ : ℝ → EuclideanHalfSpace 2} (hγ : IsSimpleArc γ) :
    IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) := by
  have := MullerBigon.t2Space_halfPlane
  have := MullerBigon.secondCountableTopology_halfPlane
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  have hline : IsEmbedding bd :=
    Function.LeftInverse.isEmbedding (f := fun x : EuclideanHalfSpace 2 => x.1 1)
      (fun t => by simp [bd]) continuous_val_one continuous_bd
  have hend : ∀ t, t = 0 ∨ t = 1 → bd ((γ t).1 1) = γ t := fun t ht => by
    have hm := (hγ.mem_boundary_iff t (by rcases ht with rfl | rfl <;> simp)).2 ht
    exact ext_val (by
      simp [bd, (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 hm]) (by simp [bd])
  let P : Path (γ 0) (γ 1) := ⟨⟨fun t => γ t, hγ.continuousOn.domRestrict⟩, by simp, by simp⟩
  let ρ : Path (γ 0) (γ 1) :=
    { toFun := fun t => bd ((1 - (t : ℝ)) * (γ 0).1 1 + (t : ℝ) * (γ 1).1 1)
      continuous_toFun := continuous_bd.comp (by fun_prop)
      source' := by simpa using hend 0 (Or.inl rfl)
      target' := by simpa using hend 1 (Or.inr rfl) }
  have hP : range P = γ '' Icc 0 1 := by
    ext y
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩
  rw [← hP]
  exact isTrivialArc_of_homotopic_boundary (γ := P) (ρ := ρ)
    (fun s t h => Subtype.ext (hγ.injOn s.2 t.2 h))
    (fun t => (hγ.mem_boundary_iff t t.2).trans (by simp)) hline
    (fun s => (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by simp [bd]))
    (range_subset_iff.2 fun t => mem_range_self _) (SimplyConnectedSpace.paths_homotopic P ρ)

/-- **Arcs homotopic into the boundary.**  A simple arc of a punctured bordered surface that is
homotopic, the ends staying fixed, to a curve in the boundary cuts off a half-disc. -/
theorem isTrivialArc_of_homotopy (hF : Surface.IsPuncturedBordered o) {γ : ℝ → F}
    (hγ : IsSimpleArc γ) {H : ℝ × ℝ → F} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) ∈ (𝓡∂ 2).boundary F)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) :
    IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) := by
  have hI₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hI₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨M, _, _, j, hP, hj, hcl, hb, hx⟩ := exists_component
    (P := fun M [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] =>
      ∀ γ : ℝ → M, IsSimpleArc γ → ∀ H : ℝ × ℝ → M, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t) →
        (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) ∈ (𝓡∂ 2).boundary M) →
        (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) →
        IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1))
    (fun A E _ _ side _ hsurj γ hγ H hH h₀ h₁ he =>
      IdealRealization.isTrivialArc_image_of_homotopy_boundary hsurj hγ.continuousOn hγ.injOn
        hγ.mem_boundary_iff hH h₀ h₁ he)
    (fun γ hγ _ _ _ _ _ => isTrivialArc_halfPlane hγ)
    (fun γ hγ H hH h₀ h₁ he => by
      refine MullerBigon.isTrivialArc_of_re_neg_iff hγ.continuousOn hγ.injOn hγ.mem_boundary_iff ?_
      have hc : ContinuousOn (fun t => (MullerBigon.coord (H (1, t))).re) (Icc 0 1) := by
        simp only [MullerBigon.coord_re]
        exact ((continuous_val_one.comp continuous_subtype_val).neg).comp_continuousOn
          (hH.comp (by fun_prop) fun t ht => ⟨hI₁, ht⟩)
      have hne : ∀ t ∈ Icc (0 : ℝ) 1, (MullerBigon.coord (H (1, t))).re ≠ 0 := fun t ht => by
        rw [MullerBigon.coord_re, neg_ne_zero]
        exact val_one_ne_zero_of_mem_boundary (h₁ t ht)
      rw [← (he 1 hI₁).1, ← (he 1 hI₁).2]
      have ho := (isPreconnected_Icc.image _ hc).ordConnected
      constructor <;> intro h <;> by_contra h'
      · obtain ⟨t, ht, e⟩ := ho.out (mem_image_of_mem _ hI₀) (mem_image_of_mem _ hI₁)
          ⟨h.le, not_lt.1 h'⟩
        exact hne t ht e
      · obtain ⟨t, ht, e⟩ := ho.out (mem_image_of_mem _ hI₁) (mem_image_of_mem _ hI₀)
          ⟨h.le, not_lt.1 h'⟩
        exact hne t ht e) hF
    ((hγ.mem_boundary_iff 0 hI₀).2 (Or.inl rfl))
  obtain ⟨G, hG, hGj⟩ := exists_lift hj hcl hH (isPreconnected_Icc.prod isPreconnected_Icc)
    (x := ((0 : ℝ), (0 : ℝ))) ⟨hI₀, hI₀⟩ (by rwa [h₀ 0 hI₀])
  have hγj : ∀ t ∈ Icc (0 : ℝ) 1, j (G (0, t)) = γ t := fun t ht => by
    rw [hGj _ ⟨hI₀, ht⟩, h₀ t ht]
  have hγ' : IsSimpleArc fun t => G (0, t) := hγ.of_comp hb (hG.comp (by fun_prop)
    fun t ht => ⟨hI₀, ht⟩) hγj
  have hP := hP _ hγ' G hG (fun _ _ => rfl)
    (fun t ht => (hb _).1 (by rw [hGj _ ⟨hI₁, ht⟩]; exact h₁ t ht))
    fun s hs => ⟨hj.injective ?_, hj.injective ?_⟩
  · rw [← isTrivialArc_image_iff hj hcl hb, image_image, image_congr hγj] at hP
    exact hP
  · rw [hGj _ ⟨hs, hI₀⟩, hGj _ ⟨hI₀, hI₀⟩, (he s hs).1, (he 0 hI₀).1]
  · rw [hGj _ ⟨hs, hI₁⟩, hGj _ ⟨hI₀, hI₁⟩, (he s hs).2, (he 0 hI₀).2]

end Trivial

section Fan

variable {A E : Type*} {side : A → Fin 3 → E} [Finite A] [hs : Fact (SideLeTwo side)]

omit [Finite A] in
/-- A path in the boundary that meets a boundary side runs in this side. -/
theorem forall_mem_sideSet (b : BoundarySide side) {x y : IdealRealization side} {q : Path x y}
    (hq : ∀ t, q t ∈ (𝓡∂ 2).boundary (IdealRealization side)) {t₀ : I}
    (h : q t₀ ∈ ClosurePattern.sideSet b) (t : I) : q t ∈ ClosurePattern.sideSet b := by
  refine subset_sideSet_of_isPreconnected hs.out (isPreconnected_range q.continuous)
    (fun z hz => ?_) (mem_range_self t₀) h (mem_range_self t)
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨a, k, -, h⟩ := (mem_boundary_iff_exists_sideSet hs.out).1
    (by rw [TopManifold.boundary_eq_modelBoundary]; exact hq t)
  exact ⟨a, k, h⟩

variable {n : ℕ} {a : ℕ → A} {k : ℕ → Fin 3}

omit [Finite A] hs in
/-- A path around the corners of a fan starts on the first side and ends on the last one. -/
theorem mem_sideSet_of_isFanPath (h₀ : IsBoundarySide side (a 0) (k 0))
    (h₁ : IsBoundarySide side (a (n - 1)) (k (n - 1) + 2)) {x y : IdealRealization side}
    {q : Path x y} (hq : IsFanPath side n a k q.extend) :
    x ∈ ClosurePattern.sideSet ⟨(a 0, k 0), h₀⟩ ∧
      y ∈ ClosurePattern.sideSet ⟨(a (n - 1), k (n - 1) + 2), h₁⟩ := by
  obtain ⟨t, u, hc, -, hu, hu'⟩ := hq
  refine ⟨⟨u 0 0, hu, ?_⟩, ⟨u (n - 1) 1, ?_, ?_⟩⟩
  · rw [← hc.eq_mk 0 (Nat.zero_le _) 0 ⟨hc.start.le, (hc.time_mem (i := 0 + 1) (by omega)).1⟩,
      q.extend_zero]
  · rw [add_two_add_two]
    exact hu'
  · rw [← hc.eq_mk (n - 1) le_rfl 1 ⟨(hc.time_mem (i := n - 1) (by omega)).2, hc.finish.ge⟩,
      q.extend_one]

/-- **Paths around a fan with moving ends.**  If a path is homotopic to a path around the corners
of a fan, the ends moving in the boundary, then it is homotopic with fixed ends to such a path. -/
theorem exists_isFanPath_of_homotopy (hsurj : ∀ e, ∃ f k, side f k = e)
    {c₀ : (A ⊕ A) × Fin 3} (hfan : IsBoundaryFan hs.out c₀ n a k)
    {H : ℝ × ℝ → IdealRealization side} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) ∈ (𝓡∂ 2).boundary (IdealRealization side) ∧
      H (s, 1) ∈ (𝓡∂ 2).boundary (IdealRealization side))
    (h : ∀ p : Path (H (1, 0)) (H (1, 1)), (∀ t : I, p t = H (1, t)) →
      ∃ q : Path (H (1, 0)) (H (1, 1)), IsFanPath side n a k q.extend ∧ p.Homotopic q) :
    ∃ g g' : Path (H (0, 0)) (H (0, 1)), (∀ t : I, g t = H (0, t)) ∧
      IsFanPath side n a k g'.extend ∧ g.Homotopic g' := by
  let G : C(ℝ × ℝ, IdealRealization side) :=
    ⟨fun x => H (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2),
      hH.comp_continuous (by fun_prop) fun x => ⟨Subtype.prop _, Subtype.prop _⟩⟩
  have hG (s t : I) : G (s, t) = H (s, t) := by simp [G]
  let g : Path (H (0, 0)) (H (0, 1)) :=
    ⟨⟨fun t => G (0, t), by fun_prop⟩, by simp [G], by simp [G]⟩
  let p : Path (H (1, 0)) (H (1, 1)) :=
    ⟨⟨fun t => G (1, t), by fun_prop⟩, by simp [G], by simp [G]⟩
  let l : Path (H (0, 0)) (H (1, 0)) :=
    ⟨⟨fun t => G (t, 0), by fun_prop⟩, by simp [G], by simp [G]⟩
  let r : Path (H (1, 1)) (H (0, 1)) :=
    ⟨⟨fun t => G (1 - t, 1), by fun_prop⟩, by simp [G], by simp [G]⟩
  obtain ⟨q, hq, hpq⟩ := h p fun t => by simp [p, G]
  have hsq : g.Homotopic (l.trans (p.trans r)) :=
    homotopic_of_square G g l p r (fun t => rfl) (fun t => rfl) (fun t => rfl) fun t => rfl
  obtain ⟨hx, hy⟩ := mem_sideSet_of_isFanPath hfan.first hfan.last hq
  obtain ⟨w, hw, hw0, hqw⟩ := exists_lift_sideSet hsurj hfan.last r
    (forall_mem_sideSet _ (t₀ := 0) (fun t => by
      have := (hb _ (projIcc (0 : ℝ) 1 zero_le_one (1 - t)).2).2
      simpa [r, G] using this) (by simpa using hy))
  obtain ⟨w', hw', hw0', hqw'⟩ := exists_lift_sideSet hsurj hfan.first l
    (forall_mem_sideSet _ (t₀ := 1) (fun t => by
      have := (hb _ (projIcc (0 : ℝ) 1 zero_le_one t).2).1
      simpa [l, G] using this) (by simpa using hx))
  refine ⟨g, l.trans (q.trans r), fun t => by simp [g, G], ?_,
    hsq.trans ((Path.Homotopic.refl l).hcomp (hpq.hcomp (.refl r)))⟩
  refine IsFanPath.trans_left hs.out ?_ hfan.first hw' hw0' hqw'
  refine IsFanPath.trans_right hs.out hq hfan.last hw (fun s hs' => ?_) hqw
  have := hw0 s hs'
  rwa [add_two_add_two] at this

/-- **Arcs homotopic to a corner arc of a glued surface.**  On a surface glued from ideal triangles
the simple arcs that are parallel to the standard curve of a chart at a boundary puncture cut off
one boundary puncture. -/
theorem exists_forall_isCornerCurveAt_glued [Nonempty A] (hsurj : ∀ e, ∃ f k, side f k = e)
    {ψ₀ : EuclideanHalfSpace 2 → IdealRealization side} (hψ₀ : IsCornerChart (𝓡∂ 2) ψ₀) :
    ∃ ψ, IsCornerChart (𝓡∂ 2) ψ ∧ ∀ γ : ℝ → IdealRealization side, IsSimpleArc γ →
      IsParallel γ (fun t => ψ₀ (standardCurve t)) →
        IsCornerCurveAt (𝓡∂ 2) ψ (γ '' Icc 0 1) := by
  obtain ⟨f, i, n, a, k, τ, -, -, hfan, hτ, hp⟩ := exists_fanPath_of_isCornerChart hsurj hψ₀
  obtain ⟨ψ, hψ⟩ := exists_isCuspCorner hfan.first (by norm_num : (0 : ℝ) < 1 / 16) le_rfl
  refine ⟨ψ, hψ.isCornerChart hfan.first (by norm_num) le_rfl,
    fun γ hγ ⟨r, H, hH, h₀, h₁, hb⟩ => ?_⟩
  obtain ⟨r', hr'⟩ : ∃ r' : Bool, ∀ t, τ t = if r' then 1 - t else t := by
    rcases hτ with rfl | rfl
    exacts [⟨false, fun t => rfl⟩, ⟨true, fun t => rfl⟩]
  set d : Bool := r ^^ r'
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (if d then 1 - t else t) ∈ Icc (0 : ℝ) 1 := by
    split_ifs
    exacts [⟨by linarith [ht.2], by linarith [ht.1]⟩, ht]
  obtain ⟨g, g', hg, hg', hgg'⟩ := exists_isFanPath_of_homotopy hsurj hfan
    (H := fun x => H (x.1, if d then 1 - x.2 else x.2))
    (hH.comp (Continuous.continuousOn (continuous_fst.prodMk
      (Continuous.if_const _ (by fun_prop) (by fun_prop)))) fun x hx => ⟨hx.1, hd _ hx.2⟩)
    (fun s hs => by
      have h0 := hb false s hs
      have h1 := hb true s hs
      simp only [Canon.Skein.endTime, cond_true, cond_false] at h0 h1
      cases d <;> simp <;> exact ⟨by assumption, by assumption⟩)
    fun p hp' => hp p fun t => by
      have e : (if r then 1 - (if d then 1 - (t : ℝ) else t) else if d then 1 - (t : ℝ) else t) =
          if r' then 1 - (t : ℝ) else t := by
        cases r <;> cases r' <;> simp [d]
      rw [hp' t, h₁ _ (hd t t.2), hr']
      exact congrArg (fun t => ψ₀ (standardCurve t)) e
  have := IsAroundCusp.isCornerCurveAt (b := ⟨(a 0, k 0), hfan.first⟩) (γ := fun _ : Fin 1 => γ)
    (q := (0, d)) ⟨_, n, a, k, g'.extend, g'.toContinuousMap, g.toContinuousMap, hfan, rfl, hg',
      fun s => (Path.extend_extends' g' s).symm, fun s => ?_, hgg'.symm⟩ hψ (by norm_num) le_rfl
    hγ.continuousOn hγ.injOn hγ.mem_boundary_iff
  · exact this
  · refine (hg s).trans (h₀ _ (hd s s.2))

end Fan

section Corner

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- **Arcs homotopic to a corner arc.**  Let `ψ₀` be a chart of a punctured bordered surface at a
boundary puncture.  The simple arcs that are homotopic to the standard curve of this chart, the ends
moving in the boundary, and cut off no half-disc are corner arcs at one boundary puncture. -/
theorem exists_forall_isCornerCurveAt (hF : Surface.IsPuncturedBordered o)
    {ψ₀ : EuclideanHalfSpace 2 → F} (hψ₀ : IsCornerChart (𝓡∂ 2) ψ₀) :
    ∃ ψ, IsCornerChart (𝓡∂ 2) ψ ∧ ∀ γ : ℝ → F, IsSimpleArc γ →
      ¬ IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) →
      IsParallel γ (fun t => ψ₀ (standardCurve t)) →
        IsCornerCurveAt (𝓡∂ 2) ψ (γ '' Icc 0 1) := by
  have hI₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hI₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨M, _, _, j, hP, hj, hcl, hb, hx⟩ := exists_component
    (P := fun M [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] =>
      ∀ ψ₀ : EuclideanHalfSpace 2 → M, IsCornerChart (𝓡∂ 2) ψ₀ →
        ∃ ψ, IsCornerChart (𝓡∂ 2) ψ ∧ ∀ γ : ℝ → M, IsSimpleArc γ →
          ¬ IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) →
          IsParallel γ (fun t => ψ₀ (standardCurve t)) →
            IsCornerCurveAt (𝓡∂ 2) ψ (γ '' Icc 0 1))
    (fun A E _ _ side _ hsurj ψ₀ hψ₀ =>
      let ⟨ψ, hψ, h⟩ := exists_forall_isCornerCurveAt_glued hsurj hψ₀
      ⟨ψ, hψ, fun γ hγ _ => h γ hγ⟩)
    (fun ψ₀ hψ₀ => ⟨ψ₀, hψ₀, fun γ hγ hn => absurd (isTrivialArc_halfPlane hγ) hn⟩)
    (fun _ _ => ⟨incl, isCornerChart_incl, fun γ hγ hn _ =>
      MullerBigon.isCornerCurveAt_incl hγ.continuousOn hγ.injOn hγ.mem_boundary_iff fun h =>
        hn (MullerBigon.isTrivialArc_of_re_neg_iff hγ.continuousOn hγ.injOn hγ.mem_boundary_iff h)⟩)
    hF ((hψ₀.2.2 (arch (fun t => 2 * t - 1) 0) (arch_ne_zero 0)).2 (by simp [arch_val_zero]))
  obtain ⟨φ, hφ, hφj⟩ := exists_isCornerChart_lift hj hcl hb hψ₀ (arch_ne_zero 0) hx
  obtain ⟨ψ, hψ, h⟩ := hP φ hφ
  refine ⟨j ∘ ψ, hψ.image_summand hj hcl hb, fun γ hγ hn ⟨r, H, hH, h₀, h₁, he⟩ => ?_⟩
  obtain ⟨G, hG, hGj⟩ := exists_lift hj hcl hH (isPreconnected_Icc.prod isPreconnected_Icc)
    (x := ((1 : ℝ), if r then (1 : ℝ) else 0)) ⟨hI₁, by split_ifs <;> simp⟩ (by
      rw [h₁ _ (by split_ifs <;> simp)]
      cases r <;> simpa using hx)
  have hγj : ∀ t ∈ Icc (0 : ℝ) 1, j (G (0, t)) = γ t := fun t ht => by
    rw [hGj _ ⟨hI₀, ht⟩, h₀ t ht]
  have himg : j '' ((fun t => G (0, t)) '' Icc 0 1) = γ '' Icc 0 1 := by
    rw [image_image, image_congr hγj]
  have hγ' : IsSimpleArc fun t => G (0, t) := hγ.of_comp hb (hG.comp (by fun_prop)
    fun t ht => ⟨hI₀, ht⟩) hγj
  rw [← himg, isCornerCurveAt_image_iff hj hcl hb]
  refine h _ hγ' (fun ht => hn ?_) ⟨r, G, hG, fun _ _ => rfl, fun t ht => hj.injective ?_,
    fun b s hs => (hb _).1 ?_⟩
  · rwa [← himg, isTrivialArc_image_iff hj hcl hb]
  · rw [hGj _ ⟨hI₁, ht⟩, h₁ t ht]
    exact (hφj (arch_ne_zero _)).symm
  · rw [hGj _ ⟨hs, by cases b <;> simp [Canon.Skein.endTime]⟩]
    exact he b s hs

end Corner


end Published2.Links.StatedTangle
