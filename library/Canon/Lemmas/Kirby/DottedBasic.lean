/-
Framed links with dotted components: the hollow ball and first properties of a presentation.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Kirby.SmoothCopy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The hollow ball and first properties of presentations by dotted links

* `Kirby.isCompact_hollowBall`: the hollow ball is compact.
* `Kirby.interior_hollowBall_subset_ball`: its interior lies in the open unit ball.
* `Kirby.IsDotConfiguration.single_mem_hollowBall`,
  `Kirby.IsDotConfiguration.exists_mem_interior_hollowBall`: the hollow ball of a configuration
  of discs contains the point `(0, 0, 1, 0)`, and it has interior points.
* `Kirby.Trace.isCompact_hollow`: the hollowed trace is compact when the attaching maps avoid the
  removed neighbourhoods.
* `Kirby.IsDottedPresentation.of_closed`: the closed case of a presentation, from its data.
* `Kirby.IsDottedPresentation.compactSpace`, `Kirby.IsDottedPresentation.nonempty`,
  `Kirby.IsDottedPresentation.finrank_eq`: a manifold presented by a framed link with dotted
  components is compact, not empty and of dimension 4.
* `Kirby.IsDottedPresentation.of_diffeomorphic`: presentations pass to diffeomorphic oriented
  manifolds.
-/

open scoped Manifold ContDiff
open Metric Set Topology Module

namespace Kirby

/-- The second complex coordinate is a continuous function on `ℝ⁴`. -/
theorem continuous_secondCoord : Continuous secondCoord := by
  have h : secondCoord = fun p : EuclideanSpace ℝ (Fin 4) =>
      ((p 2 : ℝ) : ℂ) + ((p 3 : ℝ) : ℂ) * Complex.I := by
    funext p
    exact Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).continuous).add
    ((Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).continuous).mul continuous_const)

/-- The second complex coordinate of a point of `ℝ⁴` is not longer than the point. -/
theorem norm_secondCoord_le (p : EuclideanSpace ℝ (Fin 4)) : ‖secondCoord p‖ ≤ ‖p‖ := by
  have h : ‖secondCoord p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [secondCoord, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact le_of_sq_le_sq h (norm_nonneg p) |>.trans le_rfl

/-- The hollow ball is closed. -/
theorem isClosed_hollowBall (S : Set ℂ) (ε : ℝ) : IsClosed (hollowBall S ε) := by
  have h : hollowBall S ε = closedBall 0 1 ∩ ⋂ a ∈ S, {p | ε ≤ ‖secondCoord p - a‖} := by
    ext p
    simp only [hollowBall, mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff, mem_iInter]
  rw [h]
  exact isClosed_closedBall.inter (isClosed_biInter fun a _ =>
    isClosed_le continuous_const (continuous_secondCoord.sub continuous_const).norm)

/-- The hollow ball is compact. -/
theorem isCompact_hollowBall (S : Set ℂ) (ε : ℝ) : IsCompact (hollowBall S ε) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).of_isClosed_subset
    (isClosed_hollowBall S ε) fun _ hp => mem_closedBall_zero_iff.2 hp.1

/-- The interior of the hollow ball lies in the open unit ball. -/
theorem interior_hollowBall_subset_ball (S : Set ℂ) (ε : ℝ) :
    interior (hollowBall S ε) ⊆ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin 4)) one_ne_zero]
  exact interior_mono fun _ hp => mem_closedBall_zero_iff.2 hp.1

/-- The second complex coordinate of the point `(0, 0, 1, 0)` is `1`. -/
theorem secondCoord_single_two :
    secondCoord (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 1 := by
  apply Complex.ext <;> simp [secondCoord]

/-- For a configuration of discs, every centre is at a distance greater than the radius from
the point `1` of the unit circle. -/
theorem IsDotConfiguration.lt_norm_one_sub {S : Set ℂ} {ε : ℝ} (h : IsDotConfiguration S ε)
    {a : ℂ} (ha : a ∈ S) : ε < ‖(1 : ℂ) - a‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) a
  have h2 := h.2.2.1 a ha
  rw [norm_one] at h1
  linarith

/-- The hollow ball of a configuration of discs contains the point `(0, 0, 1, 0)`. -/
theorem IsDotConfiguration.single_mem_hollowBall {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε) :
    EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ hollowBall S ε := by
  refine ⟨by simp, fun a ha => ?_⟩
  rw [secondCoord_single_two]
  exact (h.lt_norm_one_sub ha).le

/-- The hollow ball of a configuration of discs has interior points. -/
theorem IsDotConfiguration.exists_mem_interior_hollowBall {S : Set ℂ} {ε : ℝ}
    (h : IsDotConfiguration S ε) : ∃ p, p ∈ interior (hollowBall S ε) := by
  have hV : IsOpen (⋂ a ∈ S, {p : EuclideanSpace ℝ (Fin 4) | ε < ‖secondCoord p - a‖}) :=
    h.1.isOpen_biInter fun a _ =>
      isOpen_lt continuous_const (continuous_secondCoord.sub continuous_const).norm
  have hmem : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈
      ⋂ a ∈ S, {p : EuclideanSpace ℝ (Fin 4) | ε < ‖secondCoord p - a‖} := by
    simp only [mem_iInter, mem_ofPred_eq]
    intro a ha
    rw [secondCoord_single_two]
    exact h.lt_norm_one_sub ha
  have hcl : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈
      closure (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    simp
  obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 hcl _ hV hmem
  refine ⟨p, interior_maximal ?_ (hV.inter isOpen_ball) ⟨hp1, hp2⟩⟩
  rintro q ⟨hq1, hq2⟩
  simp only [mem_iInter, mem_ofPred_eq] at hq1
  exact ⟨(mem_ball_zero_iff.1 hq2).le, fun a ha => (hq1 a ha).le⟩

namespace Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- If the attaching maps take their values in the hollow ball, the hollowed trace is the image
of the hollow ball and of the handles. -/
theorem hollow_eq_image (S : Set ℂ) (ε : ℝ)
    (ht : ∀ i p, ((t i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε) :
    hollow t S ε = mk t '' (Sum.inl '' {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε} ∪
      range Sum.inr) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p | q, rfl⟩ := surjective_mk t x
    · exact ⟨Sum.inl p, Or.inl ⟨p, hx p rfl, rfl⟩, rfl⟩
    · exact ⟨Sum.inr q, Or.inr ⟨q, rfl⟩, rfl⟩
  · rintro ⟨y, (⟨p, hp, rfl⟩ | ⟨⟨i, q⟩, rfl⟩), rfl⟩
    · intro p' hp'
      rw [mk_inl] at hp'
      rw [ball_injective t hp']
      exact hp
    · intro p' hp'
      rw [mk_inr] at hp'
      obtain ⟨h1, h2⟩ := (ball_eq_handle_iff t).1 hp'
      rw [h2, attach_of_norm_eq_one t (q := (i, q)) h1]
      exact ht _ _

/-- If the attaching maps take their values in the hollow ball, the hollowed trace is
compact. -/
theorem isCompact_hollow (S : Set ℂ) (ε : ℝ)
    (ht : ∀ i p, ((t i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε) :
    IsCompact (hollow t S ε) := by
  rw [hollow_eq_image t S ε ht]
  refine IsCompact.image (IsClosed.isCompact ?_) (continuous_mk t)
  refine IsClosed.union ?_ IsClosedEmbedding.inr.isClosed_range
  exact IsClosedEmbedding.inl.isClosedMap _
    ((isClosed_hollowBall S ε).preimage continuous_subtype_val)

end Trace

variable {n : ℕ}

/-- The attaching map of a component of a tube takes its values in the hollow ball of the discs
of the other components, when those components have the solid tori `‖w - c i‖ ≤ ε`. -/
theorem attachingMap_mem_hollowBall
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    {d : Set (Fin n)} {c : Fin n → ℂ} {ε : ℝ}
    (hd : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε})
    {j : Fin n} (hj : j ∉ d) (p : Circle × closedBall (0 : ℂ) 1) :
    ((attachingMap T j p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) ∈ hollowBall (c '' d) ε := by
  refine ⟨(mem_sphere_zero_iff_norm.1 (attachingMap T j p).2).le, ?_⟩
  rintro a ⟨i, hi, rfl⟩
  by_contra hlt
  have hmem : attachingMap T j p ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
    rw [hd i hi]
    exact (not_le.1 hlt).le
  obtain ⟨⟨s, b⟩, -, hsb⟩ := hmem
  exact hj ((T.injective hsb).1 ▸ hi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {d : Set (Fin n)}

/-- The closed case of a presentation.  The oriented manifold `(W, o)` without boundary is
presented by the framed link `L` with the dotted components `d` if there are a tube `T`,
numbers `c i`, a radius `ε`, a list `f` of the components without a dot and a second
configuration `S'`, `ε'` of discs, with the properties that the definition asks of them, such
that `W` is the union of closed copies `φ(X)` of the hollowed trace `X` and `ψ(Y)` of the
hollow ball `Y` of `S'`, `ε'` that meet exactly in their boundaries, with maps `g` and `η j`
that agree with `φ` on the ball and on the handles of `X`, such that `g` is smooth and carries the
standard orientation of `ℝ⁴` to `o` at every point of the hollow ball, each `η j` is smooth with
bijective differential at every point of `D² × D²`, and `ψ(Y)` is a smooth copy of `Y` up to the
rounding of corners. -/
theorem IsDottedPresentation.of_closed [IsManifold I ∞ W] [BoundarylessManifold I W]
    (h : ∃ (T : Knot.Tube L.toLink) (c : Fin n → ℂ) (ε : ℝ) (m : ℕ) (f : Fin m ↪ Fin n)
      (S' : Set ℂ) (ε' : ℝ),
      IsDotConfiguration (c '' d) ε ∧ IsDotConfiguration S' ε' ∧ range f = dᶜ ∧
      (∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε}) ∧
      (∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      ∃ (φ : Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε → W)
        (ψ : hollowBall S' ε' → W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin m → ℂ × ℂ → W),
        IsClosedEmbedding φ ∧ IsClosedEmbedding ψ ∧ range φ ∪ range ψ = univ ∧
        range φ ∩ range ψ = φ '' {x | (x : Trace fun j => attachingMap T (f j)) ∈
          Trace.hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε} ∧
        range φ ∩ range ψ = ψ '' {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere S' ε'} ∧
        (∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (x : Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε),
          (x : Trace fun j => attachingMap T (f j)) =
            Trace.ball (fun j => attachingMap T (f j)) p → g p = φ x) ∧
        (∀ p ∈ hollowBall (c '' d) ε, ContMDiffAt (𝓡 4) I ∞ g p) ∧
        (∀ p ∈ hollowBall (c '' d) ε, (Manifold.Orientation.euclidean 4).PreservesAt o g p) ∧
        (∀ (j : Fin m) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
          (x : Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε),
          (x : Trace fun j => attachingMap T (f j)) =
            Trace.handle (fun j => attachingMap T (f j)) j q →
              η j ((q.1 : ℂ), (q.2 : ℂ)) = φ x) ∧
        (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
          ContMDiffAt 𝓘(ℝ, ℂ × ℂ) I ∞ (η j) q) ∧
        (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
          Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) I (η j) q)) ∧
        IsSmoothCopy I (range ψ) (hollowBall S' ε')) :
    IsDottedPresentation L d W o := by
  obtain ⟨T, c, ε, m, f, S', ε', hS, hS', hf, hd1, hd2, φ, ψ, g, η, hφ, hψ, hun, hin1, hin2,
    hg, hsm, hor, hη, hηs, hηb, hC⟩ := h
  exact ⟨‹_›, T, c, ε, m, f, hS, hf, hd1, hd2, φ, g, η, hφ, hg, fun p hp _ => hsm p hp,
    fun p hp _ => hor p hp, hη, fun j q hq _ => hηs j q hq, fun j q hq _ => hηb j q hq,
    Or.inr ⟨ModelWithCorners.Boundaryless.boundary_eq_empty, S', ε', ψ, hS', hψ, hun, hin1,
      hin2, hC⟩⟩

/-- A manifold presented by a framed link with dotted components is compact. -/
theorem IsDottedPresentation.compactSpace (h : IsDottedPresentation L d W o) :
    CompactSpace W := by
  obtain ⟨-, T, c, ε, m, f, -, hf, hd, -, φ, g, η, hφ, -, -, -, -, -, -, hW⟩ := h
  have hc : IsCompact (Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε) :=
    Trace.isCompact_hollow _ _ _ fun j p => attachingMap_mem_hollowBall T (fun i hi => (hd i hi).2)
      (by rw [← mem_compl_iff, ← hf]; exact mem_range_self j) p
  have := isCompact_iff_compactSpace.1 hc
  refine ⟨?_⟩
  rcases hW with ⟨hun, -⟩ | ⟨-, S', ε', ψ, -, hψ, hun, -⟩
  · rw [← hun]
    exact isCompact_range hφ.continuous
  · have := isCompact_iff_compactSpace.1 (isCompact_hollowBall S' ε')
    rw [← hun]
    exact (isCompact_range hφ.continuous).union (isCompact_range hψ.continuous)

/-- A manifold presented by a framed link with dotted components is not empty. -/
theorem IsDottedPresentation.nonempty (h : IsDottedPresentation L d W o) : Nonempty W := by
  obtain ⟨-, T, c, ε, m, f, -, -, -, -, φ, g, -⟩ := h
  exact ⟨g 0⟩

/-- A manifold presented by a framed link with dotted components has dimension 4. -/
theorem IsDottedPresentation.finrank_eq (h : IsDottedPresentation L d W o) :
    finrank ℝ E = 4 := by
  obtain ⟨-, T, c, ε, m, f, hS, -, -, -, φ, g, η, -, -, -, hg, -⟩ := h
  obtain ⟨p, hp⟩ := hS.exists_mem_interior_hollowBall
  obtain ⟨A, -, -⟩ := hg p (interior_subset hp) (Or.inl hp)
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E := A.finrank_eq
  rw [← h1, finrank_euclideanSpace_fin]

omit [IsManifold I 1 W] in
/-- Being a local diffeomorphism up to the boundary of a domain is kept by a diffeomorphism of
the target. -/
theorem IsLocalDiffeomorphWithinAt.comp_diffeomorph {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
    [ChartedSpace H' W'] {g : V → W} {s : Set V} {p : V}
    (h : IsLocalDiffeomorphWithinAt I g s p) (F : W ≃ₘ⟮I, I'⟯ W') :
    IsLocalDiffeomorphWithinAt I' (F ∘ g) s p := by
  obtain ⟨hsm, A, hA, hb⟩ := h
  refine ⟨F.contMDiff.contMDiffAt.comp_contMDiffWithinAt p hsm, _,
    (F.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt p hA, ?_⟩
  exact (F.mfderivToContinuousLinearEquiv (by simp) (g p)).bijective.comp hb

/-- Presentations pass to diffeomorphic oriented manifolds: if `(W, o)` is presented by a framed
link with dotted components and a diffeomorphism of `W` onto `W'` carries the orientation `o`
to `o'`, then `(W', o')` is presented by the same link with the same dotted components. -/
theorem IsDottedPresentation.of_diffeomorphic [IsManifold I ∞ W] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
    [IsManifold I' ∞ W'] {o' : Manifold.Orientation I' W'} (h : IsDottedPresentation L d W o)
    (hd : o.Diffeomorphic o') : IsDottedPresentation L d W' o' := by
  obtain ⟨-, T, c, ε, m, f, hS, hf, hd1, hd2, φ, g, η, hφ, hg, hsm, hor, hη, hηs, hηb, hW⟩ := h
  obtain ⟨F, hF⟩ := hd
  have hFi : Function.Injective F := F.injective
  have hint : ∀ x, I'.IsInteriorPoint (F x) → I.IsInteriorPoint x := fun x hx => by
    by_contra hx'
    exact (I'.disjoint_interior_boundary.notMem_of_mem_left hx)
      ((F.image_boundary (by simp)).subset (mem_image_of_mem F
        ((I.isBoundaryPoint_iff_not_isInteriorPoint x).2 hx')))
  refine ⟨‹_›, T, c, ε, m, f, hS, hf, hd1, hd2, F ∘ φ, F ∘ g, fun j => F ∘ η j,
    F.toHomeomorph.isClosedEmbedding.comp hφ, fun p x hx => congrArg F (hg p x hx),
    fun p hp h' => F.contMDiff.contMDiffAt.comp p (hsm p hp (h'.imp_right (hint _))),
    fun p hp h' => ?_, fun j q x hx => congrArg F (hη j q x hx),
    fun j q hq h' => F.contMDiff.contMDiffAt.comp q (hηs j q hq (h'.imp_right (hint _))),
    fun j q hq h' => ?_, ?_⟩
  · exact (hF (g p)).comp (hor p hp (h'.imp_right (hint _)))
      (F.contMDiff.mdifferentiableAt (by simp))
      ((hsm p hp (h'.imp_right (hint _))).mdifferentiableAt (by simp))
  · exact Manifold.bijective_mfderiv_comp_diffeomorph (by simp) F
      ((hηs j q hq (h'.imp_right (hint _))).mdifferentiableAt (by simp))
      (hηb j q hq (h'.imp_right (hint _)))
  · rcases hW with ⟨hun, hbd, hg', hη'⟩ | ⟨hbd, S', ε', ψ, hS', hψ, hun, hin1, hin2, hC⟩
    · refine Or.inl ⟨?_, ?_, fun p hp hp' => (hg' p hp hp').comp_diffeomorph F,
        fun j q hq hq' => (hη' j q hq hq').comp_diffeomorph F⟩
      · rw [range_comp, hun, image_univ]
        exact range_eq_univ.2 F.surjective
      · rw [← F.image_boundary (by simp), hbd, image_image]
        rfl
    · refine Or.inr ⟨?_, S', ε', F ∘ ψ, hS', F.toHomeomorph.isClosedEmbedding.comp hψ,
        ?_, ?_, ?_, ?_⟩
      · rw [← F.image_boundary (by simp), hbd, image_empty]
      · rw [range_comp, range_comp, ← image_union, hun, image_univ]
        exact range_eq_univ.2 F.surjective
      · rw [range_comp, range_comp, ← image_inter hFi, hin1, image_image]
        rfl
      · rw [range_comp, range_comp, ← image_inter hFi, hin2, image_image]
        rfl
      · rw [range_comp]
        exact hC.image F

end Kirby
