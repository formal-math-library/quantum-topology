import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.DualTorsion
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.SumShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.TwistedModel

/-!
# The gap along a dual step

Let the upper system `b` move to a dual one `c` that has non-singular intersection numbers with
the lower system `a`, and stabilise the triple by three circles of a handle of which the last is a
twist of the upper one.  The two classes of triangles, from `(a, b)` to `(a, c)` and back, change
`r - F` by one constant, and by the law of two-handles this constant is at once the difference
of the two gaps and its negative.  So the gap is kept.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_dualShift`: a class of a dual triple
  with index and shift.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.torsion_and_gap_of_dual_step`: torsion and
  gap are kept. -/

open Set Function Metric Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Stab

open FloerTheory.GradingAgreement (IsDualPair)

open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper withCircles)

open SymmetricProductSpace (points)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The one point of a dual pair is its top generator. -/
theorem isTopIntersectionPoint_of_isDualPair [Nonempty S] (h : IsDualPair b c)
    (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z) {θ : SymmetricProductSpace S d}
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c)) :
    IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ := by
  refine ⟨hθ, fun θ' hθ' => ?_⟩
  obtain ⟨θ₀, -, huniq⟩ := h.exists_point
  obtain rfl : θ' = θ := (huniq θ' hθ').trans (huniq θ hθ).symm
  exact ⟨_, 0, 0, MaslovSplice.maslovIndex_refl hb.isCurveFamily hc.isCurveFamily
    h.transverse.crosses hθ, hasClassMultiplicity_refl
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p'))
      (fun k hk => hb.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) hθ (Equiv.apply_symm_apply _ _),
    by simp [degreeDrop]⟩

/-- **A class of triangles of a dual triple** through given corners with top generator, index and
shift, when every such class has a square of its Chern class. -/
theorem exists_dualShift [Nonempty S] (hd : 0 < d) (hT : IsPointedTriple a b c z)
    (h : IsDualPair b c) {u v : SymmetricProductSpace S d}
    (hu : u ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hsq : ∀ θ ∈ torus (range ∘ b) ∩ torus (range ∘ c),
      ∀ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) u θ v,
        ∃ q, HasTriangleChernSquare z ψ q) :
    ∃ (θ : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) u θ v)
      (F : ℤ) (r : ℚ), IsTwoHandleTriple a b c z d ∧
        IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ ∧ HasShiftedIndex z ψ F ∧
        HasTriangleShift z d ψ r := by
  obtain ⟨θ, hθ, -⟩ := h.exists_point
  obtain ⟨ψ, -, -, -, -⟩ := exists_isTriangleDomain_of_isDualPair hd hT h hu hθ hv
  obtain ⟨F, hF⟩ := (hasQuadraticIndex_of_pos hd hT).exists_index ψ
  obtain ⟨q, hq⟩ := hsq θ hθ ψ
  have h2 : IsTwoHandleTriple a b c z d :=
    ⟨hT, 1, Finset.univ, by simp, fun i j hne => h.disjoint i j (Ne.symm hne), fun i _ => by
      obtain ⟨p, hp⟩ := h.meet_once i
      rw [Equiv.Perm.one_apply, hp, ncard_singleton], fun i hi => absurd (Finset.mem_univ i) hi⟩
  obtain ⟨N, P, hP, hspan⟩ := hT.exists_spanning
  choose M hM using fun i j => (hP i).exists_intersectionPairing (hP j)
  have hσ : IsTripleSignature a b c z
      ((Matrix.of M).map (Int.cast : ℤ → ℝ)).signature :=
    ⟨N, P, Matrix.of M, hP, fun R hR => by
      obtain ⟨r, hr⟩ := hspan R hR
      exact ⟨1, r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩, hM, rfl⟩
  exact ⟨θ, ψ, F, _, h2, isTopIntersectionPoint_of_isDualPair h hT.2.2.1 hT.2.2.2.1 hθ, hF,
    h2, q, _, hq, hσ, rfl⟩

/-- A closed surface has a point other than a given one in each open set about it. -/
theorem exists_ne_mem_of_isOpen [Nonempty S] {O : Set S} (hO : IsOpen O) (hz : z ∈ O) :
    ∃ p ∈ O, p ≠ z := by
  obtain ⟨C, hC, hCt, hCO⟩ := exists_coordinates hO hz
  have hv : ∀ v ∈ ball (0 : ℂ) 4, (C.coord 0).symm v ∈ O := fun v hv =>
    hCO ((C.coord 0).map_target (hCt ▸ hv))
  by_contra hne
  push Not at hne
  have h0 := hne _ (hv 0 (mem_ball_self four_pos))
  have h1 := hne _ (hv 1 (by norm_num [mem_ball_iff_norm]))
  exact zero_ne_one ((C.coord 0).symm.injOn (hCt ▸ mem_ball_self four_pos :)
    (show (1 : ℂ) ∈ (C.coord 0).target from hCt ▸ by norm_num [mem_ball_iff_norm])
    (h0.trans h1.symm))

end Surface

/-- **Torsion and gap are kept along a dual step** to non-singular intersection numbers. -/
theorem torsion_and_gap_of_dual_step {δ : PointedDegree}
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (htwo : HasTwoHandleLaw δ)
    (hex : ∀ (E : PointedDiagram) (x : E.Generator), E.k = 1 → IsTorsionAt E x →
      ∃ g, HasStabilisationGap δ E x g)
    {τ : Circle → AngleTorus} (hτ : IsHandleTriple ![torusLower, torusUpper, τ])
    (htwist : ∀ (D : PointedDiagram) (C : BoundaryCoordinates D.Surface 1),
      (C.coord 0).target = ball 0 4 →
      ∃ e : ModelSurface C ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface C,
        (∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e q : ℂ →L[ℝ] ℂ).det) ∧
        (∀ q ∈ (oldMap C).source, e (oldMap C q) = oldMap C q) ∧
        e '' range (newMap C ∘ torusLower) = range (newMap C ∘ torusLower) ∧
        e '' range (newMap C ∘ torusUpper) = range (newMap C ∘ τ))
    (E : PointedDiagram) {c : Fin E.d → Circle → E.Surface} (hc : IsDiagramFamily E c)
    (hx : CurveFamily.Crosses E.lower c) (m : Fin E.k) (x : E.Generator)
    (y : (withCircles (isDiagramFamily_lower E) hc hx).Generator) (hk : E.k = 1)
    (htx : IsTorsionAt E x) (hT : IsPointedTriple E.lower E.upper c (E.w m))
    (hd : IsDualPair E.upper c) (hdet : (intersectionMatrix E.lower c).det ≠ 0) :
    IsTorsionAt (withCircles (isDiagramFamily_lower E) hc hx) y ∧
      ∀ g, HasStabilisationGap δ E x g →
        HasStabilisationGap δ (withCircles (isDiagramFamily_lower E) hc hx) y g := by
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  let B : PointedDiagram := withCircles (isDiagramFamily_lower E) hc hx
  -- the old classes and torsion
  obtain ⟨θ₁, ψ₁, F₁, r₁, h2₁, htop₁, hF₁, hr₁⟩ := exists_dualShift E.d_pos hT hd x.2 y.2
    fun θ hθ ψ => exists_chernSquare_of_isTorsionAt hk E.d_pos hT hd hdet htx hθ ψ
  have hty : IsTorsionAt B y := isTorsionAt_of_dual hk hc hx hT hd hdet y ψ₁
  refine ⟨hty, fun g hg => ?_⟩
  obtain ⟨g', hg'⟩ := hex B y hk hty
  obtain rfl : g' = g := by
    -- the disc
    obtain ⟨hS, hA, hB, hC, -⟩ := id hT
    have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
    have := hS.compactSpace
    have hcl : ∀ {e : Fin E.d → Circle → E.Surface}, IsAttachingFamily e (E.w m) →
        IsClosed (circleSet e) := fun he => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (he.1 i).isEmbedding.continuous).isClosed
    have hzT : E.w m ∈ offTriple E.lower E.upper c := fun h =>
      h.elim (fun h => h.elim hA.2.2.2 hB.2.2.2) hC.2.2.2
    set V := connectedComponentIn (offTriple E.lower E.upper c) (E.w m) with hV
    have hVo : IsOpen V := (((hcl hA).union (hcl hB)).union (hcl hC)).isOpen_compl
      |>.connectedComponentIn
    obtain ⟨p, hpV, hpz⟩ := exists_ne_mem_of_isOpen hVo (mem_connectedComponentIn hzT)
    obtain ⟨C, hCp, hCt, hCs⟩ := exists_coordinates
      (hVo.sdiff (isClosed_singleton (x := E.w m))) (show p ∈ V \ {E.w m} from ⟨hpV, hpz⟩)
    have hs : IsHandleSetting C (E.w m) E.lower E.upper c ![torusLower, torusUpper, τ] :=
      ⟨hτ, hT, hCt, fun q hq => (hCs hq).1, fun h => (hCs h).2 rfl⟩
    have hsrc := hs.notMem_source
    have hrw : range E.w = {E.w m} := eq_singleton_iff_unique_mem.2
      ⟨mem_range_self m, forall_mem_range.2 fun n => by rw [Subsingleton.elim n m]⟩
    have hdE : Disjoint (C.coord 0).source (circleSet E.lower ∪ circleSet E.upper ∪ range E.w) :=
      disjoint_left.2 fun q hq h => h.elim (fun h => connectedComponentIn_subset _ _ (hCs hq).1
        (Or.inl h)) fun h => (hCs hq).2 (hrw ▸ h)
    have hdB : Disjoint (C.coord 0).source (circleSet E.lower ∪ circleSet c ∪ range E.w) :=
      disjoint_left.2 fun q hq h => h.elim (fun h => connectedComponentIn_subset _ _ (hCs hq).1
        (h.imp Or.inl id)) fun h => (hCs hq).2 (hrw ▸ h)
    have hcomp : ∀ {U : Set E.Surface}, U ⊆ circleSet E.lower ∪ circleSet E.upper ∪ circleSet c →
        C.point 0 ∈ connectedComponentIn Uᶜ (E.w m) := fun hU =>
      connectedComponentIn_mono _ (compl_subset_compl.2 hU) (hCs (C.point_mem 0)).1
    have hrE : ∃ n, C.point 0 ∈
        connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w n) :=
      ⟨m, hcomp (by rw [iUnion_union_distrib]; exact subset_union_left)⟩
    have hrB : ∃ n, C.point 0 ∈
        connectedComponentIn (⋃ j, range (B.lower j) ∪ range (B.upper j))ᶜ (B.w n) :=
      ⟨m, hcomp (by
        rw [iUnion_union_distrib]
        exact union_subset_union_left _ subset_union_left)⟩
    -- the second class
    have h0 : ∀ (γ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 x.1)
        (μ n : ℤ), IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) γ μ →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) (E.w m)
          γ n → μ = 2 * n := fun γ μ n hμ hn => by
      have h := htx (μ - 2 * n) ⟨γ, μ, fun _ => n, hμ, fun i => by
        rwa [Subsingleton.elim i m], by simp [maslovDifference, hk]⟩
      omega
    obtain ⟨θ₂, ψ₂, F₂, r₂, h2₂, htop₂, hF₂, hr₂⟩ :=
      exists_dualShift E.d_pos hs.swap.triple hd.symm y.2 x.2
        fun θ _ ψ => exists_chernSquare_of_far hs.swap.triple E.d_pos hd.symm hdet x.2 h0 ψ
    -- the old laws
    have e₁ := htwo E hc hx m E.d x y θ₁ ψ₁ r₁ F₁ hk htx hty h2₁ htop₁ hF₁ hr₁
    have e₂ := htwo B (c := E.upper)
      (show IsDiagramFamily B E.upper from ⟨E.upper_isSmoothEmbedding, E.upper_disjoint,
        (isDiagramFamily_upper E).w_notMem, E.upper_component⟩)
      E.transverse m E.d y x θ₂ ψ₂ r₂ F₂ hk hty (show IsTorsionAt E x from htx) h2₂ htop₂ hF₂ hr₂
    -- the models and their twists
    obtain ⟨K, hK⟩ := hs.exists_shift_both hd ψ₁
    let M₁ := modelDiagram E C hCt hdE
    let M₂ := modelDiagram B C hCt hdB
    have hT₁ := hs.isPointedTriple
    have hT₂ := hs.swap.isPointedTriple
    have hf₁ : IsDiagramFamily M₁ (modelCircles E C c τ) :=
      isDiagramFamily_of_isAttachingFamily (D := M₁) hk (m := m) hT₁.2.2.2.1
    have hf₂ : IsDiagramFamily M₂ (modelCircles E C E.upper τ) :=
      isDiagramFamily_of_isAttachingFamily (D := M₂) hk (m := m) hT₂.2.2.2.1
    have hc₁ : Crosses M₁.lower (modelCircles E C c τ) := hT₁.2.2.2.2.2.1.crosses
    have hc₂ : Crosses M₂.lower (modelCircles E C E.upper τ) := hT₂.2.2.2.2.2.1.crosses
    obtain ⟨e, hpos, hfix, heL, heU⟩ := htwist E C hCt
    -- the degrees on the sums
    obtain ⟨x₁, w₁, y₁, χ₁, G₁, s₁, hG₁, hs₁, hK₁, ⟨hx₁, hxx₁⟩, hw₁, hy₁, hyy₁⟩ :=
      hK E.upper c (Or.inl ⟨rfl, rfl⟩) ψ₁ F₁ r₁ hF₁ hr₁
    obtain ⟨y₂, w₂, x₂, χ₂, G₂, s₂, hG₂, hs₂, hK₂, ⟨hy₂, hyy₂⟩, hw₂, hx₂, hxx₂⟩ :=
      hK c E.upper (Or.inr ⟨rfl, rfl⟩) ψ₂ F₂ r₂ hF₂ hr₂
    have hmodel : ∀ (D : PointedDiagram) (u : D.Generator), D.k = 1 → IsTorsionAt D u →
        ∀ (C : BoundaryCoordinates D.Surface 1) (hCt : (C.coord 0).target = ball 0 4)
        (hdis : Disjoint (C.coord 0).source (circleSet D.lower ∪ circleSet D.upper ∪ range D.w)),
        (∃ n, C.point 0 ∈
          connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w n)) →
        ∀ g, HasStabilisationGap δ D u g → ∀ u' : (modelDiagram D C hCt hdis).Generator,
        (∀ q ∈ points u.1, oldMap C q ∈ points u'.1) →
        IsTorsionAt (modelDiagram D C hCt hdis) u' ∧
          δ (modelDiagram D C hCt hdis) u' - δ D u = g := by
      intro D u hkD htu C hCt hdis hreg g hgu u' hu'
      obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram D C hCt hdis
      have hw : f '' range D.w = range (modelDiagram D C hCt hdis).w := by
        show f '' range D.w = range (oldMap C ∘ D.w)
        rw [range_comp (oldMap C) D.w]
        exact EqOn.image_eq fun _ ⟨j, hj⟩ => hj ▸ hold ((notMem_coord_source D C hdis).2.2 j)
      have hover : ∀ q ∈ points u.1, f q ∈ points u'.1 := fun q hq => by
        obtain ⟨r, hr, hur⟩ := u.2.1
        rw [← hur, SymmetricProductSpace.mem_points_mk] at hq
        obtain ⟨k, rfl⟩ := hq
        obtain ⟨t, ht⟩ := hr k
        rw [show f (r k) = oldMap C (r k) from
          hold (ht ▸ (notMem_coord_source D C hdis).1 k t)]
        exact hu' _ (hur ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
      exact ⟨isTorsionAt_of_isStabilisationMap hkD hf hw hreg hover htu,
        hgu _ _ f hf hw hreg u' hover⟩
    obtain ⟨t₁, a₁⟩ := hmodel E x hk htx C hCt hdE hrE g hg ⟨x₁, hx₁⟩ hxx₁
    obtain ⟨t₂, a₂⟩ := hmodel B y hk hty C hCt hdB hrB g' hg' ⟨y₂, hy₂⟩ hyy₂
    obtain ⟨u₁, b₁⟩ := hg'.twisted_sub hdiffeo hτ (E := B) hk hCt hdB hrB e hpos hfix heL heU hty
      (show IsDiagramFamily M₂ (modelCircles B C B.upper τ) from
        isDiagramFamily_of_isAttachingFamily (D := M₂) hk (m := m) hT₁.2.2.2.1)
      (show Crosses M₂.lower (modelCircles B C B.upper τ) from hc₁) ⟨y₁, hy₁⟩ hyy₁
    obtain ⟨u₂, b₂⟩ := hg.twisted_sub hdiffeo hτ (E := E) hk hCt hdE hrE e hpos hfix heL heU htx
      (show IsDiagramFamily M₁ (modelCircles E C E.upper τ) from
        isDiagramFamily_of_isAttachingFamily (D := M₁) hk (m := m) hT₂.2.2.2.1)
      hc₂ ⟨x₂, hx₂⟩ hxx₂
    have htopNew : ∀ {g g' : Fin E.d → Circle → E.Surface} {w},
        IsHandleSetting C (E.w m) E.lower g g' ![torusLower, torusUpper, τ] → IsDualPair g g' →
        w ∈ torus (range ∘ modelCircles E C g torusUpper) ∩ torus (range ∘ modelCircles E C g' τ) →
        IsTopIntersectionPoint (range ∘ modelCircles E C g torusUpper)
          (range ∘ modelCircles E C g' τ) (oldMap C (E.w m)) w := fun h hdd hw =>
      isTopIntersectionPoint_of_isDualPair (h.isDualPair hdd) h.isPointedTriple.2.2.1
        h.isPointedTriple.2.2.2.1 hw
    have n₁ := htwo M₁ hf₁ hc₁ m (E.d + 1) ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ w₁ χ₁ s₁ G₁ hk t₁ u₁
      (hs.isTwoHandleTriple hd) (htopNew hs hd hw₁) hG₁ hs₁
    have n₂ := htwo M₂ hf₂ hc₂ m (E.d + 1) ⟨y₂, hy₂⟩ ⟨x₂, hx₂⟩ w₂ χ₂ s₂ G₂ hk t₂ u₂
      (hs.swap.isTwoHandleTriple hd.symm) (htopNew hs.swap hd.symm hw₂) hG₂ hs₂
    simp only [triangleDegree] at e₁ e₂ n₁ n₂
    have b₁' : δ (withCircles (isDiagramFamily_lower M₁) hf₁ hc₁) ⟨y₁, hy₁⟩ - δ B y = g' := b₁
    have b₂' : δ (withCircles (isDiagramFamily_lower M₂) hf₂ hc₂) ⟨x₂, hx₂⟩ - δ E x = g := b₂
    have e₁' : δ B y - δ E x = r₁ - F₁ := e₁
    have e₂' : δ E x - δ B y = r₂ - F₂ := e₂
    linarith
  exact hg'

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
