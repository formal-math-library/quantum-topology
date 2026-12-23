/-
Surgery on a marked closed 3-manifold along a knot off its surface.
-/
import Canon.Lemmas.Clasper.FramedDehnExists
import Canon.Lemmas.Clasper.FramedSurgeryReindex
import Canon.Lemmas.FurtherTheory.NullMove.Comparison
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CoreConstant

/-!
# Surgery on marked manifolds

A closed 3-manifold with a surface, a second surface and a curve is changed by a surgery on a knot
off the surface and the curve, on which the second surface has degree zero.  The result has two
surfaces and a curve again.

## Main results

* `InstantonKnot.Marked.exists_isSurgery`: the surgered manifold.
-/

open scoped Manifold ContDiff
open Set Topology Knot Clasper FurtherTheory.NullMove InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {κ : ℝ × ℂ → M} {f : M → N} {ν : ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The angular form of a map to the circle is read off in any coordinates. -/
theorem angularForm_apply_mfderiv {η : N → ℂ} {θ : M → ℂ} {x : M}
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x) (hη : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) η (f x))
    (h : η ∘ f =ᶠ[𝓝 x] θ) (v : TangentSpace (𝓡 3) x) :
    Manifold.angularForm (𝓡 3) η (f x) (fun _ => mfderiv (𝓡 3) (𝓡 3) f x v) =
      Manifold.angularForm (𝓡 3) θ x fun _ => v := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x v =
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
    rw [← h.mfderiv_eq, mfderiv_comp x hη hf]
    rfl
  have h2 : η (f x) = θ x := h.self_of_nhds
  simp only [Manifold.angularForm, h2]
  exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ x) * z).im) h1.symm

/-- **Functions pass to a surgered manifold** if they are constant near the core. -/
theorem exists_comp_eq_of_isFramedSurgery [T2Space M]
    (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν) {θ : M → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ p : ℝ × ℂ, ‖p.2‖ < r → θ (κ p) = c) :
    ∃ η : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η ∧
      (∀ p ∉ GraphClasper.tubeCores fun _ : Unit => κ, η (f p) = θ p) ∧
        ∀ s : ℝ, η (ν (s, 0)) = c := by
  have key : ∀ y, ∃ z, (∀ p ∉ GraphClasper.tubeCores fun _ : Unit => κ, f p = y → z = θ p) ∧
      ((∀ p ∉ GraphClasper.tubeCores fun _ : Unit => κ, f p ≠ y) → z = c) := fun y => by
    by_cases hy : ∃ p, p ∉ (GraphClasper.tubeCores fun _ : Unit => κ) ∧ f p = y
    · obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨θ q, fun p hp e => by rw [h.2.2.1 hp hq e], fun h1 => absurd rfl (h1 q hq)⟩
    · exact ⟨c, fun p hp e => absurd ⟨p, hp, e⟩ hy, fun _ => rfl⟩
  choose η h1 h2 using key
  have hη : ∀ p ∉ GraphClasper.tubeCores fun _ : Unit => κ, η (f p) = θ p :=
    fun p hp => h1 _ p hp rfl
  have hη0 : ∀ s : ℝ, η (ν (s, 0)) = c := fun s => h2 _ fun p hp e =>
    h.2.2.2.2.2.2.2.1 () s ⟨p, hp, e⟩
  have hην : ∀ p : ℝ × ℂ, ‖p.2‖ < min r 1 → η (ν p) = c := by
    rintro ⟨s, w⟩ hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hη0 s
    · obtain ⟨e1, e2, e3⟩ :=
        apply_tube_of_isFramedSurgery h () s hw0 (hw.trans_le (min_le_right _ _))
      rw [← e3, hη _ e2]
      exact hc _ (e1.trans_lt (hw.trans_le (min_le_left _ _)))
  refine ⟨η, fun y => ?_, hη, hη0⟩
  have hcore : IsClosed (GraphClasper.tubeCores fun _ : Unit => κ) :=
    h.1.isCompact_tubeCores.isClosed
  by_cases hy : ∃ p, p ∉ (GraphClasper.tubeCores fun _ : Unit => κ) ∧ f p = y
  · obtain ⟨p, hp, rfl⟩ := hy
    have hev := hcore.isOpen_compl.mem_nhds hp
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (h.2.1.contMDiffAt hev)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.1 p hp)) hθ.contMDiffAt
      (Filter.eventually_of_mem hev hη)
  · obtain ⟨x, ⟨s, w⟩, hq, rfl⟩ := (mem_or_mem_of_isFramedSurgery h y).resolve_left hy
    obtain rfl : w = 0 := by_contra fun hw => hy
      ⟨_, (apply_tube_of_isFramedSurgery h x s hw (mem_ball_zero_iff.1 hq.2)).2⟩
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) ((h.2.2.2.2.1 ()).contMDiffAt
      ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hq))
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.2.2.1 () _ hq))
      (contMDiffAt_const (c := c)) ?_
    filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      (show (s, (0 : ℂ)) ∈ univ ×ˢ Metric.ball (0 : ℂ) (min r 1) by simp [hr])] with p hp
    exact hην p (mem_ball_zero_iff.1 hp.2)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A transverse curve goes to a transverse curve under a map that is a local diffeomorphism near
it. -/
theorem isTransverseCurve_image [T2Space N] {η : N → ℂ} {θ : M → ℂ} {w : Set M}
    (hw : IsTransverseCurve (𝓡 3) θ w) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η) (hi : InjOn f w)
    (hf : ∀ y ∈ w, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y ∧
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) ∧ η ∘ f =ᶠ[𝓝 y] θ) :
    IsTransverseCurve (𝓡 3) η (f '' w) := by
  obtain ⟨n, c, hc, hd, rfl, ht⟩ := hw
  have hm : ∀ k z, c k z ∈ ⋃ k, range (c k) := fun k z => mem_iUnion.2 ⟨k, z, rfl⟩
  have hs : ∀ k, ContMDiff (𝓡 1) (𝓡 3) ∞ (f ∘ c k) := fun k z =>
    (hf _ (hm k z)).1.comp z (c k).contMDiff.contMDiffAt
  refine ⟨n, fun k => ⟨f ∘ c k, hs k⟩, fun k => ?_, fun k l hkl => ?_, ?_, fun k t => ?_⟩
  · exact ((hs k).continuous.isClosedEmbedding fun z z' e =>
      (hc k).injective (hi (hm k z) (hm k z') e)).isEmbedding
  · simp only [ContMDiffMap.coeFn_mk, range_comp]
    exact (hd hkl).image hi (subset_iUnion (fun k => range (c k)) k)
      (subset_iUnion (fun k => range (c k)) l)
  · simp only [ContMDiffMap.coeFn_mk, range_comp, image_iUnion]
  · have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t :=
      ((c k).contMDiff.comp Manifold.isLocalDiffeomorph_circleExp.contMDiff).mdifferentiableAt
        (by simp)
    obtain ⟨h1, h2, h3⟩ := hf _ (hm k (Circle.exp t))
    have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => f (c k (Circle.exp s))) t (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 3) f (c k (Circle.exp t))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ)) :=
      congrArg (fun A => A (1 : ℝ)) (mfderiv_comp t (h1.mdifferentiableAt (by simp)) hγ)
    refine ⟨fun h5 => (ht k t).1 (h2 ((h4.symm.trans h5).trans (map_zero _).symm)), fun h5 => ?_⟩
    have h6 := angularForm_apply_mfderiv (h1.mdifferentiableAt (by simp))
      (hη.mdifferentiableAt (by simp)) h3
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ))
    rw [← h4] at h6
    exact fun h7 => (ht k t).2 (h3.self_of_nhds.symm.trans h5) (h6.symm.trans h7)

omit [IsManifold (𝓡 3) ∞ N] in
/-- Two disjoint transverse curves make up one. -/
theorem isTransverseCurve_union {θ : N → ℂ} {w w' : Set N} (h : IsTransverseCurve (𝓡 3) θ w)
    (h' : IsTransverseCurve (𝓡 3) θ w') (hd : Disjoint w w') :
    IsTransverseCurve (𝓡 3) θ (w ∪ w') := by
  obtain ⟨n, c, h1, h2, rfl, h3⟩ := h
  obtain ⟨m, c', h1', h2', rfl, h3'⟩ := h'
  have hcc : ∀ k l, Disjoint (range (c k)) (range (c' l)) := fun k l =>
    hd.mono (subset_iUnion (fun k => range (c k)) k) (subset_iUnion (fun l => range (c' l)) l)
  let d : Fin n ⊕ Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯ := Sum.elim c c'
  have h4 : Pairwise fun x y => Disjoint (range (d x)) (range (d y)) := by
    rintro (k | k) (l | l) hkl
    exacts [h2 fun e => hkl (e ▸ rfl), hcc k l, (hcc l k).symm, h2' fun e => hkl (e ▸ rfl)]
  refine ⟨n + m, d ∘ finSumFinEquiv.symm, fun k => ?_,
    fun k l hkl => h4 (finSumFinEquiv.symm.injective.ne hkl), ?_, fun k => ?_⟩
  · rw [Function.comp_apply]
    rcases finSumFinEquiv.symm k with k | k
    exacts [h1 k, h1' k]
  · exact (iUnion_sum.symm : _ = ⋃ x, range (d x)).trans
      (finSumFinEquiv.symm.surjective.iUnion_comp fun x => range (d x)).symm
  · rw [Function.comp_apply]
    rcases finSumFinEquiv.symm k with k | k
    exacts [h3 k, h3' k]

/-- The new core of a surgery is a transverse curve if it is off the surface. -/
theorem isTransverseCurve_newCore [T2Space N]
    (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν) {η : N → ℂ}
    (hη : ∀ s : ℝ, η (ν (s, 0)) ≠ 1) :
    IsTransverseCurve (𝓡 3) η (range fun s : ℝ => ν (s, 0)) := by
  have hq : ∀ s : ℝ, (s, (0 : ℂ)) ∈ univ ×ˢ Metric.ball (0 : ℂ) 1 := fun s => by simp
  have hν : ∀ s t : ℝ, ν (s, 0) = ν (t, 0) ↔ Circle.exp s = Circle.exp t := fun s t => by
    rw [h.2.2.2.2.2.2.1 () () _ (hq s) _ (hq t), Circle.ext_iff]
    simp
  let c : Circle → N := fun z => ν (Complex.arg z, 0)
  have hc : ∀ s, c (Circle.exp s) = ν (s, 0) := fun s => (hν _ _).2 (Circle.exp_arg _)
  have hcf : c ∘ Circle.exp = fun s => ν (s, 0) := funext hc
  have hνs : ∀ s : ℝ, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ ν (s, 0) := fun s =>
    (h.2.2.2.2.1 ()).contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds (hq s))
  have hcs : ContMDiff (𝓡 1) (𝓡 3) ∞ c := by
    rw [← Manifold.isLocalDiffeomorph_circleExp.contMDiff_comp_iff Circle.exp_surjective]
    exact hcf ▸ fun s => (hνs s).comp s
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  refine ⟨1, fun _ => ⟨c, hcs⟩, fun _ => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_,
    fun _ t => ⟨?_, fun h1 => absurd ((congrArg η (hc t)).symm.trans h1) (hη t)⟩⟩
  · refine (hcs.continuous.isClosedEmbedding fun z z' e => ?_).isEmbedding
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact (hν _ _).1 e
  · rw [iUnion_const, ← hcf]
    exact Circle.exp_surjective.range_comp c
  · have h0 : HasFDerivAt (fun s : ℝ => (s, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℝ ℂ) t :=
      hasFDerivAt_prodMk_left t 0
    have h1 := ((hνs t).mdifferentiableAt (by simp)).hasMFDerivAt.comp t h0.hasMFDerivAt
    have h2 := h1.congr_of_eventuallyEq (f₁ := c ∘ Circle.exp) (.of_forall hc)
    intro h3
    have h4 := (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (h.2.2.2.2.2.1 () _ (hq t))).injective
      ((congrArg (fun A => A (1 : ℝ)) h2.mfderiv).symm.trans (h3.trans (map_zero _).symm))
    exact one_ne_zero (congrArg Prod.fst h4)

/-- **The surgered marked manifold.**  The knot is off the surface and the curve, and the second
surface has degree zero on it.  The new core may be added to the curve. -/
theorem Marked.exists_isSurgery (A : Marked) {K : Link (𝓡 3) A.Y 1} (T : Tube K)
    (hT : T.PreservesOrientation A.orientation)
    (hsurface : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → A.surface (T 0 p) = -1)
    (hgrading : ∃ h : ℝ → ℝ, Continuous h ∧ h.Periodic (2 * Real.pi) ∧
      ∀ t, A.grading (K 0 t) = Complex.exp (h t * Complex.I))
    (hcurve : Disjoint A.curve (solidTorus (T 0))) (core : Prop) :
    ∃ (B : Marked) (f : A.Y → B.Y) (ν : ℝ × ℂ → B.Y), A.IsSurgery B (T 0) f ν ∧
      (∀ y ∉ range (K 0), B.surface (f y) = A.surface y) ∧ (∀ s, B.surface (ν (s, 0)) = -1) ∧
        B.curve = f '' A.curve ∪ {y | core ∧ y ∈ range fun s : ℝ => ν (s, 0)} ∧
          B.genus = A.genus := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    (Y := { carrier := A.Y, orientation := A.orientation }) T hT (p := fun _ => 0)
    (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  obtain ⟨f, ν', h'⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hN
  let ν := ν' 0
  have h : IsFramedSurgery A.orientation (fun _ : Unit => T 0) N.orientation f fun _ => ν :=
    h'.reindex (Equiv.ofUnique Unit (Fin 1))
  have hcore : (GraphClasper.tubeCores fun _ : Unit => T 0) = range (K 0) := by
    simp only [GraphClasper.tubeCores, T.core, iUnion_const]
  have hcases : ∀ y, (∃ p ∉ range (K 0), f p = y) ∨ ∃ s, ν (s, 0) = y := fun y => by
    rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨x, ⟨s, w⟩, hq, rfl⟩
    · exact .inl ⟨p, hcore ▸ hp, rfl⟩
    · rcases eq_or_ne w 0 with rfl | hw
      · exact .inr ⟨s, rfl⟩
      · obtain ⟨-, h1, h2⟩ := apply_tube_of_isFramedSurgery h x s hw (mem_ball_zero_iff.1 hq.2)
        exact .inl ⟨_, hcore ▸ h1, h2⟩
  obtain ⟨η₁, hη₁, hf₁, hc₁⟩ := exists_comp_eq_of_isFramedSurgery h A.contMDiff_surface one_pos
    fun p hp => hsurface p hp.le
  obtain ⟨h₀, hh, hp, hlog⟩ := hgrading
  obtain ⟨θ, hθ, hθ1, hθ2, hθ3, -⟩ :=
    exists_eq_const_near_core T A.contMDiff_grading A.norm_grading hh hp hlog
  obtain ⟨η₂, hη₂, hf₂, hc₂⟩ := exists_comp_eq_of_isFramedSurgery h hθ one_half_pos hθ3
  rw [hcore] at hf₁ hf₂
  have hclosed : IsClosed (range (K 0)) := hcore ▸ h.1.isCompact_tubeCores.isClosed
  have hfd : ∀ p ∉ range (K 0), ContMDiffAt (𝓡 3) (𝓡 3) ∞ f p ∧
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f p) ∧ η₁ ∘ f =ᶠ[𝓝 p] A.surface := fun p hp => by
    have h1 := hclosed.isOpen_compl.mem_nhds hp
    rw [← hcore] at hp
    exact ⟨h.2.1.contMDiffAt (hcore ▸ h1), (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (h.2.2.2.1 p hp)).injective, Filter.eventually_of_mem h1 hf₁⟩
  have hAcore : ∀ y ∈ A.curve, y ∉ range (K 0) := by
    rintro _ hy ⟨t, rfl⟩
    exact disjoint_left.1 hcurve hy ⟨(t, 0), by simp, T.core 0 t⟩
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hconn : ConnectedSpace N.carrier := by
    have : LocallyPathConnectedSpace A.Y :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) A.Y
    have : PathConnectedSpace A.Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have := hN.pathConnectedSpace
    infer_instance
  have hregular : ∀ y, η₁ y = 1 → Manifold.angularForm (𝓡 3) η₁ y ≠ 0 := fun y hy h0 => by
    rcases hcases y with ⟨p, hp, rfl⟩ | ⟨s, rfl⟩
    · refine A.regular_surface p ((hf₁ p hp).symm.trans hy)
        (ContinuousAlternatingMap.ext fun v => ?_)
      have h1 := angularForm_apply_mfderiv ((hfd p hp).1.mdifferentiableAt (by simp))
        (hη₁.mdifferentiableAt (by simp)) (hfd p hp).2.2 (v 0)
      rw [h0] at h1
      exact (congrArg _ (funext fun i => by rw [Subsingleton.elim i 0])).trans h1.symm
    · exact hne ((hc₁ s).symm.trans hy)
  have hinj : InjOn f (range (K 0))ᶜ := hcore ▸ h.2.2.1
  have hnew : ∀ p ∉ range (K 0), ∀ s : ℝ, f p ≠ ν (s, 0) := fun p hp s e =>
    h.2.2.2.2.2.2.2.1 () s ⟨p, hcore ▸ hp, e⟩
  have hcurve₁ : IsTransverseCurve (𝓡 3) η₁
      (f '' A.curve ∪ {y | core ∧ y ∈ range fun s : ℝ => ν (s, 0)}) := by
    have h1 := isTransverseCurve_image A.isTransverseCurve hη₁ (hinj.mono hAcore)
      fun y hy => hfd y (hAcore y hy)
    by_cases hcore' : core
    · simp only [hcore', true_and, ofPred_mem_eq]
      refine isTransverseCurve_union h1 (isTransverseCurve_newCore h fun s e =>
        hne ((hc₁ s).symm.trans e)) (disjoint_left.2 ?_)
      rintro _ ⟨y, hy, rfl⟩ ⟨s, hs⟩
      exact hnew y (hAcore y hy) s hs.symm
    · simpa only [hcore', false_and, ofPred_false, union_empty] using h1
  have hinter : (f '' A.curve ∪ {y | core ∧ y ∈ range fun s : ℝ => ν (s, 0)}) ∩ {y | η₁ y = 1} =
      f '' (A.curve ∩ {y | A.surface y = 1}) := by
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩ | ⟨-, s, rfl⟩, hy⟩
      · exact ⟨p, ⟨hp, (hf₁ p (hAcore p hp)).symm.trans hy⟩, rfl⟩
      · exact absurd ((hc₁ s).symm.trans hy) hne
    · rintro ⟨p, ⟨hp, hy⟩, rfl⟩
      exact ⟨.inl ⟨p, hp, rfl⟩, (hf₁ p (hAcore p hp)).trans hy⟩
  let B : Marked :=
    { Y := N.carrier
      orientation := N.orientation
      surface := η₁
      contMDiff_surface := hη₁
      norm_surface := fun y => by
        rcases hcases y with ⟨p, hp, rfl⟩ | ⟨s, rfl⟩
        exacts [hf₁ p hp ▸ A.norm_surface p, by rw [hc₁, norm_neg, norm_one]]
      regular_surface := hregular
      grading := η₂
      contMDiff_grading := hη₂
      norm_grading := fun y => by
        rcases hcases y with ⟨p, hp, rfl⟩ | ⟨s, rfl⟩
        exacts [hf₂ p hp ▸ hθ1 p, by rw [hc₂, norm_one]]
      curve := f '' A.curve ∪ {y | core ∧ y ∈ range fun s : ℝ => ν (s, 0)}
      isTransverseCurve := hcurve₁
      odd_ncard := by
        rw [hinter, (hinj.mono fun y hy => hAcore y hy.1).ncard_image]
        exact A.odd_ncard
      genus := A.genus }
  have htorus : ∀ y ∉ solidTorus (T 0), y ∉ range (K 0) := by
    rintro _ hy ⟨t, rfl⟩
    exact hy ⟨(t, 0), by simp, T.core 0 t⟩
  refine ⟨B, f, ν, ⟨⟨K, T, rfl⟩, h, ⟨0, continuousOn_const, fun y hy => ?_⟩, ⟨0,
    continuousOn_const, fun y hy => ?_⟩, hcurve⟩, hf₁, hc₁, rfl, rfl⟩
  · exact (hf₁ y (htorus y hy)).trans (by simp)
  · refine ((hf₂ y (htorus y hy)).trans (hθ2 y fun ⟨p, hp, e⟩ => hy ⟨p, ?_, e⟩)).trans (by simp)
    simpa using le_of_lt hp

end FurtherProofs.InstantonKnot
