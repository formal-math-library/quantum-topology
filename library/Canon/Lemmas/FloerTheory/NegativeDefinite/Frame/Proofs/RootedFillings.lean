/-
The two fillings of the re-rooted tube that carry the crossing of a trace.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.TwoHandleTrace
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Reroot
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.TorusRetraction
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryExists

/-!
# Fillings of the re-rooted tube

Let `N` be the surgery of a framed circle `S` of `M`, the tube of a knot with its disc conjugated,
and let `i` carry the complement of the belt circle `B` of `N` to the complement of the core.
The surgery `Y` with coefficient one along the tube has a positive tube of a knot with gluing
data of its fillings with coefficients zero and one, in `M` and in `N`, which differ by `i` on
the whole complement of the knot.  So the two ends of a trace are fillings of one knot with the
outgoing end read by the trace itself.

## Main results

* `FloerTheory.NegativeDefinite.exists_crossedFilling`: the filling of the tube by the crossing.
* `FloerTheory.NegativeDefinite.exists_meridianFilling`: the second filling over a given first one.
* `FloerTheory.NegativeDefinite.exists_rootedFillings`: the two fillings from the crossing.
* `FloerTheory.NegativeDefinite.IsSaddleFlow.exists_crossedFilling`,
  `IsSaddleFlow.exists_meridianFilling`, `IsSaddleFlow.exists_rootedFillings`: with `crossMap`
  of a flow.
-/

open Set Filter Function Metric
open FloerAnalysis (planeIso)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Surgery.Filling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K} {p q r s : ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Gluing data along a positive tube make a surgery. -/
theorem isOrientedDehnSurgery (F : Filling oY T p q r s M oM) (hT : T.PreservesOrientation oY) :
    Manifold3.IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oM :=
  ⟨inferInstance, hT, F.e, fun _ => F.h, fun _ => r, fun _ => s, F.isOpenEmbedding, F.contMDiff_e,
    F.orientation, fun _ => F.contMDiff_h, fun _ => F.preserves_h,
    by rw [iUnion_const]; exact F.cover, fun _ => F.det, F.glue'⟩

end FloerAnalysis.Surgery.Filling

namespace FloerTheory.NegativeDefinite

/-- The point of the handle `ℝ² × S¹` with the disc coordinate `x.2` at the angle `x.1`. -/
private def handlePoint (x : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (planeIso.symm x.2, Manifold.anglePoint (EuclideanSpace.single 0 x.1))

/-- The circle coordinate of a point of the handle is the exponential of the angle. -/
private theorem planeIso_anglePoint (t : ℝ) :
    planeIso (Manifold.anglePoint (EuclideanSpace.single 0 t) : EuclideanSpace ℝ (Fin 2)) =
      Complex.exp (t * Complex.I) :=
  FloerAnalysis.planeIso_eq_exp (by simp [Manifold.anglePoint]) (by simp [Manifold.anglePoint])

/-- The coordinates of the handle are smooth with bijective differentials. -/
private theorem contMDiffAt_handlePoint (x : ℝ × ℂ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) ∞ handlePoint x ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) handlePoint x) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hs : ContDiff ℝ ∞
      fun x : ℝ × ℂ => (EuclideanSpace.single 0 x.1 : EuclideanSpace ℝ (Fin 1)) := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    simpa using contDiff_fst
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) ∞ handlePoint :=
    ((planeIso.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd).contMDiff).prodMk
      (Manifold.contMDiff_anglePoint.comp hs.contMDiff)
  refine ⟨hc x, ?_⟩
  -- a smooth left inverse near the point
  set c₀ := Complex.exp (-(x.1 : ℂ) * Complex.I)
  let P : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ × ℂ :=
    fun z => (x.1 + (Complex.log (planeIso (z.2 : EuclideanSpace ℝ (Fin 2)) * c₀)).im,
      planeIso z.1)
  have hval : ∀ y : ℝ × ℂ, planeIso ((handlePoint y).2 : EuclideanSpace ℝ (Fin 2)) * c₀ =
      Complex.exp (((y.1 - x.1 : ℝ) : ℂ) * Complex.I) := fun y => by
    rw [show planeIso ((handlePoint y).2 : EuclideanSpace ℝ (Fin 2)) = _ from
      planeIso_anglePoint y.1, ← Complex.exp_add]
    push_cast
    ring_nf
  have hP : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) P (handlePoint x) := by
    have hin : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
        fun z : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          (planeIso (z.2 : EuclideanSpace ℝ (Fin 2)), planeIso z.1) :=
      ((planeIso.toContinuousLinearEquiv.contDiff.contMDiff).comp
        ((contMDiff_coe_sphere (n := 1)).comp contMDiff_snd)).prodMk_space
        ((planeIso.toContinuousLinearEquiv.contDiff.contMDiff).comp contMDiff_fst)
    have hlog : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (x.1 + (Complex.log (p.1 * c₀)).im, p.2))
        (planeIso ((handlePoint x).2 : EuclideanSpace ℝ (Fin 2)), planeIso (handlePoint x).1) := by
      have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Complex.log (p.1 * c₀))
          (planeIso ((handlePoint x).2 : EuclideanSpace ℝ (Fin 2)), planeIso (handlePoint x).1) :=
        ((Complex.contDiffAt_log (n := ∞) (by rw [hval]; simp)).restrict_scalars ℝ).comp _
          (contDiffAt_fst.mul contDiffAt_const)
      exact (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _ h1)).prodMk
        contDiffAt_snd
    exact ((hlog.contMDiffAt.comp (handlePoint x) hin.contMDiffAt).mdifferentiableAt (by simp))
  have hPid : P ∘ handlePoint =ᶠ[𝓝 x] id := by
    filter_upwards [continuousAt_fst (Ioo_mem_nhds (sub_lt_self x.1 Real.pi_pos)
      (lt_add_of_pos_right x.1 Real.pi_pos))] with y hy
    refine Prod.ext ?_ (planeIso.apply_symm_apply y.2)
    show x.1 + (Complex.log (planeIso ((handlePoint y).2 : EuclideanSpace ℝ (Fin 2)) * c₀)).im = _
    rw [hval, Complex.log_exp (by simp; linarith [hy.1, hy.2])
      (by simp; linarith [hy.1, hy.2, Real.pi_pos])]
    simp
  have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) handlePoint x) := by
    refine Manifold.injective_mfderiv_of_comp_eventuallyEq
      ((hc x).mdifferentiableAt (by simp)) hP hPid ?_
    rw [mfderiv_id]
    exact fun _ _ h => h
  let L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) handlePoint x
  refine ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1 hi⟩
  simp

variable {M N Y : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- The framed circle read on the angle. -/
private theorem toFun_anglePoint {S : Manifold.FramedSphere.Embedding oM 1 2}
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (θ : ℝ) (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    S.toFun (Manifold.anglePoint (EuclideanSpace.single 0 θ), v) =
      T 0 (θ, (starRingEnd ℂ) (planeIso (v : EuclideanSpace ℝ (Fin 2)))) := by
  rw [hTS _ v θ (by simp [Manifold.anglePoint]) (by simp [Manifold.anglePoint]),
    FloerAnalysis.planeIso_apply]
  exact congrArg (fun w => T 0 (θ, w)) (Complex.ext (by simp) (by simp))

/-- The core of the framed circle of a tube is the knot. -/
theorem core_eq_range_knot {S : Manifold.FramedSphere.Embedding oM 1 2}
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) :
    S.core = range (K 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Manifold.exists_anglePoint_eq u
    refine ⟨θ 0, ?_⟩
    show _ = S.toFun _
    rw [show θ = EuclideanSpace.single 0 (θ 0) by ext k; fin_cases k; simp,
      toFun_anglePoint hTS, map_zero, map_zero, T.core]
    simp
  · rintro _ ⟨t, rfl⟩
    exact ⟨Manifold.anglePoint (EuclideanSpace.single 0 t),
      (toFun_anglePoint hTS t _).trans (by rw [map_zero, map_zero, T.core])⟩

omit [T2Space N] in
/-- **The filling by the old manifold.**  The surgery with coefficient one has a positive tube
whose filling with coefficient zero is the old manifold, embedded by the inverse of the
identification of the complements. -/
theorem exists_coreFilling
    (h₁ : Manifold3.IsOrientedDehnSurgery oM T (fun _ => 1) (fun _ => 1) oY) :
    ∃ (K' : Knot.Link (𝓡 3) Y 1) (T' : Knot.Tube K'), T'.PreservesOrientation oY ∧
      ∃ F : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 M oM,
        range F.e = (range (K 0))ᶜ ∧ F.coreCircle = range (K 0) ∧
        ∀ (y : K'.complement) (a u b : ℝ),
          (y : Y) = T' 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
          F.e y = T 0 (b, Complex.exp ((u : ℂ) + ((b - a : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨-, hT, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := h₁
  obtain ⟨K', T₁, e', hT₁, he', hes', heo', -, hinv, hglue'⟩ :=
    Manifold3.SurgeryData.exists_dual he hes heo hhs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have hK : ∀ i t, K' i t = h i (t, 0) := fun i t => by rw [← T₁.core, hT₁]
  have hr := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hhs i).continuous) hcov hglue hK
  have hrange : range e' = (range (K 0))ᶜ := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨m, rfl⟩ ⟨t, ht⟩
      obtain ⟨y, hy⟩ := hr.superset m.2
      rw [hinv m y hy.symm] at ht
      exact (K.mem_complement _).1 y.2 0 t ht
    · have hxc : x ∈ K.complement := (K.mem_complement _).2 fun i t ht => hx ⟨t, by
        rwa [← Subsingleton.elim i 0]⟩
      exact ⟨⟨e ⟨x, hxc⟩, hr.subset ⟨_, rfl⟩⟩, hinv _ ⟨x, hxc⟩ rfl⟩
  have hT₁o : T₁.PreservesOrientation oY := fun i => by
    rw [show T₁ i = h i from funext (hT₁ i)]
    exact hho i
  have hs : (s 0 : ℝ) = r 0 + 1 := by
    exact_mod_cast (show s 0 = r 0 + 1 by linarith [hdet 0])
  -- the rule along the twisted tube
  have hrule : ∀ (y : K'.complement) (a u b : ℝ),
      (y : Y) = (T₁.twist fun i => -s i) 0
        (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      e' y = T 0 (b, Complex.exp ((u : ℂ) + ((b - a : ℝ) : ℂ) * Complex.I)) := by
    intro y a u b hy
    refine hglue' 0 y b u (b - a) ?_
    rw [hy, Knot.Tube.twist_apply_exp]
    congr 2
    · push_cast [Pi.neg_apply]
      ring
    · congr 4
      push_cast [Pi.neg_apply]
      linear_combination (-b) * hs
  let h₀ : ℝ × ℂ → M := (T.rev.twist fun _ => 1) 0
  have h₀val : ∀ t u θ : ℝ, h₀ (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      T 0 (-t, Complex.exp ((u : ℂ) + ((-t - θ : ℝ) : ℂ) * Complex.I)) := fun t u θ => by
    show (T.rev.twist fun _ => 1) 0 _ = _
    rw [Knot.Tube.twist_apply_exp]
    show T 0 (-t, (starRingEnd ℂ) _) = _
    rw [← Complex.exp_conj]
    congr 3
    simp
    ring
  have h₀core : ∀ t : ℝ, h₀ (t, 0) = K 0 (-t) := fun t => by
    show (T.rev.twist fun _ => 1) 0 (t, 0) = _
    rw [Knot.Tube.twist_apply, mul_zero]
    show T 0 (-t, (starRingEnd ℂ) 0) = _
    rw [map_zero, T.core]
  refine ⟨K', T₁.twist fun i => -s i, fun i => Knot.Tube.twist_preserves _ (hT₁o i),
    ⟨e', h₀, he', hes', heo', (T.rev.twist fun _ => 1).contMDiff_self 0,
      Knot.Tube.twist_preserves _ (Knot.Tube.rev_preserves (hT 0)), ?_, by norm_num,
      fun y t u θ hy => ?_⟩, hrange, ?_, hrule⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range (K 0)
    · obtain ⟨t, rfl⟩ := hx
      exact Or.inr ⟨(-t, 0), by rw [h₀core, neg_neg]⟩
    · exact Or.inl (hrange.superset hx)
  · rw [h₀val, hrule y θ u (-t) (by rw [hy]; norm_num)]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨-t, (h₀core t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨-t, by show h₀ (-t, 0) = _; rw [h₀core, neg_neg]⟩

/-- **The filling by the crossing.**  A manifold with a belt circle and a crossing of its
complement onto the complement of the framed circle is the filling with coefficient zero of the
tube, embedded by the inverse of the crossing. -/
theorem exists_crossedFilling {S : Manifold.FramedSphere.Embedding oM 1 2}
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (hT : T.PreservesOrientation oM) {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ i Bᶜ) (hinj : InjOn i Bᶜ)
    (hor : ∀ y ∈ Bᶜ, oN.PreservesAt oM i y) (himage : i '' Bᶜ = S.coreᶜ) :
    ∃ F : FloerAnalysis.Surgery.Filling oM T 0 1 (-1) 0 N oN,
      F.coreCircle = B ∧ range F.e = Bᶜ ∧ (∀ y, F.e y ∉ B ∧ i (F.e y) = y) ∧
      ∀ (a : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (a * Complex.I) →
        F.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2))) ∉ B ∧
          i (F.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2)))) =
            S.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩) := by
  obtain ⟨g, hginj, hgs, hgd, hgB, hgi⟩ := hB
  -- the belt circle is closed
  have hBc : IsClosed B := by
    rw [hgB]
    exact ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      (hgs.continuousOn.mono (prod_mono (singleton_subset_iff.2 (mem_ball_self zero_lt_one))
        subset_rfl))).isClosed
  have : Nonempty N := ⟨g (0, Manifold.anglePoint 0)⟩
  have hSp := toFun_anglePoint hTS
  have hScore := core_eq_range_knot hTS
  -- the crossing and its inverse
  let j : M → N := invFunOn i Bᶜ
  have hjmem : ∀ x, x ∉ range (K 0) → j x ∉ B ∧ i (j x) = x := fun x hx => by
    have h : x ∈ i '' Bᶜ := by rw [himage, hScore]; exact hx
    exact ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hjleft : ∀ z, z ∉ B → j (i z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hicore : ∀ z, z ∉ B → i z ∉ range (K 0) := fun z hz => by
    have h := himage.subset ⟨z, hz, rfl⟩
    rwa [hScore] at h
  have hjs : ∀ x, x ∉ range (K 0) → ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x := fun x hx => by
    rw [← (hjmem x hx).2]
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (f := i) (f' := id) (by simp)
      (hi.contMDiffAt (hBc.isOpen_compl.mem_nhds (hjmem x hx).1))
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor _ (hjmem x hx).1))
      contMDiffAt_id
      (eventually_of_mem (hBc.isOpen_compl.mem_nhds (hjmem x hx).1) fun z hz => hjleft z hz)
  have hjo : ∀ x, x ∉ range (K 0) → oM.PreservesAt oN j x := fun x hx => by
    rw [← (hjmem x hx).2]
    refine Manifold.Orientation.PreservesAt.of_comp_right (hor _ (hjmem x hx).1)
      ((Manifold.Orientation.preservesAt_id oN _).congr_of_eventuallyEq ?_)
      ((hjs _ (hicore _ (hjmem x hx).1)).mdifferentiableAt (by simp))
      ((hi.contMDiffAt (hBc.isOpen_compl.mem_nhds (hjmem x hx).1)).mdifferentiableAt (by simp))
    exact eventually_of_mem (hBc.isOpen_compl.mem_nhds (hjmem x hx).1)
      fun z hz => (hjleft z hz).symm
  -- the exchange of the angles in the tube
  let σ : M → M := Manifold3.surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0)
  have hσ : ∀ t u θ : ℝ, σ (T 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      T 0 (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := fun t u θ => by
    refine (Manifold3.surgeryMap_apply T _ _ _ _ 0 (t, (u : ℂ) + (θ : ℂ) * Complex.I)).trans ?_
    rw [Manifold3.expCoord, Manifold3.angleChange_apply]
    simp
  have hoff : ∀ (a : ℝ) {w : ℂ}, w ≠ 0 → T 0 (a, w) ∉ range (K 0) := fun a w hw ⟨b, hb⟩ => by
    rw [← T.core 0 b] at hb
    exact hw (T.injective hb).2.1.symm
  let out : ℝ × ℂ → N := fun x => j (σ (T 0 x))
  have hexp : ∀ x : ℝ × ℂ, x.2 ≠ 0 → ∃ z, x = Manifold3.expCoord (x.1, z) := fun x hx =>
    ⟨Complex.log x.2, Prod.ext rfl (Complex.exp_log hx).symm⟩
  have hσoff : ∀ x : ℝ × ℂ, x.2 ≠ 0 → σ (T 0 x) ∉ range (K 0) := fun x hx => by
    obtain ⟨u, θ, hw⟩ := Manifold3.SurgeryData.exists_exp_eq hx
    rw [show x = (x.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) from Prod.ext rfl hw.symm, hσ]
    exact hoff _ (Complex.exp_ne_zero _)
  have hσs : ∀ x : ℝ × ℂ, x.2 ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (T 0 x) := fun x hx => by
    obtain ⟨z, hz⟩ := hexp x hx
    rw [hz]
    exact Manifold3.contMDiffAt_surgeryMap T _ _ _ _ 0 _
  have houts : ∀ x : ℝ × ℂ, x.2 ≠ 0 → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ out x := fun x hx =>
    (hjs _ (hσoff x hx)).comp x ((hσs x hx).comp x (T.contMDiff_self 0).contMDiffAt)
  have houto : ∀ x : ℝ × ℂ, x.2 ≠ 0 →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
        oN out x := fun x hx => by
    have hσo : oM.PreservesAt oM σ (T 0 x) := by
      obtain ⟨z, hz⟩ := hexp x hx
      rw [hz]
      exact Manifold3.preservesAt_surgeryMap T hT (fun _ => by norm_num) 0 _
    exact Manifold.Orientation.PreservesAt.comp (f := σ ∘ T 0) (g := j) (hjo _ (hσoff x hx))
      (Manifold.Orientation.PreservesAt.comp hσo (hT 0 x)
        ((hσs x hx).mdifferentiableAt (by simp))
        ((T.contMDiff_self 0).mdifferentiableAt (by simp)))
      ((hjs _ (hσoff x hx)).mdifferentiableAt (by simp))
      (((hσs x hx).comp x (T.contMDiff_self 0).contMDiffAt).mdifferentiableAt (by simp))
  -- on the punctured disc it is the handle
  have hkey : ∀ x : ℝ × ℂ, x.2 ≠ 0 → ‖x.2‖ ≤ 1 → g (handlePoint x) = out x := fun x hx hx1 => by
    obtain ⟨u, θ, hw⟩ := Manifold3.SurgeryData.exists_exp_eq hx
    obtain ⟨t, w⟩ := x
    subst hw
    have hu : Real.exp u ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos u, by
      simpa [Complex.norm_exp] using hx1⟩
    set θ' := Manifold.anglePoint (EuclideanSpace.single 0 θ)
    set t' := Manifold.anglePoint (EuclideanSpace.single 0 t)
    have hv : Real.exp u • (t' : EuclideanSpace ℝ (Fin 2)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hu.1.le]
      exact hu.2
    have hpt : handlePoint (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        (Real.exp u • (θ' : EuclideanSpace ℝ (Fin 2)), t') := by
      refine Prod.ext (planeIso.injective ?_) rfl
      rw [map_smul, planeIso_anglePoint, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      exact planeIso.apply_symm_apply _
    have hmem : handlePoint (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
          (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      ⟨mem_closedBall_zero_iff.2 ((LinearIsometryEquiv.norm_map _ _).trans_le hx1), mem_univ _⟩
    have hgnB : g (handlePoint (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) ∉ B := by
      rw [hgB]
      rintro ⟨q, ⟨hq, -⟩, hqe⟩
      have h := hginj ⟨by rw [mem_singleton_iff.1 hq]; exact mem_closedBall_self zero_le_one,
        mem_univ _⟩ hmem hqe
      exact hx (planeIso.symm.injective
        ((congrArg Prod.fst h).symm.trans ((mem_singleton_iff.1 hq).trans (map_zero _).symm)))
    have hiv : i (g (handlePoint (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))) =
        σ (T 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) := by
      rw [hpt, hgi θ' t' ⟨_, hv⟩ _ hu rfl, hSp, hσ]
      refine congrArg (fun w => T 0 (θ, w)) ?_
      rw [map_smul, planeIso_anglePoint, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add,
        ← Complex.exp_conj]
      simp
    show _ = j _
    rw [← hiv, hjleft _ hgnB]
  -- the new solid torus
  let h : ℝ × ℂ → N := fun x => if ‖x.2‖ < 1 then g (handlePoint x) else out x
  have hh0 : ∀ x : ℝ × ℂ, ‖x.2‖ < 1 → h x = g (handlePoint x) := fun x hx => if_pos hx
  have hhout : ∀ x : ℝ × ℂ, x.2 ≠ 0 → h x = out x := fun x hx => by
    by_cases hx1 : ‖x.2‖ < 1
    · rw [hh0 x hx1, hkey x hx hx1.le]
    · exact if_neg hx1
  have hnear : ∀ x : ℝ × ℂ, x.2 ≠ 0 → out =ᶠ[𝓝 x] h := fun x hx =>
    eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hx)
      fun z hz => (hhout z hz).symm
  have hnear0 : ∀ x : ℝ × ℂ, x.2 = 0 → (g ∘ handlePoint) =ᶠ[𝓝 x] h := fun x hx =>
    eventually_of_mem ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ‖x.2‖ < 1 by simp [hx])) fun z hz => (hh0 z hz).symm
  have hball : ∀ x : ℝ × ℂ, x.2 = 0 → handlePoint x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := fun x hx =>
    ⟨by simp [handlePoint, hx], mem_univ _⟩
  have hgat : ∀ x : ℝ × ℂ, x.2 = 0 →
      ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ g (handlePoint x) := fun x hx =>
    hgs.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds (hball x hx))
  have hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h := fun x => by
    by_cases hx : x.2 = 0
    · exact ((hgat x hx).comp x (contMDiffAt_handlePoint x).1).congr_of_eventuallyEq
        (hnear0 x hx).symm
    · exact (houts x hx).congr_of_eventuallyEq (hnear x hx).symm
  have hho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oN h := fun x => by
    by_cases hx : x.2 = 0
    swap
    · exact (houto x hx).congr_of_eventuallyEq (hnear x hx)
    refine Manifold.Orientation.preservesAt_of_mem_closure ((hhs x).of_le (by simp)) ?_ ?_
    · rw [← (hnear0 x hx).mfderiv_eq, mfderiv_comp x ((hgat x hx).mdifferentiableAt (by simp))
        ((contMDiffAt_handlePoint x).1.mdifferentiableAt (by simp))]
      exact (hgd _ (hball x hx)).comp (contMDiffAt_handlePoint x).2
    · refine closure_mono (s := univ ×ˢ ({0}ᶜ : Set ℂ))
        (fun z hz => (houto z hz.2).congr_of_eventuallyEq (hnear z hz.2)) ?_
      rw [closure_prod_eq, closure_univ, closure_compl_singleton]
      exact ⟨mem_univ _, mem_univ _⟩
  -- the complement
  have hcoff : ∀ y : K.complement, (y : M) ∉ range (K 0) := fun y ⟨t, ht⟩ =>
    (K.mem_complement _).1 y.2 0 t ht
  let e : K.complement → N := fun y => j y
  have hey : ∀ y, e y ∉ B ∧ i (e y) = (y : M) := fun y => hjmem _ (hcoff y)
  have hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e := fun y =>
    (hjs _ (hcoff y)).comp y (contMDiff_subtype_val y)
  have he : Topology.IsOpenEmbedding e := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hes.continuous
      (fun y y' hyy => Subtype.ext (by rw [← (hey y).2, ← (hey y').2, hyy])) fun U hU => ?_
    have heq : e '' U = Bᶜ ∩ i ⁻¹' (Subtype.val '' U) := by
      ext z
      refine ⟨?_, fun ⟨hz, y, hy, hyz⟩ => ⟨y, hy, ?_⟩⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hey y).1, y, hy, (hey y).2.symm⟩
      · show j (y : M) = z
        rw [hyz, hjleft z hz]
    rw [heq]
    exact hi.continuousOn.isOpen_inter_preimage hBc.isOpen_compl
      (K.complement.isOpen.isOpenMap_subtype_val _ hU)
  have herange : range e = Bᶜ := by
    refine Subset.antisymm (range_subset_iff.2 fun y => (hey y).1) fun z hz => ?_
    exact ⟨⟨i z, (K.mem_complement _).2 fun k t ht => hicore z hz
      ⟨t, by rwa [← Subsingleton.elim k 0]⟩⟩, hjleft z hz⟩
  have heo : ∃ oU : Manifold.Orientation (𝓡 3) K.complement,
      oU.Preserves oM Subtype.val ∧ oU.Preserves oN e :=
    ⟨oM.restrictOpens K.complement, oM.restrictOpens_preserves _, fun y =>
      Manifold.Orientation.PreservesAt.comp (hjo _ (hcoff y))
        (oM.restrictOpens_preserves _ y) ((hjs _ (hcoff y)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)⟩
  have hcoreB : range (fun t : ℝ => h (t, 0)) = B := by
    rw [hgB]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨handlePoint (t, 0), ⟨map_zero _, mem_univ _⟩, (hh0 _ (by simp)).symm⟩
    · rintro _ ⟨⟨z, v⟩, ⟨rfl, -⟩, rfl⟩
      obtain ⟨θ, rfl⟩ := Manifold.exists_anglePoint_eq v
      refine ⟨θ 0, (hh0 _ (by simp)).trans (congrArg g (Prod.ext (map_zero _) ?_))⟩
      exact congrArg Manifold.anglePoint (by ext k; fin_cases k; simp)
  refine ⟨⟨e, h, he, hes, heo, hhs, hho, ?_, by norm_num, fun y t u θ hy => ?_⟩,
    hcoreB, herange, hey, fun a u v hv => ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ B
    · obtain ⟨t, ht⟩ := hcoreB.superset hz
      exact Or.inr ⟨_, ht⟩
    · exact Or.inl (herange.superset hz)
  · rw [hhout _ (Complex.exp_ne_zero _)]
    show j (y : M) = j (σ (T 0 _))
    rw [hσ, hy]
    norm_num
  · obtain ⟨b, hb⟩ := Manifold.exists_anglePoint_eq u
    have hu : planeIso (u : EuclideanSpace ℝ (Fin 2)) =
        Complex.exp (((0 : ℝ) : ℂ) + ((b 0 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_zero, zero_add]
      exact FloerAnalysis.planeIso_eq_exp (by simp [← hb, Manifold.anglePoint])
        (by simp [← hb, Manifold.anglePoint])
    rw [hu]
    show h _ ∉ B ∧ i (h _) = _
    rw [hhout _ (Complex.exp_ne_zero _)]
    obtain ⟨hm, hiv⟩ := hjmem _ (hσoff (a, Complex.exp _) (Complex.exp_ne_zero _))
    refine ⟨hm, hiv.trans ?_⟩
    rw [hσ, hTS u _ (b 0) (by simp [← hb, Manifold.anglePoint])
      (by simp [← hb, Manifold.anglePoint])]
    refine congrArg (fun w => T 0 (b 0, w)) ?_
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp [Complex.exp_re, Complex.exp_im] at hre him
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, hre, him]

/-- **The filling with coefficient one over a given filling with coefficient zero.**  If a filling
`F₀` of a tube `T'` reads its punctured solid torus in the tube `T` of the framed circle, then
`F₀` followed by the inverse of the crossing is a filling of `T'` with coefficient one, whose
meridian circles are pushed off copies of the framed circle. -/
theorem exists_meridianFilling {S : Manifold.FramedSphere.Embedding oM 1 2}
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (hT : T.PreservesOrientation oM) {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ i Bᶜ) (hinj : InjOn i Bᶜ)
    (hor : ∀ y ∈ Bᶜ, oN.PreservesAt oM i y) (himage : i '' Bᶜ = S.coreᶜ)
    {K' : Knot.Link (𝓡 3) Y 1} {T' : Knot.Tube K'}
    (F₀ : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 M oM)
    (hrange : range F₀.e = (range (K 0))ᶜ)
    (hrule : ∀ (y : K'.complement) (a u b : ℝ),
      (y : Y) = T' 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      F₀.e y = T 0 (b, Complex.exp ((u : ℂ) + ((b - a : ℝ) : ℂ) * Complex.I))) :
    ∃ F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N oN,
      F₁.coreCircle = B ∧ range F₁.e = Bᶜ ∧
        (∀ y, F₁.e y ∉ B ∧ i (F₁.e y) = F₀.e y) ∧
        ∀ (a : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (a * Complex.I) →
          F₁.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2))) ∉ B ∧
            i (F₁.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2)))) =
              S.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩) := by
  obtain ⟨F, hFcore, hFrange, hFe, hFmer⟩ :=
    exists_crossedFilling hTS hT hB hi hinj hor himage
  have hKc : (K.complement : Set M) = (range (K 0))ᶜ := by
    ext x
    exact ⟨fun hx ⟨t, ht⟩ => (K.mem_complement _).1 hx 0 t ht,
      fun hx => (K.mem_complement _).2 fun k t ht => hx ⟨t, by rwa [← Subsingleton.elim k 0]⟩⟩
  have hr : range F₀.e = (K.complement : Set M) := hrange.trans hKc.symm
  set Φ := Manifold3.SurgeryData.complementHomeomorph F₀.isOpenEmbedding.isEmbedding hr with hΦ
  have hΦs : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ :=
    Manifold3.SurgeryData.contMDiff_complementHomeomorph _ hr F₀.contMDiff_e
  have hsurj : range (F.e ∘ Φ) = Bᶜ := by rw [Φ.surjective.range_comp, hFrange]
  obtain ⟨oU, hU, hUe⟩ := F₀.orientation
  obtain ⟨oU', hU', hUe'⟩ := F.orientation
  refine ⟨⟨F.e ∘ Φ, F.h, F.isOpenEmbedding.comp Φ.isOpenEmbedding,
    F.contMDiff_e.comp hΦs, ⟨oU, hU, fun y => ?_⟩, F.contMDiff_h, F.preserves_h, ?_,
    by norm_num, fun y t u θ hy => ?_⟩, hFcore, hsurj, fun y => hFe (Φ y), hFmer⟩
  · have hΦo : oU.PreservesAt oU' Φ y := by
      rw [Manifold.Orientation.eq_restrictOpens_of_preserves hU']
      obtain ⟨A, hA, hAo⟩ := hUe y
      have hd := Manifold3.SurgeryData.mfderiv_complementHomeomorph
        F₀.isOpenEmbedding.isEmbedding hr F₀.contMDiff_e y
      exact ⟨A, fun v => (hA v).trans (congrArg (fun D => D v) hd.symm), hAo⟩
    exact Manifold.Orientation.PreservesAt.comp (hUe' _) hΦo
      ((F.contMDiff_e _).mdifferentiableAt (by simp)) ((hΦs y).mdifferentiableAt (by simp))
  · rw [Φ.surjective.range_comp]
    exact F.cover
  · refine F.glue (Φ y) t u θ ?_
    show F₀.e y = _
    rw [hrule y (θ + t) u θ (by rw [hy]; norm_num)]
    norm_num

/-- **Compatible fillings.**  The surgery `Y` with coefficient one along the tube has a positive
tube with fillings of coefficients zero and one in `M` and `N` which differ by the crossing `i` on
the whole complement: the first core is the knot, the second the belt circle, and the meridian
circles of the second are pushed off copies of the framed circle. -/
theorem exists_rootedFillings {S : Manifold.FramedSphere.Embedding oM 1 2}
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (h₁ : Manifold3.IsOrientedDehnSurgery oM T (fun _ => 1) (fun _ => 1) oY)
    {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ i Bᶜ) (hinj : InjOn i Bᶜ)
    (hor : ∀ y ∈ Bᶜ, oN.PreservesAt oM i y) (himage : i '' Bᶜ = S.coreᶜ) :
    ∃ (K' : Knot.Link (𝓡 3) Y 1) (T' : Knot.Tube K'), T'.PreservesOrientation oY ∧
      ∃ (F₀ : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 M oM)
        (F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N oN),
        F₀.coreCircle = range (K 0) ∧ range F₀.e = (range (K 0))ᶜ ∧
        F₁.coreCircle = B ∧ range F₁.e = Bᶜ ∧
        (∀ y, F₁.e y ∉ B ∧ i (F₁.e y) = F₀.e y) ∧
        ∀ (a : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (a * Complex.I) →
          F₁.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2))) ∉ B ∧
            i (F₁.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2)))) =
              S.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩) := by
  obtain ⟨K', T', hT', F₀, hrange, hcore, hrule⟩ := exists_coreFilling h₁
  obtain ⟨F₁, h⟩ := exists_meridianFilling hTS h₁.2.1 hB hi hinj hor himage F₀ hrange hrule
  exact ⟨K', T', hT', F₀, F₁, hcore, hrange, h⟩

/-- The crossing back of a saddle flow maps onto the complement of the core of the low
sphere. -/
private theorem IsSaddleFlow.image_crossMap_back {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
    {M N : BordismB.ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
    {W : BordismB M N} {ι : U → W.carrier} {φ : ℝ → U → U}
    {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U} {κ : M.carrier → U}
    {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
    {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
    {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hF : IsSaddleFlow W ι φ X b p κ κ' oU C C')
    {S : Manifold.FramedSphere.Embedding M.orientation 1 2} (hlow : IsLowSphere φ κ b S) :
    crossMap φ κ' κ '' (Canon.coreCircle (highFoot φ κ' b))ᶜ = S.coreᶜ := by
  rw [IsSaddleFlow.core_eq hlow]
  refine Subset.antisymm ?_ fun y hy => ⟨_, (hF.crossMap_back hy).1, (hF.crossMap_back hy).2⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hF.crossMap_back' hz).1

/-- **The crossed filling of a saddle flow.**  The outgoing end is the filling with coefficient
zero of the tube, embedded by the crossing on the whole complement. -/
theorem IsSaddleFlow.exists_crossedFilling {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
    {M N : BordismB.ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
    {W : BordismB M N} {ι : U → W.carrier} {φ : ℝ → U → U}
    {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U} {κ : M.carrier → U}
    {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
    {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
    {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hF : IsSaddleFlow W ι φ X b p κ κ' oU C C') {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hlow : IsLowSphere φ κ b S) (hT : T.PreservesOrientation M.orientation)
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) :
    ∃ F : FloerAnalysis.Surgery.Filling M.orientation T 0 1 (-1) 0 N.carrier N.orientation,
      F.coreCircle = Canon.coreCircle (highFoot φ κ' b) ∧
      range F.e = (Canon.coreCircle (highFoot φ κ' b))ᶜ ∧
      (∀ y, F.e y = crossMap φ κ κ' y) ∧
      ∀ (a : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (a * Complex.I) →
        F.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
          crossMap φ κ κ' (S.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)) := by
  obtain ⟨F, hB, hr, he, hmer⟩ :=
    FloerTheory.NegativeDefinite.exists_crossedFilling (oN := N.orientation) hTS hT
      (hF.isBeltSphere_highFoot hlow)
      (fun z hz => (hF.crossMap_back_spec hz).1.contMDiffWithinAt)
      (fun z hz z' hz' e => by
        rw [← (hF.crossMap_back' hz).2, ← (hF.crossMap_back' hz').2, e])
      (fun z hz => (hF.crossMap_back_spec hz).2) (hF.image_crossMap_back hlow)
  refine ⟨F, hB, hr, fun y => ?_, fun a u v hv => ?_⟩
  · rw [← (he y).2]
    exact ((hF.crossMap_back' (he y).1).2).symm
  · obtain ⟨hm, hiv⟩ := hmer a u v hv
    rw [← hiv]
    exact ((hF.crossMap_back' hm).2).symm

/-- **The filling by the outgoing end of a saddle flow.**  A filling of a tube by the incoming end
that reads its punctured solid torus in the tube of the low feet gives, followed by the crossing,
the filling with coefficient one by the outgoing end. -/
theorem IsSaddleFlow.exists_meridianFilling {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
    {M N : BordismB.ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
    {W : BordismB M N} {ι : U → W.carrier} {φ : ℝ → U → U}
    {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U} {κ : M.carrier → U}
    {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
    {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
    {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hF : IsSaddleFlow W ι φ X b p κ κ' oU C C') {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hlow : IsLowSphere φ κ b S)
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (hT : T.PreservesOrientation M.orientation) {K' : Knot.Link (𝓡 3) Y 1} {T' : Knot.Tube K'}
    (F₀ : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 M.carrier M.orientation)
    (hcore : F₀.coreCircle = range (K 0)) (hrange : range F₀.e = (range (K 0))ᶜ)
    (hrule : ∀ (y : K'.complement) (a u b : ℝ),
      (y : Y) = T' 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      F₀.e y = T 0 (b, Complex.exp ((u : ℂ) + ((b - a : ℝ) : ℂ) * Complex.I))) :
    ∃ F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N.carrier N.orientation,
      F₀.coreCircle = Canon.coreCircle (lowFoot φ κ b) ∧
      F₁.coreCircle = Canon.coreCircle (highFoot φ κ' b) ∧
      (∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y)) ∧
      crossMap φ κ κ' '' (F₀.coreCircle)ᶜ = F₁.coreCircleᶜ ∧
      ∀ (a : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (a * Complex.I) →
        F₁.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
          crossMap φ κ κ' (S.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)) := by
  obtain ⟨F₁, hB, hr1, he, hmer⟩ :=
    FloerTheory.NegativeDefinite.exists_meridianFilling (oN := N.orientation) hTS hT
      (hF.isBeltSphere_highFoot hlow)
      (fun z hz => (hF.crossMap_back_spec hz).1.contMDiffWithinAt)
      (fun z hz z' hz' e => by
        rw [← (hF.crossMap_back' hz).2, ← (hF.crossMap_back' hz').2, e])
      (fun z hz => (hF.crossMap_back_spec hz).2) (hF.image_crossMap_back hlow) F₀ hrange hrule
  have hback : ∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y) := fun y => by
    rw [← (he y).2]
    exact ((hF.crossMap_back' (he y).1).2).symm
  refine ⟨F₁, ?_, hB, hback, ?_, fun a u v hv => ?_⟩
  · rw [hcore, ← IsSaddleFlow.core_eq hlow, core_eq_range_knot hTS]
  · rw [hcore, ← hrange, hB, ← hr1]
    refine (Set.range_comp _ _).symm.trans ?_
    exact congrArg range (funext fun y => (hback y).symm)
  · obtain ⟨hm, hiv⟩ := hmer a u v hv
    rw [← hiv]
    exact ((hF.crossMap_back' hm).2).symm

/-- **Compatible fillings of a saddle flow.**  The filling by the outgoing end is the crossing of
the filling by the incoming one, on the whole complement of the knot. -/
theorem IsSaddleFlow.exists_rootedFillings {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
    {M N : BordismB.ClosedOrientedManifold 3} [Nonempty M.carrier] [Nonempty N.carrier]
    {W : BordismB M N} {ι : U → W.carrier} {φ : ℝ → U → U}
    {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U} {κ : M.carrier → U}
    {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
    {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
    {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
    (hF : IsSaddleFlow W ι φ X b p κ κ' oU C C') {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hlow : IsLowSphere φ κ b S)
    (hTS : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t → S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (h₁ : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => 1) oY) :
    ∃ (K' : Knot.Link (𝓡 3) Y 1) (T' : Knot.Tube K'), T'.PreservesOrientation oY ∧
      ∃ (F₀ : FloerAnalysis.Surgery.Filling oY T' 0 1 (-1) 0 M.carrier M.orientation)
        (F₁ : FloerAnalysis.Surgery.Filling oY T' 1 1 0 1 N.carrier N.orientation),
        F₀.coreCircle = range (K 0) ∧
        F₀.coreCircle = Canon.coreCircle (lowFoot φ κ b) ∧
        F₁.coreCircle = Canon.coreCircle (highFoot φ κ' b) ∧
        (∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y)) ∧
        crossMap φ κ κ' '' (F₀.coreCircle)ᶜ = F₁.coreCircleᶜ ∧
        ∀ (a : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          planeIso (v : EuclideanSpace ℝ (Fin 2)) = Complex.exp (a * Complex.I) →
          F₁.h (a, planeIso (u : EuclideanSpace ℝ (Fin 2))) =
            crossMap φ κ κ' (S.toFun (u, ⟨v, sphere_subset_closedBall v.2⟩)) := by
  obtain ⟨K', T', hT', F₀, hrange, hcore, hrule⟩ := exists_coreFilling h₁
  obtain ⟨F₁, h⟩ := hF.exists_meridianFilling hlow hTS h₁.2.1 F₀ hcore hrange hrule
  exact ⟨K', T', hT', F₀, F₁, hcore, h⟩

end FloerTheory.NegativeDefinite

end
