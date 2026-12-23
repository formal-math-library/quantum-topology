/-
The value of a filling with a dotted sphere off the cocores.
-/
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Value
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree
import Canon.Lemmas.Lasagna.TwoHandle.Neck.DottedSphere
import Canon.Lemmas.Lasagna.TwoHandle.Neck.RenamedValue
import Canon.Lemmas.Lasagna.TwoHandle.ValueInsertion
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.RadialGraph
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# A dotted sphere off the cocores

A round dotted sphere in a chart which misses the cocores is cut off along a ball as a cap.  So
with `N - 1` dots on it the filling has the values of the filling without the sphere, and with
fewer dots the value zero.

## Main results

* `Lasagna.FoldModel.IsDottedSphere.exists_ball`: the ball around the sphere.
* `Lasagna.HandleChart.exists_filling_dottedSphere`: the filling without the sphere, and values.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {ι : Type} {Ls : ι → SphereLink}

omit [T2Space W] in
/-- A ball carries differences in the closed unit ball to differences. -/
theorem image_sdiff_of_subset_closedBall (b : Ball o) {S S' : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : S ⊆ closedBall 0 1) (hS' : S' ⊆ closedBall 0 1) :
    b.toFun '' (S \ S') = b.toFun '' S \ b.toFun '' S' :=
  Subset.antisymm (fun _ ⟨p, ⟨hp, hp'⟩, e⟩ => ⟨⟨p, hp, e⟩, fun ⟨_, hp'', e'⟩ =>
    hp' (b.injOn_closedBall (hS' hp'') (hS hp) (e'.trans e.symm) ▸ hp'')⟩)
    fun _ ⟨⟨p, hp, e⟩, hn⟩ => ⟨p, ⟨hp, fun hp' => hn ⟨p, hp', e⟩⟩, e⟩

namespace FoldModel

variable [Finite ι] {q : Space → W} {c : Space} {ρ R : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
    fun i : Option ι => i.elim roundUnknot Ls}

/-- A ball in the chart of a dotted sphere which sees it as the round sphere of radius `1 / 2`,
contains the ball on it and all of the surface in the chart, and meets no other ball. -/
theorem IsDottedSphere.exists_ball (h : IsDottedSphere q c ρ R F) :
    ∃ b : Ball o, b.image ⊆ q '' ball c R ∧
      (F.ball none).image ⊆ b.toFun '' ball 0 1 ∧
      F.surface.carrier ∩ q '' ball c R ⊆ b.toFun '' ball 0 1 ∧
      b.toFun '' {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} = q '' roundSphere c ρ := by
  -- the radius of the ball
  set s : Set Space := ball c R
  obtain ⟨R₁, hR₁, hR₁R, hPR₁⟩ : ∃ R₁, 2 * ρ < R₁ ∧ R₁ < R ∧
      (F.ball none).image ⊆ q '' ball c R₁ := by
    have hloc : ∀ z ∈ s, IsLocalDiffeomorphAt 𝓘(ℝ, Space) (𝓡∂ 4) ∞ q z := fun z hz => by
      have hbij : Bijective (mfderiv 𝓘(ℝ, Space) (𝓡∂ 4) q z) := by
        obtain ⟨D, hD, -⟩ := h.preservesAt z hz
        rw [show (mfderiv 𝓘(ℝ, Space) (𝓡∂ 4) q z : _ → _) = D from funext fun v => (hD v).symm]
        exact D.bijective
      exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy =>
          h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)) hbij
    let U : Ioo (2 * ρ) R → Set W := fun r => q '' ball c r
    have : Nonempty (Ioo (2 * ρ) R) := (nonempty_Ioo_subtype h.two_mul_lt)
    obtain ⟨r, hr⟩ := (F.ball none).isCompact_image.elim_directed_cover U
      (fun r => Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball
        fun z hz => hloc z (ball_subset_ball r.2.2.le hz))
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := h.image_subset hy
        obtain ⟨r, hr, hr'⟩ := exists_between (max_lt h.two_mul_lt (mem_ball.1 hx))
        exact mem_iUnion.2 ⟨⟨r, (le_max_left _ _).trans_lt hr, hr'⟩,
          mem_image_of_mem q (mem_ball.2 ((le_max_right _ _).trans_lt hr))⟩)
      (Monotone.directed_le fun r r' hrr => image_mono (ball_subset_ball hrr))
    exact ⟨r, r.2.1, r.2.2, hr⟩
  have hρ := h.pos
  have hR₁0 : 0 < R₁ := by linarith
  -- a radial move carrying the radius `1 / 2` to `ρ / R₁`
  obtain ⟨Θ, hΘ, hΘs, hΘ1, -⟩ := Manifold.exists_supportedFamily_radialGraph (E := Space)
    (ρ := ρ / R₁) (R := 1) (div_pos hρ hR₁0) (by rw [div_lt_one hR₁0]; linarith)
    (τ := fun _ => (1 / 2 : ℝ)) (fun _ _ => contDiffAt_const) (fun _ _ _ => rfl)
    (fun _ _ => ⟨by rw [div_lt_iff₀ hR₁0]; linarith, by norm_num⟩)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let f : Space → W := fun z => q (c + R₁ • Θ' 1 z)
  let a : Space → Space := fun z => c + R₁ • Θ' 1 z
  have ha : ContDiff ℝ ∞ a := contDiff_const.add ((hΘ'.contDiff 1).const_smul R₁)
  have hainj : Injective a := fun z z' e =>
    (hΘ'.bijective 1).1 (smul_right_injective Space hR₁0.ne' (add_left_cancel e))
  let V : Set Space := a ⁻¹' s
  have hV : IsOpen V := isOpen_ball.preimage ha.continuous
  have ha1 : ∀ z, ‖z‖ < 1 → ‖a z - c‖ < R₁ := fun z hz => by
    have := mem_ball_zero_iff.1 ((hΘ'.mem_iff 1 z).2 (mem_ball_zero_iff.2 hz))
    simp only [a, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR₁0.le]
    nlinarith
  have ha1' : ∀ z, 1 ≤ ‖z‖ → a z = c + R₁ • z := fun z hz => by
    simp only [a, hΘ'.eq_of_notMem 1 fun hz' => (not_lt.2 hz) (mem_ball_zero_iff.1 hz')]
  have hcl : closedBall (0 : Space) 1 ⊆ V := fun z hz => by
    show a z ∈ ball c R
    rw [mem_ball, dist_eq_norm]
    rcases lt_or_ge ‖z‖ 1 with h1 | h1
    · exact (ha1 z h1).trans hR₁R
    · rw [ha1' z h1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR₁0.le]
      have := mem_closedBall_zero_iff.1 hz
      nlinarith
  have hpres : ∀ z ∈ V, (Manifold.Orientation.euclidean 4).PreservesAt o f z := fun z hz => by
    have hdet : 0 < (fderiv ℝ a z).det := by
      have e : fderiv ℝ a z = R₁ • fderiv ℝ (Θ' 1) z := by
        simp only [a]
        rw [fderiv_const_add, fderiv_fun_const_smul ((hΘ'.contDiff 1).differentiable (by simp) z)]
      rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      exact mul_pos (pow_pos hR₁0 _) (hΘ'.det_fderiv_pos 1 z)
    exact Manifold.Orientation.PreservesAt.comp (g := q) (f := a) (h.preservesAt _ hz)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet)
      ((h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
      ((ha.differentiable (by simp) z).mdifferentiableAt)
  let b : Ball o :=
    { toFun := f
      exists_open' := ⟨V, hV, hcl,
        h.contMDiffOn.comp ha.contMDiff.contMDiffOn fun z hz => hz,
        fun z hz z' hz' e => hainj (h.injOn hz hz' e), hpres, fun z hz => h.isInteriorPoint _ hz⟩ }
  have hopen : b.toFun '' ball 0 1 = q '' ball c R₁ := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) ?_
    · exact mem_image_of_mem q (mem_ball_iff_norm.2 (ha1 z (mem_ball_zero_iff.1 hz)))
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Θ 1 (R₁⁻¹ • (x - c)), (hΘ.mem_iff 1 _).2 ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR₁0.le,
          inv_mul_lt_iff₀ hR₁0, mul_one]
        exact mem_ball_iff_norm.1 hx
      · show q (c + R₁ • Θ' 1 (Θ 1 (R₁⁻¹ • (x - c)))) = q x
        rw [(hinv 1 _).1, smul_inv_smul₀ hR₁0.ne', add_sub_cancel]
  refine ⟨b, image_subset_iff.2 fun z hz => mem_image_of_mem q (hcl hz), ?_, ?_, ?_⟩
  · rw [hopen]
    exact hPR₁
  · rw [hopen, h.carrier_inter]
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    refine mem_image_of_mem q (mem_ball_iff_norm.2 ?_)
    rw [hx.1]
    linarith
  · -- the sphere of radius `1 / 2`
    have hΘρ : ∀ y : Space, ‖y‖ = ρ / R₁ → Θ 1 y = ((1 / 2) / (ρ / R₁)) • y := fun y hy =>
      hΘ1 y hy
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hz3⟩, rfl⟩
      set y := ((ρ / R₁) / (1 / 2)) • z with hy
      have hyn : ‖y‖ = ρ / R₁ := by
        rw [hy, norm_smul, hz, Real.norm_of_nonneg (by positivity)]
        field_simp
      have hΘy : Θ 1 y = z := by
        rw [hΘρ y hyn, hy, smul_smul]
        convert one_smul ℝ z using 2
        field_simp
      refine mem_image_of_mem q (show a z ∈ roundSphere c ρ from ⟨?_, ?_⟩)
      · simp only [a, ← hΘy, (hinv 1 y).1, add_sub_cancel_left, norm_smul, hyn,
          Real.norm_of_nonneg hR₁0.le]
        field_simp
      · simp only [a, ← hΘy, (hinv 1 y).1]
        simp [hy, hz3]
    · rintro _ ⟨x, ⟨hx, hx3⟩, rfl⟩
      have hyn : ‖R₁⁻¹ • (x - c)‖ = ρ / R₁ := by
        rw [norm_smul, hx, norm_inv, Real.norm_of_nonneg hR₁0.le]
        field_simp
      refine ⟨Θ 1 (R₁⁻¹ • (x - c)), ⟨?_, ?_⟩, ?_⟩
      · rw [hΘρ _ hyn, norm_smul, hyn, Real.norm_of_nonneg (by positivity)]
        field_simp
      · rw [hΘρ _ hyn]
        simp [hx3]
      · show q (c + R₁ • Θ' 1 (Θ 1 (R₁⁻¹ • (x - c)))) = q x
        rw [(hinv 1 _).1, smul_inv_smul₀ hR₁0.ne', add_sub_cancel]

end FoldModel

variable {R' : Type w} [CommRing R'] {N : ℕ} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T} {A : Theory.{v} R' N}

/-- A filling with a further ball off its surface and its balls, whose link is empty. -/
def Filling.addBall [Finite ι] (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (b : Ball o)
    (hs : Disjoint F.surface.carrier b.image) (hd : ∀ i, Disjoint (F.ball i).image b.image) :
    Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      fun i : Option ι => i.elim emptySphereLink Ls where
  ball i := i.elim b F.ball
  surface := F.surface
  disjoint' i j hij := match i, j with
    | none, none => (hij rfl).elim
    | none, some j => (hd j).symm
    | some i, none => hd i
    | some i, some j => F.disjoint' fun h => hij (congrArg some h)
  inter_image' i := match i with
    | none => by simpa [OrientedFramedLink.carrier_empty] using hs.inter_eq
    | some i => F.inter_image' i
  crosses' i := match i with
    | none => ⟨by
        show F.surface.carrier ∩ range b.sphereMap = b.sphereMap '' emptySphereLink.carrier
        rw [OrientedFramedLink.carrier_empty, image_empty]
        exact (hs.mono_right (range_subset_iff.2 fun p =>
          mem_image_of_mem b.toFun (sphere_subset_closedBall p.2))).inter_eq,
        fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
    | some i => F.crosses' i
  inter_boundary' := F.inter_boundary'
  crosses_boundary' := F.crosses_boundary'
  framing_boundary' := F.framing_boundary'
  boundary_eq' := by
    rw [F.boundary_eq', iUnion_option]
    simp [OrientedFramedLink.carrier_empty]

namespace HandleChart

variable [Fintype ι] [LinearOrder ι] {q : FoldModel.Space → W} {c : FoldModel.Space} {ρ R : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
    fun i : Option ι => i.elim roundUnknot Ls}

/-- **A dotted sphere off the cocores.**  The filling without the sphere is a filling; when it
has the value `x`, the filling with `N - 1` dots on the sphere has the value `x` and with fewer
dots the value `0`, provided values are unique. -/
theorem exists_filling_dottedSphere (hm : IsHandleMaps o T g η) (hA : A.IsNeckCutting)
    (h : FoldModel.IsDottedSphere q c ρ R F)
    (hoff : ∀ (i : Fin m) (z : ℂ), ‖z‖ < 1 → H i (0, z) ∉ q '' ball c R)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (huniq : ∀ (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) d
      (v : ∀ j, A.space (Ls j) (d j)) x x',
      H.HasValue A F' d v x → H.HasValue A F' d v x' → x = x') :
    ∃ F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls,
      (∀ j, F₀.ball j = F.ball (some j)) ∧
      F₀.surface.carrier = F.surface.carrier \ q '' ball c R ∧
      F₀.surface.frames = {p | p ∈ F.surface.frames ∧ p.1.proj ∉ q '' ball c R} ∧
      F₀.surface.normal = {u | u ∈ F.surface.normal ∧ u.proj ∉ q '' ball c R} ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) x, H.HasValue A F₀ d v x →
        letI := optionOrder ι
        (∀ e : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot e →
          H.HasValue A F (fun i : Option ι => i.elim (0, (N : ℤ) - 1) d) (insertLabel v e) x) ∧
        ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), p.2 < (N : ℤ) - 1 →
          H.HasValue A F (fun i : Option ι => i.elim p d) (insertLabel v y) 0 := by
  classical
  obtain ⟨b, hb, hb0, hbS, hb2⟩ := h.exists_ball
  set B := b.toFun '' ball 0 1 with hB
  have hBb : B ⊆ b.image := image_mono ball_subset_closedBall
  have hBq : B ⊆ q '' ball c R := hBb.trans hb
  have hsB : ∀ x ∈ F.surface.carrier, x ∈ B ↔ x ∈ q '' ball c R := fun x hx =>
    ⟨fun h => hBq h, fun h => hbS ⟨hx, h⟩⟩
  have hsb : ∀ x ∈ F.surface.carrier, x ∈ b.image → x ∈ B := fun x hx hxb => hbS ⟨hx, hb hxb⟩
  have hbj : ∀ j, Disjoint (F.ball (some j)).image b.image := fun j => disjoint_left.2 fun x hx hxb => by
    obtain ⟨z, hz, rfl⟩ := hb hxb
    exact h.notMem_image z hz j hx
  have hrange : ∀ i, range (F.ball i).sphereMap ⊆ (F.ball i).image := fun i =>
    range_subset_iff.2 fun p => mem_image_of_mem _ (sphere_subset_closedBall p.2)
  have hjB : ∀ j, (F.ball (some j)).image ⊆ Bᶜ := fun j x hx hxB =>
    disjoint_left.1 (hbj j) hx (hBb hxB)
  -- the surface outside the ball
  have hlie : ∀ x ∈ F.surface.carrier, x ∉ B → F.surface.LiesInAt Bᶜ x := fun x hx hxB =>
    ⟨_, b.isCompact_image.isClosed.isOpen_compl.mem_nhds fun hxb => hxB (hsb x hx hxb),
      fun y hy hyB => hy.2 (hBb hyB)⟩
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := F.surface.exists_cut b.isOpen_image_ball.isClosed_compl
    fun x hx => Or.inl (hlie x hx.1 hx.2)
  let F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls :=
    { ball := fun j => F.ball (some j)
      surface := S
      disjoint' := fun i j hij => F.disjoint' fun h => hij (Option.some_injective _ h)
      inter_image' := fun j => by
        rw [hSc, inter_assoc, inter_eq_self_of_subset_right (hjB j)]
        exact F.inter_image' (some j)
      crosses' := fun j => ⟨by
          rw [hSc, inter_assoc, inter_eq_self_of_subset_right ((hrange _).trans (hjB j))]
          exact (F.crosses' (some j)).1, fun u hu => by
          obtain ⟨a, ha, hf⟩ := (F.crosses' (some j)).2.1 u hu
          exact ⟨a, ha, hSf ▸ ⟨hf, hjB j (hrange _ (mem_range_self u.proj))⟩⟩, by
          rintro _ ⟨u, hu, rfl⟩
          exact hSn ▸ ⟨(F.crosses' (some j)).2.2 (mem_image_of_mem _ hu),
            hjB j (hrange _ (mem_range_self u.proj))⟩⟩
      inter_boundary' := by
        rw [hSc, inter_right_comm, F.inter_boundary', OrientedFramedLink.carrier_empty, empty_inter]
      crosses_boundary' := fun u hu => hu.elim
      framing_boundary' := fun u hu => hu.elim
      boundary_eq' := by
        rw [hSb, F.boundary_eq', iUnion_option, OrientedFramedLink.carrier_empty]
        simp only [empty_union]
        ext x
        constructor
        · rintro (⟨hx | hx, hxB⟩ | ⟨hx, hl⟩)
          · obtain ⟨p, hp, rfl⟩ := hx
            exact absurd (hb0 (hrange none (mem_range_self p))) hxB
          · exact hx
          · exact absurd (hlie x hx.1 hx.2) hl
        · intro hx
          obtain ⟨j, hj⟩ := mem_iUnion.1 hx
          exact Or.inl ⟨Or.inr hx, hjB j (hrange _ (image_subset_range _ _ hj))⟩ }
  refine ⟨F₀, fun _ => rfl, ?_, ?_, ?_, fun d v x hx => ?_⟩
  · show S.carrier = _
    rw [hSc]
    exact Set.ext fun y => ⟨fun hy => ⟨hy.1, fun h => hy.2 ((hsB y hy.1).2 h)⟩,
      fun hy => ⟨hy.1, fun h => hy.2 ((hsB y hy.1).1 h)⟩⟩
  · show S.frames = _
    rw [hSf]
    exact Set.ext fun p => and_congr_right fun hp =>
      not_congr (hsB _ (F.surface.proj_mem_carrier_of_mem_frames hp).1)
  · show S.normal = _
    rw [hSn]
    exact Set.ext fun u => and_congr_right fun hu =>
      not_congr (hsB _ (F.surface.proj_mem_carrier_of_mem_normal hu))
  -- the cap
  obtain ⟨E, hEb, hEc, hEf, hEn⟩ : ∃ E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (F.ball none).toFun p = b.toFun ((E.ball ()).toFun p)) ∧
      b.toFun '' E.surface.carrier = F.surface.carrier ∩ b.image ∧
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) ''
          E.surface.frames = {p | p ∈ F.surface.frames ∧ p.1.proj ∈ b.image} ∧
      tangentMap (𝓡 4) (𝓡∂ 4) b.toFun '' E.surface.normal =
        {u | u ∈ F.surface.normal ∧ u.proj ∈ b.image} := by
    obtain ⟨E, hEb, hE⟩ := F.exists_diagram_of_crosses_subfamily
      ⟨fun _ : Unit => (none : Option ι), fun _ _ _ => rfl⟩ b emptySphereLink
      (fun y hy => by simp [OrientedFramedLink.carrier_empty] at hy) (fun _ => hb0)
      (fun i hi => match i with
        | none => absurd ⟨(), rfl⟩ hi
        | some j => hbj j)
      ⟨by
        rw [OrientedFramedLink.carrier_empty, image_empty]
        exact eq_empty_iff_forall_notMem.2 fun y ⟨hy, p, hp⟩ => by
          subst hp
          exact b.sphereMap_notMem_image_ball p
            (hsb _ hy (mem_image_of_mem _ (sphere_subset_closedBall p.2))),
        fun u hu => hu.elim, by simp [OrientedFramedLink.empty]⟩
    exact ⟨E, hEb (), hE⟩
  have hsphere : {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0} ⊆ closedBall 0 1 :=
    fun z hz => by rw [mem_closedBall_zero_iff, hz.1]; norm_num
  have hbimg : ∀ S' ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      b.toFun '' ((E.ball ()).toFun '' S') = (F.ball none).toFun '' S' := fun S' hS' => by
    rw [image_image]
    exact image_congr fun p hp => (hEb p (hS' hp)).symm
  have hin : ∀ S' ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (E.ball ()).toFun '' S' ⊆ closedBall 0 1 := fun S' hS' =>
    (image_mono hS').trans ((E.image_subset' ()).trans ball_subset_closedBall)
  have hcap : Diagram.IsCap E := by
    refine ⟨(b.injOn_closedBall.image_eq_image_iff (inter_subset_left.trans (hin _ subset_rfl))
      (hin _ fun z hz => mem_closedBall_zero_iff.2 hz.1)).1 ?_, (b.injOn_closedBall.image_eq_image_iff E.carrier_subset'
      (sdiff_subset.trans hsphere)).1 ?_⟩
    · rw [b.injOn_closedBall.image_inter (hin _ subset_rfl) hsphere, hb2, hbimg _ subset_rfl,
        hbimg flatDisc fun z hz => mem_closedBall_zero_iff.2 hz.1]
      exact h.image_inter
    · rw [hEc, image_sdiff_of_subset_closedBall b hsphere (hin _ ball_subset_closedBall),
        hb2, hbimg _ ball_subset_closedBall, ← h.carrier_inter]
      exact Set.ext fun y => ⟨fun hy => ⟨hy.1, hb hy.2⟩, fun hy => ⟨hy.1, hBb (hbS hy)⟩⟩
  -- the filling with the ball
  let F₂ := F₀.addBall b (disjoint_left.2 fun y hy hyb => by
      have hy' : y ∈ F.surface.carrier ∩ Bᶜ := hSc ▸ hy
      exact hy'.2 (hsb y hy'.1 hyb)) hbj
  let _ := optionOrder ι
  let _ := sumOrder Unit ι
  let _ := sumOrder Empty ι
  have hF₂ : H.IsTransverse (fun i => (F₂.ball i).image) F₂.surface.frames := by
    refine ⟨fun i => match i with
      | none => disjoint_left.2 fun y hy hyc => ?_
      | some j => hF.1 (some j), fun p hp => hF.2 p (hSf.subset hp).1⟩
    obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hyc
    exact hoff l z (mem_ball_zero_iff.1 hz) (hb hy)
  obtain ⟨x₂, hx₂⟩ := H.exists_hasValue hm F₂ hF₂ A
    (fun i : Option ι => i.elim (0, 0) d) (insertLabel v (0 : A.space emptySphereLink (0, 0)))
  obtain ⟨Φ, hΦ⟩ := hx₂.exists_linear d v
  -- inserting the empty diagram
  let F₁ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      (Sum.elim (fun e : Empty => (e.elim : SphereLink)) Ls) :=
    { ball := fun i => i.elim (fun e => e.elim) F₀.ball
      surface := F₀.surface
      disjoint' := fun i j hij => match i, j with
        | .inr i, .inr j => F₀.disjoint' fun h => hij (congrArg Sum.inr h)
      inter_image' := fun i => match i with
        | .inr i => F₀.inter_image' i
      crosses' := fun i => match i with
        | .inr i => F₀.crosses' i
      inter_boundary' := F₀.inter_boundary'
      crosses_boundary' := F₀.crosses_boundary'
      framing_boundary' := F₀.framing_boundary'
      boundary_eq' := by
        rw [F₀.boundary_eq', iUnion_sum]
        simp }
  let Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink :=
    { ball := fun e => e.elim
      surface := Surface.empty
      disjoint' := fun e => e.elim
      inter_image' := fun e => e.elim
      crosses' := fun e => e.elim
      image_subset' := fun e => e.elim
      carrier_subset' := empty_subset _
      crosses_standard' := ⟨by simp [Surface.empty], fun u hu => hu.elim,
        by simp [OrientedFramedLink.empty]⟩
      boundary_eq' := by simp [Surface.empty] }
  have hins₀ : IsInsertion Z F₂.ball F₂.surface F₁.ball F₁.surface := by
    refine ⟨fun e => e.elim, fun _ _ _ => rfl, ?_, ?_, ?_⟩ <;>
      simp [F₁, F₂, Z, Filling.addBall, Surface.empty]
  let e₀ : ι ≃ Empty ⊕ ι := (Equiv.emptySum Empty ι).symm
  have hval₀ : Φ (DirectSum.of (fun p => A.space emptySphereLink p)
      (Z.surface.degree N fun e : Empty => e.elim)
      (A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim)) = x := by
    refine huniq F₀ d v _ _ (HasValue.of_renamed e₀ (fun i j hij => ?_) (fun _ => rfl)
      (fun _ _ _ => rfl) rfl (fun _ => rfl) (fun _ => HEq.rfl)
      (HasValue.of_isInsertion hm Z hins₀ (d₁ := fun e : Empty => e.elim) (d₂ := d)
        (v₁ := fun e => e.elim) (v₂ := v) (hΦ _ _))) hx
    exact Sum.Lex.inr hij
  -- inserting the cap
  let F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      (Sum.elim (fun _ : Unit => roundUnknot) Ls) :=
    { ball := fun i => i.elim (fun _ => F.ball none) fun j => F.ball (some j)
      surface := F.surface
      disjoint' := fun i j hij => match i, j with
        | .inl _, .inl _ => (hij rfl).elim
        | .inl _, .inr _ => F.disjoint' (Option.some_ne_none _).symm
        | .inr _, .inl _ => F.disjoint' (Option.some_ne_none _)
        | .inr i, .inr j => F.disjoint' fun h => hij (congrArg Sum.inr (Option.some_injective _ h))
      inter_image' := fun i => match i with
        | .inl _ => F.inter_image' none
        | .inr i => F.inter_image' (some i)
      crosses' := fun i => match i with
        | .inl _ => F.crosses' none
        | .inr i => F.crosses' (some i)
      inter_boundary' := F.inter_boundary'
      crosses_boundary' := F.crosses_boundary'
      framing_boundary' := F.framing_boundary'
      boundary_eq' := by
        rw [F.boundary_eq', iUnion_option, iUnion_sum]
        exact congrArg _ (congrArg (· ∪ _) (iUnion_const _).symm) }
  have hunion : ∀ {α : Type} (f : α → W) (X : Set α), (∀ a ∈ X, f a ∈ F.surface.carrier) →
      {a | a ∈ X ∧ f a ∈ Bᶜ} ∪ {a | a ∈ X ∧ f a ∈ b.image} = X := fun f X hX =>
    Subset.antisymm (union_subset (fun a ha => ha.1) fun a ha => ha.1) fun a ha =>
      (em (f a ∈ B)).elim (fun hy => Or.inr ⟨ha, hBb hy⟩) fun hy => Or.inl ⟨ha, hy⟩
  have hins : IsInsertion E F₂.ball F₂.surface F'.ball F'.surface := by
    refine ⟨fun _ p hp => hEb p hp, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · show F.surface.carrier = S.carrier ∪ b.toFun '' E.surface.carrier
      rw [hSc, hEc]
      exact (hunion id F.surface.carrier fun _ h => h).symm
    · show F.surface.frames = S.frames ∪ _ '' E.surface.frames
      rw [hSf]
      erw [hEf]
      exact (hunion (fun p => p.1.proj) F.surface.frames
        fun p hp => (F.surface.proj_mem_carrier_of_mem_frames hp).1).symm
    · show F.surface.normal = S.normal ∪ _ '' E.surface.normal
      rw [hSn]
      erw [hEn]
      exact (hunion (fun u => u.proj) F.surface.normal
        fun u hu => F.surface.proj_mem_carrier_of_mem_normal hu).symm
  let e₁ : Option ι ≃ Unit ⊕ ι :=
    (Equiv.optionEquivSumPUnit.{0} ι).trans (Equiv.sumComm _ _)
  have hval : ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p),
      H.HasValue A F (fun i : Option ι => i.elim p d) (insertLabel v y)
        (Φ (DirectSum.of (fun p => A.space emptySphereLink p) (E.surface.degree N fun _ => p)
          (A.evaluate E (fun _ => p) fun _ => y))) := fun p y =>
    HasValue.of_renamed e₁ (fun i j hij => by
      cases i <;> cases j
      · exact absurd hij (lt_irrefl _)
      · exact Sum.Lex.sep _ _
      · exact absurd hij (WithBot.not_lt_bot _)
      · exact Sum.Lex.inr (WithBot.coe_lt_coe.1 hij)) (fun i => by cases i <;> rfl) (fun i _ _ => by cases i <;> rfl) rfl
      (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)
      (HasValue.of_isInsertion hm E hins (d₁ := fun _ => p) (d₂ := d) (v₁ := fun _ => y)
        (v₂ := v) (hΦ _ _))
  refine ⟨fun e he => ?_, fun p y hp => ?_⟩
  · have := hval _ e
    rwa [he E hcap Z rfl, hval₀] at this
  · have := hval p y
    rwa [hA.evaluate_cap_eq_zero hcap hp, map_zero, map_zero] at this

end HandleChart

end Lasagna

end
