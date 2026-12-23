/-
Fillings with the points of flat cores have the class of the filling by these cores.
-/
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.Lasagna.CoreFilling.NormalField
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Manifold.GraphShear
import Canon.Lemmas.Manifold.SupportedFamilyUnion

/-!
# The framing of the cores

If the surface of a filling has the points of the flat discs of a handle chart and its ball is
that of the filling by these discs, its framing is turned to that of the discs by an isotopy
supported in disjoint tubes about them which fixes the discs and the sphere of the ball.  The
isotopy keeps the ball as a set, so the two fillings have the same class.

## Main results

* `Lasagna.Ball.image_image_eq_of_fixed`: a homeomorphism fixing the sphere and the centre of a
  ball keeps the ball.
* `Lasagna.Filling.mk_eq_of_isotopy_spheres`: isotopies need only match the spheres.
* `Lasagna.HandleChart.IsCores.mk_eq_of_carrier`
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}

/-- A homeomorphism that fixes the sphere and the centre of a ball keeps the ball. -/
theorem Ball.image_image_eq_of_fixed (b : Ball o) (φ : W ≃ₜ W)
    (hs : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, φ (b.toFun p) = b.toFun p)
    (h0 : φ (b.toFun 0) = b.toFun 0) : φ '' b.image = b.image := by
  obtain ⟨U, -, hcU, hsm, -⟩ := b.exists_open'
  have hc : ContinuousOn b.toFun (closedBall 0 1) := hsm.continuousOn.mono hcU
  have himg : b.image = b.toFun '' ball 0 1 ∪ b.toFun '' sphere 0 1 := by
    rw [← image_union, ball_union_sphere]
    rfl
  have hcl : IsClosed b.image :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
  have key : ∀ f : W ≃ₜ W, (∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f (b.toFun p) = b.toFun p) → f (b.toFun 0) = b.toFun 0 →
      f '' (b.toFun '' ball 0 1) ⊆ b.toFun '' ball 0 1 := by
    intro f hfs hf0
    have h0m : b.toFun 0 ∈ b.toFun '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      mem_image_of_mem _ (mem_ball_self one_pos)
    refine IsPreconnected.subset_left_of_subset_union b.isOpen_image_ball hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
      ⟨_, ⟨_, h0m, hf0⟩, h0m⟩ (((convex_ball _ _).isPreconnected.image _
        (hc.mono ball_subset_closedBall)).image f f.continuous.continuousOn)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    by_cases hmem : f (b.toFun p) ∈ b.image
    · rw [himg] at hmem
      rcases hmem with h | ⟨q, hq, e⟩
      · exact Or.inl h
      · rw [← hfs q hq] at e
        have := b.injOn_closedBall (sphere_subset_closedBall hq) (ball_subset_closedBall hp)
          (f.injective e)
        subst this
        rw [mem_sphere_zero_iff_norm] at hq
        rw [mem_ball_zero_iff, hq] at hp
        exact absurd hp (lt_irrefl _)
    · exact Or.inr hmem
  rw [himg, image_union]
  congr 1
  · refine (key φ hs h0).antisymm fun x hx => ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
    exact key φ.symm (fun p hp => φ.injective ((φ.apply_symm_apply _).trans (hs p hp).symm))
      (φ.injective ((φ.apply_symm_apply _).trans h0.symm)) ⟨x, hx, rfl⟩
  · rw [image_image]
    exact image_congr hs

/-- Fillings carried to one another by an isotopy, the balls as sets and their spheres point by
point, have the same class. -/
theorem Filling.mk_eq_of_isotopy_spheres {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
    {n : ℕ} {Ls : Fin n → SphereLink}
    {F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (h0 : ∀ x, ψ 0 x = x) (hb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x)
    (himg : ∀ i, ψ 1 '' (F.ball i).image = (F'.ball i).image)
    (hsph : ∀ i p, ψ 1 ((F.ball i).sphereMap p) = (F'.ball i).sphereMap p)
    (hc : ψ 1 '' F.surface.carrier = F'.surface.carrier)
    (hf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
      F.surface.frames = F'.surface.frames)
    (hn : tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' F.surface.normal = F'.surface.normal)
    (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (Ls i) (d i)) :
    (SkeinModule.mk ⟨n, Ls, F, d, v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨n, Ls, F', d, v⟩ := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr ?_)))
  have hid : ∀ i, (Ls i).IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (Ls i) := fun i => by
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  exact ⟨⟨n, Ls, F, d, v⟩, ⟨n, Ls, F', d, v⟩, ψ, Equiv.refl _,
    fun _ => Diffeomorph.refl _ _ ∞, hψ, h0, hb,
    ⟨hc, hf, hn, himg, fun i p => hsph i p,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, hid⟩,
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm, by simp [koszulSign_refl]⟩

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {r : ℝ}

/-- **The framing moved.**  A filling with the ball and the points of a filling by flat cores has
its class. -/
theorem IsCores.mk_eq_of_carrier (h : IsHandleMaps o T g η)
    {C F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C)
    (hF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    (hS : F.surface.carrier = H.coreCarrier k r) {R : Type w} [CommRing R] {N : ℕ}
    {A : Theory.{v} R N} (d : Fin 1 → ℤ × ℤ) (v : ∀ i, A.space (cable T k) (d i)) :
    (SkeinModule.mk ⟨1, fun _ => cable T k, F, d, v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨1, fun _ => cable T k, C, d, v⟩ := by
  classical
  have hr := hC.1
  have hr2 : r < 2 := by linarith [hr.2]
  have hρ : (0 : ℝ) < 2 - r := by linarith
  have hρ2 : 2 - r < 2 := by linarith [hr.1]
  obtain ⟨n, hn, hn0, hnb, hFn⟩ := hC.exists_normal_field hF hS
  have hfr := hC.frames_eq hF hS
  obtain ⟨δ, hδ⟩ := Strand.exists_separation k
  -- the tubes and the families of the strands
  choose R' ν ν' ℓ K hR' hR'2 hν hν' hℓ hK hKV hDK hrot hoff hcirc hdisc using fun a : Strand k =>
    exists_framingPath hρ hρ2 (hn a) (hn0 a) (hnb a)
  let O : Strand k → Set (ℂ × ℂ) := fun a => ball 0 (R' a) ×ˢ ball a.point δ
  have hOdom : ∀ a, O a ⊆ handleDomain := fun a q hq => by
    refine mem_handleDomain ((mem_ball_zero_iff.1 hq.1).trans_le (hR'2 a)) ?_
    have := norm_le_norm_add_norm_sub' q.2 a.point
    have := mem_ball_iff_norm.1 hq.2
    linarith [hδ.2.1 a]
  have hZ : ∀ a, ∀ w ∈ sphere (0 : ℂ) (2 - r) ∩ ball 0 (R' a),
      a.point = a.point ∧ ν' a w = ν a w ∧ ℓ a w = 0 := fun a w hw => ⟨rfl, hcirc a w hw.1⟩
  choose Θ τ K' hK' hK'V hΘ hΘZ hτ hτ0 hτ1 hΘp using fun a : Strand k =>
    Manifold.exists_supportedFamily_graphShear_path_fixing (isOpen_ball (x := (0 : ℂ)) (ε := R' a))
      (z := fun _ => a.point) (z' := fun _ => a.point) contDiffOn_const contDiffOn_const
      (hν a) (hν' a) (hℓ a)
      (fun w hw => by simpa [Manifold.graphNormalPart] using (hrot a w hw).1)
      (fun w hw => by simpa [Manifold.graphNormalPart] using (hrot a w hw).2)
      (hK a) (hKV a) (fun w hw => ⟨rfl, hoff a w hw⟩) (O := O a)
      (isOpen_ball.prod isOpen_ball)
      (fun w hw s _ => ⟨hKV a hw, by simpa using hδ.1⟩) isClosed_sphere (hZ a)
  have hΘO : ∀ a, Manifold.IsSupportedFamily (O a) (Θ a) := fun a => (hΘ a).mono inter_subset_left
  -- one family in each handle
  choose Ψ hΨ hΨe using fun i : Fin m =>
    Manifold.exists_supportedFamily_iUnion (α := {a : Strand k // a.1 = i})
      (O := fun a => O a.1) (fun a b hab => disjoint_left.2 fun q ha hb => by
        have h1 := mem_ball_iff_norm.1 ha.2
        have h2 := mem_ball_iff_norm.1 hb.2
        have h3 := hδ.2.2 a.1 b.1 (a.2.trans b.2.symm) fun e => hab (Subtype.ext e)
        have h4 := norm_sub_le_norm_sub_add_norm_sub a.1.point q.2 b.1.point
        rw [norm_sub_rev a.1.point q.2] at h4
        linarith) (Θ := fun a => Θ a.1) fun a => hΘO a.1
  obtain ⟨ψ, hψ, hψ0, hψb, hψout, -, hψH, hψT⟩ := H.exists_isotopy_charts
    (O := fun i => ⋃ a : {a : Strand k // a.1 = i}, O a.1)
    (fun i => iUnion_subset fun a => hOdom a.1) hΨ
  have hin : ∀ (a : Strand k), ∀ w : ℂ, ‖w‖ ≤ 2 - r → (w, a.point) ∈ O a := fun a w hw =>
    ⟨mem_ball_zero_iff.2 (hw.trans_lt (hR' a)), mem_ball_self hδ.1⟩
  have hfix : ∀ (a : Strand k), ∀ w ∈ ball (0 : ℂ) (R' a), ∀ u, Θ a u (w, a.point) = (w, a.point) :=
    fun a w hw u => by simpa using ((hΘp a) w hw).1 u
  have hΨΘ : ∀ a u, ∀ q ∈ O a, Ψ a.1 u q = Θ a u q := fun a u q hq =>
    hΨe a.1 ⟨a, rfl⟩ u q hq
  have hpt : ∀ (a : Strand k), ∀ w : ℂ, ‖w‖ ≤ 2 - r →
      ψ 1 (H a.1 (w, a.point)) = H a.1 (w, a.point) := fun a w hw => by
      rw [hψH 1 a.1 _ (hOdom a (hin a w hw)), hΨΘ a 1 _ (hin a w hw),
        hfix a w (hin a w hw).1]
  have hdT : ∀ (a : Strand k), ∀ w : ℂ, ‖w‖ ≤ 2 - r → ∀ x,
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) (H.push a.1 (w, a.point) x) =
        H.push a.1 (w, a.point) (fderiv ℝ (Θ a 1) (w, a.point) x) := fun a w hw x => by
    have he : Ψ a.1 1 =ᶠ[𝓝 ((w, a.point) : ℂ × ℂ)] Θ a 1 :=
      eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds (hin a w hw)) (hΨΘ a 1)
    rw [hψT 1 a.1 _ (hOdom a (hin a w hw)), he.fderiv_eq, hΨΘ a 1 _ (hin a w hw),
      hfix a w (hin a w hw).1]
  have hhor : ∀ (a : Strand k), ∀ w : ℂ, ‖w‖ ≤ 2 - r → ∀ u : ℂ,
      fderiv ℝ (Θ a 1) (w, a.point) (u, 0) = (u, 0) := fun a w hw u => by
    have h1 : HasFDerivAt (fun x : ℂ => (x, a.point)) (ContinuousLinearMap.inl ℝ ℂ ℂ) w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const a.point w)
    have h2 := (((hΘO a).contDiff 1).differentiable (by simp) (w, a.point)).hasFDerivAt.comp w h1
    have h3 : HasFDerivAt (fun x : ℂ => (x, a.point))
        ((fderiv ℝ (Θ a 1) (w, a.point)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) w :=
      h2.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds (hin a w hw).1)
        fun x hx => (hfix a x hx 1).symm)
    exact DFunLike.congr_fun (h3.unique h1) u
  have hnor : ∀ (a : Strand k), ∀ w : ℂ, ‖w‖ ≤ 2 - r →
      fderiv ℝ (Θ a 1) (w, a.point) (n a w) = (0, Complex.I) := fun a w hw => by
    obtain ⟨e1, e2⟩ := hdisc a w (mem_closedBall_zero_iff.2 hw)
    rw [← e1, ← e2]
    exact ((hΘp a) w (hin a w hw).1).2
  -- the sphere and the centre of the ball
  have hzone : ∀ (i : Fin m), ∀ q ∈ ⋃ a : {a : Strand k // a.1 = i}, O a.1,
      ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ < 1 → H i q = g y → ‖q.1‖ = 2 - ‖y‖ ∧ 0 < ‖y‖ := by
    intro i q hq y hy e
    obtain ⟨a, hqa⟩ := mem_iUnion.1 hq
    obtain ⟨hq1, hq2⟩ := hOdom _ hqa
    rw [mem_ball_zero_iff] at hq1 hq2
    have h1 : 1 < ‖q.1‖ := not_le.1 fun hle =>
      H.notMem_ball' i q.1 q.2 hle hq2 ⟨y, mem_ball_zero_iff.2 hy, e.symm⟩
    have hT := mem_sphere_zero_iff_norm.1 (T i (q.1.arg, q.2)).2
    have hno : ‖(2 - ‖q.1‖) • (T i (q.1.arg, q.2) : EuclideanSpace ℝ (Fin 4))‖ = 2 - ‖q.1‖ := by
      rw [norm_smul, hT, mul_one, Real.norm_of_nonneg (by linarith)]
    have heq := h.injOn_ball (mem_closedBall_zero_iff.2 hy.le)
      (mem_closedBall_zero_iff.2 (hno.trans_le (by linarith)))
      (e.symm.trans (H.eq_radial' i q.1 q.2 h1.le hq1 hq2))
    rw [heq, hno]
    constructor <;> linarith
  have hsphere : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ψ 1 (g (r • p)) = g (r • p) := by
    intro p hp
    have hp' : ‖r • p‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hp, Real.norm_of_nonneg hr.1.le, mul_one]
    by_cases hout : ∀ i, g (r • p) ∉ H i '' ⋃ a : {a : Strand k // a.1 = i}, O a.1
    · exact hψout 1 _ hout
    push Not at hout
    obtain ⟨i, q, hq, e⟩ := hout
    obtain ⟨hq1, -⟩ := hzone i q hq _ (hp'.trans_lt hr.2) e
    obtain ⟨a, hqa⟩ := mem_iUnion.1 hq
    rw [← e, hψH 1 i q (hOdom _ hqa), hΨe i a 1 q hqa,
      hΘZ a.1 1 q (mem_sphere_zero_iff_norm.2 (by rw [hq1, hp']))]
  have hcentre : ψ 1 (g 0) = g 0 := hψout 1 _ fun i ⟨q, hq, e⟩ =>
    (lt_irrefl (0 : ℝ)) (by simpa using (hzone i q hq 0 (by simp) e).2)
  have hFball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F.ball 0).toFun p = (C.ball 0).toFun p := fun p hp =>
    (hF p hp).trans (hC.2.1 p hp).symm
  have hcar : ψ 1 '' F.surface.carrier = C.surface.carrier := by
    rw [hC.2.2.1, hS]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    obtain ⟨a, w, hw, rfl⟩ := hx
    exact hpt a w hw
  refine Filling.mk_eq_of_isotopy_spheres hψ hψ0 hψb (fun i => ?_) (fun i p => ?_) hcar ?_ ?_ _ v
  · fin_cases i
    refine ((F.ball 0).image_image_eq_of_fixed (ψ 1).toHomeomorph (fun p hp => ?_) ?_).trans
      (image_congr hFball)
    · rw [hF p (sphere_subset_closedBall hp)]
      exact hsphere p hp
    · rw [hF 0 (mem_closedBall_self zero_le_one), smul_zero]
      exact hcentre
  · fin_cases i
    show ψ 1 ((F.ball 0).toFun p) = (C.ball 0).toFun p
    rw [← hFball p (sphere_subset_closedBall p.2), hF p (sphere_subset_closedBall p.2)]
    exact hsphere p p.2
  · rw [hC.2.2.2.1, hfr]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    obtain ⟨a, w, u₁, u₂, hw, -, rfl⟩ := hx
    simp only [Prod.map_apply, id_eq, hdT a w hw, hhor a w hw]
  · rw [hC.2.2.2.2, hFn]
    ext x
    constructor
    · rintro ⟨_, ⟨a, w, hw, rfl⟩, rfl⟩
      exact ⟨a, w, hw, by rw [hdT a w hw, hnor a w hw]⟩
    · rintro ⟨a, w, hw, rfl⟩
      exact ⟨_, ⟨a, w, hw, rfl⟩, by rw [hdT a w hw, hnor a w hw]⟩

end HandleChart

end Lasagna

end
