/-
A squeezed shell move changes the diagram by a braid with some field, so keeps the value.
-/
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Sheets
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Stage

/-!
# A squeezed shell move keeps the value

After the squeeze a shell move lies in the 0-handle: the diagram of the squeezed filling is the
old one inside a smaller ball and, in the shell around it, the sheets of strands that move along
a braid path with fields that do not vanish.  These act as the identity on the cabled homology.

## Main results

* `Lasagna.HandleChart.IsSweep.carrier_eq`: the points of the diagram of a swept filling.
* `Lasagna.HandleChart.cabledValue_eq_of_shellMove`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : E4 → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

/-- If one filling is carried to two by isotopies, the end of the second isotopy after the
inverse of the end of the first carries the first image to the second. -/
theorem Filling.IsIsotopyTo.eq_image_symm_trans
    {F G G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    {Q S : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (h : F.IsIsotopyTo Q G) (h' : F.IsIsotopyTo S G') :
    (∀ j, ∀ p ∈ closedBall (0 : E4) 1,
        (G'.ball j).toFun p = ((Q 1).symm.trans (S 1)) ((G.ball j).toFun p)) ∧
      G'.surface.carrier = (Q 1).symm.trans (S 1) '' G.surface.carrier ∧
      G'.surface.frames = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) ((Q 1).symm.trans (S 1)))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) ((Q 1).symm.trans (S 1))) '' G.surface.frames ∧
      G'.surface.normal =
        tangentMap (𝓡∂ 4) (𝓡∂ 4) ((Q 1).symm.trans (S 1)) '' G.surface.normal := by
  obtain ⟨-, -, -, hb, hc, hf, hn⟩ := h
  obtain ⟨-, -, -, hb', hc', hf', hn'⟩ := h'
  refine ⟨fun j p hp => ?_, ?_, ?_, ?_⟩
  · rw [← hb j p hp, symm_trans_apply, hb' j p hp]
  · rw [← hc, ← hc', image_image]
    simp only [symm_trans_apply]
  · rw [← hf, ← hf', image_image]
    simp only [Prod.map_def, tangentMap_symm_trans_apply]
  · rw [← hn, ← hn', image_image]
    simp only [tangentMap_symm_trans_apply]

namespace HandleChart

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {H : HandleChart o g η T} {r r' ρ R' : ℝ}
  {D D' : Diagram Ls (cable T k)} {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {Φ : Fin m → ℝ → ℂ → ℂ} {τ dist : ℝ → ℝ} {Ψ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}

/-- Bases over the ball whose images belong to a standard filling belong to its diagram. -/
theorem IsStandard.mem_frames_of_tangentMap (hF : H.IsStandard r D F)
    (hm : IsHandleMaps o T g η) {b : Ball o} (hb : b.toFun = fun p => g (r • p))
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4}
    (h1 : q.1.proj ∈ closedBall (0 : E4) 1) (h2 : q.2.proj ∈ closedBall (0 : E4) 1)
    (hq : Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) q ∈
      F.surface.frames) : q ∈ D.surface.frames := by
  obtain ⟨q', hq', e⟩ := (hF.inter_image hm hb).2.1.subset
    ⟨hq, show b.toFun q.1.proj ∈ b.image from mem_image_of_mem _ h1⟩
  have hp := D.surface.proj_mem_carrier_of_mem_frames hq'
  rwa [← show q' = q from Prod.ext
    (b.injOn_tangentMap (D.carrier_subset' hp.1) h1 (congrArg Prod.fst e))
    (b.injOn_tangentMap (D.carrier_subset' hp.2) h2 (congrArg Prod.snd e))]

/-- Vectors over the ball whose images belong to a standard filling belong to its diagram. -/
theorem IsStandard.mem_normal_of_tangentMap (hF : H.IsStandard r D F)
    (hm : IsHandleMaps o T g η) {b : Ball o} (hb : b.toFun = fun p => g (r • p))
    {q : TangentBundle (𝓡 4) E4} (h1 : q.proj ∈ closedBall (0 : E4) 1)
    (hq : tangentMap (𝓡 4) (𝓡∂ 4) b.toFun q ∈ F.surface.normal) : q ∈ D.surface.normal := by
  obtain ⟨q', hq', e⟩ := (hF.inter_image hm hb).2.2.subset
    ⟨hq, show b.toFun q.proj ∈ b.image from mem_image_of_mem _ h1⟩
  rwa [← b.injOn_tangentMap
    (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hq')) h1 e]

namespace IsSweep

omit [T2Space W] in
/-- The small ball as a part of the larger one is fixed. -/
theorem apply_smul (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (h0 : 0 < r') (hlt : r' < ρ) {b : Ball o}
    (hb : b.toFun = fun p => g (ρ • p)) {p : E4} (hp : ‖p‖ ≤ 1) :
    b.toFun ((r' / ρ) • p) = g (r' • p) ∧ (r' / ρ) • p ∈ closedBall (0 : E4) 1 ∧
      Ψ (g (r' • p)) = g (r' • p) := by
  have hρ : 0 < ρ := h0.trans hlt
  refine ⟨by rw [hb]; simp only [smul_smul, mul_div_cancel₀ r' hρ.ne'], ?_, hΨ.apply_ball _ ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hp).trans ((div_le_one hρ).2 hlt.le)
  · rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact mul_le_of_le_one_right h0.le hp

omit [T2Space W] in
/-- The differential on the small ball. -/
theorem tangentMap_smul (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (h0 : 0 < r') (hlt : r' < ρ)
    {b b' : Ball o} (hb : b.toFun = fun p => g (ρ • p)) (hb' : b'.toFun = fun p => g (r' • p))
    {q : TangentBundle (𝓡 4) E4} (hq : q.proj ∈ closedBall (0 : E4) 1) :
    tangentMap (𝓡 4) (𝓡∂ 4) b.toFun
        (tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (r' / ρ) • x) q) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ (tangentMap (𝓡 4) (𝓡∂ 4) (fun x => g (r' • x)) q) := by
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (fun x : E4 => (r' / ρ) • x) q.proj :=
    (differentiableAt_id.const_smul (r' / ρ)).mdifferentiableAt
  have hbd := b.mdifferentiableAt_toFun (hΨ.apply_smul h0 hlt hb (mem_closedBall_zero_iff.1 hq)).2.1
  have hb'd := b'.mdifferentiableAt_toFun hq
  rw [hb'] at hb'd
  have hΨd := Ψ.mdifferentiable (by simp) (g (r' • q.proj))
  rw [← tangentMap_comp_at q hbd hd, ← tangentMap_comp_at q hΨd hb'd]
  exact tangentMap_eq_of_eqOn_closedBall
    (fun p hp => by
      obtain ⟨h1, -, h3⟩ := hΨ.apply_smul h0 hlt hb (mem_closedBall_zero_iff.1 hp)
      exact h1.trans h3.symm) hq (hbd.comp _ hd) (hΨd.comp (f := fun p => g (r' • p)) q.proj hb'd)

/-- The sheets over the shell lie in the closed unit ball. -/
theorem strandSheet_mem_closedBall {c : ℝ} (hc : 0 < c) (γ : Strand k → ℝ → ℂ) (a : Strand k)
    {s θ : ℝ} (hs : s ∈ Icc c 1) : strandSheet T γ a (s, θ) ∈ closedBall (0 : E4) 1 := by
  rw [mem_closedBall_zero_iff, strandSheet, norm_smul, norm_tubeFun, mul_one,
    Real.norm_of_nonneg (by linarith [hs.1])]
  exact hs.2

/-- **The points of the diagram of a swept filling**: the shrunk diagram and moving strands. -/
theorem carrier_eq (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (hm : IsHandleMaps o T g η)
    (hG : H.IsStandard r' D' G) (hF : H.IsStandard ρ D F) (hlt : r' < ρ)
    (hR : ∀ a : Strand k, ‖a.point‖ < R') (hc : F.surface.carrier = Ψ '' G.surface.carrier) :
    D.surface.carrier = (fun x : E4 => (r' / ρ) • x) '' D'.surface.carrier ∪
      sheetPoints T (fun (a : Strand k) s => Φ a.1 (τ s) a.point) (Icc (r' / ρ) 1) := by
  have h0 := hG.1.1
  have hρ := hF.1.1
  have hc0 : 0 < r' / ρ := div_pos h0 hρ
  obtain ⟨b, hb⟩ := hm.exists_innerBall hF.1
  refine (b.injOn_closedBall.image_eq_image_iff D.carrier_subset' (union_subset ?_ ?_)).1 ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (hΨ.apply_smul h0 hlt hb (mem_closedBall_zero_iff.1 (D'.carrier_subset' hp))).2.1
  · rintro _ ⟨a, s, θ, hs, rfl⟩
    exact strandSheet_mem_closedBall hc0 _ a hs
  rw [← (hF.inter_image hm hb).1, hc]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, p, hp, hpe⟩
    rw [hG.2.2.1] at hx
    rcases hx with ⟨a, w, hw, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨s, hs, t, hpx⟩ := hΨ.exists_of_eq a.1 w a.point p hw a.norm_point_lt (hR a)
        (mem_closedBall_zero_iff.1 hp) (by rw [← hpe, hb])
      refine ⟨p, Or.inr ⟨a, s, a.direction * t, hs, ?_⟩, hpe⟩
      rw [hpx, strandSheet]
      rcases a.direction_eq with e | e <;> simp [e]
    · obtain ⟨h1, -, h3⟩ :=
        hΨ.apply_smul h0 hlt hb (mem_closedBall_zero_iff.1 (D'.carrier_subset' hy))
      exact ⟨_, Or.inl (mem_image_of_mem _ hy), h1.trans h3.symm⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩ | ⟨a, s, θ, hs, rfl⟩, rfl⟩
    · obtain ⟨h1, h2, h3⟩ :=
        hΨ.apply_smul h0 hlt hb (mem_closedBall_zero_iff.1 (D'.carrier_subset' hy))
      exact ⟨⟨g (r' • y), hG.2.2.1.symm.subset (Or.inr (mem_image_of_mem _ hy)),
        h3.trans h1.symm⟩, mem_image_of_mem _ h2⟩
    · have hs1 : ρ * s < 1 := (mul_le_of_le_one_right hρ.le hs.2).trans_lt hF.1.2
      refine ⟨⟨H a.1 ((dist s : ℂ) * Complex.exp ((a.direction * θ : ℝ) * Complex.I), a.point),
        hG.2.2.1.symm.subset (Or.inl ⟨a, _, ?_, rfl⟩), ?_⟩,
        mem_image_of_mem _ (strandSheet_mem_closedBall hc0 _ a hs)⟩
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hΨ.hasDerivAt_dist s (hc0.trans_le hs.1) hs1).1.le]
        exact hΨ.dist_le s hs
      · rw [hΨ.apply_disc a.1 s _ a.point (hc0.trans_le hs.1) hs1 a.norm_point_lt (hR a), hb]
        rfl

omit [T2Space W] in
/-- The moving strands are smooth. -/
theorem contDiff_path (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (a : Strand k) :
    ContDiff ℝ ∞ fun s => Φ a.1 (τ s) a.point :=
  (hΨ.supported a.1).1.comp (hΨ.contDiff_time.prodMk contDiff_const)

/-- **The bases of the sheets belong to the diagram of a swept filling.** -/
theorem sheetBases_subset (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (hm : IsHandleMaps o T g η)
    (hG : H.IsStandard r' D' G) (hF : H.IsStandard ρ D F)
    (hR : ∀ a : Strand k, ‖a.point‖ < R')
    (hf : F.surface.frames =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ) '' G.surface.frames) :
    sheetBases T (fun (a : Strand k) s => Φ a.1 (τ s) a.point) (Icc (r' / ρ) 1) ⊆ D.surface.frames := by
  have h0 := hG.1.1
  have hρ := hF.1.1
  have hc0 : 0 < r' / ρ := div_pos h0 hρ
  obtain ⟨b, hb⟩ := hm.exists_innerBall hF.1
  rintro _ ⟨a, s, θ, u, v, hs, hd, rfl⟩
  set γ : Strand k → ℝ → ℂ := fun a s => Φ a.1 (τ s) a.point
  refine hF.mem_frames_of_tangentMap hm hb (strandSheet_mem_closedBall hc0 _ a hs)
    (strandSheet_mem_closedBall hc0 _ a hs) ?_
  have hs0 : 0 < s := hc0.trans_le hs.1
  have hs1 : ρ * s < 1 := (mul_le_of_le_one_right hρ.le hs.2).trans_lt hF.1.2
  obtain ⟨hd0, δ, hδ, hδ'⟩ := hΨ.hasDerivAt_dist s hs0 hs1
  set e : ℂ := Complex.exp ((a.direction * θ : ℝ) * Complex.I) with he
  let dw : ℝ × ℝ → ℂ := fun u => ((δ * u.1 : ℝ) : ℂ) * e +
    (dist s : ℂ) * (e * ((a.direction * u.2 : ℝ) * Complex.I))
  have hn : ‖(dist s : ℂ) * e‖ = dist s := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hd0.le]
  have hw : ‖(dist s : ℂ) * e‖ ≤ 2 - r' := hn.trans_le (hΨ.dist_le s hs)
  have hpush : ∀ u : ℝ × ℝ,
      tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ (H.push a.1 ((dist s : ℂ) * e, a.point) (dw u, 0)) =
        tangentMap (𝓡 4) (𝓡∂ 4) b.toFun
          ⟨strandSheet T γ a (s, θ), fderiv ℝ (strandSheet T γ a) (s, θ) u⟩ := fun u => by
    let l : ℝ → ℝ × ℝ := fun x => (s + x * u.1, θ + x * u.2)
    have hl : HasDerivAt l u 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add s).prodMk
        (((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_add θ) |>.congr_deriv (by simp)
    have hl0 : l 0 = (s, θ) := by simp [l]
    have hγ' : HasDerivAt (fun x => strandSheet T γ a (l x))
        (fderiv ℝ (strandSheet T γ a) (s, θ) u) 0 :=
      ((((contDiff_strandSheet T a (hΨ.contDiff_path a)).differentiable (by simp)
        (l 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl).congr_deriv (by rw [hl0])
    have hc' : HasDerivAt (fun x => ((dist (l x).1 : ℂ) *
        Complex.exp ((a.direction * (l x).2 : ℝ) * Complex.I), a.point)) (dw u, 0) 0 := by
      have h1 : HasDerivAt (fun x => dist (l x).1) (δ * u.1) 0 := by
        have h1' : HasDerivAt (fun x => (l x).1) u.1 0 :=
          (((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add s).congr_deriv (by simp)
        exact (show HasDerivAt dist δ (l 0).1 by rwa [hl0]).comp (0 : ℝ) h1'
      have h2 : HasDerivAt (fun x => a.direction * (l x).2) (a.direction * u.2) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_add θ).const_mul a.direction).congr_deriv
          (by ring)
      refine ((h1.ofReal_comp.mul (h2.ofReal_comp.mul_const Complex.I).cexp).prodMk
        (hasDerivAt_const _ _)).congr_deriv ?_
      simp [dw, l, e]
    have h := tangentMap_push_of_curve (H := H) (Ψ := Ψ) (b := b) (i := a.1) hc' hγ' ?_ ?_ ?_
    · refine (Eq.trans ?_ (h.trans (congrArg _ ?_)))
      · simp [l, e]
      · rw [hl0]
    · simp only [hl0]
      exact ⟨mem_ball_zero_iff.2 (hn.trans_lt (by linarith [hΨ.dist_le s hs])),
        mem_ball_zero_iff.2 a.norm_point_lt⟩
    · simp only [hl0]
      exact strandSheet_mem_closedBall hc0 _ a hs
    · have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < (l x).1 ∧ ρ * (l x).1 < 1 :=
        (hl.continuousAt.fst).eventually ((isOpen_lt continuous_const continuous_id).inter
          (isOpen_lt (continuous_const.mul continuous_id) continuous_const) |>.mem_nhds
            (show 0 < (l 0).1 ∧ ρ * (l 0).1 < 1 by rw [hl0]; exact ⟨hs0, hs1⟩))
      filter_upwards [h1] with x hx
      rw [hΨ.apply_disc a.1 _ _ a.point hx.1 hx.2 a.norm_point_lt (hR a), hb]
      rfl
  rw [hf]
  refine ⟨(H.push a.1 ((dist s : ℂ) * e, a.point) (dw u, 0),
      H.push a.1 ((dist s : ℂ) * e, a.point) (dw v, 0)),
    hG.2.2.2.1.symm.subset (Or.inl ⟨a, _, _, _, hw, ?_, rfl⟩), Prod.ext (hpush u) (hpush v)⟩
  have hdir : a.direction * a.direction = 1 := by
    rcases a.direction_eq with e | e <;> simp [e]
  have h4 := Real.sin_sq_add_cos_sq (a.direction * θ)
  have : a.direction * ((dw u).re * (dw v).im - (dw u).im * (dw v).re) =
      δ * dist s * (u.1 * v.2 - u.2 * v.1) := by
    simp only [dw, he, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (δ * dist s * (u.1 * v.2 - u.2 * v.1) *
        (Real.sin (a.direction * θ) ^ 2 + Real.cos (a.direction * θ) ^ 2)) * hdir +
      (δ * dist s * (u.1 * v.2 - u.2 * v.1)) * h4
  rw [this]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hδ hd0) hd

/-- **The fields of the sheets belong to the diagram of a swept filling.** -/
theorem sheetVectors_subset (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (hm : IsHandleMaps o T g η)
    (hG : H.IsStandard r' D' G) (hF : H.IsStandard ρ D F)
    (hR : ∀ a : Strand k, ‖a.point‖ < R')
    (hn : F.surface.normal = tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ '' G.surface.normal) :
    sheetVectors T (fun (a : Strand k) s => Φ a.1 (τ s) a.point)
      (fun (a : Strand k) s => fderiv ℝ (Φ a.1 (τ s)) a.point Complex.I) (Icc (r' / ρ) 1) ⊆
        D.surface.normal := by
  have h0 := hG.1.1
  have hρ := hF.1.1
  have hc0 : 0 < r' / ρ := div_pos h0 hρ
  obtain ⟨b, hb⟩ := hm.exists_innerBall hF.1
  rintro _ ⟨a, s, θ, hs, rfl⟩
  have hsh : strandSheet T (fun (a : Strand k) s => Φ a.1 (τ s) a.point) a (s, θ) ∈
      closedBall (0 : E4) 1 := strandSheet_mem_closedBall hc0 _ a hs
  refine hF.mem_normal_of_tangentMap hm hb (q := ⟨_, _⟩) hsh ?_
  have hs0 : 0 < s := hc0.trans_le hs.1
  have hs1 : ρ * s < 1 := (mul_le_of_le_one_right hρ.le hs.2).trans_lt hF.1.2
  set t : ℝ := a.direction * θ
  set w : ℂ := (dist s : ℂ) * Complex.exp (t * Complex.I)
  have hw : ‖w‖ ≤ 2 - r' := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hΨ.hasDerivAt_dist s hs0 hs1).1.le]
    exact hΨ.dist_le s hs
  let l : ℝ → ℂ := fun x => a.point + x • Complex.I
  have hl : HasDerivAt l Complex.I 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add a.point
  have hl0 : l 0 = a.point := by simp [l]
  have hcurve : HasDerivAt (fun x => s • tubeFun T a.1 (t, Φ a.1 (τ s) (l x)))
      (s • fderiv ℝ (tubeFun T a.1) (t, Φ a.1 (τ s) a.point)
        ((0 : ℝ), fderiv ℝ (Φ a.1 (τ s)) a.point Complex.I)) 0 := by
    have h1 := (((hΨ.supported a.1).contDiff (τ s)).differentiable (by simp)
      (l 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    have h2 := ((contDiff_tubeFun T a.1).differentiable (by simp)
      (t, Φ a.1 (τ s) (l 0))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) t).prodMk h1)
    exact (h2.const_smul s).congr_deriv (by simp [hl0])
  have h := tangentMap_push_of_curve (H := H) (Ψ := Ψ) (b := b) (i := a.1)
    ((hasDerivAt_const (0 : ℝ) w).prodMk hl) hcurve ?_ ?_ ?_
  · simp only [hl0] at h
    rw [hn]
    exact ⟨_, hG.2.2.2.2.symm.subset (Or.inl ⟨a, w, hw, rfl⟩),
      h.trans (congrArg _ (by simp only [strandSheet, strandSheetField, t]; rw [hl0]))⟩
  · simp only [hl0]
    exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 a.norm_point_lt⟩
  · simp only [hl0]
    exact hsh
  · have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), ‖l x‖ < 1 ∧ ‖l x‖ < R' :=
      hl.continuousAt.norm.eventually ((isOpen_Iio.inter isOpen_Iio).mem_nhds
        (show ‖l 0‖ ∈ Iio (1 : ℝ) ∩ Iio R' from hl0 ▸ ⟨a.norm_point_lt, hR a⟩))
    filter_upwards [h1] with x hx
    rw [hΨ.apply_disc a.1 s t _ hs0 hs1 hx.1 hx.2, hb]

/-- The shrunk diagram belongs to the diagram of a swept filling. -/
theorem image_smul_subset (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (hm : IsHandleMaps o T g η)
    (hG : H.IsStandard r' D' G) (hF : H.IsStandard ρ D F) (hlt : r' < ρ)
    (hf : F.surface.frames =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ) '' G.surface.frames)
    (hn : F.surface.normal = tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ '' G.surface.normal) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (r' / ρ) • x)
        (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (r' / ρ) • x) '' D'.surface.frames ⊆
          D.surface.frames ∧
      tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (r' / ρ) • x) '' D'.surface.normal ⊆
        D.surface.normal := by
  have h0 := hG.1.1
  obtain ⟨b, hb⟩ := hm.exists_innerBall hF.1
  obtain ⟨b', hb'⟩ := hm.exists_innerBall hG.1
  have hin : ∀ q : TangentBundle (𝓡 4) E4, q.proj ∈ D'.surface.carrier →
      (r' / ρ) • q.proj ∈ closedBall (0 : E4) 1 := fun q hq =>
    (hΨ.apply_smul h0 hlt hb (mem_closedBall_zero_iff.1 (D'.carrier_subset' hq))).2.1
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hp := D'.surface.proj_mem_carrier_of_mem_frames hq
    refine hF.mem_frames_of_tangentMap hm hb (hin _ hp.1) (hin _ hp.2) ?_
    simp only [Prod.map, hΨ.tangentMap_smul h0 hlt hb hb' (D'.carrier_subset' hp.1),
      hΨ.tangentMap_smul h0 hlt hb hb' (D'.carrier_subset' hp.2), hf]
    exact ⟨_, hG.2.2.2.1.symm.subset (Or.inr (mem_image_of_mem _ hq)), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hp := D'.surface.proj_mem_carrier_of_mem_normal hq
    refine hF.mem_normal_of_tangentMap hm hb (hin _ hp) ?_
    rw [hΨ.tangentMap_smul h0 hlt hb hb' (D'.carrier_subset' hp), hn]
    exact mem_image_of_mem _ (hG.2.2.2.2.symm.subset (Or.inr (mem_image_of_mem _ hq)))

/-- The balls of the diagram of a swept filling. -/
theorem ball_apply (hΨ : H.IsSweep Ψ r' ρ R' Φ τ dist) (hm : IsHandleMaps o T g η)
    (hG : H.IsStandard r' D' G) (hF : H.IsStandard ρ D F) (hlt : r' < ρ)
    (hball : ∀ j, ∀ p ∈ closedBall (0 : E4) 1, (F.ball j).toFun p = Ψ ((G.ball j).toFun p))
    (j : ι) {p : E4} (hp : p ∈ closedBall (0 : E4) 1) :
    (D.ball j).toFun p = (r' / ρ) • (D'.ball j).toFun p := by
  obtain ⟨b, hb⟩ := hm.exists_innerBall hF.1
  obtain ⟨h1, h2, h3⟩ := hΨ.apply_smul hG.1.1 hlt hb (mem_closedBall_zero_iff.1
    (ball_subset_closedBall (D'.image_subset' j (mem_image_of_mem _ hp))))
  refine b.injOn_closedBall
    (ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp))) h2 ?_
  rw [h1, ← h3, ← hG.2.1 j p hp, ← hball j p hp, hb]
  exact (hF.2.1 j p hp).symm

end IsSweep

/-- **A squeezed shell move keeps the value.** -/
theorem cabledValue_eq_of_shellMove {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
    {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink} (hm : IsHandleMaps o T g η)
    (hT : TwistModel.TwistInvariant A T) {G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    {σ : CablePerm k} {δ δ' : ℝ} {Θ : Fin m → ℝ → ℂ → ℂ} {β : ℝ → ℝ}
    {Q : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hQ : H.IsShellMove σ δ Θ β Q) (hδ : δ' ≤ δ)
    {G₂ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hG₂ : G₂.IsIsotopyTo Q G')
    {D' : Diagram Ls (cable T k)} (hG' : H.IsStandard r' D' G') {C : Set W}
    {r₀ : ℝ} {h : ℝ → ℝ} {S : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hS : H.IsSqueeze r₀ R' δ' ρ C h S) (hr : r' ≤ r₀) (hR : ∀ a : Strand k, ‖a.point‖ < R')
    (hΘ : ∀ i t x, R' ≤ ‖x‖ → Θ i t x = x)
    {G₃ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hG₃ : G₂.IsIsotopyTo S G₃)
    {D₃ : Diagram Ls (cable T k)} (hD₃ : H.IsStandard ρ D₃ G₃)
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    cabledValue A D₃ d v = cabledValue A D' d v := by
  obtain ⟨Φ, π, τ, dist, hΨ, hτc, hτ1, hΦ1, hdΦ1⟩ :=
    exists_isSweep hm hQ hδ hS hG'.1.1 hr hΘ
  obtain ⟨hb, hc, hf, hn⟩ := hG₂.eq_image_symm_trans hG₃
  have hlt : r' < ρ := hr.trans_lt hS.2.1
  have hΦ := hΨ.supported
  obtain ⟨hCF, hCN⟩ := hΨ.image_smul_subset hm hG' hD₃ hlt hf hn
  refine cabledValue_eq_of_sheets hT (c := r' / ρ)
    ⟨div_pos hG'.1.1 hD₃.1.1, (div_lt_one hD₃.1.1).2 hlt⟩ (π := π)
    (γ := fun a s => Φ a.1 (τ s) a.point)
    (V := fun a s => fderiv ℝ (Φ a.1 (τ s)) a.point Complex.I) hΨ.contDiff_path (fun a => ?_)
    (fun a => ⟨?_, ?_⟩) (fun a => ⟨?_, ?_⟩) (fun (a : Strand k) s => ?_) (fun a a' s hi e => ?_)
    (fun a s he => ?_) (hτ1.mono fun s hs a => by simp only [hs, hτ1.self_of_nhds])
    (fun j p hp => hΨ.ball_apply hm hG' hD₃ hlt hb j hp)
    (hΨ.carrier_eq hm hG' hD₃ hlt hR hc) hCF (hΨ.sheetBases_subset hm hG' hD₃ hR hf) hCN
    (hΨ.sheetVectors_subset hm hG' hD₃ hR hn) d v
  · exact (ContDiff.fderiv (f := fun s => Φ a.1 (τ s)) (g := fun _ => a.point)
      ((hΦ a.1).1.comp ((hΨ.contDiff_time.comp contDiff_fst).prodMk contDiff_snd)) contDiff_const
      le_rfl).clm_apply contDiff_const
  · simp only [hτc, (hΦ a.1).2.1]
  · simp only [hτ1.self_of_nhds, hΦ1]
  · simp only [hτc]
    rw [show Φ a.1 0 = id from funext (hΦ a.1).2.1, fderiv_id]
    rfl
  · simp only [hτ1.self_of_nhds, hdΦ1]
  · exact mem_ball_zero_iff.1 ((hΦ a.1).mapsTo _ (mem_ball_zero_iff.2 a.norm_point_lt))
  · simp only [hi] at e
    exact Strand.point_injective hi (((hΦ a'.1).bijective _).1 e)
  · exact Complex.I_ne_zero
      (((hΦ a.1).bijective_fderiv (τ s) a.point).1 (he.trans (map_zero _).symm))

end HandleChart

end Lasagna

end
