/-
A braid in an outer shell of a diagram does not change its value.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Turned

/-!
# Peeling a braid off

If two diagrams from a cable to a cable agree up to a radius, and from there on the one is
straight and the other a braid, then the two have the same value in the cabled homology: the
common part, blown up, is a diagram of the same value as the straight one, and the other one is
that diagram inserted into a braid cobordism.

## Main results

* `Lasagna.TwistModel.cabledValue_eq_of_peel`.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A differentiable map that scales a closed ball does so with its differential there. -/
theorem fderiv_eq_smul_of_eqOn {F : E4 → E4} {a c : ℝ} (ha : 0 < a)
    (h : ∀ x : E4, ‖x‖ ≤ a → F x = c • x) {x : E4} (hF : DifferentiableAt ℝ F x) (hx : ‖x‖ ≤ a) :
    fderiv ℝ F x = c • ContinuousLinearMap.id ℝ E4 :=
  (((uniqueDiffOn_convex (convex_closedBall (0 : E4) a)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self ha)⟩) x (mem_closedBall_zero_iff.2 hx)).eq
      hF.hasFDerivAt.hasFDerivWithinAt
      (((hasFDerivAt_id x).fun_const_smul c).hasFDerivWithinAt.congr
        (fun y hy => h y (mem_closedBall_zero_iff.1 hy)) (h x hx)))

/-- The map of a ball is differentiable on the closed unit ball. -/
theorem differentiableAt_ball (φ : Ball (Manifold.Orientation.euclidean 4)) {p : E4}
    (hp : p ∈ closedBall (0 : E4) 1) : DifferentiableAt ℝ φ.toFun p := by
  obtain ⟨U, hU, hcU, hs, -⟩ := φ.exists_open'
  exact ((contMDiffOn_iff_contDiffOn.1 hs).contDiffAt (hU.mem_nhds (hcU hp))).differentiableAt
    (by simp)

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {A : Theory.{v} R N} {T : Knot.Tube L}
  {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The common part of the two diagrams, blown up by the factor `1 / ρ₁`. -/
theorem exists_blownDiagram {ρ₀ ρ₁ : ℝ} (h₀ : ρ₀ ∈ Ioo (1 / 2 : ℝ) 1) (h₁ : ρ₁ ∈ Ioo ρ₀ 1)
    {D : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsHalfBall (D.ball ()))
    {Mc : Set E4} {Mf : Set (TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4)}
    {Mn : Set (TangentBundle (𝓡 4) E4)} (hMc : ∀ x ∈ Mc, ‖x‖ ≤ ρ₀)
    (hMf : ∀ p ∈ Mf, ‖(p.1.proj : E4)‖ ≤ ρ₀ ∧ ‖(p.2.proj : E4)‖ ≤ ρ₀)
    (hMn : ∀ q ∈ Mn, ‖(q.proj : E4)‖ ≤ ρ₀)
    (hDc : D.surface.carrier = Mc ∪ sheetPoints T (fun (a : Strand k') _ => a.point) (Icc ρ₀ 1))
    (hDf : D.surface.frames = Mf ∪ sheetBases T (fun (a : Strand k') _ => a.point) (Icc ρ₀ 1))
    (hDn : D.surface.normal =
      Mn ∪ sheetVectors T (fun (a : Strand k') _ => a.point) (fun _ _ => Complex.I) (Icc ρ₀ 1)) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k'),
      (∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / (2 * ρ₁)) • p) ∧
      E.surface.carrier = (fun x : E4 => (1 / ρ₁) • x) '' Mc ∪
        sheetPoints T (fun (a : Strand k') _ => a.point) (Icc (ρ₀ / ρ₁) 1) ∧
      E.surface.frames = Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / ρ₁) • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / ρ₁) • x) '' Mf ∪
        sheetBases T (fun (a : Strand k') _ => a.point) (Icc (ρ₀ / ρ₁) 1) ∧
      E.surface.normal = tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (1 / ρ₁) • x) '' Mn ∪
        sheetVectors T (fun (a : Strand k') _ => a.point) (fun _ _ => Complex.I)
          (Icc (ρ₀ / ρ₁) 1) ∧
      ∀ (A : Theory.{v} R N) (d : ℤ × ℤ) (v : A.space (cable T k) d),
        cabledValue A E (fun _ => d) (fun _ => v) = cabledValue A D (fun _ => d) (fun _ => v) := by
  have hρ0 : 0 < ρ₀ := by linarith [h₀.1]
  have hρ1 : 0 < ρ₁ := by linarith [h₁.1]
  -- the common part blown up
  obtain ⟨Θ, Θ', κ, κ', hκ, hκ', -, -, hforth⟩ :=
    exists_isRadialChange (a := ρ₀) (b := ρ₀ / ρ₁) ⟨hρ0, h₀.2⟩
      ⟨by positivity, (div_lt_one hρ1).2 h₁.1⟩
  obtain ⟨E, hE, -⟩ := (isBallIsotopy_of_supportedFamily hκ.supported).exists_image_diagram 1 D
  have hact : ActsOnRays (Θ 1) κ (Icc ρ₀ 1) :=
    ⟨(hκ.supported.contDiff 1).differentiable (by simp), hκ.contDiff_radius,
      hκ.deriv_pos hρ0 h₀.2 ((div_lt_one hρ1).2 h₁.1),
      fun r hr => hκ.eventually_apply_smul (by linarith [hr.1])⟩
  have himg : κ '' Icc ρ₀ 1 = Icc (ρ₀ / ρ₁) 1 :=
    Subset.antisymm hκ.mapsTo.image_subset fun η hη => ⟨κ' η, hκ'.mapsTo hη, hforth η hη⟩
  have hΘlin : ∀ x : E4, ‖x‖ ≤ ρ₀ → Θ 1 x = (1 / ρ₁) • x := fun x hx => by
    rw [hκ.apply_of_le x hx]
    congr 1
    field_simp
  have hΘt : ∀ q : TangentBundle (𝓡 4) E4, ‖(q.proj : E4)‖ ≤ ρ₀ →
      tangentMap (𝓡 4) (𝓡 4) (Θ 1) q =
        tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (1 / ρ₁) • x) q := fun q hq => by
    have he : fderiv ℝ (fun x : E4 => (1 / ρ₁) • x) q.proj =
        (1 / ρ₁) • ContinuousLinearMap.id ℝ E4 :=
      ((hasFDerivAt_id q.proj).fun_const_smul (1 / ρ₁)).fderiv
    rw [tangentMap_euclidean_apply, tangentMap_euclidean_apply, hΘlin _ hq,
      fderiv_eq_smul_of_eqOn hρ0 hΘlin (hact.differentiable _) hq, he]
  have hconst : ∀ a : Strand k', ContDiff ℝ ∞ fun _ : ℝ => a.point := fun _ => contDiff_const
  have hEc : E.surface.carrier = (fun x : E4 => (1 / ρ₁) • x) '' Mc ∪
      sheetPoints T (fun (a : Strand k') _ => a.point) (Icc (ρ₀ / ρ₁) 1) := by
    rw [← hE.2.1, hDc, image_union, image_congr fun x hx => hΘlin x (hMc x hx), ← himg,
      ← hact.image_sheetPoints]
  have hEf : E.surface.frames =
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / ρ₁) • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / ρ₁) • x) '' Mf ∪
        sheetBases T (fun (a : Strand k') _ => a.point) (Icc (ρ₀ / ρ₁) 1) := by
    rw [← hE.2.2.1, hDf, image_union,
      image_congr (g := Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / ρ₁) • x)
        (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / ρ₁) • x))
        fun p hp => Prod.ext (hΘt p.1 (hMf p hp).1) (hΘt p.2 (hMf p hp).2), ← himg,
      ← hact.image_sheetBases hconst]
  have hEn : E.surface.normal = tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (1 / ρ₁) • x) '' Mn ∪
      sheetVectors T (fun (a : Strand k') _ => a.point) (fun _ _ => Complex.I) (Icc (ρ₀ / ρ₁) 1) := by
    rw [← hE.2.2.2, hDn, image_union, image_congr fun q hq => hΘt q (hMn q hq), ← himg,
      ← hact.image_sheetVectors]
  have hEb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / (2 * ρ₁)) • p :=
    fun p hp => by
    rw [hE.1 () p hp, hD p hp, hΘlin _ (by
      rw [norm_smul]
      norm_num
      linarith [mem_closedBall_zero_iff.1 hp, h₀.1]), smul_smul]
    congr 1
    field_simp
  exact ⟨E, hEb, hEc, hEf, hEn, fun A d v => cabledValue_eq_of_isImageUnder hκ.supported hE _ _⟩

/-- The braid in the outer shell, with the ball of radius `ρ₁`. -/
theorem exists_outerBraid {σ : CablePerm k'} {γ : Strand k' → ℝ → ℂ} (hγ : IsBraidPath σ γ)
    {ρ₁ : ℝ} (h₁ : ρ₁ ∈ Ioo (1 / 2 : ℝ) 1) (hrest : ∀ a, γ a ρ₁ = a.point) :
    ∃ B : Diagram (fun _ : Unit => cable T k') (cable T k'),
      (∀ p ∈ closedBall (0 : E4) 1, (B.ball ()).toFun p = ρ₁ • p) ∧
      (∀ q : TangentBundle (𝓡 4) E4, (q.proj : E4) ∈ closedBall (0 : E4) 1 →
        tangentMap (𝓡 4) (𝓡 4) (B.ball ()).toFun q =
          tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => ρ₁ • x) q) ∧
      B.surface.carrier = sheetPoints T γ (Icc ρ₁ 1) ∧
      B.surface.frames = sheetBases T γ (Icc ρ₁ 1) ∧
      B.surface.normal = sheetVectors T γ (fun _ _ => Complex.I) (Icc ρ₁ 1) ∧
      ∀ (A : Theory.{v} R N) (d : ℤ × ℤ) (v : A.space (cable T k') d),
        cabledValue A B (fun _ => d) (fun _ => v) =
          cableClass A T k' (DirectSum.of (fun p => A.space (cable T k') p) d v) := by
  have hρ1 : 0 < ρ₁ := by linarith [h₁.1]
  obtain ⟨G, G', φ, φ', hφ, hφ', -, -, hGforth⟩ :=
    exists_isRadialChange (a := 1 / 2) (b := ρ₁) ⟨by norm_num, by norm_num⟩ ⟨hρ1, h₁.2⟩
  set I₂ : Set ℝ := Icc (1 / 2 : ℝ) 1 with hI₂
  have hrange : ∀ r ∈ I₂, φ r ∈ I₂ := fun r hr =>
    ⟨by linarith [(hφ.mapsTo hr).1, h₁.1], (hφ.mapsTo hr).2⟩
  have hpath : IsBraidPath σ fun a r => γ a (φ r) := by
    refine ⟨fun a => (hγ.1 a).comp hφ.contDiff_radius, fun a => ⟨?_, ?_⟩,
      fun a r hr => hγ.2.2.1 a _ (hrange r hr),
      fun a b r hr => hγ.2.2.2 a b _ (hrange r hr)⟩
    · simp only [hφ.map_radius, hrest a]
    · simp only [hφ.map_one, (hγ.2.1 a).2]
  obtain ⟨Eb, hEb'⟩ := hpath.exists_isBraidDiagram T
  obtain ⟨B, hB, -⟩ := (isBallIsotopy_of_supportedFamily hφ.supported).exists_image_diagram 1 Eb
  have hφimg : φ '' I₂ = Icc ρ₁ 1 :=
    Subset.antisymm hφ.mapsTo.image_subset fun η hη => ⟨φ' η, hφ'.mapsTo hη, hGforth η hη⟩
  have hactG : ActsOnRays (G 1) φ I₂ :=
    ⟨(hφ.supported.contDiff 1).differentiable (by simp), hφ.contDiff_radius,
      hφ.deriv_pos (by norm_num) (by norm_num) h₁.2,
      fun r hr => hφ.eventually_apply_smul (by linarith [hr.1])⟩
  have hBc : B.surface.carrier = sheetPoints T γ (Icc ρ₁ 1) := by
    rw [← hB.2.1, hEb'.2.1, ← hφimg, ← hactG.image_sheetPoints]
    exact congrArg _ (Set.ext fun _ => mem_strandCylinders_iff)
  have hBf : B.surface.frames = sheetBases T γ (Icc ρ₁ 1) := by
    rw [← hB.2.2.1, hEb'.2.2.1, ← hφimg, ← hactG.image_sheetBases hγ.1]
    rfl
  have hBn : B.surface.normal = sheetVectors T γ (fun _ _ => Complex.I) (Icc ρ₁ 1) := by
    rw [← hB.2.2.2, hEb'.2.2.2, ← hφimg, ← hactG.image_sheetVectors]
    exact congrArg _ (Set.ext fun _ => mem_strandCylinderField_iff)
  have hBb : ∀ p ∈ closedBall (0 : E4) 1, (B.ball ()).toFun p = ρ₁ • p := fun p hp => by
    rw [hB.1 () p hp, hEb'.1 p hp, hφ.apply_of_le _ (by
      rw [norm_smul]
      norm_num
      linarith [mem_closedBall_zero_iff.1 hp]), smul_smul]
    congr 1
    field_simp
  have hBt : ∀ q : TangentBundle (𝓡 4) E4, (q.proj : E4) ∈ closedBall (0 : E4) 1 →
      tangentMap (𝓡 4) (𝓡 4) (B.ball ()).toFun q =
        tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => ρ₁ • x) q := fun q hq => by
    have he : fderiv ℝ (fun x : E4 => ρ₁ • x) q.proj = ρ₁ • ContinuousLinearMap.id ℝ E4 :=
      ((hasFDerivAt_id q.proj).fun_const_smul ρ₁).fderiv
    rw [tangentMap_euclidean_apply, tangentMap_euclidean_apply, hBb _ hq,
      fderiv_eq_smul_of_eqOn one_pos (fun x hx => hBb x (mem_closedBall_zero_iff.2 hx))
        (differentiableAt_ball (B.ball ()) hq) (mem_closedBall_zero_iff.1 hq), he]
  exact ⟨B, hBb, hBt, hBc, hBf, hBn, fun A d v =>
    (cabledValue_eq_of_isImageUnder hφ.supported hB _ _).trans
      (cabledValue_isBraid (b := ⟨σ, _, hpath⟩) hEb'.isBraid d v)⟩

/-- **Peeling a braid off.** -/
theorem cabledValue_eq_of_peel {σ : CablePerm k'} {γ : Strand k' → ℝ → ℂ} (hγ : IsBraidPath σ γ)
    {ρ₀ ρ₁ : ℝ} (h₀ : ρ₀ ∈ Ioo (1 / 2 : ℝ) 1) (h₁ : ρ₁ ∈ Ioo ρ₀ 1)
    (hrest : ∀ a, ∀ r ≤ ρ₁, γ a r = a.point)
    {D C : Diagram (fun _ : Unit => cable T k) (cable T k')} (hD : IsHalfBall (D.ball ()))
    (hC : IsHalfBall (C.ball ())) {Mc : Set E4}
    {Mf : Set (TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4)}
    {Mn : Set (TangentBundle (𝓡 4) E4)} (hMc : ∀ x ∈ Mc, ‖x‖ ≤ ρ₀)
    (hMf : ∀ p ∈ Mf, ‖(p.1.proj : E4)‖ ≤ ρ₀ ∧ ‖(p.2.proj : E4)‖ ≤ ρ₀)
    (hMn : ∀ q ∈ Mn, ‖(q.proj : E4)‖ ≤ ρ₀)
    (hDc : D.surface.carrier = Mc ∪ sheetPoints T (fun (a : Strand k') _ => a.point) (Icc ρ₀ 1))
    (hDf : D.surface.frames = Mf ∪ sheetBases T (fun (a : Strand k') _ => a.point) (Icc ρ₀ 1))
    (hDn : D.surface.normal =
      Mn ∪ sheetVectors T (fun (a : Strand k') _ => a.point) (fun _ _ => Complex.I) (Icc ρ₀ 1))
    (hCc : C.surface.carrier = Mc ∪ sheetPoints T γ (Icc ρ₀ 1))
    (hCf : C.surface.frames = Mf ∪ sheetBases T γ (Icc ρ₀ 1))
    (hCn : C.surface.normal = Mn ∪ sheetVectors T γ (fun _ _ => Complex.I) (Icc ρ₀ 1))
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    cabledValue A C (fun _ => d) (fun _ => v) = cabledValue A D (fun _ => d) (fun _ => v) := by
  have hρ0 : 0 < ρ₀ := by linarith [h₀.1]
  have hρ1 : 0 < ρ₁ := by linarith [h₁.1]
  obtain ⟨E, hEb, hEc, hEf, hEn, hEv⟩ :=
    exists_blownDiagram (R := R) (N := N) h₀ h₁ hD hMc hMf hMn hDc hDf hDn
  obtain ⟨B, hBb, hBt, hBc, hBf, hBn, hBv⟩ := exists_outerBraid (R := R) (N := N) (T := T) hγ
    (ρ₁ := ρ₁) ⟨h₀.1.trans h₁.1, h₁.2⟩ (fun a => hrest a ρ₁ le_rfl)
  have hconst : ∀ a : Strand k', ContDiff ℝ ∞ fun _ : ℝ => a.point := fun _ => contDiff_const
  -- the diagram with the braid is the one inserted into the other
  have hs := actsOnRays_smul hρ1 (Icc (ρ₀ / ρ₁) 1)
  have hscale : (fun r : ℝ => ρ₁ * r) '' Icc (ρ₀ / ρ₁) 1 = Icc ρ₀ ρ₁ := by
    rw [image_mul_left_Icc hρ1.le ((div_le_one hρ1).2 h₁.1.le), mul_one, mul_div_cancel₀ _ hρ1.ne']
  have hlow : ∀ a, EqOn (fun r => γ a (ρ₁ * r)) (fun _ : ℝ => a.point) (Icc (ρ₀ / ρ₁) 1) :=
    fun a r hr => hrest a _ (mul_le_of_le_one_right hρ1.le hr.2)
  have hsplit : Icc ρ₀ 1 = Icc ρ₁ 1 ∪ Icc ρ₀ ρ₁ := by
    rw [union_comm, Icc_union_Icc_eq_Icc h₁.1.le h₁.2.le]
  have hback : ∀ x : E4, ρ₁ • ((1 / ρ₁) • x) = x := fun x => by
    rw [smul_smul, mul_one_div_cancel hρ1.ne', one_smul]
  have hsm : ∀ (c : ℝ) (y : E4), fderiv ℝ (fun x : E4 => c • x) y =
      c • ContinuousLinearMap.id ℝ E4 := fun c y =>
    ((hasFDerivAt_id y).fun_const_smul c).fderiv
  have htid : ∀ q : TangentBundle (𝓡 4) E4, tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => ρ₁ • x)
      (tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (1 / ρ₁) • x) q) = q := fun q => by
    rw [tangentMap_euclidean_apply, tangentMap_euclidean_apply, hsm, hsm]
    exact Bundle.TotalSpace.ext (hback _) (heq_of_eq (hback _))
  have hunion : Surface.IsUnionAlong (B.ball ()) B.surface E.surface C.surface := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hCc, hBc, image_congr fun p hp => hBb p (E.carrier_subset' hp), hEc, image_union,
        image_image, hsplit, sheetPoints_union,
        ← sheetPoints_congr (γ := fun a r => γ a (ρ₁ * r)) hlow, hs.image_sheetPoints, hscale]
      simp only [hback, image_id']
      rw [union_left_comm, union_comm Mc]
    · rw [hCf, hBf, image_congr (g := Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => ρ₁ • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => ρ₁ • x)) fun q hq => Prod.ext
        (hBt q.1 (E.carrier_subset' (E.surface.proj_mem_carrier_of_mem_frames hq).1))
        (hBt q.2 (E.carrier_subset' (E.surface.proj_mem_carrier_of_mem_frames hq).2)), hEf,
        image_union, image_image, hsplit, sheetBases_union,
        ← sheetBases_congr (γ := fun a r => γ a (ρ₁ * r)) (uniqueDiffOn_Icc
          ((div_lt_one hρ1).2 h₁.1)) (fun a => (hγ.1 a).comp (contDiff_const.mul contDiff_id))
          hconst hlow, hs.image_sheetBases hγ.1, hscale]
      simp only [Prod.map, htid, Prod.mk.eta, image_id']
      rw [union_left_comm, union_comm Mf]
    · rw [hCn, hBn, image_congr fun q hq => hBt q (E.carrier_subset'
        (E.surface.proj_mem_carrier_of_mem_normal hq)), hEn, image_union, image_image, hsplit,
        sheetVectors_union,
        ← sheetVectors_congr (γ := fun a r => γ a (ρ₁ * r))
          (V := fun (_ : Strand k') (_ : ℝ) => Complex.I) hlow (fun _ _ _ => rfl),
        hs.image_sheetVectors (γ := γ) (V := fun _ _ => Complex.I), hscale]
      simp only [htid, image_id']
      rw [union_left_comm, union_comm Mn]
  have hins : ∀ j, ∀ p ∈ closedBall (0 : E4) 1,
      (C.ball j).toFun p = (B.ball ()).toFun ((E.ball j).toFun p) := fun _ p hp => by
    rw [hBb _ (ball_subset_closedBall (E.image_subset' _ (mem_image_of_mem _ hp))), hEb p hp,
      hC p hp, smul_smul]
    congr 1
    field_simp
  rw [cabledValue_of_oneBall E B C hins hunion, hBv, ← cabledValue_eq E, hEv]

end Lasagna.TwistModel

end
