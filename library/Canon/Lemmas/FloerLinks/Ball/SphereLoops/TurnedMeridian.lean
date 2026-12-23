/-
The turns of an arc have the value one exactly when the meridians of its component have.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.IsotopySegment
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.MeridianInvariance
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PolarStage

/-!
# Turned arcs and meridians

A full turn of an arc of a link in space is, in the sphere, a loop of links seen from the pole.
The stages of the arc deform it to a link at rest seen from a point that runs once round the
component, near the point at the pole; so the values forget the turn exactly when they forget the
meridians of the component.

## Main results

* `FloerLinks.SphereLoops.map_eq_id_iff_meridiansForgotten`.
-/

open scoped Manifold ContDiff Topology Real
open Knot Metric Set Filter CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}

/-- The two sides of a square of loops are forgotten together. -/
theorem forgotten_square_iff {Q : ℝ × ℝ → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q)
    (hloop : ∀ x, Q (x, 1) = Q (x, 0)) :
    (Forgotten Ψ fun u => Q (0, u)) ↔ Forgotten Ψ fun u => Q (1, u) := by
  refine ⟨fun h => ?_, forgotten_of_square hQ hloop⟩
  have hw : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1, z.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  simpa using forgotten_of_square (Ψ := Ψ) (hQ.comp hw) (fun x => hloop (1 - x))
    (by simpa using h)

/-- A centred circle round a point of a link at rest in the fixed great circle near the pole is
forgotten exactly when the meridians there are. -/
theorem circleForgotten_iff_meridiansForgotten {K : Link (𝓡 3) S₃ n} {i : Fin n} {θ c : ℝ}
    (hc : c ≠ 0) (hθ : K i θ = Lasagna.Pole.pole)
    (hplane : ∀ j t, 0 < (K j t : E₄) 3 → (K j t : E₄) 0 = 0 ∧ (K j t : E₄) 1 = 0) :
    CircleForgotten Ψ K (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 4) c) (EuclideanSpace.single (1 : Fin 4) c) ↔
      MeridiansForgotten Ψ K i θ := by
  set p : E₄ := EuclideanSpace.single (3 : Fin 4) (1 : ℝ) with hpdef
  set e₁ : E₄ := EuclideanSpace.single (0 : Fin 4) c with h1def
  set e₂ : E₄ := EuclideanSpace.single (1 : Fin 4) c with h2def
  have hp : (K i θ : E₄) = p := congrArg Subtype.val hθ
  have hX : ContDiff ℝ ∞ fun t => (K i t : E₄) :=
    ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff i)).contDiff
  set v := deriv (fun t => (K i t : E₄)) θ with hv
  have hvd : HasDerivAt (fun t => (K i t : E₄)) v θ :=
    (hX.differentiable (by simp) θ).hasDerivAt
  have hm : ∀ m, deriv (fun t => (K i t : E₄) m) θ = v m := fun m =>
    ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt θ hvd).deriv
  have hnear : ∀ᶠ t in 𝓝 θ, 0 < (K i t : E₄) 3 :=
    (contDiff_euclidean.1 hX 3).continuous.continuousAt.eventually (Ioi_mem_nhds (by
      show (0 : ℝ) < (K i θ : E₄) 3
      rw [hp]; simp [hpdef]))
  have hv0 : v 0 = 0 := by
    have e : (fun t => (K i t : E₄) 0) =ᶠ[𝓝 θ] fun _ => 0 :=
      hnear.mono fun t ht => (hplane i t ht).1
    rw [← hm, e.deriv_eq, deriv_const]
  have hv1 : v 1 = 0 := by
    have e : (fun t => (K i t : E₄) 1) =ᶠ[𝓝 θ] fun _ => 0 :=
      hnear.mono fun t ht => (hplane i t ht).2
    rw [← hm, e.deriv_eq, deriv_const]
  have hv3 : v 3 = 0 := by
    rw [← hm]
    refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => ?_)
    show (K i t : E₄) 3 ≤ (K i θ : E₄) 3
    rw [hp]
    have h := PiLp.norm_apply_le (K i t : E₄) 3
    rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at h
    simpa [hpdef] using (abs_le.1 h).2
  have hvne : v ≠ 0 := Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    ((K.contMDiff i).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero i θ)
  have hli : LinearIndependent ℝ ![(K i θ : E₄), v, e₁, e₂] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hp] at hg
    have c0 := congrArg (fun w : E₄ => w 0) hg
    have c1 := congrArg (fun w : E₄ => w 1) hg
    have c3 := congrArg (fun w : E₄ => w 3) hg
    simp [hpdef, h1def, h2def, hv0, hv1, hv3, hc] at c0 c1 c3
    rw [c0, c1, c3] at hg
    have g1 : g 1 = 0 := by simpa [hvne] using hg
    intro m
    fin_cases m <;> assumption
  -- circles of all radii up to the given one
  have hoff : ∀ r : ℝ, r ≠ 0 → CircleOff K p (r • e₁) (r • e₂) := by
    intro r hr u
    set w := p + circleDir (r • e₁) (r • e₂) u
    have w3 : w 3 = 1 := by simp [w, circleDir, hpdef, h1def, h2def]
    have w0 : w 0 = r * c * Real.cos (2 * π * u) := by
      simp [w, circleDir, hpdef, h1def, h2def]; ring
    have w1 : w 1 = r * c * Real.sin (2 * π * u) := by
      simp [w, circleDir, hpdef, h1def, h2def]; ring
    have hw : w ≠ 0 := fun z => by rw [z] at w3; simp at w3
    refine ⟨hw, fun j t e => ?_⟩
    have hn : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
    obtain ⟨z0, z1⟩ := hplane j t (by rw [e, PiLp.smul_apply, w3]; simpa using hn)
    rw [e, PiLp.smul_apply, smul_eq_mul] at z0 z1
    rw [w0] at z0
    rw [w1] at z1
    simp [hn.ne', hr, hc] at z0 z1
    have := Real.sin_sq_add_cos_sq (2 * π * u)
    rw [z0, z1] at this
    norm_num at this
  have hstep : ∀ r : ℝ, 0 < r →
      (CircleForgotten Ψ K p e₁ e₂ ↔ CircleForgotten Ψ K (K i θ) (r • e₁) (r • e₂)) := by
    intro r hr
    have hl : ContDiff ℝ ∞ fun x : ℝ => 1 - x + x * r :=
      (contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)
    have := circleForgotten_congr (Ψ := Ψ) (U := fun _ : ℝ => K)
      (fun j => (K.contMDiff j).comp contMDiff_snd) (p := fun _ => p) contDiff_const
      (hl.smul (contDiff_const (c := e₁))) (hl.smul (contDiff_const (c := e₂)))
      fun x hx => hoff (1 - x + x * r) fun z => by nlinarith [hx.1, hx.2, mul_nonneg hx.1 hr.le]
    simpa [hp] using this
  constructor
  · intro h
    exact MeridiansForgotten.of_frame hli
      (eventually_mem_nhdsWithin.mono fun r hr => (hstep r hr).1 h)
  · intro h
    obtain ⟨r, hr, hr0⟩ := ((h e₁ e₂ hli).and eventually_mem_nhdsWithin).exists
    exact (hstep r hr0).2 hr

/-- **A turned arc and the meridians of its component.** -/
theorem map_eq_id_iff_meridiansForgotten {L : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}
    (hL : IsTurnedArc L i a b) (f : Link.Isotopy L L) (hfix : FixesOffArc f i a b)
    (hturn : ∀ t, ∀ θ ∈ Icc a b,
      f.toFun t i θ = Lasagna.axisTurn (2 * π * Link.Isotopy.profile t) (L i θ)) (θ : ℝ) :
    Ψ.map f = 𝟙 _ ↔ MeridiansForgotten Ψ L.toSphere i θ := by
  obtain ⟨ξ, s, hP⟩ := exists_isPlanarArc hL f hfix hturn
  obtain ⟨δ, γ, g⟩ := hP.exists_isFallenAngle
  obtain ⟨U, hU, hUoff, hU0, hU1, hUloop, hUpole⟩ := hP.exists_firstStage g
  obtain ⟨V, hV, hVoff, hV0, hVloop, hVrest, hVmiss, hVplane, θm, -, hVm⟩ :=
    hP.exists_polarStage g
  have hU00 : U (0, 0) = L.toSphere := eq_of_arc (i := i) (a := a) (b := b)
    (fun j t ht => hUoff _ j t ht) fun t ht => Subtype.ext (by
      rw [hU0 0 t ht]
      ext m
      obtain ⟨e0, e1⟩ := hP.plane t ht
      rw [Link.toSphere_apply] at e0 e1
      fin_cases m <;> simp [e0, e1])
  have hUf : ∀ t, (f.toFun t).toSphere = U (0, Link.Isotopy.profile t) := fun t =>
    eq_of_arc (i := i) (a := a) (b := b) (fun j x hx => by
      rw [hUoff _ j x hx, Link.toSphere_apply, Link.toSphere_apply, hfix t j x hx])
      fun x hx => Subtype.ext (by
        rw [hU0 _ x hx, Link.toSphere_apply, hturn t x hx,
          stereoInv_axisTurn _ (hL.plane x hx)]
        ext m
        obtain ⟨e0, -⟩ := hP.plane x hx
        rw [Link.toSphere_apply] at e0
        fin_cases m <;> simp [e0])
  have hUV : ∀ u, U (1, u) = V (0, u) := fun u => eq_of_arc (i := i) (a := a) (b := b)
    (fun j t ht => by rw [hUoff _ j t ht, hVoff _ j t ht])
    fun t ht => Subtype.ext (by rw [hU1 u t ht, hV0 u t ht])
  -- the first stage, seen from the pole
  obtain ⟨Q, hQ, hQv⟩ := exists_seen_family hU (w := fun _ : ℝ × ℝ => Lasagna.Pole.pole)
    contMDiff_const hUpole
  have hQloop : ∀ x, Q (x, 1) = Q (x, 0) := fun x =>
    (hQv (x, 1)).unique (by rw [hUloop x]; exact hQv (x, 0))
  have hfQ : ∀ t, f.toFun t = Q (0, Link.Isotopy.profile t) := fun t =>
    SeenAt.unique (seenAt_pole _) (by rw [hUf t]; exact hQv _)
  have h0 : f.toFun 0 = L := by
    obtain ⟨ε, hε, hs⟩ := f.start'
    exact hs 0 hε
  have p0 : Link.Isotopy.profile 0 = 0 := Link.Isotopy.profile_of_le (by norm_num)
  have p1 : Link.Isotopy.profile 1 = 1 := Link.Isotopy.profile_of_ge (by norm_num)
  have hQ0 : Q (0, 0) = L := by rw [← h0, hfQ 0, p0]
  have hQ1 : Q (0, 1) = L := by rw [hQloop, hQ0]
  have h1 : f.toFun 1 = L := by rw [hfQ 1, p1, hQ1]
  have hmap : Ψ.map f = Ψ.segTo hQ (0, 0) (0, 1) hQ0 hQ1 := by
    rw [Ball.map_eq_segTo f h0 h1]
    exact Ball.segTo_reparam (Ψ := Ψ) hQ _
      (contDiff_const.prodMk Link.Isotopy.contDiff_profile) hfQ (by rw [p0]) (by rw [p1]) hQ0 hQ1
      h0 h1
  have hy : ∀ x : ℝ, ContDiff ℝ ∞ fun y : ℝ => (x, y) := fun x =>
    contDiff_const.prodMk contDiff_id
  have A : Ψ.map f = 𝟙 _ ↔ Forgotten Ψ fun u => Q (0, u) := by
    rw [hmap]
    constructor
    · intro h hQ' M hM hM'
      obtain rfl : M = L := hM.symm.trans hQ0
      rw [Ball.segTo_reparam (Ψ := Ψ) hQ hQ' (hy 0) (fun _ => rfl) rfl rfl hQ0 hQ1 hM hM', h]
    · intro h
      rw [← Ball.segTo_reparam (Ψ := Ψ) hQ (hQ.comp (hy 0)) (hy 0) (fun _ => rfl) rfl rfl hQ0 hQ1
        hQ0 hQ1]
      exact h _ hQ0 hQ1
  -- the second stage, seen from the moving point
  set c := expNegInvGlue 1
  have hc : 0 < c := expNegInvGlue.pos_of_pos one_pos
  let T : ℝ × ℝ → E₄ := fun p => turnedVec p.2 (-(Real.smoothTransition p.1 * c)) 0 1
  have hT : ContDiff ℝ ∞ T := by
    have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(Real.smoothTransition p.1 * c) :=
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).neg
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π * p.2 := contDiff_const.mul contDiff_snd
    rw [contDiff_euclidean]
    intro m
    fin_cases m
    · exact hr.mul (Real.contDiff_cos.comp hu)
    · exact hr.mul (Real.contDiff_sin.comp hu)
    · exact contDiff_const
    · exact contDiff_const
  have hT0 : ∀ p, T p ≠ 0 := fun p z =>
    one_ne_zero (congrArg (fun w : E₄ => w 3) z : (1 : ℝ) = 0)
  have hmem : ∀ p, ‖T p‖⁻¹ • T p ∈ sphere (0 : E₄) 1 := fun p =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hT0 p))
  let w : ℝ × ℝ → S₃ := fun p => ⟨‖T p‖⁻¹ • T p, hmem p⟩
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ w :=
    (((hT.norm ℝ hT0).inv fun p => norm_ne_zero_iff.2 (hT0 p)).smul hT).contMDiff
      |>.codRestrict_sphere hmem
  obtain ⟨Q', hQ', hQ'v⟩ := exists_seen_family hV hw fun p j t e =>
    hVmiss p j t (congrArg Subtype.val e)
  have hw1 : ∀ x, w (x, 1) = w (x, 0) := fun x => Subtype.ext (by simp [w, T, turnedVec_one])
  have hQ'loop : ∀ x, Q' (x, 1) = Q' (x, 0) := fun x =>
    (hQ'v (x, 1)).unique (by rw [hVloop x, hw1 x]; exact hQ'v (x, 0))
  have hjoin : (fun u => Q (1, u)) = fun u => Q' (0, u) := funext fun u => by
    refine (hQv (1, u)).unique ?_
    have hpv : turnedVec u 0 0 1 = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
      ext m
      fin_cases m <;> simp
    have : w (0, u) = Lasagna.Pole.pole := Subtype.ext (by
      simp [w, T, Real.smoothTransition.zero, hpv, Lasagna.Pole.pole])
    rw [hUV, ← this]
    exact hQ'v (0, u)
  have hcirc : ∀ u, EuclideanSpace.single (3 : Fin 4) (1 : ℝ) +
      circleDir (EuclideanSpace.single (0 : Fin 4) (-c)) (EuclideanSpace.single (1 : Fin 4) (-c)) u =
      T (1, u) := fun u => by
    ext m
    fin_cases m <;> simp [circleDir, T, Real.smoothTransition.one, mul_comm]
  have B : (Forgotten Ψ fun u => Q' (1, u)) ↔
      CircleForgotten Ψ (V (1, 0)) (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 4) (-c)) (EuclideanSpace.single (1 : Fin 4) (-c)) := by
    constructor
    · intro h R hR
      have : R = fun u => Q' (1, u) := funext fun u => by
        obtain ⟨v, hv, hs⟩ := hR u
        have hv' : v = w (1, u) := Subtype.ext (by rw [hv, hcirc])
        exact hs.unique (by rw [hv', ← hVrest u]; exact hQ'v (1, u))
      rw [this]
      exact h
    · exact fun h => h _ fun u =>
        ⟨w (1, u), by rw [hcirc], by rw [← hVrest u]; exact hQ'v (1, u)⟩
  -- back along the stages and along the component
  have hline : ∀ {W : ℝ × ℝ → Link (𝓡 3) S₃ n}, Link.IsLinkFamily W →
      Link.IsLinkFamily fun x => W (x, 0) := fun hW =>
    hW.comp (contDiff_id.prodMk contDiff_const)
  have C1 := meridiansForgotten_congr (Ψ := Ψ) (hline hV) (i := i) (θ := fun _ => θm)
    contDiff_const
  have C2 := meridiansForgotten_congr (Ψ := Ψ) (hline hU) (i := i) (θ := fun _ => θm)
    contDiff_const
  have C3 := meridiansForgotten_congr (Ψ := Ψ) (U := fun _ : ℝ => L.toSphere)
    (fun j => (L.toSphere.contMDiff j).comp contMDiff_snd) (i := i)
    (θ := fun x : ℝ => θ + x * (θm - θ)) (contDiff_const.add (contDiff_id.mul contDiff_const))
  simp only [hU00, hUV] at C2
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at C3
  rw [A, forgotten_square_iff hQ hQloop, hjoin, forgotten_square_iff hQ' hQ'loop, B,
    circleForgotten_iff_meridiansForgotten (neg_ne_zero.2 hc.ne') hVm hVplane, ← C1, ← C2, ← C3]

end FloerLinks.SphereLoops

end
