/-
The sign character off a capping surface with rays, on the meridians of the link.
-/
import Canon.Lemmas.FurtherNotions.SpinSurface.MeridianCharacter
import Canon.Lemmas.FurtherNotions.SpinSurface.SeamChart

/-!
# The sign of the meridians of a link

Let a surface `S` in the ball be bounded by some of the components of a link in the 3-sphere, and
continue it by the rays from these components to infinity.  A cocycle with values `±1` on the paths
of `ℝ⁴` off this surface, which has the value `-1` on loops arbitrarily near every point of the
surface, has the value `-1` on the meridians of these components and the value `1` on those of the
other components.  The same holds for the meridians shrunk a little into the ball.

## Main results

* `FurtherNotions.SpinSurface.eventually_apply_fibre`: the values on the closed curves in the fibres of
  a tube.
* `FurtherNotions.SpinSurface.eventually_apply_meridian`: the values on the meridians.
-/

open scoped Manifold
open Metric Set Topology unitInterval VanKampen

namespace FurtherNotions.SpinSurface

/-- A cocycle with values in a commutative group has the same value on freely homotopic loops. -/
theorem eq_of_freeHomotopy {X H : Type*} [TopologicalSpace X] [CommGroup H] {s : Set X}
    {Φ : ∀ a b : X, Path a b → H} (hΦ : IsCocycleOn s Φ) (F : C(I × I, X)) (hF : ∀ z, F z ∈ s)
    (hloop : ∀ x, F (x, 0) = F (x, 1)) {a b : X} (p : Path a a) (q : Path b b)
    (hp : ∀ t, p t = F (0, t)) (hq : ∀ t, q t = F (1, t)) : Φ _ _ p = Φ _ _ q := by
  have h := hΦ.rectangle F (s := 0) (s' := 1) (t := 0) (t' := 1) zero_le_one zero_le_one
    fun z _ => hF z
  rw [congr_of_forall_eq Φ (vEdge F 0 1 1) (vEdge F 0 1 0) fun x => (hloop _).symm, mul_comm,
    mul_left_cancel_iff] at h
  have h1 : ∀ (x : I) (t : I), hEdge F x 0 1 t = F (x, t) := fun x t =>
    congrArg (fun u => F (x, u)) (Icc.convexComb_zero_one t)
  rw [congr_of_forall_eq Φ p (hEdge F 0 0 1) fun t => (hp t).trans (h1 0 t).symm, h]
  exact congr_of_forall_eq Φ _ q fun t => (h1 1 t).trans (hq t).symm

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {C : Finset (Fin m)} {S : Set (EuclideanSpace ℝ (Fin 4))}
  {Φ : ∀ a b : EuclideanSpace ℝ (Fin 4), Path a b → ℤˣ}

/-- Outside the ball the surface with the rays meets the fibres of a tube in their centres. -/
theorem smul_tube_mem_raySurface_iff (hS : IsCappingSurface L C S) (T : Knot.Tube L) {k : Fin m}
    {s r : ℝ} (hr : 1 ≤ r) {w : ℂ} :
    r • (T k (s, w) : EuclideanSpace ℝ (Fin 4)) ∈ raySurface S ↔ k ∈ C ∧ w = 0 := by
  rw [smul_mem_raySurface_iff (norm_eq_of_mem_sphere _) hr, apply_mem_cappingSurface_iff hS T]

/-- Outside the ball a closed curve in a fibre of the tube has the sign of its winding number about
the centre, if the component belongs to the surface. -/
theorem apply_fibre_two (hS : IsCappingSurface L C S) (T : Knot.Tube L)
    (hΦ : IsCocycleOn (univ \ raySurface S) Φ)
    (h : ∀ x ∈ raySurface S, TwistsAt (raySurface S) Φ x) (k : Fin m) (s : ℝ)
    {w : ℂ} (γ : Path w w) (hγ : ∀ t, γ t ≠ 0) {a : EuclideanSpace ℝ (Fin 4)} (p : Path a a)
    (hp : ∀ t, p t = (2 : ℝ) • (T k (s, γ t) : EuclideanSpace ℝ (Fin 4))) :
    Φ _ _ p = if k ∈ C then planeSign _ _ γ else 1 := by
  split_ifs with hk
  · -- coordinates about the ray of a point of the component
    obtain ⟨β, hβ, hβi, hβ0, hβε⟩ := exists_shrink ℝ one_pos
    let ψ : ℂ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q =>
      (2 + β q.2.2) • (T k (s + β q.2.1, q.1) : EuclideanSpace ℝ (Fin 4))
    have hψ : Continuous ψ := (by fun_prop : Continuous fun q : ℂ × ℝ × ℝ => 2 + β q.2.2).smul
      (continuous_subtype_val.comp ((T.continuous k).comp (by fun_prop)))
    have hβ1 : ∀ x, -1 < β x ∧ β x < 1 := fun x => abs_lt.1 (hβε x)
    have hψi : Function.Injective ψ := fun q q' hq => by
      have hπ : ∀ x, |β x| < Real.pi := fun x => (hβε x).trans (by linarith [Real.pi_gt_three])
      obtain ⟨h1, h2, h3⟩ := eq_of_smul_tube_eq T (by linarith [(hβ1 q.2.2).1])
        (by linarith [(hβ1 q'.2.2).1]) (hπ _) (hπ _) hq
      exact Prod.ext h2 (Prod.ext (hβi h3) (hβi (add_left_cancel h1)))
    have hψS : ∀ q, ψ q ∈ raySurface S ↔ q.1 = 0 := fun q => by
      rw [smul_tube_mem_raySurface_iff hS T (by linarith [(hβ1 q.2.2).1]), and_iff_right hk]
    have hemb := isOpenEmbedding_of_injective (𝓡 4) hψ hψi
    let j : C(ℂ, ℂ × ℝ × ℝ) := ⟨fun z => (z, 0), by fun_prop⟩
    obtain ⟨n, hn⟩ := exists_zpow_circleLoop (γ.map j.continuous) hγ
    have hx : ψ 0 ∈ raySurface S := (hψS 0).2 rfl
    have h1 := hn _ (hΦ.comap_of_mapsTo hψ fun q hq => ⟨mem_univ _, fun h => hq ((hψS q).1 h)⟩)
    have h2 := hn _ (isCocycleOn_planeSign.comap_of_mapsTo continuous_fst fun q hq => hq)
    rw [(h _ hx).apply_circleLoop hemb hψS (hΦ.mono fun y hy => ⟨mem_univ y, hy.2⟩) ⟨0, rfl⟩
      one_pos 0, ← planeSign_circleLoop (E := ℝ × ℝ) one_pos 0, ← h2] at h1
    refine (congr_of_forall_eq Φ p _ fun t => ?_).trans (h1.trans
      (congr_of_forall_eq planeSign _ γ fun t => rfl))
    rw [hp]
    simp [ψ, j, hβ0]
  · -- the fibre misses the surface
    let g : C(ℂ, EuclideanSpace ℝ (Fin 4)) :=
      ⟨fun z => (2 : ℝ) • (T k (s, z) : EuclideanSpace ℝ (Fin 4)), (continuous_subtype_val.comp
        ((T.continuous k).comp (Continuous.prodMk_right s))).const_smul (2 : ℝ)⟩
    have hg : ∀ z, g z ∈ univ \ raySurface S := fun z =>
      ⟨mem_univ _, fun hz => hk ((smul_tube_mem_raySurface_iff hS T one_le_two).1 hz).1⟩
    rw [congr_of_forall_eq Φ p (γ.map g.continuous) hp, hΦ.map_eq g hg γ (Path.refl w)]
    exact hΦ.of_forall_eq_const (hg w) _ fun t => rfl

/-- **The sign of the closed curves in the fibres.**  Off the surface with the rays, a cocycle that
twists at every point of the surface has the sign of the winding number on the closed curves in the
fibres of a component that belongs to the surface, and the value `1` on those of the other
components; also after a small dilatation. -/
theorem eventually_apply_fibre (hS : IsCappingSurface L C S) (T : Knot.Tube L)
    (hΦ : IsCocycleOn (univ \ raySurface S) Φ)
    (h : ∀ x ∈ raySurface S, TwistsAt (raySurface S) Φ x) (k : Fin m) (s : ℝ)
    {w : ℂ} (γ : Path w w) (hγ : ∀ t, γ t ≠ 0) :
    ∀ᶠ r in 𝓝 (1 : ℝ), ∀ {a : EuclideanSpace ℝ (Fin 4)} (p : Path a a),
      (∀ t, p t = r • (T k (s, γ t) : EuclideanSpace ℝ (Fin 4))) →
        Φ _ _ p = if k ∈ C then planeSign _ _ γ else 1 := by
  let g : C(ℝ × I, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun z => z.1 • (T k (s, γ z.2) : EuclideanSpace ℝ (Fin 4)), continuous_fst.smul
      (continuous_subtype_val.comp ((T.continuous k).comp (by fun_prop)))⟩
  have hg : ∀ r : ℝ, 1 ≤ r → ∀ t, g (r, t) ∉ raySurface S := fun r hr t hz =>
    hγ t ((smul_tube_mem_raySurface_iff hS T hr).1 hz).2
  have hopen : IsOpen {z | g z ∉ raySurface S} :=
    (isClosed_raySurface hS.isCompact.isClosed).isOpen_compl.preimage g.continuous
  have hnear : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ t, g (r, t) ∉ raySurface S := by
    have h1 := isCompact_univ.eventually_forall_of_forall_eventually (K := (univ : Set I))
      (x₀ := (1 : ℝ)) (P := fun r t => g (r, t) ∉ raySurface S)
      fun t _ => hopen.mem_nhds (hg 1 le_rfl t)
    simpa using h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  filter_upwards [Metric.ball_mem_nhds 1 hε] with r hr a p hp
  have hseg : ∀ x : I, ∀ t, g (r + x * (2 - r), t) ∉ raySurface S := fun x t => by
    rcases le_total 1 (r + x * (2 - r)) with h1 | h1
    · exact hg _ h1 t
    · refine hball _ ?_ t
      rw [Real.ball_eq_Ioo] at hr ⊢
      constructor <;> nlinarith [hr.1, hr.2, x.2.1, x.2.2]
  let F : C(I × I, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun z => g (r + z.1 * (2 - r), z.2), g.continuous.comp (by fun_prop)⟩
  let q : Path (g (2, 0)) (g (2, 0)) :=
    { toFun := fun t => g (2, t)
      continuous_toFun := g.continuous.comp (by fun_prop)
      source' := rfl
      target' := by simp [g] }
  rw [eq_of_freeHomotopy hΦ F (fun z => ⟨mem_univ _, hseg z.1 z.2⟩) (fun x => by simp [F, g]) p q
    (fun t => by simp [hp, F, g]) (fun t => by simp [q, F])]
  exact apply_fibre_two hS T hΦ h k s γ hγ q fun t => rfl

/-- **The sign of the meridians.**  Off the surface with the rays, a cocycle that twists at every
point of the surface has the value `-1` on the meridians of the components that belong to the
surface and the value `1` on those of the other components; also after a small dilatation. -/
theorem eventually_apply_meridian (hS : IsCappingSurface L C S) (T : Knot.Tube L)
    (hΦ : IsCocycleOn (univ \ raySurface S) Φ)
    (h : ∀ x ∈ raySurface S, TwistsAt (raySurface S) Φ x) (k : Fin m) :
    ∀ᶠ r in 𝓝 (1 : ℝ), ∀ {a : EuclideanSpace ℝ (Fin 4)} (p : Path a a),
      (∀ t : I, p t = r • (T.positiveMeridian k (Circle.exp (2 * Real.pi * t)) :
        EuclideanSpace ℝ (Fin 4))) → Φ _ _ p = if k ∈ C then -1 else 1 := by
  have hc : ∀ t : I, circleLoop 2 (0 : ℝ) t = (2 * (Circle.exp (2 * Real.pi * t) : ℂ), 0) :=
    fun t => by
      rw [circleLoop_apply, Circle.coe_exp]
      push_cast
      rfl
  let γ : Path ((2 : ℝ) : ℂ) (2 : ℝ) := (circleLoop 2 (0 : ℝ)).map continuous_fst
  have hγ : ∀ t, γ t ≠ 0 := circleLoop_fst_ne_zero two_pos (0 : ℝ)
  have hsign : planeSign _ _ γ = -1 := planeSign_circleLoop two_pos (0 : ℝ)
  filter_upwards [eventually_apply_fibre hS T hΦ h k 0 γ hγ,
    eventually_apply_fibre hS T hΦ h k 0 γ.symm fun t => hγ _] with r h1 h2 a p hp
  simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk] at hp
  split_ifs at hp
  · rw [← hsign]
    exact h1 p fun t => by rw [hp, show γ t = _ from congrArg Prod.fst (hc t)]
  · rw [← Int.units_inv_eq_self (-1), ← hsign, ← isCocycleOn_planeSign.symm γ hγ]
    refine h2 p fun t => ?_
    rw [hp, show γ.symm t = _ from congrArg Prod.fst (hc (unitInterval.symm t)),
      unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div,
      Circle.coe_inv_eq_conj]

end FurtherNotions.SpinSurface
