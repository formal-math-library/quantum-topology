/-
Every transvection of even square along an exchanged sphere is induced by a diffeomorphism.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologySweep
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SweepClass

/-!
# Transvections along an exchanged sphere

Sweeping the circle of an exchange round a spherical class brings a thin tube back as itself or
as its twist.  In the first case the transvection of the class is induced on the other side and
the class has even square.  As two twisted returns compose to an untwisted one, the second case
happens only for classes of odd square once one class has odd square.

## Main results

* `HandleCalculus.Wall.IsExchange.exists_eichler`: the realisation.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {M N : ClosedFour} {T : CircleModel → M.carrier} {F : SphereModel → N.carrier}
  {h : M.carrier → N.carrier}

/-- In the span of the sphere every class is a multiple of one which pairs to one with some
class. -/
theorem IsSphereTube.exists_eq_smul (hF : IsSphereTube N F)
    {Q : LinearMap.BilinForm ℤ (H₂ N.carrier)} {γ : H₂ S2} (hγ : ∀ x, ∃ n : ℤ, x = n • γ)
    {f z y : H₂ N.carrier} (hf : f ∈ LinearMap.range (push₂ hF.coreMap)) (hz : Q f z = 1)
    (hy : y ∈ LinearMap.range (push₂ hF.coreMap)) : ∃ n : ℤ, y = n • f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨m, rfl⟩ := hγ a
  obtain ⟨n, rfl⟩ := hγ b
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hz
  refine ⟨n * m, ?_⟩
  rw [map_zsmul, map_zsmul, smul_smul, mul_assoc]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hz with h | h <;> simp [h]

/-- The formula of a transvection with the vector moved along the isotropic one. -/
private theorem transvection_formula {V : Type*} [AddCommGroup V] (y f x : V) (a b k n : ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    y + (ε * a) • (x + n • f) - (b + n * a) • (ε • f) - (k * (ε * a)) • (ε • f) =
      y + ε • (a • x - b • f) - (k * a) • f := by
  rcases hε with rfl | rfl <;> module

/-- The transvection of the opposite vector undoes one. -/
private theorem transvection_inverse {V : Type*} [AddCommGroup V] (y f x : V) (a b k : ℤ) :
    (y + (a • x - b • f) - (k * a) • f) + (-1 : ℤ) • (a • x - (b + 2 * k * a) • f) -
      (k * a) • f = y := by
  module

/-- The transvection of a fixed tube: a positive diffeomorphism homotopic to the identity which
fixes a tube of the circle makes the transvection of the class it sweeps. -/
theorem IsExchange.exists_eichler_of_fixed
    (e : IsExchange M N T F h) (hH : Subsingleton (integralH1 ↥(sphereCore F)ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ N.carrier)} (hQ : IsHomologyIntersectionForm N.orientation Q)
    {γ : H₂ S2} (hγ : ∀ x, ∃ n : ℤ, x = n • γ) {f z : H₂ N.carrier}
    (hf : f ∈ LinearMap.range (push₂ e.sphereTube.coreMap)) (hz : Q f z = 1)
    {A : C(I × R2, M.carrier)}
    (hA : ∀ (t : I) θ, A (t, circleVector θ) = T ((t : ℝ) • twistPole, θ))
    (hA' : ∀ t : I, (t : ℝ) ≠ 0 → ∀ v, A (t, v) ∉ circleCore T)
    {r₀ : C(↥(sphereCore F)ᶜ, M.carrier)}
    (hr₀ : ∀ z, ∀ hz : h z ∈ (sphereCore F)ᶜ, z ∉ circleCore T → r₀ ⟨h z, hz⟩ = z)
    {v₀ : R2} (hv₀ : v₀ ≠ 0)
    (hker : LinearMap.ker (push₂ r₀) = LinearMap.range (push₂ (e.sphereTube.parallel hv₀)))
    (G : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier) (hG : M.orientation.Preserves M.orientation G)
    (hGi : ContinuousMap.Homotopic (⟨G, G.continuous⟩ : C(M.carrier, M.carrier))
      (ContinuousMap.id M.carrier))
    {r : ℝ} (hr : 0 < r) (hGT : ∀ p : CircleModel, ‖p.1‖ < r → G (T p) = T p)
    (hGD : ∀ v, ‖v‖ = 1 → A.comp ⟨fun v => (0, v), by fun_prop⟩ v =
      (⟨G, G.continuous⟩ : C(M.carrier, M.carrier)).comp
        (A.comp ⟨fun v => (0, v), by fun_prop⟩) v)
    {x' : H₂ ↥(sphereCore F)ᶜ}
    (hx' : push₂ r₀ x' = push₂ (glueCaps (A.comp ⟨fun v => (0, v), by fun_prop⟩)
      ((⟨G, G.continuous⟩ : C(M.carrier, M.carrier)).comp
        (A.comp ⟨fun v => (0, v), by fun_prop⟩)) hGD) γ) :
    ∃ (k ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Q (push₂ (inclOf (sphereCore F)ᶜ) x') (push₂ (inclOf (sphereCore F)ᶜ) x') = 2 * k ∧
      ∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation φ ∧
        ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y =
          y + ε • (Q y f • push₂ (inclOf (sphereCore F)ᶜ) x' -
            Q y (push₂ (inclOf (sphereCore F)ᶜ) x') • f) - (k * Q y f) • f := by
  let A₀ : C(R2, M.carrier) := A.comp ⟨fun v => (0, v), by fun_prop⟩
  let G₁ : C(M.carrier, M.carrier) := ⟨G, G.continuous⟩
  -- a thin tube and the disc of its parallel
  set ρ := min r 1 with hρdef
  have hρ : 0 < ρ := lt_min hr one_pos
  have hρr : ρ ≤ r := min_le_left _ _
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hpole : ‖twistPole‖ = 1 := by simp [twistPole]
  let t₀ : I := ⟨ρ / √2, div_nonneg hρ.le (Real.sqrt_nonneg _),
    (div_le_one (by positivity)).2 (hρ1.trans Real.one_lt_sqrt_two.le)⟩
  have ht₀ : (t₀ : ℝ) ≠ 0 := (div_pos hρ (by positivity)).ne'
  have ht₀r : (t₀ : ℝ) < r := lt_of_lt_of_le
    ((div_lt_self hρ Real.one_lt_sqrt_two)) hρr
  have hsq : squash ρ twistPole = (t₀ : ℝ) • twistPole := by
    simp [squash, hpole, t₀]
    norm_num
  have hGcore : ∀ z ∉ circleCore T, G z ∉ circleCore T := by
    rintro z hz ⟨⟨a, θ⟩, rfl : a = 0, hpz⟩
    exact hz ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl,
      G.injective ((hGT _ (by simpa using hr)).trans hpz)⟩
  have hGfix : ∀ p, G (thinCircle ρ T p) = thinCircle ρ T p := fun p =>
    hGT (squash ρ p.1, p.2) ((norm_squash_lt hρ _).trans_le hρr)
  -- the map of the surgered manifold
  have e₁ := e.thin hρ
  have e₂ : IsExchange M N (thinCircle ρ T) (thinSphere ρ F) (h ∘ G) := by
    have e' := e₁.map_source G.symm hG.diffeomorph_symm
    rwa [show G.symm ∘ thinCircle ρ T = thinCircle ρ T from
      funext fun p => by rw [comp_apply, ← hGfix p, G.symm_apply_apply, hGfix]] at e'
  obtain ⟨φ, hφ, hφF, hφh⟩ := e₁.exists_diffeomorph_target e₂
  let Φ : C(N.carrier, N.carrier) := ⟨φ, φ.continuous⟩
  obtain ⟨τ, hτ⟩ := e.exists_complementHomeomorph
  let D' : C(R2, ↥(sphereCore F)ᶜ) :=
    (τ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ)).comp
      ⟨fun v => ⟨A (t₀, v), hA' t₀ ht₀ v⟩, by fun_prop⟩
  let E' : C(R2, ↥(sphereCore F)ᶜ) :=
    (τ : C(↥(circleCore T)ᶜ, ↥(sphereCore F)ᶜ)).comp
      ⟨fun v => ⟨G (A (t₀, v)), hGcore _ (hA' t₀ ht₀ v)⟩,
        (G.continuous.comp (by fun_prop)).subtype_mk _⟩
  let D : C(R2, N.carrier) := (inclOf (sphereCore F)ᶜ).comp D'
  have hD : ∀ v, D v = h (A (t₀, v)) := fun v => hτ _
  have hE : ∀ v, (inclOf (sphereCore F)ᶜ) (E' v) = h (G (A (t₀, v))) := fun v => hτ _
  have hΦD : ∀ v, Φ (D v) = (inclOf (sphereCore F)ᶜ) (E' v) := fun v => by
    rw [hD, hE]
    exact hφh _ (by rw [circleCore_thinCircle T hρ]; exact hA' t₀ ht₀ v)
  obtain ⟨f₀, d, k, hbd, hd, hf₀, ⟨z₀, hz₀⟩, hff, hmem, -, hdd, hform⟩ :=
    e₁.exists_transvection (D := D) (D₀ := fun v => A (t₀, v))
      (by rw [sphereCore_thinSphere F hρ]; exact hH) hQ G hGfix hGi φ hφ hφF hφh
      ⟨twistPole, by simp [hpole]⟩ (fun v => by rw [circleCore_thinCircle T hρ]; exact hA' t₀ ht₀ v)
      hD (fun θ => by rw [hA]; exact congrArg (fun a => T (a, θ)) hsq.symm) hγ
  simp only [sphereCore_thinSphere F hρ] at hmem
  -- the sphere off the core
  have hbd' : ∀ v, ‖v‖ = 1 → D' v = E' v := fun v hv =>
    Subtype.ext ((hbd v hv).trans (hΦD v))
  have hd' : push₂ (inclOf (sphereCore F)ᶜ) (push₂ (glueCaps D' E' hbd') γ) = d := by
    rw [push₂_comp, hd]
    refine LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun p => ?_)) γ
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [ContinuousMap.comp_apply, glueCaps_of_nonneg _ hp, glueCaps_of_nonneg _ hp]
      rfl
    · rw [ContinuousMap.comp_apply, glueCaps_of_nonpos _ hp, glueCaps_of_nonpos _ hp]
      exact (hΦD _).symm
  have hread : push₂ r₀ (push₂ (glueCaps D' E' hbd') γ) = push₂ r₀ x' := by
    rw [hx', push₂_comp]
    have hB : ∀ v, ‖v‖ = 1 → A (t₀, v) = G (A (t₀, v)) := fun v hv => by
      obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
      rw [hA, hGT]
      rw [norm_smul, hpole, mul_one, Real.norm_of_nonneg t₀.2.1]
      exact ht₀r
    have hrd : ∀ z (hz : z ∉ circleCore T), r₀ (τ ⟨z, hz⟩) = z := fun z hz => by
      rw [show τ ⟨z, hz⟩ = ⟨h z, e.apply_notMem hz⟩ from Subtype.ext (hτ _), hr₀ z _ hz]
    have e0 : r₀.comp (glueCaps D' E' hbd') = glueCaps (A.comp ⟨fun v => (t₀, v), by fun_prop⟩)
        (G₁.comp (A.comp ⟨fun v => (t₀, v), by fun_prop⟩)) hB := by
      ext p
      rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
      · rw [ContinuousMap.comp_apply, glueCaps_of_nonneg _ hp, glueCaps_of_nonneg _ hp]
        exact hrd _ (hA' t₀ ht₀ _)
      · rw [ContinuousMap.comp_apply, glueCaps_of_nonpos _ hp, glueCaps_of_nonpos _ hp]
        exact hrd _ (hGcore _ (hA' t₀ ht₀ _))
    let s : C(I × R2, I × R2) :=
      ⟨fun x => (⟨(1 - (x.1 : ℝ)) * t₀, unitInterval.mul_mem
        ⟨by linarith [x.1.2.2], by linarith [x.1.2.1]⟩ t₀.2⟩, x.2), by fun_prop⟩
    rw [e0]
    refine LinearMap.congr_fun (push₂_glueCaps_homotopic (A.comp s) (G₁.comp (A.comp s))
      (fun u v hv => ?_) (fun v _ => ?_) (fun v _ => ?_) (fun v _ => ?_) (fun v _ => ?_) hB hGD) γ
    · obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
      show A (_, circleVector θ) = G (A (_, circleVector θ))
      rw [hA, hGT]
      rw [norm_smul, hpole, mul_one, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 u.2.2) t₀.2.1)]
      calc (1 - (u : ℝ)) * t₀ ≤ 1 * t₀ := mul_le_mul_of_nonneg_right (by linarith [u.2.1]) t₀.2.1
        _ < r := by rw [one_mul]; exact ht₀r
    all_goals simp [s, G₁]
  -- it differs from the given one by the sphere
  obtain ⟨w, hw⟩ : push₂ (glueCaps D' E' hbd') γ - x' ∈
      LinearMap.range (push₂ (e.sphereTube.parallel hv₀)) := by
    rw [← hker, LinearMap.mem_ker, map_sub, hread, sub_self]
  have hpar : push₂ (inclOf (sphereCore F)ᶜ) (push₂ (e.sphereTube.parallel hv₀) w) =
      push₂ e.sphereTube.coreMap w := by
    rw [push₂_comp]
    refine LinearMap.congr_fun (push₂_congr ⟨⟨⟨fun q : I × S2 =>
      F (q.2, (1 - (q.1 : ℝ)) • v₀), e.sphereTube.isOpenEmbedding.continuous.comp (by fun_prop)⟩,
      fun q => ?_, fun q => ?_⟩⟩) _
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul]
      rfl
    · simp [IsSphereTube.coreMap]
  set x := push₂ (inclOf (sphereCore F)ᶜ) x' with hxdef
  obtain ⟨n, hn⟩ : ∃ n : ℤ, d - x = n • f := by
    refine e.sphereTube.exists_eq_smul hγ hf hz ⟨w, ?_⟩
    rw [← hpar, hw, map_sub, hd']
  have hcore₁ : e₁.sphereTube.coreMap = e.sphereTube.coreMap :=
    ContinuousMap.ext fun s => congrArg (fun v => F (s, v)) (squash_zero ρ)
  rw [hcore₁] at hf₀
  obtain ⟨ε, rfl⟩ := e.sphereTube.exists_eq_smul hγ hf hz hf₀
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hz₀
  have hε : ε = 1 ∨ ε = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hz₀
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hffz : Q f f = 0 := by
    simpa [← mul_assoc, hεε] using hff
  have hfx : Q f x = 0 := by
    have hh := (hmem x).1 ⟨x', rfl⟩
    rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hh
    rcases hε with rfl | rfl <;> simpa using hh
  have hxf : Q x f = 0 := by rw [form_symm hQ, hfx]
  obtain rfl : d = x + n • f := eq_add_of_sub_eq' hn
  refine ⟨k, ε, hε, ?_, φ, hφ, fun y => ?_⟩
  · rw [← hdd]
    simp [map_add, map_zsmul, hffz, hfx, hxf]
  · rw [hform y]
    simp only [map_add, map_zsmul, smul_eq_mul]
    exact transvection_formula y f x (Q y f) (Q y x) k n hε

/-- **Every transvection of even square along the sphere of an exchange is induced**, if the
classes of the source are spherical and some class off the sphere has odd square. -/
theorem IsExchange.exists_eichler [SimplyConnectedSpace M.carrier] [SimplyConnectedSpace N.carrier]
    (e : IsExchange M N T F h) (hH : Subsingleton (integralH1 ↥(sphereCore F)ᶜ))
    {D : C(R2, M.carrier)} (hD : ∀ v, D v ∉ circleCore T)
    (hDb : ∀ θ, D (circleVector θ) = T (twistPole, θ)) {γ : H₂ S2}
    (hγ : ∀ x, ∃ n : ℤ, x = n • γ) (hsph : ∀ y, ∃ g : C(S2, M.carrier), push₂ g γ = y)
    {Q : LinearMap.BilinForm ℤ (H₂ N.carrier)} (hQ : IsHomologyIntersectionForm N.orientation Q)
    {f z q : H₂ N.carrier} (hf : f ∈ LinearMap.range (push₂ e.sphereTube.coreMap)) (hz : Q f z = 1)
    (hoff : ∀ x, x ∈ classesOff (sphereCore F) ↔ Q f x = 0) (hqf : Q f q = 0) (hq : Odd (Q q q))
    {x : H₂ N.carrier} (hxf : Q f x = 0) {k : ℤ} (hx : Q x x = 2 * k) :
    ∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation φ ∧
      ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y =
        y + (Q y f • x - Q y x • f) - (k * Q y f) • f := by
  obtain ⟨A, hA, hA'⟩ := e.circleTube.exists_collarDiscs hD hDb
  obtain ⟨r₀, -, hr₀, v₀, hv₀, hker⟩ := e.exists_homology
  let A₀ : C(R2, M.carrier) := A.comp ⟨fun v => (0, v), by fun_prop⟩
  have hA₀ : ∀ θ, A₀ (circleVector θ) = T (0, θ) := fun θ => by
    show A (0, circleVector θ) = _
    simp [hA]
  have hff : Q f f = 0 := by
    obtain ⟨a, ha⟩ := hf
    refine (hoff f).1 ?_
    rw [← ha]
    let v : R2 := EuclideanSpace.single 0 1
    have hv : v ≠ 0 := by simp [v]
    refine ⟨push₂ (e.sphereTube.parallel hv) a, ?_⟩
    rw [push₂_comp]
    refine LinearMap.congr_fun (push₂_congr ⟨⟨⟨fun q : I × S2 =>
      F (q.2, (1 - (q.1 : ℝ)) • v), e.sphereTube.isOpenEmbedding.continuous.comp (by fun_prop)⟩,
      fun q => ?_, fun q => ?_⟩⟩) _
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul]
      rfl
    · simp [IsSphereTube.coreMap]
  obtain ⟨x', hx'⟩ := (hoff x).2 hxf
  obtain ⟨q', hq'⟩ := (hoff q).2 hqf
  obtain ⟨g, hg⟩ := hsph (push₂ r₀ x')
  obtain ⟨G, r, hr, hG, hGi, ⟨hGD, hGc⟩, hGT⟩ := e.circleTube.exists_return hA₀ g
  -- the even class comes back untwisted
  have hfixed : ∃ (G' : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier) (r' : ℝ), 0 < r' ∧
      M.orientation.Preserves M.orientation G' ∧
      ContinuousMap.Homotopic (⟨G', G'.continuous⟩ : C(M.carrier, M.carrier))
        (ContinuousMap.id M.carrier) ∧
      (∃ hb : ∀ v, ‖v‖ = 1 → A₀ v =
          (⟨G', G'.continuous⟩ : C(M.carrier, M.carrier)).comp A₀ v,
        push₂ r₀ x' =
          push₂ (glueCaps A₀ ((⟨G', G'.continuous⟩ : C(M.carrier, M.carrier)).comp A₀) hb) γ) ∧
      ∀ p : CircleModel, ‖p.1‖ < r' → G' (T p) = T p := by
    rcases hGT with hfix | htw
    · exact ⟨G, r, hr, hG, hGi, ⟨hGD, by rw [hGc, hg]⟩, hfix⟩
    · exfalso
      obtain ⟨g', hg'⟩ := hsph (push₂ r₀ q')
      obtain ⟨G', r', hr', hG', hGi', ⟨hGD', hGc'⟩, hGT'⟩ := e.circleTube.exists_return hA₀ g'
      rcases hGT' with hfix' | htw'
      · obtain ⟨l, _, -, hl, -⟩ := e.exists_eichler_of_fixed hH hQ hγ hf hz hA hA' hr₀ hv₀ hker
          G' hG' hGi' hr' hfix' hGD' (x' := q') (by rw [hGc', hg'])
        rw [hq'] at hl
        exact (Int.not_even_iff_odd.2 hq) ⟨l, by rw [hl, two_mul]⟩
      · obtain ⟨G₂, ε, hε, hG₂, hG₂i, ⟨hG₂D, hG₂c⟩, hG₂T⟩ :=
          e.circleTube.exists_return_twist_twist hA₀ hG hG' hGi hGi' (lt_min hr hr')
            (fun p hp => htw p (hp.trans_le (min_le_left _ _)))
            (fun p hp => htw' p (hp.trans_le (min_le_right _ _))) hGD hGD'
        obtain ⟨l, _, -, hl, -⟩ := e.exists_eichler_of_fixed hH hQ hγ hf hz hA hA' hr₀ hv₀ hker
          G₂ hG₂ hG₂i hε hG₂T hG₂D (x' := x' + q')
          (by rw [map_add, hG₂c, hGc, hGc', hg, hg'])
        rw [map_add, hx', hq'] at hl
        have e' : Q q q = 2 * (l - k - Q x q) := by
          have : Q x x + Q x q + (Q q x + Q q q) = 2 * l := by
            rw [← hl]
            simp only [map_add, LinearMap.add_apply]
            ring
          rw [form_symm hQ q x, hx] at this
          linarith
        exact (Int.not_even_iff_odd.2 hq) ⟨l - k - Q x q, by rw [e', two_mul]⟩
  obtain ⟨G', r', hr', hG', hGi', ⟨hb, hcl⟩, hfix⟩ := hfixed
  obtain ⟨k', ε, hε, hk', φ, hφ, hform⟩ := e.exists_eichler_of_fixed hH hQ hγ hf hz hA hA' hr₀ hv₀
    hker G' hG' hGi' hr' hfix hb hcl
  rw [hx'] at hk' hform
  obtain rfl : k' = k := by linarith
  rcases hε with rfl | rfl
  · exact ⟨φ, hφ, fun y => by rw [hform y, one_smul]⟩
  · refine ⟨φ.symm, hφ.diffeomorph_symm, fun y => ?_⟩
    have key : push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier))
        (y + (Q y f • x - Q y x • f) - (k' * Q y f) • f) = y := by
      rw [hform]
      have h1 : Q (y + (Q y f • x - Q y x • f) - (k' * Q y f) • f) f = Q y f := by
        simp [map_sub, map_add, hff, form_symm hQ x f, hxf]
      have h2 : Q (y + (Q y f • x - Q y x • f) - (k' * Q y f) • f) x = Q y x + 2 * k' * Q y f := by
        simp [map_sub, map_add, hxf, hx]
        ring
      rw [h1, h2]
      exact transvection_inverse y f x (Q y f) (Q y x) k'
    conv_lhs => rw [← key]
    rw [push₂_comp]
    exact (LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun _ =>
      φ.symm_apply_apply _)) _).trans (push₂_id _)

end HandleCalculus.Wall
