/-
A surgery on two points is undone by a surgery on a circle.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Undo.BallAlongPath
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Undo.RingExchange
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Arc
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Sign
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Turn

/-!
# Undoing a surgery on two points

Let two points of a connected four-manifold be surgered.  A path between them is closed by the new
tube, and the surgery on the closed curve gives back the manifold, by a map that is the inverse one
off a ball.

## Main results

* `FurtherTheorems.StableTheory.exists_undo`: the surgery on the closed curve.
-/

open Set Function Metric Filter Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

/-- Euclidean space. -/
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The unit sphere. -/
private abbrev S (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The dimension of Euclidean space. -/
private instance (k : ℕ) : Fact (Module.finrank ℝ (E (k + 1)) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {A B : ClosedFour} {T : TubeModel 0 3 → A.carrier} {F : TubeModel 3 0 → B.carrier}
  {h : A.carrier → B.carrier}

/-- A ball about a surgered point. -/
theorem isLocalDiffeomorph_end (hT : IsLocalDiffeomorph ((𝓡 0).prod (𝓡 (3 + 1))) (𝓡∂ 4) ∞ T)
    (u : S 0) : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ fun x => T (u, x) := fun x => by
  have : DiscreteTopology (S 0) := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  exact IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_mk_discrete u x) (hT _)

/-- The balls about the two surgered points have opposite orientations. -/
theorem IsTubeExchange.preserves_neg_end (e : IsTubeExchange 0 3 A B T F h) {a : S 0}
    {o : Manifold.Orientation (𝓡 4) (E 4)} (ho : o.Preserves A.orientation fun x => T (a, x)) :
    o.Preserves (-A.orientation) fun x => T (-a, x) := by
  let x : E 4 := EuclideanSpace.single 0 1
  have hx : x ≠ 0 := by simp [x]
  have hxT : ∀ u, T (u, x) ∉ core T := fun u hc => hx ((mem_core_iff e.injective_source).1 hc)
  have hd : ∀ u : S 0, MDifferentiableAt (𝓡 4) (𝓡∂ 4) (fun x => T (u, x)) x := fun u =>
    (isLocalDiffeomorph_end e.isLocalDiffeomorph_source u x).contMDiffAt.mdifferentiableAt (by simp)
  have hhd : ∀ u, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) h (T (u, x)) := fun u =>
    (e.isLocalDiffeomorphAt _ (hxT u)).contMDiffAt.mdifferentiableAt (by simp)
  have key : ∀ u : S 0, ∀ᶠ y in 𝓝 x, h (T (u, y)) =
      F (Schoenflies.sphereRetraction 3 y, ‖y‖ • (u : E 1)) := fun u => by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have h1 := e.map_tube u (Schoenflies.sphereRetraction 3 y) ‖y‖ (norm_pos_iff.2 hy)
    rwa [Schoenflies.coe_sphereRetraction hy, smul_inv_smul₀ (norm_ne_zero_iff.2 hy)] at h1
  refine Manifold.Orientation.preserves_of_connected
    (isLocalDiffeomorph_end e.isLocalDiffeomorph_source (-a)) (x₀ := x) ?_
  have h1 := preservesAt_neg_of_ends (o' := B.orientation) e.isLocalDiffeomorph_target
    (t := fun y => h (T (a, y))) (t' := fun y => h (T (-a, y)))
    (mdifferentiableAt_polar hx (ρ := id) differentiableAt_id (a : E 1)) (key a) (by
      filter_upwards [key (-a)] with y hy
      rw [← smul_neg]
      exact hy) (Manifold.Orientation.PreservesAt.comp (f := fun y => T (a, y))
        (e.preservesAt _ (hxT a)) (ho x) (hhd a) (hd a))
  exact Manifold.Orientation.PreservesAt.of_comp_left (f := fun y => T (-a, y))
    (e.preservesAt _ (hxT (-a))).neg_neg h1 (hhd (-a)) (hd (-a))

/-- The zero-sphere has two points. -/
private theorem eq_or_eq_neg (a u : S 0) : u = a ∨ u = -a := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (a : E 1) (ne_zero_of_mem_unit_sphere a)).1
    finrank_euclideanSpace_fin u
  have hc1 : |c| = 1 := by
    rw [← norm_eq_of_mem_sphere u, ← hc, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs]
  rcases eq_or_eq_neg_of_abs_eq hc1 with rfl | rfl
  · exact Or.inl (Subtype.ext (by rw [← hc, one_smul]))
  · exact Or.inr (Subtype.ext (by rw [← hc, neg_one_smul]; rfl))

/-- The coordinates of the four-sphere without the point `q`. -/
private def chart (q : S 4) : S 4 → E 4 := invFun (Manifold.sphereBall q)

/-- A point is given by its coordinates. -/
private theorem sphereBall_chart {q x : S 4} (hx : x ≠ q) :
    Manifold.sphereBall q (chart q x) = x := by
  have h1 : x ∈ range (Manifold.sphereBall (n := 4) q) := by rwa [Manifold.range_sphereBall]
  exact invFun_eq h1

/-- The coordinates are smooth. -/
private theorem isLocalDiffeomorphAt_chart {q x : S 4} (hx : x ≠ q) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (chart q) x := by
  rw [← sphereBall_chart hx]
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (Manifold.isLocalDiffeomorph_sphereBall q _)
    ((Diffeomorph.refl (𝓡 4) (E 4) ∞).isLocalDiffeomorph _)
    (Eventually.of_forall (leftInverse_invFun (Manifold.injective_sphereBall q)))

/-- **The two points lie in a ball** along a given path, in standard position. -/
private theorem exists_isPlaced [ConnectedSpace A.carrier] (e : IsTubeExchange 0 3 A B T F h)
    (L : (E 1 × E 4) ≃L[ℝ] E 5) (v₀ : S 3) (a : S 0) (σ : Path (T (-a, 0)) (T (a, 0))) :
    ∃ (i : E 4 → A.carrier) (ε : ℝ), IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i ∧ Injective i ∧
      IsPlaced T L v₀ (i ∘ chart (joinRay L (0, -v₀))) ε ∧
      ∀ w : C(unitInterval, S 4), w 0 = joinRay L (-a, 0) → w 1 = joinRay L (a, 0) →
        (∀ t, w t ≠ joinRay L (0, -v₀)) → ∀ τ : Path (T (-a, 0)) (T (a, 0)),
          (∀ t, τ t = i (chart (joinRay L (0, -v₀)) (w t))) → τ.Homotopic σ := by
  set q₀ : S 4 := joinRay L (0, -v₀) with hq₀
  have hPd := Manifold.isLocalDiffeomorph_sphereBall (n := 4) q₀
  -- the two balls in the sphere
  let f : S 0 → E 4 → E 4 := fun u x => chart q₀ (joinRay L (u, x))
  have hpole : ∀ (u : S 0) (x : E 4), joinRay L (u, x) ≠ q₀ := fun u x h1 => by
    have hu := ne_zero_of_mem_unit_sphere u
    obtain ⟨t, -, h2⟩ := exists_smul_of_joinRay_eq (fun h2 => neg_ne_zero.2
      (ne_zero_of_mem_unit_sphere v₀) (congrArg Prod.snd h2)) (fun h2 => hu (congrArg Prod.fst h2))
      h1.symm
    exact hu ((congrArg Prod.fst h2).trans (smul_zero t))
  have hPf : ∀ u x, Manifold.sphereBall q₀ (f u x) = joinRay L (u, x) := fun u x =>
    sphereBall_chart (hpole u x)
  have hfd : ∀ u, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (f u) := fun u x =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_joinRay_pole L u x)
      (isLocalDiffeomorphAt_chart (hpole u x))
  have hTd : ∀ u, IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ fun x => T (u, x) :=
    isLocalDiffeomorph_end e.isLocalDiffeomorph_source
  -- their orientations
  obtain ⟨o₁, ho₁⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) (hTd a)
    A.orientation
  have ho₀ := e.preserves_neg_end ho₁
  obtain ⟨oS, hoS⟩ : ∃ oS : Manifold.Orientation (𝓡 4) (S 4),
      (Manifold.Orientation.ofModel (𝓡 4) o₁).Preserves oS fun x => joinRay L (a, x) := by
    have hd := isLocalDiffeomorph_joinRay_pole L a
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel (𝓡 4) o₁)
      (Manifold.sphereOrientation 4)
      ((hd 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h1 | h1
    exacts [⟨_, Manifold.Orientation.preserves_of_connected hd h1⟩,
      ⟨_, Manifold.Orientation.preserves_of_connected hd h1⟩]
  have hoS' := preservesAt_neg_joinRay hoS
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hPd oS
  have hfo : ∀ {c : Manifold.Orientation (𝓡 4) (E 4)} (u : S 0),
      c.PreservesAt oS (fun x => joinRay L (u, x)) 0 →
        c.PreservesAt (Manifold.Orientation.ofModel (𝓡 4) o) (f u) 0 := fun u hc =>
    Manifold.Orientation.PreservesAt.of_comp_left (ho _)
      (by rwa [show Manifold.sphereBall q₀ ∘ f u = _ from funext (hPf u)])
      ((hPd _).contMDiffAt.mdifferentiableAt (by simp))
      ((hfd u 0).contMDiffAt.mdifferentiableAt (by simp))
  have haa : a ≠ -a := ne_neg_of_mem_unit_sphere ℝ a
  have hff : f (-a) 0 ≠ f a 0 := fun h1 => by
    have h2 := (hPf (-a) 0).symm.trans ((congrArg _ h1).trans (hPf a 0))
    have ha := ne_zero_of_mem_unit_sphere a
    obtain ⟨t, ht, h3⟩ := exists_smul_of_joinRay_eq
      (fun h3 => neg_ne_zero.2 ha (congrArg Prod.fst h3)) (fun h3 => ha (congrArg Prod.fst h3)) h2
    have h4 : (a : E 1) = t • (-a : E 1) := congrArg Prod.fst h3
    have h5 : (1 + t) • (a : E 1) = 0 := by
      rw [add_smul, one_smul]
      nth_rw 1 [h4]
      simp
    exact ha ((smul_eq_zero.1 h5).resolve_left (by positivity))
  obtain ⟨i, hi, hii, -, hi₀, hi₁, hσ⟩ := exists_ball_germs_closedFour
    (o := o) (o₀ := -o₁) (o₁ := o₁) (T₀ := fun x => T (-a, x)) (T₁ := fun x => T (a, x))
    (f₀ := f (-a)) (f₁ := f a)
    (hTd (-a)).contMDiff (hTd a).contMDiff (hfd (-a)).contMDiff.contDiff (hfd a).contMDiff.contDiff
    (fun h1 => haa (congrArg Prod.fst (e.injective_source h1)).symm) hff
    (ho₀ 0).of_neg_right (ho₁ 0) (hfo (-a) (hoS' 0).of_neg_right) (hfo a (hoS 0)) σ
  obtain ⟨ε, hε, hiε⟩ := Metric.eventually_nhds_iff.1 (hi₀.and hi₁)
  refine ⟨i, ε, hi, hii, ⟨hε, fun x hx y hy h1 => ?_, fun x hx =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_chart hx) (hi _), fun u x hx => ?_⟩,
    fun w h0 h1 hw τ hτ => ?_⟩
  · rw [← sphereBall_chart hx, ← sphereBall_chart hy, hii h1]
  · have h1 := hiε (y := x) (by rwa [dist_zero_right])
    rcases eq_or_eq_neg a u with rfl | rfl
    exacts [h1.2.symm, h1.1.symm]
  · exact hσ ⟨⟨fun t => chart q₀ (w t), continuous_iff_continuousAt.2 fun t =>
      (isLocalDiffeomorphAt_chart (hw t)).contMDiffAt.continuousAt.comp w.continuous.continuousAt⟩,
      congrArg (chart q₀) h0, congrArg (chart q₀) h1⟩ τ hτ

universe u

/-- **A surgery on two points is undone** by one on a circle `T'`, which runs once through the new
tube and back along a given path `σ` between the points: off a ball `i` the exchange `h'` is
inverse to `h`, and the circle is null in a space `K` if the path is so. -/
theorem exists_undo [ConnectedSpace A.carrier] (e : IsTubeExchange 0 3 A B T F h) (a : S 0)
    (σ : Path (T (-a, 0)) (T (a, 0))) :
    ∃ (T' : TubeModel 1 2 → B.carrier) (F' : TubeModel 2 1 → A.carrier)
      (h' : B.carrier → A.carrier) (i : E 4 → A.carrier) (r : ℝ),
      IsTubeExchange 1 2 B A T' F' h' ∧ IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i ∧ Injective i ∧
      0 ≤ r ∧ core T ⊆ i '' closedBall 0 r ∧
      (∀ z ∉ i '' closedBall 0 r, h z ∉ core T' ∧ h' (h z) = z) ∧
      ∀ {K : Type u} [TopologicalSpace K] (φ : C(B.carrier, K)) (ψ : C(A.carrier, K)) (k : K)
        (h₀ : ψ (T (-a, 0)) = k) (h₁ : ψ (T (a, 0)) = k), (∀ z ∉ core T, ψ z = φ (h z)) →
        (∀ y ∈ core F, φ y = k) → (σ.map ψ.continuous).Homotopic ((Path.refl k).cast h₀ h₁) →
        ∀ c : C(S 1, B.carrier), (∀ θ, c θ = T' (θ, 0)) → (φ.comp c).Nullhomotopic := by
  let v₀ : S 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let b : S 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let L : (E 1 × E 4) ≃L[ℝ] E 5 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  set q₀ : S 4 := joinRay L (0, -v₀) with hq₀
  obtain ⟨i, ε, hi, hii, hj, hσ⟩ := exists_isPlaced e L v₀ a σ
  obtain ⟨m, hm⟩ := hj.exists_ring e b
  obtain ⟨L₁, Λ, hΛ⟩ := exists_turn L v₀ b
  obtain ⟨T', F', h', N, e', hT', hN, hqN, hN'⟩ := hm.exists_exchange hj e hΛ
  obtain ⟨w, l, hw0, hw1, hw, hl0, hl1, hls, hll, hwl⟩ := exists_arc L v₀ a b
  -- a ball with the rest of the four-sphere
  let C : Set (S 4) := Nᶜ ∪ {w 0, w 1}
  have hC : IsCompact C := hN.isClosed_compl.isCompact.union (by simp)
  have hCq : ∀ x ∈ C, x ≠ q₀ := by
    rintro x (hx | rfl | rfl)
    exacts [fun h1 => hx (h1 ▸ hqN), hw 0, hw 1]
  have hcont : ContinuousOn (chart q₀) C := fun x hx =>
    (isLocalDiffeomorphAt_chart (hCq x hx)).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨r, hr⟩ := (hC.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  have hir : ∀ x ∈ C, i (chart q₀ x) ∈ i '' closedBall 0 r := fun x hx =>
    mem_image_of_mem i (hr (mem_image_of_mem _ hx))
  have hw0C : w 0 ∈ C := Or.inr (Or.inl rfl)
  have hw1C : w 1 ∈ C := Or.inr (Or.inr rfl)
  have hTw : ∀ u : S 0, T (u, 0) = i (chart q₀ (joinRay L (u, 0))) := fun u =>
    hj.apply_tube u 0 (by simpa using hj.pos)
  refine ⟨T', F', h', i, r, e', hi, hii, ?_, ?_, fun z hz => hN' z fun ⟨x, hx, h1⟩ =>
    hz (h1 ▸ hir x (Or.inl hx)), ?_⟩
  · exact dist_nonneg.trans (mem_closedBall.1 (hr (mem_image_of_mem _ hw0C)))
  · rintro _ ⟨⟨u, x⟩, rfl : x = 0, rfl⟩
    rw [hTw]
    rcases eq_or_eq_neg a u with rfl | rfl
    exacts [hir _ (hw1 ▸ hw1C), hir _ (hw0 ▸ hw0C)]
  · intro K _ φ ψ k h₀ h₁ hψ hφ hn c hc
    let τ : Path (T (-a, 0)) (T (a, 0)) := ⟨⟨fun t => i (chart q₀ (w t)),
      hi.contMDiff.continuous.comp (continuous_iff_continuousAt.2 fun t =>
      (isLocalDiffeomorphAt_chart (hw t)).contMDiffAt.continuousAt.comp w.continuous.continuousAt)⟩,
      (congrArg (fun x => i (chart q₀ x)) hw0).trans (hTw (-a)).symm,
      (congrArg (fun x => i (chart q₀ x)) hw1).trans (hTw a).symm⟩
    have h2 : ((τ.map ψ.continuous).cast h₀.symm h₁.symm).Homotopic (Path.refl k) :=
      (((hσ w hw0 hw1 hw τ fun _ => rfl).map ψ).trans hn).pathCast h₀.symm h₁.symm
    have hc' : ∀ θ, c θ = m (v₀, θ) := fun θ => by
      rw [hc, hT']
      exact congrArg (fun v => m (v, θ)) (Manifold.sphereBall'_zero v₀)
    have hend : φ (c (-b)) = k := by
      rw [hc', ← Manifold.sphereBall_zero (n := 1) b, hm.apply_tube v₀ 0 (by simpa using hj.pos)]
      exact hφ _ ⟨(v₀, 0), rfl, rfl⟩
    refine nullhomotopic_of_loop (l := l) hls hll (fun t => ?_) h2
    show φ (c (l t)) = ψ (τ t)
    rcases hwl t with rfl | rfl | ⟨s, hs, hs'⟩
    · rw [hl0, hend, τ.source, h₀]
    · rw [hl1, hend, τ.target, h₁]
    · have hv : (v₀, s) ≠ (-v₀, 0) := fun h1 =>
        ne_neg_of_mem_unit_sphere ℝ v₀ (congrArg Prod.fst h1)
      have h3 : τ t = (i ∘ chart q₀) (joinRay L (s, v₀)) := congrArg (i ∘ chart q₀) hs'
      rw [hc', hs, hm.apply_ball v₀ s hv, h3, hψ _ (hj.notMem_core hv)]

end FurtherTheorems.StableTheory

end
