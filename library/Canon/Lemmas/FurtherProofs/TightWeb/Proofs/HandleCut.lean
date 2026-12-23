/-
A link with a Hopf link in a ball, cut out of a closed manifold with a handle.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Lemmas.FurtherProofs.TightWeb.HandleJoin
import Canon.Lemmas.FurtherProofs.TightWeb.HopfTubes
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.ClosingTubes
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A Hopf link from a handle

The complement of a link is a part of a closed manifold `Z`, cut along tori.  A handle joins this
part to a collar of one of the tori.  With the handle and the collar it is the complement of the
link and of a Hopf link in a ball.

## Main definition and result

* `FurtherProofs.TightWeb.collarFibre`
* `FurtherProofs.TightWeb.IsClosing.exists_isTorusCut`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open InstantonKnot.Handle (Ball IsHandle outside)

section Ball

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  {u : (Circle × Circle) × ℝ → Z} {w : Set Z}

/-- A ball in a collar of tori, away from a line.  The first coordinate is the height, and the two
angles are almost constant. -/
theorem exists_ball_collar (hu : Injective u)
    (hud : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u)
    (hw : u ⁻¹' w = {1} ×ˢ univ) :
    ∃ e : Ball Z, ∀ y ∈ e.core, y ∉ w ∧ |e.toFun y 0| ≤ 3 / 4 ∧
      ∃ s t, |s| ≤ 1 / 16 ∧ |t| ≤ 1 / 16 ∧ u ((Circle.exp (s + Real.pi), Circle.exp (t + Real.pi)),
        -5 + 4 * e.toFun y 0) = y := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    { toFun := fun x => ((x 1 / 16, x 2 / 16), 4 * x 0)
      invFun := fun p => WithLp.toLp 2 ![p.2 / 4, p.1.1 * 16, p.1.2 * 16]
      map_add' := fun x y => by simp [mul_add, add_div]
      map_smul' := fun r x => by simp [mul_left_comm, mul_div_assoc]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp [mul_div_cancel₀] }
  let A : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ := fun x =>
    L.toContinuousLinearEquiv x + ((Real.pi, Real.pi), -5)
  have hA : IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ A := fun x =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun y => (L.toContinuousLinearEquiv.contDiff.add contDiff_const).contDiffAt)
      (L.toContinuousLinearEquiv.hasFDerivAt.add_const _) L.bijective
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    ← chartedSpaceSelf_prod] at hA
  let φ : EuclideanSpace ℝ (Fin 3) → Z := u ∘ Prod.map (Prod.map Circle.exp Circle.exp) id ∘ A
  have hφ : ∀ x, φ x = u ((Circle.exp (x 1 / 16 + Real.pi), Circle.exp (x 2 / 16 + Real.pi)),
      -5 + 4 * x 0) := fun x => congrArg
    (fun s => u ((Circle.exp (x 1 / 16 + Real.pi), Circle.exp (x 2 / 16 + Real.pi)), s))
      (add_comm _ _)
  have hφd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := hud.comp'
    (((Manifold.isLocalDiffeomorph_circleExp.prodMap Manifold.isLocalDiffeomorph_circleExp).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph).comp' hA)
  have hx1 : ∀ {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (i : Fin 3), ‖x‖ ≤ r → |x i| ≤ r :=
    fun i hx => (PiLp.norm_apply_le _ i).trans hx
  have hx2 : ∀ {x : EuclideanSpace ℝ (Fin 3)} (i : Fin 3), ‖x‖ ≤ 1 → |x i / 16| ≤ 1 / 16 :=
    fun i hx => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      exact div_le_div_of_nonneg_right (hx1 i hx) (by norm_num)
  have hexp : ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 →
      Circle.exp (s + Real.pi) = Circle.exp (t + Real.pi) → s = t := fun s t hs ht hst => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
    have h1 : s - t = m * (2 * Real.pi) := by linarith
    by_contra hne
    have hm0 : m ≠ 0 := fun h0 => hne (sub_eq_zero.1 (by rw [h1, h0, Int.cast_zero, zero_mul]))
    have h2 : (1 : ℝ) ≤ |(m : ℝ)| := mod_cast Int.one_le_abs hm0
    have h3 := (abs_sub s t).trans (add_le_add hs ht)
    rw [h1, abs_mul, abs_of_pos Real.two_pi_pos] at h3
    nlinarith [Real.pi_gt_three]
  have hφi : InjOn φ (ball 0 1) := fun x hx y hy hxy => by
    rw [hφ, hφ] at hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hu hxy)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    rw [mem_ball_zero_iff] at hx hy
    ext i
    fin_cases i
    · simpa using h2
    · have := hexp _ _ ((hx2 1 hx.le).trans (by norm_num)) ((hx2 1 hy.le).trans (by norm_num)) h3
      simpa using this
    · have := hexp _ _ ((hx2 2 hx.le).trans (by norm_num)) ((hx2 2 hy.le).trans (by norm_num)) h4
      simpa using this
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn (U := ball 0 1)
    (fun x _ => hφd x) hφi isOpen_ball
  let e : Ball Z := { toPartialDiffeomorph := Φ.symm, target_eq := hΦs }
  refine ⟨e, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : e.toPartialEquiv.symm x = φ x := congrFun hΦ x
  have h2 : e.toFun (e.toPartialEquiv.symm x) = x := e.right_inv (e.closedBall_subset hx)
  rw [mem_closedBall_zero_iff] at hx
  rw [h2, h1, hφ]
  have hx' : ‖x‖ ≤ 1 := hx.trans (by norm_num)
  refine ⟨fun h3 => ?_, hx1 0 hx, _, _, hx2 1 hx', hx2 2 hx', rfl⟩
  have h4 := congrArg Prod.fst (hw.le h3).1
  have h5 := hx2 1 hx'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h4.trans Circle.exp_zero.symm)
  rw [abs_le] at h5
  have h6 := Real.pi_gt_three
  have h7 : (0 : ℝ) < m := by
    by_contra h8
    nlinarith
  have h8 : (m : ℝ) < 1 := by
    by_contra h9
    nlinarith
  exact (Int.cast_pos.1 h7).not_ge (Int.lt_add_one_iff.1 (mod_cast h8))

/-- The line is squeezed into an interval. -/
theorem exists_squeeze_line : ∃ κ : ℝ → ℝ, Injective κ ∧ (∀ y, |κ y| < 1) ∧
    (∀ y, |y| ≤ Real.log 2 → κ y = y) ∧
    ∀ l, IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y => l + κ y) ∧
      Manifold3.realLine.Preserves Manifold3.realLine fun y => l + κ y := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨κ, hκd, hκi, hκ1, hκ2, -⟩ := exists_isLocalDiffeomorph_squeeze (E := ℝ) h2.le
    (b := 1) (by linarith [Real.log_two_lt_d9])
  refine ⟨κ, hκi, hκ1, hκ2, fun l => ?_⟩
  have hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y => l + κ y) := fun y =>
    (hκd y).comp (g := fun y => l + y) _ _ (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun y => (contDiff_const.add contDiff_id).contDiffAt)
      ((hasFDerivAt_id _).const_add l) bijective_id)
  refine ⟨hd, fun y => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_univ (fun y _ => hd y) (mem_univ 0)
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos ?_ one_pos _) (mem_univ y)⟩
  refine ((hasDerivAt_id (0 : ℝ)).const_add l).congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) h2] with y hy
  rw [hκ2 y (by simpa using hy)]
  rfl

end Ball

/-- The points of the manifold with a handle that have the angles `z` in the collar `u` of a torus,
away from the handle. -/
def collarFibre {K Z : Type} (u : (Circle × Circle) × ℝ → Z)
    (b : Bool → EuclideanSpace ℝ (Fin 3) → Z) (q : Z → K) (z : Circle × Circle) : Set K :=
  q '' {y | (∃ t, |t| < 8 ∧ u (z, t) = y) ∧ ∀ s x, b s x ≠ y}

/-- The sides of the tori: the first torus lies between a component of the link and one of the Hopf
link. -/
theorem injective_sides {n : ℕ} (i₀ : Fin n) : Injective (Sum.elim
    (fun i => (if i = i₀ then none else some i, false))
    (fun k => bif k then (some i₀, false) else (none, true)) :
      Fin n ⊕ Bool → Option (Fin n) × Bool) := by
  rintro (i | _ | _) (i' | _ | _) h <;> grind

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) N n} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] {T : Knot.Tube L}
  {oN : Manifold.Orientation (𝓡 3) N} {oZ : Manifold.Orientation (𝓡 3) Z} {w : Set Z} {j : N → Z}
  {u : Fin n → (Circle × Circle) × ℝ → Z}

/-- The collars of the tori in the manifold with a handle: one collar for each circle of the link,
and one more in the collar of the circle `i₀`. -/
theorem IsClosing.exists_collars {K : Type} [TopologicalSpace K]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K]
    {oK : Manifold.Orientation (𝓡 3) K} {b : Bool → EuclideanSpace ℝ (Fin 3) → Z} {q : Z → K}
    (hj : IsClosing T oN oZ w j u) {i₀ : Fin n} (hq : IsHandle b q)
    (hqo : ∀ y ∈ outside b, oZ.PreservesAt oK q y)
    (hb : ∀ i p, (i = i₀ → p.2 ∈ Ioo (-6) (-4) ∨ -1 < p.2) → ∀ s x, u i p ≠ b s x) :
    ∃ U : Option (Fin n) → (Circle × Circle) × ℝ → K,
      (∀ o, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (U o)) ∧
      (∀ o, (Surface.torusOrientation.prod Manifold3.realLine).Preserves oK (U o)) ∧
      (∀ o o' p p', U o p = U o' p' → o = o' ∧ p = p') ∧
      (∀ z s, |s| ≤ Real.log 2 → U none (z, s) = q (u i₀ (z, -5 + s)) ∧
        ∀ i, U (some i) (z, s) = q (u i (z, s))) ∧
      ∀ o z s, U o (z, s) ∈ collarFibre (u (o.getD i₀)) b q z := by
  obtain ⟨κ, hκi, hκ1, hκ2, hκ⟩ := exists_squeeze_line
  have hout : ∀ i p, (i = i₀ → p.2 ∈ Ioo (-6) (-4) ∨ -1 < p.2) → u i p ∈ outside b :=
    fun i p hp => mem_outside_iff.2 fun s x hx => absurd hx (hb i p hp s x)
  let ι : Option (Fin n) → Fin n := fun o => o.getD i₀
  let t : Option (Fin n) → ℝ := fun o => o.elim (-5) fun _ => 0
  let U : Option (Fin n) → (Circle × Circle) × ℝ → K := fun o p => q (u (ι o) (p.1, t o + κ p.2))
  have hUt : ∀ o y, t o + κ y ∈ Ioo (-6) (-4) ∨ -1 < t o + κ y := by
    rintro (_ | i) y <;> have h1 := abs_lt.1 (hκ1 y)
    · exact Or.inl ⟨show -6 < -5 + κ y by linarith, show -5 + κ y < -4 by linarith⟩
    · exact Or.inr (show -1 < 0 + κ y by linarith)
  have hUo : ∀ o (p : (Circle × Circle) × ℝ), u (ι o) (p.1, t o + κ p.2) ∈ outside b := fun o p =>
    hout _ _ fun _ => hUt o p.2
  have hUi : ∀ o o' p p', U o p = U o' p' → o = o' ∧ p = p' := fun o o' p p' h1 => by
    obtain h2 | ⟨s, z, -, h2, -⟩ := (hq.eq_iff _ (hUo o p) _ (hUo o' p')).1 h1
    · obtain ⟨h3, h4⟩ := hj.eq_of_apply_eq h2
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
      have h7 := abs_lt.1 (hκ1 p.2)
      have h8 := abs_lt.1 (hκ1 p'.2)
      rcases o with _ | i <;> rcases o' with _ | i'
      · exact ⟨rfl, Prod.ext h5 (hκi (add_left_cancel h6))⟩
      · exact absurd (show -5 + κ p.2 = 0 + κ p'.2 from h6) (by linarith)
      · exact absurd (show 0 + κ p.2 = -5 + κ p'.2 from h6) (by linarith)
      · exact ⟨congrArg some h3, Prod.ext h5 (hκi (add_left_cancel h6))⟩
    · exact absurd h2 (hb _ _ (fun _ => hUt o p.2) s z)
  have hsd : ∀ o, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map id fun y => t o + κ y : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) := fun o =>
    (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph.prodMap
      (hκ (t o)).1
  have hud : ∀ o, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (u (ι o) ∘ Prod.map id fun y => t o + κ y) := fun o =>
    (hj.isLocalDiffeomorph (ι o)).comp' (hsd o)
  refine ⟨U, fun o p => (hud o p).comp _ _ (hq.isLocalDiffeomorphOn ⟨_, hUo o p⟩), fun o p => ?_,
    hUi, fun z s hs => ?_, fun o z s => ⟨_, ⟨⟨t o + κ s, ?_, rfl⟩, fun s' x hx =>
      hb _ _ (fun _ => hUt o s) s' x hx.symm⟩, rfl⟩⟩
  · exact (hqo _ (hUo o p)).comp (f := u (ι o) ∘ Prod.map id fun y => t o + κ y)
      ((hj.preserves (ι o) _).comp (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_id _ _) ((hκ (t o)).2 p.2) mdifferentiableAt_id
          (((hκ (t o)).1 p.2).contMDiffAt.mdifferentiableAt (by simp)))
        ((hj.isLocalDiffeomorph (ι o) _).contMDiffAt.mdifferentiableAt (by simp))
        ((hsd o p).contMDiffAt.mdifferentiableAt (by simp)))
      ((hq.isLocalDiffeomorphOn ⟨_, hUo o p⟩).contMDiffAt.mdifferentiableAt (by simp))
      ((hud o p).contMDiffAt.mdifferentiableAt (by simp))
  · simp [U, ι, t, hκ2 s hs]
  · have h1 := abs_lt.1 (hκ1 s)
    rw [abs_lt]
    rcases o with _ | i
    · exact ⟨show -8 < -5 + κ s by linarith, show -5 + κ s < 8 by linarith⟩
    · exact ⟨show -8 < 0 + κ s by linarith, show 0 + κ s < 8 by linarith⟩

variable [T2Space N] [CompactSpace N] [T2Space Z]

/-- **A Hopf link from a handle.** -/
theorem IsClosing.exists_isTorusCut (hj : IsClosing T oN oZ w j u) (i₀ : Fin n) :
    ∃ e : Ball Z, (∀ y ∈ e.core, y ∉ w ∧ ∃ z s, s < -1 ∧ u i₀ (z, s) = y) ∧
      ∀ {K : Type} [TopologicalSpace K] [T2Space K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
        [IsManifold (𝓡 3) ∞ K] {oK : Manifold.Orientation (𝓡 3) K}
        {b : Bool → EuclideanSpace ℝ (Fin 3) → Z} {q : Z → K}, IsHandle b q →
        (∀ x, b true x ∈ e.core ∧ 1 / 4 < e.toFun (b true x) 0) →
        (∀ x, b false x ∈ e.core ∧ e.toFun (b false x) 0 < -(1 / 4)) →
        (∀ y ∈ outside b, oZ.PreservesAt oK q y) →
        ∃ (V : Fin n ⊕ Bool → Circle × ℂ → N) (j' : N → K)
          (U : Option (Fin n) → (Circle × Circle) × ℝ → K)
          (m : Fin n ⊕ Bool → Option (Fin n) × Bool)
          (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
          IsTorusCut oN oK V j' U m ∧ IsHopfCut L.carrier oN V m h ∧ (∀ i, ∃ k, (m k).1 = i) ∧
          (∀ s, (m (.inr s)).1.getD i₀ = i₀) ∧
          (∀ i z s, U i (z, s) ∈ collarFibre (u (i.getD i₀)) b q z) ∧
          ∀ z x, hopfCollar (z, x) ∈ hopfCap →
            h (hopfCollar (z, x)) ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} →
            j' (h (hopfCollar (z, x))) ∈ collarFibre (u i₀) b q z := by
  classical
  have : Nonempty N := ⟨T i₀ 0⟩
  let l : Fin n → ℝ := fun i => if i = i₀ then -5 else 0
  obtain ⟨ψ, V₁, hψ, hV₁, hVd, hVL, hVr, hV⟩ := hj.exists_tubes l
  obtain ⟨e, he⟩ := exists_ball_collar (hj.isOpenEmbedding i₀).injective (hj.isLocalDiffeomorph i₀)
    (hj.preimage_curve i₀)
  refine ⟨e, fun y hy => ⟨(he y hy).1, ?_⟩, ?_⟩
  · obtain ⟨-, h1, s, t, -, -, hz⟩ := he y hy
    exact ⟨_, _, by linarith [(abs_le.1 h1).2], hz⟩
  intro K _ _ _ _ oK b q hq hbt hbf hqo
  obtain ⟨g, c, W, hcg, hgs, hg1, ⟨hcd, hci, hcr, hco⟩, hWe, hWd, hWh, hWc, hWr, hWx⟩ :=
    exists_disjoint_hopfTubes
  have hβ : ∀ x, ∃ p, u i₀ p = b true x ∧ p.2 ∈ Ioo (-4) (-1) ∧ c p ∉ hopfCap := fun x => by
    obtain ⟨-, h1, s, t, hs, ht, hz⟩ := he _ (hbt x).1
    have h2 : -5 + 4 * e.toFun (b true x) 0 ∈ Ioo (-4 : ℝ) (-1) :=
      ⟨by linarith [(hbt x).2], by linarith [(abs_le.1 h1).2]⟩
    exact ⟨_, hz, h2, hcg _ ▸ hopfCollar_notMem_hopfCap hs ht (hg1 _ (Ioo_subset_Icc_self h2))⟩
  choose β hβu hβs hβc using hβ
  have hβi : Injective β := fun x y h => (hq.isOpenEmbedding true).injective (by
    rw [← hβu, ← hβu, h])
  have hβd : IsLocalDiffeomorph (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ β := fun x =>
    Manifold.isLocalDiffeomorphAt_of_comp_left (hj.isOpenEmbedding i₀).injective
      (hj.isLocalDiffeomorph i₀ _) (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hq.isLocalDiffeomorph true x) (.of_forall fun x => (hβu x).symm))
  have hcβ := hcd.comp' hβd
  obtain ⟨f, hfi, hfu, hfd, hf⟩ := Manifold.exists_inversion_chart
    (hcβ.isOpenEmbedding' (hci.comp hβi)) hcβ
  have hJ : IsJoin L.carrier j ψ (u i₀) c b β f :=
    { isClosed := L.isClosed_carrier
      isLocalDiffeomorphAt := hj.isLocalDiffeomorphAt
      apply_inverse := hψ
      exists_apply_eq := hj.exists_apply_eq i₀
      injective_left := (hj.isOpenEmbedding i₀).injective
      isLocalDiffeomorph_left := hj.isLocalDiffeomorph i₀
      injective_right := hci
      injective_ball := hβi
      isLocalDiffeomorph_right := hcd
      apply_true := fun x => ⟨(hβu x).symm, hβs x⟩
      apply_false := fun x => by
        obtain ⟨-, -, s, t, -, -, hz⟩ := he _ (hbf x).1
        exact ⟨_, _, by linarith [(hbf x).2], hz.symm⟩
      injOn := hfi
      image_eq := hfu
      isLocalDiffeomorphAt_coord := hfd
      apply_coord := hf }
  obtain ⟨j', hj1, hj2⟩ := hJ.exists_map hq
  have hnb : ∀ i p, (i = i₀ → p.2 ∈ Ioo (-6) (-4) ∨ -1 < p.2) → ∀ s x, u i p ≠ b s x :=
    fun i p hp s x hx => by
      cases s
      · obtain ⟨z, s, hs, h1⟩ := hJ.apply_false x
        obtain ⟨rfl, rfl⟩ := hj.eq_of_apply_eq (hx.trans h1)
        rcases hp rfl with h2 | h2
        · linarith [h2.1]
        · linarith
      · obtain ⟨rfl, rfl⟩ := hj.eq_of_apply_eq (hx.trans (hJ.apply_true x).1)
        have h1 := hβs x
        rcases hp rfl with h2 | h2
        · linarith [h2.2, h1.1]
        · linarith [h1.2]
  obtain ⟨U, hUd, hUp, hUi, hUs, hUc⟩ := hj.exists_collars hq hqo hnb
  have hψu : ∀ i p, ψ (u i p) ∉ L.carrier ∧ j (ψ (u i p)) = u i p := fun i p => by
    obtain ⟨y, hy, h⟩ := hj.exists_apply_eq i p
    rw [← h, (hψ y hy).1]
    exact ⟨hy, rfl⟩
  have hW0 : ∀ k p, W k p ≠ c (β 0) := fun k p => hWc k p _ (Ioo_subset_Icc_self (hβs 0))
  set h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N := fun x => ψ (b false (f x))
  have hhi : InjOn h {c (β 0)}ᶜ := hJ.injOn_place hq
  have hhd : ∀ x ≠ c (β 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x := fun x hx =>
    hJ.isLocalDiffeomorphAt_place hq hx
  have hhL : ∀ x, h x ∉ L.carrier := fun x => (hJ.apply_ball (f x)).1
  let V : Fin n ⊕ Bool → Circle × ℂ → N := Sum.elim V₁ fun k => h ∘ W k
  have hVd' : ∀ k, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V k) := by
    rintro (i | k)
    · exact (hV₁ i).2
    · exact fun p => ((hWe k).2 p).comp _ _ (hhd _ (hW0 k p))
  have hVe' : ∀ k, IsOpenEmbedding (V k) := by
    rintro (i | k)
    · exact (hV₁ i).1
    · exact (hVd' (Sum.inr k)).isOpenEmbedding' fun p p' h1 =>
        (hWe k).1.injective (hhi (hW0 k p) (hW0 k p') h1)
  have key : ∀ i p x, V₁ i p ≠ h x := fun i p x h1 => by
    obtain h2 | ⟨z, s, hs, h2⟩ := hV i p
    · exact hhL x (h1 ▸ h2)
    · obtain ⟨z', s', hs', h3⟩ := hJ.apply_false (f x)
      have h4 := (hψu i _).2.symm.trans
        ((congrArg j (h2.symm.trans (h1.trans (congrArg ψ h3)))).trans (hψu i₀ _).2)
      obtain ⟨rfl, h5⟩ := hj.eq_of_apply_eq h4
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h5
      simp only [l, if_pos] at hs
      linarith
  have hVp : ∀ k k' p p', V k p = V k' p' → k = k' := by
    rintro (i | k) (i' | k') p p' h1
    · exact congrArg Sum.inl (hVd i i' p p' h1)
    · exact absurd h1 (key i p _)
    · exact absurd h1.symm (key i' p' _)
    · exact congrArg Sum.inr (hWd k k' p p' (hhi (hW0 k p) (hW0 k' p') h1))
  let m : Fin n ⊕ Bool → Option (Fin n) × Bool :=
    Sum.elim (fun i => (if i = i₀ then none else some i, false)) fun k =>
      bif k then (some i₀, false) else (none, true)
  -- The map in the tubes.
  have hap : ∀ k (a a' : Circle) (r : ℝ), 1 ≤ r → r < 2 → j' (V k (a, r * a')) =
      U (m k).1 (if (m k).2 then ((a', a), Real.log r) else ((a, a'), -Real.log r)) := by
    intro k a a' r hr hr2
    have hr0 : 0 < r := by linarith
    have h1 := Real.log_nonneg hr
    have h2 := (Real.log_lt_log hr0 hr2).le
    have h3 := Real.log_two_lt_d9
    have h4 : |Real.log r| ≤ Real.log 2 := by rwa [abs_of_nonneg h1]
    have h5 : |-Real.log r| ≤ Real.log 2 := by rwa [abs_neg]
    rcases k with i | _ | _
    · have h6 : u i ((a, a'), l i - Real.log r) ∈ outside b := mem_outside_iff.2 fun s x hx =>
        absurd hx (hnb _ _ (fun hi => Or.inl (by
          simp only [l, if_pos hi]
          constructor <;> linarith)) s x)
      have h7 : j' (V₁ i (a, r * a')) = q (u i ((a, a'), l i - Real.log r)) := by
        rw [hVr i a a' r hr0 hr2.le, hj1 _ (hψu _ _).1 ((hψu _ _).2.symm ▸ h6), (hψu _ _).2]
      refine h7.trans ?_
      by_cases hi : i = i₀
      · subst hi
        simp [m, l, (hUs _ _ h5).1, sub_eq_add_neg]
      · simp [m, l, (hUs _ _ h5).2, hi]
    · have h6 := (hWr a a' r hr0 hr2.le).1
      have h7 : u i₀ ((a', a), -5 + Real.log r) ∈ outside b := mem_outside_iff.2 fun s x hx =>
        absurd hx (hnb _ _ (fun _ => Or.inl (by constructor <;> linarith)) s x)
      exact (congrArg (fun x => j' (h x)) h6).trans ((hj2 _ (h6 ▸ hW0 false _) h7).trans
        (hUs _ _ h4).1.symm)
    · have h6 := (hWr a a' r hr0 hr2.le).2
      have h7 : u i₀ ((a, a'), -Real.log r) ∈ outside b := mem_outside_iff.2 fun s x hx =>
        absurd hx (hnb _ _ (fun _ => Or.inr (by linarith)) s x)
      exact (congrArg (fun x => j' (h x)) h6).trans ((hj2 _ (h6 ▸ hW0 true _) h7).trans
        ((hUs _ _ h5).2 i₀).symm)
  -- The outside of the tubes.
  have hT : ∀ (R : Set ℝ) (y : N), 0 ∈ R → y ∉ ⋃ k, V k '' {p | ‖p.2‖ ∈ R} → y ∉ L.carrier ∧
      (∀ z s, -5 ≤ s → Real.exp (-5 - s) ∈ R → j y ≠ u i₀ (z, s)) ∧ (∀ x ∉ range c, y ≠ h x) ∧
      ∀ p, y = h (c p) → (p.2 ≤ -5 → Real.exp (p.2 + 5) ∉ R) ∧ (0 ≤ p.2 → Real.exp (-p.2) ∉ R) := by
    intro R y h0 hy
    have hy' : ∀ k p, ‖p.2‖ ∈ R → V k p ≠ y := fun k p hp h1 => hy (mem_iUnion.2 ⟨k, p, hp, h1⟩)
    have hr : ∀ (r : ℝ) (a : Circle), 0 < r → ‖(r * a : ℂ)‖ = r := fun r a hr => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le]
    have hyL : y ∉ L.carrier := fun h1 => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h1
      exact hy' (Sum.inl i) (Circle.exp t, 0) (by simpa using h0) (hVL i t)
    refine ⟨hyL, fun z s hs hR h1 => ?_, fun x hx h1 => ?_, fun p h1 =>
      ⟨fun hp hR => ?_, fun hp hR => ?_⟩⟩
    · refine hy' (Sum.inl i₀) (z.1, Real.exp (-5 - s) * z.2) (by rwa [hr _ _ (Real.exp_pos _)]) ?_
      refine (hVr i₀ z.1 z.2 _ (Real.exp_pos _) ?_).trans ?_
      · linarith [Real.exp_le_one_iff.2 (show -5 - s ≤ 0 by linarith)]
      · rw [Real.log_exp, ← (hψ y hyL).1, h1]
        simp [l]
    · obtain ⟨k, a, rfl⟩ := mem_iUnion.1 (hWh.ge (by_contra fun h2 => hx (hcr.ge h2)))
      exact hy' (Sum.inr k) (a, 0) (by simpa using h0) h1.symm
    · refine hy' (Sum.inr false) (p.1.2, Real.exp (p.2 + 5) * p.1.1)
        (by rwa [hr _ _ (Real.exp_pos _)])
        ((congrArg h ((hWr p.1.2 p.1.1 _ (Real.exp_pos _) ?_).1.trans ?_)).trans h1.symm)
      · linarith [Real.exp_le_one_iff.2 (show p.2 + 5 ≤ 0 by linarith)]
      · rw [Real.log_exp]
        exact congrArg (fun s => c (p.1, s)) (by ring)
    · refine hy' (Sum.inr true) (p.1.1, Real.exp (-p.2) * p.1.2) (by rwa [hr _ _ (Real.exp_pos _)])
        ((congrArg h ((hWr p.1.1 p.1.2 _ (Real.exp_pos _) ?_).2.trans ?_)).trans h1.symm)
      · linarith [Real.exp_le_one_iff.2 (show -p.2 ≤ 0 by linarith)]
      · rw [Real.log_exp]
        exact congrArg (fun s => c (p.1, s)) (by ring)
  have hin : ∀ y ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}, y ∉ L.carrier ∧
      (∀ z s, -5 ≤ s → j y ≠ u i₀ (z, s)) ∧ (j y ∈ outside b ∨
        ∃ p, c p ≠ c (β 0) ∧ p.2 ∈ Ioo (-5) 0 ∧ u i₀ p ∈ outside b ∧ y = h (c p)) := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := hT (Iic 1) y (mem_Iic.2 zero_le_one) hy
    have h5 : ∀ z s, -5 ≤ s → j y ≠ u i₀ (z, s) := fun z s hs =>
      h2 z s hs (Real.exp_le_one_iff.2 (by linarith))
    refine ⟨h1, h5, hJ.mem_outside_or h1 (fun z s hs => h5 z s hs.le) h3 Ioo_subset_Icc_self
      fun p hp => ⟨lt_of_not_ge fun h6 => (h4 p hp).1 h6 (Real.exp_le_one_iff.2 (by linarith)),
        lt_of_not_ge fun h6 => (h4 p hp).2 h6 (Real.exp_le_one_iff.2 (by linarith))⟩⟩
  have hloc : ∀ y ∉ ⋃ k, V k '' {p | ‖p.2‖ < 1},
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j' y ∧ oN.PreservesAt oK j' y := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := hT (Iio 1) y (mem_Iio.2 zero_lt_one) hy
    obtain h5 | ⟨p, hp, -, hpb, rfl⟩ := hJ.mem_outside_or h1 (fun z s hs =>
      h2 z s hs.le (Real.exp_lt_one_iff.2 (by linarith))) h3 subset_rfl
        fun p hp => ⟨le_of_not_gt fun h6 => (h4 p hp).1 h6.le (Real.exp_lt_one_iff.2 (by linarith)),
          le_of_not_gt fun h6 => (h4 p hp).2 h6.le (Real.exp_lt_one_iff.2 (by linarith))⟩
    · exact ⟨hJ.isLocalDiffeomorphAt_map hq hj1 h1 h5,
        hJ.preservesAt_map hq hj1 hj.preservesAt hqo h1 h5⟩
    · exact ⟨hJ.isLocalDiffeomorphAt_map_place hq hj2 hp hpb,
        hJ.preservesAt_map_place hq hj1 hj2 hj.preservesAt (hj.preserves i₀) hco hqo hp hpb⟩
  have hsub : ⋃ k, V k '' {p | ‖p.2‖ < 1} ⊆ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} :=
    iUnion_mono fun k => image_mono fun p hp => show ‖p.2‖ ≤ 1 from le_of_lt hp
  have hcap : ∀ x ∈ hopfCap, x ≠ c (β 0) := fun x hx h1 => hβc 0 (h1 ▸ hx)
  refine ⟨V, j', U, m, h, ?_, ⟨hhi.mono hcap, fun x hx => hhd x (hcap x hx),
    fun x hx => hJ.preservesAt_place hq hj1 hj2 hj.preservesAt (hj.preserves i₀) hco hqo
      (hcap x hx), fun x hx => ⟨hhL x, ?_⟩, ?_, fun k a a' r hr => ?_⟩, fun o => ?_, fun k => ?_,
    hUc, fun z x hx hy => ?_⟩
  · exact
      { isOpenEmbedding_tube := hVe'
        isLocalDiffeomorph_tube := hVd'
        disjoint_tube := fun k k' hk => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨p', hp'⟩ =>
          hk (hVp k k' p p' (hp.trans hp'.symm))
        isOpenEmbedding := fun o => (hUd o).isOpenEmbedding' fun p p' h1 => (hUi o o p p' h1).2
        isLocalDiffeomorph := hUd
        preserves := hUp
        disjoint := fun o o' ho => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨p', hp'⟩ =>
          ho (hUi o o' p p' (hp.trans hp'.symm)).1
        injOn := (hJ.injOn_map hq hj1 hj2).mono hin
        isLocalDiffeomorphAt := fun y hy => (hloc y fun h1 => hy (hsub h1)).1
        preservesAt := fun y hy => (hloc y fun h1 => hy (hsub h1)).2
        injective := injective_sides i₀
        apply_tube := fun k a a' r hr => hap k a a' r hr.le
        frontier_subset := fun x hx => by
          obtain ⟨k, a, a', rfl⟩ := exists_eq_of_mem_frontier hVe' (fun y hy => (hloc y hy).1) hx
          have h1 := hap k a a' 1 le_rfl one_lt_two
          rw [Complex.ofReal_one, one_mul, Real.log_one, neg_zero] at h1
          refine mem_iUnion.2 ⟨(m k).1, if (m k).2 then (a', a) else (a, a'), ?_⟩
          rw [h1]
          split_ifs <;> rfl }
  · rintro i ⟨p, hp⟩
    exact key i p x hp
  · refine Subset.antisymm (iUnion_subset ?_) (union_subset ?_ ?_)
    · rintro (i | k) _ ⟨a, rfl⟩
      · obtain ⟨t, rfl⟩ := Circle.exp_surjective a
        exact Or.inl (mem_of_eq_of_mem (hVL i t) (L.apply_mem_carrier i t))
      · exact Or.inr ⟨_, hWh.le (mem_iUnion.2 ⟨k, a, rfl⟩), rfl⟩
    · intro y hy
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨Sum.inl i, Circle.exp t, hVL i t⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, a, rfl⟩ := mem_iUnion.1 (hWh.ge hx)
      exact mem_iUnion.2 ⟨Sum.inr k, a, rfl⟩
  · obtain ⟨x, hx, h1⟩ := hWx k a a' r hr
    refine ⟨_, hopfCollar_mem_hopfCap hx _, congrArg h h1, _, ⟨?_, mem_univ x⟩, rfl⟩
    cases k <;> rfl
  · rcases o with _ | i
    · exact ⟨Sum.inl i₀, by simp [m]⟩
    · by_cases hi : i = i₀
      · exact ⟨Sum.inr true, by simp [m, hi]⟩
      · exact ⟨Sum.inl i, by simp [m, hi]⟩
  · cases k <;> rfl
  · obtain ⟨s, rfl⟩ := hgs x
    rw [← hcg (z, s)] at hx hy ⊢
    obtain ⟨-, -, -, h4⟩ := hT (Iic 1) _ (mem_Iic.2 zero_le_one) hy
    have hs : s ∈ Ioo (-5) 0 :=
      ⟨lt_of_not_ge fun h6 => (h4 _ rfl).1 h6 (Real.exp_le_one_iff.2 (by simp; linarith)),
        lt_of_not_ge fun h6 => (h4 _ rfl).2 h6 (Real.exp_le_one_iff.2 (by simp; linarith))⟩
    have hb' : ∀ s' x, b s' x ≠ u i₀ (z, s) := fun s' x h1 => by
      cases s'
      · obtain ⟨z', s', hs', h2⟩ := hJ.apply_false x
        obtain ⟨-, h3⟩ := hj.eq_of_apply_eq (h2.symm.trans h1)
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h3
        linarith [hs.1]
      · obtain ⟨-, h3⟩ := hj.eq_of_apply_eq ((hβu x).trans h1)
        exact hβc x (h3 ▸ hx)
    refine ⟨u i₀ (z, s), ⟨⟨s, abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, hb'⟩, ?_⟩
    exact (hj2 _ (hcap _ hx) (mem_outside_iff.2 fun s' x h1 => absurd h1.symm (hb' s' x))).symm

end FurtherProofs.TightWeb

end
