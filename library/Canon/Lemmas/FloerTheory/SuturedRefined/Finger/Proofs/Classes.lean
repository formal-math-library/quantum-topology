/-
Lemmas only: the Spin^c structures of corresponding generators across a small finger.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Finger.Resolved
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Upper
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators

/-!
# The structures across a finger

At a tangency the cores are pushed off inside a window, which gives a diagram with the crossings
of the cores but the tangency.  The small waves on both sides come from its upper circles by
isotopies that move these crossings along short segments of the bands.  So a generator on the side
without births and a generator made of points close to its own along the bands have one structure,
that of the generator of the pushed diagram between them.

## Main results

* `FarFloer.Sutured.exists_classes_finger`: corresponding generators have one structure.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Sutured
open FloerAnalysis.Isotopy (AmbientIsotopy IsBandFamily IsCircleSystem bandCurve wave
  isCircleSystem_comp_exp)
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

variable {D : BalancedDiagram γ} {G : Fin D.size → ℝ × ℝ → D.Surface} {K : Set D.Surface}

/-- Distinct points of one generator of a diagram whose upper circles are small graphs in bands
lie in distinct bands. -/
theorem band_index_injective (hG : IsBandFamily K G) {w : Fin D.size → ℝ → ℝ}
    (hw : IsSmallFamily w) {E : BalancedDiagram γ}
    (hu : E.inclusion '' circleSet E.upper =
      D.inclusion '' ⋃ i, range fun v => G i (v, w i v))
    {x : E.Generator} {p : Fin E.size → E.Surface}
    (hp : SymmetricProductSpace.mk p = (x : E.SymProduct)) {r : Fin D.size → D.Surface}
    (hr : Injective r) (hrange : range (E.inclusion ∘ p) = D.inclusion '' range r)
    {i : Fin D.size → Fin D.size} {v : Fin D.size → ℝ}
    (hi : ∀ k, r k = G (i k) (v k, w (i k) (v k))) : Injective i := by
  have := D.t2Space_surface
  have := E.t2Space_surface
  intro k l hkl
  by_contra hne
  set c : Fin D.size → Circle → D.Surface := fun j =>
    Manifold.circleDescent fun v => G j (v, w j v)
  have hsys := hw.isCircleSystem hG
  have hcr : ∀ j, range (c j) = range fun v => G j (v, w j v) := fun j =>
    Manifold.range_circleDescent (hsys.periodic j)
  have hdisj : Pairwise fun a b => Disjoint (range (c a)) (range (c b)) := fun a b hab => by
    show Disjoint (range (c a)) (range (c b))
    rw [hcr, hcr]
    exact hsys.disjoint hab
  obtain ⟨σ, τ, -, hτ, -⟩ := E.exists_perm_mem_circles hp
  obtain ⟨j, hj⟩ := SmallIsotopy.exists_range_eq_of_circleSet_eq
    (a := fun a => E.inclusion ∘ E.upper a) (a' := fun b => D.inclusion ∘ c b)
    (fun a => E.isEmbedding.comp (E.upper_isSmoothEmbedding a).isEmbedding)
    (fun b => D.isEmbedding.comp (hsys.isSmoothEmbedding_circleDescent b).isEmbedding)
    (SmallIsotopy.pairwise_disjoint_comp E.isEmbedding.injective E.upper_pairwise_disjoint)
    (SmallIsotopy.pairwise_disjoint_comp D.isEmbedding.injective hdisj)
    (by simp only [Manifold3.circleSet_comp]; rw [hu]; simp only [circleSet, hcr]) (i k)
  have key : ∀ a, i a = i k → ∃ b, E.inclusion (p b) = D.inclusion (r a) ∧ τ b = j := by
    intro a ha
    obtain ⟨b, hb⟩ := hrange.symm.subset (mem_image_of_mem _ (mem_range_self a))
    refine ⟨b, hb, by_contra fun hne' => ?_⟩
    have hm : D.inclusion (r a) ∈ range (E.inclusion ∘ E.upper j) := by
      rw [← hj, range_comp, hcr, ← ha, hi a]
      exact mem_image_of_mem _ ⟨v a, rfl⟩
    rw [← hb, comp_apply, range_comp] at hm
    obtain ⟨z, hz, he⟩ := hm
    exact disjoint_left.1 (E.upper_pairwise_disjoint hne') (hτ b)
      (E.isEmbedding.injective he ▸ hz)
  obtain ⟨b, hb, hbj⟩ := key k rfl
  obtain ⟨b', hb', hbj'⟩ := key l hkl.symm
  exact hne (hr (D.isEmbedding.injective
    (hb.symm.trans ((congrArg (fun a => E.inclusion (p a))
      (τ.injective (hbj.trans hbj'.symm))).trans hb'))))

/-- The upper circles carried by a push of graphs. -/
theorem image_circleSet_of_graphPush {f g : Fin D.size → ℝ → ℝ} {L : Set D.Surface}
    {A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ}
    (hA : ∀ i v, A.map 1 (G i (v, f i v)) = G i (v, g i v)) :
    A.map 1 '' (⋃ i, range fun v => G i (v, f i v)) = ⋃ i, range fun v => G i (v, g i v) := by
  simp only [image_iUnion, ← range_comp]
  exact iUnion_congr fun i => congrArg range (funext fun v => hA i v)

/-- **The structures across a finger.**  With short enough shifts, for all small fingers, a
generator on the side without births and one on the other side made of points close to its points
along the bands have one structure, provided classes of crossings depend on surface and circles
alone. -/
theorem exists_classes_finger (D : BalancedDiagram γ)
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    {G : Fin D.size → ℝ × ℝ → D.Surface} {K : Set D.Surface} (hG : IsBandFamily K G)
    {g : Fin D.size → ℝ → ℝ} (hg : IsSmallFamily g)
    (hupper : circleSet D.upper = ⋃ i, range fun v => G i (v, g i v))
    {s : ℝ} {i₀ : Fin D.size} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : Signs.IsTangencyAt G (fun _ u => s * Real.sin u) (fun j => D.lower j ∘ Circle.exp)
      i₀ u₀ q ρ) :
    ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ E E' : BalancedDiagram γ,
      range E.inclusion = range D.inclusion → range E'.inclusion = range D.inclusion →
      E.inclusion '' circleSet E.lower = D.inclusion '' circleSet D.lower →
      E'.inclusion '' circleSet E'.lower = D.inclusion '' circleSet D.lower →
      E.inclusion '' circleSet E.upper =
        D.inclusion '' circleSet (bandCurve G (-(c * s), 0)) →
      E'.inclusion '' circleSet E'.upper = D.inclusion '' circleSet (bandCurve G (c * s, 0)) →
      E.size = D.size → E'.size = D.size →
      ∀ r r' : Fin D.size → D.Surface, (∀ k, r k ∈ range (D.lower k)) →
        (∀ k, ∃ i, ∃ a b : ℝ × ℝ, |a.2| < 1 ∧ |b.2| < 1 ∧ |a.1 - b.1| < δ ∧
          G i a = r k ∧ G i b = r' k) →
        ∀ sp, E.HasClassAt (D.inclusion '' range r) sp →
        ∀ sp', E'.HasClassAt (D.inclusion '' range r') sp' → sp = sp' := by
  classical
  have := D.t2Space_surface
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : SigmaCompactSpace D.Surface := inferInstance
  have hα : IsCircleSystem (∅ : Set D.Surface) fun j => D.lower j ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_pairwise_disjoint
      fun i => disjoint_empty _
  have hlrange : ∀ j, range (D.lower j ∘ Circle.exp) = range (D.lower j) := fun j =>
    Circle.exp_surjective.range_comp (D.lower j)
  obtain ⟨b, hb, htr, hb0⟩ := exists_resolved W hG
  -- the resolved diagram
  obtain ⟨L, hL, Φ, hΦ, -⟩ := exists_graphPush hG hg hb
  set u : Fin D.size → Circle → D.Surface := fun j => Φ.map 1 ∘ D.upper j
  have huset : circleSet u = ⋃ i, range fun v => G i (v, b i v) := by
    simp only [u, Manifold3.circleSet_comp, hupper]
    exact image_circleSet_of_graphPush hΦ
  have hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (u j) := fun j =>
    (D.upper_isSmoothEmbedding j).diffeomorph_comp (Φ.map 1)
  have hud : Pairwise fun a a' => Disjoint (range (u a)) (range (u a')) :=
    SmallIsotopy.pairwise_disjoint_comp (Φ.map 1).injective D.upper_pairwise_disjoint
  have hbsys := hb.isCircleSystem hG
  set cb : Fin D.size → Circle → D.Surface := fun j =>
    Manifold.circleDescent fun v => G j (v, b j v)
  have hcb : ∀ j, range (cb j) = range fun v => G j (v, b j v) := fun j =>
    Manifold.range_circleDescent (hbsys.periodic j)
  have hcbd : Pairwise fun a a' => Disjoint (range (cb a)) (range (cb a')) := fun a a' h => by
    show Disjoint (range (cb a)) (range (cb a'))
    rw [hcb, hcb]
    exact hbsys.disjoint h
  have hcbset : circleSet cb = circleSet u := by
    rw [huset]
    simp only [circleSet, hcb]
  choose idx hidx using SmallIsotopy.exists_range_eq_of_circleSet_eq (a := u) (a' := cb)
    (fun j => (hemb j).isEmbedding)
    (fun j => (hbsys.isSmoothEmbedding_circleDescent j).isEmbedding) hud hcbd hcbset
  choose idx' hidx' using SmallIsotopy.exists_range_eq_of_circleSet_eq (a := cb) (a' := u)
    (fun j => (hbsys.isSmoothEmbedding_circleDescent j).isEmbedding)
    (fun j => (hemb j).isEmbedding) hcbd hud hcbset.symm
  have hidxinj : Injective idx := fun a a' h => by
    by_contra hne
    exact disjoint_left.1 (hcbd hne) (mem_range_self 1)
      ((hidx a').symm.subset (h ▸ (hidx a).subset (mem_range_self 1)))
  have hcross : HeegaardFloer.CurveFamily.Crosses D.lower u := by
    have hβ : IsCircleSystem (∅ : Set D.Surface) fun j => u j ∘ Circle.exp :=
      isCircleSystem_comp_exp hemb hud fun i => disjoint_empty _
    have ht : FloerAnalysis.Isotopy.IsTransverse (fun j => D.lower j ∘ Circle.exp)
        fun j => u j ∘ Circle.exp := htr.of_range_eq hbsys hβ fun j =>
      ⟨idx' j, (Circle.exp_surjective.range_comp (u j)).trans ((hidx' j).trans (hcb _))⟩
    intro i j x y hxy
    have := ht.velocity_circleDescent hα hβ i j x y
    rw [Manifold.circleDescent_comp_exp, Manifold.circleDescent_comp_exp] at this
    exact this hxy
  obtain ⟨F⟩ := D.nonempty_slabFlow
  obtain ⟨w', hgl, hlow, hA, hB, -⟩ := F.exists_isPushed_pushedDiagram hL Φ hcross
  set E₀ := D.pushedDiagram hL Φ hcross hgl hlow hA hB
  have : Nonempty E₀.Surface := ⟨G i₀ (u₀, 0)⟩
  have : Finite E₀.Generator :=
    (FloerAnalysis.finite_generators E₀.isCurveFamily_lower E₀.isCurveFamily_upper
      E₀.transverse).to_subtype
  choose P hPl hPy using fun y : E₀.Generator => y.2.1
  choose Wd hWd hkey using fun y => exists_nhds_isGeneratorSpinc_upper E₀ hfield (P y)
  -- a radius for all the crossings
  have hlocal : ∀ (y : E₀.Generator) (k : Fin D.size), ∀ᶠ η in 𝓝 (0 : ℝ), ∀ (i : Fin D.size)
      (u : ℝ), G i (u, 0) = P y k → b i u = 0 → ∀ v t, |v - u| < η → |t| < η → ∀ θ ∈ Icc (0 : ℝ) 1,
        G i (v, b i v + θ * (t - b i v)) ∈ Wd y k := by
    intro y k
    by_cases hex : ∃ i u, G i (u, 0) = P y k ∧ b i u = 0
    swap
    · exact Eventually.of_forall fun η i u h h' => absurd ⟨i, u, h, h'⟩ hex
    obtain ⟨i, u, hu, hbu⟩ := hex
    have hGc : Tendsto (G i) (𝓝 (u, 0)) (𝓝 (P y k)) :=
      hu ▸ (hG.isBand i).contMDiff.continuous.tendsto _
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hGc (hWd y k))
    have hbc : Tendsto (b i) (𝓝 u) (𝓝 0) := hbu ▸ (hb i).1.continuous.tendsto u
    obtain ⟨ε', hε', hεb⟩ := Metric.eventually_nhds_iff.1
      (hbc.eventually (Metric.ball_mem_nhds 0 hε))
    refine Metric.eventually_nhds_iff.2 ⟨min ε ε', lt_min hε hε', fun {η} hη i' u' hu' _ v t hv ht
      θ hθ => ?_⟩
    rw [Real.dist_0_eq_abs] at hη
    have hηε : η < ε ∧ η < ε' := ⟨(le_abs_self η).trans_lt (hη.trans_le (min_le_left _ _)),
      (le_abs_self η).trans_lt (hη.trans_le (min_le_right _ _))⟩
    obtain rfl := hG.eq_of_apply_eq i' i (u', 0) (u, 0) (by simp) (by simp) (hu'.trans hu.symm)
    obtain ⟨-, n, hn⟩ := (hG.isBand i').injective (u', 0) (u, 0) (by simp) (by simp)
      (hu'.trans hu.symm)
    simp only at hn
    set v₀ := v - n * (2 * π)
    have hbv : b i' v₀ = b i' v := (hb i').2.1.sub_int_mul_eq n
    rw [← hbv, show v = v₀ + n * (2 * π) by simp [v₀], (hG.isBand i').periodic_int]
    refine hεW ?_
    have hv₀ : |v₀ - u| < η := by
      rw [show v₀ - u = v - u' by simp only [v₀]; linarith]
      exact hv
    have hb₀ := hεb (y := v₀) (by rw [Real.dist_eq]; linarith [hηε.2])
    rw [Real.dist_0_eq_abs] at hb₀
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    refine ⟨by linarith [hηε.1], abs_lt.2 ?_⟩
    exact (convex_Ioo (-ε) ε).add_smul_sub_mem (abs_lt.1 hb₀) (abs_lt.1 (ht.trans hηε.1)) hθ
  obtain ⟨η, hηW, hη⟩ := (((eventually_all.2 fun y => eventually_all.2 fun k => hlocal y k
    ).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  -- the waves
  have hwave : ∀ a : ℝ, |a| < 1 → IsSmallFamily (fun (_ : Fin D.size) v => a * Real.sin v) ∧
      circleSet (bandCurve G (a, 0)) = ⋃ i, range fun v => G i (v, a * Real.sin v) := fun a ha => by
    refine ⟨fun i => ⟨by fun_prop, fun v => by simp, fun v => ?_, fun v => ?_⟩,
      iUnion_congr fun i => ?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one v)).trans_lt ha
    · rw [deriv_const_mul _ Real.differentiableAt_sin, Real.deriv_sin, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one v)).trans_lt ha
    · rw [hG.range_bandCurve]
      exact congrArg range (funext fun v => by simp [wave])
  refine ⟨η / 2, half_pos hη, ?_⟩
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * s| < min 1 η := by
    have h : Tendsto (fun c : ℝ => |c * s|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
    exact nhdsWithin_le_nhds (h.eventually_lt_const (lt_min one_pos hη))
  filter_upwards [eventually_near_crossing W hG
      (fun j => (hlrange j).symm ▸
        (isCompact_range (D.lower_isSmoothEmbedding j).isEmbedding.continuous).isClosed)
      (half_pos hη), hsmall]
    with c hnear hc E E' hr hr' hl hl' hu hu' hsz hsz' r r' hrl hclose sp ⟨x, p, hp, hpr, hsp⟩ sp'
      ⟨x', p', hp', hpr', hsp'⟩
  have hneg : |-(c * s)| < 1 := by rw [abs_neg]; exact hc.trans_le (min_le_left _ _)
  obtain ⟨hwf, hwset⟩ := hwave _ hneg
  obtain ⟨hwf', hwset'⟩ := hwave _ (hc.trans_le (min_le_left _ _))
  choose i a a' ha ha' haa hGa hGa' using hclose
  -- the points lie on the waves
  have hon : ∀ (F : BalancedDiagram γ) (t : ℝ) (z : F.Generator) (f : Fin F.size → F.Surface),
      |t| < 1 → F.inclusion '' circleSet F.upper = D.inclusion '' circleSet (bandCurve G (t, 0)) →
      SymmetricProductSpace.mk f = (z : F.SymProduct) → ∀ (g : Fin D.size → D.Surface),
      range (F.inclusion ∘ f) = D.inclusion '' range g → ∀ k (i : Fin D.size) (a : ℝ × ℝ),
        |a.2| < 1 → G i a = g k → a.2 = t * Real.sin a.1 := by
    intro F t z f ht hset hf g hg k i a ha hGa
    obtain ⟨σ, τ, -, hτ, -⟩ := F.exists_perm_mem_circles hf
    obtain ⟨l, hl⟩ := hg.symm.subset (mem_image_of_mem _ (mem_range_self k))
    obtain ⟨y, hy, hye⟩ := hset.subset (mem_image_of_mem F.inclusion
      (mem_iUnion.2 ⟨τ l, hτ l⟩ : f l ∈ circleSet F.upper))
    rw [(hwave t ht).2] at hy
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 hy
    have he : G i a = G j (v, t * Real.sin v) :=
      hGa.trans ((D.isEmbedding.injective (hye.trans hl)).symm.trans hv.symm)
    have hb : |t * Real.sin v| < 1 := ((hwave t ht).1 j).2.2.1 v
    obtain rfl := hG.eq_of_apply_eq i j a (v, _) ha hb he
    obtain ⟨h2, n, hn⟩ := (hG.isBand i).injective a (v, _) ha hb he
    simp only at h2 hn
    rw [h2, show a.1 = v + n * (2 * π) by linarith, Real.sin_add_int_mul_two_pi]
  have hay : ∀ k, (a k).2 = -(c * s) * Real.sin (a k).1 := fun k =>
    hon E _ x p hneg hu hp r hpr k (i k) (a k) (ha k) (hGa k)
  have hay' : ∀ k, (a' k).2 = c * s * Real.sin (a' k).1 := fun k =>
    hon E' _ x' p' (hc.trans_le (min_le_left _ _)) hu' hp' r' hpr' k (i k) (a' k) (ha' k) (hGa' k)
  have hrinj : Injective r := fun k l h => by
    by_contra hne
    exact disjoint_left.1 (D.lower_pairwise_disjoint hne) (hrl k) (h ▸ hrl l)
  -- the crossings of the cores near them
  choose v hv hvl hvne using fun k => hnear (i k) (a k).1 k (by
    rw [hlrange, show -(c * (s * Real.sin (a k).1)) = (a k).2 by rw [hay k]; ring]
    exact (hGa k).symm ▸ hrl k)
  have hiinj : Injective i := band_index_injective hG hwf (hu.trans (congrArg _ hwset)) hp hrinj hpr
    (v := fun k => (a k).1) fun k => by rw [← hay k]; exact (hGa k).symm
  set P₀ : Fin D.size → D.Surface := fun k => G (i k) (v k, 0)
  have hP₀l : ∀ k, P₀ k ∈ range (D.lower k) := fun k => hlrange k ▸ hvl k
  have hbv : ∀ k, b (i k) (v k) = 0 := fun k => hb0 _ _ k (hvl k) (hvne k)
  have hmem : SymmetricProductSpace.mk P₀ ∈ HeegaardFloer.torus (range ∘ E₀.lower) ∩
      HeegaardFloer.torus (range ∘ E₀.upper) := by
    let e : Fin D.size ≃ Fin D.size := Equiv.ofBijective (idx ∘ i)
      (Finite.injective_iff_bijective.1 (hidxinj.comp hiinj))
    refine ⟨⟨P₀, hP₀l, rfl⟩, P₀ ∘ e.symm, fun j => ?_,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2
        ⟨e, funext fun k => (congrArg P₀ (e.symm_apply_apply k)).symm⟩⟩
    obtain ⟨k, rfl⟩ := e.surjective j
    show P₀ (e.symm (e k)) ∈ range (u (idx (i k)))
    rw [e.symm_apply_apply, ← hidx, hcb]
    exact ⟨v k, by simp only [hbv, P₀]⟩
  set y : E₀.Generator := ⟨_, hmem⟩
  have hPy₀ : P y = P₀ := FloerAnalysis.HS.eq_of_mk_eq_of_subordinate D.lower_pairwise_disjoint
    (hPl y) hP₀l (hPy y)
  obtain ⟨sy, hsy, -⟩ := E₀.existsUnique_isGeneratorSpinc y
  -- either side
  have hside : ∀ (F : BalancedDiagram γ) (t : ℝ) (z : F.Generator) (f : Fin F.size → F.Surface)
      (g : Fin D.size → D.Surface) (e : Fin D.size → ℝ × ℝ) (sf : γ.Spinc),
      |t| < min 1 η → range F.inclusion = range D.inclusion →
      F.inclusion '' circleSet F.lower = D.inclusion '' circleSet D.lower →
      F.inclusion '' circleSet F.upper = D.inclusion '' circleSet (bandCurve G (t, 0)) →
      F.size = D.size → SymmetricProductSpace.mk f = (z : F.SymProduct) →
      range (F.inclusion ∘ f) = D.inclusion '' range g →
      (∀ k, G (i k) (e k) = g k ∧ (e k).2 = t * Real.sin (e k).1 ∧ |(e k).1 - v k| < η) →
      F.IsGeneratorSpinc z sf → sf = sy := by
    intro F t z f g e sf ht hFr hFl hFu hFs hf hfr he hsf
    obtain ⟨hwt, hwtset⟩ := hwave t (ht.trans_le (min_le_left _ _))
    obtain ⟨L', hL', Ψ, hΨ, hΨt⟩ := exists_graphPush hG hb hwt
    have hup : F.inclusion '' circleSet F.upper =
        E₀.inclusion '' (Ψ.map 1 '' circleSet E₀.upper) := by
      show _ = D.inclusion '' (Ψ.map 1 '' circleSet u)
      rw [huset, image_circleSet_of_graphPush hΨ, hFu, hwtset]
    obtain ⟨_, _, _, _, hfinj⟩ := F.exists_perm_mem_circles hf
    choose l hl using fun k => hfr.symm.subset (mem_image_of_mem D.inclusion (mem_range_self k))
    have hlinj : Injective l := by
      refine (Finite.injective_iff_surjective_of_equiv (finCongr hFs.symm)).2 fun m => ?_
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hfr.subset (mem_range_self m)
      exact ⟨k, hfinj (F.isEmbedding.injective ((hl k).trans hk))⟩
    have hsy' : F.IsGeneratorSpinc z sy := by
      refine hkey y y ((hPy y).trans rfl) hL' Ψ F hFr hFl hup hFs z
        (fun m => f (l (Fin.cast hFs m))) ?_ (fun m => ?_) sy hsy
      · rw [← hf]
        exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨(Equiv.ofBijective _
          ((Finite.injective_iff_bijective).1 (hlinj.comp (Fin.cast_injective hFs)))).symm,
            funext fun m => congrArg f
              (Equiv.ofBijective_apply_symm_apply (l ∘ Fin.cast hFs) _ m).symm⟩
      · set k := Fin.cast hFs m
        obtain ⟨hgk, hey, hev⟩ := he k
        refine ⟨G (i k) ((e k).1, b (i k) (e k).1), ?_, fun σ _ => ?_⟩
        · exact (hl k).trans (congrArg D.inclusion (hgk.symm.trans
            ((congrArg (G (i k))
              (show e k = ((e k).1, t * Real.sin (e k).1) from Prod.ext rfl hey)).trans
                (hΨ (i k) (e k).1).symm)))
        · obtain ⟨θ, hθ, hθeq⟩ := hΨt σ
          refine (congrArg (fun p : E₀.Surface => p ∈ Wd y k) (hθeq (i k) (e k).1)).mpr ?_
          refine hηW y k (i k) (v k) (congrFun hPy₀ k).symm (hbv k) (e k).1 _ hev ?_ θ hθ
          rw [abs_mul]
          exact ((mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one _)).trans_lt
            (ht.trans_le (min_le_right _ _)))
    exact (F.existsUnique_isGeneratorSpinc z).unique hsf hsy'
  rw [hside E (-(c * s)) x p r a sp (by rwa [abs_neg]) hr hl hu hsz hp hpr
      (fun k => ⟨hGa k, hay k, (hv k).trans (half_lt_self hη)⟩) hsp,
    hside E' (c * s) x' p' r' a' sp' hc hr' hl' hu' hsz' hp' hpr'
      (fun k => ⟨hGa' k, hay' k, by
        obtain ⟨h1, h2⟩ := abs_lt.1 (hv k)
        obtain ⟨h3, h4⟩ := abs_lt.1 (haa k)
        exact abs_lt.2 ⟨by linarith, by linarith⟩⟩) hsp']

end FarFloer.Sutured

end
