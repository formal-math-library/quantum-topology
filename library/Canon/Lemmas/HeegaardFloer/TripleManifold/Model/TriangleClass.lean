/-
Every class of triangles has a Spin^c structure on the four-manifold of its Heegaard triple.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.EdgeAngles
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.RayTrajectory
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.BumpClass

/-!
# The structure of a class of triangles

The four-manifold of a Heegaard triple has ends `M` and `N`, the unions of the first handlebody with
the second and the third one, and between them the product of the first handlebody and the interval.
Every class of triangles of the triple has a `Spin^c` structure there.

## Main result

* `FloerAnalysis.TripleManifold.IsGluing.exists_isTriangleSpinClass`: the structure.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3 TriangleSpinClass HeegaardFloer

variable {V : Fin 3 → Type} {X M N S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] [CompactSpace S] [∀ i, TopologicalSpace (V i)]
  [∀ i, T2Space (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  [∀ i, IsManifold (𝓡 3) ∞ (V i)] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] [CompactSpace X] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {k : ∀ i, S × ℝ → V i} {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X} {d : ℕ}
  {g : Fin 3 → Fin d → Circle → S} {z : S} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)} {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y} {c₀ : ∀ i, Option (Fin d) → V i}
  {e₀ : ∀ i, Option (Fin d) → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3))} {u : V 0 → M}
  {v : V 1 → M} {u' : V 0 → N} {v' : V 2 → N} {c : M × unitInterval → X} {e : N → X}

omit [Nonempty S] [CompactSpace S] in
/-- The angles of a tuple of points on disjoint circles are determined by the points and the
basepoint. -/
private theorem eq_of_insert_range_eq {a : Fin d → Circle → S} (ha : IsAttachingFamily a z)
    {θ θ' : Fin d → Circle}
    (h : insert z (range fun i => a i (θ i)) = insert z (range fun i => a i (θ' i))) : θ = θ' := by
  funext i
  have h1 : a i (θ i) ∈ insert z (range fun i => a i (θ' i)) := h ▸ .inr ⟨i, rfl⟩
  obtain h1 | ⟨l, hl⟩ := h1
  · exact (ha.2.2.2 (h1 ▸ mem_iUnion.2 ⟨i, mem_range_self _⟩)).elim
  · obtain rfl : l = i := by
      by_contra hli
      exact disjoint_left.1 (ha.2.1 hli) ⟨θ' l, rfl⟩ ⟨θ i, hl.symm⟩
    exact ((ha.1 l).isEmbedding.injective hl).symm

omit [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] [CompactSpace X] [T2Space M] in
/-- Positive normals of an end, from those of a handlebody. -/
private theorem isPositiveNormalAt_of_comp {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
    {oW : Manifold.Orientation (𝓡 3) W} {u : W → M} (hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u)
    (ho : oW.Preserves oM u) {e : M → X} {ε : W → X} (hε : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ε)
    (he : ∀ y, e (u y) = ε y)
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {y : W}
    {n : TangentSpace (𝓡 3) y} (h : IsPositiveNormalAt oW ε J y n) :
    IsPositiveNormalAt oM e J (u y) (mfderiv (𝓡 3) (𝓡 3) u y n) := by
  obtain rfl : (fun y => e (u y)) = ε := funext he
  exact h.map (hu.contMDiff.mdifferentiable (by simp) y) (ho y)
    (((hu y).contMDiffAt_comp_iff.1 (hε y)).mdifferentiableAt (by simp))

/-- **Every class of triangles has a `Spin^c` structure** on the four-manifold of its Heegaard
triple.  The maps `c` and `e` place its two ends there, which the handlebodies cover by `u`, `v` and
`u'`, `v'`; in between `c` places the product of the first handlebody and the interval. -/
theorem IsGluing.exists_isTriangleSpinClass (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hjo : ∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves oX (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i)) (hg : IsAttachingFamily (g 0) z)
    (hw : ∀ i, IsHandlebodyField (g i) z (k i) (w i) (c₀ i) (e₀ i))
    (hM : IsHandlebodyUnion (k 0) (k 1) (oV 0) (oV 1) oM u v)
    (hN : IsHandlebodyUnion (k 0) (k 2) (oV 0) (oV 2) oN u' v')
    (hcu : ∀ y t, c (u y, t) = j 0 (t, y)) (hcv : ∀ y, c (v y, 0) = j 1 (1, y))
    (heu : ∀ y, e (u' y) = j 0 (1, y)) (hev : ∀ y, e (v' y) = j 2 (0, y))
    {x y v₀ : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ g 0)) (torus (range ∘ g 1)) (torus (range ∘ g 2)) x y v₀) :
    ∃ s : SpinCStructure oX, IsTriangleSpinClass oM oN s c e (u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ)
      (v '' (k 1 '' (univ ×ˢ Ioi 0))ᶜ) (u' '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ)
      (v' '' (k 2 '' (univ ×ˢ Ioi 0))ᶜ) (fun p => u (k 0 (p, 0))) (fun p => u' (k 0 (p, 0)))
      (g 0) (g 1) (g 2) z ψ := by
  obtain ⟨wM, hwM, hwMu, hwMv⟩ := hM.exists_isCompatibleField (hV 0) (hV 1) (hw 0) (hw 1)
  obtain ⟨wN, hwN, hwNu, hwNv⟩ := hN.exists_isCompatibleField (hV 0) (hV 2) (hw 0) (hw 2)
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep ψ
  have hcf := Diag.isCurveFamily_of_isSmoothEmbedding hg.1 hg.2.1
  obtain ⟨θ', hθ', -, hθ'x⟩ := exists_edgeAngles hcf hu₀ hu₀ rfl z
  let θr : C(unitInterval, Fin d → Circle) := θ'.comp ((ContinuousMap.const _ 0).prodMk (.id _))
  have hx : x ∈ torus (range ∘ g 1) := by
    have h1 : -Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    rw [← hu₀.1 ⟨_, h1⟩ rfl]
    exact hu₀.2.2.2.2.1 _ (by simp) (by simp) (by simp)
  have hv₀ : v₀ ∈ torus (range ∘ g 2) := by
    have h1 : Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    rw [← hu₀.2.2.1 ⟨_, h1⟩ rfl]
    exact hu₀.2.2.2.2.2 _ (by simp) (by simp) (by simp)
  obtain ⟨e₁, Ω₁, U₁, h₁⟩ := exists_isMeeting (hV 0) (hV 1) (hw 0) (hw 1) (θ := θr 0)
    (((hθ'x 0).1.symm ▸ hx :))
  obtain ⟨e₂, Ω₂, U₂, h₂⟩ := exists_isMeeting (hV 0) (hV 2) (hw 0) (hw 2) (θ := θr 1)
    (((hθ'x 0).2.symm ▸ hv₀ :))
  let e' : ∀ i, Option (Fin d) → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3))
    | 0 => e₀ 0
    | 1 => e₁
    | 2 => e₂
  obtain ⟨s, hs⟩ := h.exists_spinC (e := e') hj hjo hV hcf.continuous (hw 0)
    (fun i => (hw i).contMDiff.continuous) (fun i => (hw i).apply_end) h₁ h₂ θr ⟨rfl, rfl⟩
  refine ⟨s, wM, wN, hwM, hwN, fun u₁ hu₁ hψ O hO hOs => ?_⟩
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_edgeAngles hcf hu₀ hu₁ hψ.symm z
  have hinj := (isClosedEmbedding_mk_curves hcf).injective
  have hθr (s) : θ (s, 0) = θr 0 ∧ θ (s, 1) = θr 1 :=
    ⟨hinj ((hθ s).1.trans (hθ'x 0).1.symm), hinj ((hθ s).2.trans (hθ'x 0).2.symm)⟩
  have hsub (i) : sheet k j e' (fun r => pointedTuple (g 0) z (θ (1, r))) i ⊆
      flowSurface c e (u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) (fun p => u (k 0 (p, 0)))
        (fun p => u' (k 0 (p, 0))) z wM wN u₁ := by
    have hp (r : unitInterval) : pointedTuple (g 0) z (θ (1, r)) i ∈ edgePoints z u₁ r := by
      rw [hθ1]
      cases i
      exacts [.inl rfl, .inr ⟨_, rfl⟩]
    have hp' (r : unitInterval) : pointedTuple (g 0) z (θ (1, r)) i ∈
        i.elim {z} fun i => range (g 0 i) := by
      cases i
      exacts [rfl, ⟨_, rfl⟩]
    rintro _ ((⟨r, y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · refine .inl ⟨r, _, hp r, u y, image_ray_subset_trajectory hM (hV 0) (hw 0) hwMu (hp' r)
        ⟨y, hy, rfl⟩, .inr ⟨y, ?_, rfl⟩, hcu y r⟩
      rintro ⟨q, hq, rfl⟩
      exact (((hw 0).isRayChart i).eq_of_mem_ray (hV 0).isOpenEmbedding.isEmbedding (hp' r)
        hy).2.not_gt hq.2
    · obtain ⟨K, _, _, h3, h4⟩ := h₁.exists_isRayChart i
      rw [← (hθr 1).1] at h4
      exact .inl ⟨0, _, hp 0, v y, image_ray_snd_subset_trajectory hM (hV 0) (hw 0) hwMu h3 h4
        ⟨y, hy, rfl⟩, .inl rfl, hcv y⟩
    · obtain ⟨K, _, _, h3, h4⟩ := h₂.exists_isRayChart i
      rw [← (hθr 1).2] at h4
      exact .inr ⟨_, hp 1, v' y, image_ray_snd_subset_trajectory hN (hV 0) (hw 0) hwNu h3 h4
        ⟨y, hy, rfl⟩, hev y⟩
  obtain ⟨J, hJs, hJp, hJ0, hJ1, hJ2⟩ := hs θ
    (fun r => eq_of_insert_range_eq hg ((hθ0 r).symm.trans (hθ' r))) hθr O hO
    fun i => (hsub i).trans hOs
  have hjt (i) (t : unitInterval) : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun y => j i (t, y) :=
    (hj i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨J, hJs, fun q _ t => by simp [hJp], fun q t hq hqO => ?_, fun q hqO => ?_⟩
  · by_cases hqu : q ∈ u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ
    · obtain ⟨y, hy, rfl⟩ := hqu
      rw [hcu] at hqO
      rw [hwMu]
      exact isPositiveNormalAt_of_comp hM.isLocalDiffeomorph_fst hM.preserves_fst (hjt 0 t)
        (fun y => hcu y t) (hJ0 t y hy hqO)
    · obtain rfl := hq.resolve_right hqu
      obtain ⟨y, hy, rfl⟩ := ((hM.union_eq_univ (hV 0).injective (hV 1).injective).ge
        (mem_univ q)).resolve_left hqu
      rw [hcv] at hqO
      rw [hwMv, ← map_neg]
      exact isPositiveNormalAt_of_comp hM.isLocalDiffeomorph_snd
        (Manifold.Orientation.neg_preserves_iff.2 hM.reverses_snd) (hjt 1 1) hcv (hJ1 y hy hqO)
  · obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := (hN.union_eq_univ (hV 0).injective
      (hV 2).injective).ge (mem_univ q)
    · rw [heu] at hqO
      rw [hwNu]
      exact isPositiveNormalAt_of_comp hN.isLocalDiffeomorph_fst hN.preserves_fst (hjt 0 1) heu
        (hJ0 1 y hy hqO)
    · rw [hev] at hqO
      rw [hwNv, ← map_neg]
      exact isPositiveNormalAt_of_comp hN.isLocalDiffeomorph_snd
        (Manifold.Orientation.neg_preserves_iff.2 hN.reverses_snd) (hjt 2 0) hev (hJ2 y hy hqO)

end FloerAnalysis.TripleManifold
