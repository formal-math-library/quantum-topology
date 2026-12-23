/-
Framed diffeomorphic closed manifolds are joined by an edge of framed bordisms.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.MarkingChange

/-!
# The edge between two diffeomorphic closed framed manifolds

Let a diffeomorphism `e` from `M` to `N` carry the framing of `M` to that of `N` up to a homotopy
of framings. Two embeddings, of `M` and of `N`, move to each other along `e` through embeddings in
a larger space, and the framing moves along the homotopy. So a bordism that is `M` and one that is
`N` are the two ends of an edge of framed bordisms.

## Main results

* `FurtherTheory.FramedMarking.exists_edge_of_diffeomorph`: the edge.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherBord.PBordFrGamma HigherCat
open BraidedDualizability.FFT
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace FurtherTheory.FramedMarking

variable {n r r' : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [CompactSpace N]
  [BoundarylessManifold (𝓡∂ n) N]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {G : (x : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {p q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {j' : N → (Fin r' → ℝ) × (Fin n → ℝ)}

/-- The family that moves an embedding of `M` to one of `N` along a diffeomorphism and the framing
of `M` along a homotopy, between intervals that move linearly. -/
def passageFamily (hp : PBordFrGamma.IsClosedFramedManifold p M F)
    (h : PBordFrGamma.IsMarking p M F j) (hq : PBordFrGamma.IsClosedFramedManifold q N G)
    (h' : PBordFrGamma.IsMarking q N G j') (e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N)
    (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)) :
    PlanarFamily n (r + r' + (r + r' + n)) (fun i => (K i).len) M where
  map z := mix (r + r') n (Real.smoothTransition z.1.1)
    (padProd r (r + r') n (j z.2), padProd r' (r + r') n (j' (e z.2)))
  smooth := by
    have h₁ := ((padProd r (r + r') n).contMDiff (n := ∞)).comp h.1
    have h₂ := ((padProd r' (r + r') n).contMDiff (n := ∞)).comp (h'.1.comp e.contMDiff_toFun)
    have h₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ) ∞
        fun z : (ℝ × ℝ) × M => Real.smoothTransition z.1.1 :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff.comp contMDiff_fst
    have h₃ := (contDiff_mix (r + r') n).comp_contMDiff
      (h₀.prodMk_space ((h₁.comp contMDiff_snd).prodMk_space (h₂.comp contMDiff_snd)))
    simp only [Function.comp_def] at h₃
    exact h₃
  injective z x y k := by
    rcases fst_eq_or_snd_eq_of_mix_eq k with k' | k'
    · exact h.2.1 (padProd_injective (Nat.le_add_right _ _) n k')
    · exact e.injective (h'.2.1 (padProd_injective (Nat.le_add_left _ _) n k'))
  immersive z x v w k := by
    let T := mix (r + r') n (Real.smoothTransition z.1)
    let P := padProd r (r + r') n
    let P' := padProd r' (r + r') n
    have hj' : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (e x) :=
      h'.1.mdifferentiableAt (by simp)
    have he : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) e x := e.contMDiff_toFun.mdifferentiableAt (by simp)
    have h₁ := P.hasFDerivAt.hasMFDerivAt.comp x (h.1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ := P'.hasFDerivAt.hasMFDerivAt.comp x (hj'.hasMFDerivAt.comp x he.hasMFDerivAt)
    have hpr : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, ((Fin (r + r') → ℝ) × (Fin n → ℝ)) ×
        ((Fin (r + r') → ℝ) × (Fin n → ℝ))) (fun y => (P (j y), P' (j' (e y)))) x _ :=
      ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
    have key := (T.hasFDerivAt.hasMFDerivAt.comp x hpr).mfderiv
    change mfderiv (𝓡∂ n) _ (T ∘ fun y => (P (j y), P' (j' (e y)))) x v =
      mfderiv (𝓡∂ n) _ (T ∘ fun y => (P (j y), P' (j' (e y)))) x w at k
    rw [key] at k
    rcases fst_eq_or_snd_eq_of_mix_eq k with k' | k'
    · exact h.2.2.1 x (padProd_injective (Nat.le_add_right _ _) n k')
    · exact (e.mfderivToContinuousLinearEquiv (by simp) x).injective
        (h'.2.2.1 _ (padProd_injective (Nat.le_add_left _ _) n k'))
  bounded := by
    have hc : Continuous fun z : unitInterval × M => (mix (r + r') n (z.1 : ℝ)
        (padProd r (r + r') n (j z.2), padProd r' (r + r') n (j' (e z.2)))).1 :=
      ((contDiff_mix _ n).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (((padProd _ _ n).continuous.comp (h.1.continuous.comp continuous_snd)).prodMk
          ((padProd _ _ n).continuous.comp (h'.1.continuous.comp
            (e.continuous.comp continuous_snd)))))).fst
    exact (isCompact_range hc).isBounded.subset (range_subset_iff.2 fun z =>
      ⟨(⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, z.2), rfl⟩)
  matrix := ⟨fun z => a (projIcc 0 1 zero_le_one (1 - z.1.1), z.2),
    a.continuous.comp ((continuous_projIcc.comp
      (continuous_const.sub continuous_fst.fst)).prodMk continuous_snd)⟩
  level := hp.1
  lo i b z := (1 - Real.smoothTransition z.1) * (p.1.1 i).a b (ExtSimplex.vertex 0) +
    Real.smoothTransition z.1 * (q.1.1 i).a b (ExtSimplex.vertex 0)
  hi i b z := (1 - Real.smoothTransition z.1) * (p.1.1 i).b b (ExtSimplex.vertex 0) +
    Real.smoothTransition z.1 * (q.1.1 i).b b (ExtSimplex.vertex 0)
  smooth_lo _ _ := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  smooth_hi _ _ := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
    contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  lt i b z := by
    have h₀ := Real.smoothTransition.nonneg z.1
    have h₁ := Real.smoothTransition.le_one z.1
    rcases h₀.eq_or_lt with h₂ | h₂
    · rw [← h₂]
      simpa using (p.1.1 i).lt b _
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left ((p.1.1 i).lt b _).le (sub_nonneg.2 h₁))
        (mul_lt_mul_of_pos_left ((q.1.1 i).lt b _) h₂)
  lo_mono i b b' hb z := add_le_add
    (mul_le_mul_of_nonneg_left ((p.1.1 i).a_mono b b' hb _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left ((q.1.1 i).a_mono b b' hb _) (Real.smoothTransition.nonneg _))
  hi_mono i b b' hb z := add_le_add
    (mul_le_mul_of_nonneg_left ((p.1.1 i).b_mono b b' hb _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left ((q.1.1 i).b_mono b b' hb _) (Real.smoothTransition.nonneg _))
  between z x i := by
    have e₁ := between_convex (Real.smoothTransition.nonneg z.1) (Real.smoothTransition.le_one z.1)
      (IsMarking.between h hp x i) (IsMarking.between h' hq (e x) i)
    have hx : (mix (r + r') n (Real.smoothTransition z.1)
        (padProd r (r + r') n (j x), padProd r' (r + r') n (j' (e x)))).2 i =
        (1 - Real.smoothTransition z.1) * (j x).2 i +
          Real.smoothTransition z.1 * (j' (e x)).2 i := by
      simp only [mix_snd]
      rfl
    rw [hx]
    exact e₁

/-- Two vertices that are closed framed manifolds `M` and `N` are the ends of an edge when a
diffeomorphism carries the framing of `M` to that of `N` up to a homotopy of framings. -/
theorem exists_edge_of_diffeomorph (hF : Manifold.IsTangentFraming F)
    (hp : PBordFrGamma.IsClosedFramedManifold p M F)
    (h : PBordFrGamma.IsMarking p M F j) (hq : PBordFrGamma.IsClosedFramedManifold q N G)
    (h' : PBordFrGamma.IsMarking q N G j') (e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N)
    (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ))
    (ha₁ : ∀ x, a (1, x) = 1)
    (ha₀ : ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x ((a (0, x)).val v)) = G (e x) v) :
    ∃ γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌,
      StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) γ = p ∧
        StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) γ = q := by
  let D := passageFamily hp h hq h' e a
  refine ⟨D.simplex hF timeLine, ?_, ?_⟩
  · refine D.corner_eq hp h hF (q := (0, 0)) ?_ id surjective_id mdifferentiable_id ?_ ?_ ?_ ?_
    · simp [timeLine]
    · intro i b
      simp [D, passageFamily]
    · intro i b
      simp [D, passageFamily]
    · intro x
      change extendZeroProd _ n (mix (r + r') n (Real.smoothTransition 0) _) = _
      rw [Real.smoothTransition.zero, (mix_zero_one _ n _ _).1]
      exact (extendZeroProd_padProd (Nat.le_add_right _ _) n _).trans
        (extendZeroProd_padProd (Nat.le_add_right _ _) n _)
    · intro x v
      change mfderiv (𝓡∂ n) (𝓡∂ n) id x (F x ((a (projIcc 0 1 zero_le_one (1 - 0), x)).val v)) = _
      rw [sub_zero, projIcc_right, mfderiv_id]
      exact congrArg (fun u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ =>
        F x (u.val v)) (ha₁ x)
  · rw [D.spatial_simplex hF]
    let P : (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ :=
      timeLine.comp (ExtSimplex.pushforward fun _ : Fin 1 => (1 : Fin 2))
    have hP : ∀ s : ExtSimplex 0, P s.1 = (1, 0) := fun s =>
      (apply_pushforward_corner timeLine 1 s).trans (by simp [timeLine])
    have hpt : ∀ x, extendZeroProd _ n (D.map ((1, 0), x)) = extendZeroProd r' n (j' (e x)) :=
      fun x => by
        change extendZeroProd _ n (mix (r + r') n (Real.smoothTransition 1) _) = _
        rw [Real.smoothTransition.one, (mix_zero_one _ n _ _).2]
        exact (extendZeroProd_padProd (Nat.le_add_right _ _) n _).trans
          (extendZeroProd_padProd (Nat.le_add_left _ _) n _)
    have hpoint : ∀ (s : ExtSimplex 0) x, D.point P (s, x) =
        Total.toInf ((j' (e x)).1, (j' (e x)).2, ExtSimplex.vertex 0) := fun s x => by
      refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
      · exact (congrArg (fun z => (extendZeroProd _ n (D.map (z, x))).1) (hP s)).trans
          (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.1) (hpt x))
      · exact (congrArg (fun z => (extendZeroProd _ n (D.map (z, x))).2) (hP s)).trans
          (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.2) (hpt x))
    refine StableStrTuple.eq_of_frame
      (funext fun i => IntSimplex.ext (funext fun b => funext fun s => ?_)
        (funext fun b => funext fun s => ?_))
      (e := D.point P) (w := D.vector F P) (D.support_simplex hF P) ?_ (D.mem_simplex hF P) ?_
    · change D.lo i b (P s.1) = _
      rw [hP, Subsingleton.elim s (ExtSimplex.vertex 0)]
      simp [D, passageFamily]
    · change D.hi i b (P s.1) = _
      rw [hP, Subsingleton.elim s (ExtSimplex.vertex 0)]
      simp [D, passageFamily]
    · refine h'.2.2.2.1.trans (Set.ext fun z => ⟨?_, ?_⟩)
      · rintro ⟨y, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective y
        exact ⟨(ExtSimplex.vertex 0, x), hpoint _ x⟩
      · rintro ⟨⟨s, x⟩, rfl⟩
        exact ⟨e x, (hpoint s x).symm⟩
    · rintro ⟨s, x⟩ v
      have hj' : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (e x) :=
        h'.1.mdifferentiableAt (by simp)
      have he : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) e x :=
        e.contMDiff_toFun.mdifferentiableAt (by simp)
      have hD : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, _) (fun y => D.map ((1, 0), y)) x :=
        (D.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      have hv : D.vector F P (s, x) v = extendZeroProd r' n
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (e x) (G (e x) v)) := by
        rw [PlanarFamily.vector, hP]
        refine (extendZeroProd_mfderiv_eq (g := fun y => j' (e y)) hD (hj'.comp x he) hpt
          _).trans ?_
        refine congrArg (extendZeroProd r' n) ?_
        refine (DFunLike.congr_fun (mfderiv_comp x hj' he) _).trans ?_
        change mfderiv (𝓡∂ n) _ j' (e x) (mfderiv (𝓡∂ n) (𝓡∂ n) e x
          (F x ((a (projIcc 0 1 zero_le_one (1 - 1), x)).val v))) = _
        rw [sub_self, projIcc_left]
        exact congrArg _ (ha₀ x v)
      rw [hpoint, hv]
      exact h'.2.2.2.2 (e x) v

end FurtherTheory.FramedMarking
