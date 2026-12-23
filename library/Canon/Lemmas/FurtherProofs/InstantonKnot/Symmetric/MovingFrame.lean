/-
Moving frames and the structure equation of symmetric spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann

/-!
# Moving frames

Let `s` be a function with invertible values in an algebra, `e` the frame of a gauge and
`e i s = s * X i`.  The functions `X i` satisfy the structure equation.  On a symmetric space `X i`
is the sum of a constant and of a function with values in the isotropy algebra, and the latter is
the Levi-Civita connection.

## Main definition

* `FurtherProofs.InstantonKnot.SymmetricAlgebra`: the infinitesimal data of a symmetric space.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.sum_bracket_smul`: the structure equation.
* `FurtherProofs.InstantonKnot.MetricFrame.leviCivita_eq_coord`: the Levi-Civita connection of a
  symmetric space.
* `FurtherProofs.InstantonKnot.MetricFrame.curvature_eq_neg_lie`: the curvature of a connection
  which is associated with the isotropy algebra.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The infinitesimal data of a symmetric space of dimension `n`: an algebra with vectors `vec i`
and a space of isotropies, which rotate the span of these vectors. -/
structure SymmetricAlgebra (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (n : ℕ) where
  /-- The tangent vectors. -/
  vec : Fin n → A
  /-- The isotropies. -/
  isotropy : Submodule ℝ A
  /-- The coefficients of the tangent vectors. -/
  coord : Fin n → A →L[ℝ] ℝ
  coord_vec (i m : Fin n) : coord m (vec i) = if i = m then 1 else 0
  coord_isotropy {f : A} (hf : f ∈ isotropy) (m : Fin n) : coord m f = 0
  lie_vec (i j : Fin n) : ⁅vec i, vec j⁆ ∈ isotropy
  lie_isotropy {f g : A} (hf : f ∈ isotropy) (hg : g ∈ isotropy) : ⁅f, g⁆ ∈ isotropy
  lie_isotropy_vec {f : A} (hf : f ∈ isotropy) (j : Fin n) :
    ⁅f, vec j⁆ = ∑ m, coord m ⁅f, vec j⁆ • vec m
  coord_lie_vec {f : A} (hf : f ∈ isotropy) (j m : Fin n) :
    coord m ⁅f, vec j⁆ = -coord j ⁅f, vec m⁆

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ}
  (T : MetricFrame I M n) {k : T.Index} {x : M}

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {s : M → A} {t : A} {X : Fin n → M → A}

/-- **The structure equation.** -/
theorem sum_bracket_smul (hx : x ∈ T.source k) (hs : ContMDiffAt I 𝓘(ℝ, A) ∞ s x)
    (ht : t * s x = 1) (hX : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (X i) x)
    (h : ∀ i, frameDeriv (T.gauge k) i s =ᶠ[𝓝 x] fun y => s y * X i y) (i j : Fin n) :
    ∑ m, T.bracket k i j m x • X m x = frameDeriv (T.gauge k) i (X j) x -
      frameDeriv (T.gauge k) j (X i) x + ⁅X i x, X j x⁆ := by
  have h0 (i : Fin n) : frameDeriv (T.gauge k) i s x = s x * X i x := (h i).self_of_nhds
  have h1 := T.frameDeriv_gauge_frameDeriv_sub hx (hs.of_le ENat.LEInfty.out) i j
  have h2 (i j : Fin n) : frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) j s) x =
      s x * frameDeriv (T.gauge k) i (X j) x + s x * X i x * X j x := by
    have h3 : frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) j s) x =
        frameDeriv (T.gauge k) i (fun y => s y * X j y) x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] A => L (T.gauge k i x)) (h j).mfderiv_eq
    rw [h3, frameDeriv_fun_mul _ _ (hs.mdifferentiableAt (by simp)) (hX j), h0]
  rw [h2, h2] at h1
  have h4 := congrArg (t * ·) h1
  simp only [Finset.mul_sum, mul_sub, mul_add, ← mul_assoc, ht, one_mul, mul_smul_comm, h0] at h4
  rw [← h4, Ring.lie_def]
  abel

variable {P : SymmetricAlgebra A n} {f : Fin n → M → A}

/-- The structure equation of a symmetric space, under a linear map which does not see the tangent
vectors. -/
theorem map_sum_bracket_smul (hx : x ∈ T.source k) (hs : ContMDiffAt I 𝓘(ℝ, A) ∞ s x)
    (ht : t * s x = 1) (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (f i) x)
    (h : ∀ i, frameDeriv (T.gauge k) i s =ᶠ[𝓝 x] fun y => s y * (P.vec i + f i y))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : A →L[ℝ] V) (i j : Fin n) :
    ∑ m, T.bracket k i j m x • L (P.vec m + f m x) =
      frameDeriv (T.gauge k) i (fun y => L (f j y)) x -
        frameDeriv (T.gauge k) j (fun y => L (f i y)) x +
        (L ⁅P.vec i, P.vec j⁆ + L ⁅f i x, P.vec j⁆ - L ⁅f j x, P.vec i⁆ + L ⁅f i x, f j x⁆) := by
  have h1 := congrArg L (T.sum_bracket_smul (X := fun i y => P.vec i + f i y) hx hs ht
    (fun i => mdifferentiableAt_const.add (hf i)) h i j)
  have h2 (i j : Fin n) : frameDeriv (T.gauge k) i (fun y => P.vec j + f j y) x =
      frameDeriv (T.gauge k) i (f j) x := by
    rw [frameDeriv_fun_add _ _ mdifferentiableAt_const (hf j), frameDeriv_fun_const, zero_add]
  rw [map_sum, map_add, map_sub, h2, h2, ← frameDeriv_clm_apply _ _ _ (hf i),
    ← frameDeriv_clm_apply _ _ _ (hf j)] at h1
  simp only [map_smul] at h1
  rw [h1]
  simp only [Ring.lie_def, map_sub, map_add, mul_add, add_mul]
  abel

/-- **The Levi-Civita connection of a symmetric space.** -/
theorem leviCivita_eq_coord (hx : x ∈ T.source k) (hs : ContMDiffAt I 𝓘(ℝ, A) ∞ s x)
    (ht : t * s x = 1) (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (f i) x)
    (hfP : ∀ i, ∀ᶠ y in 𝓝 x, f i y ∈ P.isotropy)
    (h : ∀ i, frameDeriv (T.gauge k) i s =ᶠ[𝓝 x] fun y => s y * (P.vec i + f i y))
    (i j m : Fin n) : T.leviCivita k i j m x = P.coord m ⁅f i x, P.vec j⁆ := by
  have hfx (i : Fin n) : f i x ∈ P.isotropy := (hfP i).self_of_nhds
  have h1 (i j m : Fin n) : T.bracket k i j m x =
      P.coord m ⁅f i x, P.vec j⁆ - P.coord m ⁅f j x, P.vec i⁆ := by
    have h2 := T.map_sum_bracket_smul hx hs ht hf h (P.coord m) i j
    have h3 (i j : Fin n) : frameDeriv (T.gauge k) i (fun y => P.coord m (f j y)) x = 0 := by
      have h4 : (fun y => P.coord m (f j y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hfP j] with y hy using P.coord_isotropy hy m
      exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.gauge k i x)) h4.mfderiv_eq).trans
        (frameDeriv_fun_const _ _ _ _)
    simpa [h3, P.coord_vec, P.coord_isotropy (hfx _), P.coord_isotropy (P.lie_vec _ _),
      P.coord_isotropy (P.lie_isotropy (hfx _) (hfx _))] using h2
  rw [leviCivita, h1, h1, h1, P.coord_lie_vec (hfx i) m j, P.coord_lie_vec (hfx j) m i,
    P.coord_lie_vec (hfx m) j i]
  ring

/-- **The Riemannian curvature of a symmetric space.** -/
theorem riemann_eq_neg_coord (hx : x ∈ T.source k) (hs : ContMDiffAt I 𝓘(ℝ, A) ∞ s x)
    (ht : t * s x = 1) (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (f i) x)
    (hfP : ∀ i, f i x ∈ P.isotropy)
    (h : ∀ i, frameDeriv (T.gauge k) i s =ᶠ[𝓝 x] fun y => s y * (P.vec i + f i y))
    (hΓ : ∀ i j m, T.leviCivita k i j m =ᶠ[𝓝 x] fun y => -P.coord j ⁅f i y, P.vec m⁆)
    (i j m l : Fin n) :
    T.riemann k i j x m l = -P.coord m ⁅⁅P.vec i, P.vec j⁆, P.vec l⁆ := by
  let L : A →L[ℝ] ℝ := P.coord m ∘L (ContinuousLinearMap.mul ℝ A).flip (P.vec l) -
    P.coord m ∘L ContinuousLinearMap.mul ℝ A (P.vec l)
  have hL (a : A) : L a = P.coord m ⁅a, P.vec l⁆ := by
    rw [Ring.lie_def, map_sub]
    rfl
  have h1 := T.map_sum_bracket_smul hx hs ht hf h L i j
  have h2 (i : Fin n) : L (P.vec i) = 0 := by rw [hL, P.coord_isotropy (P.lie_vec i l)]
  have h3 (i j : Fin n) : L ⁅f i x, P.vec j⁆ = 0 := by
    rw [P.lie_isotropy_vec (hfP i), map_sum]
    simp [h2]
  have h4 (i j : Fin n) : P.coord m ⁅f i x, ⁅f j x, P.vec l⁆⁆ =
      ∑ p, P.coord m ⁅f i x, P.vec p⁆ * P.coord p ⁅f j x, P.vec l⁆ := by
    have h5 : ⁅f i x, ⁅f j x, P.vec l⁆⁆ =
        ∑ p, P.coord p ⁅f j x, P.vec l⁆ • ⁅f i x, P.vec p⁆ := by
      conv_lhs => rw [P.lie_isotropy_vec (hfP j)]
      simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        smul_sub, Finset.sum_sub_distrib]
    rw [h5, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)
  have h5 : L ⁅f i x, f j x⁆ = P.coord m ⁅f i x, ⁅f j x, P.vec l⁆⁆ -
      P.coord m ⁅f j x, ⁅f i x, P.vec l⁆⁆ := by
    rw [hL, ← map_sub]
    refine congrArg (P.coord m) ?_
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
    abel
  have h6 (i j m : Fin n) : T.leviCivita k i j m x = -P.coord j ⁅f i x, P.vec m⁆ :=
    (hΓ i j m).self_of_nhds
  have h7 (i j : Fin n) : frameDeriv (T.gauge k) j (T.leviCivita k i m l) x =
      -frameDeriv (T.gauge k) j (fun y => L (f i y)) x := by
    have h8 : T.leviCivita k i m l =ᶠ[𝓝 x] fun y => (-L) (f i y) := by
      filter_upwards [hΓ i m l] with y hy
      rw [hy, _root_.neg_apply, hL]
    refine (congrArg (fun D : TangentSpace I x →L[ℝ] ℝ => D (T.gauge k j x)) h8.mfderiv_eq).trans ?_
    exact (frameDeriv_clm_apply (T.gauge k) j (-L) (hf i)).trans
      (congrArg Neg.neg (frameDeriv_clm_apply (T.gauge k) j L (hf i)).symm)
  simp only [map_add, h2, zero_add, h3, add_zero, sub_zero, h5, h4, smul_eq_mul] at h1
  rw [MetricFrame.riemann, h7, h7, Finset.sum_sub_distrib]
  simp only [h6, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, ← hL]
  rw [h1, hL]
  ring

/-- **The curvature of an associated connection.**  The linear map `ρ` represents the isotropies and
does not see the tangent vectors; `B` is an algebra of endomorphisms of the fibre. -/
theorem curvature_eq_neg_lie (hx : x ∈ T.source k) (hs : ContMDiffAt I 𝓘(ℝ, A) ∞ s x)
    (ht : t * s x = 1) (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (f i) x)
    (hfP : ∀ i, f i x ∈ P.isotropy)
    (h : ∀ i, frameDeriv (T.gauge k) i s =ᶠ[𝓝 x] fun y => s y * (P.vec i + f i y))
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (ρ : A →L[ℝ] B) (hρ : ∀ i, ρ (P.vec i) = 0)
    (hρρ : ∀ f ∈ P.isotropy, ∀ g ∈ P.isotropy, ρ ⁅f, g⁆ = ⁅ρ f, ρ g⁆) (i j : Fin n) :
    frameDeriv (T.gauge k) i (fun y => ρ (f j y)) x -
        frameDeriv (T.gauge k) j (fun y => ρ (f i y)) x + ⁅ρ (f i x), ρ (f j x)⁆ -
        ∑ m, T.bracket k i j m x • ρ (f m x) = -ρ ⁅P.vec i, P.vec j⁆ := by
  have h1 := T.map_sum_bracket_smul hx hs ht hf h ρ i j
  have h2 (i j : Fin n) : ρ ⁅f i x, P.vec j⁆ = 0 := by
    rw [P.lie_isotropy_vec (hfP i), map_sum]
    simp [hρ]
  simp only [map_add, hρ, zero_add, h2, hρρ _ (hfP i) _ (hfP j), add_zero, sub_zero] at h1
  rw [h1]
  abel

end MetricFrame

end FurtherProofs.InstantonKnot
