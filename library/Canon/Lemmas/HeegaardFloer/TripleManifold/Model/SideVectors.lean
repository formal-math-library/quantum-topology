/-
The fields of the handlebodies of a triple, as vectors over the large triangle.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.PlanarFrame
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.SideReading

/-!
# Fields of the handlebodies over the large triangle

Vector fields of the three handlebodies of a Heegaard triple that agree on the surface give vectors
on the product of the large triangle and the surface, by a frame of the triangle.  In the ends of
the handlebodies these are the vectors of the fields.

## Main definitions and results

* `FloerAnalysis.TripleManifold.SideFields.side φ i r`: the fields of the handlebody `i`.
* `FloerAnalysis.TripleManifold.SideFields.planar k η ρ τ φ`: the vectors over the triangle.
* `FloerAnalysis.TripleManifold.IsSideFamily.continuousOn_planar`: they are continuous.
* `FloerAnalysis.TripleManifold.IsSideFamily.mfderiv_side`: they give the fields back.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {V : Fin 3 → Type}
  [∀ i, TopologicalSpace (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  {k : ∀ i, S × ℝ → V i}

/-- The fields of the handlebody with the number `i`. -/
def SideFields.side (φ : SideFields V) : ∀ i, unitInterval → ∀ y : V i, TangentSpace (𝓡 3) y
  | 0 => φ.fst
  | 1 => fun _ => φ.snd
  | 2 => fun _ => φ.trd

variable [∀ i, IsManifold (𝓡 3) ∞ (V i)] {φ : unitInterval → SideFields V}

/-- The vectors of the second handlebody. -/
theorem IsSideFamily.mfderiv_read_zero (h : IsSideFamily k φ)
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (s : unitInterval)
    (p : S) {t : ℝ} (ht : 0 ≤ t) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 1) (p, -t)
      (((φ s).read k 0 (p, t)).1, -((φ s).read k 0 (p, t)).2) = (φ s).snd (k 1 (p, -t)) := by
  rw [h.read_zero hk s (q := (p, t)) ht]
  exact (mfderiv_backEnd (hk 1) (p, t) _).symm.trans
    ((isInvertible_mfderiv_end (isLocalDiffeomorph_backEnd (hk 1)) (p, t)).self_apply_inverse _)

/-- The vectors of the third handlebody. -/
theorem IsSideFamily.mfderiv_read_one (h : IsSideFamily k φ)
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i)) (s : unitInterval)
    (p : S) {t : ℝ} (ht : 0 ≤ t) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 2) (p, -t)
      (((φ s).read k 1 (p, t)).1, -((φ s).read k 1 (p, t)).2) = (φ s).trd (k 2 (p, -t)) := by
  rw [h.read_one hk s (q := (p, t)) ht]
  exact (mfderiv_backEnd (hk 2) (p, t) _).symm.trans
    ((isInvertible_mfderiv_end (isLocalDiffeomorph_backEnd (hk 2)) (p, t)).self_apply_inverse _)

omit [∀ i, IsManifold (𝓡 3) ∞ (V i)] in
/-- The vectors of the first handlebody. -/
theorem mfderiv_read (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (φ : SideFields V) (r : unitInterval) (p : S) {t : ℝ} (ht : t ≤ 0) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 0) (p, t) (φ.read k r (p, t)) =
      φ.fst r (k 0 (p, t)) := by
  rw [SideFields.read, if_pos ht]
  exact (isInvertible_mfderiv_end (hk 0) (p, t)).self_apply_inverse _

variable {T η : ℂ → ℂ} {ρ : ℂ → unitInterval} {τ : ℂ → ℝ}

variable (k) in
/-- The vectors of the fields of the handlebodies on the product of the large triangle and the
surface. -/
def SideFields.planar (η : ℂ → ℂ) (ρ : ℂ → unitInterval) (τ : ℂ → ℝ) (φ : SideFields V)
    (q : ℂ × S) : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) q :=
  ((φ.read k (ρ q.1) (q.2, τ q.1)).2 • η q.1, (φ.read k (ρ q.1) (q.2, τ q.1)).1)

/-- These vectors are continuous. -/
theorem IsSideFamily.continuousOn_planar [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : IsSideFamily k φ)
    (hki : ∀ i, Injective (k i))
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hP : IsPlanarFrame T η ρ τ) :
    ContinuousOn (fun q : unitInterval × ℂ × S =>
      (⟨q.2, (φ q.1).planar k η ρ τ q.2⟩ : TangentBundle (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × S)))
      {q | q.2.1 ∈ offCorners} := by
  have h1 : MapsTo (fun q : unitInterval × ℂ × S => q.2.1) {q | q.2.1 ∈ offCorners} offCorners :=
    fun q hq => hq
  have h2 : ContinuousOn (fun q : unitInterval × ℂ × S => q.2.1) {q | q.2.1 ∈ offCorners} := by
    fun_prop
  have h3 := (h.continuousOn_read hki hk).comp
    (f := fun q : unitInterval × ℂ × S => (q.1, ρ q.2.1, q.2.2, τ q.2.1))
    (s := {q | q.2.1 ∈ offCorners})
    (_root_.continuousOn_fst.prodMk ((hP.continuousOn_ray.comp h2 h1).prodMk
      ((by fun_prop : ContinuousOn (fun q : unitInterval × ℂ × S => q.2.2) _).prodMk
        (hP.continuousOn_time.comp h2 h1)))) fun q hq => hP.eq_zero_or _ hq
  have h4 := (contMDiff_equivTangentBundleProd (I := 𝓘(ℝ, ℂ)) (M := S) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)
    (n := 0)).continuous.comp_continuousOn h3
  have h5 := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)
    (n := 0)).continuous.comp_continuousOn (continuous_snd.comp_continuousOn h4)
  have h6 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp_continuousOn
    (h2.prodMk (h5.smul (hP.continuousOn_snd.comp h2 h1)))
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℂ)) (M := ℂ) (I' := 𝓘(ℝ, ℂ)) (M' := S)
    (n := 0)).continuous.comp_continuousOn (h6.prodMk (continuous_fst.comp_continuousOn h4))

/-- The vectors of the fields of a handlebody are read off, up to the direction of the time. -/
theorem IsSideFamily.mfderiv_side (h : IsSideFamily k φ)
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hP : IsPlanarFrame T η ρ τ) (s : unitInterval) {i : Fin 3} {r : unitInterval} (p : S) {t : ℝ}
    (ht : Real.tanh t ≤ -3 / 4 ∨ t ≤ 0 ∧ (i = 0 ∨ i = 1 ∧ r = 1 ∨ i = 2 ∧ r = 0)) :
    ∃ (Z : TangentSpace 𝓘(ℝ, ℂ) p) (A : ℝ),
      (φ s).planar k η ρ τ (toPlane i (r, p, t)) = (A • η (toPlane i (r, p, t)).1, Z) ∧
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) (p, t) (Z, cornerSign i * A) =
        (φ s).side i r (k i (p, t)) := by
  have ht0 : t ≤ 0 := ht.elim (fun h => tanh_nonpos_iff.1 (h.trans (by norm_num))) fun h => h.1
  refine ⟨_, _, rfl, ?_⟩
  fin_cases i
  · obtain ⟨h1, h2⟩ := hP.eq_fst r t ht0
    have h3 := mfderiv_read hk (φ s) r p ht0
    show mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 0) (p, t)
      (((φ s).read k (ρ (polar 0 r (Real.tanh t))) (p, τ (polar 0 r (Real.tanh t)))).1,
      1 * ((φ s).read k (ρ (polar 0 r (Real.tanh t))) (p, τ (polar 0 r (Real.tanh t)))).2) = _
    rw [h1, h2, one_mul]
    exact h3
  · obtain ⟨h1, h2⟩ := hP.eq_snd r t (ht.imp_right fun h => ⟨by simpa using h.2, h.1⟩)
    obtain ⟨t, rfl⟩ : ∃ t', t = -t' := ⟨-t, (neg_neg t).symm⟩
    have h3 := h.mfderiv_read_zero hk s p (neg_nonpos.1 ht0)
    show mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 1) (p, -t)
      (((φ s).read k (ρ (polar 1 r (Real.tanh (-t)))) (p, τ (polar 1 r (Real.tanh (-t))))).1,
        -1 * ((φ s).read k (ρ (polar 1 r (Real.tanh (-t))))
          (p, τ (polar 1 r (Real.tanh (-t))))).2) = _
    rw [h1, h2, neg_neg, neg_one_mul]
    exact h3
  · obtain ⟨h1, h2⟩ := hP.eq_trd r t (ht.imp_right fun h => ⟨by simpa using h.2, h.1⟩)
    obtain ⟨t, rfl⟩ : ∃ t', t = -t' := ⟨-t, (neg_neg t).symm⟩
    have h3 := h.mfderiv_read_one hk s p (neg_nonpos.1 ht0)
    show mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k 2) (p, -t)
      (((φ s).read k (ρ (polar 2 r (Real.tanh (-t)))) (p, τ (polar 2 r (Real.tanh (-t))))).1,
        -1 * ((φ s).read k (ρ (polar 2 r (Real.tanh (-t))))
          (p, τ (polar 2 r (Real.tanh (-t))))).2) = _
    rw [h1, h2, neg_neg, neg_one_mul]
    exact h3

/-- The fields of the handlebodies are continuous on the products with the interval. -/
theorem IsSideFamily.continuousOn_side (h : IsSideFamily k φ) (i : Fin 3) :
    ContinuousOn (fun q : unitInterval × unitInterval × V i =>
      (⟨q.2, (0, (φ q.1).side i q.2.1 q.2.2)⟩ :
        TangentBundle ((𝓡∂ 1).prod (𝓡 3)) (unitInterval × V i)))
      {q | q.2.2 ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ} := by
  have h1 : ContinuousOn (fun q : unitInterval × unitInterval × V i =>
      (⟨q.2.2, (φ q.1).side i q.2.1 q.2.2⟩ : TangentBundle (𝓡 3) (V i)))
      {q | q.2.2 ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ} := by
    fin_cases i
    · exact h.continuousOn_fst.comp
        (f := fun q : unitInterval × unitInterval × V 0 => ((q.1, q.2.1), q.2.2)) (by fun_prop)
        fun q hq => ⟨trivial, hq⟩
    · exact h.continuousOn_snd.comp
        (f := fun q : unitInterval × unitInterval × V 1 => (q.1, q.2.2)) (by fun_prop)
        fun q hq => ⟨trivial, hq⟩
    · exact h.continuousOn_trd.comp
        (f := fun q : unitInterval × unitInterval × V 2 => (q.1, q.2.2)) (by fun_prop)
        fun q hq => ⟨trivial, hq⟩
  have h2 : Continuous fun r : unitInterval => (⟨r, 0⟩ : TangentBundle (𝓡∂ 1) unitInterval) :=
    Bundle.Trivialization.continuous_zeroSection ℝ
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 1) (M := unitInterval) (I' := 𝓡 3)
    (M' := V i) (n := 0)).continuous.comp_continuousOn
      ((h2.comp_continuousOn (by fun_prop)).prodMk h1)

/-- The fields of a handlebody have no zeros. -/
theorem IsSideFamily.side_ne_zero (h : IsSideFamily k φ)
    (s r : unitInterval) {i : Fin 3} {y : V i}
    (hy : y ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ) : (φ s).side i r y ≠ 0 := by
  fin_cases i
  exacts [h.fst_ne_zero s r y hy, h.snd_ne_zero s y hy, h.trd_ne_zero s y hy]

end FloerAnalysis.TripleManifold
