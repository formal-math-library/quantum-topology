/-
Seifert blocks give surgery on the key chain.
-/
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain
import Canon.Manifold3.OrientedSurgery

/-!
# Seifert blocks as surgery on the key chain

A manifold with Seifert blocks of the data `α`, `β`, `a`, `b` is the oriented surgery on the
key chain in the 3-sphere with the slopes `α₀ / β₀`, `-β₁ / α₁`, `-β₂ / α₂`, measured in the tube
of the key chain.

## Main result

* `FloerTheory.PoincareFilling.isOrientedDehnSurgery_keyChain`.
-/

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open Manifold3 (stdOrientationRealComplex SeifertBlocks IsOrientedDehnSurgery)
open Manifold3.SeifertBlocks (domain ring)
open Manifold3.KeyChain

noncomputable section

namespace FloerTheory.PoincareFilling

variable {P : Type*} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {o : Manifold.Orientation (𝓡 3) P} {α β a b : Fin 3 → ℤ}

/-- **Seifert blocks are surgery on the key chain.** -/
theorem isOrientedDehnSurgery_keyChain (B : SeifertBlocks o α β a b) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) tube ![α 0, β 1, β 2]
      ![β 0, -α 1, -α 2] o := by
  classical
  let base : link.complement :=
    ⟨_, sphereCoord_mem_complement (φ := 0) (SeifertBlocks.ring_mem_domain 0 0 0)⟩
  let g : ℝ × ℂ → link.complement := fun x =>
    if hx : sphereCoord x ∈ link.complement then ⟨_, hx⟩ else base
  have hg : ∀ x : ℝ × ℂ, x.2 ∈ domain →
      (g x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = sphereCoord x := fun x hx => by
    have : sphereCoord x ∈ link.complement :=
      sphereCoord_mem_complement (φ := x.1) (z := x.2) hx
    simp only [g, dif_pos this]
  have hsurj : ∀ x : link.complement, ∃ y : ℝ × ℂ, y.2 ∈ domain ∧ g y = x := fun x => by
    rcases exists_sphereCoord_eq x.1 with ⟨φ, z, hz, h⟩ | ⟨i, t, h⟩
    · exact ⟨(φ, z), hz, Subtype.ext ((hg _ hz).trans h)⟩
    · exact absurd h ((link.mem_complement x.1).1 x.2 i t)
  choose pt hpt hgpt using hsurj
  let e : link.complement → P := fun x => B.pants (pt x)
  have he : ∀ y : ℝ × ℂ, y.2 ∈ domain → e (g y) = B.pants y := fun y hy => by
    have h := congrArg Subtype.val (hgpt (g y))
    rw [hg _ (hpt _), hg _ hy] at h
    exact (B.pants_eq_iff _ _ _ _ (hpt _) hy).2
      ((sphereCoord_eq_iff (mem_ball_zero_iff.1 (hpt _).1) (mem_ball_zero_iff.1 hy.1)).1 h)
  have hnear : ∀ y : ℝ × ℂ, y.2 ∈ domain →
      (fun z => (g z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =ᶠ[𝓝 y] sphereCoord ∧
        (fun z => e (g z)) =ᶠ[𝓝 y] B.pants := fun y hy => by
    have hn := (SeifertBlocks.isOpen_domain.preimage continuous_snd).mem_nhds hy
    exact ⟨by filter_upwards [hn] with z hz using hg z hz,
      by filter_upwards [hn] with z hz using he z hz⟩
  have hgd : ∀ y : ℝ × ℂ, y.2 ∈ domain → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g y := fun y hy => by
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Subtype.val ∘ g) y :=
      (contMDiffAt_sphereCoord (mem_ball_zero_iff.1 hy.1)).congr_of_eventuallyEq (hnear y hy).1
    have h3 : ContinuousAt g y := Topology.IsInducing.subtypeVal.continuousAt_iff.2 h2.continuousAt
    exact ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) link.complement
      (g y)).contMDiffAt_comp_iff_left h3).1 h2
  set oU := (Manifold.sphereOrientation 3).restrictOpens link.complement
  have hgo : ∀ y : ℝ × ℂ, y.2 ∈ domain →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oU g y :=
    fun y hy => Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (o'' := Manifold.sphereOrientation 3)
      ((Manifold.sphereOrientation 3).restrictOpens_preserves link.complement _)
      ((preservesAt_sphereCoord (mem_ball_zero_iff.1 hy.1)).congr_of_eventuallyEq
        (hnear y hy).1.symm)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hgd y hy).mdifferentiableAt (by simp))
  have hBd : ∀ y : ℝ × ℂ, y.2 ∈ domain → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.pants y := fun y hy =>
    B.contMDiffOn_pants.contMDiffAt
      ((isOpen_univ.prod SeifertBlocks.isOpen_domain).mem_nhds ⟨mem_univ _, hy⟩)
  have hbij : ∀ y : ℝ × ℂ, y.2 ∈ domain →
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g y) := fun y hy => by
    obtain ⟨A, hA, -⟩ := hgo y hy
    convert A.bijective using 1
    exact funext fun v => (hA v).symm
  have hed : ContMDiff (𝓡 3) (𝓡 3) ∞ e := fun x => by
    obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ × ℂ, y.2 ∈ domain ∧ g y = x := ⟨pt x, hpt x, hgpt x⟩
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hgd y hy) (hbij y hy) (hBd y hy)
      (hnear y hy).2
  have heo : oU.Preserves o e := fun x => by
    obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ × ℂ, y.2 ∈ domain ∧ g y = x := ⟨pt x, hpt x, hgpt x⟩
    exact Manifold.Orientation.PreservesAt.of_comp_right (hgo y hy)
      ((B.preservesAt_pants y ⟨mem_univ _, hy⟩).congr_of_eventuallyEq (hnear y hy).2.symm)
      ((hed _).mdifferentiableAt (by simp)) ((hgd y hy).mdifferentiableAt (by simp))
  have hinj : Injective e := fun x x' h => by
    obtain ⟨hz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ (hpt x) (hpt x')).1 h
    rw [← hgpt x, ← hgpt x']
    refine Subtype.ext ?_
    rw [hg _ (hpt x), hg _ (hpt x')]
    exact (sphereCoord_eq_iff (mem_ball_zero_iff.1 (hpt x).1) (mem_ball_zero_iff.1 (hpt x').1)).2
      ⟨hz, k, hk⟩
  have hopen : IsOpenMap e := isOpenMap_iff_nhds_le.2 fun x => by
    intro s hs
    rw [mem_map] at hs
    obtain ⟨A, hA, -⟩ := heo x
    obtain ⟨r, hr1, hr2, hr3⟩ := Manifold.exists_contMDiffAt_rightInverse
      (n := ∞) (by simp) (hed x) (by convert A.bijective using 1; exact funext fun v => (hA v).symm)
    have hr : Tendsto r (𝓝 (e x)) (𝓝 x) := by
      simpa [ContinuousAt, hr1] using hr2.continuousAt
    filter_upwards [hr hs, hr3] with w hw hw'
    rw [← hw']
    exact hw
  let C : Fin 3 → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
    ![ContinuousLinearMap.id ℝ _,
      (-ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ),
      (-ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)]
  have hC : ∀ i x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (C i) x := fun i x => by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(C i).fderiv]
    change 0 < LinearMap.det (C i : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
    rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    fin_cases i <;> simp [C, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
      Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two]
  refine ⟨inferInstance, preserves_tubeFun, e, fun i => B.torus i ∘ C i,
    ![a 0, b 1, b 2], ![b 0, -a 1, -a 2],
    IsOpenEmbedding.of_continuous_injective_isOpenMap hed.continuous hinj hopen, hed,
    ⟨oU, (Manifold.sphereOrientation 3).restrictOpens_preserves _, heo⟩,
    fun i => (B.contMDiff_torus i).comp (C i).contDiff.contMDiff,
    fun i x => (B.preserves_torus i (C i x)).comp (hC i x)
      ((B.contMDiff_torus i).mdifferentiableAt (by simp))
      (C i).differentiableAt.mdifferentiableAt, ?_, fun i => ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · exact Or.inl ⟨g (φ, z), he _ hz⟩
    · refine Or.inr (mem_iUnion.2 ⟨i, (if i = 0 then t else -t, 0), ?_⟩)
      fin_cases i <;> simp [C]
  · have := B.det i
    fin_cases i <;> simp at this ⊢ <;> linarith
  · intro i y t u θ hy
    have hring : ∀ χ, ring i u χ ∈ domain := SeifertBlocks.ring_mem_domain i u
    have hval : ∀ φ χ : ℝ, sphereCoord (φ, ring i u χ) = y →
        e y = B.pants (φ, ring i u χ) := fun φ χ h => by
      obtain rfl : g (φ, ring i u χ) = y := Subtype.ext ((hg (φ, ring i u χ) (hring χ)).trans h)
      exact he (φ, ring i u χ) (hring χ)
    by_cases hi : i = 0
    · subst hi
      have hy' : sphereCoord ((α 0 : ℝ) * θ + (a 0 : ℝ) * t,
          ring 0 u ((β 0 : ℝ) * θ + (b 0 : ℝ) * t)) = y := by
        rw [← tubeFun_zero_exp, hy]
        simp only [Matrix.cons_val]
        rfl
      rw [hval _ _ hy']
      simp [C, B.torus_exp]
    · have hflip : C i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
          (-t, Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I)) := by
        fin_cases i
        · exact absurd rfl hi
        all_goals simp [C, ← Complex.exp_conj]
      have hy' : sphereCoord ((α i : ℝ) * -θ + (a i : ℝ) * -t,
          ring i u ((β i : ℝ) * -θ + (b i : ℝ) * -t)) = y := by
        rw [← tubeFun_exp_of_ne_zero hi, hy]
        fin_cases i
        · exact absurd rfl hi
        all_goals
          simp only [Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Int.cast_neg]
          exact congrArg _ (Prod.ext (by ring) (by push_cast; ring_nf))
      simp only [hval _ _ hy', comp_apply, hflip, B.torus_exp]

end FloerTheory.PoincareFilling

end
