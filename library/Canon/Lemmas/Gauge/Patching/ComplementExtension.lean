/-
Extension of bundle maps over punctured balls to the complement of finitely many points.
-/
import Canon.Lemmas.Gauge.Patching.PuncturedExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Extension of bundle maps to the complement of finitely many points

A bundle map between the bundles of two cocycles, given outside small balls around finitely many
points, extends smoothly to the complement of the points without changing outside slightly larger
balls, provided both cocycles are trivial on the punctured balls: in the trivialisations it is a
function on an annulus, which extends along the rays.  In Uhlenbeck's compactness theorem this
gives isomorphisms over the whole complement of the bubbling points.

## Main definitions

* `GaugePatching.IsCocycleMap`: bundle maps in local trivialisations.

## Main results

* `GaugePatching.exists_extension_complement`: the extension.
-/

open Set Metric
open scoped ContDiff Topology Manifold Ring

noncomputable section

namespace GaugePatching

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {κ ν : Type*} {U : κ → Set M} {g : κ → κ → M → 𝔸} {V : ν → Set M} {g' : ν → ν → M → 𝔸}

/-- The functions `f a i` are a map over `W` from the bundle of the cocycle `g'` of the cover `V`
to that of the cocycle `g` of the cover `U`: smooth with values in `G`, with
`g a b * f b i = f a i` and `f a i * g' i j = f a j`. -/
structure IsCocycleMap (G : Submonoid 𝔸) (U : κ → Set M) (g : κ → κ → M → 𝔸) (V : ν → Set M)
    (g' : ν → ν → M → 𝔸) (W : Set M) (f : κ → ν → M → 𝔸) : Prop where
  contMDiffOn : ∀ a i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (f a i) (W ∩ U a ∩ V i)
  mem : ∀ a i, ∀ x ∈ W ∩ U a ∩ V i, f a i x ∈ G
  left : ∀ a b i, ∀ x ∈ W ∩ (U a ∩ U b) ∩ V i, g a b x * f b i x = f a i x
  right : ∀ a i j, ∀ x ∈ W ∩ U a ∩ (V i ∩ V j), f a i x * g' i j x = f a j x

/-- The functions `t a` trivialise the cocycle `g` of the cover `U` on the set `W` of the
manifold. -/
structure IsTrivialisationM (G : Submonoid 𝔸) (U : κ → Set M) (g : κ → κ → M → 𝔸) (W : Set M)
    (t : κ → M → 𝔸) : Prop where
  contMDiffOn : ∀ a, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (t a) (W ∩ U a)
  mem : ∀ a, ∀ x ∈ W ∩ U a, t a x ∈ G
  mul_eq : ∀ a b, ∀ x ∈ W ∩ (U a ∩ U b), t a x * g a b x = t b x

/-- The product of smooth functions with values in the algebra is smooth. -/
theorem contMDiffWithinAt_mul {s : Set M} {x : M} {f h : M → 𝔸}
    (hf : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ f s x)
    (hh : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ h s x) :
    ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (fun y => f y * h y) s x :=
  (contDiff_mul (𝔸 := 𝔸)).contDiffAt.comp_contMDiffWithinAt (g := fun p : 𝔸 × 𝔸 => p.1 * p.2)
    (hf.prodMk_space hh)

/-- The pointwise inverse of a smooth function with invertible values is smooth. -/
theorem contMDiffWithinAt_inverse [CompleteSpace 𝔸] {s : Set M} {x : M} {f : M → 𝔸}
    (hf : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ f s x) (hx : IsUnit (f x)) :
    ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (fun y => (f y)⁻¹ʳ) s x := by
  obtain ⟨u, hu⟩ := hx
  have h : ContDiffAt ℝ ∞ Ring.inverse (f x) := hu ▸ contDiffAt_ringInverse ℝ u
  exact h.comp_contMDiffWithinAt (g := Ring.inverse) hf

/-- **Extension to the complement of finitely many points.**  A map between two cocycles given
outside the closed balls of radius `r` about the centres of disjoint coordinate balls of radius
`R`, on whose punctured balls both cocycles are trivial, extends to the complement of the centres
without change outside the balls of radius `ρ > r`. -/
theorem exists_extension_complement [CompleteSpace 𝔸] [T2Space M] [ProperSpace E]
    (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G)
    (hU : ∀ a, IsOpen (U a)) (hV : ∀ i, IsOpen (V i)) {σ : Type*} [Finite σ]
    (e : σ → OpenPartialHomeomorph M E)
    (he : ∀ s, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e s) (e s).source)
    (he' : ∀ s, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e s).symm (e s).target)
    (c : σ → M) (hc : ∀ s, c s ∈ (e s).source ∧ e s (c s) = 0)
    {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (htarget : ∀ s, ball (0 : E) R ⊆ (e s).target)
    (hdisj : Pairwise fun s s' => Disjoint ((e s).source ∩ e s ⁻¹' ball 0 R)
      ((e s').source ∩ e s' ⁻¹' ball 0 R))
    (hcov : ∀ x, (∀ s, x ≠ c s) → (∃ a, x ∈ U a) ∧ ∃ i, x ∈ V i)
    {W : Set M} (hW : IsOpen W)
    (hWcov : ∀ x, (∀ s, x ∈ (e s).source → r < ‖e s x‖) → x ∈ W)
    {f : κ → ν → M → 𝔸} (hf : IsCocycleMap (E := E) G U g V g' W f)
    (t : σ → κ → M → 𝔸)
    (ht : ∀ s, IsTrivialisationM (E := E) G U g
      ((e s).source ∩ e s ⁻¹' (ball 0 R \ {0})) (t s))
    (τ : σ → ν → M → 𝔸)
    (hτ : ∀ s, IsTrivialisationM (E := E) G V g'
      ((e s).source ∩ e s ⁻¹' (ball 0 R \ {0})) (τ s)) :
    ∃ f' : κ → ν → M → 𝔸,
      IsCocycleMap (E := E) G U g V g' {x | ∀ s, x ≠ c s} f' ∧
      ∀ x, (∀ s, x ∈ (e s).source → ρ ≤ ‖e s x‖) → ∀ a i, f' a i x = f a i x := by
  classical
  set B : σ → Set M := fun s => (e s).source ∩ e s ⁻¹' (ball 0 R \ {0}) with hB
  have hBne : ∀ s, ∀ x ∈ B s, ∀ s', x ≠ c s' := by
    intro s x hx s' hxc
    rcases eq_or_ne s s' with rfl | hne
    · exact hx.2.2 (by rw [hxc, (hc s).2]; exact mem_singleton _)
    · exact Set.disjoint_left.1 (hdisj hne) ⟨hx.1, hx.2.1⟩
        (hxc ▸ ⟨(hc s').1, by simp [(hc s').2, lt_of_le_of_lt hr (hrρ.trans hρR)]⟩)
  have hBopen : ∀ s, IsOpen (B s) := fun s =>
    (e s).isOpen_inter_preimage (isOpen_ball.sdiff isClosed_singleton)
  -- membership in `W` on the outer part of a ball
  have hWB : ∀ s x, x ∈ (e s).source → e s x ∈ ball (0 : E) R → r < ‖e s x‖ → x ∈ W := by
    intro s x hx hxR hxr
    refine hWcov x fun s' hx' => ?_
    rcases eq_or_ne s s' with rfl | hne
    · exact hxr
    · by_contra hle
      exact Set.disjoint_left.1 (hdisj hne) ⟨hx, hxR⟩
        ⟨hx', mem_ball_zero_iff.2 (lt_of_le_of_lt (not_lt.1 hle) (hrρ.trans hρR))⟩
  -- the function on the annulus
  set An : Set E := {z | r < ‖z‖ ∧ ‖z‖ < R}
  have hAnB : ∀ s, ∀ z ∈ An, (e s).symm z ∈ B s ∧ (e s).symm z ∈ W := by
    intro s z hz
    have hzt : z ∈ (e s).target := htarget s (mem_ball_zero_iff.2 hz.2)
    have hez : e s ((e s).symm z) = z := (e s).right_inv hzt
    refine ⟨⟨(e s).map_target hzt, ?_⟩, hWB s _ ((e s).map_target hzt) ?_ ?_⟩
    · rw [mem_preimage, hez]
      exact ⟨mem_ball_zero_iff.2 hz.2, fun h => by
        rw [mem_singleton_iff] at h; subst h; simp [An] at hz; linarith [hz.1]⟩
    · rw [hez]; exact mem_ball_zero_iff.2 hz.2
    · rw [hez]; exact hz.1
  let w : σ → M → 𝔸 := fun s x =>
    if h : (∃ a, x ∈ U a) ∧ ∃ i, x ∈ V i then
      t s h.1.choose x * f h.1.choose h.2.choose x * (τ s h.2.choose x)⁻¹ʳ else 1
  have hw : ∀ s a i, ∀ x ∈ B s ∩ W ∩ U a ∩ V i,
      w s x = t s a x * f a i x * (τ s i x)⁻¹ʳ := by
    intro s a i x hx
    have hex : (∃ a, x ∈ U a) ∧ ∃ i, x ∈ V i := ⟨⟨a, hx.1.2⟩, ⟨i, hx.2⟩⟩
    simp only [w, dif_pos hex]
    generalize hb : hex.1.choose = b
    generalize hj : hex.2.choose = j
    have hxb : x ∈ U b := hb ▸ hex.1.choose_spec
    have hxj : x ∈ V j := hj ▸ hex.2.choose_spec
    obtain ⟨⟨⟨hxB, hxW⟩, hxa⟩, hxi⟩ := hx
    rw [show t s b x * f b j x = t s a x * (f a i x * g' i j x) by
      rw [← (ht s).mul_eq a b x ⟨hxB, hxa, hxb⟩, mul_assoc,
        hf.left a b j x ⟨⟨hxW, hxa, hxb⟩, hxj⟩, hf.right a i j x ⟨⟨hxW, hxa⟩, hxi, hxj⟩]]
    rw [← (hτ s).mul_eq i j x ⟨hxB, hxi, hxj⟩]
    have hu := (hG _ ((hτ s).mem i x ⟨hxB, hxi⟩)).1
    have hv : IsUnit (τ s i x * g' i j x) := by
      rw [(hτ s).mul_eq i j x ⟨hxB, hxi, hxj⟩]; exact (hG _ ((hτ s).mem j x ⟨hxB, hxj⟩)).1
    calc t s a x * (f a i x * g' i j x) * (τ s i x * g' i j x)⁻¹ʳ
        = t s a x * f a i x * ((τ s i x)⁻¹ʳ * τ s i x) *
            (g' i j x * (τ s i x * g' i j x)⁻¹ʳ) := by
          rw [Ring.inverse_mul_cancel _ hu]; noncomm_ring
      _ = t s a x * f a i x * (τ s i x)⁻¹ʳ *
            (τ s i x * g' i j x * (τ s i x * g' i j x)⁻¹ʳ) := by noncomm_ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hv, mul_one]
  have hwG : ∀ s, ∀ x ∈ B s ∩ W, w s x ∈ G := by
    intro s x hx
    obtain ⟨⟨a, ha⟩, i, hi⟩ := hcov x (hBne s x hx.1)
    rw [hw s a i x ⟨⟨hx, ha⟩, hi⟩]
    exact G.mul_mem (G.mul_mem ((ht s).mem a x ⟨hx.1, ha⟩) (hf.mem a i x ⟨⟨hx.2, ha⟩, hi⟩))
      (hG _ ((hτ s).mem i x ⟨hx.1, hi⟩)).2
  have hwsm : ∀ s, ∀ x ∈ B s ∩ W, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (w s) x := by
    intro s x hx
    obtain ⟨⟨a, ha⟩, i, hi⟩ := hcov x (hBne s x hx.1)
    have hO : IsOpen (B s ∩ W ∩ U a ∩ V i) :=
      (((hBopen s).inter hW).inter (hU a)).inter (hV i)
    have hxO : x ∈ B s ∩ W ∩ U a ∩ V i := ⟨⟨hx, ha⟩, hi⟩
    refine (ContMDiffWithinAt.contMDiffAt ?_ (hO.mem_nhds hxO)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) fun y hy => hw s a i y hy)
    refine contMDiffWithinAt_mul (contMDiffWithinAt_mul ?_ ?_) (contMDiffWithinAt_inverse ?_
      (hG _ ((hτ s).mem i x ⟨hx.1, hi⟩)).1)
    · exact ((ht s).contMDiffOn a x ⟨hx.1, ha⟩).mono fun y hy => ⟨hy.1.1.1, hy.1.2⟩
    · exact (hf.contMDiffOn a i x ⟨⟨hx.2, ha⟩, hi⟩).mono fun y hy => ⟨⟨hy.1.1.2, hy.1.2⟩, hy.2⟩
    · exact ((hτ s).contMDiffOn i x ⟨hx.1, hi⟩).mono fun y hy => ⟨hy.1.1.1, hy.2⟩
  have hext : ∀ s, ∃ v : E → 𝔸, ContDiffOn ℝ ∞ v {z | z ≠ 0 ∧ ‖z‖ < R} ∧
      (∀ z, z ≠ 0 → ‖z‖ < R → v z ∈ (G : Set 𝔸)) ∧
      ∀ z, ρ ≤ ‖z‖ → v z = w s ((e s).symm z) := fun s => by
    refine exists_extension_punctured hr hrρ hρR (contMDiffOn_iff_contDiffOn.1 fun z hz => ?_)
      fun z h1 h2 => hwG s _ (hAnB s z ⟨h1, h2⟩)
    exact ((hwsm s _ (hAnB s z hz)).comp z ((he' s).contMDiffAt ((e s).open_target.mem_nhds
      (htarget s (mem_ball_zero_iff.2 hz.2))))).contMDiffWithinAt
  choose v hvsm hvG hvw using hext
  set F : σ → κ → ν → M → 𝔸 := fun s a i x => (t s a x)⁻¹ʳ * v s (e s x) * τ s i x with hF
  -- the new map agrees with the old one on the outer part of each ball
  have hFeq : ∀ s a i, ∀ x ∈ B s, ρ ≤ ‖e s x‖ → x ∈ U a → x ∈ V i →
      F s a i x = f a i x := by
    intro s a i x hx hxρ ha hi
    have hxW : x ∈ W := hWB s x hx.1 hx.2.1 (lt_of_lt_of_le hrρ hxρ)
    simp only [hF]
    rw [hvw s _ hxρ, (e s).left_inv hx.1, hw s a i x ⟨⟨⟨hx, hxW⟩, ha⟩, hi⟩]
    have h1 := Ring.inverse_mul_cancel _ (hG _ ((ht s).mem a x ⟨hx, ha⟩)).1
    have h2 := Ring.inverse_mul_cancel _ (hG _ ((hτ s).mem i x ⟨hx, hi⟩)).1
    calc (t s a x)⁻¹ʳ * (t s a x * f a i x * (τ s i x)⁻¹ʳ) * τ s i x
        = ((t s a x)⁻¹ʳ * t s a x) * f a i x * ((τ s i x)⁻¹ʳ * τ s i x) := by noncomm_ring
      _ = f a i x := by rw [h1, h2, one_mul, mul_one]
  let f' : κ → ν → M → 𝔸 := fun a i x =>
    if h : ∃ s, x ∈ (e s).source ∧ ‖e s x‖ < ρ then F h.choose a i x else f a i x
  have huniq : ∀ s s' x, x ∈ (e s).source → ‖e s x‖ < R → x ∈ (e s').source → ‖e s' x‖ < R →
      s = s' := fun s s' x hx hn hx' hn' => by_contra fun hne =>
    Set.disjoint_left.1 (hdisj hne) ⟨hx, mem_ball_zero_iff.2 hn⟩ ⟨hx', mem_ball_zero_iff.2 hn'⟩
  have hf'out : ∀ x, (∀ s, x ∈ (e s).source → ρ ≤ ‖e s x‖) → ∀ a i, f' a i x = f a i x :=
    fun x hx a i => dif_neg fun ⟨s, hs, hlt⟩ => (hx s hs).not_gt hlt
  have hf'B : ∀ s, ∀ x ∈ B s, ∀ a i, x ∈ U a → x ∈ V i → f' a i x = F s a i x := by
    intro s x hx a i ha hi
    by_cases hlt : ‖e s x‖ < ρ
    · have h : ∃ s, x ∈ (e s).source ∧ ‖e s x‖ < ρ := ⟨s, hx.1, hlt⟩
      have hs' : h.choose = s := huniq _ s x h.choose_spec.1 (h.choose_spec.2.trans hρR) hx.1
        (mem_ball_zero_iff.1 hx.2.1)
      simp only [f', dif_pos h, hs']
    · rw [hFeq s a i x hx (not_lt.1 hlt) ha hi]
      refine hf'out x (fun s' hs' => ?_) a i
      by_contra hc'
      have := huniq s s' x hx.1 (mem_ball_zero_iff.1 hx.2.1) hs' ((not_le.1 hc').trans hρR)
      exact hlt (this ▸ not_le.1 hc')
  have hcase : ∀ x, (∀ s, x ≠ c s) →
      (∃ s, x ∈ B s) ∨ (x ∈ W ∧ ∀ᶠ y in 𝓝 x, ∀ a i, f' a i y = f a i y) := by
    intro x hx
    by_cases h : ∃ s, x ∈ B s
    · exact Or.inl h
    have hfar : ∀ s, x ∈ (e s).source → R ≤ ‖e s x‖ := fun s hs => by
      by_contra hc'
      refine h ⟨s, hs, mem_ball_zero_iff.2 (not_le.1 hc'), fun h0 => hx s ?_⟩
      rw [mem_singleton_iff] at h0
      rw [← (e s).left_inv hs, h0, ← (hc s).2, (e s).left_inv (hc s).1]
    refine Or.inr ⟨hWcov x fun s hs =>
      lt_of_lt_of_le (hrρ.trans hρR) (hfar s hs), ?_⟩
    have hC : IsClosed (⋃ s, (e s).symm '' closedBall (0 : E) ρ) := isClosed_iUnion_of_finite
      fun s => (((isCompact_closedBall (0 : E) ρ).image_of_continuousOn
        ((e s).continuousOn_symm.mono fun z hz => htarget s (mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hz).trans_lt hρR))))).isClosed
    have hxC : x ∉ ⋃ s, (e s).symm '' closedBall (0 : E) ρ := by
      simp only [mem_iUnion, mem_image, not_exists, not_and]
      rintro s z hz rfl
      have hzt := htarget s (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hρR))
      have := hfar s ((e s).map_target hzt)
      rw [(e s).right_inv hzt] at this
      linarith [mem_closedBall_zero_iff.1 hz]
    filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
    refine hf'out y fun s hs => not_lt.1 fun hlt => hy (mem_iUnion.2 ⟨s, e s y, ?_, ?_⟩)
    · exact mem_closedBall_zero_iff.2 hlt.le
    · exact (e s).left_inv hs
  refine ⟨f', ⟨fun a i => ?_, ?_, ?_, ?_⟩, hf'out⟩
  · intro x ⟨⟨hx, ha⟩, hi⟩
    rcases hcase x hx with ⟨s, hs⟩ | ⟨hxW, hev⟩
    · have hO : IsOpen (B s ∩ U a ∩ V i) := ((hBopen s).inter (hU a)).inter (hV i)
      have hxO : x ∈ B s ∩ U a ∩ V i := ⟨⟨hs, ha⟩, hi⟩
      refine ((ContMDiffWithinAt.contMDiffAt ?_ (hO.mem_nhds hxO)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hO.mem_nhds hxO) fun y hy =>
          hf'B s y hy.1.1 a i hy.1.2 hy.2)).contMDiffWithinAt
      refine contMDiffWithinAt_mul (contMDiffWithinAt_mul (contMDiffWithinAt_inverse
        (((ht s).contMDiffOn a x ⟨hs, ha⟩).mono fun y hy => hy.1)
        (hG _ ((ht s).mem a x ⟨hs, ha⟩)).1) ?_)
        (((hτ s).contMDiffOn i x ⟨hs, hi⟩).mono fun y hy => ⟨hy.1.1, hy.2⟩)
      have hvx : ContDiffAt ℝ ∞ (v s) (e s x) := (hvsm s).contDiffAt
        (IsOpen.mem_nhds (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const))
          ⟨hs.2.2, mem_ball_zero_iff.1 hs.2.1⟩)
      exact hvx.comp_contMDiffWithinAt (g := v s) ((he s x hs.1).mono fun y hy => hy.1.1.1)
    · have hO : IsOpen (W ∩ U a ∩ V i) := (hW.inter (hU a)).inter (hV i)
      exact (((hf.contMDiffOn a i x ⟨⟨hxW, ha⟩, hi⟩).contMDiffAt
        (hO.mem_nhds ⟨⟨hxW, ha⟩, hi⟩)).congr_of_eventuallyEq
        (hev.mono fun y hy => hy a i)).contMDiffWithinAt
  · intro a i x ⟨⟨hx, ha⟩, hi⟩
    rcases hcase x hx with ⟨s, hs⟩ | ⟨hxW, hev⟩
    · rw [hf'B s x hs a i ha hi]
      exact G.mul_mem (G.mul_mem (hG _ ((ht s).mem a x ⟨hs, ha⟩)).2
        (hvG s _ hs.2.2 (mem_ball_zero_iff.1 hs.2.1))) ((hτ s).mem i x ⟨hs, hi⟩)
    · rw [hev.self_of_nhds a i]
      exact hf.mem a i x ⟨⟨hxW, ha⟩, hi⟩
  · intro a b i x ⟨⟨hx, ha, hb⟩, hi⟩
    rcases hcase x hx with ⟨s, hs⟩ | ⟨hxW, hev⟩
    · rw [hf'B s x hs b i hb hi, hf'B s x hs a i ha hi]
      simp only [hF]
      have hta := (hG _ ((ht s).mem a x ⟨hs, ha⟩)).1
      have htb := (hG _ ((ht s).mem b x ⟨hs, hb⟩)).1
      have key : g a b x * (t s b x)⁻¹ʳ = (t s a x)⁻¹ʳ := by
        calc g a b x * (t s b x)⁻¹ʳ
            = (t s a x)⁻¹ʳ * (t s a x * g a b x) * (t s b x)⁻¹ʳ := by
              rw [← mul_assoc, Ring.inverse_mul_cancel _ hta, one_mul]
          _ = _ := by
              rw [(ht s).mul_eq a b x ⟨hs, ha, hb⟩, mul_assoc, Ring.mul_inverse_cancel _ htb,
                mul_one]
      rw [← mul_assoc, ← mul_assoc, key]
    · rw [hev.self_of_nhds a i, hev.self_of_nhds b i]
      exact hf.left a b i x ⟨⟨hxW, ha, hb⟩, hi⟩
  · intro a i j x ⟨⟨hx, ha⟩, hi, hj⟩
    rcases hcase x hx with ⟨s, hs⟩ | ⟨hxW, hev⟩
    · rw [hf'B s x hs a i ha hi, hf'B s x hs a j ha hj]
      simp only [hF]
      rw [mul_assoc, (hτ s).mul_eq i j x ⟨hs, hi, hj⟩]
    · rw [hev.self_of_nhds a i, hev.self_of_nhds a j]
      exact hf.right a i j x ⟨⟨hxW, ha⟩, hi, hj⟩

end GaugePatching
