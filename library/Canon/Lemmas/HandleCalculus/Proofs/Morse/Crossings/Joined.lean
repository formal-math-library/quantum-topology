/-
Tubed links up to isotopy off fixed circles and strip crossings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node

/-!
# Tubed links up to isotopy off fixed circles and strip crossings

A fixed system of tubes `τ` gives the circles, its cores.  A tubed link is off them when it misses
them.  Two such links are joined off the circles when isotopies off them and strip crossings lead
from one to the other; a strip crossing carries one straight piece of a tube across one circle, in
the coordinates of the tube of the circle.

## Main definitions

* `HandleCalculus.Cerf.IsOff`, `IsIsotopicOff`, `IsStripCrossing`, `IsJoinedOff`, `IsGermJoined`.

## Main results

* `HandleCalculus.Cerf.isGermJoined_of_family`: germs in a family off the circles are joined.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {m k : ℕ}


/-- The closed tube of radius one. -/
def tubeSet {X : Type*} (T : Fin m → ℝ × ℂ → X) (i : Fin m) : Set X :=
  T i '' (univ ×ˢ closedBall (0 : ℂ) 1)

/-- The tubes miss the cores of `τ`. -/
def IsOff {X : Type*} (τ : Fin k → ℝ × ℂ → X) (T : Fin m → ℝ × ℂ → X) : Prop :=
  ∀ i a p t, T i p ≠ τ a (t, 0)

/-- A family of tubes, all off the cores of `τ`, runs from one system to the other. -/
def IsIsotopicOff (τ : Fin k → ℝ × ℂ → N) (T T' : Fin m → ℝ × ℂ → N) : Prop :=
  ∃ H : ℝ → Fin m → ℝ × ℂ → N,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
    (∀ u, IsTubes (H u)) ∧ (∀ u, IsOff τ (H u)) ∧ H 0 = T ∧ H 1 = T'

/-- The box in which a strip crosses a circle. -/
def stripBox : Set (ℂ × ℝ) := {p | |p.1.re| < 8 ∧ |p.1.im| < 8 ∧ |p.2| < 1}

/-- A straight piece of a tube about the axis, as the box of a crossing sees it. -/
def stripMap {X : Type*} (K : ℝ × ℂ → X) (θ₀ ε : ℝ) (c : ℂ) (σ : ℂ → ℂ) (p : ℂ × ℝ) : X :=
  K (θ₀ + ε * p.2, c * σ p.1)

/-- The tube `i` crosses a circle in a strip.  In the coordinates `(z, x)` of the tube of the
circle `a`, scaled and turned, the circle is the axis, the piece of the tube `i` over
`s = x / 16` is the line `y = -3` framed by the plane, and it moves to the graph of `slideGraph`,
on the other side of the axis; everything else stays. -/
def IsStripCrossing (τ : Fin k → ℝ × ℂ → N) (T T' : Fin m → ℝ × ℂ → N) : Prop :=
  ∃ (i : Fin m) (a : Fin k) (θ₀ ε : ℝ) (c : ℂ) (σ : ℂ → ℂ), ε ≠ 0 ∧ |ε| ≤ 1 ∧ c ≠ 0 ∧
    (σ = id ∨ σ = starRingEnd ℂ) ∧ (∀ j, j ≠ i → T' j = T j) ∧
    (∀ j, j ≠ i → Disjoint (stripMap (τ a) θ₀ ε c σ '' stripBox) (tubeSet T j)) ∧
    (∀ s w, ‖w‖ ≤ 1 → T i (s, w) ∈ stripMap (τ a) θ₀ ε c σ '' stripBox →
      ∃ (x : ℝ) (n : ℤ), |x| < 8 ∧ s = x / 16 + n * (2 * π)) ∧
    (∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
      T i (x / 16, w) = stripMap (τ a) θ₀ ε c σ (⟨x, -3 + w.re / 8⟩, w.im / 8) ∧
      T' i (x / 16, w) = stripMap (τ a) θ₀ ε c σ (⟨x, slideGraph x + w.re / 8⟩, w.im / 8)) ∧
    ∀ s w, ‖w‖ ≤ 1 → (∀ n : ℤ, 4 / 16 ≤ |s - n * (2 * π)|) → T' i (s, w) = T i (s, w)

/-- One step between tubed links off the circles: an isotopy off them or a strip crossing. -/
def IsOffStep (τ : Fin k → ℝ × ℂ → N) (T T' : Fin m → ℝ × ℂ → N) : Prop :=
  IsTubes T ∧ IsTubes T' ∧ IsOff τ T ∧ IsOff τ T' ∧
    (IsIsotopicOff τ T T' ∨ IsStripCrossing τ T T')

/-- Isotopies off the circles and strip crossings lead from one tubed link to the other. -/
def IsJoinedOff (τ : Fin k → ℝ × ℂ → N) (T T' : Fin m → ℝ × ℂ → N) : Prop :=
  Relation.EqvGen (IsOffStep τ) T T'

/-- All small shrinkings of two maps with embedded cores are joined off the circles. -/
def IsGermJoined (τ : Fin k → ℝ × ℂ → N) (T T' : Fin m → ℝ × ℂ → N) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), IsJoinedOff τ (shrink r T) (shrink r T')

variable {τ : Fin k → ℝ × ℂ → N} {T T' T'' : Fin m → ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Germs are joined to themselves. -/
theorem IsGermJoined.refl (T : Fin m → ℝ × ℂ → N) : IsGermJoined τ T T :=
  Eventually.of_forall fun _ => Relation.EqvGen.refl _

omit [IsManifold (𝓡 3) ∞ N] in
/-- Being joined as germs is symmetric. -/
theorem IsGermJoined.symm (h : IsGermJoined τ T T') : IsGermJoined τ T' T :=
  h.mono fun _ h => h.symm _ _

omit [IsManifold (𝓡 3) ∞ N] in
/-- Being joined as germs is transitive. -/
theorem IsGermJoined.trans (h : IsGermJoined τ T T') (h' : IsGermJoined τ T' T'') :
    IsGermJoined τ T T'' :=
  (h.and h').mono fun _ h => h.1.trans _ _ _ h.2

omit [IsManifold (𝓡 3) ∞ N] in
/-- A change of the squeeze of the normal coordinate is smooth in all variables. -/
theorem contMDiff_mix {K : ℝ → Fin m → ℝ × ℂ → N}
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2) {σ c d : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (i : Fin m) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K (σ q.1) i (q.2.1, squeezeMix (c q.1) (d q.1) q.2.2) := by
  have hsn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × ℝ × ℂ => squeezeMix (c q.1) (d q.1) q.2.2 :=
    (contDiff_squeezeMix.contMDiff).comp
      (((hc.contMDiff.comp contMDiff_fst).prodMk_space (hd.contMDiff.comp contMDiff_fst)).prodMk_space
        (contMDiff_snd.comp contMDiff_snd))
  exact (hK i).comp ((hσ.contMDiff.comp contMDiff_fst).prodMk
    ((contMDiff_fst.comp contMDiff_snd).prodMk hsn))

omit [IsManifold (𝓡 3) ∞ N] in
/-- Maps which embed a periodic region, with the normal coordinate squeezed into it, are tubes. -/
theorem isTubes_squeezeMix {T : Fin m → ℝ × ℂ → N}
    (hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i))
    (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)) {S : Set ℂ}
    (hbij : ∀ i s, ∀ w ∈ S, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, w)))
    (hinj : ∀ i j s t, ∀ w ∈ S, ∀ w' ∈ S, T i (s, w) = T j (t, w') →
      i = j ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π))
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) (hS : ∀ w, squeezeMix c d w ∈ S) :
    IsTubes fun i (p : ℝ × ℂ) => T i (p.1, squeezeMix c d p.2) := by
  have hφ : ContDiff ℝ ∞ (squeezeMix c d) :=
    contDiff_squeezeMix.comp ((contDiff_const (c := (c, d))).prodMk contDiff_id)
  exact isTubes_comp (Ψ := fun _ p => (p.1, squeezeMix c d p.2)) hT hper hbij hinj
    (fun _ => contDiff_fst.prodMk (hφ.comp contDiff_snd)) (fun _ t w => by simp)
    (fun _ p q e => Prod.ext (congrArg Prod.fst e :)
      (injective_squeezeMix hc hd hcd (congrArg Prod.snd e :)))
    (fun _ => bijective_fderiv_normal hφ (injective_fderiv_squeezeMix hc hd hcd))
    fun _ p => hS p.2

omit [IsManifold (𝓡 3) ∞ N] in
/-- The circles form a compact set. -/
theorem isCompact_circles (hτ : IsTubes τ) :
    IsCompact (⋃ a, range fun t : ℝ => τ a (t, 0)) := isCompact_iUnion fun a => by
  rw [← (Periodic.image_Icc (f := fun t : ℝ => τ a (t, 0)) (fun t => hτ.periodic a t 0) two_pi_pos 0)]
  exact isCompact_Icc.image
    ((hτ.contMDiff a).continuous.comp (continuous_id.prodMk continuous_const))

variable [T2Space N]

/-- Germs in a family with embedded cores off the circles are joined. -/
theorem isGermJoined_of_family (hτ : IsTubes τ) {K : ℝ → Fin m → ℝ × ℂ → N}
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w))
    (hcores : ∀ u ∈ Icc (0 : ℝ) 1, IsCores (K u))
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i a s t, K u i (s, 0) ≠ τ a (t, 0)) :
    IsGermJoined τ (K 0) (K 1) := by
  obtain ⟨U, -, hIU, r, hr, hU⟩ := exists_radius hK hper isCompact_Icc hcores
  obtain ⟨V, -, hIV, r', hr', hV⟩ := exists_radius_off (τ := τ)
    (fun a => (hτ.contMDiff a).continuous.comp (continuous_id.prodMk continuous_const))
    (fun a t => hτ.periodic a t 0) (fun i => (hK i).continuous) hper isCompact_Icc hoff
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min r r' / 2 by positivity)] with ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have hρr : 2 * ρ < r := by linarith [hρ.2, min_le_left r r']
  have hρr' : 2 * ρ < r' := by linarith [hρ.2, min_le_right r r']
  have hσ : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set H : ℝ → Fin m → ℝ × ℂ → N := fun u => shrink ρ (K (smoothTransition u))
  have hH : ∀ u, IsTubes (H u) := fun u =>
    isTubes_squeezeMix (fun i => (hcores _ (hσ u)).contMDiff i) (fun i t w => hper _ i t w)
      (hU _ (hIU (hσ u))).1 (hU _ (hIU (hσ u))).2 le_rfl hρ0.le (by linarith)
      fun w => mem_ball_zero_iff.2 ((norm_squeezeMix_zero_lt hρ0 w).trans hρr)
  have hHoff : ∀ u, IsOff τ (H u) := fun u i a p t =>
    hV _ (hIV (hσ u)) i a p.1 t _
      (mem_ball_zero_iff.2 ((norm_squeezeMix_zero_lt hρ0 _).trans hρr'))
  have h0 : H 0 = shrink ρ (K 0) := by simp [H, smoothTransition.zero]
  have h1 : H 1 = shrink ρ (K 1) := by simp [H, smoothTransition.one]
  refine Relation.EqvGen.rel _ _ ⟨h0 ▸ hH 0, h1 ▸ hH 1, h0 ▸ hHoff 0, h1 ▸ hHoff 1, Or.inl
    ⟨H, fun i => ?_, hH, hHoff, h0, h1⟩⟩
  simpa [H, shrink] using contMDiff_mix hK smoothTransition.contDiff (contDiff_const (c := (0 : ℝ)))
    (contDiff_const (c := ρ)) i

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A tubed link off the circles is joined to its shrinkings. -/
theorem IsTubes.isJoinedOff_shrink (hT : IsTubes T) (hoff : IsOff τ T) {r : ℝ} (hr : 0 < r) :
    IsJoinedOff τ T (shrink r T) := by
  set c : ℝ → ℝ := fun u => 1 - smoothTransition u
  set d : ℝ → ℝ := fun u => smoothTransition u * r
  have hc : ∀ u, 0 ≤ c u := fun u => sub_nonneg.2 (smoothTransition.le_one u)
  have hd : ∀ u, 0 ≤ d u := fun u => mul_nonneg (smoothTransition.nonneg u) hr.le
  have hcd : ∀ u, 0 < c u + d u := fun u => by
    rcases eq_or_lt_of_le (hc u) with h | h
    · have h' : smoothTransition u = 1 := by simp only [c] at h; linarith
      show 0 < c u + smoothTransition u * r
      rw [← h, h']; linarith
    · linarith [hd u]
  set H : ℝ → Fin m → ℝ × ℂ → N := fun u i p => T i (p.1, squeezeMix (c u) (d u) p.2)
  have hH : ∀ u, IsTubes (H u) := fun u =>
    isTubes_squeezeMix hT.contMDiff hT.periodic (S := univ)
      (fun i s w _ => hT.mfderiv_bijective i (s, w))
      (fun i j s t w _ w' _ => hT.injective i j s t w w') (hc u) (hd u) (hcd u)
      fun _ => mem_univ _
  have hHoff : ∀ u, IsOff τ (H u) := fun u i a p t => hoff i a _ t
  have h0 : H 0 = T := by
    funext i p
    simp [H, c, d, squeezeMix, smoothTransition.zero]
  have h1 : H 1 = shrink r T := by
    funext i p
    simp [H, c, d, shrink, smoothTransition.one]
  refine Relation.EqvGen.rel _ _ ⟨h0 ▸ hH 0, h1 ▸ hH 1, h0 ▸ hHoff 0, h1 ▸ hHoff 1, Or.inl
    ⟨H, fun i => ?_, hH, hHoff, h0, h1⟩⟩
  exact contMDiff_mix (K := fun _ => T) (fun i => (hT.contMDiff i).comp contMDiff_snd)
    contDiff_id (contDiff_const.sub smoothTransition.contDiff)
    (smoothTransition.contDiff.mul contDiff_const) i

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Tubed links joined as germs are joined. -/
theorem IsGermJoined.isJoinedOff (h : IsGermJoined τ T T') (hT : IsTubes T) (hT' : IsTubes T')
    (hoff : IsOff τ T) (hoff' : IsOff τ T') : IsJoinedOff τ T T' := by
  obtain ⟨r, hr, hr0⟩ := (h.and eventually_mem_nhdsWithin).exists
  exact (hT.isJoinedOff_shrink hoff hr0).trans _ _ _
    (hr.trans _ _ _ ((hT'.isJoinedOff_shrink hoff' hr0).symm _ _))

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Germs are joined when one pair of shrinkings to tubes off the circles is joined. -/
theorem IsGermJoined.of_shrink {r₀ : ℝ} (hr₀ : 0 < r₀) (hT : IsTubes (shrink r₀ T))
    (hT' : IsTubes (shrink r₀ T')) (hoff : IsOff τ (shrink r₀ T))
    (hoff' : IsOff τ (shrink r₀ T')) (h : IsJoinedOff τ (shrink r₀ T) (shrink r₀ T')) :
    IsGermJoined τ T T' := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r₀ / 2 by positivity)] with r hr
  have hq : 0 < r / r₀ := div_pos hr.1 hr₀
  have hq2 : r / r₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hr₀]; linarith [hr.2]
  have e : ∀ S : Fin m → ℝ × ℂ → N, shrink (r / r₀) (shrink r₀ S) = shrink r S := fun S => by
    rw [shrink_shrink hq hq2, mul_div_cancel₀ r hr₀.ne']
  rw [← e T, ← e T']
  exact ((hT.isJoinedOff_shrink hoff hq).symm _ _).trans _ _ _
    (h.trans _ _ _ (hT'.isJoinedOff_shrink hoff' hq))

end HandleCalculus.Cerf

end
