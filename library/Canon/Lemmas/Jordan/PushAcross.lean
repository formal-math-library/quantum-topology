/-
Pushing a compact set across a line, away from a closed set.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# Pushing a compact set across a line

Let `K` be a compact subset of the closed upper half plane, every point of which is joined to the
real axis inside `K`, and let `A` be a closed subset of the open upper half plane, disjoint from
`K`, every point of which is joined inside `A` to points of arbitrarily large norm.  Then an
isotopy of the plane with compact support, which moves no point of `A`, pushes `K` into the open
lower half plane and keeps the open lower half plane in itself; below the axis it only moves
points of a strip as thin as one wishes.

Nothing is assumed on the way `K` and `A` sit in the plane beyond this: the proof does not look
at them.  Janiszewski's theorem gives an arc above `K` and below `A` from a point of the axis on
the left of `K` to one on its right, and a second arc between `K` and the first one.  The first
arc and a half circle below the axis bound a Jordan domain, of which the second arc and the
segment of the axis are two crosscuts with the same ends; a homeomorphism of the plane that
moves only points of this domain carries the second arc onto the segment, and the Alexander
trick in the domain makes it the end of an isotopy.

## Main statements

* `Jordan.exists_isotopy_of_forall_notMem_inside`: a homeomorphism of the plane that moves only
  points inside a Jordan curve is the end of an isotopy through such homeomorphisms.
* `Jordan.exists_isotopy_push_across`: the push across the axis.
-/

open Set Metric Topology

namespace Jordan

/-! ### The Alexander trick inside a Jordan curve -/

/-- A homeomorphism of the plane which fixes every point of norm at least `1` is the end of a
continuous family of such homeomorphisms starting at the identity. -/
theorem exists_isotopy_of_forall_one_le_norm (H : ℂ ≃ₜ ℂ) (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) :
    ∃ Ψ : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => Ψ p.1 p.2) ∧
      Ψ 0 = Homeomorph.refl ℂ ∧ Ψ 1 = H ∧ ∀ t z, 1 ≤ ‖z‖ → Ψ t z = z := by
  have hHs : ∀ z : ℂ, 1 ≤ ‖z‖ → H.symm z = z := fun z hz => by
    rw [H.symm_apply_eq, hH z hz]
  have hle : ∀ (G : ℂ ≃ₜ ℂ), (∀ z : ℂ, 1 ≤ ‖z‖ → G z = z) → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖G z‖ ≤ 1 := by
    intro G hG z hz
    by_contra h
    have h2 : G.symm (G z) = G z := by
      rw [G.symm_apply_eq, hG _ (not_le.1 h).le]
    rw [G.symm_apply_apply] at h2
    exact h (h2 ▸ hz)
  let k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨H x, mem_closedBall_zero_iff.2 (hle H hH x (mem_closedBall_zero_iff.1 x.2))⟩
  let k' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨H.symm x, mem_closedBall_zero_iff.2 (hle H.symm hHs x (mem_closedBall_zero_iff.1 x.2))⟩
  have hkc : Continuous k := (H.continuous.comp continuous_subtype_val).subtype_mk _
  have hk'c : Continuous k' := (H.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hkfix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x := fun x hx =>
    Subtype.ext (hH _ hx.ge)
  have hk'fix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k' x = x := fun x hx =>
    Subtype.ext (hHs _ hx.ge)
  have hkk' : k ∘ k' = id := funext fun x => Subtype.ext (H.apply_symm_apply _)
  have hk'k : k' ∘ k = id := funext fun x => Subtype.ext (H.symm_apply_apply _)
  have hid : ∀ (t : ℝ) (x : ℂ), AlexanderTrick.family
      (id : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (t, x) = x := by
    intro t x
    rcases eq_or_ne t 0 with rfl | ht
    · rw [AlexanderTrick.family_zero]
    · rw [AlexanderTrick.family_of_ne_zero _ ht, AlexanderTrick.ext_id, smul_smul,
        mul_inv_cancel₀ ht, one_smul]
  have hcont : ∀ (j : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1), Continuous j →
      Continuous fun p : unitInterval × ℂ => AlexanderTrick.family j ((p.1 : ℝ), p.2) :=
    fun j hj => (AlexanderTrick.continuous_family hj).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hfixed : ∀ (j : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1),
      (∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → j x = x) → ∀ (t : unitInterval) (z : ℂ),
      1 ≤ ‖z‖ → AlexanderTrick.family j ((t : ℝ), z) = z := by
    intro j hj t z hz
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0, AlexanderTrick.family_zero]
    · have hy : 1 ≤ ‖(t : ℝ)⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
        have h1 : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ h0).2 t.2.2
        nlinarith
      rw [AlexanderTrick.family_of_ne_zero j h0.ne', AlexanderTrick.ext_of_one_le hj hy,
        smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  let Ψ : unitInterval → ℂ ≃ₜ ℂ := fun t =>
    { toFun := fun z => AlexanderTrick.family k ((t : ℝ), z)
      invFun := fun z => AlexanderTrick.family k' ((t : ℝ), z)
      left_inv := fun z => by
        show AlexanderTrick.family k' ((t : ℝ), AlexanderTrick.family k ((t : ℝ), z)) = z
        rw [AlexanderTrick.family_comp hk'fix hkfix, hk'k, hid]
      right_inv := fun z => by
        show AlexanderTrick.family k ((t : ℝ), AlexanderTrick.family k' ((t : ℝ), z)) = z
        rw [AlexanderTrick.family_comp hkfix hk'fix, hkk', hid]
      continuous_toFun := (hcont k hkc).comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (hcont k' hk'c).comp (continuous_const.prodMk continuous_id) }
  refine ⟨Ψ, hcont k hkc, ?_, ?_, fun t z hz => hfixed k hkfix t z hz⟩
  · ext z
    show AlexanderTrick.family k ((0 : ℝ), z) = z
    rw [AlexanderTrick.family_zero]
  · ext z
    show AlexanderTrick.family k ((1 : ℝ), z) = H z
    rw [AlexanderTrick.family_one]
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [AlexanderTrick.ext_of_norm_le k hz]
    · rw [AlexanderTrick.ext_of_one_le hkfix hz.le, hH z hz.le]

/-- **The Alexander trick inside a Jordan curve.**  A homeomorphism of the plane which moves only
points inside the Jordan curve `J` is the end of a continuous family of such homeomorphisms
starting at the identity. -/
theorem exists_isotopy_of_forall_notMem_inside {J : Set ℂ} (hJ : IsJordanCurve J) (g : ℂ ≃ₜ ℂ)
    (hg : ∀ z, z ∉ inside J → g z = z) :
    ∃ Ψ : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => Ψ p.1 p.2) ∧
      Ψ 0 = Homeomorph.refl ℂ ∧ Ψ 1 = g ∧ ∀ t z, z ∉ inside J → Ψ t z = z := by
  obtain ⟨Θ, hΘ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hin : Θ '' inside J = ball 0 1 := by
    rw [← inside_image, hΘ, inside_sphere one_pos]
  have hmem : ∀ z, z ∉ inside J ↔ 1 ≤ ‖Θ z‖ := by
    intro z
    have h : Θ z ∈ Θ '' inside J ↔ z ∈ inside J := Θ.injective.mem_set_image
    rw [hin, mem_ball_zero_iff] at h
    rw [← h, not_lt]
  obtain ⟨Φ, hΦc, hΦ0, hΦ1, hΦfix⟩ := exists_isotopy_of_forall_one_le_norm
    ((Θ.symm.trans g).trans Θ) (fun z hz => by
      show Θ (g (Θ.symm z)) = z
      rw [hg _ ((hmem _).2 (by simpa using hz)), Θ.apply_symm_apply])
  refine ⟨fun t => (Θ.trans (Φ t)).trans Θ.symm, ?_, ?_, ?_, ?_⟩
  · exact Θ.symm.continuous.comp
      (hΦc.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd)))
  · ext z
    simp [hΦ0]
  · ext z
    simp [hΦ1]
  · intro t z hz
    show Θ.symm (Φ t (Θ z)) = z
    rw [hΦfix t _ ((hmem z).1 hz), Θ.symm_apply_apply]

/-! ### Elementary plane geometry -/

/-- The square of the norm of a complex number, in real and imaginary parts. -/
theorem sq_norm_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The points of a segment of the plane, in real and imaginary parts. -/
theorem exists_of_mem_segment {p q z : ℂ} (hz : z ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.re = p.re + t * (q.re - p.re) ∧
      z.im = p.im + t * (q.im - p.im) := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t, ht.1, ht.2, by simp, by simp⟩

/-- A point joined to a second one by three segments in a set lies in the connected component
of the second one in that set. -/
theorem mem_connectedComponentIn_of_segments {S : Set ℂ} {a c d b : ℂ}
    (h₁ : segment ℝ a c ⊆ S) (h₂ : segment ℝ c d ⊆ S) (h₃ : segment ℝ d b ⊆ S) :
    b ∈ connectedComponentIn S a := by
  have hU : IsPreconnected (segment ℝ a c ∪ segment ℝ c d ∪ segment ℝ d b) :=
    ((convex_segment a c).isPreconnected.union c (right_mem_segment ℝ a c)
      (left_mem_segment ℝ c d) (convex_segment c d).isPreconnected).union d
      (Or.inr (right_mem_segment ℝ c d)) (left_mem_segment ℝ d b)
      (convex_segment d b).isPreconnected
  exact hU.subset_connectedComponentIn (Or.inl (Or.inl (left_mem_segment ℝ a c)))
    (union_subset (union_subset h₁ h₂) h₃) (Or.inr (right_mem_segment ℝ d b))

/-- A point from which a ray misses a set lies in the outside of that set. -/
theorem mem_outside_of_forall_add_smul_notMem {K : Set ℂ} {z v : ℂ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → z + t • v ∉ K) : z ∈ outside K := by
  have hz : z ∉ K := by simpa using h 0 le_rfl
  refine ⟨hz, fun hb => ?_⟩
  have hmem : ∀ t : ℝ, 0 ≤ t → z + t • v ∈ connectedComponentIn Kᶜ z := by
    have hray : (fun t : ℝ => z + t • v) '' Ici 0 ⊆ connectedComponentIn Kᶜ z := by
      refine IsPreconnected.subset_connectedComponentIn ?_ ⟨0, self_mem_Ici, ?_⟩ ?_
      · exact isPreconnected_Ici.image _
          (by fun_prop : Continuous fun t : ℝ => z + t • v).continuousOn
      · simp
      · rintro _ ⟨t, ht, rfl⟩
        exact h t ht
    exact fun t ht => hray ⟨t, ht, rfl⟩
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hR0 : 0 ≤ R := (norm_nonneg z).trans (hR z (by simpa using hmem 0 le_rfl))
  have ht0 : 0 ≤ (R + ‖z‖ + 1) / ‖v‖ :=
    div_nonneg (by linarith [norm_nonneg z]) hv0.le
  have h1 := hR _ (hmem _ ht0)
  have h2 : ‖((R + ‖z‖ + 1) / ‖v‖) • v‖ = R + ‖z‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hv0.ne']
  have h3 := norm_sub_norm_le (((R + ‖z‖ + 1) / ‖v‖) • v) (-z)
  rw [sub_neg_eq_add, norm_neg, h2, add_comm _ z] at h3
  linarith

/-! ### The lower half circle -/

/-- The lower half of the circle of radius `r` about the origin. -/
def lowerHalfCircle (r : ℝ) : Set ℂ := {z | ‖z‖ = r ∧ z.im ≤ 0}

/-- The lower half of the closed disc of radius `r` about the origin. -/
def lowerHalfDisc (r : ℝ) : Set ℂ := {z | ‖z‖ ≤ r ∧ z.im ≤ 0}

/-- The lower half circle lies in the lower half disc. -/
theorem lowerHalfCircle_subset_lowerHalfDisc (r : ℝ) : lowerHalfCircle r ⊆ lowerHalfDisc r :=
  fun _ hz => ⟨hz.1.le, hz.2⟩

/-- The lower half disc is compact. -/
theorem isCompact_lowerHalfDisc (r : ℝ) : IsCompact (lowerHalfDisc r) := by
  have h : lowerHalfDisc r = closedBall 0 r ∩ {z : ℂ | z.im ≤ 0} := by
    ext z
    simp [lowerHalfDisc]
  rw [h]
  exact (isCompact_closedBall 0 r).inter_right (isClosed_le Complex.continuous_im continuous_const)

/-- The lower half circle is an arc between its two points on the real axis. -/
theorem isArc_lowerHalfCircle {r : ℝ} (hr : 0 < r) :
    IsArc (lowerHalfCircle r) (-(r : ℂ)) (r : ℂ) := by
  have hγ : ContinuousOn (fun x : ℝ => (⟨x, -√(r ^ 2 - x ^ 2)⟩ : ℂ)) (Icc (-r) r) := by
    have h : Continuous fun x : ℝ => (⟨x, -√(r ^ 2 - x ^ 2)⟩ : ℂ) := by
      have : (fun x : ℝ => (⟨x, -√(r ^ 2 - x ^ 2)⟩ : ℂ)) =
          fun x : ℝ => (x : ℂ) + ((-√(r ^ 2 - x ^ 2) : ℝ) : ℂ) * Complex.I := by
        funext x
        apply Complex.ext <;> simp
      rw [this]
      fun_prop
    exact h.continuousOn
  have hinj : InjOn (fun x : ℝ => (⟨x, -√(r ^ 2 - x ^ 2)⟩ : ℂ)) (Icc (-r) r) := by
    intro x _ y _ hxy
    exact congrArg Complex.re hxy
  have himg : (fun x : ℝ => (⟨x, -√(r ^ 2 - x ^ 2)⟩ : ℂ)) '' Icc (-r) r = lowerHalfCircle r := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx2 : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      refine ⟨?_, by simp⟩
      have h1 : ‖(⟨x, -√(r ^ 2 - x ^ 2)⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
        rw [sq_norm_eq_re_sq_add_im_sq]
        simp only [neg_sq, Real.sq_sqrt hx2]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h1
    · rintro ⟨hz, hz0⟩
      have h1 : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by rw [← sq_norm_eq_re_sq_add_im_sq, hz]
      have hre : z.re ∈ Icc (-r) r := by
        constructor <;> nlinarith [sq_nonneg z.im]
      refine ⟨z.re, hre, ?_⟩
      apply Complex.ext
      · rfl
      · show -√(r ^ 2 - z.re ^ 2) = z.im
        have h2 : r ^ 2 - z.re ^ 2 = (-z.im) ^ 2 := by linarith [neg_sq z.im]
        rw [h2, Real.sqrt_sq (by linarith), neg_neg]
  have h := IsArc.of_Icc (by linarith : -r < r) hγ hinj
  rw [himg] at h
  convert h using 1
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- An arc over the lower half circle closes it up to a Jordan curve, whose inside contains the
open lower half disc and the open segment of the axis, and lies in the open disc. -/
theorem isJordanCurve_union_lowerHalfCircle {L : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hL : IsArc L (-(r : ℂ)) (r : ℂ))
    (hLsub : ∀ z ∈ L, z = -(r : ℂ) ∨ z = (r : ℂ) ∨ (0 < z.im ∧ ‖z‖ < r)) :
    IsJordanCurve (L ∪ lowerHalfCircle r) ∧ L ∩ lowerHalfCircle r = {-(r : ℂ), (r : ℂ)} ∧
      {z : ℂ | ‖z‖ < r ∧ z.im ≤ 0} ⊆ inside (L ∪ lowerHalfCircle r) ∧
      inside (L ∪ lowerHalfCircle r) ⊆ ball 0 r := by
  have hB := isArc_lowerHalfCircle hr
  have hn₁ : ‖(-(r : ℂ))‖ = r := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hn₂ : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hint : L ∩ lowerHalfCircle r = {-(r : ℂ), (r : ℂ)} := by
    ext z
    constructor
    · rintro ⟨hzL, hzB⟩
      rcases hLsub z hzL with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hzB.2 (not_le.2 h.1)
    · rintro (rfl | rfl)
      · exact ⟨hL.left_mem, hB.left_mem⟩
      · exact ⟨hL.right_mem, hB.right_mem⟩
  have hJ : IsJordanCurve (L ∪ lowerHalfCircle r) := hL.isJordanCurve_union hB.symm hint
  have hJsub : L ∪ lowerHalfCircle r ⊆ closedBall 0 r := by
    rintro z (hz | hz)
    · rcases hLsub z hz with rfl | rfl | h
      · exact mem_closedBall_zero_iff.2 hn₁.le
      · exact mem_closedBall_zero_iff.2 hn₂.le
      · exact mem_closedBall_zero_iff.2 h.2.le
    · exact mem_closedBall_zero_iff.2 hz.1.le
  have hin : inside (L ∪ lowerHalfCircle r) ⊆ ball 0 r := by
    have h := hJ.isOpen_inside.subset_interior_iff.2 (inside_subset_closedBall hJsub)
    rwa [interior_closedBall _ hr.ne'] at h
  refine ⟨hJ, hint, ?_, hin⟩
  have hconv : Convex ℝ {z : ℂ | ‖z‖ < r ∧ z.im ≤ 0} := by
    have h : {z : ℂ | ‖z‖ < r ∧ z.im ≤ 0} = ball 0 r ∩ {z : ℂ | z.im ≤ 0} := by
      ext z
      simp
    rw [h]
    exact (convex_ball 0 r).inter (convex_halfSpace_im_le 0)
  have hdisj : Disjoint {z : ℂ | ‖z‖ < r ∧ z.im ≤ 0} (L ∪ lowerHalfCircle r) := by
    rw [disjoint_left]
    rintro z ⟨hz1, hz2⟩ (hz | hz)
    · rcases hLsub z hz with rfl | rfl | h
      · exact hz1.ne hn₁
      · exact hz1.ne hn₂
      · exact absurd hz2 (not_le.2 h.1)
    · exact hz1.ne hz.1
  have h0 : (0 : ℂ) ∈ {z : ℂ | ‖z‖ < r ∧ z.im ≤ 0} := ⟨by simpa using hr, by simp⟩
  rcases mem_inside_or_mem_outside (fun h => hdisj.le_bot ⟨h0, h⟩) with h | h
  · exact subset_inside_of_isPreconnected hconv.isPreconnected hdisj h0 h
  · exfalso
    have hout := subset_outside_of_isPreconnected hconv.isPreconnected hdisj h0 h
    -- the lowest point of the circle is a limit of points of the inside
    have hq : (⟨0, -r⟩ : ℂ) ∈ frontier (inside (L ∪ lowerHalfCircle r)) := by
      rw [hJ.frontier_inside]
      refine Or.inr ⟨?_, by simp [hr.le]⟩
      apply (sq_eq_sq₀ (norm_nonneg _) hr.le).1
      rw [sq_norm_eq_re_sq_add_im_sq]
      simp
    have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    obtain ⟨w, hw, hwin⟩ := mem_closure_iff.1 (frontier_subset_closure hq) _ hopen
      (by simpa using hr : (⟨0, -r⟩ : ℂ) ∈ {z : ℂ | z.im < 0})
    rcases lt_trichotomy ‖w‖ r with h1 | h1 | h1
    · exact (disjoint_inside_outside _).le_bot ⟨hwin, hout ⟨h1, le_of_lt hw⟩⟩
    · exact hwin.1 (Or.inr ⟨h1, le_of_lt hw⟩)
    · exact (disjoint_inside_outside _).le_bot
        ⟨hwin, compl_closedBall_subset_outside hJsub (by simpa using h1)⟩

/-! ### Arcs between two compact sets -/

/-- Janiszewski's theorem in the form used below: if neither `K₁` nor `K₂` separates `a` from
`b` and `K₁ ∩ K₂` is connected, there is an arc from `a` to `b` off `K₁ ∪ K₂`; together with
pieces of the segments from `p` to `a` and from `b` to `q` it contains an arc from `p` to `q`. -/
theorem exists_isArc_subset_segment_union {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) (hconn : IsPreconnected (K₁ ∩ K₂)) {p a b q : ℂ} (hpa : p ≠ a)
    (hab : a ≠ b) (hbq : b ≠ q) (hpb : p ≠ b) (hpq : p ≠ q)
    (hb1 : b ∈ connectedComponentIn K₁ᶜ a) (hb2 : b ∈ connectedComponentIn K₂ᶜ a) :
    ∃ L₀ L : Set ℂ, IsArc L₀ a b ∧ L₀ ⊆ connectedComponentIn (K₁ ∪ K₂)ᶜ a ∧ IsArc L p q ∧
      L ⊆ segment ℝ p a ∪ L₀ ∪ segment ℝ b q := by
  have hb := mem_connectedComponentIn_union h₁ h₂ hconn hb1 hb2
  have ha : a ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩)
  obtain ⟨L₀, hL₀sub, hL₀⟩ := exists_isArc_subset_of_isOpen
    (isOpen_connectedComponentIn_compl (h₁.union h₂).isClosed a)
    isPreconnected_connectedComponentIn ha hb hab
  obtain ⟨M, hMsub, hM⟩ := (isArc_segment hpa).exists_subset_union hL₀ hpb
  obtain ⟨L, hLsub, hL⟩ := hM.exists_subset_union (isArc_segment hbq) hpq
  exact ⟨L₀, L, hL₀, hL₀sub, hL, hLsub.trans (union_subset_union_left _ hMsub)⟩

/-- A point of the box `|re| ≤ R + 1`, `|im| ≤ 1 / 2` has norm less than `R + 2`. -/
theorem norm_lt_of_abs_re_le_of_abs_im_le {R : ℝ} (hR : 0 < R) {z : ℂ} (hre : |z.re| ≤ R + 1)
    (him : |z.im| ≤ 1 / 2) : ‖z‖ < R + 2 := by
  have h1 : ‖z‖ ^ 2 < (R + 2) ^ 2 := by
    rw [sq_norm_eq_re_sq_add_im_sq]
    have h2 : z.re ^ 2 ≤ (R + 1) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hre).1]) (abs_le.1 hre).2
    have h3 : z.im ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 him).1]) (abs_le.1 him).2
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h1

/-- Over a compact subset `K` of the disc of radius `R` and the lower half disc of radius `r`,
the points `(-(R + 1), h)` and `(R + 1, h)` are joined in the complement. -/
theorem mem_connectedComponentIn_compl_union_lowerHalfDisc {K : Set ℂ} {R h : ℝ} (hR : 0 < R)
    (hKR : K ⊆ ball 0 R) (hh : 0 < h) (hh1 : h ≤ R + 1) (r : ℝ) :
    (⟨R + 1, h⟩ : ℂ) ∈ connectedComponentIn (K ∪ lowerHalfDisc r)ᶜ ⟨-(R + 1), h⟩ := by
  have hKn : ∀ z ∈ K, ‖z‖ < R := fun z hz => mem_ball_zero_iff.1 (hKR hz)
  have hKre : ∀ z ∈ K, |z.re| < R := fun z hz => (Complex.abs_re_le_norm z).trans_lt (hKn z hz)
  have hKim : ∀ z ∈ K, |z.im| < R := fun z hz => (Complex.abs_im_le_norm z).trans_lt (hKn z hz)
  apply mem_connectedComponentIn_of_segments (c := ⟨-(R + 1), R + 1⟩) (d := ⟨R + 1, R + 1⟩)
  · intro z hz
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    dsimp only at hre him
    rintro (hzK | hzD)
    · have := abs_lt.1 (hKre z hzK)
      nlinarith
    · have : 0 < z.im := by nlinarith
      exact absurd hzD.2 (not_le.2 this)
  · intro z hz
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    dsimp only at hre him
    rintro (hzK | hzD)
    · have := abs_lt.1 (hKim z hzK)
      nlinarith
    · have : 0 < z.im := by nlinarith
      exact absurd hzD.2 (not_le.2 this)
  · intro z hz
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    dsimp only at hre him
    rintro (hzK | hzD)
    · have := abs_lt.1 (hKre z hzK)
      nlinarith
    · have : 0 < z.im := by nlinarith
      exact absurd hzD.2 (not_le.2 this)

/-- If a set misses the box `|re| ≤ R + 1`, `|im| ≤ h`, the points `(-(R + 1), h)` and
`(R + 1, h)` are joined in its complement. -/
theorem mem_connectedComponentIn_compl_of_box {S : Set ℂ} {R h : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hbox : ∀ z ∈ S, |z.re| ≤ R + 1 → ¬ |z.im| ≤ h) :
    (⟨R + 1, h⟩ : ℂ) ∈ connectedComponentIn Sᶜ ⟨-(R + 1), h⟩ := by
  apply mem_connectedComponentIn_of_segments (c := ⟨-(R + 1), -h⟩) (d := ⟨R + 1, -h⟩)
  · intro z hz hzS
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    dsimp only at hre him
    exact hbox z hzS (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  · intro z hz hzS
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    dsimp only at hre him
    exact hbox z hzS (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  · intro z hz hzS
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    dsimp only at hre him
    exact hbox z hzS (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)

/-- **The arc above `K` and below `A`.**  The arc runs from `-r` to `r`, `r = R + 2`; its points
other than the ends lie in the open upper half disc of radius `r`, off `K` and off `A`.  Near the
ends it is made of pieces of the two segments of slope `± h` from the ends, the rest of it has
height at least `m`. -/
theorem exists_isArc_above {K A : Set ℂ} {R r : ℝ} (hR : 0 < R) (hr : r = R + 2)
    (hK : IsCompact K) (hA : IsClosed A) (hKA : Disjoint K A) (hKR : K ⊆ ball 0 R)
    (hA0 : ∀ z ∈ A, 0 < z.im) :
    ∃ (L : Set ℂ) (h m : ℝ), 0 < h ∧ 0 < m ∧ IsArc L (-(r : ℂ)) (r : ℂ) ∧
      (∀ z ∈ L, z = -(r : ℂ) ∨ z = (r : ℂ) ∨ (0 < z.im ∧ ‖z‖ < r ∧ z ∉ K ∧ z ∉ A)) ∧
      ∀ z ∈ L, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |z.re| = r - t ∧ z.im = t * h) ∨ m ≤ z.im := by
  have hr0 : 0 < r := by linarith
  -- a positive lower bound of the height of `A` in the disc
  obtain ⟨d₀, hd₀, hd₀A⟩ := ((isCompact_closedBall (0 : ℂ) r).inter_left hA).exists_forall_le'
    Complex.continuous_im.continuousOn (a := 0) (fun z hz => hA0 z hz.1)
  obtain ⟨h, hh0, hhd, hh1⟩ : ∃ h : ℝ, 0 < h ∧ h < d₀ ∧ h ≤ 1 / 2 :=
    ⟨min d₀ 1 / 2, by positivity, by linarith [min_le_left d₀ 1], by linarith [min_le_right d₀ 1]⟩
  have hKn : ∀ z ∈ K, ‖z‖ < R := fun z hz => mem_ball_zero_iff.1 (hKR hz)
  have hKre : ∀ z ∈ K, |z.re| < R := fun z hz => (Complex.abs_re_le_norm z).trans_lt (hKn z hz)
  have hK₁c : IsCompact (K ∪ lowerHalfDisc r) := hK.union (isCompact_lowerHalfDisc r)
  have hK₂c : IsCompact (A ∩ closedBall 0 r ∪ sphere 0 r) :=
    ((isCompact_closedBall 0 r).inter_left hA).union (isCompact_sphere 0 r)
  have hinter : (K ∪ lowerHalfDisc r) ∩ (A ∩ closedBall 0 r ∪ sphere 0 r) = lowerHalfCircle r := by
    ext z
    constructor
    · rintro ⟨hz1 | hz1, hz2 | hz2⟩
      · exact absurd hz2.1 fun h => hKA.le_bot ⟨hz1, h⟩
      · have h1 := hKn z hz1
        rw [mem_sphere_zero_iff_norm] at hz2
        linarith
      · exact absurd (hA0 z hz2.1) (not_lt.2 hz1.2)
      · exact ⟨mem_sphere_zero_iff_norm.1 hz2, hz1.2⟩
    · rintro ⟨hz1, hz2⟩
      exact ⟨Or.inr ⟨hz1.le, hz2⟩, Or.inr (mem_sphere_zero_iff_norm.2 hz1)⟩
  have hconn : IsPreconnected ((K ∪ lowerHalfDisc r) ∩ (A ∩ closedBall 0 r ∪ sphere 0 r)) :=
    hinter ▸ (isArc_lowerHalfCircle hr0).isPreconnected
  -- the two paths
  have hb1 := mem_connectedComponentIn_compl_union_lowerHalfDisc hR hKR hh0 (by linarith) r
  have hb2 : (⟨R + 1, h⟩ : ℂ) ∈
      connectedComponentIn (A ∩ closedBall 0 r ∪ sphere 0 r)ᶜ ⟨-(R + 1), h⟩ := by
    refine mem_connectedComponentIn_compl_of_box hR hh0.le ?_
    rintro z (hz | hz) hre him
    · linarith [hd₀A z hz, (abs_le.1 him).2]
    · have h1 := norm_lt_of_abs_re_le_of_abs_im_le hR hre (him.trans hh1)
      rw [mem_sphere_zero_iff_norm] at hz
      linarith
  obtain ⟨L₀, L, hL₀, hL₀sub, hL, hLsub⟩ := exists_isArc_subset_segment_union
    (p := -(r : ℂ)) (q := (r : ℂ)) hK₁c hK₂c hconn
    (by intro h; have := congrArg Complex.im h; simp at this; linarith)
    (by intro h; have := congrArg Complex.re h; simp at this; linarith)
    (by intro h; have := congrArg Complex.im h; simp at this; linarith)
    (by intro h; have := congrArg Complex.im h; simp at this; linarith)
    (by intro h; have := congrArg Complex.re h; simp at this; linarith) hb1 hb2
  -- the component of the first point lies in the open upper half disc
  have haW : (⟨-(R + 1), h⟩ : ℂ) ∈ connectedComponentIn
      ((K ∪ lowerHalfDisc r) ∪ (A ∩ closedBall 0 r ∪ sphere 0 r))ᶜ ⟨-(R + 1), h⟩ :=
    hL₀sub hL₀.left_mem
  have han : ‖(⟨-(R + 1), h⟩ : ℂ)‖ < r := by
    rw [hr]
    refine norm_lt_of_abs_re_le_of_abs_im_le hR ?_ ?_
    · show |(-(R + 1))| ≤ R + 1
      rw [abs_neg, abs_of_pos (by linarith : 0 < R + 1)]
    · show |h| ≤ 1 / 2
      rwa [abs_of_pos hh0]
  have hWsub := connectedComponentIn_subset
    ((K ∪ lowerHalfDisc r) ∪ (A ∩ closedBall 0 r ∪ sphere 0 r))ᶜ (⟨-(R + 1), h⟩ : ℂ)
  have hWball : ∀ w ∈ connectedComponentIn
      ((K ∪ lowerHalfDisc r) ∪ (A ∩ closedBall 0 r ∪ sphere 0 r))ᶜ (⟨-(R + 1), h⟩ : ℂ),
      ‖w‖ < r := by
    intro w hw
    by_contra hcon
    obtain ⟨x, hx, hxr⟩ := isPreconnected_connectedComponentIn.intermediate_value haW hw
      continuous_norm.continuousOn ⟨han.le, not_lt.1 hcon⟩
    exact hWsub hx (Or.inr (Or.inr (mem_sphere_zero_iff_norm.2 hxr)))
  have hW : ∀ w ∈ connectedComponentIn
      ((K ∪ lowerHalfDisc r) ∪ (A ∩ closedBall 0 r ∪ sphere 0 r))ᶜ (⟨-(R + 1), h⟩ : ℂ),
      0 < w.im ∧ ‖w‖ < r ∧ w ∉ K ∧ w ∉ A := by
    intro w hw
    have h1 := hWball w hw
    have h2 := hWsub hw
    refine ⟨?_, h1, fun h => h2 (Or.inl (Or.inl h)), fun h => h2 (Or.inr (Or.inl ⟨h, ?_⟩))⟩
    · by_contra hcon
      exact h2 (Or.inl (Or.inr ⟨h1.le, not_lt.1 hcon⟩))
    · exact mem_closedBall_zero_iff.2 h1.le
  -- the lowest height of the middle arc
  obtain ⟨m, hm0, hm⟩ := hL₀.isCompact.exists_forall_le' Complex.continuous_im.continuousOn
    (a := 0) (fun z hz => (hW z (hL₀sub hz)).1)
  -- the two end segments
  have hseg₁ : ∀ z ∈ segment ℝ (-(r : ℂ)) ⟨-(R + 1), h⟩,
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.re = -(r - t) ∧ z.im = t * h := by
    intro z hz
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      sub_zero, zero_add] at hre him
    exact ⟨t, ht0, ht1, by rw [hre, hr]; ring, him⟩
  have hseg₂ : ∀ z ∈ segment ℝ (⟨R + 1, h⟩ : ℂ) (r : ℂ),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.re = r - t ∧ z.im = t * h := by
    intro z hz
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
    exact ⟨1 - t, by linarith, by linarith, by rw [hre, hr]; ring, by rw [him]; ring⟩
  have hpt : ∀ (z : ℂ) (t : ℝ), 0 < t → t ≤ 1 → |z.re| = r - t → z.im = t * h →
      0 < z.im ∧ ‖z‖ < r ∧ z ∉ K ∧ z ∉ A := by
    intro z t ht ht1 hre him
    have h1 : t * t ≤ t := by nlinarith
    have h2 : 0 ≤ t * h := by positivity
    have h3 : t * h ≤ t / 2 := by nlinarith
    have hn : ‖z‖ < r := by
      apply lt_of_pow_lt_pow_left₀ 2 hr0.le
      rw [sq_norm_eq_re_sq_add_im_sq, ← sq_abs z.re, hre, him]
      nlinarith [mul_pos ht (by linarith : 0 < r - 2)]
    refine ⟨by rw [him]; positivity, hn, fun hzK => ?_, fun hzA => ?_⟩
    · have h5 := hKre z hzK
      linarith
    · have h5 := hd₀A z ⟨hzA, mem_closedBall_zero_iff.2 hn.le⟩
      nlinarith
  have habs : ∀ t : ℝ, t ≤ 1 → |r - t| = r - t := fun t ht => abs_of_pos (by linarith)
  refine ⟨L, h, m, hh0, hm0, hL, ?_, ?_⟩
  · intro z hz
    rcases hLsub hz with (hz | hz) | hz
    · obtain ⟨t, ht0, ht1, hre, him⟩ := hseg₁ z hz
      rcases eq_or_lt_of_le ht0 with rfl | ht
      · exact Or.inl (Complex.ext (by simp [hre]) (by simp [him]))
      · exact Or.inr (Or.inr (hpt z t ht ht1 (by rw [hre, abs_neg, habs t ht1]) him))
    · exact Or.inr (Or.inr (hW z (hL₀sub hz)))
    · obtain ⟨t, ht0, ht1, hre, him⟩ := hseg₂ z hz
      rcases eq_or_lt_of_le ht0 with rfl | ht
      · exact Or.inr (Or.inl (Complex.ext (by simp [hre]) (by simp [him])))
      · exact Or.inr (Or.inr (hpt z t ht ht1 (by rw [hre, habs t ht1]) him))
  · intro z hz
    rcases hLsub hz with (hz | hz) | hz
    · obtain ⟨t, ht0, ht1, hre, him⟩ := hseg₁ z hz
      exact Or.inl ⟨t, ht0, ht1, by rw [hre, abs_neg, habs t ht1], him⟩
    · exact Or.inr (hm z hz)
    · obtain ⟨t, ht0, ht1, hre, him⟩ := hseg₂ z hz
      exact Or.inl ⟨t, ht0, ht1, by rw [hre, habs t ht1], him⟩

/-! ### The push -/

/-- **The push across the axis, as a homeomorphism.**  There are a Jordan curve in the disc of
radius `R + 2`, with no point of `A` inside it, and a homeomorphism of the plane moving only
points inside the curve, which maps `K` into the open lower half plane and the open lower half
plane into itself. -/
theorem exists_homeomorph_push_across {K A : Set ℂ} {R : ℝ} (hR : 0 < R) (hK : IsCompact K)
    (hA : IsClosed A) (hKA : Disjoint K A) (hKR : K ⊆ ball 0 R) (hA0 : ∀ z ∈ A, 0 < z.im)
    (hKc : ∀ z ∈ K, ∃ C ⊆ K, IsPreconnected C ∧ z ∈ C ∧ ∃ w ∈ C, w.im = 0)
    (hAc : ∀ z ∈ A, ∀ ρ : ℝ, ∃ C ⊆ A, IsPreconnected C ∧ z ∈ C ∧ ∃ w ∈ C, ρ < ‖w‖) :
    ∃ (J : Set ℂ) (g : ℂ ≃ₜ ℂ), IsJordanCurve J ∧ inside J ⊆ ball 0 (R + 2) ∧
      Disjoint (inside J) A ∧ (∀ z, z ∉ inside J → g z = z) ∧ (∀ z ∈ K, (g z).im < 0) ∧
      ∀ z : ℂ, z.im < 0 → (g z).im < 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = R + 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith
  rw [← hr]
  have hn₁ : ‖(-(r : ℂ))‖ = r := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hn₂ : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hKn : ∀ z ∈ K, ‖z‖ < R := fun z hz => mem_ball_zero_iff.1 (hKR hz)
  have hKre : ∀ z ∈ K, |z.re| < R := fun z hz => (Complex.abs_re_le_norm z).trans_lt (hKn z hz)
  have hB := isArc_lowerHalfCircle hr0
  -- the first arc and its Jordan curve
  obtain ⟨L₁, h, m, hh0, hm0, hL₁, hL₁sub, hL₁str⟩ := exists_isArc_above hR hr hK hA hKA hKR hA0
  obtain ⟨hJ₁, hint₁, hlow₁, hin₁⟩ := isJordanCurve_union_lowerHalfCircle hr0 hL₁
    (fun z hz => by
      rcases hL₁sub z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.1, h.2.1⟩))
  have hKJ₁ : Disjoint K (L₁ ∪ lowerHalfCircle r) := by
    rw [disjoint_left]
    rintro z hzK (hz | hz)
    · rcases hL₁sub z hz with rfl | rfl | h
      · linarith [hKn _ hzK]
      · linarith [hKn _ hzK]
      · exact h.2.2.1 hzK
    · linarith [hKn _ hzK, hz.1]
  have hKin : K ⊆ inside (L₁ ∪ lowerHalfCircle r) := by
    intro z hz
    obtain ⟨C, hCK, hC, hzC, w, hwC, hw0⟩ := hKc z hz
    exact subset_inside_of_isPreconnected hC (hKJ₁.mono_left hCK) hwC
      (hlow₁ ⟨(hKn w (hCK hwC)).trans (by linarith), hw0.le⟩) hzC
  have hAJ₁ : Disjoint A (L₁ ∪ lowerHalfCircle r) := by
    rw [disjoint_left]
    rintro z hzA (hz | hz)
    · rcases hL₁sub z hz with rfl | rfl | h
      · simpa using hA0 _ hzA
      · simpa using hA0 _ hzA
      · exact h.2.2.2 hzA
    · exact absurd (hA0 z hzA) (not_lt.2 hz.2)
  have hAin : Disjoint (inside (L₁ ∪ lowerHalfCircle r)) A := by
    rw [disjoint_left]
    intro z hzin hzA
    obtain ⟨C, hCA, hC, hzC, w, hwC, hwr⟩ := hAc z hzA r
    have h1 := hin₁ (subset_inside_of_isPreconnected hC (hAJ₁.mono_left hCA) hzC hzin hwC)
    rw [mem_ball_zero_iff] at h1
    linarith
  -- the height of the second arc near its ends
  obtain ⟨h', hh'0, hh'h, hh'm, hh'1⟩ : ∃ h' : ℝ, 0 < h' ∧ h' < h ∧ h' < m ∧ h' ≤ 1 / 2 :=
    ⟨min (min h m) 1 / 2, by positivity,
      by linarith [min_le_left (min h m) 1, min_le_left h m],
      by linarith [min_le_left (min h m) 1, min_le_right h m],
      by linarith [min_le_right (min h m) 1]⟩
  -- under the end segments of slope `h'` there is no point of the curve
  have hend : ∀ (x y s : ℝ), 0 < s → s ≤ 1 → |x| = r - s → 0 ≤ y → y ≤ s * h' →
      (⟨x, y⟩ : ℂ) ∉ L₁ ∪ lowerHalfCircle r := by
    rintro x y s hs hs1 hx hy0 hy (hz | hz)
    · rcases hL₁str _ hz with ⟨t, ht0, ht1, hzre, hzim⟩ | hzm
      · dsimp only at hzre hzim
        have hts : t = s := by linarith
        subst hts
        nlinarith
      · dsimp only at hzm
        nlinarith
    · have h1 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = r ^ 2 := by rw [hz.1]
      rw [sq_norm_eq_re_sq_add_im_sq] at h1
      dsimp only at h1
      rw [← sq_abs x, hx] at h1
      have h2 : y ≤ s / 2 := by nlinarith
      nlinarith [mul_pos hs (by linarith : 0 < r - 2)]
  have hendin : ∀ (x s : ℝ), 0 < s → s ≤ 1 → |x| = r - s →
      (⟨x, s * h'⟩ : ℂ) ∈ inside (L₁ ∪ lowerHalfCircle r) := by
    intro x s hs hs1 hx
    have hseg : Disjoint (segment ℝ (⟨x, 0⟩ : ℂ) ⟨x, s * h'⟩) (L₁ ∪ lowerHalfCircle r) := by
      rw [disjoint_left]
      intro z hz hzJ
      obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
      dsimp only at hre him
      have h1 : 0 ≤ s * h' := by positivity
      refine hend x (t * (s * h')) s hs hs1 hx (by positivity) (by nlinarith) ?_
      have hz' : z = ⟨x, t * (s * h')⟩ := Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
      rwa [← hz']
    refine subset_inside_of_isPreconnected (convex_segment _ _).isPreconnected hseg
      (left_mem_segment ℝ _ _) (hlow₁ ⟨?_, le_rfl⟩) (right_mem_segment ℝ _ _)
    apply lt_of_pow_lt_pow_left₀ 2 hr0.le
    rw [sq_norm_eq_re_sq_add_im_sq]
    dsimp only
    rw [← sq_abs x, hx]
    nlinarith
  -- the second arc
  have hbox : ∀ z ∈ L₁ ∪ lowerHalfCircle r, |z.re| ≤ R + 1 → ¬ |z.im| ≤ h' := by
    rintro z (hz | hz) hre him
    · rcases hL₁str z hz with ⟨t, ht0, ht1, hzre, hzim⟩ | hzm
      · have ht : t = 1 := by linarith
        subst ht
        linarith [(abs_le.1 him).2]
      · linarith [(abs_le.1 him).2]
    · have h1 := norm_lt_of_abs_re_le_of_abs_im_le hR hre (him.trans hh'1)
      linarith [hz.1]
  have hinter : (K ∪ lowerHalfDisc r) ∩ (L₁ ∪ lowerHalfCircle r) = lowerHalfCircle r := by
    ext z
    constructor
    · rintro ⟨hz1 | hz1, hz2⟩
      · exact absurd hz2 fun h => hKJ₁.le_bot ⟨hz1, h⟩
      · rcases hz2 with hz2 | hz2
        · rcases hL₁sub z hz2 with rfl | rfl | h
          · exact hB.left_mem
          · exact hB.right_mem
          · exact absurd hz1.2 (not_le.2 h.1)
        · exact hz2
    · intro hz
      exact ⟨Or.inr (lowerHalfCircle_subset_lowerHalfDisc r hz), Or.inr hz⟩
  obtain ⟨L₀, L₂, hL₀, hL₀sub, hL₂, hL₂sub⟩ := exists_isArc_subset_segment_union
    (p := -(r : ℂ)) (q := (r : ℂ)) (hK.union (isCompact_lowerHalfDisc r)) hJ₁.isCompact
    (by rw [hinter]; exact hB.isPreconnected)
    (by intro h; have := congrArg Complex.im h; simp at this; linarith)
    (by intro h; have := congrArg Complex.re h; simp at this; linarith)
    (by intro h; have := congrArg Complex.im h; simp at this; linarith)
    (by intro h; have := congrArg Complex.im h; simp at this; linarith)
    (by intro h; have := congrArg Complex.re h; simp at this; linarith)
    (mem_connectedComponentIn_compl_union_lowerHalfDisc hR hKR hh'0 (by linarith) r)
    (mem_connectedComponentIn_compl_of_box hR hh'0.le hbox)
  have hWsub := connectedComponentIn_subset
    ((K ∪ lowerHalfDisc r) ∪ (L₁ ∪ lowerHalfCircle r))ᶜ (⟨-(R + 1), h'⟩ : ℂ)
  have ha'in : (⟨-(R + 1), h'⟩ : ℂ) ∈ inside (L₁ ∪ lowerHalfCircle r) := by
    have h1 := hendin (-(R + 1)) 1 one_pos le_rfl
      (by rw [abs_neg, abs_of_pos (by linarith : 0 < R + 1), hr]; ring)
    rwa [one_mul] at h1
  have hWin : connectedComponentIn ((K ∪ lowerHalfDisc r) ∪ (L₁ ∪ lowerHalfCircle r))ᶜ
      (⟨-(R + 1), h'⟩ : ℂ) ⊆ inside (L₁ ∪ lowerHalfCircle r) :=
    subset_inside_of_isPreconnected isPreconnected_connectedComponentIn
      (disjoint_left.2 fun z hz hzJ => hWsub hz (Or.inr hzJ)) (hL₀sub hL₀.left_mem) ha'in
  have hL₂pt : ∀ z ∈ L₂, z = -(r : ℂ) ∨ z = (r : ℂ) ∨
      (z ∈ inside (L₁ ∪ lowerHalfCircle r) ∧ 0 < z.im ∧ z ∉ K) := by
    have hpt : ∀ (z : ℂ) (t : ℝ), 0 < t → t ≤ 1 → |z.re| = r - t → z.im = t * h' →
        z ∈ inside (L₁ ∪ lowerHalfCircle r) ∧ 0 < z.im ∧ z ∉ K := by
      intro z t ht ht1 hre him
      refine ⟨?_, by rw [him]; positivity, fun hzK => ?_⟩
      · have h1 := hendin z.re t ht ht1 hre
        rwa [← him, Complex.eta] at h1
      · have h5 := hKre z hzK
        linarith
    have habs : ∀ t : ℝ, t ≤ 1 → |r - t| = r - t := fun t ht => abs_of_pos (by linarith)
    intro z hz
    rcases hL₂sub hz with (hz | hz) | hz
    · obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
        sub_zero, zero_add] at hre him
      rcases eq_or_lt_of_le ht0 with rfl | ht
      · exact Or.inl (Complex.ext (by simp [hre]) (by simp [him]))
      · refine Or.inr (Or.inr (hpt z t ht ht1 ?_ him))
        have h1 : z.re = -(r - t) := by rw [hre, hr]; ring
        rw [h1, abs_neg, habs t ht1]
    · have hzW := hL₀sub hz
      have h1 := hWin hzW
      have h2 := hWsub hzW
      refine Or.inr (Or.inr ⟨h1, ?_, fun h => h2 (Or.inl (Or.inl h))⟩)
      by_contra hcon
      exact h2 (Or.inl (Or.inr ⟨(mem_ball_zero_iff.1 (hin₁ h1)).le, not_lt.1 hcon⟩))
    · obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
      simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
      rcases eq_or_lt_of_le ht1 with rfl | ht
      · exact Or.inr (Or.inl (Complex.ext (by simp [hre]) (by simp [him])))
      · refine Or.inr (Or.inr (hpt z (1 - t) (by linarith) (by linarith) ?_ (by rw [him]; ring)))
        have h1 : z.re = r - (1 - t) := by rw [hre, hr]; ring
        rw [h1, habs (1 - t) (by linarith)]
  -- the two crosscuts
  have hcut : IsCut (L₁ ∪ lowerHalfCircle r) L₁ (lowerHalfCircle r) L₂ (-(r : ℂ)) (r : ℂ) := by
    refine ⟨hJ₁, hL₁, hB, rfl, hint₁, hL₂, fun z hz => ?_⟩
    rcases hL₂pt z hz with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h.1
  have hcut' : IsCut (L₁ ∪ lowerHalfCircle r) L₁ (lowerHalfCircle r)
      (segment ℝ (-(r : ℂ)) (r : ℂ)) (-(r : ℂ)) (r : ℂ) := by
    refine ⟨hJ₁, hL₁, hB, rfl, hint₁, isArc_segment hL₁.ne, fun z hz => ?_⟩
    obtain ⟨t, ht0, ht1, hre, him⟩ := exists_of_mem_segment hz
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      sub_zero, zero_add, mul_zero] at hre him
    rcases eq_or_lt_of_le ht0 with rfl | ht
    · exact Or.inr (Or.inl (Complex.ext (by simp [hre]) (by simp [him])))
    rcases eq_or_lt_of_le ht1 with rfl | ht'
    · exact Or.inr (Or.inr (Complex.ext (by simp [hre]) (by simp [him])))
    refine Or.inl (hlow₁ ⟨?_, him.le⟩)
    apply lt_of_pow_lt_pow_left₀ 2 hr0.le
    rw [sq_norm_eq_re_sq_add_im_sq, hre, him]
    nlinarith [mul_pos ht hr0, mul_pos (sub_pos.2 ht') hr0]
  obtain ⟨g, hgfix, hgL⟩ := hcut.exists_homeomorph_fix hcut'
  -- the image of the lower cell
  have hgB : g '' (lowerHalfCircle r ∪ L₂) =
      lowerHalfCircle r ∪ segment ℝ (-(r : ℂ)) (r : ℂ) := by
    rw [image_union, hgL]
    congr 1
    have h1 : ∀ z ∈ lowerHalfCircle r, g z = id z := fun z hz =>
      hgfix z fun hzin => (disjoint_inside _).le_bot ⟨hzin, Or.inr hz⟩
    rw [image_congr h1, image_id]
  have hgin : ∀ z ∈ inside (lowerHalfCircle r ∪ L₂), (g z).im < 0 := by
    intro z hz
    have h1 : g z ∈ inside (lowerHalfCircle r ∪ segment ℝ (-(r : ℂ)) (r : ℂ)) := by
      rw [← hgB, inside_image]
      exact mem_image_of_mem g hz
    by_contra hcon
    have hcon' : 0 ≤ (g z).im := not_lt.1 hcon
    refine (disjoint_inside_outside _).le_bot ⟨h1, ?_⟩
    refine mem_outside_of_forall_add_smul_notMem (v := Complex.I) Complex.I_ne_zero ?_
    rintro t ht (hw | hw)
    · have h2 := hw.2
      simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one] at h2
      have ht0 : t = 0 := by linarith
      have h3 : (g z).im = 0 := by linarith
      subst ht0
      rw [zero_smul, add_zero] at hw
      exact h1.1 (Or.inl hw)
    · obtain ⟨u, hu0, hu1, hre, him⟩ := exists_of_mem_segment hw
      simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one,
        Complex.neg_im, Complex.ofReal_im, neg_zero, sub_zero, zero_add, mul_zero] at him
      have ht0 : t = 0 := by linarith
      subst ht0
      rw [zero_smul, add_zero] at hw
      exact h1.1 (Or.inr hw)
  -- below the axis there is no point of the upper cell
  have hout : ∀ z : ℂ, z.im ≤ 0 → |z.re| < r → z ∈ outside (L₁ ∪ L₂) := by
    intro z hz hre
    refine mem_outside_of_forall_add_smul_notMem (v := -Complex.I) (by simp) ?_
    intro t ht hw
    have him : (z + t • -Complex.I).im = z.im - t := by simp; ring
    have hre' : (z + t • -Complex.I).re = z.re := by simp
    have key : ∀ w : ℂ, w = -(r : ℂ) ∨ w = (r : ℂ) ∨ 0 < w.im → w.re = z.re → w.im = z.im - t →
        False := by
      rintro w (rfl | rfl | h) h1 h2
      · simp at h1
        rw [← h1, abs_neg, abs_of_pos hr0] at hre
        exact lt_irrefl _ hre
      · simp at h1
        rw [← h1, abs_of_pos hr0] at hre
        exact lt_irrefl _ hre
      · linarith
    rcases hw with hw | hw
    · exact key _ ((hL₁sub _ hw).imp id (Or.imp id fun h => h.1)) hre' him
    · exact key _ ((hL₂pt _ hw).imp id (Or.imp id fun h => h.2.1)) hre' him
  have hlower : ∀ z ∈ inside (L₁ ∪ lowerHalfCircle r), z ∈ outside (L₁ ∪ L₂) → z ∉ L₂ →
      z ∈ inside (lowerHalfCircle r ∪ L₂) := by
    intro z hz hzout hzL
    rw [hcut.inside_eq] at hz
    rcases hz with (hz | hz) | hz
    · exact absurd hzout fun h => (disjoint_inside_outside _).le_bot ⟨hz, h⟩
    · exact hz
    · exact absurd hz.1 hzL
  refine ⟨L₁ ∪ lowerHalfCircle r, g, hJ₁, hin₁, hAin, hgfix, fun z hz => ?_, fun z hz => ?_⟩
  · refine hgin z (hlower z (hKin hz) ?_ fun hzL => ?_)
    · obtain ⟨C, hCK, hC, hzC, w, hwC, hw0⟩ := hKc z hz
      have hCd : Disjoint C (L₁ ∪ L₂) := by
        rw [disjoint_left]
        rintro x hxC (hx | hx)
        · exact hKJ₁.le_bot ⟨hCK hxC, Or.inl hx⟩
        · rcases hL₂pt x hx with rfl | rfl | h
          · linarith [hKn _ (hCK hxC)]
          · linarith [hKn _ (hCK hxC)]
          · exact h.2.2 (hCK hxC)
      exact subset_outside_of_isPreconnected hC hCd hwC
        (hout w hw0.le ((hKre w (hCK hwC)).trans (by linarith))) hzC
    · rcases hL₂pt z hzL with rfl | rfl | h
      · linarith [hKn _ hz]
      · linarith [hKn _ hz]
      · exact h.2.2 hz
  · by_cases hzin : z ∈ inside (L₁ ∪ lowerHalfCircle r)
    · refine hgin z (hlower z hzin (hout z hz.le ?_) fun hzL => ?_)
      · exact (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 (hin₁ hzin))
      · rcases hL₂pt z hzL with rfl | rfl | h
        · simp at hz
        · simp at hz
        · linarith [h.2.1]
    · rwa [hgfix z hzin]

/-! ### The vertical squeeze -/

/-- The piecewise linear function `y ↦ y` for `0 ≤ y`, `y ↦ c * y` for `y ≤ 0`. -/
noncomputable def squeezeFun (c y : ℝ) : ℝ := max y 0 + c * min y 0

/-- The piecewise linear function is the identity on `0 ≤ y`. -/
theorem squeezeFun_of_nonneg (c : ℝ) {y : ℝ} (hy : 0 ≤ y) : squeezeFun c y = y := by
  simp [squeezeFun, max_eq_left hy, min_eq_right hy]

/-- The piecewise linear function multiplies by `c` on `y ≤ 0`. -/
theorem squeezeFun_of_nonpos (c : ℝ) {y : ℝ} (hy : y ≤ 0) : squeezeFun c y = c * y := by
  simp [squeezeFun, max_eq_right hy, min_eq_left hy]

/-- For `0 < c` the piecewise linear function of `c⁻¹` undoes that of `c`. -/
theorem squeezeFun_inv {c : ℝ} (hc : 0 < c) (y : ℝ) : squeezeFun c⁻¹ (squeezeFun c y) = y := by
  rcases le_total 0 y with hy | hy
  · rw [squeezeFun_of_nonneg c hy, squeezeFun_of_nonneg _ hy]
  · rw [squeezeFun_of_nonpos c hy,
      squeezeFun_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hc.le hy), inv_mul_cancel_left₀ hc.ne']

/-- The piecewise linear function is continuous. -/
theorem continuous_squeezeFun (c : ℝ) : Continuous (squeezeFun c) := by
  unfold squeezeFun
  fun_prop

/-- The vertical squeeze of the lower half plane by the factor `c`: the identity on the closed
upper half plane, the multiplication of the height by `c` below the axis. -/
noncomputable def squeeze (c : ℝ) (hc : 0 < c) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, squeezeFun c z.im⟩
  invFun z := ⟨z.re, squeezeFun c⁻¹ z.im⟩
  left_inv z := Complex.ext rfl (squeezeFun_inv hc z.im)
  right_inv z := Complex.ext rfl (by
    have h := squeezeFun_inv (inv_pos.2 hc) z.im
    rwa [inv_inv] at h)
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk ((continuous_squeezeFun c).comp Complex.continuous_im))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk ((continuous_squeezeFun c⁻¹).comp Complex.continuous_im))

/-- The vertical squeeze keeps the real part of a point and applies the piecewise linear function of
`c` to its imaginary part. -/
theorem squeeze_apply {c : ℝ} (hc : 0 < c) (z : ℂ) :
    squeeze c hc z = ⟨z.re, squeezeFun c z.im⟩ := rfl

/-! ### The push as an isotopy -/

/-- **Pushing a compact set across a line, away from a closed set.**  Let `K` be a compact subset
of the closed upper half plane, every point of which is joined inside `K` to the real axis, and
`A` a closed subset of the open upper half plane, disjoint from `K`, every point of which is
joined inside `A` to points of arbitrarily large norm.  If `K` lies in the disc of radius `R`,
there is an isotopy of the plane from the identity, which moves no point of norm at least
`R + 2`, no point of height at most `-δ` and no point of `A`, and which ends at a homeomorphism
mapping `K` into the open lower half plane and the open lower half plane into itself. -/
theorem exists_isotopy_push_across {K A : Set ℂ} {R δ : ℝ} (hK : IsCompact K) (hA : IsClosed A)
    (hKA : Disjoint K A) (hKR : K ⊆ ball 0 R) (hK0 : ∀ z ∈ K, 0 ≤ z.im)
    (hA0 : ∀ z ∈ A, 0 < z.im)
    (hKc : ∀ z ∈ K, ∃ C ⊆ K, IsPreconnected C ∧ z ∈ C ∧ ∃ w ∈ C, w.im = 0)
    (hAc : ∀ z ∈ A, ∀ ρ : ℝ, ∃ C ⊆ A, IsPreconnected C ∧ z ∈ C ∧ ∃ w ∈ C, ρ < ‖w‖)
    (hδ : 0 < δ) :
    ∃ Ψ : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => Ψ p.1 p.2) ∧
      Ψ 0 = Homeomorph.refl ℂ ∧
      (∀ t z, (R + 2 ≤ ‖z‖ ∨ z.im ≤ -δ ∨ z ∈ A) → Ψ t z = z) ∧
      (∀ z ∈ K, (Ψ 1 z).im < 0) ∧ ∀ z : ℂ, z.im < 0 → (Ψ 1 z).im < 0 := by
  rcases le_or_gt R 0 with hR | hR
  · have hKe : K = ∅ := by
      rw [← subset_empty_iff]
      exact hKR.trans (by rw [ball_eq_empty.2 hR])
    subst hKe
    exact ⟨fun _ => Homeomorph.refl ℂ, continuous_snd, rfl, fun _ _ _ => rfl,
      fun z hz => absurd hz (notMem_empty z), fun z hz => hz⟩
  obtain ⟨J, g, hJ, hJball, hJA, hgfix, hgK, hglow⟩ :=
    exists_homeomorph_push_across hR hK hA hKA hKR hA0 hKc hAc
  obtain ⟨Φ, hΦc, hΦ0, hΦ1, hΦfix⟩ := exists_isotopy_of_forall_notMem_inside hJ g hgfix
  -- the factor of the squeeze
  obtain ⟨c, hc0, hc1, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * (R + 2) < δ := by
    refine ⟨min 1 (δ / (2 * (R + 2))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min 1 (δ / (2 * (R + 2))) * (R + 2) ≤ δ / (2 * (R + 2)) * (R + 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    have h2 : δ / (2 * (R + 2)) * (R + 2) = δ / 2 := by
      field_simp
    linarith
  have hup : ∀ z : ℂ, 0 ≤ z.im → (squeeze c hc0).symm z = z := fun z hz =>
    Complex.ext rfl (squeezeFun_of_nonneg _ hz)
  have hdown : ∀ z : ℂ, z.im ≤ 0 → ((squeeze c hc0).symm z).im = c⁻¹ * z.im := fun z hz =>
    squeezeFun_of_nonpos _ hz
  have hdown' : ∀ z : ℂ, z.im < 0 → (squeeze c hc0 z).im < 0 := fun z hz => by
    rw [squeeze_apply]
    show squeezeFun c z.im < 0
    rw [squeezeFun_of_nonpos _ hz.le]
    exact mul_neg_of_pos_of_neg hc0 hz
  have hc1' : 1 ≤ c⁻¹ := (one_le_inv₀ hc0).2 hc1
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ ‖(squeeze c hc0).symm z‖ := by
    intro z
    rcases le_total 0 z.im with hz | hz
    · rw [hup z hz]
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sq_norm_eq_re_sq_add_im_sq, sq_norm_eq_re_sq_add_im_sq, hdown z hz]
      have h1 : ((squeeze c hc0).symm z).re = z.re := rfl
      rw [h1]
      have h2 : z.im ^ 2 ≤ (c⁻¹ * z.im) ^ 2 := by
        rw [mul_pow]
        have h3 : 1 ≤ c⁻¹ ^ 2 := one_le_pow₀ hc1'
        nlinarith [sq_nonneg z.im]
      linarith
  have hnotin : ∀ z : ℂ, (R + 2 ≤ ‖z‖ ∨ z.im ≤ -δ ∨ z ∈ A) →
      (squeeze c hc0).symm z ∉ inside J := by
    rintro z (hz | hz | hz) hin
    · have h1 := mem_ball_zero_iff.1 (hJball hin)
      linarith [hnorm z]
    · have h1 := mem_ball_zero_iff.1 (hJball hin)
      have h2 := hdown z (by linarith)
      have h3 := Complex.abs_im_le_norm ((squeeze c hc0).symm z)
      rw [h2, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hc0).le (by linarith))]
        at h3
      have h4 : c⁻¹ * δ ≤ -(c⁻¹ * z.im) := by nlinarith [inv_pos.2 hc0]
      have h5 : R + 2 < c⁻¹ * δ := by
        rw [inv_mul_eq_div, lt_div_iff₀ hc0]
        linarith
      linarith
    · rw [hup z (hA0 z hz).le] at hin
      exact hJA.le_bot ⟨hin, hz⟩
  refine ⟨fun t => ((squeeze c hc0).symm.trans (Φ t)).trans (squeeze c hc0), ?_, ?_, ?_, ?_, ?_⟩
  · exact (squeeze c hc0).continuous.comp
      (hΦc.comp (continuous_fst.prodMk ((squeeze c hc0).symm.continuous.comp continuous_snd)))
  · ext z
    simp [hΦ0]
  · intro t z hz
    show squeeze c hc0 (Φ t ((squeeze c hc0).symm z)) = z
    rw [hΦfix t _ (hnotin z hz), Homeomorph.apply_symm_apply]
  · intro z hz
    show (squeeze c hc0 (Φ 1 ((squeeze c hc0).symm z))).im < 0
    rw [hΦ1, hup z (hK0 z hz)]
    exact hdown' _ (hgK z hz)
  · intro z hz
    show (squeeze c hc0 (Φ 1 ((squeeze c hc0).symm z))).im < 0
    rw [hΦ1]
    refine hdown' _ (hglow _ ?_)
    rw [hdown z hz.le]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hc0) hz

end Jordan
