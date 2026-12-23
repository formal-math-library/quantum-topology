/-
Links that differ by a half turn of a ball, as turned pairs.
-/
import Canon.Lemmas.Khovanov.Mutation.CylinderPush
import Canon.Lemmas.Khovanov.Mutation.Directions
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Knot.Isotopy

/-!
# From a turned ball to a turned cylinder

Two links that agree outside a smooth ball of `ℝ³` and differ inside by a half turn, the first
meeting the sphere along four radial segments, are isotopic, the second after a choice of
directions, to the two links of a turned pair: the ball is carried to the unit ball by a
diffeotopy, and the links are then pushed out of the cylinder above and below it.

## Main results

* `Knot.Link.KeepsDirections`: the second link is directed like the first outside the ball and,
  up to one common sign, like the turned first inside; then no change of directions is needed.
* `Knot.Link.exists_turnedPair_of_unitBall`: the case of the unit ball.
* `Knot.Link.exists_turnedPair_of_ball`: a smooth ball.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real

noncomputable section

namespace Knot

namespace Link

/-- A half turn keeps the norm. -/
theorem norm_axisTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ‖axisTurn a x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  fin_cases a <;> simp [axisTurn_apply]

/-- The wall points lie in the plane of height zero. -/
@[simp] theorem wallPoint_apply_two (k : ZMod 4) : wallPoint k 2 = 0 := by simp [wallPoint]

/-- A non-negative multiple of a wall point has that multiple as norm. -/
theorem norm_smul_wallPoint {r : ℝ} (hr : 0 ≤ r) (k : ZMod 4) : ‖r • wallPoint k‖ = r := by
  rw [← pow_left_inj₀ (norm_nonneg _) hr two_ne_zero, norm_sq_eq_horizSq_add, ← norm_vertProj_sq,
    norm_vertProj_smul_wallPoint hr]
  simp

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}

/-- The second link has the directions of the first outside the ball `ψ` and, up to one common
sign, those of the turned first inside it. -/
def KeepsDirections (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (a : Fin 3)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n') : Prop :=
  (∀ i s j u, L' j u = L i s → L i s ∉ ψ '' closedBall 0 1 →
    ∃ c : ℝ, 0 < c ∧ deriv (L' j) u = c • deriv (L i) s) ∧
  ∃ b : Bool, ∀ i s j u x, ‖x‖ < 1 → L i s = ψ x → L' j u = ψ (axisTurn a x) →
    ∃ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ), 0 < c ∧ deriv (L i) s = fderiv ℝ ψ x v ∧
      deriv (L' j) u = (if b then -c else c) • fderiv ℝ ψ (axisTurn a x) (axisTurn a v)

/-- The velocity of a component run through `flip e`. -/
theorem deriv_reorient (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : Fin n → Bool) (i : Fin n) (t : ℝ) :
    deriv (K.reorient e i) t = (if e i then (-1 : ℝ) else 1) • deriv (K i) (flip (e i) t) := by
  cases h : e i <;> simp [reorient, flip, h, deriv_comp_neg]

/-- The move is differentiable at the points of a link outside the closed ball, and near the
points inside the open ball it is the identity. -/
theorem IsClearing.differentiableAt_clearPush {ε : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (h : IsClearing L ε w) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier) (hx1 : 1 < ‖x‖) :
    DifferentiableAt ℝ (clearPush ε w) x := by
  have hs : ContDiff ℝ ∞ (highShear ε w) :=
    contDiff_id.add (((contDiff_shearWeight ε).comp (contDiff_euclidean.1 contDiff_id 2)).smul
      contDiff_const)
  have h1 : 1 < ‖highShear ε w x‖ := by
    rcases h.shear_cases hx with ⟨he, -, -⟩ | ⟨-, hgt⟩
    · rwa [he]
    · linarith [h.pos]
  have h2 : ContDiffAt ℝ ∞ (fun y => push 1 (highShear ε w y)) x :=
    ContDiffAt.comp x (f := fun y => ((1 : ℝ), highShear ε w y))
      (g := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => push q.1 q.2)
      (contDiffAt_push (p := ((1 : ℝ), highShear ε w x)) (h.horizSq_shear_ne hx h1.le) zero_le_one)
      (contDiffAt_const.prodMk hs.contDiffAt)
  refine (h2.congr_of_eventuallyEq ?_).differentiableAt (by simp)
  filter_upwards [hs.continuous.norm.continuousAt.eventually_const_lt h1] with y hy
  simp [clearPush, not_le.2 hy]

/-- The clearing push is the identity near every point of the open unit ball. -/
theorem IsClearing.clearPush_eventuallyEq {ε : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (h : IsClearing L ε w) {x : EuclideanSpace ℝ (Fin 3)} (hx1 : ‖x‖ < 1) :
    clearPush ε w =ᶠ[𝓝 x] id := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx1] with y hy
  rw [clearPush, h.shear_eq_self ((abs_apply_two_le_norm y).trans hy.le), if_pos hy.le]
  rfl

/-- The velocities of a link moved by a map differentiable at its point. -/
theorem deriv_of_comp_eq {K K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : ∀ i t, K₁ i t = G (K i t))
    {i : Fin n} {t : ℝ} (hG : DifferentiableAt ℝ G (K i t)) :
    deriv (K₁ i) t = fderiv ℝ G (K i t) (deriv (K i) t) := by
  rw [show K₁.toFun i = fun s => G (K i s) from funext (h i)]
  exact (HasFDerivAt.comp_hasDerivAt (f := fun s => K i s) t hG.hasFDerivAt
    ((K.contDiff i).differentiable (by simp) t).hasDerivAt).deriv

/-- If a signed positive multiple of a non-zero vector is a positive multiple of it, the sign is
plus. -/
theorem eq_false_of_deriv_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) {σ : Bool} {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (h : ((if σ then (-1 : ℝ) else 1) * c) • v = c' • v) :
    σ = false := by
  cases σ
  · rfl
  · have := smul_left_injective ℝ hv h
    simp at this
    linarith

/-- If the second link keeps the directions then its pushed copy needs no change of them. -/
theorem eq_false_of_keepsDirections {a : Fin 3} {ε : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'} (hε : 0 < ε)
    (hshell : ∀ x, |‖x‖ - 1| ≤ ε → (x ∈ L.carrier ↔ ∃ k, x = ‖x‖ • wallPoint k))
    (hin : ∀ x, ‖x‖ < 1 → (x ∈ L'.carrier ↔ axisTurn a x ∈ L.carrier))
    (hout : ∀ x, 1 ≤ ‖x‖ → (x ∈ L'.carrier ↔ x ∈ L.carrier))
    (hw : IsClearing L (ε / 2) w)
    (hM : ∀ i t, M i t = clearPush (ε / 2) w (L i t))
    (hM' : ∀ i t, M' i t = clearPush (ε / 2) w (L' i t)) (hε1 : ε < 1) (e : Fin n' → Bool)
    (P : TurnedPair M (M'.reorient e)) (hPa : P.axis = a) (hdir : KeepsDirections id a L L')
    (j : Fin n') : e j = false := by
  obtain ⟨hO, b, hI⟩ := hdir
  -- a component with a point outside the ball
  have houter : ∀ j u, 1 < ‖L' j u‖ → e j = false := by
    intro j u hu
    obtain ⟨i, s, his⟩ := mem_carrier.1 ((hout _ hu.le).1 (apply_mem_carrier L' j u))
    obtain ⟨c, hc, hd⟩ := hO i s j u his.symm fun ⟨y, hy, hy'⟩ => by
      simp only [id] at hy'
      rw [hy', mem_closedBall_zero_iff, his] at hy
      linarith
    have hr : 1 < ‖Diagram.vertProj (M i s)‖ := by
      rw [hM]
      rcases hw.clearPush_cases (apply_mem_carrier L i s) with ⟨hle, he⟩ | ⟨-, hgt⟩
      · rw [← his] at hu
        obtain ⟨k, hk⟩ := (hshell _ (abs_le.2 ⟨by linarith, by linarith⟩)).1
          (apply_mem_carrier L i s)
        rw [he, hk, norm_vertProj_smul_wallPoint (norm_nonneg _)]
        exact hu
      · linarith
    have he : M'.reorient e j (flip (e j) u) = M i s := by
      rw [reorient_apply, flip_flip, hM', hM, his]
    obtain ⟨c', hc', hd'⟩ := P.deriv_outside i s j _ hr he
    have hG := hw.differentiableAt_clearPush (apply_mem_carrier L i s) (his ▸ hu)
    rw [deriv_reorient, flip_flip, deriv_of_comp_eq hM' (his ▸ hG), hd, ← his, map_smul,
      ← deriv_of_comp_eq hM hG, smul_smul] at hd'
    exact eq_false_of_deriv_eq (M.deriv_ne_zero i s) hc hc' hd'
  -- a component with a point inside the ball
  have hinner : ∀ j u, ‖L' j u‖ < 1 →
      (if e j then (-1 : ℝ) else 1) * (if b then (-1 : ℝ) else 1) =
        if P.insideReversed then -1 else 1 := by
    intro j u hu
    obtain ⟨i, s, his⟩ := mem_carrier.1 ((hin _ hu).1 (apply_mem_carrier L' j u))
    have hx : L' j u = axisTurn a (L i s) := by rw [his, axisTurn_axisTurn]
    have hn : ‖L i s‖ < 1 := by rw [his, norm_axisTurn]; exact hu
    obtain ⟨v, c, hc, hv, hd⟩ := hI i s j u _ hn rfl hx
    simp only [fderiv_id, ContinuousLinearMap.id_apply] at hv hd
    have hG := hw.clearPush_eventuallyEq hn
    have hG' := hw.clearPush_eventuallyEq (x := L' j u) hu
    have hMi : M i s = L i s := (hM i s).trans hG.eq_of_nhds
    have hr : ‖Diagram.vertProj (M i s)‖ < 1 := by
      rw [hMi]
      have := norm_sq_eq_horizSq_add (L i s)
      rw [← norm_vertProj_sq] at this
      nlinarith [norm_nonneg (L i s), sq_nonneg (L i s 2)]
    have he : M'.reorient e j (flip (e j) u) = axisTurn P.axis (M i s) := by
      rw [reorient_apply, flip_flip, hM', hG'.eq_of_nhds, hPa, hMi]
      exact hx
    obtain ⟨c', hc', hd'⟩ := P.deriv_inside i s j _ hr he
    rw [deriv_reorient, flip_flip, deriv_of_comp_eq hM'
        (hG'.differentiableAt_iff.2 differentiableAt_id), hG'.fderiv_eq, deriv_of_comp_eq hM
        (hG.differentiableAt_iff.2 differentiableAt_id), hG.fderiv_eq, fderiv_id] at hd'
    simp only [fderiv_id, ContinuousLinearMap.id_apply, hPa, hd, hv, smul_smul] at hd'
    have hne : axisTurn a v ≠ 0 := by
      simpa [← hv] using L.deriv_ne_zero i s
    have := smul_left_injective ℝ hne hd'
    cases h1 : e j <;> cases b <;> cases h2 : P.insideReversed <;>
      simp [h1, h2] at this ⊢ <;> linarith
  -- the segments
  have hseg : ∀ k, ∀ t ∈ Icc (1 - ε / 2) (1 + ε / 2), 0 ≤ t → t • wallPoint k ∈ L'.carrier := by
    intro k t ht ht0
    have hn := norm_smul_wallPoint ht0 k
    have hmem : ∀ k, t • wallPoint k ∈ L.carrier := fun k => (hshell _ (by
      rw [norm_smul_wallPoint ht0 k, abs_le]; constructor <;> linarith [ht.1, ht.2])).2
      ⟨k, by rw [norm_smul_wallPoint ht0 k]⟩
    rcases lt_or_ge t 1 with h | h
    · rw [hin _ (by rw [hn]; exact h), axisTurn_smul_wallPoint]
      exact hmem _
    · exact (hout _ (by rw [hn]; exact h)).2 (hmem k)
  have hsegj : ∀ k, ∃ j, ∀ t ∈ Icc (1 - ε / 2) (1 + ε / 2), t • wallPoint k ∈ range (L' j) := by
    intro k
    obtain ⟨j, hj⟩ := L'.exists_subset_range_of_subset_carrier
      (isPreconnected_Icc.image (fun t : ℝ => t • wallPoint k) (by fun_prop))
      ⟨_, 1 - ε / 2, left_mem_Icc.2 (by linarith), rfl⟩
      (image_subset_iff.2 fun t ht => hseg k t ht (by linarith [ht.1]))
    exact ⟨j, fun t ht => hj ⟨t, ht, rfl⟩⟩
  have hcross : ∀ j k, (∀ t ∈ Icc (1 - ε / 2) (1 + ε / 2), t • wallPoint k ∈ range (L' j)) →
      e j = false := by
    intro j k hj
    obtain ⟨u, hu⟩ := hj (1 + ε / 2) (right_mem_Icc.2 (by linarith))
    exact houter j u (by rw [hu, norm_smul_wallPoint (by linarith)]; linarith)
  have hb : (if b then (-1 : ℝ) else 1) = if P.insideReversed then -1 else 1 := by
    obtain ⟨j₀, hj₀⟩ := hsegj 0
    obtain ⟨u, hu⟩ := hj₀ (1 - ε / 2) (left_mem_Icc.2 (by linarith))
    simpa [hcross j₀ 0 hj₀] using
      hinner j₀ u (by rw [hu, norm_smul_wallPoint (by linarith)]; linarith)
  rcases lt_trichotomy ‖L' j 0‖ 1 with h | h | h
  · have h1 := hinner j 0 h
    rw [← hb] at h1
    cases hej : e j
    · rfl
    · cases b <;> simp [hej] at h1 <;> linarith
  · obtain ⟨k, hk⟩ := (hshell _ (by rw [h]; simpa using hε.le)).1
      ((hout _ h.ge).1 (apply_mem_carrier L' j 0))
    obtain ⟨j', hj'⟩ := hsegj k
    obtain ⟨u, hu⟩ := hj' 1 ⟨by linarith, by linarith⟩
    have he : j = j' := (L'.injective (s := 0) (t := u) (by rw [hu, hk, h])).1
    exact he ▸ hcross j' k hj'
  · exact houter j 0 h

/-- **The unit ball.**  Links that differ by a half turn of the unit ball, the first radial near
the sphere, are isotopic to the links of a turned pair, the second after a choice of
directions. -/
theorem exists_turnedPair_of_unitBall {a : Fin 3} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hshell : ∀ x, |‖x‖ - 1| ≤ ε → (x ∈ L.carrier ↔ ∃ k, x = ‖x‖ • wallPoint k))
    (hin : ∀ x, ‖x‖ < 1 → (x ∈ L'.carrier ↔ axisTurn a x ∈ L.carrier))
    (hout : ∀ x, 1 ≤ ‖x‖ → (x ∈ L'.carrier ↔ x ∈ L.carrier)) :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (e : Fin n' → Bool),
      L.IsotopicB M ∧ L'.IsotopicB M' ∧ Nonempty (TurnedPair M (M'.reorient e)) ∧
        (KeepsDirections id a L L' → ∀ j, e j = false) := by
  have hplane : ∀ x ∈ L.carrier, |‖x‖ - 1| ≤ ε → x 2 = 0 := fun x hx h => by
    obtain ⟨k, hk⟩ := (hshell x h).1 hx
    rw [hk]; simp
  obtain ⟨w, hw⟩ := exists_clearing L (half_pos hε) fun x hx h1 h2 =>
    hplane x hx (abs_le.2 ⟨by linarith, by linarith⟩)
  have hw' : IsClearing L' (ε / 2) w := by
    refine ⟨hw.pos, hw.apply_two, hw.norm_lt, fun x hx h1 h2 => hw.planar x ((hout x h1).1 hx)
      h1 h2, fun x hx h => hw.avoid x ((hout x ?_).1 hx) h⟩
    linarith [abs_apply_two_le_norm x]
  obtain ⟨M, hLM, hM⟩ := hw.exists_isotopicB_clearPush
  obtain ⟨M', hLM', hM'⟩ := hw'.exists_isotopicB_clearPush
  have hcar : ∀ {m : ℕ} (K K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) m), (∀ i t, K₁ i t = clearPush (ε / 2) w (K i t)) →
      ∀ x, x ∈ K₁.carrier ↔ ∃ y ∈ K.carrier, clearPush (ε / 2) w y = x := by
    intro m K K₁ h x
    simp only [mem_carrier, h]
    exact ⟨fun ⟨i, t, e⟩ => ⟨_, ⟨i, t, rfl⟩, e⟩, fun ⟨_, ⟨i, t, rfl⟩, e⟩ => ⟨i, t, e⟩⟩
  -- inside the cylinder the moved links are the links in the open ball
  have hinside : ∀ {m : ℕ} (K K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) m), IsClearing K (ε / 2) w →
      (∀ i t, K₁ i t = clearPush (ε / 2) w (K i t)) →
      (∀ x ∈ K.carrier, 1 ≤ ‖x‖ → x ∈ L.carrier) →
      ∀ x, ‖Diagram.vertProj x‖ < 1 → (x ∈ K₁.carrier ↔ ‖x‖ < 1 ∧ x ∈ K.carrier) := by
    intro m K K₁ hK h hKL x hx
    rw [hcar K K₁ h]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hK.clearPush_cases hy with ⟨hle, he⟩ | ⟨-, hgt⟩
      · rw [he] at hx ⊢
        refine ⟨?_, hy⟩
        by_contra! hge
        obtain ⟨k, hk⟩ := (hshell y (abs_le.2 ⟨by linarith, by linarith⟩)).1 (hKL y hy hge)
        rw [hk, norm_vertProj_smul_wallPoint (norm_nonneg y)] at hx
        linarith
      · linarith
    · rintro ⟨hlt, hy⟩
      refine ⟨x, hy, ?_⟩
      rcases hK.clearPush_cases hy with ⟨-, he⟩ | ⟨hgt, -⟩
      exacts [he, by linarith]
  have hM0 := hinside L M hw hM fun x hx _ => hx
  have hM0' := hinside L' M' hw' hM' fun x hx h => (hout x h).1 hx
  -- on the wall and outside both come from the common part outside the open ball
  have houtside : ∀ {m : ℕ} (K K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) m), IsClearing K (ε / 2) w →
      (∀ i t, K₁ i t = clearPush (ε / 2) w (K i t)) →
      (∀ x, 1 ≤ ‖x‖ → (x ∈ K.carrier ↔ x ∈ L.carrier)) →
      ∀ x, 1 ≤ ‖Diagram.vertProj x‖ →
        (x ∈ K₁.carrier ↔ ∃ y ∈ L.carrier, 1 ≤ ‖y‖ ∧ clearPush (ε / 2) w y = x) := by
    intro m K K₁ hK h hKL x hx
    rw [hcar K K₁ h]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy1 : 1 ≤ ‖y‖ := by
        by_contra! hlt
        rcases hK.clearPush_cases hy with ⟨-, he⟩ | ⟨hgt, -⟩
        · rw [he, ← abs_norm] at hx
          have := norm_sq_eq_horizSq_add y
          rw [← norm_vertProj_sq] at this
          rw [abs_norm] at hx
          nlinarith [norm_nonneg y]
        · linarith
      exact ⟨y, (hKL y hy1).1 hy, hy1, rfl⟩
    · rintro ⟨y, hy, hy1, rfl⟩
      exact ⟨y, (hKL y hy1).2 hy, rfl⟩
  have hwall : ∀ x, |‖Diagram.vertProj x‖ - 1| ≤ ε / 2 →
      (x ∈ M.carrier ↔ ∃ k, x = ‖Diagram.vertProj x‖ • wallPoint k) := by
    intro x hx
    rw [abs_le] at hx
    rw [hcar L M hM]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hw.clearPush_cases hy with ⟨hle, he⟩ | ⟨-, hgt⟩
      · rw [he] at hx ⊢
        have h1 : ‖Diagram.vertProj y‖ ≤ ‖y‖ := by
          have := norm_sq_eq_horizSq_add y
          rw [← norm_vertProj_sq] at this
          nlinarith [norm_nonneg y, sq_nonneg (y 2)]
        obtain ⟨k, hk⟩ := (hshell y (abs_le.2 ⟨by linarith, by linarith⟩)).1 hy
        exact ⟨k, by conv_rhs => rw [hk, norm_vertProj_smul_wallPoint (norm_nonneg y), ← hk]⟩
      · linarith
    · rintro ⟨k, hk⟩
      have hn : ‖x‖ = ‖Diagram.vertProj x‖ := by
        conv_lhs => rw [hk, norm_smul_wallPoint (norm_nonneg _)]
      have hy : x ∈ L.carrier :=
        (hshell x (abs_le.2 ⟨by linarith, by linarith⟩)).2 ⟨k, by rw [hn]; exact hk⟩
      refine ⟨x, hy, ?_⟩
      rcases hw.clearPush_cases hy with ⟨-, he⟩ | ⟨hgt, -⟩
      exacts [he, by linarith]
  have hin' : ∀ x, ‖Diagram.vertProj x‖ < 1 →
      (x ∈ M'.carrier ↔ axisTurn a x ∈ M.carrier) := fun x hx => by
      rw [hM0' x hx, hM0 _ (by rwa [norm_vertProj_axisTurn]), norm_axisTurn]
      exact and_congr_right fun h => hin x h
  obtain ⟨e, P, hPa⟩ := exists_turnedPair_reorient (L := M) (L' := M') (a := a) (half_pos hε)
    (by linarith) hwall hin'
    (fun x hx => by
      rw [houtside L' M' hw' hM' hout x hx, houtside L M hw hM (fun _ _ => Iff.rfl) x hx])
  refine ⟨M, M', e, hLM, hLM', ⟨P⟩, fun hdir => ?_⟩
  exact eq_false_of_keepsDirections hε hshell hin hout hw hM hM' hε1 e P hPa hdir

/-- A supported family moves a link by an isotopy. -/
theorem exists_isotopicB_supportedFamily {Θ : ℝ → EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3)} {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hΘ : Manifold.IsSupportedFamily O Θ)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsotopicB K₁ ∧ ∀ i t, K₁ i t = Θ 1 (K i t) := by
  have hd : ∀ u i t, deriv (fun s => Θ u (K i s)) t ≠ 0 := fun u i t h0 => by
    have h := HasFDerivAt.comp_hasDerivAt (l := Θ u) (f := fun s => K i s) t
      ((hΘ.contDiff u).differentiable (by simp) _).hasFDerivAt
      ((K.contDiff i).differentiable (by simp) t).hasDerivAt
    have h1 := h.deriv
    simp only [comp_def] at h1
    exact K.deriv_ne_zero i t ((hΘ.bijective_fderiv u _).1
      (by rw [map_zero]; exact h1.symm.trans h0))
  have hj : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 (K i p.2) := fun i =>
    hΘ.1.comp (contDiff_fst.prodMk ((K.contDiff i).comp contDiff_snd))
  have hper : ∀ u i, Periodic (fun t => Θ u (K i t)) (2 * π) := fun u i t => by
    simp only [K.periodic i t]
  refine ⟨ofContDiff (fun i t => Θ 1 (K i t))
    (fun i => (hΘ.contDiff 1).comp (K.contDiff i)) (hper 1) (hd 1)
    (fun i j s t e => K.injective ((hΘ.bijective 1).1 e)), ?_, fun i t => rfl⟩
  exact isotopic_of_curveFamily _ _ (fun u i t => Θ u (K i t)) hj (fun u _ => hper u)
    (fun u _ => hd u) (fun u _ i j s t e => K.injective ((hΘ.bijective u).1 e))
    (fun i t => hΘ.2.1 _) (fun i t => rfl)

/-- The reflection in the plane of the four points. -/
def planeReflection : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (axisTurn 2).trans (ContinuousLinearEquiv.neg ℝ)

/-- The reflection in the horizontal plane negates the height alone. -/
theorem planeReflection_apply (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    planeReflection x j = if j = 2 then -x j else x j := by
  fin_cases j <;> simp [planeReflection, axisTurn_apply]

/-- **A smooth ball.**  Links that differ by a half turn of an embedded ball, the first radial near
its boundary, are isotopic to the links of a turned pair, the second after a choice of
directions. -/
theorem exists_turnedPair_of_ball {a : Fin 3}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hDW : closedBall 0 1 ⊆ W)
    (hψ : ContDiffOn ℝ ∞ ψ W) (hinj : InjOn ψ W) (hbij : ∀ x ∈ W, Bijective (fderiv ℝ ψ x))
    (hshell : ∃ ε > 0, ∀ x, |‖x‖ - 1| ≤ ε → (ψ x ∈ L.carrier ↔ ∃ k, x = ‖x‖ • wallPoint k))
    (hin : ∀ x, ‖x‖ < 1 → (ψ x ∈ L'.carrier ↔ ψ (axisTurn a x) ∈ L.carrier))
    (hout : ∀ y, y ∉ ψ '' ball 0 1 → (y ∈ L'.carrier ↔ y ∈ L.carrier)) :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (e : Fin n' → Bool),
      L.IsotopicB M ∧ L'.IsotopicB M' ∧ Nonempty (TurnedPair M (M'.reorient e)) ∧
        (KeepsDirections ψ a L L' → ∀ j, e j = false) := by
  have hW0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ W := hDW (by simp)
  -- reduce to positive determinant at the centre
  wlog hdet : 0 < (fderiv ℝ ψ 0).det generalizing ψ W
  · set S := planeReflection with hS
    have hSn : ∀ x, ‖S x‖ = ‖x‖ := fun x => by
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, S, planeReflection_apply]
      simp +decide
    have hSS : ∀ x, S (S x) = x := fun x => by
      ext j; simp only [S, planeReflection_apply]; split_ifs <;> simp
    have hSp : ∀ (r : ℝ) k, S (r • wallPoint k) = r • wallPoint k := fun r k => by
      ext j; simp only [S, planeReflection_apply]; split_ifs with h <;> simp [h]
    have hST : ∀ x, S (axisTurn a x) = axisTurn a (S x) := fun x => by
      ext j; simp only [S, planeReflection_apply, axisTurn_apply]
      split_ifs <;> simp
    have hball : S '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = ball 0 1 := by
      ext x
      refine ⟨?_, fun hx => ⟨S x, by simpa [hSn] using hx, hSS x⟩⟩
      rintro ⟨y, hy, rfl⟩
      simpa [hSn] using hy
    have hfd : ∀ x ∈ S ⁻¹' W, fderiv ℝ (ψ ∘ S) x =
        (fderiv ℝ ψ (S x)).comp (S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      fun x hx => by
        rw [fderiv_comp x ((hψ.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
          S.differentiableAt, S.fderiv]
    obtain ⟨ε, hε, hsh⟩ := hshell
    have hdir : ∀ {M M' e}, (L.IsotopicB M ∧ L'.IsotopicB M' ∧
        Nonempty (TurnedPair M (M'.reorient e)) ∧ (KeepsDirections (ψ ∘ S) a L L' →
          ∀ j : Fin n', e j = false)) → L.IsotopicB M ∧ L'.IsotopicB M' ∧
        Nonempty (TurnedPair M (M'.reorient e)) ∧ (KeepsDirections ψ a L L' →
          ∀ j : Fin n', e j = false) := by
      rintro M M' e ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun ⟨hO, b, hI⟩ => h4 ⟨?_, b, ?_⟩⟩
      · intro i s j u he hy
        refine hO i s j u he fun ⟨y, hy', hy''⟩ => hy ⟨S y, by simpa [hSn] using hy', ?_⟩
        simp [hSS, hy'']
      · intro i s j u x hx hi hj
        obtain ⟨v, c, hc, hv, hd⟩ := hI i s j u (S x) (by rwa [hSn]) hi
          (by rw [hj, comp_apply, hST])
        have hmem : ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < 1 → y ∈ S ⁻¹' W := fun y hy =>
          hDW (by simpa [hSn] using hy.le)
        refine ⟨S v, c, hc, ?_, ?_⟩
        · rw [hfd x (hmem x hx), hv]
          simp [hSS]
        · rw [hfd _ (hmem _ (by rwa [norm_axisTurn])), hd]
          simp [hST, hSS]
    suffices h : ∃ M M' e, L.IsotopicB M ∧ L'.IsotopicB M' ∧
        Nonempty (TurnedPair M (M'.reorient e)) ∧
          (KeepsDirections (ψ ∘ S) a L L' → ∀ j : Fin n', e j = false) by
      obtain ⟨M, M', e, h⟩ := h
      exact ⟨M, M', e, hdir h⟩
    refine this (ψ := ψ ∘ S) (W := S ⁻¹' W) (hW.preimage S.continuous)
      (fun x hx => hDW (by simpa [hSn] using hx)) (hψ.comp S.contDiff.contDiffOn fun x hx => hx)
      (hinj.comp S.injective.injOn fun x hx => hx) (fun x hx => ?_)
      ⟨ε, hε, fun x hx => ?_⟩ (fun x hx => ?_) (fun y hy =>
        hout y (by rwa [image_comp, hball] at hy))
      (by simpa using hW0) ?_
    · rw [hfd x hx]
      exact (hbij _ hx).comp S.bijective
    · rw [comp_apply, hsh _ (by rwa [hSn]), hSn]
      exact exists_congr fun k => ⟨fun h => by rw [← hSp ‖x‖ k, ← h, hSS],
        fun h => by conv_lhs => rw [h, hSp]⟩
    · rw [comp_apply, comp_apply, hin _ (by rwa [hSn]), ← hST]
    · rw [hfd 0 (by simpa using hW0), map_zero, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      have hne : (fderiv ℝ ψ 0).det ≠ 0 := fun h0 =>
        (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
          (fderiv ℝ ψ 0).toLinearMap (hbij 0 hW0))).ne_zero h0
      have hS1 : LinearMap.det
          (S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap = -1 := by
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
          Matrix.det_fin_three]
        simp +decide [LinearMap.toMatrix_apply, S, planeReflection_apply]
      rw [hS1]
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 hdet) hne) (by norm_num)
  obtain ⟨Θ, hΘ, hag⟩ := Manifold.exists_supportedFamily_eqOn_ball hW hDW hψ hinj hbij hdet
  obtain ⟨Ξ, hΞ, hinv⟩ := hΘ.exists_inverse
  obtain ⟨ε, hε, hsh⟩ := hshell
  obtain ⟨U, hU, hDU, hUΘ⟩ := eventually_nhdsSet_iff_exists.1 hag
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_cthickening_subset_open hU hDU
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  obtain ⟨K, hLK, hK⟩ := exists_isotopicB_supportedFamily hΞ L
  obtain ⟨K', hLK', hK'⟩ := exists_isotopicB_supportedFamily hΞ L'
  have hcar : ∀ {m : ℕ} (J J₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) m), (∀ i t, J₁ i t = Ξ 1 (J i t)) →
      ∀ x, x ∈ J₁.carrier ↔ Θ 1 x ∈ J.carrier := by
    intro m J J₁ h x
    simp only [mem_carrier, h]
    exact ⟨fun ⟨i, t, e⟩ => ⟨i, t, by rw [← e, (hinv 1 _).2]⟩,
      fun ⟨i, t, e⟩ => ⟨i, t, by rw [e, (hinv 1 _).1]⟩⟩
  have heq : ∀ x, ‖x‖ ≤ δ + 1 → Θ 1 x = ψ x := fun x hx =>
    hUΘ x (hδU (mem_closedBall_zero_iff.2 hx))
  obtain ⟨M, M', e, h1, h2, h3, h4⟩ := exists_turnedPair_of_unitBall (L := K) (L' := K') (a := a)
    (ε := min (min ε δ) (1 / 2)) (lt_min (lt_min hε hδ) one_half_pos)
    ((min_le_right _ _).trans_lt one_half_lt_one)
    (fun x hx => by
      have h1 : |‖x‖ - 1| ≤ ε := hx.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : |‖x‖ - 1| ≤ δ := hx.trans ((min_le_left _ _).trans (min_le_right _ _))
      rw [hcar L K hK, heq x (by linarith [(abs_le.1 h2).2]), hsh x h1])
    (fun x hx => by
      rw [hcar L' K' hK', hcar L K hK, heq x (by linarith),
        heq _ (by rw [norm_axisTurn]; linarith), hin x hx])
    (fun x hx => by
      rw [hcar L' K' hK', hcar L K hK]
      refine hout _ ?_
      rintro ⟨y, hy, e⟩
      rw [mem_ball_zero_iff] at hy
      rw [← heq y (by linarith)] at e
      rw [(hΘ.bijective 1).1 e] at hy
      linarith)
  refine ⟨M, M', e, hLK.trans h1, hLK'.trans h2, h3, fun ⟨hO, b, hI⟩ => h4 ⟨?_, b, ?_⟩⟩
  · intro i s j u he hy
    rw [hK, hK'] at he
    obtain ⟨c, hc, hd⟩ := hO i s j u ((hΞ.bijective 1).1 he) fun ⟨y, hy', hy''⟩ => hy ⟨y, hy', by
      rw [mem_closedBall_zero_iff] at hy'
      rw [id, hK, ← hy'', ← heq y (by linarith), (hinv 1 y).1]⟩
    refine ⟨c, hc, ?_⟩
    have hdiff := (hΞ.contDiff 1).differentiable (by simp)
    rw [deriv_of_comp_eq hK' (hdiff _), deriv_of_comp_eq hK (hdiff _), hd,
      (hΞ.bijective 1).1 he, map_smul]
  · intro i s j u x hx hi hj
    simp only [id] at hi hj
    -- near a point of the open ball the move undoes `ψ`
    have hΞψ : ∀ y, ‖y‖ < 1 → (fderiv ℝ (Ξ 1) (ψ y)).comp (fderiv ℝ ψ y) =
        ContinuousLinearMap.id ℝ _ := fun y hy => by
      have hyW : y ∈ W := hDW (mem_closedBall_zero_iff.2 hy.le)
      rw [← fderiv_comp y ((hΞ.contDiff 1).differentiable (by simp) _)
        ((hψ.contDiffAt (hW.mem_nhds hyW)).differentiableAt (by simp))]
      refine Eq.trans (Filter.EventuallyEq.fderiv_eq ?_) fderiv_id
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with z hz
      rw [comp_apply, ← heq z (by linarith), (hinv 1 z).1, id]
    have hmem : ∀ {m : ℕ} (J J₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) m), (∀ i t, J₁ i t = Ξ 1 (J i t)) → ∀ i t y, ‖y‖ < 1 →
        J₁ i t = y → J i t = ψ y := by
      intro m J J₁ h i t y hy e
      rw [← heq y (by linarith), ← e, h, (hinv 1 _).2]
    have hi' := hmem L K hK i s x hx hi
    have hj' := hmem L' K' hK' j u _ (by rwa [norm_axisTurn]) hj
    obtain ⟨v, c, hc, hv, hd⟩ := hI i s j u x hx hi' hj'
    have hdiff := (hΞ.contDiff 1).differentiable (by simp)
    have hv' := congrArg (· v) (hΞψ x hx)
    have hTv := congrArg (· (axisTurn a v)) (hΞψ (axisTurn a x) (by rwa [norm_axisTurn]))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv' hTv
    refine ⟨v, c, hc, ?_, ?_⟩
    · rw [deriv_of_comp_eq hK (hdiff _), hi', hv, hv', fderiv_id]; rfl
    · rw [deriv_of_comp_eq hK' (hdiff _), hj', hd, map_smul, hTv, fderiv_id]; rfl

end Link

end Knot
