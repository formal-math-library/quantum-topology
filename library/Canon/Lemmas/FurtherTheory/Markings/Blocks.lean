/-
The blocks of holes cut off by the curves of a bracketing are invariants of its marking class.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.GenusZero.TreeGeometry

/-!
# Markings of bracketings with different blocks

In a parametrisation by the model disc, an isotopy which fixes the boundary carries the circle of
a node to that of a node with the same block of holes: a hole outside a block is joined to the
outer circle by a segment which misses the circle of the block.

## Main results

* `FurtherTheory.Markings.blocks_mem_of_toClass_eq`: markings of bracketings with one class have
  the same blocks.
-/

open scoped Manifold ContDiff
open Metric Set Surface BordismPresentation.GenusZero

noncomputable section

namespace FurtherTheory.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Φ : ℂ → S}

/-- A circle which a homeomorphism fixing the boundary carries to the circle of a block cuts off
no hole outside that block. -/
theorem mem_block_of_image (hΦ : IsParam X k Φ) (hk : 2 ≤ k) {h : S ≃ₜ S}
    (hh : h ∈ Homeomorph.fixing (I.boundary S)) {s m s' m' : ℕ} (hm : 2 ≤ m) (hmk : m < k)
    (hs : s + m ≤ k) (hm' : 1 ≤ m')
    (hsub : sphere (nodeCentre k s' m') (nodeRadius m') ⊆ modelDisc k)
    (e : h '' (Φ '' sphere (nodeCentre k s m) (nodeRadius m)) =
      Φ '' sphere (nodeCentre k s' m') (nodeRadius m'))
    {i : ℕ} (hi : s ≤ i) (hi' : i < s + m) : s' ≤ i ∧ i < s' + m' := by
  by_contra hn
  -- a hole outside the block is horizontally further away than the radius
  have hfar : nodeRadius m' < |(2 * i + 1 - k : ℝ) - (2 * s' + m' - k)| := by
    have h0 : 0 ≤ 1 / (2 * (m' : ℝ)) := by positivity
    rcases (show i < s' ∨ s' + m' ≤ i by omega) with h | h
    · have h : (i : ℝ) + 1 ≤ s' := by exact_mod_cast h
      rw [nodeRadius, abs_sub_comm]
      exact lt_of_lt_of_le (show _ < (m' : ℝ) + 1 by linarith) (le_abs.2 (Or.inl (by linarith)))
    · have h : (s' : ℝ) + m' ≤ i := by exact_mod_cast h
      rw [nodeRadius]
      exact lt_of_lt_of_le (show _ < (m' : ℝ) + 1 by linarith) (le_abs.2 (Or.inl (by linarith)))
  set R := nodeRadius k
  set c : ℝ := 2 * i + 1 - k with hc
  have hic : holeCentre k i = (c : ℂ) := rfl
  have hlt := norm_holeCentre_add_lt hk (show i < k by omega)
  rw [hic, Complex.norm_real, Real.norm_eq_abs] at hlt
  have hsq : (1 / 2 : ℝ) ^ 2 + c ^ 2 ≤ R ^ 2 := by
    nlinarith [abs_nonneg c, sq_abs c]
  set T := √(R ^ 2 - c ^ 2)
  have hT : T ^ 2 = R ^ 2 - c ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg (1 / 2 : ℝ)])
  have hT' : 1 / 2 ≤ T := Real.le_sqrt_of_sq_le (by linarith)
  let z : ℝ → ℂ := fun t => ⟨c, -t⟩
  have hnz : ∀ t ∈ Icc (1 / 2 : ℝ) T, ‖z t‖ ≤ R := fun t ht => by
    rw [Complex.norm_def, Real.sqrt_le_left (nodeRadius_pos (by omega)).le]
    simp only [z, Complex.normSq_mk]
    nlinarith [ht.1, ht.2]
  have hz : ∀ t ∈ Icc (1 / 2 : ℝ) T, z t ∈ modelDisc k := fun t ht => by
    refine ⟨mem_closedBall_zero_iff.2 (hnz t ht), fun h' => ?_⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h'
    obtain ⟨j, hj, rfl⟩ := mem_holeCentres.1 hw
    rw [mem_ball, dist_eq_norm] at hzw
    rcases eq_or_ne i j with rfl | hne
    · have := Complex.abs_im_le_norm (z t - holeCentre k i)
      simp [z, hic] at this hzw
      linarith [le_abs_self t, ht.1]
    · have h2 := two_le_norm_holeCentre_sub (k := k) hne
      have := Complex.abs_re_le_norm (z t - holeCentre k j)
      rw [hic] at h2
      simp only [Complex.sub_re, holeCentre, z, Complex.ofReal_re] at this
      rw [holeCentre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
      simp only [z, holeCentre] at hzw
      linarith
  have : CompactSpace (modelDisc k) :=
    isCompact_iff_compactSpace.1 ((isCompact_closedBall 0 _).diff
      (isOpen_biUnion fun _ _ => isOpen_ball))
  let P : modelDisc k ≃ S := Equiv.ofBijective (fun w => Φ w)
    ⟨fun a b h' => Subtype.ext (hΦ.injOn a.2 b.2 h'), fun q => by
      obtain ⟨w, hw, rfl⟩ := hΦ.image_eq.symm ▸ mem_univ q
      exact ⟨⟨w, hw⟩, rfl⟩⟩
  have hP : Continuous P := hΦ.continuousOn.domRestrict
  let Q : modelDisc k ≃ₜ S := hP.homeoOfEquivCompactToT2
  let f : S → ℝ := fun q => dist ((Q.symm (h.symm q) : modelDisc k) : ℂ) (nodeCentre k s m)
  have hf : Continuous f :=
    (continuous_subtype_val.comp (Q.symm.continuous.comp h.symm.continuous)).dist continuous_const
  have hfix : ∀ t ∈ Icc (1 / 2 : ℝ) T, z t ∉ modelRegion k →
      f (Φ (z t)) = dist (z t) (nodeCentre k s m) := fun t ht hb => by
    have hb' := (hΦ.apply_mem_boundary_iff hk (hz t ht)).2 hb
    simp only [f, (Homeomorph.symm_apply_eq h).2 (hh _ hb').symm]
    rw [show Q.symm (Φ (z t)) = ⟨z t, hz t ht⟩ from (Homeomorph.symm_apply_eq Q).2 rfl]
  have hcont : ContinuousOn (fun t => f (Φ (z t))) (Icc (1 / 2) T) :=
    hf.comp_continuousOn (hΦ.continuousOn.comp
      (by
        have : z = fun t : ℝ => (c : ℂ) + (-t : ℝ) * Complex.I := funext fun t => by
          apply Complex.ext <;> simp [z]
        rw [this]
        fun_prop) hz)
  have hin : z (1 / 2) ∈ ball (nodeCentre k s m) (nodeRadius m) := by
    refine closedBall_node_subset_ball (s' := i) (m' := 1) le_rfl hm hi (by omega) ?_
    rw [mem_closedBall, dist_eq_norm, ← holeCentre_eq_nodeCentre, hic, nodeRadius_one]
    simp [z, Complex.norm_def, Complex.normSq_apply]
  have hout : nodeRadius m < dist (z T) (nodeCentre k s m) := by
    have h1 := norm_nodeCentre_sub_add_lt (k := k) (s := 0) (m := k) (s' := s) (m' := m)
      (by omega) hmk (Nat.zero_le _) (by omega)
    rw [nodeCentre_self, sub_zero] at h1
    have h2 : ‖z T‖ = R := by
      rw [Complex.norm_def, Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _)
        (nodeRadius_pos (by omega)).le]
      simp only [z, Complex.normSq_mk]
      nlinarith
    rw [dist_eq_norm]
    linarith [norm_le_norm_add_norm_sub' (z T) (nodeCentre k s m)]
  have hbz : z (1 / 2) ∉ modelRegion k := fun h' => h'.2 (mem_iUnion₂.2 ⟨_,
    mem_holeCentres.2 ⟨i, by omega, rfl⟩, by
      rw [mem_closedBall, dist_eq_norm, hic]
      simp [z, Complex.norm_def, Complex.normSq_apply]
      ⟩)
  have hbT : z T ∉ modelRegion k := fun h' => by
    have := mem_ball_zero_iff.1 h'.1
    rw [Complex.norm_def, Real.sqrt_lt' (nodeRadius_pos (by omega))] at this
    simp only [z, Complex.normSq_mk] at this
    nlinarith
  obtain ⟨t, ht, hte⟩ : nodeRadius m ∈ (fun t => f (Φ (z t))) '' Icc (1 / 2) T :=
    isPreconnected_Icc.intermediate_value (left_mem_Icc.2 hT') (right_mem_Icc.2 hT') hcont
      ⟨by rw [hfix _ (left_mem_Icc.2 hT') hbz]; exact (mem_ball.1 hin).le,
       by rw [hfix _ (right_mem_Icc.2 hT') hbT]; exact hout.le⟩
  have hmem : Φ (z t) ∈ h '' (Φ '' sphere (nodeCentre k s m) (nodeRadius m)) :=
    ⟨h.symm (Φ (z t)), ⟨_, mem_sphere.2 hte, Q.apply_symm_apply _⟩, h.apply_symm_apply _⟩
  rw [e] at hmem
  obtain ⟨w, hw, ew⟩ := hmem
  have hwd : w ∈ modelDisc k := hsub hw
  rw [hΦ.injOn hwd (hz t ht) ew, mem_sphere, dist_eq_norm] at hw
  have := Complex.abs_re_le_norm (z t - nodeCentre k s' m')
  simp only [Complex.sub_re, nodeCentre, z, Complex.ofReal_re] at this hw
  linarith [hw]

/-- The starts and lengths of the blocks of the curves of a bracketing, among those of another,
when a homeomorphism fixing the boundary carries the curves of the one to those of the other. -/
theorem exists_block_of_image (hΦ : IsParam X k Φ) (hk : 2 ≤ k) {h : S ≃ₜ S}
    (hh : h ∈ Homeomorph.fixing (I.boundary S)) {t t' : Bracketing Unit} (ht : size t = k)
    (ht' : size t' = k) {M M' : Marking X} (hM : IsTreeMarking X Φ t M)
    (hM' : IsTreeMarking X Φ t' M') (e : M'.curves = (fun c => h '' c) '' M.curves)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ (pieces 0 t).tail) :
    (x.1, x.2.1 + x.2.2) ∈ (pieces 0 t').tail.map fun y => (y.1, y.2.1 + y.2.2) := by
  have hc : h '' (Φ '' nodeCircle k x) ∈ M'.curves :=
    e ▸ mem_image_of_mem _ (hM.curves_eq ▸ mem_image_of_mem _ (ht ▸ mem_image_of_mem _ hx))
  rw [hM'.curves_eq] at hc
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hc
  rw [ht'] at he
  refine List.mem_map.2 ⟨y, hy, ?_⟩
  obtain ⟨hp, hq, -, hxe⟩ := mem_pieces (List.mem_of_mem_tail hx)
  obtain ⟨hp', hq', -, hye⟩ := mem_pieces (List.mem_of_mem_tail hy)
  have hxk := mem_pieces_tail hx
  have hyk := mem_pieces_tail hy
  have hsub : ∀ {u : Bracketing Unit} {v : ℕ × ℕ × ℕ}, size u = k → v ∈ (pieces 0 u).tail →
      nodeCircle k v ⊆ modelDisc k := fun hu hv =>
    (nodeCircle_subset_modelRegion hu hv).trans modelRegion_subset_modelDisc
  have hback : h.symm '' (Φ '' nodeCircle k y) = Φ '' nodeCircle k x := by
    rw [show Φ '' nodeCircle k y = h '' (Φ '' nodeCircle k x) from he, image_image]
    simp
  have hh' : h.symm ∈ Homeomorph.fixing (I.boundary S) := inv_mem hh
  have h1 := fun i => mem_block_of_image hΦ hk hh (m := x.2.1 + x.2.2) (m' := y.2.1 + y.2.2)
    (by omega) (by omega) (by omega) (by omega) (hsub ht' hy) he.symm (i := i)
  have h2 := fun i => mem_block_of_image hΦ hk hh' (m := y.2.1 + y.2.2) (m' := x.2.1 + x.2.2)
    (by omega) (by omega) (by omega) (by omega) (hsub ht hx) hback (i := i)
  have a := h1 x.1 le_rfl (by omega)
  have b := h1 (x.1 + x.2.1 + x.2.2 - 1) (by omega) (by omega)
  have c := h2 y.1 le_rfl (by omega)
  have d := h2 (y.1 + y.2.1 + y.2.2 - 1) (by omega) (by omega)
  exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- Markings of bracketings with one class have the same blocks. -/
theorem blocks_mem_of_toClass_eq (hΦ : IsParam X k Φ) (hk : 2 ≤ k) {t t' : Bracketing Unit}
    (ht : size t = k) (ht' : size t' = k) {M M' : Marking X} (hM : IsTreeMarking X Φ t M)
    (hM' : IsTreeMarking X Φ t' M') (e : M.toClass = M'.toClass) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ (pieces 0 t).tail) :
    (x.1, x.2.1 + x.2.2) ∈ (pieces 0 t').tail.map fun y => (y.1, y.2.1 + y.2.2) :=
  let ⟨h, _, hi⟩ := Quotient.exact e
  exists_block_of_image hΦ hk h.2 ht ht' hM hM' hi.1 hx

end FurtherTheory.Markings
