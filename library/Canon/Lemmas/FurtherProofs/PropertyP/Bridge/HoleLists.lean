/-
Lists of maps to the circle whose holes can replace each other.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShiftedHoles

/-!
# Lists of holes

Only the order of the holes of a cylinder matters, not their times.  So it makes sense to say that
the holes along the fibres of the maps in one list can be replaced by those of another list, or that
they make all numbers zero.

## Main definitions

* `FurtherProofs.PropertyP.ReplacesHoles n a b l l'`: the holes of `l` can be replaced by those of
  `l'`.
* `FurtherProofs.PropertyP.HidesHoles n a b l`: the holes of `l` make all numbers zero.

## Main results

* `FurtherProofs.PropertyP.replacesHoles_of_window`: some of the holes are replaced.
* `FurtherProofs.PropertyP.replacesHoles_of_path`, `FurtherProofs.PropertyP.replacesHoles_star`:
  one of the maps is moved, or replaced by its conjugate.
* `FurtherProofs.PropertyP.HidesHoles.isInvisible`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : Counting} {a b : N → ℂ}
  {l l' l'' : List (N → ℂ)} {L L' : List (ℝ × (N → ℂ))}

/-- **The holes along the fibres of the maps in the list `l` can be replaced by those of the list
`l'`**, at any increasing times. -/
def ReplacesHoles (n : Counting) (a b : N → ℂ) (l l' : List (N → ℂ)) : Prop :=
  ∀ ⦃L L' : List (ℝ × (N → ℂ))⦄ (H : IsStack a b L) (H' : IsStack a b L'), L.map Prod.snd = l →
    L'.map Prod.snd = l' → L.Pairwise (fun h h' => h.1 < h'.1) →
    L'.Pairwise (fun h h' => h.1 < h'.1) → H.IsReplaceable n H'

/-- **The holes along the fibres of the maps in the list `l` make all numbers zero**, at any
increasing times. -/
def HidesHoles (n : Counting) (a b : N → ℂ) (l : List (N → ℂ)) : Prop :=
  ∀ ⦃L : List (ℝ × (N → ℂ))⦄ (H : IsStack a b L), L.map Prod.snd = l →
    L.Pairwise (fun h h' => h.1 < h'.1) → ∀ ⦃f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y⦄
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
      (H.cylinder hf).IsInvisible n univ

/-- Increasing times for the members of a list. -/
private theorem exists_times {α : Type*} (l : List α) {c d : ℝ} (h : c < d) :
    ∃ L : List (ℝ × α), L.map Prod.snd = l ∧ L.Pairwise (fun h h' => h.1 < h'.1) ∧
      ∀ h ∈ L, h.1 ∈ Ioo c d := by
  induction l generalizing c with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons x l ih =>
    obtain ⟨t, ht, ht'⟩ := exists_between h
    obtain ⟨L, h1, h2, h3⟩ := ih ht'
    refine ⟨(t, x) :: L, by simp [h1], List.pairwise_cons.2 ⟨fun h hh => (h3 h hh).1, h2⟩, ?_⟩
    exact List.forall_mem_cons.2 ⟨⟨ht, ht'⟩, fun h hh => ⟨ht.trans (h3 h hh).1, (h3 h hh).2⟩⟩

/-- Times for the holes before and after some others. -/
private theorem exists_window {α : Type*} (l l' : List α) : ∃ L₀ L₁ : List (ℝ × α),
    (∀ W : List (ℝ × α), (L₀ ++ (W ++ L₁)).map Prod.snd = l ++ (W.map Prod.snd ++ l')) ∧
      (∀ h ∈ L₀ ++ L₁, h.1 ∈ Ioo (0 : ℝ) 1 ∧ h.1 ∉ Ioo (1 / 10 : ℝ) (9 / 10)) ∧
      ∀ W : List (ℝ × α), (∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10)) →
        W.Pairwise (fun h h' => h.1 < h'.1) →
        (L₀ ++ (W ++ L₁)).Pairwise fun h h' => h.1 < h'.1 := by
  obtain ⟨L₀, l1, l2, l3⟩ := exists_times l (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨L₁, l4, l5, l6⟩ := exists_times l' (show (9 / 10 : ℝ) < 1 by norm_num)
  refine ⟨L₀, L₁, fun W => by rw [List.map_append, List.map_append, l1, l4], fun h hh => ?_,
    fun W hW hW' => ?_⟩
  · rcases List.mem_append.1 hh with hh | hh
    · exact ⟨⟨(l3 h hh).1, by linarith [(l3 h hh).2]⟩, fun h' => (l3 h hh).2.not_gt h'.1⟩
    · exact ⟨⟨by linarith [(l6 h hh).1], (l6 h hh).2⟩, fun h' => (l6 h hh).1.not_gt h'.2⟩
  · refine List.pairwise_append.2 ⟨l2, List.pairwise_append.2 ⟨hW', l5, fun h hh h' hh' =>
      (hW h hh).2.trans (l6 h' hh').1⟩, fun h hh h' hh' => (l3 h hh).2.trans ?_⟩
    exact (List.mem_append.1 hh').elim (fun hh' => (hW h' hh').1) fun hh' =>
      lt_trans (by norm_num) (l6 h' hh').1

private theorem forall_mem_window {α : Type*} {L₀ L₁ W : List (ℝ × α)}
    (hK : ∀ h ∈ L₀ ++ L₁, h.1 ∈ Ioo (0 : ℝ) 1 ∧ h.1 ∉ Ioo (1 / 10 : ℝ) (9 / 10))
    (hW : ∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10)) :
    ∀ h ∈ L₀ ++ (W ++ L₁), h.1 ∈ Ioo (0 : ℝ) 1 := fun h hh => by
  rcases List.mem_append.1 (List.perm_append_comm_assoc _ _ _ |>.mem_iff.1 hh) with hh | hh
  · exact ⟨by linarith [(hW h hh).1], by linarith [(hW h hh).2]⟩
  · exact (hK h hh).1

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
theorem IsStack.isCircleMap_of_map_snd (H : IsStack a b L) (h : L.map Prod.snd = l) {E : N → ℂ}
    (hE : E ∈ l) : IsCircleMap E := by
  obtain ⟨h', hh, rfl⟩ := List.mem_map.1 (h ▸ hE)
  exact (H.hole h' hh).2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- There is a stack with other maps. -/
theorem IsStack.exists_isStack (H : IsStack a b L) (h : L.map Prod.snd = l)
    (hl' : ∀ E ∈ l', E ∉ l → IsCircleMap E) :
    ∃ L', IsStack a b L' ∧ L'.map Prod.snd = l' ∧ L'.Pairwise fun h h' => h.1 < h'.1 := by
  obtain ⟨L', h1, h2, h3⟩ := exists_times l' (zero_lt_one (α := ℝ))
  refine ⟨L', ⟨H.left, H.right, fun k hk => ⟨Ioo_subset_Ico_self (h3 k hk), ?_⟩⟩, h1, h2⟩
  by_cases h4 : k.2 ∈ l
  · exact H.isCircleMap_of_map_snd h h4
  · exact hl' _ (h1 ▸ List.mem_map_of_mem (f := Prod.snd) hk) h4

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- A stack with the same maps at other times. -/
private theorem IsStack.of_map_snd (H : IsStack a b L) (h : L'.map Prod.snd = L.map Prod.snd)
    (hL' : ∀ h ∈ L', h.1 ∈ Ioo (0 : ℝ) 1) : IsStack a b L' :=
  ⟨H.left, H.right, fun h' hh => ⟨Ioo_subset_Ico_self (hL' h' hh),
    H.isCircleMap_of_map_snd h.symm (List.mem_map_of_mem hh)⟩⟩

/-- The holes of a stack are replaced for any times. -/
theorem IsStack.IsReplaceable.replacesHoles (hn : IsInvariant n) {H : IsStack a b L}
    {H' : IsStack a b L'} (h : H.IsReplaceable n H') (hL : L.Pairwise fun h h' => h.1 < h'.1)
    (hL' : L'.Pairwise fun h h' => h.1 < h'.1) :
    ReplacesHoles n a b (L.map Prod.snd) (L'.map Prod.snd) := by
  intro K K' HK HK' h1 h2 hK hK'
  have h3 : HK.IsReplaceable n H := HK.isReplaceable_of_map_snd hn H h1 hK hL
  have h4 : H'.IsReplaceable n HK' := H'.isReplaceable_of_map_snd hn HK' h2.symm hL' hK'
  exact fun {_} hf {_} => h3.trans (h.trans h4) hf

/-- Holes are replaced in several steps. -/
theorem ReplacesHoles.trans (h : ReplacesHoles n a b l l') (h' : ReplacesHoles n a b l' l'')
    (hl' : ∀ E ∈ l', E ∉ l → IsCircleMap E) : ReplacesHoles n a b l l'' := by
  intro L L'' H H'' h1 h2 hL hL''
  obtain ⟨L', H', h3, hL'⟩ := H.exists_isStack h1 hl'
  have h4 : H.IsReplaceable n H' := h H H' h1 h3 hL hL'
  have h5 : H'.IsReplaceable n H'' := h' H' H'' h3 h2 hL' hL''
  exact fun {_} hf {_} => h4.trans h5 hf

/-- **Some of the holes are replaced**, and there are others before and after them. -/
theorem replacesHoles_of_window (hn : IsInvariant n) {W W' : List (ℝ × (N → ℂ))}
    (hW : ∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10))
    (hW' : ∀ h ∈ W', h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10))
    (hWp : W.Pairwise fun h h' => h.1 < h'.1) (hWp' : W'.Pairwise fun h h' => h.1 < h'.1)
    (h : ∀ {L₀ L₁} (H : IsStack a b (L₀ ++ (W ++ L₁))) (H' : IsStack a b (L₀ ++ (W' ++ L₁))),
      (∀ W : List (ℝ × (N → ℂ)), (L₀ ++ (W ++ L₁)).map Prod.snd = l ++ (W.map Prod.snd ++ l')) →
      (∀ h ∈ L₀ ++ L₁, h.1 ∈ Ioo (0 : ℝ) 1 ∧ h.1 ∉ Ioo (1 / 10 : ℝ) (9 / 10)) →
      (∀ W : List (ℝ × (N → ℂ)), (∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10)) →
        W.Pairwise (fun h h' => h.1 < h'.1) →
        (L₀ ++ (W ++ L₁)).Pairwise fun h h' => h.1 < h'.1) →
      H.IsReplaceable n H' ∧ H'.IsReplaceable n H) :
    ReplacesHoles n a b (l ++ (W.map Prod.snd ++ l')) (l ++ (W'.map Prod.snd ++ l')) ∧
      ReplacesHoles n a b (l ++ (W'.map Prod.snd ++ l')) (l ++ (W.map Prod.snd ++ l')) := by
  obtain ⟨L₀, L₁, e, hK, hP⟩ := exists_window l l'
  have hW₁ := forall_mem_window hK hW
  have hW₁' := forall_mem_window hK hW'
  constructor
  · intro L L' H H' h1 h2 hL hL'
    rw [← e] at h1 h2
    exact fun {_} => IsStack.IsReplaceable.replacesHoles hn (h (H.of_map_snd h1.symm hW₁)
      (H'.of_map_snd h2.symm hW₁') e hK hP).1 (hP W hW hWp) (hP W' hW' hWp') H H' h1 h2 hL hL'
  · intro L L' H H' h1 h2 hL hL'
    rw [← e] at h1 h2
    exact fun {_} => IsStack.IsReplaceable.replacesHoles hn (h (H'.of_map_snd h2.symm hW₁)
      (H.of_map_snd h1.symm hW₁') e hK hP).2 (hP W' hW' hWp') (hP W hW hWp) H H' h1 h2 hL hL'

/-- **One of the maps is moved** through maps with regular fibres. -/
theorem replacesHoles_of_path (hn : IsInvariant n) {E E' : N → ℂ} {φ : N → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ) (hE : ∀ y, E' y = E y * Complex.exp (φ y * Complex.I))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, E y * Complex.exp ((s * φ y : ℝ) * Complex.I) = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => E y * Complex.exp ((s * φ y : ℝ) * Complex.I)) y ≠ 0) :
    ReplacesHoles n a b (l ++ E :: l') (l ++ E' :: l') ∧
      ReplacesHoles n a b (l ++ E' :: l') (l ++ E :: l') := by
  have h1 : ∀ E₁ : N → ℂ, ∀ h ∈ [((1 / 2 : ℝ), E₁)], h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) := fun E₁ => by
    norm_num
  refine replacesHoles_of_window hn (W := [(1 / 2, E)]) (W' := [(1 / 2, E')]) (h1 E) (h1 E')
    (List.pairwise_singleton _ _) (List.pairwise_singleton _ _) fun {L₀ L₁} H H' _ hK _ => ?_
  exact H.isReplaceable_of_path hn H' (K := L₀ ++ L₁) List.perm_middle List.perm_middle
    (by norm_num) (fun h hh h' => (hK h hh).2 (h' ▸ by norm_num)) hφ hE isClosed_univ
    (fun s hs y _ => hreg s hs y) fun y hy => (hy trivial).elim

/-- Holes whose functions are the same up to squares replace each other. -/
theorem IsStack.isReplaceable_of_isSquareTimes (hn : IsInvariant n) (H : IsStack a b L)
    (H' : IsStack a b L') (hL : L.Pairwise fun h h' => h.1 < h'.1)
    (h : IsSquareTimes {p | stackHole L' p ≠ 0} (stackHole L') (stackHole L))
    (h0 : ∀ p, stackHole L p = 0 → stackHole L' p = 0) : H.IsReplaceable n H' := by
  refine H.isReplaceable_of_replaces H' fun {f} hf => ?_
  obtain ⟨c₀, hc₀, hc⟩ := exists_timeChange (L := L) (L' := L) (List.forall₂_same.2 fun _ _ => rfl)
    (u := -(1 / 2)) (v := -(3 / 4)) (by norm_num) (by norm_num) hL hL
    (fun k hk => ⟨by linarith [(H.hole k hk).1.1], (H.hole k hk).1.2⟩)
    fun k hk => ⟨by linarith [(H.hole k hk).1.1], (H.hole k hk).1.2⟩
  obtain ⟨φ, hφ, hφ', hφ0, hφ1, hφL⟩ := hc (min (c₀ / 2) (1 / 2)) (by positivity)
    ((min_le_left _ _).trans_lt (by linarith))
  refine HoledCylinder.replaces_of_timeChange hn rfl hφ hφ' (by positivity)
    (min_le_right (c₀ / 2) _) (fun t ht => (hφ0 t ht).trans (by rw [sub_neg_eq_add])) hφ1
    (H'.cylinder hf).contMDiffOn_hole (fun t ht y => H'.mem_part hf ht y) ?_
  obtain ⟨r, hr, hr1⟩ := h.trans (isSquareTimes_timeChange hφ.continuous
    (strictMono_of_deriv_pos hφ') hφL (fun k hk => (H.hole k hk).2)
    fun p (hp : stackHole L' p ≠ 0) h1 => hp (h0 p h1))
  exact ⟨r, hr.mono fun p hp => hp.2, fun p hp => hr1 p hp.2⟩

/-- **One of the maps is replaced by its conjugate.** -/
theorem replacesHoles_star (hn : IsInvariant n) {E E' : N → ℂ} (hE : ∀ y, E' y = conj (E y)) :
    ReplacesHoles n a b (l ++ E :: l') (l ++ E' :: l') ∧
      ReplacesHoles n a b (l ++ E' :: l') (l ++ E :: l') := by
  have h1 : ∀ E₁ : N → ℂ, ∀ h ∈ [((1 / 2 : ℝ), E₁)], h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) := fun E₁ => by
    norm_num
  refine replacesHoles_of_window hn (W := [(1 / 2, E)]) (W' := [(1 / 2, E')]) (h1 E) (h1 E')
    (List.pairwise_singleton _ _) (List.pairwise_singleton _ _) fun {L₀ L₁} H H' _ hK hP => ?_
  have key : ∀ {E E' : N → ℂ} (H : IsStack a b (L₀ ++ ((1 / 2, E) :: L₁)))
      (H' : IsStack a b (L₀ ++ ((1 / 2, E') :: L₁))), (∀ y, E' y = conj (E y)) →
      H.IsReplaceable n H' := fun {E E'} H H' hE => by
    have e0 := stackHole_of_perm (t := 1 / 2) (E := E) (K := L₀ ++ L₁) List.perm_middle
    have e1 : ∀ p, stackHole (L₀ ++ ((1 / 2, E') :: L₁)) p =
        stackHole (L₀ ++ L₁) p * conj (fibreHole (p.1 - 1 / 2 : ℝ) (E p.2)) := fun p => by
      rw [stackHole_of_perm List.perm_middle, hE, fibreHole_conj]
    have e2 : ∀ p ∈ {p | stackHole (L₀ ++ ((1 / 2, E') :: L₁)) p ≠ 0},
        conj (fibreHole (p.1 - 1 / 2 : ℝ) (E p.2)) ≠ 0 := fun p hp h0 =>
      hp ((e1 p).trans (mul_eq_zero_of_right _ h0))
    have h4 : IsCircleMap E := (H.hole (1 / 2, E) (by simp)).2
    have h5 : Continuous fun p : ℝ × N => fibreHole (p.1 - 1 / 2 : ℝ) (E p.2) :=
      contDiff_fibreHole.continuous.comp ((Complex.continuous_ofReal.comp
        (continuous_fst.sub continuous_const)).prodMk (h4.contMDiff.continuous.comp continuous_snd))
    refine fun {_} => H.isReplaceable_of_isSquareTimes hn H'
      (hP _ (h1 E) (List.pairwise_singleton _ _)) ⟨fun p => ‖fibreHole (p.1 - 1 / 2 : ℝ) (E p.2)‖ /
        conj (fibreHole (p.1 - 1 / 2 : ℝ) (E p.2)), ?_, fun p hp => ?_⟩ fun p hp => ?_
    · exact (Complex.continuous_ofReal.comp h5.norm).continuousOn.div
        (Complex.continuous_conj.comp h5).continuousOn e2
    · have h2 := e2 p hp
      refine ⟨div_ne_zero (by simpa using h2) h2, ?_⟩
      rw [e0, e1]
      beta_reduce
      generalize fibreHole (p.1 - 1 / 2 : ℝ) (E p.2) = w at h2 ⊢
      rw [div_pow, ← Complex.mul_conj']
      field_simp
    · rw [e0] at hp
      rw [e1]
      simpa using hp
  exact ⟨key H H' hE, key H' H fun y => by rw [hE, Complex.conj_conj]⟩

/-- Holes which can be replaced by ones that make all numbers zero. -/
theorem IsStack.IsReplaceable.isInvisible {H : IsStack a b L} {H' : IsStack a b L'}
    (h : H.IsReplaceable n H') {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (h' : (H'.cylinder hf).IsInvisible n univ) : (H.cylinder hf).IsInvisible n univ := by
  intro v hv hv1 X j hj hX m hm hmj
  obtain ⟨X', j', hj', m', c, hX', hm', hmj', hc, h1⟩ := h hf hv hv1 hj hX hm fun p hp => by
    simpa using hmj p hp
  have h2 : n X' m' = 0 := h' hv hv1 hj' hX' m' hm' fun p hp => by simpa using hmj' p hp
  have h3 : (n X' m' : ℚ) = c * n X m := h1 []
  rw [h2, Int.cast_zero, zero_eq_mul, or_iff_right hc] at h3
  exact_mod_cast h3

/-- Holes which make all numbers zero at some times do so at any times. -/
theorem IsStack.hidesHoles (hn : IsInvariant n) (H : IsStack a b L)
    (hL : L.Pairwise fun h h' => h.1 < h'.1) (h : ∀ {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
      (H.cylinder hf).IsInvisible n univ) : HidesHoles n a b (L.map Prod.snd) :=
  fun _ H' h1 hL' _ hf => IsStack.IsReplaceable.isInvisible
    (H'.isReplaceable_of_map_snd hn H h1 hL' hL) hf (h hf)

/-- **Some of the holes make all numbers zero**, if there are any others before and after them. -/
theorem hidesHoles_of_window (hn : IsInvariant n) {W : List (ℝ × (N → ℂ))}
    (hW : ∀ h ∈ W, h.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10)) (hWp : W.Pairwise fun h h' => h.1 < h'.1)
    (h : ∀ {L₀ L₁} (H : IsStack a b (L₀ ++ (W ++ L₁))),
      (∀ h ∈ L₀ ++ L₁, h.1 ∈ Ioo (0 : ℝ) 1 ∧ h.1 ∉ Ioo (1 / 10 : ℝ) (9 / 10)) →
      ∀ {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
        (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
        (H.cylinder hf).IsInvisible n univ) :
    HidesHoles n a b (l ++ (W.map Prod.snd ++ l')) := by
  obtain ⟨L₀, L₁, e, hK, hP⟩ := exists_window l l'
  intro L H h1 hL
  rw [← e] at h1
  have H' := H.of_map_snd h1.symm (forall_mem_window hK hW)
  exact fun {_} hf => H'.hidesHoles hn (hP W hW hWp) (h H' hK) H h1 hL hf

/-- Holes which can be replaced by ones that make all numbers zero do so, too. -/
theorem ReplacesHoles.hidesHoles (h : ReplacesHoles n a b l l') (h' : HidesHoles n a b l')
    (hl' : ∀ E ∈ l', E ∉ l → IsCircleMap E) : HidesHoles n a b l := by
  intro L H h1 hL f hf
  obtain ⟨L', H', h2, hL'⟩ := H.exists_isStack h1 hl'
  exact IsStack.IsReplaceable.isInvisible (h H H' h1 h2 hL hL') hf (h' H' h2 hL' hf)

/-- **Holes which make all numbers zero** do so if there are insertions over early times, too. -/
theorem HidesHoles.isInvisible (h : HidesHoles n a b (L.map Prod.snd)) (H : IsStack a b L)
    (hL : L.Pairwise fun h h' => h.1 < h'.1) (h0 : ∀ h ∈ L, 0 < h.1)
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    (H.cylinder hf).IsInvisible n (Ioo 0 1 ×ˢ univ) := by
  intro v hv hv1 X j hj hX m hm hmj
  obtain ⟨u, hu, hu1, huL⟩ : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ h ∈ L, u < h.1 := by
    cases L with
    | nil => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    | cons k L =>
      have h1 := h0 k List.mem_cons_self
      have h2 := (H.hole k List.mem_cons_self).1.2
      refine ⟨k.1 / 2, by linarith, by linarith,
        List.forall_mem_cons.2 ⟨by linarith, fun h hh => ?_⟩⟩
      linarith [(List.pairwise_cons.1 hL).1 h hh]
  obtain ⟨c₀, hc₀, hc⟩ := exists_timeChange (L := L) (L' := L) (List.forall₂_same.2 fun _ _ => rfl)
    (u := -1) (v := u) (by norm_num) hu1 hL hL
    (fun k hk => ⟨by linarith [h0 k hk], (H.hole k hk).1.2⟩)
    fun k hk => ⟨huL k hk, (H.hole k hk).1.2⟩
  obtain ⟨φ, hφ, hφ', hφ0, hφ1, hφL⟩ := hc (c₀ / 2) (by positivity) (by linarith)
  have hmono := strictMono_of_deriv_pos hφ'
  have h2 : ∀ t ∈ Ioo (-1 : ℝ) 1, φ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨hu.trans (by simpa [hφ0 (-1) le_rfl] using hmono ht.1), (hmono ht.2).trans_le hφ1⟩
  let C := H.cylinder hf
  obtain ⟨m', hm', hmb, -, hmv⟩ := HoledCylinder.exists_isPart_of_timeChange (C := C) hφ hφ'
    (F := stackHole L) (F' := stackHole L) C.contMDiffOn_hole C.contMDiffOn_hole (fun p hp =>
      ⟨⟨by linarith [(h2 p.1 hp.1).1], (h2 p.1 hp.1).2⟩, trivial⟩) (isSquareTimes_timeChange
        hφ.continuous hmono hφL (fun k hk => (H.hole k hk).2) fun p hp => hp.2)
  refine h H rfl hL hf hv hv1 (hj.comp hm' (hmv v hv hv1)) hX m hm fun p hp => ?_
  refine (hmj p hp).mono_right ?_
  rintro _ ⟨x, -, rfl⟩
  refine ⟨m' x, (congrArg (· ∈ Ioo (0 : ℝ) 1 ×ˢ univ) (hmb x)).mpr ⟨h2 _ ?_, trivial⟩, rfl⟩
  exact (HoledCylinder.base_mem x).1.1

end FurtherProofs.PropertyP
