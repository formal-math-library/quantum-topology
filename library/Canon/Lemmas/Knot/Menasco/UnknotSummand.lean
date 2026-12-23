/-
An unknotted summand of a connected sum of links may be dropped.
-/
import Canon.Knot.PrimeLink
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.TrivialLink

/-!
# Trivial summands of connected sums of links

A capped family of knots glues with the component of a link that crosses the plane, the other
components staying fixed on their side.  So a connected sum of the trivial knot and a link is the
link, with its components renumbered; by the half turn that exchanges the sides this holds for
either summand.

## Main results

* `Knot.Link.IsConnectedSum.exists_isotopicB_sublink_of_unknot_left`;
* `Knot.Link.IsConnectedSum.comm_links`;
* `Knot.Link.isotopicB_unknot_of_unorientedEquivalent`.
-/

open scoped Manifold ContDiff

namespace Knot

open SumUnique

variable {n n₁ n₂ : ℕ}

/-- A knot that is trivial up to orientation is trivial. -/
theorem Link.isotopicB_unknot_of_unorientedEquivalent
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.UnorientedEquivalent (trivialLink 1)) : K.IsotopicB unknot := by
  obtain ⟨σ, ε, h⟩ := h
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  have h' := h.trans trivialLink_one_isotopic_unknot
  rw [Link.reindex_one] at h'
  cases hε : ε 0
  · rwa [show ε = fun _ => false from funext fun i => by rw [Subsingleton.elim i 0, hε],
      Link.reorient_false] at h'
  · rw [show ε = fun _ => true from funext fun i => by rw [Subsingleton.elim i 0, hε]] at h'
    have h'' : K.reverse.reverse.IsotopicB unknot.reverse := h'.reverse
    rw [Link.reverse_reverse] at h''
    exact h''.trans unknot_isotopic_reverse.symm

/-- A capped family glues with a component of a link that is left-capped, the other components
lying in the half-space `x > 0`. -/
theorem SumUnique.CapIsotopic.exists_linkSum {k k' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : CapIsotopic k k') (W S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (hW : IsLeftCapped (W i)) (hoff : ∀ j, j ≠ i → ∀ t, 0 < W j t 0)
    (hS : ∀ j t, S j t = if j = i ∧ Real.cos t ≤ 0 then k t else W j t) :
    ∃ S' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ j t, S' j t = if j = i ∧ Real.cos t ≤ 0 then k' t else W j t) ∧ S.IsotopicB S' := by
  obtain ⟨Γ, c, hc, hΓ, hper, hderiv, hinj, hcap, hrest, rfl, rfl⟩ := h
  obtain ⟨c₂, hc₂, hcap₂, hrest₂⟩ := hW
  let G : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u j t =>
    if j = i ∧ Real.cos t ≤ 0 then Γ u t else W j t
  have hoff' : ∀ u j, j ≠ i → G u j = W j := fun u j hj => funext fun t =>
    if_neg fun h => hj h.1
  -- the glued component at each time
  have hknot : ∀ u, ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, K 0 t = G u i t := by
    intro u
    obtain ⟨K, -, hK, -⟩ := exists_isotopic_of_capped_families (fun _ => Γ u) (fun _ => W i) hc hc₂
      (hΓ.comp (contDiff_const.prodMk contDiff_snd)) ((W.contDiff i).comp contDiff_snd)
      (fun _ _ => hper u) (fun _ _ => W.periodic i) (fun _ _ => hcap u) (fun _ _ => hcap₂)
      (fun _ _ => hrest u) (fun _ _ => hrest₂)
      (fun _ _ t _ => hderiv u t) (fun _ _ t _ => W.deriv_ne_zero i t)
      (fun _ _ s t _ _ h => hinj u s t h) (fun _ _ s t _ _ h => (W.injective h).2)
    exact ⟨K, fun t => by simp [G, hK t]⟩
  choose K hK using hknot
  have hKi : ∀ u, K u 0 = G u i := fun u => funext (hK u)
  have hside : ∀ u t, 0 < G u i t 0 → G u i t = W i t := fun u t ht => by
    by_cases hct : Real.cos t ≤ 0
    · refine absurd ht (not_lt.2 ?_)
      rw [show G u i t = Γ u t from if_pos ⟨rfl, hct⟩]
      rcases hct.lt_or_eq with h0 | h0
      · exact (hrest u t h0).le
      · rw [hcap u t (h0 ▸ hc)]
        exact h0.le
    · exact if_neg fun h => hct h.2
  have hjoint : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 j p.2 := fun j => by
    by_cases hj : j = i
    · subst hj
      refine contDiff_iff_contDiffAt.2 fun p => ?_
      rcases lt_or_ge (Real.cos p.2) c₂ with hp | hp
      · have hopen : IsOpen {q : ℝ × ℝ | Real.cos q.2 < c₂} :=
          isOpen_lt (Real.continuous_cos.comp continuous_snd) continuous_const
        refine hΓ.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hp] with q hq
        by_cases hct : Real.cos q.2 ≤ 0
        · exact if_pos ⟨rfl, hct⟩
        · show G q.1 j q.2 = _
          rw [show G q.1 j q.2 = W j q.2 from if_neg fun h => hct h.2, hcap₂ _ hq,
            hcap q.1 q.2 (hc.trans (not_le.1 hct))]
          rfl
      · have hopen : IsOpen {q : ℝ × ℝ | 0 < Real.cos q.2} :=
          isOpen_lt continuous_const (Real.continuous_cos.comp continuous_snd)
        refine ((W.contDiff j).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds (hc₂.trans_le hp)] with q hq
        exact if_neg fun h => not_lt.2 h.2 hq
    · simp only [hoff' _ j hj]
      exact (W.contDiff j).comp contDiff_snd
  have hperG : ∀ u j, Function.Periodic (G u j) (2 * Real.pi) := fun u j => by
    by_cases hj : j = i
    · rw [hj, ← hKi]; exact (K u).periodic 0
    · rw [hoff' u j hj]; exact W.periodic j
  have hderG : ∀ u j t, deriv (G u j) t ≠ 0 := fun u j t => by
    by_cases hj : j = i
    · rw [hj, ← hKi]; exact (K u).deriv_ne_zero 0 t
    · rw [hoff' u j hj]; exact W.deriv_ne_zero j t
  have hinjG : ∀ u j j' s t, G u j s = G u j' t →
      j = j' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
    intro u j j' s t hst
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj hj'
      rw [← hKi] at hst
      exact ⟨rfl, ((K u).injective hst).2⟩
    · subst hj
      rw [hoff' u j' hj'] at hst
      rw [hside u s (hst ▸ hoff j' hj' t)] at hst
      exact W.injective hst
    · subst hj'
      rw [hoff' u j hj] at hst
      rw [hside u t (hst ▸ hoff j hj s)] at hst
      exact W.injective hst
    · rw [hoff' u j hj, hoff' u j' hj'] at hst
      exact W.injective hst
  refine ⟨Link.ofContDiff (G 1) (fun j => (hjoint j).comp (contDiff_const.prodMk contDiff_id))
    (hperG 1) (hderG 1) (hinjG 1), fun j t => rfl, ?_⟩
  exact Link.isotopic_of_curveFamily S _ G hjoint (fun u _ => hperG u) (fun u _ => hderG u)
    (fun u _ => hinjG u) (fun j t => (hS j t).symm) fun j t => rfl

namespace Link

/-- The connected sum of the trivial knot and a link is the link, renumbered. -/
theorem IsConnectedSum.exists_isotopicB_sublink_of_unknot_left
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L₁.IsConnectedSum L₂ L)
    (hu : L₁.IsotopicB unknot) :
    ∃ σ : Fin n ≃ Fin n₂, L.IsotopicB (L₂.sublink σ.toEmbedding) := by
  classical
  obtain ⟨l₁, l₂, l, i₁, i₂, i, h₁, h₂, hl, hsum, -, hr, hall⟩ := h
  obtain rfl : i₁ = 0 := Subsingleton.elim _ _
  have hall' : ∀ j', j' ≠ i → ∃ j, j ≠ i₂ ∧ l₂ j = l j' := fun j' hj' =>
    (hall j' hj').resolve_left fun ⟨j, hj, _⟩ => hj (Subsingleton.elim _ _)
  choose σ₀ hσ₀ using hall'
  let σ : Fin n → Fin n₂ := fun j => if hj : j = i then i₂ else σ₀ j hj
  have hσi : σ i = i₂ := dif_pos rfl
  have hσn : ∀ j, j ≠ i → σ j ≠ i₂ ∧ l₂ (σ j) = l j := fun j hj => by
    rw [show σ j = σ₀ j hj from dif_neg hj]; exact hσ₀ j hj
  have hσ : Function.Bijective σ := by
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha, hσi] at hab; exact absurd hab.symm (hσn b hb).1
      · rw [hb, hσi] at hab; exact absurd hab (hσn a ha).1
      · exact (l.injective (i := a) (j := b) (s := 0) (t := 0)
          (by rw [← (hσn a ha).2, ← (hσn b hb).2, hab])).1
    · by_cases hj : j = i₂
      · exact ⟨i, hσi.trans hj.symm⟩
      · obtain ⟨-, j', hj', hlj⟩ := hr j hj
        refine ⟨j', (l₂.injective (i := σ j') (j := j) (s := 0) (t := 0) ?_).1⟩
        rw [(hσn j' hj').2, hlj]
  let e := Equiv.ofBijective σ hσ
  refine ⟨e, hl.symm.trans (IsotopicB.trans ?_ (h₂.sublink e.toEmbedding))⟩
  let W := l₂.sublink e.toEmbedding
  have hWi : W i = l₂ i₂ := funext fun t => by show l₂ (σ i) t = _; rw [hσi]
  have hW : IsLeftCapped (W i) := by rw [hWi]; exact hsum.2.1
  have hoff : ∀ j, j ≠ i → ∀ t, 0 < W j t 0 := fun j hj t => (hr _ (hσn j hj).1).1 t
  have hu0 : IsRightCapped (unknot 0) :=
    ⟨-1, by norm_num, fun t _ => rfl, fun t ht => ht⟩
  have hS : ∀ j t, l j t = if j = i ∧ Real.cos t ≤ 0 then l₁ 0 t else W j t := fun j t => by
    split_ifs with hjt
    · rw [hjt.1]; exact hsum.2.2.2 t hjt.2
    · by_cases hj : j = i
      · subst hj
        rw [hWi]
        exact hsum.2.2.1 t (not_le.1 fun hh => hjt ⟨rfl, hh⟩).le
      · exact (congrFun (hσn j hj).2 t).symm
  obtain ⟨G₁, G₂, c1, c2, c3⟩ := exists_capIsotopic_chain l₁ unknot (h₁.trans hu) hsum.1 hu0
  have hWc : ∀ j t, W j t = if j = i ∧ Real.cos t ≤ 0 then unknot 0 t else W j t := fun j t => by
    split_ifs with hjt
    · obtain ⟨c₂, hc₂, hcap₂, -⟩ := hW
      rw [hjt.1]
      exact hcap₂ t (hjt.2.trans_lt hc₂)
    · rfl
  obtain ⟨S₁, hS₁, e₁⟩ := c1.exists_linkSum W l i hW hoff hS
  obtain ⟨S₂, hS₂, e₂⟩ := c2.exists_linkSum W S₁ i hW hoff hS₁
  obtain ⟨S₂', hS₂', e₃⟩ := c3.exists_linkSum W W i hW hoff hWc
  have he : S₂ = S₂' := Link.ext fun j t => by rw [hS₂, hS₂']
  exact e₁.trans (e₂.trans (he ▸ e₃.symm))

/-- The half turn exchanges the summands of a connected sum of links. -/
theorem IsConnectedSum.comm_links
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L₁.IsConnectedSum L₂ L) :
    L₂.IsConnectedSum L₁ L := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, h₁, h₂, hl, hsum, hl', hr, hall⟩ := h
  have hswap : ∀ {m : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (j : Fin m) (t : ℝ),
      K.swapSides j t 0 = -(K j (t + Real.pi) 0) := fun K j t => by
    rw [swapSides_apply, Knot.rotZ_apply]
    simp
  have hcongr : ∀ {a b : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
      {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {x : Fin a} {y : Fin b},
      K x = K' y → K.swapSides x = K'.swapSides y := fun {_ _ K K' x y} hxy => funext fun t => by
    rw [swapSides_apply, swapSides_apply, hxy]
  refine ⟨l₂.swapSides, l₁.swapSides, l.swapSides, i₂, i₁, i, l₂.isotopic_swapSides.trans h₂,
    l₁.isotopic_swapSides.trans h₁, l.isotopic_swapSides.trans hl, ?_,
    fun j hj => ⟨fun t => ?_, ?_⟩, fun j hj => ⟨fun t => ?_, ?_⟩, fun j hj => ?_⟩
  · exact hsum.swap
  · rw [hswap]; linarith [(hr j hj).1 (t + Real.pi)]
  · exact (hr j hj).2.imp fun j' h' => ⟨h'.1, hcongr h'.2⟩
  · rw [hswap]; linarith [(hl' j hj).1 (t + Real.pi)]
  · exact (hl' j hj).2.imp fun j' h' => ⟨h'.1, hcongr h'.2⟩
  · rcases hall j hj with ⟨j', h1, h2⟩ | ⟨j', h1, h2⟩
    · exact .inr ⟨j', h1, hcongr h2⟩
    · exact .inl ⟨j', h1, hcongr h2⟩

end Link

end Knot
