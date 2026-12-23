/-
The linking number of two band sums.
-/
import Canon.Lemmas.Kirby.SlideLink
import Canon.Lemmas.Kirby.SlideLinking
import Canon.Lemmas.Knot.TubeCurvePair

/-!
# The linking number of a band sum with a band sum of push-offs

Let `T` be a tube of a link, let `K` be a band sum of the component `i` and the parallel
`t ↦ T j (t, 1)` of a component `j ≠ i`, and let `K'` be a band sum of two curves of the tube, one
beside the component `i` and one beside the component `j`, along a second band.  If `K'` misses the
first band and the second band misses the component `i` and the parallel of `j`, the linking number
of `K` and `K'` is `n_i + n_j + 2 lk(L_i, L_j)`, where `n_i` and `n_j` are the linking numbers of
the components `i` and `j` with their parallels.

## Main results

* `Kirby.sphereLinkingNumber_bandSum_of_codirected`: linking numbers add under band sums, for
  components of links with any number of components, the band sum running along the two curves
  with positively proportional velocities.
* `Kirby.disjoint_bandSum_pushOff`: a band sum of push-offs is disjoint from the band sum that
  it is pushed off.
* `Kirby.sphereLinkingNumber_bandSum_pushOff`: the linking number of a band sum with a band sum
  of push-offs.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Kirby

/-- **Linking numbers add under band sums**, for components of links of the 3-sphere with any
number of components and a band sum whose velocities point along the two curves.  Let the
component `c` of `L`, the component `c₁` of `L₁` and the component `c₂` of `L₂` be the same curve
`C`.  Let `b` be a smooth map of the plane that is injective on the closed unit square and meets
the component `a₁` of `L₁` and the component `a₂` of `L₂`, two disjoint curves, there exactly in
the edges `{0} × [0, 1]` and `{1} × [0, 1]`.  Let the component `a` of `L` run inside the union of
these two curves and the band, contain both curves except the open edges of the band, and have at
every common point with one of the two curves a velocity that is a positive multiple of the velocity
of that curve.  If `C` misses the band, the linking number of the components `a` and `c` of `L` is
the sum of the linking numbers of `a₁` and `c₁` in `L₁` and of `a₂` and `c₂` in `L₂`. -/
theorem sphereLinkingNumber_bandSum_of_codirected {n n₁ n₂ : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {L₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₂} {a c : Fin n}
    {a₁ c₁ : Fin n₁} {a₂ c₂ : Fin n₂} (hac : a ≠ c) (hac₁ : a₁ ≠ c₁) (hac₂ : a₂ ≠ c₂)
    {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hC₁ : L₁ c₁ = L c)
    (hC₂ : L₂ c₂ = L c) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range (L₁ a₁) ↔ p.1 = 0)
    (hb₂ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range (L₂ a₂) ↔ p.1 = 1)
    (hdisj : Disjoint (range (L₁ a₁)) (range (L₂ a₂)))
    (hsub : range (L a) ⊆ range (L₁ a₁) ∪ b '' Icc 0 1 ∪ range (L₂ a₂))
    (h₁ : range (L₁ a₁) \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L a))
    (h₂ : range (L₂ a₂) \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L a))
    (hc₁ : ∀ s t : ℝ, L a s = L₁ a₁ t → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L a) s (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L₁ a₁) t (1 : ℝ))
    (hc₂ : ∀ s t : ℝ, L a s = L₂ a₂ t → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L a) s (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L₂ a₂) t (1 : ℝ))
    (hCb : ∀ u, L c u ∉ b '' Icc 0 1) :
    L.sphereLinkingNumber a c = L₁.sphereLinkingNumber a₁ c₁ + L₂.sphereLinkingNumber a₂ c₂ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hbC : ContDiff ℝ 1 fun q => (b q : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hb)).of_le (by simp)
  have hb₁' : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range (L₁ a₁) := fun t ht =>
    (hb₁ (0, t) ⟨⟨le_rfl, ht.1⟩, ⟨zero_le_one, ht.2⟩⟩).2 rfl
  have hb₂' : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range (L₂ a₂) := fun t ht =>
    (hb₂ (1, t) ⟨⟨zero_le_one, ht.1⟩, ⟨le_rfl, ht.2⟩⟩).2 rfl
  have hdir : ∀ {n' : ℕ} (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (a' : Fin n'),
      (∀ s t : ℝ, L a s = P a' t →
        ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L a) s (1 : ℝ) =
          r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P a') t (1 : ℝ)) →
      ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
        StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L a (μ t) = P a' (ν t)) →
        μ 0 ≤ μ 1 := by
    intro n' P a' hco μ ν hμ hν hνm h
    exact le_of_comp_eq_of_mfderiv_eq_smul
      (f := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
      (fun x => Manifold.mdifferentiableAt_coe_sphere (n := 3) x) Subtype.val_injective
      (fun x => injective_mvfderiv_subtypeVal_sphere x)
      (fun t => (L.contMDiff a).mdifferentiableAt (by simp))
      (fun t => (P.contMDiff a').mdifferentiableAt (by simp))
      (mfderiv_apply_one_ne_zero P a') hco hμ hν hνm h
  exact sphereLinkingNumber_bandSum_of_ne hac hac₁ hac₂ hC₁ hC₂ hbC hbi hb₁' hb₂' hdisj hsub h₁ h₂
    (hdir L₁ a₁ hc₁) (hdir L₂ a₂ hc₂) hCb

/-- A band sum of push-offs misses the band sum that it is pushed off.  Let `T` be a tube of a
link `L` and `i ≠ j` two of its components.  Let the knot `K` run inside the union of the
component `i`, a band `b` and the parallel `t ↦ T j (t, 1)` of the component `j`, and let the knot
`K'` run inside the union of the push-offs `t ↦ T i (t, w)` and `t ↦ T j (t, z)`, with `w ≠ 0` and
`z ≠ 1`, and a band `b'`.  If `K'` misses the band `b` and the band `b'` misses the component `i`
and the parallel of the component `j`, then `K` and `K'` are disjoint. -/
theorem disjoint_bandSum_pushOff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {i j : Fin n} (hij : i ≠ j) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 1)
    {K K' : Knot.Link (𝓡 3) M 1} {b b' : ℝ × ℝ → M}
    (hsub : range (K 0) ⊆ range (L i) ∪ b '' Icc 0 1 ∪ range (T.parallel j 0))
    (hsub' : range (K' 0) ⊆ range (T.pushOff i w 0) ∪ b' '' Icc 0 1 ∪ range (T.pushOff j z 0))
    (hKb : ∀ u, K' 0 u ∉ b '' Icc 0 1)
    (hb'i : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b' p ∉ range (L i))
    (hb'j : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b' p ∉ range (T.parallel j 0)) :
    Disjoint (range (K 0)) (range (K' 0)) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨u, rfl⟩
  rcases hsub hx with (⟨s, hs⟩ | hb) | ⟨s, hs⟩
  · rcases hsub' ⟨u, rfl⟩ with (⟨t, ht⟩ | ⟨p, hp, hpe⟩) | ⟨t, ht⟩
    · have h : T i (t, w) = T i (s, 0) := by
        rw [T.core]
        exact ht.trans hs.symm
      exact hw (T.injective h).2.1
    · exact hb'i p hp ⟨s, hs.trans hpe.symm⟩
    · have h : T j (t, z) = T i (s, 0) := by
        rw [T.core]
        exact ht.trans hs.symm
      exact hij (T.injective h).1.symm
  · exact hKb u hb
  · rcases hsub' ⟨u, rfl⟩ with (⟨t, ht⟩ | ⟨p, hp, hpe⟩) | ⟨t, ht⟩
    · have h : T i (t, w) = T j (s, 1) := ht.trans hs.symm
      exact hij (T.injective h).1
    · exact hb'j p hp ⟨s, hs.trans hpe.symm⟩
    · have h : T j (t, z) = T j (s, 1) := ht.trans hs.symm
      exact hz (T.injective h).2.1

/-- **The linking number of a band sum with a band sum of push-offs.**  Let `T` be a tube of a
link `L` of the 3-sphere and `i ≠ j` two of its components.  Let the component `0` of a link `P`
with two components be a band sum of the component `i` of `L` and the parallel `t ↦ T j (t, 1)`
of the component `j`, along a band `b`; let the component `1` of `P` be a band sum of the
push-offs `t ↦ T i (t, w)` and `t ↦ T j (t, z)` with `w ≠ 0` and `z ≠ 1`, along a band `b'`.  Both
band sums are given by their properties: the band is a smooth map of the plane, injective on the
closed unit square, that meets the two curves there exactly in its two opposite edges; the sum
runs inside the union of the two curves and the band, contains both curves except the open edges
of the band, and has at every common point with one of the curves a velocity that is a positive
multiple of the velocity of that curve.  If the second band sum misses the first band, and the
second band misses the component `i` and the parallel of the component `j`, then the linking
number of the two band sums is `n_i + n_j + 2 lk(L_i, L_j)`, where `n_i` and `n_j` are the
linking numbers of the components `i` and `j` with their parallels with respect to `T`. -/
theorem sphereLinkingNumber_bandSum_pushOff {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    {i j : Fin n} (hij : i ≠ j) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 1)
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {b b' : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range (L i) ↔ p.1 = 0)
    (hb₂ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ range (T.parallel j 0) ↔ p.1 = 1)
    (hsub : range (P 0) ⊆ range (L i) ∪ b '' Icc 0 1 ∪ range (T.parallel j 0))
    (h₁ : range (L i) \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range (P 0))
    (h₂ : range (T.parallel j 0) \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range (P 0))
    (hc₁ : ∀ s t : ℝ, P 0 s = L i t → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ))
    (hc₂ : ∀ s t : ℝ, P 0 s = T.parallel j 0 t → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    (hb' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b') (hbi' : InjOn b' (Icc 0 1))
    (hb₁' : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b' p ∈ range (T.pushOff i w 0) ↔ p.1 = 0)
    (hb₂' : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b' p ∈ range (T.pushOff j z 0) ↔ p.1 = 1)
    (hsub' : range (P 1) ⊆ range (T.pushOff i w 0) ∪ b' '' Icc 0 1 ∪ range (T.pushOff j z 0))
    (h₁' : range (T.pushOff i w 0) \ b' '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range (P 1))
    (h₂' : range (T.pushOff j z 0) \ b' '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range (P 1))
    (hc₁' : ∀ s t : ℝ, P 1 s = T.pushOff i w 0 t → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff i w 0) t (1 : ℝ))
    (hc₂' : ∀ s t : ℝ, P 1 s = T.pushOff j z 0 t → ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff j z 0) t (1 : ℝ))
    (hPb : ∀ u, P 1 u ∉ b '' Icc 0 1)
    (hb'i : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b' p ∉ range (L i))
    (hb'j : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b' p ∉ range (T.parallel j 0)) :
    P.sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 + (T.corePair j).sphereLinkingNumber 0 1 +
        2 * L.sphereLinkingNumber i j := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  -- the second band sum misses the component `i` and the parallel of the component `j`
  have hPi : ∀ k : Fin 2, k ≠ 0 → ∀ s t, (L.component i) 0 s ≠ P k t := by
    intro k hk s t hst
    obtain rfl : k = 1 := by omega
    rcases hsub' ⟨t, rfl⟩ with (⟨u, hu⟩ | ⟨p, hp, hpe⟩) | ⟨u, hu⟩
    · have h : T i (u, w) = T i (s, 0) := by
        rw [T.core]
        exact hu.trans hst.symm
      exact hw (T.injective h).2.1
    · exact hb'i p hp ⟨s, hst.trans hpe.symm⟩
    · have h : T j (u, z) = T i (s, 0) := by
        rw [T.core]
        exact hu.trans hst.symm
      exact hij (T.injective h).1.symm
  have hPj : ∀ k : Fin 2, k ≠ 0 → ∀ s t, (T.parallel j) 0 s ≠ P k t := by
    intro k hk s t hst
    obtain rfl : k = 1 := by omega
    rcases hsub' ⟨t, rfl⟩ with (⟨u, hu⟩ | ⟨p, hp, hpe⟩) | ⟨u, hu⟩
    · have h : T i (u, w) = T j (s, 1) := hu.trans hst.symm
      exact hij (T.injective h).1
    · exact hb'j p hp ⟨s, hst.trans hpe.symm⟩
    · have h : T j (u, z) = T j (s, 1) := hu.trans hst.symm
      exact hz (T.injective h).2.1
  set Q₁ := P.replaceComponent 0 (L.component i) hPi with hQ₁
  set Q₂ := P.replaceComponent 0 (T.parallel j) hPj with hQ₂
  have hQ₁0 : Q₁ 0 = L i := P.replaceComponent_self 0 (L.component i) hPi
  have hQ₁1 : Q₁ 1 = P 1 := P.replaceComponent_of_ne (L.component i) hPi h10
  have hQ₂0 : Q₂ 0 = T.parallel j 0 := P.replaceComponent_self 0 (T.parallel j) hPj
  have hQ₂1 : Q₂ 1 = P 1 := P.replaceComponent_of_ne (T.parallel j) hPj h10
  -- the first band sum: its linking number with the second is a sum of two
  have hdisj : Disjoint (range (L i)) (range (T.parallel j 0)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact T.parallel_ne j i t s ht
  have step₁ : P.sphereLinkingNumber 0 1 =
      Q₁.sphereLinkingNumber 0 1 + Q₂.sphereLinkingNumber 0 1 :=
    sphereLinkingNumber_bandSum_of_codirected (L := P) (L₁ := Q₁) (L₂ := Q₂) h01 h01 h01 hQ₁1 hQ₂1
      hb hbi (by rw [hQ₁0]; exact hb₁) (by rw [hQ₂0]; exact hb₂) (by rw [hQ₁0, hQ₂0]; exact hdisj)
      (by rw [hQ₁0, hQ₂0]; exact hsub) (by rw [hQ₁0]; exact h₁) (by rw [hQ₂0]; exact h₂)
      (by rw [hQ₁0]; exact hc₁) (by rw [hQ₂0]; exact hc₂) hPb
  -- the two push-offs are disjoint
  have hdisj' : Disjoint (range (T.pushOff i w 0)) (range (T.pushOff j z 0)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have h : T j (t, z) = T i (s, w) := ht
    exact hij (T.injective h).1.symm
  -- the component `i` and the second band sum
  have hA₀ : (T.curvePair i i 0 w (Or.inr (Ne.symm hw))) 0 = Q₁ 0 := by
    rw [hQ₁0]
    funext t
    rw [Knot.Tube.curvePair_zero, T.core]
  have hB₀ : (T.curvePair i j 0 z (Or.inl hij)) 0 = Q₁ 0 := by
    rw [hQ₁0]
    funext t
    rw [Knot.Tube.curvePair_zero, T.core]
  have step₂ : Q₁.sphereLinkingNumber 1 0 =
      (T.curvePair i i 0 w (Or.inr (Ne.symm hw))).sphereLinkingNumber 1 0 +
        (T.curvePair i j 0 z (Or.inl hij)).sphereLinkingNumber 1 0 :=
    sphereLinkingNumber_bandSum_of_codirected (L := Q₁)
      (L₁ := T.curvePair i i 0 w (Or.inr (Ne.symm hw))) (L₂ := T.curvePair i j 0 z (Or.inl hij))
      h10 h10 h10 hA₀ hB₀ hb' hbi' hb₁' hb₂'
      hdisj' (by rw [hQ₁1]; exact hsub') (by rw [hQ₁1]; exact h₁') (by rw [hQ₁1]; exact h₂')
      (by rw [hQ₁1]; exact hc₁') (by rw [hQ₁1]; exact hc₂')
      (by
        rw [hQ₁0]
        rintro u ⟨p, hp, hpe⟩
        exact hb'i p hp ⟨u, hpe.symm⟩)
  -- the parallel of the component `j` and the second band sum
  have hC₀ : (T.curvePair j i 1 w (Or.inl (Ne.symm hij))) 0 = Q₂ 0 := by
    rw [hQ₂0]
    rfl
  have hD₀ : (T.curvePair j j 1 z (Or.inr (Ne.symm hz))) 0 = Q₂ 0 := by
    rw [hQ₂0]
    rfl
  have step₃ : Q₂.sphereLinkingNumber 1 0 =
      (T.curvePair j i 1 w (Or.inl (Ne.symm hij))).sphereLinkingNumber 1 0 +
        (T.curvePair j j 1 z (Or.inr (Ne.symm hz))).sphereLinkingNumber 1 0 :=
    sphereLinkingNumber_bandSum_of_codirected (L := Q₂)
      (L₁ := T.curvePair j i 1 w (Or.inl (Ne.symm hij)))
      (L₂ := T.curvePair j j 1 z (Or.inr (Ne.symm hz)))
      h10 h10 h10 hC₀ hD₀ hb' hbi' hb₁' hb₂'
      hdisj' (by rw [hQ₂1]; exact hsub') (by rw [hQ₂1]; exact h₁') (by rw [hQ₂1]; exact h₂')
      (by rw [hQ₂1]; exact hc₁') (by rw [hQ₂1]; exact hc₂')
      (by
        rw [hQ₂0]
        rintro u ⟨p, hp, hpe⟩
        exact hb'j p hp ⟨u, hpe.symm⟩)
  rw [step₁, Q₁.sphereLinkingNumber_symm 0 1, Q₂.sphereLinkingNumber_symm 0 1, step₂, step₃,
    Knot.Link.sphereLinkingNumber_symm _ 1 0, Knot.Link.sphereLinkingNumber_symm _ 1 0,
    Knot.Link.sphereLinkingNumber_symm _ 1 0, Knot.Link.sphereLinkingNumber_symm _ 1 0,
    T.sphereLinkingNumber_curvePair_self i (Ne.symm hw),
    T.sphereLinkingNumber_curvePair_of_ne hij 0 z,
    T.sphereLinkingNumber_curvePair_of_ne (Ne.symm hij) 1 w,
    T.sphereLinkingNumber_curvePair_self j (Ne.symm hz), L.sphereLinkingNumber_symm j i]
  ring

end Kirby

end
