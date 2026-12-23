/-
The rotation and twist numbers of a framed Heegaard diagram do not depend on the function of the
Heegaard surface nor on the parameters of the crossings.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold3.CodeUnique

/-!
# Towards the uniqueness of the integers of a framed Heegaard diagram

`Kuperberg.IsFramedHeegaardCode` hides a function `h` whose two sides are the handlebodies and,
for every crossing, the two circles through it and the angles at which they pass it. This file
shows that these choices are forced, as far as the integers of the diagram see them.

## Main results

* `Kuperberg.exists_pos_smul_of_hasMFDerivAt`: two functions with the same two closed sides have
  positively proportional differentials at the points of their common zero set where neither
  differential vanishes. So the direction of the normal of the Heegaard surface, in frame
  coordinates, does not depend on the function.
* `Kuperberg.eq_of_continuousOn_of_forall_exists_intCast`: a continuous function with integer
  values on an interval is constant.
* `Kuperberg.eq_of_pairwise_lt_of_pairwise_lt`: a list which is strictly increasing for two real
  functions, with the values of the second among those of the first, has the same values for
  both.
* `Kuperberg.crossing_data_eq`: in a code of a Heegaard diagram the circles and the angles of
  the crossings are determined by the lists of the code.
* `Kuperberg.exists_isHeegaardCode_of_isFramedHeegaardCode`: the lists of a framed Heegaard
  diagram form a code of the diagram.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-- Two functions on a manifold modelled on a normed space with the same closed sides,
`{f ≤ 0} = {f' ≤ 0}` and `{0 ≤ f} = {0 ≤ f'}`, have positively proportional differentials at a
point of their common zero set where both differentials are nonzero. -/
theorem exists_pos_smul_of_hasMFDerivAt {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {f f' : M → ℝ} {p : M} {L L' : E →L[ℝ] ℝ}
    (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p L) (hf' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f' p L')
    (h1 : {q | f q ≤ 0} = {q | f' q ≤ 0}) (h2 : {q | 0 ≤ f q} = {q | 0 ≤ f' q}) (hp : f p = 0)
    (hd : L ≠ 0) (hd' : L' ≠ 0) : ∃ r : ℝ, 0 < r ∧ L' = r • L := by
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  have hsymm : φ.symm (φ p) = p := φ.left_inv (mem_extChartAt_source p)
  -- the derivative of a function along a line of the chart
  have key : ∀ (g : M → ℝ) (G : E →L[ℝ] ℝ), HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g p G → ∀ v : E,
      HasDerivAt (fun t : ℝ => g (φ.symm (φ p + t • v))) (G v) 0 := by
    intro g G hg v
    have a0 : HasFDerivWithinAt (𝕜 := ℝ) (E := E) (F := ℝ)
        (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) p g) G (range 𝓘(ℝ, E)) (φ p) := hg.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at a0
    have a1 : HasFDerivAt (fun y : E => g (φ.symm y)) G (φ p) := a0
    have a2 : HasDerivAt (fun t : ℝ => φ p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ p)
    exact a1.comp_hasDerivAt_of_eq (0 : ℝ) a2 (by simp)
  have hp' : f' p = 0 := by
    have a1 : p ∈ {q | f' q ≤ 0} := h1 ▸ (show f p ≤ 0 from hp.le)
    have a2 : p ∈ {q | 0 ≤ f' q} := h2 ▸ (show 0 ≤ f p from hp.ge)
    exact le_antisymm a1 a2
  have hneg : ∀ q, f q < 0 → f' q < 0 := by
    intro q hq
    have a2 : q ∉ {q | 0 ≤ f' q} := fun hmem => by
      have : q ∈ {q | 0 ≤ f q} := h2.symm ▸ hmem
      exact absurd this (not_le.2 hq)
    exact lt_of_not_ge a2
  -- a direction along which `f` decreases is one along which `f'` does not increase
  have hle : ∀ v : E, L v < 0 → L' v ≤ 0 := by
    intro v hv
    have d := (key f L hf v).tendsto_slope_zero_right
    have d' := (key f' L' hf' v).tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero, hsymm, hp, hp', sub_zero, smul_eq_mul] at d d'
    have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * f (φ.symm (φ p + t • v)) < 0 :=
      d.eventually (gt_mem_nhds hv)
    refine le_of_tendsto d' ?_
    filter_upwards [e1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have : f (φ.symm (φ p + t • v)) < 0 := by
      by_contra hcon
      exact absurd ht (not_lt.2 (mul_nonneg (inv_nonneg.2 ht0'.le) (not_lt.1 hcon)))
    exact (mul_neg_of_pos_of_neg (inv_pos.2 ht0') (hneg _ this)).le
  obtain ⟨w, hw⟩ : ∃ w : E, L w < 0 := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra hcon
      exact hd (ContinuousLinearMap.ext fun v => by simpa using not_exists.1 hcon v)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨v, hlt⟩
    · exact ⟨-v, by rw [map_neg]; linarith⟩
  have hker : ∀ v : E, L v = 0 → L' v = 0 := by
    have aux : ∀ v : E, L v = 0 → L' v ≤ 0 := by
      intro v hv
      have a1 : ∀ ε : ℝ, 0 < ε → L' v + ε * L' w ≤ 0 := fun ε hε => by
        have := hle (v + ε • w) (by
          rw [map_add, map_smul, hv, zero_add, smul_eq_mul]
          exact mul_neg_of_pos_of_neg hε hw)
        simpa using this
      have ht : Tendsto (fun ε : ℝ => L' v + ε * L' w) (𝓝[>] 0) (𝓝 (L' v + 0 * L' w)) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have := le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => a1 ε hε)
      simpa using this
    intro v hv
    have a2 := aux (-v) (by rw [map_neg, hv, neg_zero])
    rw [map_neg] at a2
    exact le_antisymm (aux v hv) (by linarith)
  have hall : ∀ v : E, L' v = L' w / L w * L v := by
    intro v
    have a1 := hker (v - (L v / L w) • w) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw.ne, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at a1
    rw [a1]
    field_simp
  have h0 : 0 ≤ L' w / L w := div_nonneg_of_nonpos (hle w hw) hw.le
  refine ⟨L' w / L w, ?_, ContinuousLinearMap.ext fun v => by simpa using hall v⟩
  rcases h0.eq_or_lt with h0 | h0
  · exfalso
    apply hd'
    ext v
    have := hall v
    rw [← h0, zero_mul] at this
    simpa using this
  · exact h0

/-- A real function which is continuous on an interval and takes integer values there is
constant on the interval. -/
theorem eq_of_continuousOn_of_forall_exists_intCast {b : ℝ → ℝ} {S : Set ℝ} [S.OrdConnected]
    (hb : ContinuousOn b S) (h : ∀ s ∈ S, ∃ n : ℤ, b s = n) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    b s = b t := by
  by_contra hne
  obtain ⟨n, hn⟩ := h s hs
  obtain ⟨m, hm⟩ := h t ht
  have hnm : n ≠ m := by
    rintro rfl
    exact hne (hn.trans hm.symm)
  have hsub : uIcc s t ⊆ S := Set.OrdConnected.uIcc_subset ‹_› hs ht
  have hmem : ((min n m : ℤ) : ℝ) + 1 / 2 ∈ uIcc (b s) (b t) := by
    rw [hn, hm, mem_uIcc]
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · left
      rw [min_eq_left hlt.le]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      constructor <;> linarith
    · right
      rw [min_eq_right hlt.le]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      constructor <;> linarith
  obtain ⟨r, hr, hbr⟩ := intermediate_value_uIcc (hb.mono hsub) hmem
  obtain ⟨j, hj⟩ := h r (hsub hr)
  rw [hj] at hbr
  have h2 : (2 * j : ℝ) = 2 * (min n m : ℤ) + 1 := by linarith
  have h3 : 2 * j = 2 * min n m + 1 := by exact_mod_cast h2
  omega

/-- A list which is strictly increasing for two real functions `a` and `b`, every value of `b`
on the list being a value of `a` on the list: the two functions agree on the list. -/
theorem eq_of_pairwise_lt_of_pairwise_lt {X : Type*} {l : List X} {a b : X → ℝ}
    (ha : l.Pairwise fun x y => a x < a y) (hb : l.Pairwise fun x y => b x < b y)
    (hsub : ∀ x ∈ l, ∃ y ∈ l, b x = a y) : ∀ x ∈ l, b x = a x := by
  have ha' : (l.map a).Pairwise (· < ·) := List.pairwise_map.2 ha
  have hb' : (l.map b).Pairwise (· < ·) := List.pairwise_map.2 hb
  have hnd : (l.map b).Nodup := hb'.imp ne_of_lt
  have hss : l.map b ⊆ l.map a := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨y, hy, e⟩ := hsub x hx
    exact List.mem_map.2 ⟨y, hy, e.symm⟩
  have hperm : (l.map b).Perm (l.map a) :=
    (List.subperm_of_subset hnd hss).perm_of_length_le (by simp)
  have heq : l.map b = l.map a :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h2 (lt_asymm h1)) hb' ha' hperm
  exact List.map_inj_left.1 heq

/-- In a code of a Heegaard diagram the circles and the angles of the crossings are determined
by the lists. Let `i₀`, `j₀`, `s₀`, `t₀` be the circles and the angles of the crossings of a
code with the lists `lower` and `upper`. If every label `x` also lies in the lists of a lower
circle `α (i x)` and an upper circle `β (j x)` which meet at the angles `s x` and `u x`,
strictly between `0` and `2π`, and every list of a lower circle is increasing for `s`, then
`i = i₀`, `j = j₀`, `s = s₀` and `u = t₀`. -/
theorem crossing_data_eq {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X}
    (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ α β) {i₀ j₀ : X → Fin g} {s₀ t₀ : X → ℝ}
    (hst : ∀ x, s₀ x ∈ Ioo 0 (2 * π) ∧ t₀ x ∈ Ioo 0 (2 * π))
    (heq : ∀ x, α (i₀ x) (Circle.exp (s₀ x)) = β (j₀ x) (Circle.exp (t₀ x)))
    (hsurj : ∀ i₁ j₁ z w, α i₁ z = β j₁ w → ∃ x, α (i₀ x) (Circle.exp (s₀ x)) = α i₁ z)
    (hlow : ∀ i₁, (lower i₁).Pairwise (fun x y => s₀ x < s₀ y) ∧ ∀ x, x ∈ lower i₁ ↔ i₀ x = i₁)
    (hup : ∀ j₁ x, x ∈ upper j₁ ↔ j₀ x = j₁) {i j : X → Fin g} {s u : X → ℝ}
    (hs : ∀ i₁, (lower i₁).Pairwise fun x y => s x < s y)
    (hx : ∀ x, x ∈ lower (i x) ∧ x ∈ upper (j x) ∧ s x ∈ Ioo 0 (2 * π) ∧ u x ∈ Ioo 0 (2 * π) ∧
      α (i x) (Circle.exp (s x)) = β (j x) (Circle.exp (u x))) (x : X) :
    i x = i₀ x ∧ j x = j₀ x ∧ s x = s₀ x ∧ u x = t₀ x := by
  have hexp : ∀ {a b : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) →
      Circle.exp a = Circle.exp b → a = b := fun {a b} ha hb hab =>
    Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith) (Ioo_subset_Ico_self ha)
      (Ioo_subset_Ico_self hb) hab
  have hi : ∀ x, i x = i₀ x := fun x => (((hlow (i x)).2 x).1 (hx x).1).symm
  have hj : ∀ x, j x = j₀ x := fun x => ((hup (j x) x).1 (hx x).2.1).symm
  have hs' : ∀ x, s x = s₀ x := by
    intro x
    refine eq_of_pairwise_lt_of_pairwise_lt (hlow (i₀ x)).1 (hs (i₀ x)) (fun x' hx' => ?_) x
      (((hlow (i₀ x)).2 x).2 rfl)
    have e1 : i₀ x' = i₀ x := ((hlow (i₀ x)).2 x').1 hx'
    obtain ⟨y, hy⟩ := hsurj (i x') (j x') _ _ (hx x').2.2.2.2
    have e2 : i₀ y = i x' := by
      by_contra hne
      exact Set.disjoint_left.1 (hd.lower_disjoint hne) (mem_range_self (Circle.exp (s₀ y)))
        ⟨Circle.exp (s x'), hy.symm⟩
    rw [e2] at hy
    have e3 : s₀ y = s x' :=
      hexp (hst y).1 (hx x').2.2.1 ((hd.lower_isEmbedding (i x')).injective hy)
    exact ⟨y, ((hlow (i₀ x)).2 y).2 (by rw [e2, hi x', e1]), e3.symm⟩
  refine ⟨hi x, hj x, hs' x, ?_⟩
  have e0 := (hx x).2.2.2.2
  rw [hi x, hj x, hs' x] at e0
  have e1 : β (j₀ x) (Circle.exp (t₀ x)) = β (j₀ x) (Circle.exp (u x)) := (heq x).symm.trans e0
  exact (hexp (hst x).2 (hx x).2.2.2.1 ((hd.upper_isEmbedding (j₀ x)).injective e1)).symm

/-- The lists of crossings of a framed Heegaard diagram form a code of the Heegaard diagram, for
some signs of the crossings: the conditions which `Kuperberg.IsFramedHeegaardCode` puts on the
positions of the crossings are those of `Manifold3.IsHeegaardCode`. -/
theorem exists_isHeegaardCode_of_isFramedHeegaardCode {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    ∃ ε : X → ℤˣ, Manifold3.IsHeegaardCode o H₁ H₂ α β (fun i => (lower i).2)
      (fun j => (upper j).2) ε := by
  obtain ⟨-, hd, f, -, -, -, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, -, -,
    ⟨ε, i, j, s, u, hx, hinj, hsurj, hlow, hup⟩, -⟩ := h
  refine ⟨ε, hd, i, j, s, u, fun x => ?_, fun x => (hx x).2.1, hinj, hsurj, hlow, hup⟩
  obtain ⟨⟨p, ⟨hs, -⟩, ⟨hu, -⟩⟩, -⟩ := hx x
  exact ⟨hs, hu⟩

end Kuperberg
