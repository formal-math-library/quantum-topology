/-
Prime links with the Jones polynomial of a trivial link.
-/
import Canon.Knot.JonesPolynomial
import Canon.Lemmas.JonesUnknot.FourthRoot
import Canon.Lemmas.JonesUnknot.LinkSum
import Canon.Lemmas.JonesUnknot.SumSymmetry
import Canon.Lemmas.JonesUnknot.UnlinkFactor
import Canon.Lemmas.Knot.GenusSum
import Canon.Lemmas.Knot.GenusZero

/-!
# Prime links with the Jones polynomial of a trivial link

Let `L` be a link with the Jones polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ m` of a trivial link.
This file finds a prime link with this Jones polynomial, from a condition on the linking numbers of
`L` that says that `L` does not come apart when one of its components is left out
(`JonesUnknot.HangsTogether`).

Among the links with this Jones polynomial, such linking numbers and a component with a given Jones
polynomial one takes a link of least total genus.  Let it be a connected sum of two links.  The
components of the two summands, other than the common one, are not linked with each other.  So the
condition leaves two cases.
* One summand is a knot.  Its Jones polynomial is a factor of that of a trivial link, so it is `1`.
  The other summand has the Jones polynomial and the linking numbers that are asked for, and so the
  knot has genus zero, it is trivial.
* One summand has two components, whose linking number is not divisible by `4`.  This does not
  happen, because its Jones polynomial is a factor of that of a trivial link
  (`JonesUnknot.four_dvd_linkingNumber`).

## Main results

* `JonesUnknot.exists_isPrime`: the prime link.
* `JonesUnknot.hangsTogether_of_fan`: an example of linking numbers with the condition.
-/

open scoped Manifold
open LaurentPolynomial Diagram Knot LinkPoly Knot.Link

namespace JonesUnknot

variable {n₁ n₂ n : ℕ} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The Jones polynomial of a link is that of each of its diagrams. -/
theorem jones_eq_jonesPolynomial {P : PD} {o : P.Orientation} (h : P.IsDiagramOf o L) :
    jones P o = L.jonesPolynomial :=
  jones_eq_of_isDiagramOf h (PD.exists_isDiagramOf_link L).choose_spec.choose_spec

/-- The Jones polynomial of a connected sum of links is the product of the Jones polynomials of
the summands. -/
theorem jonesPolynomial_eq_mul (h : L₁.IsConnectedSum L₂ L) :
    L.jonesPolynomial = L₁.jonesPolynomial * L₂.jonesPolynomial :=
  jones_eq_mul_of_isConnectedSum h (PD.exists_isDiagramOf_link L₁).choose_spec.choose_spec
    (PD.exists_isDiagramOf_link L₂).choose_spec.choose_spec
    (PD.exists_isDiagramOf_link L).choose_spec.choose_spec

/-- Isotopic links have the same Jones polynomial. -/
theorem jonesPolynomial_congr {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : L.jonesPolynomial = L'.jonesPolynomial :=
  jones_eq_of_isDiagramOf_of_isotopic h (PD.exists_isDiagramOf_link L).choose_spec.choose_spec
    (PD.exists_isDiagramOf_link L').choose_spec.choose_spec

/-- If the Jones polynomial of a link of two components is a factor of `(-T - T⁻¹) ^ m`, the
linking number of the components is divisible by `4`. -/
theorem four_dvd_linkingNumber_of_mul_eq {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    {q : ℤ[T;T⁻¹]} {m : ℕ} (hq : M.jonesPolynomial * q = (-T 1 - T (-1)) ^ m) :
    4 ∣ M.linkingNumber 0 1 := by
  classical
  obtain ⟨P, o, h⟩ := PD.exists_isDiagramOf_link M
  have hn : P.numComponentsB = 2 := h.numComponents_eq
  obtain ⟨c, a, i, -, hc, hj⟩ := exists_eq_of_mul_eq hq
  rw [← jones_eq_jonesPolynomial h] at hj
  have h1 := congrArg (eval₂ (Int.castRingHom ℤ) (1 : ℤˣ)) hj
  rw [eval₂_jones, jonesAt_one P o (by omega), hn] at h1
  simp at h1
  have h2 : (0 : ℤ) < 2 ^ i := by positivity
  have hi : (2 : ℤ) ^ i = 2 ^ 1 := by
    rcases hc with rfl | rfl <;> omega
  rw [pow_right_injective₀ (by norm_num) (by norm_num) hi, pow_one] at hj
  exact four_dvd_linkingNumber h hj

/-- A condition on the linking numbers of a link: the components other than a given one `i` hang
together.  For every `i` there is another component `x` with the following property.  A set of
components that contains `x`, but not `i`, and is linked with no component outside other than `i`
consists of all components other than `i`, or it consists of `x` alone and the linking number of
`i` and `x` is not divisible by `4`. -/
def HangsTogether (lk : Fin n → Fin n → ℤ) : Prop :=
  ∀ i, ∃ x, x ≠ i ∧ ∀ S : Set (Fin n), x ∈ S → i ∉ S →
    (∀ a ∈ S, ∀ b, b ∉ S → b ≠ i → lk a b = 0) →
      (∀ y, y ≠ i → y ∈ S) ∨ ((∀ y ∈ S, y = x) ∧ ¬ 4 ∣ lk i x)

/-- **One summand is a knot.**  Let the components of two links be numbered as those of their
connected sum, with the common component `e₁ i₁ = e₂ i₂`, and let the Jones polynomial of the sum be
`(-T - T⁻¹) ^ m`.  If the first link contains the component `e₁ a` that `JonesUnknot.HangsTogether`
provides for the common component, then the second link is a knot. -/
theorem eq_one_of_numbering {m : ℕ}
    (hj : L₁.jonesPolynomial * L₂.jonesPolynomial = (-T 1 - T (-1)) ^ m)
    {lk : Fin n → Fin n → ℤ} {e₁ : Fin n₁ ↪ Fin n} {e₂ : Fin n₂ ↪ Fin n} {i₁ : Fin n₁}
    {i₂ : Fin n₂} (hi : e₁ i₁ = e₂ i₂) (hmeet : ∀ a b, e₁ a = e₂ b → a = i₁ ∧ b = i₂)
    (hcover : ∀ k, (∃ a, e₁ a = k) ∨ ∃ b, e₂ b = k)
    (hlk : ∀ a b, lk (e₁ a) (e₁ b) = L₁.linkingNumber a b)
    (hlk0 : ∀ a b, a ≠ i₁ → b ≠ i₂ → lk (e₁ a) (e₂ b) = 0) {a : Fin n₁} (ha : a ≠ i₁)
    (hS : ∀ S : Set (Fin n), e₁ a ∈ S → e₁ i₁ ∉ S →
      (∀ a ∈ S, ∀ b, b ∉ S → b ≠ e₁ i₁ → lk a b = 0) →
        (∀ y, y ≠ e₁ i₁ → y ∈ S) ∨ ((∀ y ∈ S, y = e₁ a) ∧ ¬ 4 ∣ lk (e₁ i₁) (e₁ a))) :
    n₂ = 1 := by
  have h := hS (e₁ '' {b | b ≠ i₁}) ⟨a, ha, rfl⟩ (fun ⟨b, hb, h⟩ => hb (e₁.injective h)) ?_
  · rcases h with h | ⟨h, h4⟩
    · -- the second link has no component besides the common one
      have h2 : ∀ b, b = i₂ := fun b => by
        by_contra hb
        obtain ⟨c, hc, hcb⟩ := h (e₂ b) fun h => hb (e₂.injective (h.trans hi))
        exact hc (hmeet c b hcb).1
      rw [← Fintype.card_fin n₂, Fintype.card_eq_one_iff]
      exact ⟨i₂, h2⟩
    · -- the first link has two components
      exfalso
      have h2 : ∀ b, b ≠ i₁ → b = a := fun b hb => e₁.injective (h _ ⟨b, hb, rfl⟩)
      obtain rfl : n₁ = 2 := by
        rw [← Fintype.card_fin n₁, ← Finset.card_univ, Finset.card_eq_two]
        refine ⟨i₁, a, ha.symm, Finset.ext fun b => ?_⟩
        simpa using (em (b = i₁)).imp_right (h2 b)
      refine h4 ?_
      rw [hlk]
      have h5 := four_dvd_linkingNumber_of_mul_eq hj
      have h6 : (i₁ = 0 ∧ a = 1) ∨ (i₁ = 1 ∧ a = 0) := by omega
      rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h5
      · rwa [Link.linkingNumber_symm]
  · rintro _ ⟨b, hb, rfl⟩ k hk hki
    rcases hcover k with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact absurd ⟨c, fun h => hki (h ▸ rfl), rfl⟩ hk
    · exact hlk0 b c hb fun h => hki (by rw [h, hi])

/-- **A knot that splits off.**  Let `M` be a connected sum of a link `M₁` and a knot with the Jones
polynomial `1`.  Then `M₁` has the linking numbers of `M`, up to the order of the components, its
components have the Jones polynomials of those of `M`, and the genera of the components of `M` add
up to those of `M₁` and of the knot. -/
theorem exists_equiv_of_isConnectedSum {M M₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hs : M₁.IsConnectedSum K M)
    (hK : K.jonesPolynomial = 1) :
    ∃ e : Fin n ≃ Fin n, (∀ a b, M.linkingNumber (e a) (e b) = M₁.linkingNumber a b) ∧
      (∀ a, (M.component (e a)).jonesPolynomial = (M₁.component a).jonesPolynomial) ∧
      ∑ a, genus (M.component a) = ∑ a, genus (M₁.component a) + genus K := by
  obtain ⟨e₁, e₂, i₁, i₂, hi, -, hcover, hlk, -, -, hiso, -, hsum⟩ :=
    exists_numbering_of_isConnectedSum hs
  have hK' : K.component i₂ = K :=
    Link.ext fun _ _ => congrFun (congrArg K (Subsingleton.elim _ _)) _
  rw [hK'] at hsum
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, ∀ a, e a = e₁ a :=
    ⟨.ofBijective e₁ (Finite.injective_iff_bijective.1 e₁.injective), fun _ => rfl⟩
  simp only [← he] at hlk hiso hsum
  refine ⟨e, hlk, fun a => ?_, ?_⟩
  · by_cases ha : a = i₁
    · subst ha
      obtain ⟨k₁, k₂, k, h₁, h₂, h, hpos⟩ := hsum
      have h := jonesPolynomial_eq_mul (L₁ := M₁.component a) (L₂ := K) (L := M.component (e a))
        ⟨k₁, k₂, k, 0, 0, 0, h₁, h₂, h, hpos, fun j hj => absurd (Subsingleton.elim j 0) hj,
          fun j hj => absurd (Subsingleton.elim j 0) hj,
          fun j hj => absurd (Subsingleton.elim j 0) hj⟩
      rwa [hK, mul_one] at h
    · exact jonesPolynomial_congr (hiso a ha)
  · have h2 : ∀ a ∈ Finset.univ.erase i₁,
        genus (M.component (e a)) = genus (M₁.component a) := fun a ha =>
      genus_eq_of_isotopic (hiso a (Finset.ne_of_mem_erase ha))
    rw [← e.sum_comp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), Finset.sum_congr rfl h2,
      genus_eq_add_of_isConnectedSum hsum,
      ← Finset.add_sum_erase _ (fun a => genus (M₁.component a)) (Finset.mem_univ i₁)]
    ring

/-- The condition on linking numbers does not depend on the order of the components. -/
theorem HangsTogether.of_equiv {lk lk' : Fin n → Fin n → ℤ} (h : HangsTogether lk)
    (e : Fin n ≃ Fin n) (he : ∀ a b, lk (e a) (e b) = lk' a b) : HangsTogether lk' := by
  intro i
  obtain ⟨x, hx, hS⟩ := h (e i)
  refine ⟨e.symm x, fun h => hx (by rw [← h, e.apply_symm_apply]), fun S hxS hiS hlk => ?_⟩
  have h := hS (e '' S) ⟨_, hxS, e.apply_symm_apply x⟩ 
    (fun ⟨a, ha, h⟩ => hiS (e.injective h ▸ ha)) ?_
  · refine h.imp (fun h y hy => ?_) fun h => ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨a, ha, h⟩ := h (e y) fun h => hy (e.injective h)
      exact e.injective h ▸ ha
    · rw [← h.1 (e y) ⟨y, hy, rfl⟩, e.symm_apply_apply]
    · rw [← he, e.apply_symm_apply]
      exact h.2
  · rintro _ ⟨a, ha, rfl⟩ b hb hbi
    rw [← e.apply_symm_apply b, he]
    exact hlk a ha _ (fun h => hb ⟨_, h, e.apply_symm_apply b⟩) fun h => hbi (by
      rw [← h, e.apply_symm_apply])

/-- Linking numbers with the condition: the component `0` has linking number `2` with the components
`2, 3, …`, the components `a` and `a + 1` have linking number `-2` for `a ≥ 1`, and all other
linking numbers are zero. -/
theorem hangsTogether_of_fan {j : ℕ} {lk : Fin (j + 2) → Fin (j + 2) → ℤ}
    (hs : ∀ a b, lk a b = lk b a)
    (h : ∀ a b, a < b → lk a b =
      if a.val = 0 ∧ 2 ≤ b.val then 2 else if 1 ≤ a.val ∧ b.val = a.val + 1 then -2 else 0) :
    HangsTogether lk := by
  have h0 : ∀ {a b : Fin (j + 2)}, a.val = 0 → 2 ≤ b.val → lk a b = 2 := fun ha hb => by
    rw [h _ _ (Fin.lt_def.2 (by omega)), if_pos ⟨ha, hb⟩]
  have h1 : ∀ {a b : Fin (j + 2)}, 1 ≤ a.val → b.val = a.val + 1 → lk a b = -2 := fun ha hb => by
    rw [h _ _ (Fin.lt_def.2 (by omega)), if_neg (by omega), if_pos ⟨ha, hb⟩]
  intro i
  -- what is linked with a component in `S` is in `S`
  have step : ∀ {S : Set (Fin (j + 2))}, (∀ a ∈ S, ∀ b, b ∉ S → b ≠ i → lk a b = 0) →
      ∀ {a b}, a ∈ S → b ≠ i → lk a b ≠ 0 → b ∈ S := fun hS a b ha hb hab => by
    by_contra hbS
    exact hab (hS a ha b hbS hb)
  obtain hi | hi | hi | hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val := by omega
  · refine ⟨⟨1, by omega⟩, fun h => by simp [← h] at hi, fun S hx hiS hS => .inl ?_⟩
    have : ∀ y : ℕ, ∀ hy : y + 1 < j + 2, (⟨y + 1, hy⟩ : Fin (j + 2)) ∈ S := fun y => by
      induction y with
      | zero => exact fun _ => hx
      | succ y ih =>
        exact fun hy => step hS (ih (by omega)) (fun h => by simp [← h] at hi)
          (by rw [h1 (by simp) rfl]; decide)
    intro y hy
    obtain ⟨y, hy'⟩ := y
    have hyi : y ≠ i.val := fun h => hy (Fin.ext h)
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    exact this z hy'
  · refine ⟨⟨0, by omega⟩, fun h => by simp [← h] at hi, fun S hx hiS hS => .inl fun y hy => ?_⟩
    obtain hy' | hy' : y.val = 0 ∨ 2 ≤ y.val := by
      have : y.val ≠ i.val := fun h => hy (Fin.ext h)
      omega
    · exact (Fin.ext hy' : y = ⟨0, _⟩) ▸ hx
    · exact step hS hx hy (by rw [h0 rfl hy']; decide)
  · have hj : 1 < j + 2 := by omega
    refine ⟨⟨1, hj⟩, fun h => by simp [← h] at hi, fun S hx hiS hS => ?_⟩
    by_cases hS1 : ∀ y ∈ S, y = ⟨1, hj⟩
    · exact .inr ⟨hS1, by rw [hs, h1 (by simp) hi]; decide⟩
    · push Not at hS1
      obtain ⟨y, hyS, hy⟩ := hS1
      have hy1 : y.val ≠ 1 := fun h => hy (Fin.ext h)
      have hyi : y.val ≠ i.val := fun h => hiS (Fin.ext h ▸ hyS)
      have hz : (⟨0, by omega⟩ : Fin (j + 2)) ∈ S := by
        by_cases hy0 : y.val = 0
        · exact (Fin.ext hy0 : y = ⟨0, _⟩) ▸ hyS
        · exact step hS hyS (fun h => by simp [← h] at hi) (by rw [hs, h0 rfl (by omega)]; decide)
      refine .inl fun z hzi => ?_
      obtain hz' | hz' | hz' : z.val = 0 ∨ z.val = 1 ∨ 2 ≤ z.val := by omega
      · exact (Fin.ext hz' : z = ⟨0, _⟩) ▸ hz
      · exact (Fin.ext hz' : z = ⟨1, _⟩) ▸ hx
      · exact step hS hz hzi (by rw [h0 rfl hz']; decide)
  · refine ⟨⟨0, by omega⟩, fun h => by simp [← h] at hi, fun S hx hiS hS => .inl fun z hzi => ?_⟩
    have h2 : ∀ z : Fin (j + 2), 2 ≤ z.val → z ≠ i → z ∈ S := fun z hz' hzi =>
      step hS hx hzi (by rw [h0 rfl hz']; decide)
    obtain hz' | hz' | hz' : z.val = 0 ∨ z.val = 1 ∨ 2 ≤ z.val := by omega
    · exact (Fin.ext hz' : z = ⟨0, _⟩) ▸ hx
    · exact step hS (h2 ⟨2, by omega⟩ le_rfl fun h => by simp [← h] at hi) hzi
        (by rw [hs, h1 hz'.ge (by simp [hz'])]; decide)
    · exact h2 z hz' hzi

/-- **A prime link with the Jones polynomial of a trivial link.**  Let `L` be a link with the Jones
polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ m` whose linking numbers satisfy the condition
`JonesUnknot.HangsTogether`, and let the Jones polynomial of its component `c` be different from
`1`.  Then there is a prime link with as many components, the same Jones polynomial, and a component
with the Jones polynomial of the component `c`. -/
theorem exists_isPrime {m : ℕ} (hj : L.jonesPolynomial = (-T 1 - T (-1)) ^ m)
    (hlk : HangsTogether L.linkingNumber) {c : Fin n} (hc : (L.component c).jonesPolynomial ≠ 1) :
    ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, M.toSphere.IsPrime ∧
      M.jonesPolynomial = (-T 1 - T (-1)) ^ m ∧
        ∃ a, (M.component a).jonesPolynomial = (L.component c).jonesPolynomial := by
  -- a link of least genus
  obtain ⟨M, ⟨hMj, hMlk, a, ha⟩, hmin⟩ :=
    (measure fun M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n =>
      ∑ a, genus (M.component a)).wf.has_min
      {M | M.jonesPolynomial = (-T 1 - T (-1)) ^ m ∧ HangsTogether M.linkingNumber ∧
        ∃ a, (M.component a).jonesPolynomial = (L.component c).jonesPolynomial}
      ⟨L, hj, hlk, c, rfl⟩
  -- a knot that splits off is trivial
  have key : ∀ {n₁ n₂ : ℕ} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
      {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}, L₁.IsConnectedSum L₂ M → n₂ = 1 →
        n₂ = 1 ∧ L₂.UnorientedEquivalent (trivialLink n₂) := by
    rintro n₁ n₂ L₁ K hs rfl
    obtain rfl : n = n₁ := by
      have := hs.card_eq
      omega
    have hK : K.jonesPolynomial = 1 :=
      jones_eq_one_of_mul_eq (PD.exists_isDiagramOf_link K).choose_spec.choose_spec
        ((mul_comm _ _).trans ((jonesPolynomial_eq_mul hs).symm.trans hMj))
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_equiv_of_isConnectedSum hs hK
    have h0 : genus K = 0 := by
      by_contra h0
      refine hmin L₁ ⟨?_, hMlk.of_equiv e he₁, e.symm a, ?_⟩ ?_
      · rw [← hMj, jonesPolynomial_eq_mul hs, hK, mul_one]
      · rw [← he₂, e.apply_symm_apply, ha]
      · change ∑ a, genus (L₁.component a) < ∑ a, genus (M.component a)
        omega
    exact ⟨rfl, (((genus_eq_zero_iff_isotopic_unknot K).1 h0).trans
      trivialLink_one_isotopic_unknot.symm).equivalent.unorientedEquivalent⟩
  refine ⟨M, isPrime_toSphere (fun h => hc ?_) fun n₁ n₂ L₁ L₂ hs => ?_, hMj, a, ha⟩
  · rw [← ha, jonesPolynomial_congr (component_isotopic_unknot h.2 a)]
    exact jones_eq_one_of_isDiagramOf_unknot
      (PD.exists_isDiagramOf_link unknot).choose_spec.choose_spec
  · have hj := (jonesPolynomial_eq_mul hs).symm.trans hMj
    obtain ⟨e₁, e₂, i₁, i₂, hi, hmeet, hcover, hlk₁, hlk₂, hlk₀, -⟩ :=
      exists_numbering_of_isConnectedSum hs
    obtain ⟨x, hx, hS⟩ := hMlk (e₁ i₁)
    rcases hcover x with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact .inr (key hs (eq_one_of_numbering hj hi hmeet hcover hlk₁ hlk₀
        (fun h => hx (h ▸ rfl)) hS))
    · rw [hi] at hS hx
      exact .inl (key hs.comm_links (eq_one_of_numbering ((mul_comm _ _).trans hj)
        hi.symm (fun b a h => (hmeet a b h.symm).symm) (fun k => (hcover k).symm) hlk₂
        (fun b a hb ha => (M.linkingNumber_symm _ _).trans (hlk₀ a b ha hb))
        (fun h => hx (h ▸ rfl)) hS))

end JonesUnknot
