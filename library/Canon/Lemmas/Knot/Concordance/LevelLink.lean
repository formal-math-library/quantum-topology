/-
Level links of a concordance.
-/
import Canon.Lemmas.Knot.Concordance.LevelOrbit
import Canon.Lemmas.Knot.Concordance.SlabMap
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Isotopy

/-!
# Level links of a concordance

Let `F : ℝ × ℝ → E × ℝ` be a concordance in a normed space `E`, a map of the parameter plane
which is periodic in its first variable.  A regular level `c` of its height is a
compact one-dimensional submanifold of the annulus, and its image in `E` is a link: the *level
link*.  This file parametrizes the level links.

A level link is given together with lifts of its components to the parameter plane
(`Knot.IsLevelLink`).  The lifts run along the orbits of the Hamiltonian flow of the height, so
that the level links are directed as the boundary of the sublevel sets.

The results are proved for slab maps (`Knot.IsSlabMap`), the maps of the plane which are
concordances over a set of heights only, at a level of this set.

## Main definitions

* `Knot.IsLevelLink F c L γ`: the link `L` with the lifts `γ` is a level link of `F` at the
  height `c`.

## Main results

* `Knot.IsSlabMap.exists_isLevelLink`: every regular level has a level link.
* `Knot.IsConcordance.isLevelLink_zero`, `Knot.IsConcordance.isLevelLink_one`: the two knots of
  the concordance are its level links at the heights `0` and `1`.
* `Knot.IsLevelLink.eventually_exists_eq`: near a point of a lift, the level is this lift.
* `Knot.IsLevelLink.exists_equiv_isotopic`: two level links at the same height differ by a
  renumbering of the components and an isotopy.
-/

open Set Filter Topology
open scoped NNReal ContDiff Manifold

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `L`, with the lifts `γ i : ℝ → ℝ × ℝ` of its components to the parameter plane, is a
**level link** of the map `F : ℝ × ℝ → E × ℝ` (a concordance) at the height `c`: the `i`-th
component is `s ↦ (F (γ i s)).1`, the curves `γ i` are smooth, lie on the level `c` of the
height, cover this level up to deck translations, and run in the direction of the Hamiltonian
field of the height (so that the bottom knot `t ↦ F (t, 0)` is a level link at height `0`). -/
structure IsLevelLink (F : ℝ × ℝ → E × ℝ) (c : ℝ) {n : ℕ} (L : Link 𝓘(ℝ, E) E n)
    (γ : Fin n → ℝ → ℝ × ℝ) : Prop where
  /-- The lifts are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (γ i)
  /-- The lifts lie on the level and parametrize the components. -/
  apply : ∀ i s, F (γ i s) = (L i s, c)
  /-- The lifts cover the level up to deck translations. -/
  surj : ∀ p, (F p).2 = c → ∃ i s k, p = γ i s + deck k
  /-- The lifts run in the direction of the Hamiltonian field of the height. -/
  direction : ∀ i s, ∃ r : ℝ, 0 < r ∧
    deriv (γ i) s = r • hamiltonian (fun p => (F p).2) (γ i s)

namespace IsSlabMap

variable {F : ℝ × ℝ → E × ℝ} {S : Set ℝ}

/-- **Canonical level curves.**  Let `p 0, …, p (n - 1)` be points of a regular level `c` of a
slab map, at a height `c` of its set of heights, on pairwise different orbits of the Hamiltonian
flow `φ` of the height.  Running through the orbit of `p i` at the constant speed that makes its
least period `T i` equal to `2 π` gives the `i`-th component of a link in `E`. -/
theorem exists_link_of_orbits (hF : IsSlabMap F S) {φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) {c : ℝ} (hc : c ∈ S)
    (hreg : ∀ q, (F q).2 = c → fderiv ℝ (fun q => (F q).2) q ≠ 0) {n : ℕ} (p : Fin n → ℝ × ℝ)
    (hp : ∀ i, (F (p i)).2 = c)
    (hinj : ∀ i j, IsHamiltonianFlow.SameOrbit φ (p i) (p j) → i = j) :
    ∃ (T : Fin n → ℝ) (L : Link 𝓘(ℝ, E) E n), (∀ i, 0 < T i) ∧
      (∀ i, T i ∈ hφ.periods (p i) ∧ ∀ s ∈ hφ.periods (p i), ∃ m : ℤ, s = m * T i) ∧
      ∀ i s, F (φ (s * (T i / (2 * Real.pi))) (p i)) = (L i s, c) := by
  have hgh : IsAnnulusHeight fun q => (F q).2 := hF.isAnnulusHeight
  choose T hTpos hTmem hTmin using fun i => hφ.exists_period hgh hreg (hp i)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlev : ∀ i s, (F (φ s (p i))).2 = c := fun i s => (hφ.level s (p i)).trans (hp i)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun s : ℝ => φ (s * (T i / (2 * Real.pi))) (p i) := fun i =>
    (hφ.contDiff_orbit (p i)).comp (contDiff_id.mul contDiff_const)
  have hℓsmooth : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (F (φ (s * (T i / (2 * Real.pi))) (p i))).1 :=
    fun i => contDiff_fst.comp (hF.contDiff.comp (hsmooth i))
  have hℓper : ∀ i, Function.Periodic
      (fun s : ℝ => (F (φ (s * (T i / (2 * Real.pi))) (p i))).1) (2 * Real.pi) := by
    intro i s
    obtain ⟨k, hk⟩ := hφ.mem_periods.1 (hTmem i)
    show (F (φ ((s + 2 * Real.pi) * (T i / (2 * Real.pi))) (p i))).1 =
      (F (φ (s * (T i / (2 * Real.pi))) (p i))).1
    have e : (s + 2 * Real.pi) * (T i / (2 * Real.pi)) = s * (T i / (2 * Real.pi)) + T i := by
      field_simp
    rw [e, hφ.add, hk, hφ.apply_add_deck, hF.apply_add_deck]
  have hℓderiv : ∀ i s,
      deriv (fun s : ℝ => (F (φ (s * (T i / (2 * Real.pi))) (p i))).1) s ≠ 0 := by
    intro i s
    set q := φ (s * (T i / (2 * Real.pi))) (p i) with hq
    have hX : hamiltonian (fun q => (F q).2) q ≠ 0 := fun h =>
      hreg _ (hlev i _) ((hamiltonian_eq_zero_iff _ _).1 h)
    have h1 : HasFDerivAt F (fderiv ℝ F q) q :=
      (hF.contDiff.differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s (hφ.hasDerivAt_mul (p i) (T i / (2 * Real.pi)) s)
    have h3 := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s h2
    have h4 : deriv (fun s : ℝ => (F (φ (s * (T i / (2 * Real.pi))) (p i))).1) s =
        (fderiv ℝ F q ((T i / (2 * Real.pi)) • hamiltonian (fun q => (F q).2) q)).1 := h3.deriv
    rw [h4]
    refine hF.fderiv_fst_ne_zero (by rw [hq, hlev i _]; exact hc)
      (smul_ne_zero (div_pos (hTpos i) hpi).ne' hX) ?_
    rw [map_smul, fderiv_hamiltonian, smul_zero]
  have hℓinj : ∀ i j s t, (F (φ (s * (T i / (2 * Real.pi))) (p i))).1 =
      (F (φ (t * (T j / (2 * Real.pi))) (p j))).1 → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t h
    have hFeq : F (φ (s * (T i / (2 * Real.pi))) (p i)) =
        F (φ (t * (T j / (2 * Real.pi))) (p j)) :=
      Prod.ext h ((hlev i _).trans (hlev j _).symm)
    obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (by rw [hlev i _]; exact hc) hFeq
    have hij : i = j := by
      apply hinj
      refine ⟨-(t * (T j / (2 * Real.pi))) + s * (T i / (2 * Real.pi)), -k, ?_⟩
      have h1 : φ (t * (T j / (2 * Real.pi))) (p j) =
          φ (s * (T i / (2 * Real.pi))) (p i) + deck (-k) := by
        rw [hk, deck_neg]
        abel
      have h2 : φ (-(t * (T j / (2 * Real.pi)))) (φ (t * (T j / (2 * Real.pi))) (p j)) = p j :=
        hφ.neg_apply _ _
      rw [← h2, h1, hφ.apply_add_deck, ← hφ.add]
    subst hij
    refine ⟨rfl, ?_⟩
    obtain ⟨m, hm⟩ := hTmin i _ (hφ.sub_mem_periods hk)
    refine ⟨m, ?_⟩
    have hTi := (hTpos i).ne'
    field_simp at hm
    nlinarith [hTpos i]
  exact ⟨T, Link.ofContDiff _ hℓsmooth hℓper hℓderiv hℓinj, hTpos,
    fun i => ⟨hTmem i, hTmin i⟩, fun i s => Prod.ext rfl (hlev i _)⟩

/-- **Level links exist.**  Every regular level of a slab map in a normed space, at a height of
its set of heights, has a level link. -/
theorem exists_isLevelLink (hF : IsSlabMap F S) {c : ℝ} (hc : c ∈ S)
    (hreg : ∀ p, (F p).2 = c → fderiv ℝ (fun p => (F p).2) p ≠ 0) :
    ∃ (n : ℕ) (L : Link 𝓘(ℝ, E) E n) (γ : Fin n → ℝ → ℝ × ℝ), IsLevelLink F c L γ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨φ, hφ⟩ := hF.isAnnulusHeight.exists_isHamiltonianFlow
  obtain ⟨n, p, hp, hcover, hinj⟩ := hφ.exists_orbits hF.isAnnulusHeight hreg
  obtain ⟨T, L, hT, -, hL⟩ := hF.exists_link_of_orbits hφ hc hreg p hp hinj
  refine ⟨n, L, fun i s => φ (s * (T i / (2 * Real.pi))) (p i), ⟨fun i => ?_, hL, ?_, ?_⟩⟩
  · exact (hφ.contDiff_orbit (p i)).comp (contDiff_id.mul contDiff_const)
  · intro q hq
    obtain ⟨i, s, k, rfl⟩ := hcover q hq
    refine ⟨i, s * (2 * Real.pi / T i), k, ?_⟩
    have e : s * (2 * Real.pi / T i) * (T i / (2 * Real.pi)) = s := by
      have := (hT i).ne'
      field_simp
    show φ s (p i) + deck k = φ (s * (2 * Real.pi / T i) * (T i / (2 * Real.pi))) (p i) + deck k
    rw [e]
  · intro i s
    exact ⟨T i / (2 * Real.pi), div_pos (hT i) hpi,
      (hφ.hasDerivAt_mul (p i) (T i / (2 * Real.pi)) s).deriv⟩

end IsSlabMap

namespace IsConcordance

variable {K₀ K₁ : Link 𝓘(ℝ, E) E 1} {F : ℝ × ℝ → E × ℝ}

/-- The bottom knot of a concordance, lifted to the lower edge of the strip, is a level link at
the height `0`. -/
theorem isLevelLink_zero (hF : IsConcordance K₀ K₁ F) :
    IsLevelLink F 0 K₀ fun _ s => (s, 0) := by
  have hg := hF.isAnnulusHeight
  obtain ⟨ε, hε, hbot⟩ := hF.2.2.1
  obtain ⟨ε', hε', hX⟩ := hg.exists_hamiltonian_eq
  refine ⟨fun _ => contDiff_id.prodMk contDiff_const, fun i s => ?_, fun p hp => ?_,
    fun i s => ⟨1, one_pos, ?_⟩⟩
  · rw [hbot s 0 hε, Subsingleton.elim i 0]
  · have h0 : p.2 = 0 := (hg.apply_eq_zero_iff p).1 hp
    refine ⟨0, p.1, 0, ?_⟩
    rw [deck_zero, add_zero]
    exact Prod.ext rfl h0
  · rw [one_smul, hX (s, 0) (Or.inl hε')]
    exact ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))).deriv

/-- The top knot of a concordance, lifted to the upper edge of the strip, is a level link at the
height `1`. -/
theorem isLevelLink_one (hF : IsConcordance K₀ K₁ F) :
    IsLevelLink F 1 K₁ fun _ s => (s, 1) := by
  have hg := hF.isAnnulusHeight
  obtain ⟨ε, hε, htop⟩ := hF.2.2.2.1
  obtain ⟨ε', hε', hX⟩ := hg.exists_hamiltonian_eq
  refine ⟨fun _ => contDiff_id.prodMk contDiff_const, fun i s => ?_, fun p hp => ?_,
    fun i s => ⟨1, one_pos, ?_⟩⟩
  · rw [htop s 1 (by linarith), Subsingleton.elim i 0]
  · have h1 : p.2 = 1 := (hg.apply_eq_one_iff p).1 hp
    refine ⟨0, p.1, 0, ?_⟩
    rw [deck_zero, add_zero]
    exact Prod.ext rfl h1
  · rw [one_smul, hX (s, 1) (Or.inr (by simpa using hε'))]
    exact ((hasDerivAt_id s).prodMk (hasDerivAt_const s (1 : ℝ))).deriv

end IsConcordance

/-- A continuous function on the line which increases by `T > 0` over each period `2 π` is
surjective. -/
theorem surjective_of_add_two_pi {τ : ℝ → ℝ} (hτ : Continuous τ) {T : ℝ} (hT : 0 < T)
    (hper : ∀ s, τ (s + 2 * Real.pi) = τ s + T) : Function.Surjective τ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hθ : ∀ s, τ (s + 2 * Real.pi) * (2 * Real.pi / T) =
      τ s * (2 * Real.pi / T) + 2 * Real.pi := by
    intro s
    rw [hper]
    field_simp
  intro y
  obtain ⟨k, hk⟩ : ∃ k : ℤ,
      k = ⌊(y * (2 * Real.pi / T) - τ 0 * (2 * Real.pi / T)) / (2 * Real.pi)⌋ := ⟨_, rfl⟩
  have h1 := Link.add_int_mul_two_pi_of_add_two_pi (φ := fun s => τ s * (2 * Real.pi / T)) hθ 0 k
  have h2 := Link.add_int_mul_two_pi_of_add_two_pi (φ := fun s => τ s * (2 * Real.pi / T)) hθ 0
    (k + 1)
  simp only [zero_add] at h1 h2
  have h3 : (k : ℝ) ≤ (y * (2 * Real.pi / T) - τ 0 * (2 * Real.pi / T)) / (2 * Real.pi) := by
    rw [hk]
    exact Int.floor_le _
  have h4 : (y * (2 * Real.pi / T) - τ 0 * (2 * Real.pi / T)) / (2 * Real.pi) < k + 1 := by
    rw [hk]
    exact Int.lt_floor_add_one _
  rw [le_div_iff₀ hpi] at h3
  rw [div_lt_iff₀ hpi] at h4
  have hle : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    nlinarith
  have hc : 0 < 2 * Real.pi / T := div_pos hpi hT
  have hmem : y ∈ Icc (τ (k * (2 * Real.pi))) (τ (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) := by
    constructor
    · have : τ (k * (2 * Real.pi)) * (2 * Real.pi / T) ≤ y * (2 * Real.pi / T) := by
        rw [h1]
        linarith
      exact le_of_mul_le_mul_right this hc
    · have : y * (2 * Real.pi / T) ≤ τ (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) * (2 * Real.pi / T) := by
        rw [h2]
        push_cast
        linarith
      exact le_of_mul_le_mul_right this hc
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hτ.continuousOn hmem
  exact ⟨x, hx⟩

/-- Two positive generators of the same group of periods are equal. -/
theorem eq_of_forall_exists_int_mul {S : AddSubgroup ℝ} {T T' : ℝ} (hT : 0 < T)
    (hT' : 0 < T') (hTmem : T ∈ S) (hTmin : ∀ s ∈ S, ∃ m : ℤ, s = m * T) (hT'mem : T' ∈ S)
    (hT'min : ∀ s ∈ S, ∃ m : ℤ, s = m * T') : T = T' := by
  obtain ⟨m, hm⟩ := hTmin T' hT'mem
  obtain ⟨m', hm'⟩ := hT'min T hTmem
  have h1 : (1 : ℝ) ≤ m := by
    have h0 : (0 : ℝ) < m := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    exact_mod_cast Int.add_one_le_iff.2 h0'
  have h2 : (1 : ℝ) ≤ m' := by
    have h0 : (0 : ℝ) < m' := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    have h0' : (0 : ℤ) < m' := by exact_mod_cast h0
    exact_mod_cast Int.add_one_le_iff.2 h0'
  nlinarith

namespace IsLevelLink

variable {F : ℝ × ℝ → E × ℝ} {S : Set ℝ} {c : ℝ} {n : ℕ}
  {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ}

/-- The lifts of a level link lie on the level. -/
theorem snd_apply (h : IsLevelLink F c L γ) (i : Fin n) (s : ℝ) : (F (γ i s)).2 = c := by
  rw [h.apply]

/-- The components of a level link are the images of the lifts. -/
theorem fst_apply (h : IsLevelLink F c L γ) (i : Fin n) (s : ℝ) : (F (γ i s)).1 = L i s := by
  rw [h.apply]

/-- Renumbering the components of a level link, together with the lifts, by a bijection of the
index sets gives a level link. -/
theorem sublink (h : IsLevelLink F c L γ) {m : ℕ} (e : Fin m ≃ Fin n) :
    IsLevelLink F c (L.sublink e.toEmbedding) fun j => γ (e j) := by
  refine ⟨fun j => h.contDiff (e j), fun j s => h.apply (e j) s, fun p hp => ?_,
    fun j s => h.direction (e j) s⟩
  obtain ⟨i, s, k, rfl⟩ := h.surj p hp
  exact ⟨e.symm i, s, k, by rw [Equiv.apply_symm_apply]⟩

/-- Relabelling the components of a level link, together with the lifts, by a permutation gives
a level link. -/
theorem reindex (h : IsLevelLink F c L γ) (σ : Equiv.Perm (Fin n)) :
    IsLevelLink F c (L.reindex σ) fun j => γ (σ j) :=
  h.sublink σ

/-- Two lifts of a level link which meet up to a deck translation are the same lift. -/
theorem eq_of_eq_add_deck (hF : IsSlabMap F S) (h : IsLevelLink F c L γ) {i j : Fin n}
    {s s' : ℝ} {k : ℤ} (he : γ i s = γ j s' + deck k) : i = j := by
  have h1 : F (γ i s) = F (γ j s') := by rw [he, hF.apply_add_deck]
  rw [h.apply, h.apply] at h1
  exact (L.injective (congrArg Prod.fst h1)).1

/-- The velocity of a lift of a level link vanishes nowhere. -/
theorem deriv_ne_zero (hF : IsSlabMap F S) (h : IsLevelLink F c L γ) (i : Fin n)
    (s : ℝ) : deriv (γ i) s ≠ 0 := by
  intro h0
  apply L.deriv_ne_zero i s
  have h1 : HasFDerivAt F (fderiv ℝ F (γ i s)) (γ i s) :=
    (hF.contDiff.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (γ i) (deriv (γ i) s) s :=
    ((h.contDiff i).differentiable (by simp) s).hasDerivAt
  have h3 := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s
    (h1.comp_hasDerivAt s h2)
  have h4 : L i = fun s => (F (γ i s)).1 := funext fun s => (h.fst_apply i s).symm
  have h5 : deriv (fun s => (F (γ i s)).1) s =
      (fderiv ℝ F (γ i s) (deriv (γ i) s)).1 := h3.deriv
  rw [h4, h5, h0, map_zero]
  rfl

/-- The Hamiltonian field of the height does not vanish on the lifts of a level link. -/
theorem hamiltonian_ne_zero (hF : IsSlabMap F S) (h : IsLevelLink F c L γ) (i : Fin n)
    (s : ℝ) : hamiltonian (fun p => (F p).2) (γ i s) ≠ 0 := by
  intro h0
  obtain ⟨r, -, hr⟩ := h.direction i s
  apply h.deriv_ne_zero hF i s
  rw [hr, h0, smul_zero]

/-- A level which has a level link is a regular level of the height. -/
theorem fderiv_ne_zero (hF : IsSlabMap F S) (h : IsLevelLink F c L γ) (p : ℝ × ℝ)
    (hp : (F p).2 = c) : fderiv ℝ (fun p => (F p).2) p ≠ 0 := by
  obtain ⟨i, s, k, rfl⟩ := h.surj p hp
  rw [hF.isAnnulusHeight.fderiv_add_deck]
  exact fun h0 => h.hamiltonian_ne_zero hF i s ((hamiltonian_eq_zero_iff _ _).2 h0)

/-- **The time along a lift.**  A lift of a level link runs through the orbit of its starting
point under a Hamiltonian flow of the height: `γ i s = φ (τ s) (γ i 0)` for a smooth function
`τ` with positive derivative. -/
theorem exists_time (hF : IsSlabMap F S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) (i : Fin n) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ (∀ s, 0 < deriv τ s) ∧
      ∀ s, γ i s = φ (τ s) (γ i 0) := by
  have hg := hF.isAnnulusHeight
  have hX : ContDiff ℝ ∞ (hamiltonian fun q => (F q).2) := contDiff_hamiltonian hg.contDiff
  obtain ⟨K, C, hK, hC⟩ := hg.exists_lipschitzWith_hamiltonian
  have hγ := h.contDiff i
  have hγ' : ContDiff ℝ ∞ (deriv (γ i)) := (contDiff_infty_iff_deriv.1 hγ).2
  have hXγ : ContDiff ℝ ∞ fun s => hamiltonian (fun q => (F q).2) (γ i s) := hX.comp hγ
  -- the speed of the lift relative to the flow
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ → ℝ, ∀ s, N s = (hamiltonian (fun q => (F q).2) (γ i s)).1 ^ 2 +
      (hamiltonian (fun q => (F q).2) (γ i s)).2 ^ 2 := ⟨_, fun _ => rfl⟩
  have hNpos : ∀ s, 0 < N s := by
    intro s
    rw [hNdef]
    have hne := h.hamiltonian_ne_zero hF i s
    by_contra hle
    have h0 : (hamiltonian (fun q => (F q).2) (γ i s)).1 ^ 2 +
        (hamiltonian (fun q => (F q).2) (γ i s)).2 ^ 2 = 0 :=
      le_antisymm (not_lt.1 hle) (by positivity)
    apply hne
    ext
    · show (hamiltonian (fun q => (F q).2) (γ i s)).1 = 0
      nlinarith [sq_nonneg (hamiltonian (fun q => (F q).2) (γ i s)).2]
    · show (hamiltonian (fun q => (F q).2) (γ i s)).2 = 0
      nlinarith [sq_nonneg (hamiltonian (fun q => (F q).2) (γ i s)).1]
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ, ∀ s, ρ s =
      ((deriv (γ i) s).1 * (hamiltonian (fun q => (F q).2) (γ i s)).1 +
        (deriv (γ i) s).2 * (hamiltonian (fun q => (F q).2) (γ i s)).2) / N s :=
    ⟨_, fun _ => rfl⟩
  have hρ : ContDiff ℝ ∞ ρ := by
    have e : ρ = fun s => ((deriv (γ i) s).1 * (hamiltonian (fun q => (F q).2) (γ i s)).1 +
        (deriv (γ i) s).2 * (hamiltonian (fun q => (F q).2) (γ i s)).2) /
        ((hamiltonian (fun q => (F q).2) (γ i s)).1 ^ 2 +
          (hamiltonian (fun q => (F q).2) (γ i s)).2 ^ 2) :=
      funext fun s => by rw [hρdef, hNdef]
    rw [e]
    refine ContDiff.div ?_ ?_ (fun s => by rw [← hNdef]; exact (hNpos s).ne')
    · exact ((contDiff_fst.comp hγ').mul (contDiff_fst.comp hXγ)).add
        ((contDiff_snd.comp hγ').mul (contDiff_snd.comp hXγ))
    · exact ((contDiff_fst.comp hXγ).pow 2).add ((contDiff_snd.comp hXγ).pow 2)
  have hdir : ∀ s, 0 < ρ s ∧ deriv (γ i) s = ρ s • hamiltonian (fun q => (F q).2) (γ i s) := by
    intro s
    obtain ⟨r, hr, hd⟩ := h.direction i s
    have e : ρ s = r := by
      rw [hρdef, hd]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [div_eq_iff (hNpos s).ne', hNdef]
      ring
    rw [e]
    exact ⟨hr, hd⟩
  -- the time is the integral of the speed
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, ∀ s, τ s = ∫ x in (0 : ℝ)..s, ρ x := ⟨_, fun _ => rfl⟩
  have hτd : ∀ s, HasDerivAt τ (ρ s) s := by
    intro s
    have h1 := (hρ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
    rwa [show (fun u => ∫ x in (0 : ℝ)..u, ρ x) = τ from funext fun u => (hτdef u).symm] at h1
  have hτderiv : deriv τ = ρ := funext fun s => (hτd s).deriv
  have hτ0 : τ 0 = 0 := by rw [hτdef, intervalIntegral.integral_same]
  refine ⟨τ, contDiff_infty_iff_deriv.2 ⟨fun s => (hτd s).differentiableAt, by
    rw [hτderiv]; exact hρ⟩, hτ0, fun s => by rw [hτderiv]; exact (hdir s).1, fun s => ?_⟩
  -- both curves solve the same differential equation
  have hsol1 : ∀ t, HasDerivAt (γ i) (ρ t • hamiltonian (fun q => (F q).2) (γ i t)) t := by
    intro t
    rw [← (hdir t).2]
    exact (hγ.differentiable (by simp) t).hasDerivAt
  have hsol2 : ∀ t, HasDerivAt (fun t => φ (τ t) (γ i 0))
      (ρ t • hamiltonian (fun q => (F q).2) (φ (τ t) (γ i 0))) t := fun t =>
    (hφ.hasDerivAt (τ t) (γ i 0)).scomp t (hτd t)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(|s| + 1)) (b := |s| + 1)).exists_bound_of_continuousOn
    hρ.continuous.continuousOn
  have hv : ∀ t ∈ Ioo (-(|s| + 1)) (|s| + 1), LipschitzOnWith (K * Real.toNNReal B)
      (fun y => ρ t • hamiltonian (fun q => (F q).2) y) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun y y' => ?_).lipschitzOnWith
    rw [dist_smul₀, NNReal.coe_mul, Real.coe_toNNReal', mul_comm (K : ℝ), mul_assoc]
    have h1 : ‖ρ t‖ ≤ max B 0 := (hB t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
    have h2 := hK.dist_le_mul y y'
    exact mul_le_mul h1 h2 dist_nonneg (le_max_right _ _)
  have heq := ODE_solution_unique_of_mem_Icc
    (v := fun t y => ρ t • hamiltonian (fun q => (F q).2) y) (s := fun _ => univ) hv
    (t₀ := 0) ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
    hγ.continuous.continuousOn (fun t _ => hsol1 t) (fun _ _ => mem_univ _)
    (continuous_iff_continuousAt.2 fun t => (hsol2 t).continuousAt).continuousOn
    (fun t _ => hsol2 t) (fun _ _ => mem_univ _) (by simp only [hτ0, hφ.zero])
  exact heq ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩

/-- **A lift runs once through its orbit.**  If `T` is the least period of the starting point
of a lift of a level link, the time along the lift increases by `T` over each period `2 π` of
the parameter. -/
theorem time_add_two_pi (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) (i : Fin n)
    {τ : ℝ → ℝ} (hτc : Continuous τ) (hτmono : StrictMono τ)
    (hτ : ∀ s, γ i s = φ (τ s) (γ i 0)) {T : ℝ} (hT : 0 < T) (hTmem : T ∈ hφ.periods (γ i 0))
    (hTmin : ∀ s ∈ hφ.periods (γ i 0), ∃ m : ℤ, s = m * T) (s : ℝ) :
    τ (s + 2 * Real.pi) = τ s + T := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : F (γ i (s + 2 * Real.pi)) = F (γ i s) := by
    rw [h.apply, h.apply, L.periodic i s]
  obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (by rw [h.snd_apply]; exact hc) h1
  rw [hτ (s + 2 * Real.pi), hτ s] at hk
  obtain ⟨m, hm⟩ := hTmin _ (hφ.sub_mem_periods hk)
  have hlt : τ s < τ (s + 2 * Real.pi) := hτmono (by linarith)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m * T := by linarith
    have h2 : (0 : ℝ) < m := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    exact_mod_cast h2
  rcases eq_or_lt_of_le (Int.add_one_le_iff.2 hm0) with h2 | h2
  · have h3 : (m : ℝ) = 1 := by
      rw [← h2]
      simp
    rw [h3, one_mul] at hm
    linarith
  · exfalso
    have h3 : (2 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_iff.2 h2
    have hmem : τ s + T ∈ Ioo (τ s) (τ (s + 2 * Real.pi)) := by
      constructor
      · linarith
      · nlinarith
    obtain ⟨s₁, hs₁, hs₁'⟩ := intermediate_value_Ioo (by linarith : s ≤ s + 2 * Real.pi)
      hτc.continuousOn hmem
    obtain ⟨k', hk'⟩ := hφ.mem_periods.1 hTmem
    have h4 : F (γ i s₁) = F (γ i s) := by
      rw [hτ s₁, hs₁', hφ.add, hk', hφ.apply_add_deck, hF.apply_add_deck, ← hτ s]
    rw [h.apply, h.apply] at h4
    obtain ⟨-, k'', hk''⟩ := L.injective (congrArg Prod.fst h4)
    have h5 : (0 : ℝ) < k'' * (2 * Real.pi) := by
      rw [← hk'']
      linarith [hs₁.1]
    have h6 : (k'' : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      rw [← hk'']
      linarith [hs₁.2]
    have h7 : (0 : ℝ) < k'' := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    have h8 : (k'' : ℝ) < 1 := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    have h9 : (0 : ℤ) < k'' := by exact_mod_cast h7
    have h10 : k'' < 1 := by exact_mod_cast h8
    omega

/-- **Canonical form of a lift.**  If `T` is the least period of the starting point of a lift
of a level link, the lift is the orbit of this point run through by a smooth time `τ` with
positive derivative which increases by `T` over each period `2 π`. -/
theorem exists_time_period (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) (i : Fin n)
    {T : ℝ} (hT : 0 < T) (hTmem : T ∈ hφ.periods (γ i 0))
    (hTmin : ∀ s ∈ hφ.periods (γ i 0), ∃ m : ℤ, s = m * T) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ s, 0 < deriv τ s) ∧
      (∀ s, τ (s + 2 * Real.pi) = τ s + T) ∧ Function.Surjective τ ∧
      ∀ s, γ i s = φ (τ s) (γ i 0) := by
  obtain ⟨τ, hτ, -, hpos, hτeq⟩ := h.exists_time hF hφ i
  have hper := h.time_add_two_pi hF hc hφ i hτ.continuous (strictMono_of_deriv_pos hpos) hτeq hT
    hTmem hTmin
  exact ⟨τ, hτ, hpos, hper, surjective_of_add_two_pi hτ.continuous hT hper, hτeq⟩

/-- A lift of a level link is the orbit of its starting point, run through by a surjective
time. -/
theorem exists_time_surjective (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) (i : Fin n) :
    ∃ τ : ℝ → ℝ, Function.Surjective τ ∧ ∀ s, γ i s = φ (τ s) (γ i 0) := by
  obtain ⟨T, hT, hTmem, hTmin⟩ := hφ.exists_period hF.isAnnulusHeight (h.fderiv_ne_zero hF)
    (h.snd_apply i 0)
  obtain ⟨τ, -, -, -, hsurj, hτ⟩ := h.exists_time_period hF hc hφ i hT hTmem hTmin
  exact ⟨τ, hsurj, hτ⟩

/-- The points of a lift of a level link lie on the orbit of its starting point. -/
theorem sameOrbit_apply (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) (i : Fin n) (s : ℝ) :
    IsHamiltonianFlow.SameOrbit φ (γ i 0) (γ i s) := by
  obtain ⟨τ, -, hτ⟩ := h.exists_time_surjective hF hc hφ i
  exact ⟨τ s, 0, by rw [deck_zero, add_zero, hτ s]⟩

/-- Every point of the orbit of the starting point of a lift of a level link is a point of the
lift, up to a deck translation. -/
theorem exists_eq_of_sameOrbit (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) (i : Fin n)
    {q : ℝ × ℝ} (hq : IsHamiltonianFlow.SameOrbit φ (γ i 0) q) :
    ∃ (s : ℝ) (k : ℤ), q = γ i s + deck k := by
  obtain ⟨τ, hsurj, hτ⟩ := h.exists_time_surjective hF hc hφ i
  obtain ⟨t, k, rfl⟩ := hq
  obtain ⟨s, rfl⟩ := hsurj t
  exact ⟨s, k, by rw [hτ s]⟩

/-- The starting points of different lifts of a level link lie on different orbits. -/
theorem eq_of_sameOrbit (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) (i j : Fin n)
    (hij : IsHamiltonianFlow.SameOrbit φ (γ i 0) (γ j 0)) : i = j := by
  obtain ⟨s, k, hs⟩ := h.exists_eq_of_sameOrbit hF hc hφ i hij
  exact (h.eq_of_eq_add_deck hF hs).symm

/-- Every point of the level lies on the orbit of the starting point of a lift. -/
theorem exists_sameOrbit (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) {q : ℝ × ℝ}
    (hq : (F q).2 = c) : ∃ i, IsHamiltonianFlow.SameOrbit φ (γ i 0) q := by
  obtain ⟨i, s, k, rfl⟩ := h.surj q hq
  obtain ⟨t, l, hl⟩ := h.sameOrbit_apply hF hc hφ i s
  exact ⟨i, t, l + k, by rw [hl, deck_add, add_assoc]⟩

/-- **Flow box for a level link.**  Near a point of the `i`-th lift of a level link, the level
consists of points of the `i`-th lift only. -/
theorem eventually_exists_eq (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ) (i : Fin n)
    (s : ℝ) : ∀ᶠ q in 𝓝 (γ i s), (F q).2 = c → ∃ s', q = γ i s' := by
  have hg := hF.isAnnulusHeight
  obtain ⟨φ, hφ⟩ := hg.exists_isHamiltonianFlow
  obtain ⟨τ, hsurj, hτ⟩ := h.exists_time_surjective hF hc hφ i
  filter_upwards [hφ.eventually_exists_eq hg.contDiff
    (h.fderiv_ne_zero hF _ (h.snd_apply i s)) one_pos] with q hq hqc
  obtain ⟨t, -, rfl⟩ := hq (by rw [hqc]; exact (h.snd_apply i s).symm)
  obtain ⟨s', hs'⟩ := hsurj (t + τ s)
  exact ⟨s', by rw [hτ s', hs', hφ.add, ← hτ s]⟩

/-- A level link is isotopic to the canonical link through the starting points of its lifts. -/
theorem isotopic_of_periods (hF : IsSlabMap F S) (hc : c ∈ S) (h : IsLevelLink F c L γ)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : IsHamiltonianFlow (fun q => (F q).2) φ) {T : Fin n → ℝ}
    {M : Link 𝓘(ℝ, E) E n} (hT : ∀ i, 0 < T i)
    (hTper : ∀ i, T i ∈ hφ.periods (γ i 0) ∧ ∀ s ∈ hφ.periods (γ i 0), ∃ m : ℤ, s = m * T i)
    (hM : ∀ i s, F (φ (s * (T i / (2 * Real.pi))) (γ i 0)) = (M i s, c)) : M.IsotopicB L := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  choose τ hτsmooth hτpos hτper hτsurj hτ using fun i =>
    h.exists_time_period hF hc hφ i (hT i) (hTper i).1 (hTper i).2
  refine Link.isotopic_of_reparam (fun i s => τ i s * (2 * Real.pi / T i))
    (fun i => (hτsmooth i).mul contDiff_const) (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)
  · have h1 : HasDerivAt (fun s => τ i s * (2 * Real.pi / T i))
        (deriv (τ i) t * (2 * Real.pi / T i)) t :=
      (((hτsmooth i).differentiable (by simp) t).hasDerivAt).mul_const _
    rw [h1.deriv]
    exact mul_pos (hτpos i t) (div_pos hpi (hT i))
  · have := (hT i).ne'
    show τ i (t + 2 * Real.pi) * (2 * Real.pi / T i) = τ i t * (2 * Real.pi / T i) + 2 * Real.pi
    rw [hτper]
    field_simp
  · have h1 := hM i (τ i t * (2 * Real.pi / T i))
    have e : τ i t * (2 * Real.pi / T i) * (T i / (2 * Real.pi)) = τ i t := by
      have := (hT i).ne'
      field_simp
    rw [e, ← hτ i t, h.apply] at h1
    exact congrArg Prod.fst h1

/-- **Level links of a level are unique.**  Two level links of a slab map at the same height of
its set of heights differ by a renumbering of the components and an isotopy; the renumbering
matches the lifts, up to deck translations. -/
theorem exists_equiv_isotopic (hF : IsSlabMap F S) (hc : c ∈ S) {n' : ℕ} {L' : Link 𝓘(ℝ, E) E n'}
    {γ' : Fin n' → ℝ → ℝ × ℝ} (h : IsLevelLink F c L γ) (h' : IsLevelLink F c L' γ') :
    ∃ e : Fin n' ≃ Fin n, (L.sublink e.toEmbedding).IsotopicB L' ∧
      ∀ j s, ∃ s' k, γ' j s = γ (e j) s' + deck k := by
  have hg := hF.isAnnulusHeight
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨φ, hφ⟩ := hg.exists_isHamiltonianFlow
  have hreg := h.fderiv_ne_zero hF
  -- the canonical links through the starting points of the lifts
  obtain ⟨T, M, hT, hTper, hM⟩ := hF.exists_link_of_orbits hφ hc hreg (fun i => γ i 0)
    (fun i => h.snd_apply i 0) (h.eq_of_sameOrbit hF hc hφ)
  obtain ⟨T', M', hT', hTper', hM'⟩ := hF.exists_link_of_orbits hφ hc hreg (fun j => γ' j 0)
    (fun j => h'.snd_apply j 0) (h'.eq_of_sameOrbit hF hc hφ)
  have hML : M.IsotopicB L := h.isotopic_of_periods hF hc hφ hT hTper hM
  have hML' : M'.IsotopicB L' := h'.isotopic_of_periods hF hc hφ hT' hTper' hM'
  -- the bijection between the lifts
  choose e he using fun j => h.exists_sameOrbit hF hc hφ (h'.snd_apply j 0)
  have hebij : Function.Bijective e := by
    refine ⟨fun j j' hjj' => ?_, fun i => ?_⟩
    · have h1 := he j'
      rw [← hjj'] at h1
      exact h'.eq_of_sameOrbit hF hc hφ j j' (((he j).symm hφ).trans hφ h1)
    · obtain ⟨j, hj⟩ := h'.exists_sameOrbit hF hc hφ (h.snd_apply i 0)
      exact ⟨j, h.eq_of_sameOrbit hF hc hφ _ _ ((he j).trans hφ hj)⟩
  refine ⟨Equiv.ofBijective e hebij, ?_, fun j s => ?_⟩
  · choose a k hak using he
    have hTeq : ∀ j, T' j = T (e j) := by
      intro j
      have h1 : hφ.periods (γ' j 0) = hφ.periods (γ (e j) 0) := by
        rw [hak j, hφ.periods_apply_add_deck]
      have h2 := hTper' j
      rw [h1] at h2
      exact eq_of_forall_exists_int_mul (hT' j) (hT (e j)) h2.1 h2.2 (hTper (e j)).1
        (hTper (e j)).2
    have hshift : (M.sublink (Equiv.ofBijective e hebij).toEmbedding).IsotopicB M' := by
      refine Link.isotopic_shift (fun j => a j * (2 * Real.pi / T (e j))) (fun j t => ?_)
      have h1 := hM' j t
      have h2 := hM (e j) (t + a j * (2 * Real.pi / T (e j)))
      have e1 : (t + a j * (2 * Real.pi / T (e j))) * (T (e j) / (2 * Real.pi)) =
          t * (T (e j) / (2 * Real.pi)) + a j := by
        have := (hT (e j)).ne'
        field_simp
      rw [e1, hφ.add] at h2
      rw [hak j, hφ.apply_add_deck, hF.apply_add_deck, hTeq j, h2] at h1
      exact (congrArg Prod.fst h1).symm
    exact ((hML.symm.sublink _).trans hshift).trans hML'
  · obtain ⟨s', k, hs'⟩ := h.exists_eq_of_sameOrbit hF hc hφ (e j)
      ((he j).trans hφ (h'.sameOrbit_apply hF hc hφ j s))
    exact ⟨s', k, hs'⟩

end IsLevelLink

end Knot
