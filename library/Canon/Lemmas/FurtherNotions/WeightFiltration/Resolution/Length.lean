/-
The length of a centre.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.CentreChart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.StageCentre
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The length of a centre

The functions in the centre of a torus-stable weighted set vanish on the orbits of the points of the
centre, and they have independent differentials.  So their number is at most the dimension of the
quotient by the torus.

## Main results

* `FurtherNotions.WeightFiltration.Stage.card_le_of_isChart`: the number of local coordinates that
  vanish on the orbit of a point is at most the dimension of the quotient.
* `FurtherNotions.WeightFiltration.Stage.apply_act_eq_zero`: the members of a centre vanish on the
  orbits of its points.
* `FurtherNotions.WeightFiltration.Stage.length_le_of_mem_weights`: the length of a centre is at most
  the dimension of the quotient.
-/

open Topology

namespace FurtherNotions.WeightFiltration

namespace Stage

variable {κ : Type} {d : ℕ} (X : Stage κ d)

/-- The unit of the torus acts trivially. -/
theorem act_one (a : X.ring) : X.act 1 a = a := by
  have : X.act 1 = AlgHom.id ℂ X.ring := X.algHom_ext fun i => by simp [X.act_coord]
  rw [this, AlgHom.id_apply]

/-- A one-parameter subgroup of the factor `j` of the torus. -/
noncomputable def flow (j : Fin X.rank) (s : ℂ) : Fin X.rank → ℂˣ :=
  Function.update 1 j (Units.mk0 (Complex.exp s) (Complex.exp_ne_zero s))

/-- The one-parameter subgroup is one at zero. -/
theorem flow_zero (j : Fin X.rank) : X.flow j 0 = 1 := by
  ext j'
  rcases eq_or_ne j' j with rfl | h
  · simp [flow]
  · simp [flow, h]

variable {X} {φ : X.ring →ₐ[ℂ] ℂ}

/-- Along the one-parameter subgroup a coordinate is multiplied by an exponential function with its
weight in the exponent. -/
theorem apply_act_flow_coord (j : Fin X.rank) (s : ℂ) (i : X.ι) :
    φ (X.act (X.flow j s) (X.coord i)) = Complex.exp (X.weight i j * s) * φ (X.coord i) := by
  rw [X.act_coord, map_smul, smul_eq_mul, Finset.prod_eq_single j (fun j' _ hj' => by
    rw [flow, Function.update_of_ne hj', Pi.one_apply, one_zpow]) (by simp), Complex.exp_int_mul]
  simp [flow]

/-- The derivative of the values of a coordinate along a one-parameter subgroup. -/
theorem hasDerivAt_apply_act_flow_coord (j : Fin X.rank) (i : X.ι) :
    HasDerivAt (fun s => φ (X.act (X.flow j s) (X.coord i))) (X.weight i j * φ (X.coord i)) 0 := by
  simp only [apply_act_flow_coord]
  have h := (((hasDerivAt_id (0 : ℂ)).const_mul (X.weight i j : ℂ)).cexp).mul_const (φ (X.coord i))
  simpa using h

/-- The values of a function along a one-parameter subgroup have a derivative. -/
theorem exists_hasDerivAt (j : Fin X.rank) (a : X.ring) :
    ∃ a', HasDerivAt (fun s => φ (X.act (X.flow j s) a)) a' 0 := by
  have ha : a ∈ Algebra.adjoin ℂ (Set.range X.coord) := X.adjoin_coord ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨_, hasDerivAt_apply_act_flow_coord j i⟩
  | algebraMap c => exact ⟨0, by simpa using hasDerivAt_const (0 : ℂ) c⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by simp only [map_add]; exact ha.add hb⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨_, by simp only [map_mul]; exact ha.mul hb⟩

/-- The derivative at a point of a function along the factor `j` of the torus. -/
noncomputable def orbitDeriv (φ : X.ring →ₐ[ℂ] ℂ) (j : Fin X.rank) (a : X.ring) : ℂ :=
  deriv (fun s => φ (X.act (X.flow j s) a)) 0

/-- The values of a function along the one-parameter subgroup have the derivative `orbitDeriv` at
zero. -/
theorem hasDerivAt_orbitDeriv (j : Fin X.rank) (a : X.ring) :
    HasDerivAt (fun s => φ (X.act (X.flow j s) a)) (orbitDeriv φ j a) 0 :=
  (exists_hasDerivAt j a).choose_spec.differentiableAt.hasDerivAt

/-- The derivative of a coordinate along the torus is its weight times its value. -/
theorem orbitDeriv_coord (j : Fin X.rank) (i : X.ι) :
    orbitDeriv φ j (X.coord i) = X.weight i j * φ (X.coord i) :=
  (hasDerivAt_apply_act_flow_coord j i).deriv

/-- The derivative of a sum along the torus is the sum of the derivatives. -/
theorem orbitDeriv_sum (j : Fin X.rank) {τ : Type*} (s : Finset τ) (a : τ → X.ring) :
    orbitDeriv φ j (∑ m ∈ s, a m) = ∑ m ∈ s, orbitDeriv φ j (a m) := by
  refine HasDerivAt.deriv ?_
  simp only [map_sum]
  exact HasDerivAt.fun_sum fun m _ => hasDerivAt_orbitDeriv j (a m)

/-- The product rule, for a factor that vanishes at the point. -/
theorem orbitDeriv_mul (j : Fin X.rank) (a : X.ring) {b : X.ring} (hb : φ b = 0) :
    orbitDeriv φ j (a * b) = φ a * orbitDeriv φ j b := by
  refine HasDerivAt.deriv ?_
  have h := (hasDerivAt_orbitDeriv (φ := φ) j a).mul (hasDerivAt_orbitDeriv (φ := φ) j b)
  rw [flow_zero, act_one, act_one, hb, mul_zero, zero_add] at h
  simp only [map_mul]
  exact h

/-- The derivatives do not see constants. -/
theorem orbitDeriv_sub_algebraMap (j : Fin X.rank) (a : X.ring) (c : ℂ) :
    orbitDeriv φ j (a - algebraMap ℂ X.ring c) = orbitDeriv φ j a := by
  refine HasDerivAt.deriv ?_
  simp only [map_sub, AlgHom.commutes]
  exact (hasDerivAt_orbitDeriv j a).sub_const _

/-- A function that vanishes on the orbit of a point near the point has no derivative there. -/
theorem orbitDeriv_eq_zero (j : Fin X.rank) {f a : X.ring} (hf : φ f ≠ 0)
    (ha : ∀ t, φ (X.act t f) ≠ 0 → φ (X.act t a) = 0) : orbitDeriv φ j a = 0 := by
  refine ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_).deriv
  have hc := (hasDerivAt_orbitDeriv (φ := φ) j f).continuousAt
  refine (hc.eventually_ne (by rwa [flow_zero, act_one])).mono fun s hs => ha _ hs

/-- **Functions that vanish on the orbit of a point.**  If some local coordinates vanish on the
orbit of a point, then their number is at most the dimension of the quotient by the torus. -/
theorem card_le_of_isChart (hφ : φ ∈ X.points) {τ σ : Type} [Fintype τ] [Fintype σ]
    {y : τ → X.ring} {x : σ → X.ring} (h : IsChart φ (Sum.elim y x))
    (hy : ∀ i j, orbitDeriv φ j (y i) = 0) : Fintype.card τ ≤ d := by
  have hn : Fintype.card τ + Fintype.card σ ≤ X.rank + d := by
    obtain ⟨n, hn, z, hz⟩ := X.exists_isChart φ hφ
    simpa using (hz.card_le h).trans (by simpa using hn)
  suffices hG : LinearIndependent ℂ fun (j : Fin X.rank) (i : σ) => orbitDeriv φ j (x i) by
    have := hG.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this
    omega
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- the combination of the derivatives vanishes on all functions
  have hzero : ∀ a, φ a = 0 → ∑ j, g j * orbitDeriv φ j a = 0 := by
    intro a ha
    obtain ⟨v, hv, hva⟩ := h.2.2 a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hva
    refine (mul_eq_zero.1 (?_ : φ v * _ = 0)).resolve_left hv
    rw [Finset.mul_sum]
    simp only [mul_left_comm (φ v), ← orbitDeriv_mul _ v ha, ← hc, orbitDeriv_sum,
      orbitDeriv_mul _ _ (h.1 _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_left_comm _ (φ (c i)), ← Finset.mul_sum]
    rcases i with i | i
    · simp [hy]
    · have := congr_fun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Sum.elim_inr, this, mul_zero]
  choose i hi hφi using hφ
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    have h1 := hzero (X.coord (i j) - algebraMap ℂ X.ring (φ (X.coord (i j)))) (by simp)
    simp only [orbitDeriv_sub_algebraMap, orbitDeriv_coord] at h1
    rw [Finset.sum_eq_single j (fun j' _ hj' => ?_) (by simp)] at h1
    · have := X.weight_pos j _ (hi j)
      simpa [hφi j, this.ne'] using h1
    · rcases lt_or_gt_of_ne hj' with hlt | hlt
      · rw [ih j' hlt, zero_mul]
      · rw [X.weight_eq_zero j _ (hi j) j' hlt, Int.cast_zero, zero_mul, mul_zero]

/-- The members of a centre vanish on the orbits of its points. -/
theorem apply_act_eq_zero {f : X.ring} {l : List (X.ring × ℚ)}
    (h : IsCentreNear X.weightedEqs φ f l) {t : Fin X.rank → ℂˣ}
    (ht : φ (X.act t f) ≠ 0) : ∀ p ∈ l, φ (X.act t p.1) = 0 := by
  have := h.lt_or_eq (r := φ.comp (X.act t)) ht
    (l₂ := l.map (Prod.map (X.act t⁻¹ : X.ring →+* X.ring) id))
    (List.pairwise_map.2 h.pairwise) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · rw [List.map_map] at this
    exact (this.resolve_left (lt_irrefl _)).2.1
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    exact h.pos p hp'
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    exact (congrArg φ ((X.actEquiv t).apply_symm_apply p.1)).trans (h.apply_eq_zero p hp')
  · obtain ⟨u, hu, hup⟩ := h.exists_mul_mem h.apply_ne_zero (p := (1, X.act t p.2))
      ⟨rfl, X.act_mem_eqs t _ hp.2⟩
    refine ⟨X.act t⁻¹ u, ?_, ?_⟩
    · rwa [AlgHom.comp_apply, ← AlgHom.comp_apply (X.act t), act_comp_act_inv]
    · have h1 := Ideal.mem_map_of_mem (X.act t⁻¹ : X.ring →+* X.ring) hup
      rw [← weightIdeal_map] at h1
      have h2 : X.act t⁻¹ (X.act t p.2) = p.2 := (X.actEquiv t).symm_apply_apply p.2
      rw [hp.1]
      simpa [h2] using h1

attribute [local instance] RingHom.ker_isPrime

/-- The weights of a centre at a zero are those of a centre near it. -/
theorem exists_isCentreNear_of_mem_weights {v : List ℚ} (hv : v ∈ X.weights) :
    ∃ φ ∈ X.zeros, ∃ f l, IsCentreNear X.weightedEqs φ f l ∧ l.map Prod.snd = v := by
  obtain ⟨φ, hφ, l₀, hl₀, hm₀, rfl⟩ := hv
  have : IsNoetherianRing X.ring := Algebra.FiniteType.isNoetherianRing ℂ X.ring
  obtain ⟨n, -, x, hx⟩ := X.exists_isChart φ hφ.1
  obtain ⟨f, l, h⟩ := hx.exists_isCentreNear (E := X.weightedEqs)
    ((Set.finite_singleton 1).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp.1))
    fun p hp => ⟨by rw [hp.1]; exact one_pos, hφ.2 _ hp.2⟩
  refine ⟨φ, hφ, f, l, h, ?_⟩
  have hl := h.isCentre φ h.apply_ne_zero
  have hm : ∀ a, φ a = 0 → algebraMap X.ring (Localization.AtPrime (RingHom.ker φ)) a ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker φ)) := fun a ha => by
    rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (RingHom.ker φ), RingHom.mem_ker]
  have hsub : ∀ p ∈ X.germs φ, p.2 ∈ weightIdeal (l.map (Prod.map (algebraMap X.ring
      (Localization.AtPrime (RingHom.ker φ))) id)) p.1 := by
    rintro ⟨c, a⟩ ⟨rfl, ha⟩
    refine (Ideal.map_le_iff_le_comap.2 fun g hg => ?_ : X.eqs.map _ ≤ _) ha
    simpa using hl.mem_weightIdeal ⟨(1, g), ⟨rfl, hg⟩, rfl⟩
  have h1 := hl.isChain.lt_or_eq (by simp) hl₀.isChain.pairwise
    (fun q hq => ⟨hm₀ q hq, hl₀.isChain.pos q hq⟩) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hl₀.mem_weightIdeal ⟨hp.1, Ideal.mem_map_of_mem _ hp.2⟩)
  have h2 := hl₀.isChain.lt_or_eq (by simp) hl.isChain.pairwise (fun q hq => ?_)
    fun p hp => Ideal.mem_sup_left (hsub p hp)
  · rw [List.map_map] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact h2.1.symm
    · exact h1.1
  · refine ⟨?_, hl.isChain.pos q hq⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact hm _ (h.apply_eq_zero p hp)

/-- **The length of a centre** is at most the dimension of the quotient by the torus. -/
theorem length_le_of_mem_weights {v : List ℚ} (hv : v ∈ X.weights) : v.length ≤ d := by
  obtain ⟨φ, hφ, f, l, h, rfl⟩ := exists_isCentreNear_of_mem_weights hv
  obtain ⟨n, -, x, hx⟩ := X.exists_isChart φ hφ.1
  obtain ⟨S, hS⟩ := h.exists_isChart hx
  classical
  have := Fintype.ofFinite S
  have := card_le_of_isChart hφ.1 hS fun i j => orbitDeriv_eq_zero j h.apply_ne_zero fun t ht =>
    apply_act_eq_zero h ht _ (List.get_mem l i)
  simpa using this

end Stage

end FurtherNotions.WeightFiltration
