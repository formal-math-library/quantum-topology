/-
Reordering the factors of a tensor product.
-/
import Canon.Lemmas.FoamCategories.Comparison.TotalPotential

/-!
# Reordering factors

A permutation of factors gives an isomorphism of their tensor products by a sign: minus one to
the number of inverted pairs of odd parities and of odd homological degrees.

* `FoamCat.ColouredKR.transfer_permutation`: the homology does not depend on the order.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {m m' : ℕ} (e : Fin m ≃ Fin m')

/-- The sum of `a i * a j` over the pairs that `e` inverts. -/
def inversionSum (a : Fin m → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j ∧ e j < e i then a i * a j else 0

/-- **The change of the inversion sum** matches that of the sums before a place. -/
theorem even_inversionSum_sub (a : Fin m → ℤ) (i : Fin m) (Δ : ℤ) (hΔ : Odd Δ) :
    Even (inversionSum e (Function.update a i (a i + Δ)) +
        (∑ l ∈ Finset.univ.filter (· < e i), a (e.symm l)) -
      (inversionSum e a + ∑ j ∈ Finset.univ.filter (· < i), a j)) := by
  classical
  set A := ∑ j, if i < j ∧ e j < e i then a j else 0 with hA
  set B := ∑ j, if j < i ∧ e i < e j then a j else 0 with hB
  set C := ∑ j, if j < i ∧ e j < e i then a j else 0 with hC
  have hbefore : ∑ j ∈ Finset.univ.filter (· < i), a j = B + C := by
    rw [Finset.sum_filter, hB, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j < i
    · rcases lt_trichotomy (e j) (e i) with h' | h' | h'
      · simp [h, h', h'.not_gt]
      · exact absurd (e.injective h') h.ne
      · simp [h, h', h'.not_gt]
    · simp [h]
  have hafter : ∑ l ∈ Finset.univ.filter (· < e i), a (e.symm l) = A + C := by
    rw [Finset.sum_filter, ← e.sum_comp, hA, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e.symm_apply_apply]
    by_cases h : e j < e i
    · rcases lt_trichotomy j i with h' | h' | h'
      · simp [h, h', h'.not_gt]
      · exact absurd (congrArg e h') h.ne
      · simp [h, h', h'.not_gt]
    · simp [h]
  have hupd : inversionSum e (Function.update a i (a i + Δ)) =
      inversionSum e a + Δ * A + Δ * B := by
    simp only [inversionSum, hA, hB, Finset.mul_sum]
    have hrow : ∀ j, Δ * (if i < j ∧ e j < e i then a j else 0) =
        ∑ p, if p = i then (if p < j ∧ e j < e p then Δ * a j else 0) else 0 := fun j => by
      simp
    simp only [hrow]
    rw [Finset.sum_comm (f := fun j p => if p = i then _ else _)]
    have hcol : ∀ p, Δ * (if p < i ∧ e i < e p then a p else 0) =
        ∑ j, if j = i then (if p < j ∧ e j < e p then Δ * a p else 0) else 0 := fun p => by
      simp
    simp only [hcol, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : p < j ∧ e j < e p
    · have hne : p ≠ j := h.1.ne
      by_cases hp : p = i
      · subst hp
        simp [h, Ne.symm hne]
        ring
      · by_cases hj : j = i
        · subst hj
          simp [h, hne]
          ring
        · simp [h, hp, hj]
    · simp [h]
  rw [hupd, hbefore, hafter]
  obtain ⟨t, rfl⟩ := hΔ
  exact ⟨(A + B) * t + A, by ring⟩

variable {k σ : Type} [CommRing k] {F : Fin m → Factor k σ} {F' : Fin m' → Factor k σ}
  {wt : σ → ℤ} {γ : ℤ}

/-- Signs given by integers whose difference is even are equal. -/
theorem negOnePow_mul_eq_of_even {p q r s : ℤ} (h : Even (p + q - (r + s))) :
    (p.negOnePow : ℤ) * q.negOnePow = (r.negOnePow : ℤ) * s.negOnePow := by
  simp only [← Units.val_mul, ← Int.negOnePow_add, (Int.negOnePow_eq_iff _ _).2 h]

/-- **The homology does not depend on the order of the factors.** -/
theorem transfer_permutation (hT : IsTotalComplex F wt γ) (hF' : ∀ i, F' (e i) = F i)
    {w : Fin m → MvPolynomial σ k} (hM : ∀ i, (F i).IsMorphic wt γ (w i)) :
    IsTotalComplex F' wt γ ∧
      ∀ ε i j, Nonempty (totalHomology F wt ε i j ≃ₗ[k] totalHomology F' wt ε i j) := by
  classical
  obtain rfl : F = F' ∘ e := funext fun i => (hF' i).symm
  let E : (∀ i, (F' (e i)).Gen) ≃ ∀ l, (F' l).Gen := Equiv.piCongrLeft (fun l => (F' l).Gen) e
  have hE : ∀ g i, E g (e i) = g i := fun g i =>
    Equiv.piCongrLeft_apply_apply (fun l => (F' l).Gen) e g i
  let par : (∀ i, (F' (e i)).Gen) → Fin m → ℤ := fun g i => (((F' (e i)).parity (g i)).val : ℤ)
  let hom : (∀ i, (F' (e i)).Gen) → Fin m → ℤ := fun g i => (F' (e i)).homDegree (g i)
  let ε : (∀ i, (F' (e i)).Gen) → ℤ := fun g =>
    ((inversionSum e (par g)).negOnePow : ℤ) * (inversionSum e (hom g)).negOnePow
  have hε : ∀ g, ε g * ε g = 1 := fun g => by
    simp only [ε, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  let π₀ : Total (F' ∘ e) →ₗ[MvPolynomial σ k] Total F' :=
    Finsupp.linearCombination (MvPolynomial σ k) fun g =>
      Finsupp.single (E g) ((ε g : ℤ) : MvPolynomial σ k)
  have hbij : Function.Bijective π₀ := by
    let ρ : Total F' →ₗ[MvPolynomial σ k] Total (F' ∘ e) :=
      Finsupp.linearCombination (MvPolynomial σ k) fun g =>
        Finsupp.single (E.symm g) ((ε (E.symm g) : ℤ) : MvPolynomial σ k)
    refine Function.bijective_iff_has_inverse.2 ⟨ρ, fun x => ?_, fun y => ?_⟩
    · refine LinearMap.congr_fun (Finsupp.lhom_ext fun g p => ?_ : ρ ∘ₗ π₀ = LinearMap.id) x
      simp [π₀, ρ, mul_assoc, ← Int.cast_mul, hε]
    · refine LinearMap.congr_fun (Finsupp.lhom_ext fun g p => ?_ : π₀ ∘ₗ ρ = LinearMap.id) y
      simp [π₀, ρ, mul_assoc, ← Int.cast_mul, hε]
  have hupd : ∀ g i u, E (Function.update g i u) = Function.update (E g) (e i) u := fun g i u => by
    funext l
    obtain ⟨j, rfl⟩ := e.surjective l
    rw [hE]
    by_cases h : j = i
    · subst h
      simp
    · rw [Function.update_of_ne h, Function.update_of_ne (fun h' => h (e.injective h')), hE]
  have hcomm : ∀ (op : ∀ i, (F' i).Gen → (F' i).Gen →₀ MvPolynomial σ k)
      (before : (∀ i, (F' (e i)).Gen) → Fin m → ℤ) (before' : (∀ l, (F' l).Gen) → Fin m' → ℤ)
      (_ : ∀ g i u, op (e i) (g i) u ≠ 0 →
        (before g i).negOnePow * ε (Function.update g i u) =
          ε g * ((before' (E g) (e i)).negOnePow : ℤ)),
      ∀ g, π₀ (∑ i, ((before g i).negOnePow : ℤ) •
          (op (e i) (g i)).mapDomain (Function.update g i)) =
        ((ε g : ℤ) : MvPolynomial σ k) • ∑ l, ((before' (E g) l).negOnePow : ℤ) •
          (op l (E g l)).mapDomain (Function.update (E g) l) := by
    intro op before before' hsign g
    rw [map_sum, ← e.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hE, map_zsmul, ← Finsupp.sum_single (op (e i) (g i)), Finsupp.sum,
      Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum, map_sum, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finsupp.mapDomain_single, π₀, Finsupp.linearCombination_single, Finsupp.smul_single,
      hupd, zsmul_eq_mul, smul_eq_mul]
    congr 1
    have h := congrArg (fun z : ℤ => (z : MvPolynomial σ k))
      (hsign g i u (Finsupp.mem_support_iff.1 hu))
    simp only [Int.cast_mul] at h
    linear_combination op (e i) (g i) u * h
  have hinv : ∀ g i u, par (Function.update g i u) =
      Function.update (par g) i (((F' (e i)).parity u).val : ℤ) ∧
        hom (Function.update g i u) = Function.update (hom g) i ((F' (e i)).homDegree u) :=
    fun g i u => by
      constructor <;> funext l <;> by_cases h : l = i <;>
        first
        | (subst h; simp [par, hom])
        | simp [par, hom, h]
  have hsumP : ∀ g i, parityBefore F' (E g) (e i) =
      ∑ l ∈ Finset.univ.filter (· < e i), par g (e.symm l) := fun g i =>
    Finset.sum_congr rfl fun l _ => by
      obtain ⟨j, rfl⟩ := e.surjective l
      rw [hE, e.symm_apply_apply]
  have hsumH : ∀ g i, homDegreeBefore F' (E g) (e i) =
      ∑ l ∈ Finset.univ.filter (· < e i), hom g (e.symm l) := fun g i =>
    Finset.sum_congr rfl fun l _ => by
      obtain ⟨j, rfl⟩ := e.surjective l
      rw [hE, e.symm_apply_apply]
  have hsd : ∀ g i u, (F' (e i)).d (g i) u ≠ 0 →
      (parityBefore (F' ∘ e) g i).negOnePow * ε (Function.update g i u) =
        ε g * ((parityBefore F' (E g) (e i)).negOnePow : ℤ) := by
    intro g i u hu
    obtain ⟨hp, hh⟩ := Prod.ext_iff.1 (not_imp_comm.1 ((hM i).d_mem (g i) u).1 hu)
    simp only at hp hh
    obtain ⟨h₁, h₂⟩ := hinv g i u
    have hhom : Function.update (hom g) i ((F' (e i)).homDegree u) = hom g := by
      rw [show (F' (e i)).homDegree u = hom g i from hh, Function.update_eq_self]
    have hodd : Odd ((((F' (e i)).parity u).val : ℤ) - par g i) := by
      rw [show (F' (e i)).parity u = (F' (e i)).parity (g i) + 1 from hp]
      simp only [par]
      generalize (F' (e i)).parity (g i) = x
      fin_cases x <;> decide
    have hev := even_inversionSum_sub e (par g) i _ hodd
    rw [add_sub_cancel] at hev
    simp only [ε, h₁, h₂, hhom]
    rw [hsumP,
      show parityBefore (F' ∘ e) g i = ∑ j ∈ Finset.univ.filter (· < i), par g j from rfl]
    set q : ℤ := ((inversionSum e (hom g)).negOnePow : ℤ)
    have key := negOnePow_mul_eq_of_even (p := inversionSum e (Function.update (par g) i _))
      (q := ∑ j ∈ Finset.univ.filter (· < i), par g j) (r := inversionSum e (par g))
      (s := ∑ l ∈ Finset.univ.filter (· < e i), par g (e.symm l))
      (by
        obtain ⟨t, ht⟩ := hev
        exact ⟨t - ∑ l ∈ Finset.univ.filter (· < e i), par g (e.symm l) +
          ∑ j ∈ Finset.univ.filter (· < i), par g j, by linarith⟩)
    linear_combination q * key
  have hsδ : ∀ g i u, (F' (e i)).δ (g i) u ≠ 0 →
      (homDegreeBefore (F' ∘ e) g i).negOnePow * ε (Function.update g i u) =
        ε g * ((homDegreeBefore F' (E g) (e i)).negOnePow : ℤ) := by
    intro g i u hu
    obtain ⟨hp, hh⟩ := (hM i).δ_label (g i) u hu
    obtain ⟨h₁, h₂⟩ := hinv g i u
    have hpar : Function.update (par g) i (((F' (e i)).parity u).val : ℤ) = par g := by
      rw [show (((F' (e i)).parity u).val : ℤ) = par g i from
        congrArg (fun x : ZMod 2 => (x.val : ℤ)) hp, Function.update_eq_self]
    have hev := even_inversionSum_sub e (hom g) i 1 odd_one
    simp only [ε, h₁, h₂, hpar]
    rw [show (F' (e i)).homDegree u = hom g i + 1 from hh,
      hsumH,
      show homDegreeBefore (F' ∘ e) g i = ∑ j ∈ Finset.univ.filter (· < i), hom g j from rfl]
    set q : ℤ := ((inversionSum e (par g)).negOnePow : ℤ)
    have key := negOnePow_mul_eq_of_even
      (p := inversionSum e (Function.update (hom g) i (hom g i + 1)))
      (q := ∑ j ∈ Finset.univ.filter (· < i), hom g j) (r := inversionSum e (hom g))
      (s := ∑ l ∈ Finset.univ.filter (· < e i), hom g (e.symm l))
      (by
        obtain ⟨t, ht⟩ := hev
        exact ⟨t - ∑ l ∈ Finset.univ.filter (· < e i), hom g (e.symm l) +
          ∑ j ∈ Finset.univ.filter (· < i), hom g j, by linarith⟩)
    linear_combination q * key
  refine transfer_totalHomology_bijective hT (π₀.restrictScalars k) (fun x => ?_) (fun x => ?_)
    (fun ε' i j x hx => ?_) hbij
  · refine LinearMap.congr_fun (Finsupp.lhom_ext fun g p => ?_ :
      π₀ ∘ₗ totalD (F' ∘ e) = totalD F' ∘ₗ π₀) x
    simp only [LinearMap.comp_apply, totalD, π₀, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_single, smul_eq_mul]
    rw [mul_smul]
    exact congrArg (p • ·)
      (hcomm (fun i => (F' i).d) (parityBefore (F' ∘ e)) (parityBefore F') hsd g)
  · refine LinearMap.congr_fun (Finsupp.lhom_ext fun g p => ?_ :
      π₀ ∘ₗ totalDelta (F' ∘ e) = totalDelta F' ∘ₗ π₀) x
    simp only [LinearMap.comp_apply, totalDelta, π₀, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_single, smul_eq_mul]
    rw [mul_smul]
    exact congrArg (p • ·)
      (hcomm (fun i => (F' i).δ) (homDegreeBefore (F' ∘ e)) (homDegreeBefore F') hsδ g)
  · rw [totalPiece_eq] at hx ⊢
    refine (map_mem_gradedPiece (f := id) (γ := 0) (φ := RingHom.id _) (fun _ _ h => h)
      (T := π₀) (fun g => ?_) hx : π₀ x ∈ _) |> fun h => by simpa using h
    simp only [π₀, Finsupp.linearCombination_single, one_smul, id, add_zero]
    rw [← mul_one ((ε g : ℤ) : MvPolynomial σ k), ← smul_eq_mul, ← Finsupp.smul_single,
      Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ _
    have hl : totalLabel (F' ∘ e) g = totalLabel F' (E g) := by
      simp only [totalLabel, ← e.sum_comp, hE]
      rfl
    have hd' : totalDegree (F' ∘ e) g = totalDegree F' (E g) := by
      simp only [totalDegree, ← e.sum_comp, hE]
      rfl
    rw [hl, hd']
    exact single_one_mem_gradedPiece _

end FoamCat.ColouredKR
