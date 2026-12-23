/-
The surgery formula for the series of a vertex of a plumbing graph.
-/
import Canon.Lemmas.Checks.Plumbing.WeaklyNegativeDefinite
import Canon.Lemmas.GukovManolescu.SeifertFraming
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Chain

/-!
# The surgery formula of a plumbing series

Attaching a chain at the vertex `v` of a unimodular graph turns the series of `v` into the q-series
of the new graph, if that graph is weakly negative definite: by the Schur complement the exponent at
a label `(ℓ, η e_end)` is that at `ℓ` minus `r u² / p` up to a constant, with `u = (μ ± 1/r) / 2`,
`μ = (M⁻¹ ℓ)_v`.  The residue of the label of a spinᶜ structure is `-p / 2` times the first entry on
the chain of its preimage under the new linking matrix; for an even series the opposite residue
gives the same.

## Main results

* `FurtherTheorems.PlumbedSurgery.isWeaklyNegativeDefinite`: negative definite graphs are weakly so.
* `FurtherTheorems.PlumbedSurgery.surgery_formula_neg`: the surgery formula.
* `FurtherTheorems.PlumbedSurgery.laplaceCoeff_neg`: the opposite residue.
-/

open Matrix Plumbing Plumbing.Graph GukovManolescu

namespace FurtherTheorems.PlumbedSurgery

variable {s : ℕ} {Γ : Graph s} {v : Fin s} {φ : ℤ → HahnSeries ℚ ℚ} {σ d₀ : ℚ}

/-- A negative definite graph is weakly negative definite. -/
theorem isWeaklyNegativeDefinite (h : Γ.IsNegativeDefinite) : Γ.IsWeaklyNegativeDefinite := by
  classical
  have hu : IsUnit (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det := by
    have h1 := (isUnit_iff_isUnit_det _).1 (PosDef.isUnit h)
    rw [det_neg] at h1
    exact isUnit_of_mul_isUnit_right h1
  refine ⟨fun h0 => ?_, fun x _ hx => ?_⟩
  · have h1 := (Int.castRingHom ℚ).map_det Γ.linkingMatrix
    rw [RingHom.mapMatrix_apply, h0, map_zero] at h1
    exact hu.ne_zero h1.symm
  · have h1 := (PosDef.inv h).dotProduct_mulVec_pos hx
    have h2 : (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)))⁻¹ =
        -(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ :=
      inv_eq_right_inv (by rw [neg_mul_neg, mul_nonsing_inv _ hu])
    rw [h2, neg_mulVec, dotProduct_neg, star_trivial] at h1
    linarith

/-- **The surgery formula.**  For a chain `w` that makes the graph weakly negative definite and has
the surgery coefficient `p / r`, the labels correspond to the residues `β` modulo `p`, and the
q-series is a sign times a power of `q` times the Laplace transform of the series. -/
theorem surgery_formula_neg (hdet : IsUnit Γ.linkingMatrix.det)
    (hσ : σ = 1 ∨ σ = -1)
    (hφ : ∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
      Γ.knotPower v l = k ∧ Γ.knotExponent l + d₀ = e}, Γ.knotWeight v l)
    {p : ℤ} {r : ℕ} (hp : p ≠ 0) (hr : 0 < r) (hpr : IsCoprime p (r : ℤ)) {n : ℕ}
    (w : Fin (n + 1) → ℤ) (hweak : (Γ.attachChain v w).IsWeaklyNegativeDefinite)
    (hcoef : (((p : ℚ) / r : ℚ) : WithTop ℚ) = Γ.seifertCoefficient v w)
    {β : (Fin (s + (n + 1)) → ℤ) → ℚ}
    (hβ : β = fun a => -(p * (((Γ.attachChain v w).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
      fun i => (a i : ℚ)) (Fin.natAdd s 0)) / 2) :
    ∃ (ε : ℤˣ) (e₀ : ℚ),
      (∀ a, (Γ.attachChain v w).IsSpinCLabel a → ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
      (∀ a a', (Γ.attachChain v w).IsSpinCLabel a → (Γ.attachChain v w).IsSpinCLabel a' →
        ((∃ i : ℤ, β a - β a' = p * i) ↔ (Γ.attachChain v w).SameSpinCLabel a a')) ∧
      (∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧
        ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
      ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
        IsLaplaceDefined p r (β a) (surgerySeries r φ) ∧
        ∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
          laplaceCoeff p r (β a) (surgerySeries r φ) (e - e₀) := by
  classical
  set Γ' := Γ.attachChain v w with hΓ'
  set M' : Matrix (Fin (s + (n + 1))) (Fin (s + (n + 1))) ℚ :=
    Γ'.linkingMatrix.map (Int.cast : ℤ → ℚ) with hM'
  set M₀ : Matrix (Fin s) (Fin s) ℚ := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hM₀
  -- the chain
  obtain ⟨hPR, A, hA, hrel⟩ := exists_chain_elimination w
  set P : ℤ := (chainPair (List.ofFn w)).1
  set R : ℤ := (chainPair (List.ofFn w)).2 with hR
  set g : ℤ := Γ.linkingMatrix⁻¹ v v with hg
  have hgq : M₀⁻¹ v v = (g : ℚ) := by rw [hM₀, map_inv_linkingMatrix hdet]; rfl
  have hRne : R ≠ 0 := fun h => by
    rw [seifertCoefficient_eq_of_det_ne_zero Γ hdet.ne_zero, if_pos h] at hcoef
    exact WithTop.coe_ne_top hcoef
  obtain ⟨τ, hτ, hτR, hτP⟩ : ∃ τ : ℤ, IsUnit τ ∧ τ * R = r ∧ τ * (P - g * R) = p := by
    have hcross : p * R = (P - g * R) * r := by
      rw [seifertCoefficient_eq_of_det_ne_zero Γ hdet.ne_zero, if_neg hRne, WithTop.coe_eq_coe,
        chainFraction, ← hM₀, hgq] at hcoef
      have hR' : (R : ℚ) ≠ 0 := Int.cast_ne_zero.2 hRne
      have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
      rw [← hR] at hcoef
      field_simp at hcoef
      have h : ((p * R : ℤ) : ℚ) = (((P - g * R) * r : ℤ) : ℚ) := by
        push_cast
        linarith
      exact Int.cast_injective h
    have hco : IsCoprime (P - g * R) R := by
      have h := hPR.add_mul_right_left (-g)
      rwa [neg_mul, ← sub_eq_add_neg] at h
    have h1 : R ∣ (r : ℤ) := hco.symm.dvd_of_dvd_mul_left ⟨p, by rw [← hcross, mul_comm]⟩
    have h2 : (r : ℤ) ∣ R := hpr.symm.dvd_of_dvd_mul_left ⟨P - g * R, by rw [hcross, mul_comm]⟩
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h2
    refine ⟨u, u.isUnit, by rw [mul_comm]; exact hu, mul_right_cancel₀ (b := (r : ℤ)) (by omega) ?_⟩
    rw [mul_assoc, ← hcross, ← hu]
    ring
  set A' : Fin (n + 1) → ℤ := fun j => τ * A j with hA'
  set τ' : ℤ := A' (Fin.last n) with hτ'
  have hτ'1 : τ' = 1 ∨ τ' = -1 := Int.isUnit_iff.1 (hτ.mul hA)
  have hdet' : IsUnit M'.det := Checks.WeaklyNegativeDefinite.isUnit_det hweak
  -- solving with the new linking matrix
  set sol : (Fin (s + (n + 1)) → ℤ) → Fin (s + (n + 1)) → ℚ :=
    fun a => M'⁻¹ *ᵥ fun i => (a i : ℚ) with hsolDef
  have hMsol : ∀ a i, (M' *ᵥ sol a) i = (a i : ℚ) := fun a i => by
    rw [hsolDef, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet', one_mulVec]
  set top : (Fin (s + (n + 1)) → ℤ) → Fin s → ℤ := fun a i => a (Fin.castAdd (n + 1) i)
  set μ : (Fin (s + (n + 1)) → ℤ) → ℤ := fun a => Γ.knotPower v (top a)
  set y₀ : (Fin (s + (n + 1)) → ℤ) → ℚ := fun a => sol a (Fin.natAdd s 0)
  have hsplit : ∀ a, Fin.append (fun i => sol a (Fin.castAdd (n + 1) i))
      (fun j => sol a (Fin.natAdd s j)) = sol a := fun a => funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hrowC : ∀ a j, chainRow w (sol a (Fin.castAdd (n + 1) v))
      (fun j => sol a (Fin.natAdd s j)) j = (a (Fin.natAdd s j) : ℚ) := fun a j => by
    rw [← hMsol a, ← hsplit a, hM', hΓ', linkingMatrix_attachChain_mulVec_natAdd, hsplit]
  have hrowT : ∀ a i, (M₀ *ᵥ fun i => sol a (Fin.castAdd (n + 1) i)) i +
      (if i = v then y₀ a else 0) = (top a i : ℚ) := fun a i => by
    show _ = (a (Fin.castAdd (n + 1) i) : ℚ)
    rw [← hMsol a, ← hsplit a, hM', hΓ', linkingMatrix_attachChain_mulVec_castAdd, hsplit]
  have hx : ∀ a i, sol a (Fin.castAdd (n + 1) i) =
      ((Γ.linkingMatrix⁻¹ *ᵥ top a) i : ℚ) - y₀ a * (Γ.linkingMatrix⁻¹ i v : ℚ) := fun a i => by
    have hv : M₀ *ᵥ (fun i => sol a (Fin.castAdd (n + 1) i)) =
        (fun i => (top a i : ℚ)) - y₀ a • (Pi.single v 1 : Fin s → ℚ) := funext fun i => by
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, ← hrowT a i]
      split_ifs <;> simp
    have hu : IsUnit M₀.det := by
      rw [hM₀]
      have h := hdet.map (Int.castRingHom ℚ)
      rwa [RingHom.map_det] at h
    have h := congrFun (congrArg (M₀⁻¹ *ᵥ ·) hv) i
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec] at h
    rw [h, hM₀, map_inv_linkingMatrix hdet, mulVec_sub, mulVec_smul, mulVec_single_one]
    simp [-Fin.natAdd_last, mulVec, dotProduct]
  have hy : ∀ a, (p : ℚ) * y₀ a =
      ∑ j, (A' j : ℚ) * (a (Fin.natAdd s j) : ℚ) - r * (μ a : ℚ) := fun a => by
    have h := hrel (sol a (Fin.castAdd (n + 1) v)) (fun j => sol a (Fin.natAdd s j))
    simp only [hrowC] at h
    rw [hx a v, ← hg] at h
    have hP' : ((τ : ℚ) * (P - g * R)) = p := by exact_mod_cast hτP
    have hR' : (τ : ℚ) * R = r := by exact_mod_cast hτR
    simp only [hA', Int.cast_mul, mul_assoc, ← Finset.mul_sum]
    rw [← h, ← hP', ← hR']
    simp only [μ, knotPower, y₀]
    ring
  replace hβ : β = fun a => -((p : ℚ) * y₀ a) / 2 := hβ
  -- labels
  have hdegT : ∀ i, Γ'.degree (Fin.castAdd (n + 1) i) = Γ.knotDegree v i := fun i =>
    degree_attachChain_castAdd Γ v w i
  have hdegC : ∀ j, Γ'.degree (Fin.natAdd s j) = if j = Fin.last n then 1 else 2 := fun j =>
    degree_attachChain_natAdd Γ v w j
  have htop : ∀ a, Γ'.IsSpinCLabel a → Γ.IsKnotLabel v (top a) := fun a ha i => by
    rw [← hdegT i]
    exact ha (Fin.castAdd (n + 1) i)
  have hsame : ∀ a a', Γ'.IsSpinCLabel a → Γ'.IsSpinCLabel a' →
      ((∃ i : ℤ, β a - β a' = p * i) ↔ Γ'.SameSpinCLabel a a') := by
    intro a a' ha ha'
    choose d hd using fun i => Int.modEq_iff_dvd.1 ((ha i).trans (ha' i).symm)
    have hsub : sol a' - sol a = (2 : ℚ) • sol d := by
      show M'⁻¹ *ᵥ _ - M'⁻¹ *ᵥ _ = (2 : ℚ) • M'⁻¹ *ᵥ _
      rw [← mulVec_sub, ← mulVec_smul]
      congr 1
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast hd i
    have hβd : β a - β a' = p * y₀ d := by
      have h := congrFun hsub (Fin.natAdd s 0)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      simp only [hβ, y₀]
      linear_combination (p : ℚ) / 2 * h
    constructor
    · rintro ⟨i, hi⟩
      rw [hβd] at hi
      have hy0 : y₀ d = i := mul_left_cancel₀ (Int.cast_ne_zero.2 hp) hi
      have hxint : ∀ j, ∃ z : ℤ, sol d (Fin.castAdd (n + 1) j) = z := fun j =>
        ⟨(Γ.linkingMatrix⁻¹ *ᵥ top d) j - i * Γ.linkingMatrix⁻¹ j v, by
          rw [hx d j, hy0]; push_cast; rfl⟩
      obtain ⟨xv, hxv⟩ := hxint v
      have hint : ∀ j, ∃ z : ℤ, sol d j = z := fun j =>
        Fin.addCases hxint (fun j => exists_int_of_chainRow w
          (fun j => sol d (Fin.natAdd s j)) xv i hy0 _ (fun j => hxv ▸ hrowC d j) j) j
      choose z hz using hint
      refine ⟨z, funext fun j => ?_⟩
      have h : (((Γ'.linkingMatrix *ᵥ z) j : ℤ) : ℚ) = (d j : ℚ) := by
        rw [← hMsol d j]
        simp [-Fin.natAdd_last, mulVec, dotProduct, hM', hz]
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [Int.cast_injective h, hd j]
    · rintro ⟨z, hz⟩
      refine ⟨z (Fin.natAdd s 0), ?_⟩
      rw [hβd]
      congr 1
      have hdz : d = Γ'.linkingMatrix *ᵥ z := funext fun j => by
        have := congrFun hz j
        simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
        linarith [hd j]
      show (M'⁻¹ *ᵥ _) _ = _
      rw [show (fun i => (d i : ℚ)) = M' *ᵥ fun i => (z i : ℚ) from funext fun j => by
          simp [-Fin.natAdd_last, hdz, hM', mulVec, dotProduct],
        mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', one_mulVec]
  -- the exponent on the support
  set last : Fin (s + (n + 1)) := Fin.natAdd s (Fin.last n) with hlast
  set ext : (Fin s → ℤ) → ℤ → Fin (s + (n + 1)) → ℤ :=
    fun l η => Fin.append l (Pi.single (Fin.last n) η) with hext
  have hext_top : ∀ l η, top (ext l η) = l := fun l η => funext fun i => by
    simp [-Fin.natAdd_last, top, hext]
  have hext_y : ∀ l η, (p : ℚ) * y₀ (ext l η) = τ' * η - r * (Γ.knotPower v l : ℚ) := by
    intro l η
    rw [hy]
    simp only [μ, hext_top]
    rw [Finset.sum_eq_single (Fin.last n) (fun j _ hj => by
      simp [-Fin.natAdd_last, hext, hj]) (by simp)]
    simp [-Fin.natAdd_last, hext, hτ']
  set K : ℚ := sol (ext 0 1) last with hK
  have hexp : ∀ l η, η ^ 2 = 1 → ∑ i, (ext l η i : ℚ) * sol (ext l η) i =
      -4 * Γ.knotExponent l + ((r : ℚ) * Γ.knotPower v l - τ' * η) ^ 2 / (r * p) +
        (K - 1 / (r * p)) := by
    intro l η hη
    have hη' : (η : ℚ) ^ 2 = 1 := by exact_mod_cast hη
    have hτ2 : (τ' : ℚ) ^ 2 = 1 := by rcases hτ'1 with h | h <;> simp [-Fin.natAdd_last, h]
    have hM'symm : M'⁻¹ᵀ = M'⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hM', ← transpose_map, (linkingMatrix_isSymm Γ').eq]
    have hadd : ext l η = ext l 0 + η • ext 0 1 := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [-Fin.natAdd_last, hext, Pi.single_apply]
    have hlastV : sol (ext l η) last = sol (ext l 0) last + η * K := by
      show (M'⁻¹ *ᵥ _) _ = (M'⁻¹ *ᵥ _) _ + _ * (M'⁻¹ *ᵥ _) _
      rw [show (fun i => (ext l η i : ℚ)) = (fun i => (ext l 0 i : ℚ)) +
        (η : ℚ) • fun i => (ext 0 1 i : ℚ) from funext fun i => by
          simp only [hadd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          rfl, mulVec_add, mulVec_smul]
      rfl
    have hsymm : sol (ext l 0) last = ∑ i, (ext l 0 i : ℚ) * sol (ext 0 1) i := by
      have he1 : ∀ i, (ext 0 1 i : ℚ) = (Pi.single last 1 : Fin (s + (n + 1)) → ℚ) i := fun i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp [-Fin.natAdd_last, hext, hlast, castAdd_ne_natAdd]
        · simp [-Fin.natAdd_last, hext, hlast, Pi.single_apply, Fin.natAdd_inj]
      show (M'⁻¹ *ᵥ _) last = (fun i => (ext l 0 i : ℚ)) ⬝ᵥ M'⁻¹ *ᵥ _
      rw [funext he1, dotProduct_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, hM'symm]
    have hsum : ∀ l η (f : Fin (s + (n + 1)) → ℚ), ∑ i, (ext l η i : ℚ) * f i =
        ∑ i, (l i : ℚ) * f (Fin.castAdd (n + 1) i) + η * f last := by
      intro l η f
      rw [Fin.sum_univ_add]
      congr 1
      · simp [-Fin.natAdd_last, hext]
      · rw [Finset.sum_eq_single (Fin.last n) (fun j _ hj => by
          simp [-Fin.natAdd_last, hext, hj]) (by simp)]
        simp [-Fin.natAdd_last, hext, hlast]
    have hμ : ∑ i, (l i : ℚ) * (Γ.linkingMatrix⁻¹ i v : ℚ) = Γ.knotPower v l := by
      simp only [knotPower, mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.transpose_apply Γ.linkingMatrix⁻¹ v i, Matrix.transpose_nonsing_inv,
        (linkingMatrix_isSymm Γ).eq, mul_comm]
    have hq : ∑ i, (l i : ℚ) * ((Γ.linkingMatrix⁻¹ *ᵥ l) i : ℚ) = -4 * Γ.knotExponent l := by
      simp only [knotExponent, dotProduct, Int.cast_sum, Int.cast_mul]
      ring
    rw [hsum, hlastV, hsymm, hsum]
    simp only [hx, hext_top, mul_sub, Finset.sum_sub_distrib, Int.cast_zero, zero_mul, add_zero,
      mul_left_comm _ (y₀ _), ← Finset.mul_sum, hμ, hq]
    have h1 := hext_y l η
    have h2 := hext_y 0 1
    have h00 : ∑ i, (l i : ℚ) * ((Γ.linkingMatrix⁻¹ *ᵥ (0 : Fin s → ℤ)) i : ℚ) = 0 := by simp
    have hz : (Γ.knotPower v (0 : Fin s → ℤ) : ℚ) = 0 := by simp [-Fin.natAdd_last, knotPower]
    rw [hz, Int.cast_one, mul_one, mul_zero, sub_zero] at h2
    rw [h00]
    have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
    have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    field_simp
    linear_combination (-(r : ℚ) * Γ.knotPower v l) * h1 +
      (-(r : ℚ) * η * Γ.knotPower v l) * h2 + ((r : ℚ) * p * K - (τ' : ℚ) ^ 2) * hη' - hτ2
  set C₀ : ℚ := (3 * ((Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℚ) -
    ∑ i, (Γ'.weight i : ℚ)) / 4 with hC₀
  set e₀ : ℚ := C₀ - (K - 1 / (r * p)) / 4 - d₀ with he₀
  have hzhat : ∀ l η, η ^ 2 = 1 → Γ'.zhatExponent (ext l η) =
      e₀ + (Γ.knotExponent l + d₀ - ((r : ℚ) * Γ.knotPower v l - τ' * η) ^ 2 / (4 * (r * p))) := by
    intro l η hη
    rw [zhatExponent, ← hC₀, show dotProduct (fun i => (ext l η i : ℚ))
      ((Γ'.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun i => (ext l η i : ℚ)) =
      ∑ i, (ext l η i : ℚ) * sol (ext l η) i from rfl, hexp l η hη, he₀]
    ring
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : ℚ) * σ = -(τ' : ℚ) *
      (-1) ^ (Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia := by
    rcases hσ with rfl | rfl <;> rcases hτ'1 with h | h <;>
      rcases neg_one_pow_eq_or ℚ (Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia with
        h' | h' <;>
      rw [h, h'] <;> solve | (refine ⟨1, ?_⟩; norm_num) | (refine ⟨-1, ?_⟩; norm_num)
  have hint : ∀ a, Γ'.IsSpinCLabel a → ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2 := by
    intro a ha
    have hodd : Odd ((r : ℤ) * μ a - ∑ j, A' j * a (Fin.natAdd s j) - r + 1) → False := by
      intro h
      rw [← Int.not_even_iff_odd] at h
      apply h
      rw [← ZMod.intCast_eq_zero_iff_even]
      push_cast
      have hμ2 : (μ a : ZMod 2) = 1 := (ZMod.intCast_eq_one_iff_odd).2
        (odd_knotPower hdet (htop a ha))
      rw [hμ2, Finset.sum_eq_single (Fin.last n) ?_ (by simp)]
      · have h1 : (a (Fin.natAdd s (Fin.last n)) : ZMod 2) = 1 := by
          have := (ZMod.intCast_eq_intCast_iff _ _ 2).2 (ha (Fin.natAdd s (Fin.last n)))
          simpa [-Fin.natAdd_last, hdegC] using this
        have h2 : (A' (Fin.last n) : ZMod 2) = 1 := by
          rcases hτ'1 with h | h <;> rw [← hτ', h] <;> decide
        rw [h1, h2]
        ring
      · intro j _ hj
        have := (ZMod.intCast_eq_intCast_iff _ _ 2).2 (ha (Fin.natAdd s j))
        simp [-Fin.natAdd_last, hdegC, hj] at this
        rw [this]
        simp [-Fin.natAdd_last, show (2 : ZMod 2) = 0 from rfl]
    obtain ⟨i, hi⟩ := Int.not_odd_iff_even.1 hodd
    refine ⟨i, ?_⟩
    have hi' : ((r : ℚ) * μ a - ∑ j, (A' j : ℚ) * a (Fin.natAdd s j) - r + 1) = i + i := by
      exact_mod_cast hi
    simp only [hβ, hy]
    linarith
  -- the monomials of the transform
  set u : (Fin s → ℤ) × ℤ → ℚ := fun q => ((Γ.knotPower v q.1 : ℚ) + q.2 / r) / 2 with hu
  set E : (Fin s → ℤ) × ℤ → ℚ := fun q =>
    Γ.knotExponent q.1 + d₀ - r * u q ^ 2 / p with hE
  have hcoeffAt : ∀ x X : ℚ, (coeffAtExponent φ x).coeff X = σ * ∑ᶠ l ∈ {l : Fin s → ℤ |
      Γ.IsKnotLabel v l ∧ (Γ.knotPower v l : ℚ) = 2 * x ∧ Γ.knotExponent l + d₀ = X},
      Γ.knotWeight v l := by
    intro x X
    unfold coeffAtExponent
    split_ifs with h
    · rw [hφ]
      refine congrArg _ (finsum_mem_congr (Set.ext fun l => ?_) fun _ _ => rfl)
      have hnum : ((2 * x).num : ℚ) = 2 * x := Rat.coe_int_num_of_den_eq_one h
      simp only [Set.mem_ofPred_eq]
      conv_rhs => rw [← hnum, Int.cast_inj]
    · rw [HahnSeries.coeff_zero, show {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧
          (Γ.knotPower v l : ℚ) = 2 * x ∧ Γ.knotExponent l + d₀ = X} = ∅ from
        Set.eq_empty_iff_forall_notMem.2 fun l hl => h (hl.2.1 ▸ Rat.den_intCast _)]
      simp
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  -- the label of a monomial
  set vec : (Fin s → ℤ) × ℤ → Fin (s + (n + 1)) → ℤ := fun q => ext q.1 (-τ' * q.2) with hvec
  have hτsq : τ' * τ' = 1 := by rcases hτ'1 with h | h <;> rw [h] <;> rfl
  have hτ0 : τ' ≠ 0 := fun h => by simp [h] at hτsq
  have hvlab : ∀ q : (Fin s → ℤ) × ℤ, Γ.IsKnotLabel v q.1 → (q.2 = 1 ∨ q.2 = -1) →
      Γ'.IsSpinCLabel (vec q) := by
    intro q hl hq j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [hdegT]
      simpa [hvec, hext] using hl j
    · rw [hdegC]
      simp only [hvec, hext, Fin.append_right, Pi.single_apply]
      split_ifs
      · rcases hτ'1 with h | h <;> rcases hq with h' | h' <;> rw [h, h'] <;> decide
      · decide
  have hvinj : Function.Injective vec := fun q q' h => by
    refine Prod.ext (funext fun i => ?_) ?_
    · simpa [hvec, hext] using congrFun h (Fin.castAdd (n + 1) i)
    · simpa [hvec, hext, hτ0, -Fin.natAdd_last] using congrFun h (Fin.natAdd s (Fin.last n))
  have hβu : ∀ q, β (vec q) = r * u q := fun q => by
    have h2 : (τ' : ℚ) * τ' = 1 := by exact_mod_cast hτsq
    simp only [hβ, hvec, hext_y, hu]
    push_cast
    field_simp
    linear_combination (q.2 : ℚ) * h2
  have hexpE : ∀ q : (Fin s → ℤ) × ℤ, (q.2 = 1 ∨ q.2 = -1) →
      Γ'.zhatExponent (vec q) = e₀ + E q := by
    intro q hq
    have hsq : (-τ' * q.2) ^ 2 = 1 := by
      rcases hq with h | h <;> rw [h] <;> linear_combination hτsq
    simp only [hvec, hzhat q.1 _ hsq, hE, hu]
    have h2 : (τ' : ℚ) * τ' = 1 := by exact_mod_cast hτsq
    have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
    push_cast
    rw [show (τ' : ℚ) * (-(τ' : ℚ) * (q.2 : ℚ)) = -(q.2 : ℚ) by
      linear_combination (-(q.2 : ℚ)) * h2]
    field_simp
    ring
  have hweight : ∀ q : (Fin s → ℤ) × ℤ, (q.2 = 1 ∨ q.2 = -1) →
      ∏ i, vertexCoeff (Γ'.degree i) (vec q i) = Γ.knotWeight v q.1 * (-τ' * q.2 : ℤ) := by
    intro q hq2
    rw [Fin.prod_univ_add, knotWeight]
    congr 1
    · simp [hvec, hext, hdegT]
    · rw [Finset.prod_eq_single (Fin.last n)]
      · simp only [hdegC, if_true, hvec, hext, Fin.append_right, Pi.single_eq_same,
          vertexCoeff_one]
        rcases hτ'1 with h | h <;> rcases hq2 with h' | h' <;> rw [h, h'] <;> norm_num
      · intro j _ hj
        simp [hvec, hext, hdegC, hj, vertexCoeff_two]
      · simp
  have hfinE : ∀ N : ℚ, {q : (Fin s → ℤ) × ℤ | Γ.IsKnotLabel v q.1 ∧ (q.2 = 1 ∨ q.2 = -1) ∧
      Γ.knotWeight v q.1 ≠ 0 ∧ E q ≤ N}.Finite := by
    intro N
    refine ((Checks.WeaklyNegativeDefinite.finite_setOf_le hweak (e₀ + N)).preimage
      hvinj.injOn).subset ?_
    rintro q ⟨-, h2, h3, h4⟩
    refine ⟨by rw [hexpE q h2]; linarith, fun i => ?_⟩
    have h6 : ∏ i, vertexCoeff (Γ'.degree i) (vec q i) ≠ 0 := by
      have h5 : q.2 ≠ 0 := by rcases h2 with h | h <;> rw [h] <;> decide
      rw [hweight q h2]
      exact mul_ne_zero h3 (Int.cast_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 hτ0) h5))
    exact Finset.prod_ne_zero_iff.1 h6 i (Finset.mem_univ i)
  refine ⟨ε, e₀, hint, hsame, ?_, fun a ha => ⟨?_, fun e => ?_⟩⟩
  · -- every residue occurs
    intro i
    set t₀ : Fin (s + (n + 1)) → ℤ := fun j => (Γ'.degree j : ℤ)
    have hβ₀ : ∀ t : ℤ, β (t₀ + Pi.single last (2 * t)) = β t₀ - τ' * t := by
      intro t
      have htop' : top (t₀ + Pi.single last (2 * t)) = top t₀ := funext fun j => by
        simp [-Fin.natAdd_last, top, hlast, castAdd_ne_natAdd]
      simp only [hβ, hy, μ, htop', Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (Fin.last n) (f := fun j =>
          (A' j : ℚ) * ((Pi.single last (2 * t) : Fin (s + (n + 1)) → ℤ) (Fin.natAdd s j) : ℚ))
        (fun j _ hj => by simp [-Fin.natAdd_last, hlast, Fin.natAdd_inj, hj]) (by simp)]
      simp [-Fin.natAdd_last, hlast, hτ']
      ring
    have hlab : ∀ t : ℤ, Γ'.IsSpinCLabel (t₀ + Pi.single last (2 * t)) := fun t j => by
      by_cases h : j = last
      · subst h
        simp [-Fin.natAdd_last, t₀, Int.modEq_iff_dvd]
      · simp [-Fin.natAdd_last, t₀, h]
    obtain ⟨i₀, hi₀⟩ := hint t₀ fun j => Int.ModEq.refl _
    refine ⟨_, hlab (τ' * (i₀ - i)), 0, ?_⟩
    rw [hβ₀, hi₀]
    have hτ2 : (τ' : ℚ) * τ' = 1 := by exact_mod_cast hτsq
    push_cast
    linear_combination ((i : ℚ) - i₀) * hτ2
  · -- the transform is defined
    intro N
    refine ((hfinE N).image fun q => (u q, Γ.knotExponent q.1 + d₀)).subset ?_
    rintro ⟨x, X⟩ ⟨-, hne, hlt⟩
    have hne' : (coeffAtExponent φ (x - 1 / (2 * r))).coeff X ≠ 0 ∨
        (coeffAtExponent φ (x + 1 / (2 * r))).coeff X ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (by rw [surgerySeries, HahnSeries.coeff_sub, hcon.1, hcon.2, sub_zero])
    simp only [hcoeffAt] at hne'
    rcases hne' with h | h <;>
      obtain ⟨l, ⟨hl, hlu, hlX⟩, hlw⟩ :=
        exists_ne_zero_of_finsum_mem_ne_zero (right_ne_zero_of_mul h)
    · have hux : u (l, 1) = x := by
        simp only [hu, hlu]; push_cast; field_simp; ring
      exact ⟨(l, 1), ⟨hl, Or.inl rfl, hlw, by simp only [hE, hux, hlX]; exact hlt.le⟩,
        Prod.ext hux hlX⟩
    · have hux : u (l, -1) = x := by
        simp only [hu, hlu]; push_cast; field_simp; ring
      exact ⟨(l, -1), ⟨hl, Or.inr rfl, hlw, by simp only [hE, hux, hlX]; exact hlt.le⟩,
        Prod.ext hux hlX⟩
  · -- the two sides are sums over the same finite set
    set cond : ℚ → Prop := fun x => ∃ i : ℤ, (r : ℚ) * x - β a = p * i with hcond
    set T : Finset ((Fin s → ℤ) × ℤ) :=
      (hfinE (e - e₀)).toFinset.filter fun q => cond (u q) ∧ E q = e - e₀ with hT
    have hmemT : ∀ q, q ∈ T ↔ Γ.IsKnotLabel v q.1 ∧ (q.2 = 1 ∨ q.2 = -1) ∧
        Γ.knotWeight v q.1 ≠ 0 ∧ cond (u q) ∧ E q = e - e₀ := fun q => by
      simp only [hT, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.le⟩, h.2.2.2⟩⟩
    have hR : laplaceCoeff p r (β a) (surgerySeries r φ) (e - e₀) =
        σ * ∑ q ∈ T, (q.2 : ℚ) * Γ.knotWeight v q.1 := by
      have hterm : ∀ x : ℚ, (if cond x then
          (surgerySeries r φ x).coeff (e - e₀ + r * x ^ 2 / p) else 0) =
          σ * ∑ q ∈ T.filter (fun q => u q = x), (q.2 : ℚ) * Γ.knotWeight v q.1 := by
        intro x
        split_ifs with hc
        · have hside : ∀ η : ℤ, η = 1 ∨ η = -1 →
              (coeffAtExponent φ (x - η / (2 * r))).coeff (e - e₀ + r * x ^ 2 / p) =
                σ * ∑ q ∈ (T.filter (fun q => u q = x)).filter (fun q => q.2 = η),
                  Γ.knotWeight v q.1 := by
            intro η hη
            have hset : {l : Fin s → ℤ | Γ.IsKnotLabel v l ∧ (Γ.knotPower v l : ℚ) =
                2 * (x - η / (2 * r)) ∧ Γ.knotExponent l + d₀ = e - e₀ + r * x ^ 2 / p} ∩
                Function.support (fun l => Γ.knotWeight v l) =
                ↑(((T.filter (fun q => u q = x)).filter (fun q => q.2 = η)).image Prod.fst) := by
              ext l
              simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, hmemT,
                Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support]
              constructor
              · rintro ⟨⟨hl, hlu, hlX⟩, hlw⟩
                have hux : u (l, η) = x := by simp only [hu, hlu]; field_simp; ring
                exact ⟨(l, η), ⟨⟨⟨hl, hη, hlw, by rw [hux]; exact hc,
                  by simp only [hE, hux, hlX]; ring⟩, hux⟩, rfl⟩, rfl⟩
              · rintro ⟨⟨l', η'⟩, ⟨⟨⟨hl, -, hlw, -, hEq⟩, hux⟩, rfl⟩, rfl⟩
                simp only [hE, hux] at hEq
                refine ⟨⟨hl, ?_, by linarith⟩, hlw⟩
                rw [← hux]
                simp only [hu]
                field_simp
                ring
            rw [hcoeffAt, ← finsum_mem_inter_support, hset, finsum_mem_coe_finset,
              Finset.sum_image]
            rintro ⟨l, η₁⟩ h₁ ⟨l', η₂⟩ h₂ (rfl : l = l')
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h₁ h₂
            exact Prod.ext rfl (h₁.2.trans h₂.2.symm)
          have hplus := hside 1 (Or.inl rfl)
          have hminus := hside (-1) (Or.inr rfl)
          rw [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add] at hminus
          rw [Int.cast_one] at hplus
          rw [surgerySeries, HahnSeries.coeff_sub, hplus, hminus,
            ← Finset.sum_filter_add_sum_filter_not (T.filter (fun q => u q = x))
              (fun q => q.2 = 1) (f := fun q => (q.2 : ℚ) * Γ.knotWeight v q.1),
            show (T.filter (fun q => u q = x)).filter (fun q => ¬ q.2 = 1) =
              (T.filter (fun q => u q = x)).filter (fun q => q.2 = -1) from
              Finset.filter_congr fun q hq => ⟨fun h => ((hmemT q).1
                (Finset.mem_filter.1 hq).1).2.1.resolve_left h, fun h => by rw [h]; decide⟩,
            show ∑ q ∈ (T.filter (fun q => u q = x)).filter (fun q => q.2 = 1),
                (q.2 : ℚ) * Γ.knotWeight v q.1 = _ from
              Finset.sum_congr rfl (g := fun q => Γ.knotWeight v q.1) fun q hq => by
                show (q.2 : ℚ) * _ = _
                rw [(Finset.mem_filter.1 hq).2, Int.cast_one, one_mul],
            show ∑ q ∈ (T.filter (fun q => u q = x)).filter (fun q => q.2 = -1),
                (q.2 : ℚ) * Γ.knotWeight v q.1 = _ from
              Finset.sum_congr rfl (g := fun q => -Γ.knotWeight v q.1) fun q hq => by
                show (q.2 : ℚ) * _ = _
                rw [(Finset.mem_filter.1 hq).2, Int.cast_neg, Int.cast_one, neg_one_mul],
            Finset.sum_neg_distrib]
          ring
        · rw [Finset.filter_eq_empty_iff.2 fun q hq hux => hc (by
            rw [← hux]; exact ((hmemT q).1 hq).2.2.2.1)]
          simp
      rw [laplaceCoeff, ← Finset.sum_fiberwise_of_maps_to (t := T.image u)
        (fun q hq => Finset.mem_image_of_mem u hq) (fun q => (q.2 : ℚ) * Γ.knotWeight v q.1),
        Finset.mul_sum]
      rw [finsum_eq_sum_of_support_subset (s := T.image u)]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hterm x]
      · intro x hx
        rw [Function.mem_support] at hx
        have hx' : σ * ∑ q ∈ T.filter (fun q => u q = x), (q.2 : ℚ) * Γ.knotWeight v q.1 ≠ 0 := by
          rw [← hterm x]
          exact fun h => hx h
        obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (right_ne_zero_of_mul hx')
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩)
    -- the labels in the class of `a`
    have hclass : ∀ q ∈ T, ∃ m, a + 2 • Γ'.linkingMatrix *ᵥ m = vec q := by
      intro q hq
      obtain ⟨hl, hq2, -, ⟨i, hi⟩, -⟩ := (hmemT q).1 hq
      obtain ⟨m, hm⟩ := (hsame a (vec q) ha (hvlab q hl hq2)).1
        ⟨-i, by rw [hβu, Int.cast_neg]; linarith⟩
      exact ⟨m, by rw [← hm]; abel⟩
    choose g hg using hclass
    have hL : Γ'.zhatCoeff a e = (-1) ^ (Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
        ∑ q ∈ T, Γ.knotWeight v q.1 * ((-τ' * q.2 : ℤ) : ℚ) := by
      rw [zhatCoeff]
      congr 1
      rw [finsum_eq_sum_of_support_subset (s := T.attach.image fun q => g q.1 q.2),
        Finset.sum_image, ← Finset.sum_attach T]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [hg, if_pos (by rw [hexpE _ ((hmemT _).1 q.2).2.1, ((hmemT _).1 q.2).2.2.2.2]; ring),
          hweight _ ((hmemT _).1 q.2).2.1]
      · intro q _ q' _ h
        refine Subtype.ext (hvinj ?_)
        rw [← hg q.1 q.2, ← hg q'.1 q'.2]
        exact congrArg (fun m => a + 2 • Γ'.linkingMatrix *ᵥ m) h
      · intro m hm
        rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
        obtain ⟨hme, hmp⟩ := hm
        set a' := a + 2 • Γ'.linkingMatrix *ᵥ m with ha'
        have hlab' : Γ'.IsSpinCLabel a' := fun j => by
          refine Int.ModEq.trans ?_ (ha j)
          rw [ha', Int.modEq_iff_dvd]
          exact ⟨-((Γ'.linkingMatrix *ᵥ m) j), by
            simp [two_mul]⟩
        have hne : ∀ i, vertexCoeff (Γ'.degree i) (a' i) ≠ 0 := fun i h =>
          hmp (Finset.prod_eq_zero (Finset.mem_univ i) h)
        set η : ℤ := a' (Fin.natAdd s (Fin.last n)) with hηdef
        have hη : η = 1 ∨ η = -1 := by
          have := hne (Fin.natAdd s (Fin.last n))
          rw [hdegC, if_pos rfl, vertexCoeff_one, ← hηdef] at this
          by_contra hcon
          push Not at hcon
          simp [hcon.1, hcon.2] at this
        have hvq : vec (top a', -τ' * η) = a' := funext fun j => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · simp [hvec, hext, top]
          · rcases eq_or_ne j (Fin.last n) with rfl | hj
            · simp only [hvec, hext, Fin.append_right, Pi.single_eq_same, ← hηdef]
              linear_combination η * hτsq
            · have := hne (Fin.natAdd s j)
              rw [hdegC, if_neg hj, vertexCoeff_two] at this
              simp only [hvec, hext, Fin.append_right, Pi.single_apply, if_neg hj]
              by_contra hcon
              exact this (if_neg fun h => hcon h.symm)
        have hq2 : -τ' * η = 1 ∨ -τ' * η = -1 := by
          rcases hτ'1 with h | h <;> rcases hη with h' | h' <;> rw [h, h'] <;> decide
        have hmem : (top a', -τ' * η) ∈ T := by
          refine (hmemT _).2 ⟨htop a' hlab', hq2, fun h0 => hmp ?_, ?_, ?_⟩
          · rw [← hvq, hweight _ hq2, h0, zero_mul]
          · obtain ⟨i, hi⟩ := (hsame a a' ha hlab').2 ⟨m, by rw [ha']; abel⟩
            exact ⟨-i, by rw [← hβu, hvq, Int.cast_neg]; linarith⟩
          · have h1 := hexpE (top a', -τ' * η) hq2
            rw [hvq, hme] at h1
            linarith
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨_, hmem⟩, Finset.mem_attach _ _,
          Checks.WeaklyNegativeDefinite.injective_class hweak a ?_⟩)
        exact (hg _ hmem).trans hvq
    rw [hL, hR, ← mul_assoc, hε, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring

/-- The coefficients of an odd series are odd in the exponent. -/
theorem coeffAtExponent_neg (hφ : ∀ k, φ (-k) = -φ k) (w : ℚ) :
    coeffAtExponent φ (-w) = -coeffAtExponent φ w := by
  rw [coeffAtExponent, coeffAtExponent, mul_neg, Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num, hφ]
  split_ifs
  · rfl
  · exact neg_zero.symm

/-- The product of the binomial with an odd series is even. -/
theorem surgerySeries_neg (hφ : ∀ k, φ (-k) = -φ k) (r : ℕ) (u : ℚ) :
    surgerySeries r φ (-u) = surgerySeries r φ u := by
  rw [surgerySeries, surgerySeries, show -u - 1 / (2 * (r : ℚ)) = -(u + 1 / (2 * r)) by ring,
    show -u + 1 / (2 * (r : ℚ)) = -(u - 1 / (2 * r)) by ring, coeffAtExponent_neg hφ,
    coeffAtExponent_neg hφ]
  abel

/-- Opposite residues are met by opposite exponents. -/
theorem exists_mul_neg_iff (p : ℤ) (r : ℕ) (b u : ℚ) :
    (∃ i : ℤ, (r : ℚ) * -u - -b = p * i) ↔ ∃ i : ℤ, (r : ℚ) * u - b = p * i :=
  ⟨fun ⟨i, hi⟩ => ⟨-i, by push_cast; linarith⟩, fun ⟨i, hi⟩ => ⟨-i, by push_cast; linarith⟩⟩

/-- The transforms of an even series at opposite residues are defined together. -/
theorem isLaplaceDefined_neg {G : ℚ → HahnSeries ℚ ℚ} (hG : ∀ u, G (-u) = G u) {p : ℤ} {r : ℕ}
    {b : ℚ} (h : IsLaplaceDefined p r b G) : IsLaplaceDefined p r (-b) G := fun N => by
  refine ((h N).image fun uv => (-uv.1, uv.2)).subset fun uv huv => ?_
  obtain ⟨h1, h2, h3⟩ := huv
  refine ⟨(-uv.1, uv.2), ⟨?_, ?_, ?_⟩, by simp⟩
  · rw [← exists_mul_neg_iff, neg_neg]
    exact h1
  · rwa [hG]
  · simpa using h3

/-- The transforms of an even series at opposite residues agree. -/
theorem laplaceCoeff_neg {G : ℚ → HahnSeries ℚ ℚ} (hG : ∀ u, G (-u) = G u) (p : ℤ) (r : ℕ)
    (b e : ℚ) : laplaceCoeff p r (-b) G e = laplaceCoeff p r b G e := by
  classical
  rw [laplaceCoeff, laplaceCoeff]
  refine finsum_eq_of_bijective Neg.neg neg_involutive.bijective fun u => ?_
  rw [hG, neg_sq]
  refine if_congr ?_ rfl rfl
  rw [← exists_mul_neg_iff, neg_neg]

end FurtherTheorems.PlumbedSurgery
