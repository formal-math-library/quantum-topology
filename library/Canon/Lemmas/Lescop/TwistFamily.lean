/-
From the correspondence of one sum to twist data.
-/
import Canon.Lemmas.Lescop.FamilyComap
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Finset.Option

/-!
# The twist of a potential family

Let a component `none` have linking numbers `l` with the others and let `a` be a component with
`l a = 1` that links every component that `none` does not. If, up to sign, the sum of all
components of the link after `-ε` twists along `none` is the twisted sum of the link, then the
relations of Torres carry this down to all parts that contain `none`, with the sign `+`, and
setting the variable of `none` to zero gives twist data.

## Main results

* `Lescop.exists_twistData`
-/

noncomputable section

open AddMonoidAlgebra Finset Function

namespace Lescop

variable {κ : Type*} [DecidableEq κ]

/-- The change of exponents under the twist, on the part `S` of the link with `none`. -/
def partTwist (l : κ → ℤ) (ε : ℤ) (S : Finset (Option κ)) :
    (Option κ → ℚ) →+ (Option κ → ℚ) :=
  AddMonoidHom.mk'
    (fun v o => if o ∈ S then o.elim (v none) fun j => v (some j) - ε * l j * v none else 0)
    fun v w => funext fun o => by
      cases o <;> simp only [Pi.add_apply, Option.elim_none, Option.elim_some] <;> split_ifs <;>
        ring

theorem partTwist_apply (l : κ → ℤ) (ε : ℤ) (S : Finset (Option κ)) (v : Option κ → ℚ)
    (o : Option κ) : partTwist l ε S v o =
      if o ∈ S then o.elim (v none) (fun j => v (some j) - ε * l j * v none) else 0 :=
  rfl

/-- A bracket of a non-zero vector is not zero. -/
theorem bracket_ne_zero {ι : Type*} {v : ι → ℚ} (hv : v ≠ 0) : bracket v ≠ 0 := fun h => by
  have e := single_left_injective (M := ι → ℚ) (one_ne_zero (α := ℤ)) (sub_eq_zero.1 h)
  exact hv (funext fun i => by have := congrFun e i; simp at this; simp; linarith)

/-- The sums of the exponentials have no zero divisors. -/
theorem mul_left_cancel_bracket {ι : Type*} {v : ι → ℚ} (hv : v ≠ 0)
    {p q : AddMonoidAlgebra ℤ (ι → ℚ)} (h : bracket v * p = bracket v * q) : p = q := by
  have : IsDomain (AddMonoidAlgebra ℤ (ι → ℚ)) := NoZeroDivisors.to_isDomain _
  exact mul_left_cancel₀ (bracket_ne_zero hv) h

/-- A change of exponents keeps the total. -/
theorem sum_coeff_mapDomain {ι ι' : Type*} (f : (ι → ℚ) → (ι' → ℚ))
    (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    ((mapDomain f p).coeff.sum fun _ c => c) = p.coeff.sum fun _ c => c := by
  rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

/-- Two changes of exponents, one after the other. -/
theorem mapDomain_mapDomain {ι ι' ι'' : Type*} (g : (ι' → ℚ) → (ι'' → ℚ))
    (f : (ι → ℚ) → (ι' → ℚ)) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    mapDomain g (mapDomain f p) = mapDomain (g ∘ f) p := by
  ext : 1
  simp [AddMonoidAlgebra.mapDomain, Finsupp.mapDomain_comp]

/-- Changes of exponents equal on the support act alike. -/
theorem mapDomain_congr_support {ι ι' : Type*} {f g : (ι → ℚ) → (ι' → ℚ)}
    {p : AddMonoidAlgebra ℤ (ι → ℚ)} (h : ∀ v ∈ p.coeff.support, f v = g v) :
    mapDomain f p = mapDomain g p :=
  congrArg AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain_congr h)

/-- A change of exponents commutes with integral multiples. -/
theorem mapDomain_zsmul {ι ι' : Type*} (f : (ι → ℚ) → (ι' → ℚ)) (c : ℤ)
    (p : AddMonoidAlgebra ℤ (ι → ℚ)) : mapDomain f (c • p) = c • mapDomain f p :=
  map_zsmul (AddMonoidHom.mk' (mapDomain f) (mapDomain_add f)) c p

/-- A change of exponents that is a homomorphism, at a bracket. -/
theorem mapDomain_bracket {ι ι' : Type*} (f : (ι → ℚ) →+ (ι' → ℚ)) (v : ι → ℚ) :
    mapDomain f (bracket v) = bracket (f v) := by
  rw [bracket, bracket, ← mapDomainRingHom_apply ℤ f, map_sub, mapDomainRingHom_apply,
    mapDomainRingHom_apply, mapDomain_single, mapDomain_single, map_neg, map_rat_smul]

variable {e : Matrix κ κ ℤ} {l : κ → ℤ} {ε : ℤ} (F : PotentialFamily (consMatrix e l ε))
  (G : PotentialFamily (consMatrix (blowDownMatrix e l ε) l ε))

/-- The correspondence at a part passes to the part without a component that does not link
everything else trivially. -/
theorem eq_smul_of_insert {σ : ℤ} {S : Finset (Option κ)} {i : κ} (hS : none ∈ S)
    (hcard : S.card ≠ 1) (hi : some i ∉ S)
    (hlink : l i ≠ 0 ∨ ∃ j, some j ∈ S ∧ l j = 1 ∧ e i j ≠ 0)
    (h : G.poly (insert (some i) S) =
      σ • mapDomain (partTwist l ε (insert (some i) S)) (F.poly (insert (some i) S))) :
    G.poly S = σ • mapDomain (partTwist l ε S) (F.poly S) := by
  set v := linkVector (consMatrix (blowDownMatrix e l ε) l ε) (some i) S
  have hv : v ≠ 0 := by
    intro h0
    rcases hlink with hl | ⟨j, hj, hlj, he⟩
    · have := congrFun h0 none
      simp [v, linkVector, hS, consMatrix, hl] at this
    · by_cases hl : l i = 0
      · have := congrFun h0 (some j)
        simp [v, linkVector, hj, consMatrix, blowDownMatrix, hl, he] at this
      · have := congrFun h0 none
        simp [v, linkVector, hS, consMatrix, hl] at this
  have hne : S.Nonempty := ⟨none, hS⟩
  have hF := congrArg (mapDomainRingHom ℤ (partTwist l ε S))
    (F.torres S (some i) hi hne)
  have hG := G.torres S (some i) hi hne
  rw [denominator, if_neg hcard, mul_one] at hF hG
  simp only [map_mul, mapDomainRingHom_apply, mapDomain_bracket] at hF
  have hkey : partTwist l ε S (linkVector (consMatrix e l ε) (some i) S) = v := funext fun o => by
    rw [partTwist_apply]
    rcases o with _ | j
    · simp [v, linkVector, hS, consMatrix]
    · by_cases hj : some j ∈ S
      · simp [v, linkVector, hj, hS, consMatrix, blowDownMatrix]
        ring
      · simp [v, linkVector, hj]
  have hsucc : ∀ u : Option κ → ℚ,
      update (partTwist l ε (insert (some i) S) u) (some i) 0 = partTwist l ε S u := fun u =>
    funext fun o => by
      by_cases ho : o = some i
      · simp [ho, partTwist_apply, hi]
      · simp [ho, partTwist_apply]
  have hzero : ∀ u : Option κ → ℚ,
      partTwist l ε S (update u (some i) 0) = partTwist l ε S u := fun u => funext fun o => by
    simp only [partTwist_apply]
    rcases o with _ | j
    · simp
    · by_cases hji : j = i
      · simp [hji, hi]
      · simp [hji]
  rw [hkey, setZero, mapDomain_mapDomain, show (⇑(partTwist l ε S) ∘ fun u => update u (some i) 0) =
    partTwist l ε S from funext hzero] at hF
  rw [h, setZero, mapDomain_zsmul, mapDomain_mapDomain,
    show (fun u : Option κ → ℚ => update u (some i) 0) ∘ ⇑(partTwist l ε (insert (some i) S)) =
      partTwist l ε S from funext hsucc, hF, ← mul_smul_comm] at hG
  exact (mul_left_cancel_bracket hv hG).symm

/-- The sum of the auxiliary component and `none` has total one. -/
theorem total_pair {e' : Matrix κ κ ℤ} (H : PotentialFamily (consMatrix e' l ε)) {a : κ}
    (ha : l a = 1) : ((H.poly {none, some a}).coeff.sum fun _ c => c) = 1 := by
  have h := H.torres {some a} none (by simp) (singleton_nonempty _)
  rw [show linkVector (consMatrix e' l ε) none {some a} = indicatorVector {some a} from
      funext fun o => by
        rcases o with _ | j
        · simp [linkVector, indicatorVector]
        · by_cases hj : j = a <;> simp [linkVector, indicatorVector, hj, consMatrix, ha],
    denominator, if_pos (card_singleton _), mul_comm] at h
  have hne : indicatorVector {some a} ≠ (0 : Option κ → ℚ) := fun h0 => by
    simpa [indicatorVector] using congrFun h0 (some a)
  rw [← H.total (some a), ← mul_left_cancel_bracket hne h, setZero, sum_coeff_mapDomain]

variable [Fintype κ]

/-- Downwards from all components: every part with `none` and the auxiliary component. -/
theorem eq_smul_of_aux {a : κ} (ha : l a = 1) (hlink : ∀ i, i ≠ a → l i ≠ 0 ∨ e i a ≠ 0) {σ : ℤ}
    (h : G.poly univ = σ • mapDomain (partTwist l ε univ) (F.poly univ)) :
    ∀ S : Finset (Option κ), none ∈ S → some a ∈ S →
      G.poly S = σ • mapDomain (partTwist l ε S) (F.poly S) := by
  intro S
  induction hn : (univ \ S).card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hS hSa
    by_cases hu : S = univ
    · rwa [hu]
    obtain ⟨o, ho⟩ : ∃ o, o ∉ S := by
      by_contra hc
      push Not at hc
      exact hu (eq_univ_iff_forall.2 hc)
    obtain ⟨i, rfl⟩ : ∃ i, o = some i := by
      rcases o with _ | i
      · exact absurd hS ho
      · exact ⟨i, rfl⟩
    have hcard : S.card ≠ 1 := fun h1 => by
      have := card_le_one.1 h1.le none hS (some a) hSa
      cases this
    refine eq_smul_of_insert F G hS hcard ho
      ((hlink i fun e => ho (e ▸ hSa)).imp_right fun he => ⟨a, hSa, ha, he⟩) ?_
    refine ih _ ?_ _ rfl (mem_insert_of_mem hS) (mem_insert_of_mem hSa)
    rw [← hn]
    refine card_lt_card ⟨fun x hx => by simp_all, fun hsub => ?_⟩
    simpa using hsub (x := some i) (by simpa using ho)

/-- **Twist data.** The correspondence of the sums of all components gives twist data. -/
theorem exists_twistData {a : κ} (ha : l a = 1) (hlink : ∀ i, i ≠ a → l i ≠ 0 ∨ e i a ≠ 0)
    (h : G.poly univ = mapDomain (partTwist l ε univ) (F.poly univ) ∨
      G.poly univ = -mapDomain (partTwist l ε univ) (F.poly univ)) :
    ∃ T : TwistData e l ε, T.source = F ∧
      ∀ J, T.target.poly J = mapDomain (compExponent Embedding.some)
        (G.poly (J.map Embedding.some)) := by
  obtain ⟨σ, hσu⟩ : ∃ σ : ℤ,
      G.poly univ = σ • mapDomain (partTwist l ε univ) (F.poly univ) := by
    rcases h with h | h
    · exact ⟨1, by rw [one_zsmul, h]⟩
    · exact ⟨-1, by rw [neg_one_zsmul, h]⟩
  have haux := eq_smul_of_aux F G ha hlink hσu
  obtain rfl : σ = 1 := by
    have e1 := congrArg (fun p => p.coeff.sum fun _ c => c)
      (haux {none, some a} (by simp) (by simp))
    simp only [total_pair G ha, coeff_smul] at e1
    rw [Finsupp.sum_smul_index' (fun _ => rfl)] at e1
    simp only [smul_eq_mul, ← Finsupp.mul_sum, sum_coeff_mapDomain, total_pair F ha] at e1
    omega
  have hall : ∀ S : Finset (Option κ), none ∈ S → S.card ≠ 1 →
      G.poly S = mapDomain (partTwist l ε S) (F.poly S) := fun S hS hcard => by
    by_cases hSa : some a ∈ S
    · rw [haux S hS hSa, one_zsmul]
    · rw [eq_smul_of_insert F G hS hcard hSa (Or.inl (by simp [ha]))
        (haux _ (mem_insert_of_mem hS) (mem_insert_self _ S)), one_zsmul]
  obtain ⟨T', hT'⟩ := G.exists_comap Embedding.some (blowDownMatrix e l ε) fun i j _ => rfl
  refine ⟨⟨F, T', fun J hJ => ?_⟩, rfl, hT'⟩
  have hS : J.insertNone = insert none (J.map Embedding.some) := by
    ext o
    cases o <;> simp
  have hno : none ∉ J.map Embedding.some := by simp
  have hcard : J.insertNone.card ≠ 1 := by
    rw [hS, card_insert_of_notMem hno, card_map]
    have := hJ.card_pos
    omega
  have hG := congrArg (mapDomainRingHom ℤ (compExponent (Embedding.some (α := κ))))
    (G.torres (J.map Embedding.some) none hno hJ.map)
  simp only [map_mul, mapDomainRingHom_apply, mapDomain_compExponent_denominator,
    mapDomain_compExponent_bracket, ← hS, ← hT', hall _ (none_mem_insertNone) hcard, setZero,
    mapDomain_mapDomain] at hG
  rw [show linkVector (consMatrix (blowDownMatrix e l ε) l ε) none (J.map Embedding.some) ∘
      Embedding.some = fun i => if i ∈ J then (l i : ℚ) else 0 from funext fun i => by
    by_cases hi : i ∈ J <;> simp [linkVector, hi, consMatrix],
    mul_comm _ (denominator J)] at hG
  rw [← hG]
  refine congrArg _ (mapDomain_congr_support fun v hv => funext fun j => ?_)
  simp only [comp_apply, compExponent_apply, twistExponent, Embedding.some_apply,
    update_of_ne (Option.some_ne_none j), partTwist_apply]
  by_cases hj : j ∈ J
  · simp [hj]
  · have := F.supported _ v hv (some j) (by simpa using hj)
    simp [hj, this]

end Lescop
