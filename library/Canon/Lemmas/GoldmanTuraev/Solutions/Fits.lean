/-
Tangential automorphisms that fit a special expansion.
-/
import Canon.GoldmanTuraev.Expansion
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.Lemmas.GoldmanTuraev.Solutions.Conjugator
import Canon.Lemmas.GoldmanTuraev.Solutions.Iterated
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian

/-!
# The tangential automorphisms of a special expansion

For a special expansion `θ` some tuple `u` of Lie series has `exp (-u) (xᵢ) = log θ(γᵢ)` for all
`i`; two such tuples differ by multiples of the `xᵢ`, and each sends `x₁ + ⋯ + xₙ` to
`log (e^{x₁} ⋯ e^{xₙ})`.  Conversely the values `exp (-u) (e^{xᵢ})` of a tuple are conjugates
of the `e^{xᵢ}` by exponentials of Lie series, with product `e^{x₁ + ⋯ + xₙ}`.

## Main results

* `GoldmanTuraev.exists_tanExp_neg_gen_eq_log`: a fitting tuple exists.
* `GoldmanTuraev.exists_eq_add_smul_gen_of_tanExp_gen_eq`: two differ by multiples of the `xᵢ`.
* `GoldmanTuraev.tanExp_sum_eq_bchList_of_fits`: the first equation holds.
* `GoldmanTuraev.exists_tanExp_exp_gen_eq_exp_conj`,
  `GoldmanTuraev.tanExp_neg_prod_exp_gen`: the values of a tuple at the `e^{xᵢ}`.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- The Lie series that commute with `xᵢ` are its multiples. -/
theorem gen_mul_comm_iff_exists_smul {f : Ass K (Fin n)} (hf : f ∈ lie K (Fin n)) (i : Fin n) :
    Ass.gen i * f = f * Ass.gen i ↔ ∃ c : K, f = c • Ass.gen i := by
  refine ⟨fun h => ⟨_, (gen_mul_eq_mul_gen_iff_of_mem_lie hf i).1 h⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [mul_smul_comm, smul_mul_assoc]

/-- A filtered algebra map takes a product to the product of the values. -/
theorem map_list_prod_of_isFilteredAlgHom {X Y : Type*} {T : Ass K X →ₗ[K] Ass K Y}
    (hT : Ass.IsFilteredAlgHom T) (l : List (Ass K X)) : T l.prod = (l.map T).prod := by
  induction l with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, hT.1]
  | cons g l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, hT.2.1, ih]

variable [CharZero K]

/-- The logarithm of a conjugate of `e^{xᵢ}` is the conjugate of `xᵢ`. -/
theorem log_conj_exp_gen {v : Ass K (Fin n)} (hv : Ass.coeff [] v = 0) (i : Fin n) :
    log (exp v * exp (Ass.gen i) * exp (-v)) = exp v * Ass.gen i * exp (-v) := by
  have hT := Ass.isFilteredAlgHom_conj (Ass.exp_mul_exp_neg hv) (Ass.exp_neg_mul_exp hv)
  have h0 : Ass.coeff [] (Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have e := hT.map_exp h0
  have h := hT.coeff_nil h0
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← mul_assoc] at e h
  rw [e, log_exp (Ass.component_zero_eq_zero_iff.2 h)]

/-- A tuple of Lie series takes `e^{xᵢ}` to a conjugate of it by the exponential of a Lie
series. -/
theorem exists_tanExp_exp_gen_eq_exp_conj {a : Fin n → Ass K (Fin n)}
    (ha : ∀ i, a i ∈ lie K (Fin n)) (i : Fin n) :
    ∃ v ∈ lie K (Fin n),
      tanExp a (exp (Ass.gen i)) = exp v * exp (Ass.gen i) * exp (-v) := by
  obtain ⟨g, hg, hge⟩ := exists_conjExp_one_eq_exp ha i
  refine ⟨-g, (lie K (Fin n)).neg_mem hg, ?_⟩
  have hi := coeff_nil_of_mem_lie (ha i)
  have hg0 := coeff_nil_of_mem_lie hg
  have h0 : Ass.coeff [] (Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have e : tanExp a (Ass.gen i) = exp (-g) * Ass.gen i * exp g := by
    have h1 := conjExp_mul a hi 1 (Ass.gen i)
    have h2 := conjExp_gen_mul a hi 1
    rw [one_mul] at h1
    rw [mul_one] at h2
    rw [h1, hge] at h2
    rw [mul_assoc, ← h2, ← mul_assoc, Ass.exp_neg_mul_exp hg0, one_mul]
  have h := (Ass.isFilteredAlgHom_conj (Ass.exp_neg_mul_exp hg0)
    (Ass.exp_mul_exp_neg hg0)).map_exp h0
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← mul_assoc] at h
  rw [(isFilteredAlgHom_tanExp a).map_exp h0, e, neg_neg, h]

variable {P : PlanarSurface n} {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}

/-- **A special expansion is fitted by a tuple of Lie series.** -/
theorem exists_tanExp_neg_gen_eq_log (hθ : IsSpecialExpansion γ θ) :
    ∃ u : Fin n → Ass K (Fin n), (∀ i, u i ∈ lie K (Fin n)) ∧
      ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i)) := by
  choose v hv hθv using hθ.2.1
  obtain ⟨a, ha, hav⟩ := exists_tanExp_gen_eq_exp_conj v hv
  refine ⟨-a, fun i => (lie K (Fin n)).neg_mem (ha i), fun i => ?_⟩
  rw [neg_neg, hav, hθv, log_conj_exp_gen (coeff_nil_of_mem_lie (hv i))]

/-- Two tuples of Lie series with the same automorphism on the letters differ by multiples of
the letters. -/
theorem exists_eq_add_smul_gen_of_tanExp_gen_eq {u u' : Fin n → Ass K (Fin n)}
    (hu : ∀ i, u i ∈ lie K (Fin n)) (hu' : ∀ i, u' i ∈ lie K (Fin n))
    (h : ∀ i, tanExp (-u) (Ass.gen i) = tanExp (-u') (Ass.gen i)) :
    ∀ i, ∃ c : K, u' i = u i + c • Ass.gen i := by
  obtain ⟨b, hb, hbu⟩ := exists_mem_tder_tupleDer_eq (a := -u)
    fun i => (lie K (Fin n)).neg_mem (hu i)
  obtain ⟨b', hb', hbu'⟩ := exists_mem_tder_tupleDer_eq (a := -u')
    fun i => (lie K (Fin n)).neg_mem (hu' i)
  have e : tanExp b = tanExp (-u) ∧ tanExp b' = tanExp (-u') :=
    ⟨by rw [tanExp, hbu, ← tanExp], by rw [tanExp, hbu', ← tanExp]⟩
  obtain rfl : b = b' := eq_of_tanExp_gen_eq hb hb' fun i => by rw [e.1, e.2, h]
  have hd : tupleDer (u' - u) = 0 := by
    have hn := hbu.symm.trans hbu'
    rw [tupleDer_neg u, tupleDer_neg u'] at hn
    refine LinearMap.ext fun f => ?_
    have hf := LinearMap.congr_fun hn f
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_inj] at hf
    rw [sub_eq_add_neg, tupleDer_add, tupleDer_neg, LinearMap.add_apply, LinearMap.neg_apply, hf,
      LinearMap.zero_apply, add_neg_cancel]
  intro i
  obtain ⟨c, hc⟩ := (tupleDer_eq_zero_iff (a := u' - u)
    fun j => (lie K (Fin n)).sub_mem (hu' j) (hu j)).1 hd i
  exact ⟨c, by rw [← hc, Pi.sub_apply, add_sub_cancel]⟩

/-- The values of a special expansion are the exponentials of their logarithms. -/
theorem exp_log_apply (hθ : IsSpecialExpansion γ θ) (α : P.Pi) : exp (log (θ α)) = θ α := by
  obtain ⟨w, hw, e⟩ := hθ.1 α
  rw [e, log_exp (Ass.component_zero_eq_zero_iff.2 (coeff_nil_of_mem_lie hw))]

/-- **A fitting tuple satisfies the first Kashiwara–Vergne equation.** -/
theorem tanExp_sum_eq_bchList_of_fits (hθ : IsSpecialExpansion γ θ)
    {u : Fin n → Ass K (Fin n)} (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) :
    tanExp u (∑ i, Ass.gen i) = bchList n := by
  have hT := isFilteredAlgHom_tanExp (-u)
  have hP : tanExp (-u) (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).prod =
      exp (∑ i, Ass.gen i) := by
    rw [map_list_prod_of_isFilteredAlgHom hT, List.map_ofFn, ← hθ.2.2.1, map_list_prod θ,
      List.map_ofFn]
    congr 2
    funext i
    rw [Function.comp_apply, Function.comp_apply, hT.map_exp (by simp [Ass.coeff_gen]), hfit,
      exp_log_apply hθ]
  have hQ : (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).prod =
      tanExp u (exp (∑ i, Ass.gen i)) := by
    rw [← hP]
    exact (LinearMap.congr_fun (tanExp_mul_tanExp_neg u) _).symm
  have hS : Ass.coeff [] (∑ i, Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  rw [bchList, hQ, (isFilteredAlgHom_tanExp u).map_exp hS,
    log_exp (Ass.component_zero_eq_zero_iff.2 ((isFilteredAlgHom_tanExp u).coeff_nil hS))]

/-- The inverse of a solution of the first equation takes the product of the `e^{xᵢ}` to
`e^{x₁ + ⋯ + xₙ}`. -/
theorem tanExp_neg_prod_exp_gen {u : Fin n → Ass K (Fin n)}
    (h : tanExp u (∑ i, Ass.gen i) = bchList n) :
    (List.ofFn fun i => tanExp (-u) (exp (Ass.gen i : Ass K (Fin n)))).prod =
      exp (∑ i, Ass.gen i) := by
  have hT := isFilteredAlgHom_tanExp (-u)
  have hS : Ass.coeff [] (∑ i, Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have hP : exp (bchList (K := K) n) = (List.ofFn fun i => exp (Ass.gen i)).prod :=
    exp_log (component_zero_tailProd 0)
  calc _ = tanExp (-u) (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).prod := by
        rw [map_list_prod_of_isFilteredAlgHom hT, List.map_ofFn]
        rfl
    _ = tanExp (-u) (exp (tanExp u (∑ i, Ass.gen i))) := by rw [h, hP]
    _ = exp (tanExp (-u) (tanExp u (∑ i, Ass.gen i))) :=
        hT.map_exp ((isFilteredAlgHom_tanExp u).coeff_nil hS)
    _ = exp (∑ i, Ass.gen i) := congrArg exp (LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _)

end GoldmanTuraev

end
