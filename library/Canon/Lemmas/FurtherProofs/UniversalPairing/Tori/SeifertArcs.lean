/-
Actions along arcs for the bases of Seifert fibrations.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Malnormal
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.ArcActions

/-!
# Arcs in the base of a Seifert fibration

Modulo the fibre, the group of a Seifert manifold with boundary is a free product of cyclic groups,
and one boundary circle is a product of all generators.  An arc from this circle to itself cuts the
base, so that the circle is a product `b * c` of elements of the two parts, or of one part and the
translate of the other end of the arc.  The homomorphisms of the group may be changed on one side of
the arc.

## Main results

* `UniversalPairing.exists_arcAction`: the actions along the arc.
-/

open NormalSurfaces.SeifertClass Monoid LowDimensionalTopology LowDimensionalTopology.SeifertBordered
open Subgroup (closure closure_induction)

namespace UniversalPairing

variable {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ}

/-- The orders of the generators of the factors. -/
theorem factorUnit_pow (x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) :
    (factorUnit x : FactorProduct ε g m α) ^ factorOrder ε g m α x = 1 := by
  rw [factorUnit, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]

/-- The generators of the factors generate the free product. -/
theorem closure_range_factorUnit :
    closure (Set.range (factorUnit : _ → FactorProduct ε g m α)) = ⊤ :=
  eq_top_iff.2 fun y _ => by
    induction y using CoprodI.induction_on with
    | one => exact one_mem _
    | of x a =>
      obtain ⟨e, -, he⟩ := exists_zpow_factorUnit x a
      rw [he]
      exact zpow_mem (Subgroup.subset_closure (Set.mem_range_self x)) e
    | mul a b ha hb => exact mul_mem (ha trivial) (hb trivial)

section Twist

variable (x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) {G : Type*} [Group G]
  (L : FactorProduct ε g m α →* G) {M : Subgroup G}

/-- A homomorphism may be changed on one factor. -/
theorem exists_twistedHom (hM : ∀ y, ∀ t ∈ M, L y * t * (L y)⁻¹ ∈ M) {S : G}
    (hS : S ^ factorOrder ε g m α x = 1) (hSM : S * (L (factorUnit x))⁻¹ ∈ M) :
    ∃ Ψ : FactorProduct ε g m α →* G, (∀ y, Ψ y * (L y)⁻¹ ∈ M) ∧ Ψ (factorUnit x) = S ∧
      ∀ b ∈ closure (factorUnit '' {x}ᶜ), Ψ b = L b := by
  classical
  obtain ⟨Ψ, hΨ, -⟩ := exists_factorHom (ε := ε) (g := g) (m := m) (α := α)
    (Function.update (fun y => L (factorUnit y)) x S) fun y => by
      rcases eq_or_ne y x with rfl | hy
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hy, ← map_pow, factorUnit_pow, map_one]
  have hx : Ψ (factorUnit x) = S := by rw [hΨ, Function.update_self]
  have hne : ∀ y ≠ x, Ψ (factorUnit y) = L (factorUnit y) := fun y hy => by
    rw [hΨ, Function.update_of_ne hy]
  refine ⟨Ψ, fun y => ?_, hx, fun b hb => ?_⟩
  · have hy : y ∈ closure (Set.range factorUnit) := by
      rw [closure_range_factorUnit]
      trivial
    induction hy using closure_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rcases eq_or_ne z x with rfl | hz
      · rwa [hx]
      · rw [hne z hz, mul_inv_cancel]
        exact one_mem M
    | one => simp
    | mul y z _ _ hy hz =>
      have h1 := mul_mem hy (hM y _ hz)
      rwa [show Ψ y * (L y)⁻¹ * (L y * (Ψ z * (L z)⁻¹) * (L y)⁻¹) = Ψ (y * z) * (L (y * z))⁻¹ by
        rw [map_mul, map_mul]; group] at h1
    | inv y _ hy =>
      have h1 := inv_mem (hM y⁻¹ _ hy)
      rwa [show (L y⁻¹ * (Ψ y * (L y)⁻¹) * (L y⁻¹)⁻¹)⁻¹ = Ψ y⁻¹ * (L y⁻¹)⁻¹ by
        rw [map_inv, map_inv]; group] at h1
  · exact MonoidHom.eqOn_closure (f := Ψ) (g := L) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hne y hy) hb

end Twist

/-- **The arc.**  The last circle is a product `b * c`, where `b` does not contain the generator of
one factor and `c` is a power of this generator, or a conjugate by it of another one. -/
theorem exists_arc (hL : IsLarge ε g (m + 1) α) :
    ∃ (x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) (b c : FactorProduct ε g m α),
      (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ = b * c ∧
      b ∈ closure (factorUnit '' {x}ᶜ) ∧
      ((∃ e : ℕ, ¬ factorOrder ε g m α x ∣ e ∧ c = factorUnit x ^ e) ∨
        ∃ z z' : Fin g × cond ε Bool Unit, x = .inr (.inr z) ∧ z' ≠ z ∧
          c = factorUnit x * (factorUnit (.inr (.inr z')))⁻¹ * (factorUnit x)⁻¹) := by
  have hsurf : ∀ x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit), (∀ z, x ≠ .inr (.inr z)) →
      (FreeGroup.lift (Sum.elim (fun _ => 1) fun p => factorUnit (.inr (.inr p)))
        (surfaceWord ε g (r + (m + 1))) : FactorProduct ε g m α) ∈
          closure (factorUnit '' {x}ᶜ) := fun x hx =>
    FreeGroup.range_lift_le (by
      rintro _ ⟨i | z, rfl⟩
      · exact one_mem _
      · exact Subgroup.subset_closure ⟨_, (hx z).symm, rfl⟩) ⟨_, rfl⟩
  have hlist : ∀ {x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)} {n : ℕ}
      (f : Fin n → Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)), (∀ i, f i ≠ x) →
      (List.ofFn fun i => (factorUnit (f i) : FactorProduct ε g m α)).prod ∈
        closure (factorUnit '' {x}ᶜ) := fun f hf => list_prod_mem fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact Subgroup.subset_closure ⟨_, hf i, rfl⟩
  rw [lastValue, mul_inv_rev, inv_inv, inv_inv]
  rcases m with _ | m
  swap
  · refine ⟨.inr (.inl (Fin.last m)), _, factorUnit (.inr (.inl (Fin.last m))), ?_,
      mul_mem (hsurf _ (by simp)) (mul_mem (hlist (fun i => .inl i) (by simp))
        (hlist (fun j : Fin m => .inr (.inl j.castSucc)) (fun j => by simp))),
      .inl ⟨1, by simp, (pow_one _).symm⟩⟩
    rw [List.ofFn_succ' (f := fun j : Fin (m + 1) => _), List.concat_eq_append, List.prod_append,
      List.prod_singleton]
    simp only [mul_assoc]
  rcases r with _ | r
  swap
  · refine ⟨.inl (Fin.last r), _, factorUnit (.inl (Fin.last r)), ?_,
      mul_mem (hsurf _ (by simp)) (hlist (fun i : Fin r => .inl i.castSucc) (fun i => by simp)),
      .inl ⟨1, ?_, (pow_one _).symm⟩⟩
    · rw [List.ofFn_succ' (f := fun j : Fin (r + 1) => _), List.concat_eq_append, List.prod_append,
        List.prod_singleton, List.ofFn_zero, List.prod_nil, mul_one]
      simp only [mul_assoc]
    · have := hL.two_le (Fin.last r)
      rw [Nat.dvd_one]
      exact fun h : α (Fin.last r) = 1 => by omega
  rcases g with _ | g
  · cases ε
    · exact absurd (hL.crosscap rfl) (lt_irrefl 0)
    · exact absurd (hL.sphere rfl rfl) (by norm_num)
  simp only [List.ofFn_zero, List.prod_nil, mul_one]
  rw [surfaceWord_eq, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, map_mul, map_list_prod, List.map_ofFn]
  have hR : ∀ s, (List.ofFn ((FreeGroup.lift (Sum.elim (fun _ => 1) fun p =>
      factorUnit (.inr (.inr p)))) ∘ fun i : Fin g => handleWord ε (g + 1) (0 + (0 + 1))
        i.castSucc)).prod ∈ closure ((factorUnit : _ → FactorProduct ε (g + 1) 0 α) ''
          {.inr (.inr (Fin.last g, s))}ᶜ) := fun s => list_prod_mem fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    have hi : ∀ t, factorUnit (.inr (.inr (i.castSucc, t))) ∈
        closure ((factorUnit : _ → FactorProduct ε (g + 1) 0 α) ''
          {.inr (.inr (Fin.last g, s))}ᶜ) := fun t =>
      Subgroup.subset_closure ⟨_, by simp [i.castSucc_lt_last.ne], rfl⟩
    cases ε
    · simpa [handleWord] using pow_mem (hi ()) 2
    · simpa [handleWord] using mul_mem (mul_mem (mul_mem (hi false) (hi true))
        (inv_mem (hi false))) (inv_mem (hi true))
  cases ε
  · exact ⟨_, _, _, rfl, hR (), .inl ⟨2, by simp, by simp [handleWord]⟩⟩
  · let u : Fin (g + 1) × cond true Bool Unit := (Fin.last g, true)
    let t : Fin (g + 1) × cond true Bool Unit := (Fin.last g, false)
    have htu : t ≠ u := by simp [t, u]
    refine ⟨_, _, factorUnit (.inr (.inr u)) * (factorUnit (.inr (.inr t)))⁻¹ *
        (factorUnit (.inr (.inr u)))⁻¹, ?_, mul_mem (hR true)
      (Subgroup.subset_closure ⟨.inr (.inr t), by simpa using htu, rfl⟩),
      .inr ⟨u, t, rfl, htu, rfl⟩⟩
    simp [handleWord, mul_assoc, u, t]

/-- The first end of the arc is no power of the circle. -/
theorem notMem_zpowers_of_arc (hL : IsLarge ε g (m + 1) α) {b c y : FactorProduct ε g m α}
    (hw : (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ = b * c)
    {x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)} {e : ℤ}
    (he : ¬ (factorOrder ε g m α x : ℤ) ∣ e) (hc : y * c * y⁻¹ = factorUnit x ^ e) :
    b ∉ Subgroup.zpowers (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ := by
  classical
  intro hb
  obtain ⟨w, hwp, hcyc, -, hlen⟩ := exists_lastWord (ε := ε) (g := g) (m := m) hL.two_le
    (fun hg => by
      cases ε
      · exact absurd hg (Nat.pos_iff_ne_zero.1 (hL.crosscap rfl))
      · have := hL.sphere rfl hg
        omega)
    (fun hε hg => by have := hL.projective hε hg; omega)
  set W := (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹
  have hcW : Commute W c := by
    obtain ⟨k, hk⟩ : c ∈ Subgroup.zpowers W := (Subgroup.mul_mem_cancel_left _ hb).1 (by
      rw [← hw]
      exact Subgroup.mem_zpowers W)
    rw [← hk]
    exact Commute.self_zpow W k
  rw [factorUnit, ← map_zpow] at hc
  obtain ⟨-, d, hd⟩ := FreeProduct.eq_and_mem_range_of_conj
    (G := fun x => Multiplicative (ZMod (factorOrder ε g m α x)))
    (a := Multiplicative.ofAdd 1 ^ e) (b := Multiplicative.ofAdd 1 ^ e) (u := y * W * y⁻¹)
    (fun h => he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
      simpa using congrArg Multiplicative.toAdd h))) (by
      rw [← hc, show y * W * y⁻¹ * (y * c * y⁻¹) * (y * W * y⁻¹)⁻¹ = y * (W * c * W⁻¹) * y⁻¹ by
        group, hcW.eq, mul_inv_cancel_right])
  exact not_conj_letter hcyc hlen y⁻¹ (e := d) (by rw [hd, hwp]; group)

/-- **The actions along the arc.**  They are trivial on the powers of the other circles in the
kernel of `q`. -/
theorem exists_arcAction (hL : IsLarge ε g (m + 1) α) :
    ∃ b : FactorProduct ε g m α,
      b ∉ Subgroup.zpowers (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ ∧
      ∀ {Q : Type} [Group Q] (q : FactorProduct ε g m α →* Q) (p : ℕ),
        ∃ (Ψ : FactorProduct ε g m α →* Equiv.Perm (Q × ZMod p)) (κ : _ → Q → ZMod p),
          IsArcAction q (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ (q b) Ψ κ ∧
            ∀ (j : Fin m) (k : ℤ), q (factorUnit (.inr (.inl j)) ^ k) = 1 →
              Ψ (factorUnit (.inr (.inl j)) ^ k) = 1 := by
  classical
  obtain ⟨x, b, c, hw, hb, hc⟩ := exists_arc hL
  refine ⟨b, ?_, fun {Q} _ q p => ?_⟩
  · obtain ⟨e, he, rfl⟩ | ⟨z, z', rfl, -, rfl⟩ := hc
    · exact notMem_zpowers_of_arc hL hw (y := 1) (e := e) (mod_cast he) (by simp)
    · exact notMem_zpowers_of_arc hL hw (y := (factorUnit (.inr (.inr z)))⁻¹)
        (x := .inr (.inr z')) (e := -1) (by simp) (by group)
  let L := (baseTranslation Q (ZMod p)).comp q
  let δ : Q → ZMod p := fun h => if h = 1 then 1 else 0
  let T := fibreTranslation Q (ZMod p) (.ofAdd δ)
  have hL1 : ∀ y, q y = 1 → L y = 1 := fun y hy => by
    rw [MonoidHom.comp_apply, hy, map_one]
  have hM : ∀ y, ∀ t ∈ (fibreTranslation Q (ZMod p)).range,
      L y * t * (L y)⁻¹ ∈ (fibreTranslation Q (ZMod p)).range := by
    rintro y _ ⟨f, rfl⟩
    refine ⟨.ofAdd fun h => f.toAdd ((q y)⁻¹ * h), eq_mul_inv_of_mul_eq (Equiv.ext fun u => ?_)⟩
    simp [L]
  have hTM : T ∈ (fibreTranslation Q (ZMod p)).range := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨM, hΨb, hΨc, hΨx⟩ : ∃ Ψ : FactorProduct ε g m α →* Equiv.Perm (Q × ZMod p),
      (∀ y, Ψ y * (L y)⁻¹ ∈ (fibreTranslation Q (ZMod p)).range) ∧
      (∀ b ∈ closure (factorUnit '' {x}ᶜ), Ψ b = L b) ∧ Ψ c = T * L c * T⁻¹ ∧
      ∀ j, x = .inr (.inl j) → Ψ (factorUnit x) = T * L (factorUnit x) * T⁻¹ := by
    obtain ⟨e, -, rfl⟩ | ⟨z, z', rfl, hz, rfl⟩ := hc
    · obtain ⟨Ψ, h1, h2, h3⟩ := exists_twistedHom x L hM
        (S := T * L (factorUnit x) * T⁻¹) (by
          rw [conj_pow, ← map_pow, factorUnit_pow, map_one, mul_one, mul_inv_cancel]) (by
          rw [mul_assoc, mul_assoc, ← mul_assoc (L _)]
          exact mul_mem hTM (hM _ _ (inv_mem hTM)))
      exact ⟨Ψ, h1, h3, by rw [map_pow, h2, conj_pow, map_pow], fun _ _ => h2⟩
    · obtain ⟨Ψ, h1, h2, h3⟩ := exists_twistedHom (.inr (.inr z)) L hM
        (S := T * L (factorUnit (.inr (.inr z)))) (pow_zero _) (by rwa [mul_inv_cancel_right])
      refine ⟨Ψ, h1, h3, ?_, by simp⟩
      rw [map_mul, map_mul, map_inv, map_inv, h2, h3 _ (Subgroup.subset_closure
        ⟨.inr (.inr z'), by simpa using hz, rfl⟩), map_mul, map_mul, map_inv, map_inv]
      group
  choose f hf using hΨM
  have hfib : IsFibredAction q Ψ fun y h => (f y).toAdd (q y * h) := fun y h a => by
    rw [← eq_mul_inv_iff_mul_eq.1 (hf y)]
    simp [L]
  have hκ : ∀ h, (f (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹).toAdd
      (q (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ * h) = -δ h + δ (q c * h) := fun h => by
    refine ((zero_add _).symm.trans (congrArg Prod.snd (hfib _ h 0)).symm).trans ?_
    rw [hw, map_mul, hΨb b hb, hΨc, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, show T⁻¹ (h, 0) = (h, -δ h) from
        Equiv.Perm.inv_eq_iff_eq.2 (by simp [T])]
    simp [L, T]
  refine ⟨Ψ, _, ⟨hfib, fun {h} h1 h2 => (hκ h).trans ?_, fun h1 => (hκ 1).trans ?_⟩,
    fun j k hjk => ?_⟩
  · rw [show δ h = 0 from if_neg h1, show δ (q c * h) = 0 from if_neg fun h3 => h2 (by
      rw [hw, map_mul, mul_assoc, h3, mul_one]), neg_zero, zero_add]
  · rw [show δ 1 = 1 from if_pos rfl, show δ (q c * 1) = 0 from if_neg fun h3 => h1 (by
      rw [hw, map_mul, ← mul_one (q c), h3, mul_one]), add_zero]
  · by_cases hj : x = .inr (.inl j)
    · have h1 := hΨx j hj
      rw [hj] at h1
      rw [map_zpow, h1, conj_zpow, ← map_zpow, hL1 _ hjk, mul_one, mul_inv_cancel]
    · rw [map_zpow, hΨb _ (Subgroup.subset_closure ⟨_, fun h => hj h.symm, rfl⟩), ← map_zpow,
        hL1 _ hjk]

end UniversalPairing
