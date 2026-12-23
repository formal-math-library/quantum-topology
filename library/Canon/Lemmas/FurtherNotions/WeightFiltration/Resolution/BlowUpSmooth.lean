/-
The weighted blow-up of a smooth variety is smooth.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpChart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.CentreChart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.ChartTransfer
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.GlobalCentre

/-!
# The weighted blow-up of a smooth variety

## Main results

* `FurtherNotions.WeightFiltration.IsGlobalCentre.exists_isChart`
-/

open LaurentPolynomial

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A] [Algebra ℂ A] {f : A}

/-- Local coordinates for a ring that agrees with the ring of a weighted blow-up up to powers of a
function `f` that does not vanish. -/
theorem IsChart.exists_blowUpRing [Algebra.FiniteType ℂ A] {ι κ : Type*} [Finite ι] [Finite κ]
    {y : ι → A} {r : ι → ℕ} (hr : ∀ i, 0 < r i) {x : κ → A} {G G' : Set (A × ℕ)}
    (hG : ∀ p ∈ G, p = (1, 1)) (hG' : G'.Finite)
    (h : blowUpRing G' ≤ saturation (blowUpRing (Set.range (fun i => (y i, r i)) ∪ G)) f)
    (h' : blowUpRing (Set.range (fun i => (y i, r i)) ∪ G) ≤ saturation (blowUpRing G') f)
    {ψ : blowUpRing G' →ₐ[ℂ] ℂ} (hf : ψ (algebraMap A _ f) ≠ 0)
    (hx : IsChart (ψ.comp (IsScalarTower.toAlgHom ℂ A _)) (Sum.elim y x)) :
    (∃ z : Option (ι ⊕ κ) → blowUpRing G', IsChart ψ z) ∧
      ∃ D : Derivation ℂ (blowUpRing G') (blowUpRing G'), ψ (D ⟨T 1, T_mem_blowUpRing G'⟩) ≠ 0 := by
  have : Algebra.FiniteType A (blowUpRing G') := (Subalgebra.fg_iff_finiteType _).1
    (Subalgebra.fg_def.2 ⟨_, (hG'.image _).insert _, rfl⟩)
  have := Algebra.FiniteType.trans (R := ℂ) (S := A) (A := blowUpRing G') inferInstance this
  let j := (Subalgebra.inclusion h).restrictScalars ℂ
  have hj : Function.Injective j := Subalgebra.inclusion_injective h
  have hfj : ∀ s, ∃ (n : ℕ) (b : blowUpRing G'), j b = j (algebraMap A _ f) ^ n * s := fun s => by
    obtain ⟨n, hn⟩ := saturation_le h' s.2
    exact ⟨n, ⟨_, hn⟩, Subtype.ext (by simp [j])⟩
  obtain ⟨ψ', rfl⟩ := exists_comp_eq hj hfj hf
  obtain ⟨⟨z, hz⟩, D, hD⟩ := IsChart.blowUp hr hG rfl rfl hf hx
  obtain ⟨M, δ, hδ⟩ := exists_derivation_eq hj hfj D
  refine ⟨hz.exists_comp hj hfj hf, δ, ?_⟩
  rw [AlgHom.comp_apply, hδ, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hf) (hD _ rfl)

/-- **The weighted blow-up of a smooth variety is smooth**: it has local coordinates at its points
over the points with local coordinates, one more than there, and the differential of `T` is not
zero. -/
theorem IsGlobalCentre.exists_isChart [Algebra ℚ A] [Algebra.FiniteType ℂ A]
    {X : Set (A →ₐ[ℂ] ℂ)} {E : Set (ℚ × A)} {v : List ℚ} {I : ℚ → Ideal A}
    (hI : IsGlobalCentre X E v I) {N : ℕ} (hN : 0 < N) {G : Set (A × ℕ)} (hG : G.Finite)
    (hGI : ∀ p ∈ G, 0 < p.2 ∧ p.1 ∈ I (p.2 / N))
    (hv : ∀ w ∈ 1 :: v, ∃ m : ℕ, (m : ℚ) = N * w ∧ Ideal.span {g | (g, m) ∈ G} = I w)
    {ψ : blowUpRing G →ₐ[ℂ] ℂ} (hψ : ψ.comp (IsScalarTower.toAlgHom ℂ A _) ∈ X)
    {κ : Type*} [Finite κ] {x : κ → A} (hx : IsChart (ψ.comp (IsScalarTower.toAlgHom ℂ A _)) x) :
    (∃ n ≤ Nat.card κ + 1, ∃ z : Fin n → blowUpRing G, IsChart ψ z) ∧
      ∃ D : Derivation ℂ (blowUpRing G) (blowUpRing G), ψ (D ⟨T 1, T_mem_blowUpRing G⟩) ≠ 0 := by
  by_cases h1 : ∀ a ∈ I 1, ψ.comp (IsScalarTower.toAlgHom ℂ A _) a = 0
  · -- over the centre
    obtain ⟨f, l, hl, -, rfl, hIl⟩ := hI.exists_isCentreNear _ hψ h1
    obtain ⟨S, hS⟩ := hl.exists_isChart hx
    choose r hr hrI using fun i : Fin l.length => hv (l.get i).2
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.get_mem l i)))
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    have hr0 : ∀ i, 0 < r i := fun i => by
      have := mul_pos hN' (hl.pos _ (List.get_mem l i))
      rw [← hr i] at this
      exact_mod_cast this
    have h₁ : blowUpRing G ≤ saturation (blowUpRing
        (Set.range (fun i : Fin l.length => ((l.get i).1, r i)) ∪ ∅)) f := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | ⟨p, hp, rfl⟩)
      · exact le_saturation _ _ (T_mem_blowUpRing _)
      · obtain ⟨n, hn⟩ := (hIl (p.2 / N)).1 _ (hGI p hp).2
        obtain ⟨y, -, hy⟩ := exists_mem_pow_mul_eq (algebraMap A (blowUpRing
          (Set.range (fun i : Fin l.length => ((l.get i).1, r i)) ∪ ∅))) hN ⊤ (fun q hq => by
            obtain ⟨i, rfl⟩ := List.get_of_mem hq
            exact ⟨r i, hr i, ⟨_, C_mul_T_mem_blowUpRing (.inl ⟨i, rfl⟩)⟩, trivial,
              (T_pow_mul_eq_iff (T_mem_blowUpRing _)).2 rfl⟩) (hGI p hp).1 hn
        refine ⟨n, ?_⟩
        rw [← mul_assoc, ← map_mul, ← (T_pow_mul_eq_iff _).1 hy]
        exact y.2
    have h₂ : blowUpRing (Set.range (fun i : Fin l.length => ((l.get i).1, r i)) ∪ ∅) ≤
        saturation (blowUpRing G) f := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | ⟨p, ⟨i, rfl⟩ | hp, rfl⟩)
      · exact le_saturation _ _ (T_mem_blowUpRing _)
      · obtain ⟨n, hn⟩ := (hIl (l.get i).2).2 _ (mem_weightIdeal_of_mem (List.get_mem l i))
        refine ⟨n, ?_⟩
        rw [← mul_assoc, ← map_mul]
        exact C_mul_T_mem_of_mem_span (hrI i ▸ hn)
      · exact hp.elim
    obtain ⟨⟨z, hz⟩, hD⟩ := IsChart.exists_blowUpRing hr0 (by simp) hG h₁ h₂ hl.apply_ne_zero hS
    refine ⟨⟨_, ?_, hz.exists_fin⟩, hD⟩
    have := Fintype.ofFinite κ
    have := Fintype.ofFinite S
    simpa using hx.card_le hS
  · -- outside the centre
    push Not at h1
    obtain ⟨a, ha, hφa⟩ := h1
    obtain ⟨m, hm, hmI⟩ := hv 1 List.mem_cons_self
    obtain ⟨g, hg, hφg⟩ : ∃ g, (g, m) ∈ G ∧ ψ.comp (IsScalarTower.toAlgHom ℂ A _) g ≠ 0 := by
      by_contra! hcon
      refine hφa (Ideal.span_le (I := RingHom.ker (ψ.comp (IsScalarTower.toAlgHom ℂ A _)))
        |>.2 (fun g hg => hcon g hg) (hmI ▸ ha))
    have hx' : IsChart (ψ.comp (IsScalarTower.toAlgHom ℂ A _))
        (Sum.elim (Fin.elim0 : Fin 0 → A) x) := by
      convert hx.comp_equiv (Equiv.emptySum (Fin 0) κ) with i
      rcases i with i | i
      · exact i.elim0
      · rfl
    have h₁ : blowUpRing G ≤ saturation (blowUpRing
        (Set.range (fun i : Fin 0 => ((Fin.elim0 i : A), (Fin.elim0 i : ℕ))) ∪ {(1, 1)})) g := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | ⟨p, hp, rfl⟩)
      · exact le_saturation _ _ (T_mem_blowUpRing _)
      · refine mul_mem (Subalgebra.algebraMap_mem _ _) (le_saturation _ _ ?_)
        simpa using pow_mem (C_mul_T_mem_blowUpRing (G := Set.range
          (fun i : Fin 0 => ((Fin.elim0 i : A), (Fin.elim0 i : ℕ))) ∪ {(1, 1)}) (.inr rfl)) p.2
    have h₂ : blowUpRing
        (Set.range (fun i : Fin 0 => ((Fin.elim0 i : A), (Fin.elim0 i : ℕ))) ∪ {(1, 1)}) ≤
        saturation (blowUpRing G) g := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | ⟨p, ⟨i, rfl⟩ | rfl, rfl⟩)
      · exact le_saturation _ _ (T_mem_blowUpRing _)
      · exact i.elim0
      · refine ⟨1, ?_⟩
        have h := mul_mem (C_mul_T_mem_blowUpRing hg)
          (T_mem_of_nonneg (T_mem_blowUpRing G) (n := m - 1) (by have := (hGI _ hg).1; lia))
        rw [mul_assoc, ← T_add, show -(m : ℤ) + (m - 1) = -1 by ring] at h
        simpa using h
    obtain ⟨⟨z, hz⟩, hD⟩ :=
      IsChart.exists_blowUpRing (fun i => i.elim0) (by simp) hG h₁ h₂ hφg hx'
    exact ⟨⟨_, by simp, hz.exists_fin⟩, hD⟩

end FurtherNotions.WeightFiltration
