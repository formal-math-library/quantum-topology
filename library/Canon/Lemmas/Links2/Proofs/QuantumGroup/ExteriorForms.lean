import Canon.Lemmas.Hopf.FRT.ClassicalExterior

/-!
# Linear forms on the quantum exterior powers of the orthogonal series

The proofs about the orthogonal series study functions on words that kill the relations of a
braiding datum.  For the datum of the vector representation in type `B` or `D`, at a parameter that
is no root of unity, these functions are the linear forms on the official quantum exterior powers,
up to a change of basis by a diagonal matrix.  In type `C` the official quantum exterior powers keep
the form, which the functions of the proofs kill.

## Main results

* `Published2.Links.ExteriorForms.killsRelations_iff`: the functions are linear forms.
* `Published2.Links.ExteriorForms.isExteriorBounded_iff`: the bound on the degree.
-/

open ClassicalSeries

universe u

namespace Published2.Links.ExteriorForms

variable {k : Type u} [Field k] {S : ClassicalSeries} (hA : S ≠ A) (hC : S ≠ C) {n : ℕ}
  (hn : S.minParam ≤ n) {t : kˣ} (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
  {d : BMW.Datum k k (Fin (S.dim n))}
  (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d)

include hA hC hn ht hd

/-- **The functions that kill the relations are the linear forms on the quantum exterior power**,
read on words and multiplied by the diagonal matrix of the change of basis. -/
theorem killsRelations_iff {m : ℕ} (f : List (Fin (S.dim n)) → k) :
    d.KillsRelations m f ↔ ∃ φ : S.ExteriorPower n t m →ₗ[k] k, ∀ I : Fin m → Fin (S.dim n),
      f (List.ofFn I) = (∏ r, S.gauge n t (I r)) * φ (S.exteriorWord n t I) := by
  have hg (I : Fin m → Fin (S.dim n)) : ∏ r, S.gauge n t (I r) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => S.gauge_ne_zero n t _
  rw [← exteriorRelations_le_ker_iff hA hn ht hd (if_neg hC)]
  refine ⟨fun h => ⟨Submodule.liftQ _ _ h, fun I => ?_⟩, fun ⟨φ, hφ⟩ x hx => ?_⟩
  · change _ = _ * Fintype.linearCombination k _ (Pi.single I 1)
    rw [Fintype.linearCombination_apply_single, one_smul, mul_div_cancel₀ _ (hg I)]
  · have e : (Fintype.linearCombination k fun I : Fin m → Fin (S.dim n) =>
        f (List.ofFn I) / ∏ r, S.gauge n t (I r)) = φ ∘ₗ (S.exteriorRelations n t m).mkQ := by
      refine LinearMap.pi_ext' fun I => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.coe_single, Fintype.linearCombination_apply_single,
        one_smul, hφ, mul_div_cancel_left₀ _ (hg I), Submodule.mkQ_apply, exteriorWord]
    rw [LinearMap.mem_ker, e, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]

/-- Every linear form comes from a function that kills the relations. -/
theorem exists_killsRelations {m : ℕ} (φ : S.ExteriorPower n t m →ₗ[k] k) :
    ∃ f : List (Fin (S.dim n)) → k, d.KillsRelations m f ∧ ∀ I : Fin m → Fin (S.dim n),
      f (List.ofFn I) = (∏ r, S.gauge n t (I r)) * φ (S.exteriorWord n t I) := by
  let f : List (Fin (S.dim n)) → k := fun w => if h : w.length = m then
    (∏ r : Fin m, S.gauge n t (w[(r : ℕ)]'(by omega))) *
      φ (S.exteriorWord n t fun r => w[(r : ℕ)]'(by omega)) else 0
  have hf (I : Fin m → Fin (S.dim n)) :
      f (List.ofFn I) = (∏ r, S.gauge n t (I r)) * φ (S.exteriorWord n t I) := by simp [f]
  exact ⟨f, (killsRelations_iff hA hC hn ht hd f).2 ⟨φ, hf⟩, hf⟩

/-- **The bound on the quantum exterior algebra**: the powers above the degree `N` vanish, and the
one of degree `N` is at most a line. -/
theorem isExteriorBounded_iff (N : ℕ) :
    d.IsExteriorBounded N ↔ (∀ m, N < m → Subsingleton (S.ExteriorPower n t m)) ∧
      Module.finrank k (S.ExteriorPower n t N) ≤ 1 := by
  have hg {m : ℕ} (I : Fin m → Fin (S.dim n)) : ∏ r, S.gauge n t (I r) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => S.gauge_ne_zero n t _
  have hw {m : ℕ} (w : List (Fin (S.dim n))) (h : w.length = m) :
      ∃ I : Fin m → Fin (S.dim n), List.ofFn I = w := by
    subst h
    exact ⟨w.get, List.ofFn_get w⟩
  have hext {m : ℕ} {φ ψ : S.ExteriorPower n t m →ₗ[k] k}
      (h : ∀ I, φ (S.exteriorWord n t I) = ψ (S.exteriorWord n t I)) : φ = ψ :=
    Submodule.linearMap_qext _ (LinearMap.pi_ext' fun I => LinearMap.ext_ring (h I))
  constructor
  · refine fun h => ⟨fun m hm => subsingleton_of_forall_eq 0 fun x =>
      (Module.forall_dual_apply_eq_zero_iff k x).1 fun φ => ?_, ?_⟩
    · obtain ⟨f, hf, hφ⟩ := exists_killsRelations hA hC hn ht hd φ
      refine LinearMap.congr_fun (hext (ψ := 0) fun I => ?_) x
      exact (mul_eq_zero.1 ((hφ I).symm.trans (h.eq_zero hm f hf _ List.length_ofFn))).resolve_left
        (hg I)
    · have key (φ ψ : S.ExteriorPower n t N →ₗ[k] k) (x y : S.ExteriorPower n t N) :
          φ x * ψ y = ψ x * φ y := by
        obtain ⟨f, hf, hφ⟩ := exists_killsRelations hA hC hn ht hd φ
        obtain ⟨g, hg', hψ⟩ := exists_killsRelations hA hC hn ht hd ψ
        refine LinearMap.congr_fun (f := φ x • ψ) (g := ψ x • φ) (hext fun J => ?_) y
        refine (mul_comm _ _).trans (.trans ?_ (mul_comm _ _))
        refine LinearMap.congr_fun (f := ψ (S.exteriorWord n t J) • φ)
          (g := φ (S.exteriorWord n t J) • ψ) (hext fun I => ?_) x
        have e := h.proportional f g hf hg' (List.ofFn I) (List.ofFn J) List.length_ofFn
          List.length_ofFn
        rw [hφ, hφ, hψ, hψ] at e
        refine mul_left_cancel₀ (mul_ne_zero (hg I) (hg J)) ?_
        simp only [LinearMap.smul_apply, smul_eq_mul]
        linear_combination e
      by_cases h0 : ∀ (φ : S.ExteriorPower n t N →ₗ[k] k) x, φ x = 0
      · exact finrank_le_one 0 fun x => ⟨0, (zero_smul k _).trans
          ((Module.forall_dual_apply_eq_zero_iff k x).1 fun φ => h0 φ x).symm⟩
      · push Not at h0
        obtain ⟨φ, v, hv⟩ := h0
        refine finrank_le_one v fun x => ⟨φ x / φ v, sub_eq_zero.1 ?_⟩
        refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, div_mul_eq_mul_div, div_eq_iff hv, key]
  · rintro ⟨h1, h2⟩
    refine ⟨fun {m} hm g hg w hl => ?_, fun g g' hg hg' w w' hl hl' => ?_⟩
    · obtain ⟨I, rfl⟩ := hw w hl
      obtain ⟨φ, hφ⟩ := (killsRelations_iff hA hC hn ht hd g).1 hg
      have := h1 m hm
      rw [hφ, Subsingleton.elim (S.exteriorWord n t I) 0, map_zero, mul_zero]
    · obtain ⟨I, rfl⟩ := hw w hl
      obtain ⟨J, rfl⟩ := hw w' hl'
      obtain ⟨φ, hφ⟩ := (killsRelations_iff hA hC hn ht hd g).1 hg
      obtain ⟨ψ, hψ⟩ := (killsRelations_iff hA hC hn ht hd g').1 hg'
      obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h2
      obtain ⟨a, ha⟩ := hv (S.exteriorWord n t I)
      obtain ⟨b, hb⟩ := hv (S.exteriorWord n t J)
      rw [hφ, hφ, hψ, hψ, ← ha, ← hb]
      simp only [map_smul, smul_eq_mul]
      ring

end Published2.Links.ExteriorForms
