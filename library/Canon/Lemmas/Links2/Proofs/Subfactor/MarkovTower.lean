import Canon.Lemmas.Links2.Proofs.Subfactor.RowData
import Canon.Lemmas.Links2.Proofs.Subfactor.TowerUnion

/-!
# Tracial Markov towers

In the proofs a tracial Markov tower is a sequence of algebras and maps `A 0 → A 1 → ⋯`,
`Canon.Subfactor.IsTracialMarkovTower`.  The official towers `Published2.IsTracialMarkovTower` are
increasing sequences of subalgebras of one algebra.  The two notions agree: the algebras of a tower
of the first kind are subalgebras of their union.

## Main results

* `Published2.Links.Subfactor.isTracialMarkovTower_iff`: the conditions agree whenever the algebras
  of a sequence of maps are subalgebras of one algebra.
* `Published2.Links.Subfactor.exists_isTracialMarkovTower`: every tower of the proofs is an official
  one.
* `Published2.Links.Subfactor.isTracialMarkovTower_inclusion_iff`: every official tower is one of
  the proofs.
-/

open scoped ComplexOrder

universe u v

namespace Published2.Links.Subfactor

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  [∀ k, StarModule ℂ (A k)] {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {e : ∀ k, A (k + 2)}
  {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

section Subalgebras

variable {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {f : ∀ k, A k →⋆ₐ[ℂ] 𝔄} {tr : 𝔄 →ₗ[ℂ] ℂ}

/-- **Tracial Markov towers.**  Let the algebras of a sequence of maps be subalgebras of one
algebra.  Then the conditions of the proofs on the sequence of maps are the official conditions on
the subalgebras. -/
theorem isTracialMarkovTower_iff (hf : ∀ k, Function.Injective (f k))
    (hι : ∀ k x, f (k + 1) (ι k x) = f k x) (htr : ∀ k x, tr (f k x) = φ k x) :
    (∃ E, IsTracialMarkovTower (fun k => (f k).range) tr E
        (fun k => ⟨f (k + 2) (e k), e k, rfl⟩) τ) ↔
      Canon.Subfactor.IsTracialMarkovTower e ι φ τ := by
  constructor
  · rintro ⟨E, h⟩
    have hr := isRowData_of_range hf hι htr h.toIsMarkovTower h.tr_apply
      (fun k x y => by
        have h1 := h.tr_mul_comm k ⟨f k x, x, rfl⟩ ⟨f k y, y, rfl⟩
        rwa [← map_mul, ← map_mul, htr, htr] at h1) fun k x hx => by
        obtain ⟨r, hr, h1⟩ := h.tr_star_mul_self_pos k ⟨f k x, x, rfl⟩ fun h0 =>
          hx (hf k ((congrArg Subtype.val h0).trans (map_zero (f k)).symm))
        change tr (star (f k x) * f k x) = r at h1
        rw [← map_star, ← map_mul, htr] at h1
        rw [h1]
        exact_mod_cast hr
    exact
      { hr with
        finiteDimensional := fun k =>
          have := h.finiteDimensional k
          (StarAlgEquiv.ofInjective _ (hf k)).symm.toAlgEquiv.toLinearEquiv.finiteDimensional
        trace_one := fun k => by rw [← htr, map_one, h.tr_one]
        succ_mul_succ := hr.proj_mul_map_proj_mul_proj
        proj_mul_mul_proj := hr.exists_expectation }
  · intro h
    have := h.finiteDimensional
    obtain ⟨E, hE, htrE⟩ := exists_of_isRowData hf hι htr h.isRowData
    exact ⟨E,
      { hE with
        finiteDimensional := fun k =>
          (StarAlgEquiv.ofInjective _ (hf k)).toAlgEquiv.toLinearEquiv.finiteDimensional
        tr_one := by rw [← map_one (f 0), htr, h.trace_one]
        tr_mul_comm := by
          rintro k ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
          change tr (f k x * f k y) = tr (f k y * f k x)
          rw [← map_mul, ← map_mul, htr, htr, h.trace_mul_comm]
        tr_star_mul_self_pos := by
          rintro k ⟨_, x, rfl⟩ hx
          obtain ⟨h1, h2⟩ := Complex.pos_iff.1 <| h.trace_pos k x fun h0 =>
            hx (Subtype.ext (by rw [h0]; exact map_zero (f k)))
          refine ⟨_, h1, ?_⟩
          change tr (star (f k x) * f k x) = _
          rw [← map_star, ← map_mul, htr]
          exact Complex.ext rfl h2.symm
        tr_apply := htrE }⟩

/-- Every official tracial Markov tower is one of the proofs, with the inclusions as maps. -/
theorem isTracialMarkovTower_inclusion_iff {M : ℕ → StarSubalgebra ℂ 𝔄}
    (hM : ∀ k, M k ≤ M (k + 1)) {p : ∀ k, M (k + 2)} :
    (∃ E, IsTracialMarkovTower M tr E p τ) ↔
      Canon.Subfactor.IsTracialMarkovTower p (fun k => StarSubalgebra.inclusion (hM k))
        (fun k => tr ∘ₗ (M k).subtype.toLinearMap) τ := by
  rw [← isTracialMarkovTower_iff (tr := tr) (f := fun k => (M k).subtype)
    (fun k => Subtype.val_injective) (fun _ _ => rfl) fun _ _ => rfl]
  have key (N : ℕ → StarSubalgebra ℂ 𝔄) (hN : N = M) (q : ∀ k, N (k + 2))
      (hq : ∀ k, (q k : 𝔄) = p k) :
      (∃ E, IsTracialMarkovTower M tr E p τ) ↔ ∃ E, IsTracialMarkovTower N tr E q τ := by
    subst hN
    rw [funext fun k => Subtype.ext (hq k)]
  refine key (fun k => (M k).subtype.range) (funext fun k => SetLike.ext fun x => ?_) _ fun _ => rfl
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end Subalgebras

/-- Every tracial Markov tower of the proofs is an official one in the union of its algebras. -/
theorem exists_isTracialMarkovTower (h : Canon.Subfactor.IsTracialMarkovTower e ι φ τ) :
    (∀ k, Function.Injective (toUnion ι k)) ∧
      ∃ tr : Union ι →ₗ[ℂ] ℂ, (∀ k x, tr (toUnion ι k x) = φ k x) ∧
        ∃ E, IsTracialMarkovTower (fun k => (toUnion ι k).range) tr E
          (fun k => ⟨toUnion ι (k + 2) (e k), e k, rfl⟩) τ := by
  have hι := toUnion_injective h.isRowData.map_injective
  obtain ⟨tr, htr⟩ := exists_functional φ h.trace_map
  exact ⟨hι, tr, htr, (isTracialMarkovTower_iff hι (toUnion_succ ι) htr).2 h⟩

end Published2.Links.Subfactor
