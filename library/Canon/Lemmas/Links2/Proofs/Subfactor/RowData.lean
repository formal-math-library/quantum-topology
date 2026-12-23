import Canon.Lemmas.VonNeumann.FiniteDimSqrt
import Canon.Other.Proofs.Lemmas.Subfactor.RowData
import Canon.Published2.MarkovTower

/-!
# Rows of the proofs as Markov towers

In the proofs a row of a standard invariant is a sequence of algebras and maps `A 0 → A 1 → ⋯` with
Jones projections and a trace, `Canon.Subfactor.IsRowData`.  In finite dimension it is the same as
an official Markov tower, `Published2.IsMarkovTower`, with a faithful trace that the conditional
expectations preserve.

## Main result

* `Published2.Links.Subfactor.isMarkovTower_iff`: the conditions agree whenever the algebras of a
  sequence of maps are subalgebras of one algebra.
-/

open scoped ComplexOrder

universe u v

namespace Published2.Links.Subfactor

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {e : ∀ k, A (k + 2)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

/-- The expectations of a row are linear maps. -/
theorem exists_linearMap (h : Canon.Subfactor.IsRowData e ι φ τ) (k : ℕ) :
    ∃ E : A (k + 1) →ₗ[ℂ] A k, ∀ y, e k * ι (k + 1) y * e k = ι (k + 1) (ι k (E y)) * e k := by
  choose z hz using h.corner k
  exact ⟨
    { toFun := z
      map_add' := fun x y => h.eq_of_map_map_mul_proj <| by
        rw [← hz, map_add, mul_add, add_mul, hz, hz, ← add_mul, map_add, map_add]
      map_smul' := fun c x => h.eq_of_map_map_mul_proj <| by
        rw [← hz, map_smul, mul_smul_comm, smul_mul_assoc, hz, RingHom.id_apply, map_smul, map_smul,
          smul_mul_assoc] }, hz⟩

/-- The expectations of a row of finite dimension are positive. -/
theorem exists_star_mul_self_eq [∀ k, StarModule ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    (h : Canon.Subfactor.IsRowData e ι φ τ) {k : ℕ} {y : A (k + 1)} {z : A k}
    (hz : e k * ι (k + 1) (star y * y) * e k = ι (k + 1) (ι k z) * e k) :
    ∃ w, star w * w = z := by
  have hpos (k : ℕ) (a : A k) : 0 ≤ φ k (star a * a) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (h.trace_pos k a ha).le
  obtain ⟨w, hw, hwz⟩ := exists_star_eq_self_mul_self_eq (φ k) (hpos k)
    (fun a ha => h.eq_zero_of_trace_eq_zero ha) (p := z)
    (h.eq_of_map_map_mul_proj <| by
      rw [← h.star_map_map_mul_proj, ← hz]
      simp only [star_mul, h.proj_star, ← map_star, star_star, mul_assoc]) fun a => by
    have h1 : φ k (star a * (z * a)) = φ (k + 1) (star (y * ι k a) * (y * ι k a)) := by
      rw [h.trace_mul_comm, mul_assoc, h.trace_mul_comm, h.trace_mul_corner hz, map_mul (ι k),
        mul_assoc, h.trace_mul_comm, star_mul, map_star]
      simp only [mul_assoc]
    rw [h1]
    exact (Complex.nonneg_iff.1 (hpos _ _)).1
  exact ⟨w, by rw [hw, hwz]⟩

variable {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {f : ∀ k, A k →⋆ₐ[ℂ] 𝔄} {tr : 𝔄 →ₗ[ℂ] ℂ}

/-- A row of the proofs inside one algebra is an official tower. -/
theorem exists_of_isRowData [∀ k, StarModule ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    (hf : ∀ k, Function.Injective (f k)) (hι : ∀ k x, f (k + 1) (ι k x) = f k x)
    (htr : ∀ k x, tr (f k x) = φ k x) (h : Canon.Subfactor.IsRowData e ι φ τ) :
    ∃ E, IsMarkovTower (fun k => (f k).range) E (fun k => ⟨f (k + 2) (e k), e k, rfl⟩) τ ∧
      ∀ k x, tr (E k x) = tr x := by
  choose E hE using exists_linearMap h
  let σ (k : ℕ) : A k ≃⋆ₐ[ℂ] (f k).range := StarAlgEquiv.ofInjective (f k) (hf k)
  let F (k : ℕ) : (f (k + 1)).range →ₗ[ℂ] (f k).range :=
    (σ k).toAlgEquiv.toLinearMap ∘ₗ E k ∘ₗ (σ (k + 1)).symm.toAlgEquiv.toLinearMap
  have hF (k : ℕ) (y : A (k + 1)) : F k (σ (k + 1) y) = σ k (E k y) :=
    congrArg (fun y => σ k (E k y)) ((σ (k + 1)).symm_apply_apply y)
  have hσ (k : ℕ) : Function.Surjective (σ k) := EquivLike.surjective (σ k)
  have hle (k : ℕ) : (f k).range ≤ (f (k + 1)).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ι k x, hι k x⟩
  have hmono : Monotone fun k => (f k).range := monotone_nat_of_le_succ hle
  have hcomm (k : ℕ) (x : 𝔄) (hx : x ∈ (f k).range) : Commute x (f (k + 2) (e k)) := by
    obtain ⟨y, rfl⟩ := hx
    have := congrArg (f (k + 2)) (h.commute k y)
    rw [map_mul, map_mul, hι, hι] at this
    exact this.symm
  refine ⟨F,
    { le_succ := hle
      apply_of_mem := fun k x hx => ?_
      apply_mul_mul := fun k a b x y hy => ?_
      apply_nonneg := fun k x => ?_
      eq_zero_of_apply := fun k x hx => ?_
      pos := h.pos
      isStarProjection := fun k => (h.isStarProjection k).map (σ (k + 2))
      isJonesSequence :=
        { isIdempotentElem := fun k => ((h.isStarProjection k).map (f (k + 2))).1
          mul_succ_mul := fun k => by
            have := congrArg (f (k + 3)) (h.mul_succ_mul k)
            simpa only [map_mul, map_smul, hι] using this
          succ_mul_mul := fun k => by
            have := congrArg (f (k + 3)) (h.proj_mul_map_proj_mul_proj k)
            simpa only [map_mul, map_smul, hι] using this
          commute := fun j k hjk => hcomm k _ (hmono (show j + 2 ≤ k from hjk) ⟨e j, rfl⟩) }
      mul_mul := fun k x => ?_
      apply_e := fun k => ?_
      pull_down := fun k x => ?_ }, fun k x => ?_⟩
  · obtain ⟨r, hr⟩ := hx
    replace hr : f k r = x := hr
    obtain rfl : σ (k + 1) (ι k r) = x := Subtype.ext ((hι k r).trans hr)
    have h1 : E k (ι k r) = r := h.eq_of_map_map_mul_proj <| by
      rw [← hE, h.commute, mul_assoc, h.proj_mul_self]
    rw [hF, h1]
    exact (hι k r).symm
  · obtain ⟨a, rfl⟩ := hσ k a
    obtain ⟨b, rfl⟩ := hσ k b
    obtain ⟨x, rfl⟩ := hσ (k + 1) x
    obtain ⟨y, rfl⟩ := hσ (k + 1) y
    have h1 : y = ι k a * x * ι k b := hf (k + 1) <| by
      rw [map_mul, map_mul, hι, hι]
      exact hy
    have h2 : E k y = a * E k x * b := h.eq_of_map_map_mul_proj <| by
      calc ι (k + 1) (ι k (E k y)) * e k
          = e k * ι (k + 1) (ι k a) * ι (k + 1) x * (ι (k + 1) (ι k b) * e k) := by
            rw [← hE, h1]
            simp only [map_mul, mul_assoc]
        _ = ι (k + 1) (ι k a) * (e k * ι (k + 1) x * e k) * ι (k + 1) (ι k b) := by
            rw [h.commute, ← h.commute k b]
            simp only [mul_assoc]
        _ = _ := by
            rw [hE]
            simp only [map_mul, mul_assoc, h.commute]
    rw [hF, hF, h2, map_mul, map_mul]
  · obtain ⟨x, rfl⟩ := hσ (k + 1) x
    obtain ⟨w, hw⟩ := exists_star_mul_self_eq h (hE k (star x * x))
    rw [← map_star, ← map_mul, hF, ← hw]
    exact AddSubmonoid.subset_closure ⟨σ k w, by simp only [map_mul, map_star]⟩
  · obtain ⟨x, rfl⟩ := hσ (k + 1) x
    rw [← map_star, ← map_mul, hF, map_eq_zero_iff (σ k) (EquivLike.injective (σ k))] at hx
    have h1 := h.trace_mul_corner (hE k (star x * x)) 1
    rw [hx, mul_zero, map_zero, map_one, one_mul] at h1
    rw [h.eq_zero_of_trace_eq_zero h1.symm, map_zero]
  · obtain ⟨x, rfl⟩ := hσ (k + 1) x
    have := congrArg (f (k + 2)) (hE k x)
    simp only [map_mul, hι] at this
    rw [hF]
    exact this
  · have h1 : E (k + 1) (e k) = (τ : ℂ) • 1 := h.eq_of_map_map_mul_proj <| by
      rw [← hE, h.proj_mul_map_proj_mul_proj]
      simp only [map_smul, map_one, smul_mul_assoc, one_mul]
    exact (hF (k + 1) (e k)).trans (by rw [h1, map_smul, map_one])
  · obtain ⟨x, rfl⟩ := hσ (k + 2) x
    obtain ⟨w, hw⟩ := h.pushdown k x
    have := congrArg (f (k + 2)) hw
    simp only [map_mul, hι] at this
    exact ⟨σ (k + 1) w, this⟩
  · obtain ⟨x, rfl⟩ := hσ (k + 1) x
    have h1 := h.trace_mul_corner (hE k x) 1
    rw [one_mul, map_one, one_mul, ← htr, ← htr] at h1
    rw [hF]
    exact h1

/-- An official tower with a trace is a row of the proofs. -/
theorem isRowData_of_range (hf : ∀ k, Function.Injective (f k))
    (hι : ∀ k x, f (k + 1) (ι k x) = f k x) (htr : ∀ k x, tr (f k x) = φ k x)
    {E : ∀ k, (f (k + 1)).range →ₗ[ℂ] (f k).range}
    (h : IsMarkovTower (fun k => (f k).range) E (fun k => ⟨f (k + 2) (e k), e k, rfl⟩) τ)
    (hE : ∀ k x, tr (E k x) = tr x) (hcomm : ∀ k x y, φ k (x * y) = φ k (y * x))
    (hpos : ∀ k x, x ≠ 0 → 0 < φ k (star x * x)) : Canon.Subfactor.IsRowData e ι φ τ := by
  have hproj (k : ℕ) : IsStarProjection (e k) := by
    obtain ⟨h1, h2⟩ := h.isStarProjection k
    refine ⟨hf (k + 2) ?_, hf (k + 2) ?_⟩
    · rw [map_mul]
      exact congrArg Subtype.val h1
    · rw [map_star]
      exact congrArg Subtype.val h2
  have hmul (k : ℕ) (y : A (k + 1)) (z : A k) (hz : f k z = E k ⟨f (k + 1) y, y, rfl⟩) :
      e k * ι (k + 1) y * e k = ι (k + 1) (ι k z) * e k := by
    refine hf (k + 2) ?_
    simp only [map_mul, hι, hz]
    exact h.mul_mul k ⟨f (k + 1) y, y, rfl⟩
  have hc (k : ℕ) (r : A k) : ι (k + 1) (ι k r) * e k = e k * ι (k + 1) (ι k r) * e k :=
    (hmul k _ r ((hι k r).symm.trans
      (h.apply_of_mem k ⟨f (k + 1) (ι k r), ι k r, rfl⟩ ⟨r, (hι k r).symm⟩).symm)).symm
  exact
    { pos := h.pos
      trace_mul_comm := hcomm
      trace_pos := hpos
      trace_map := fun k x => by rw [← htr, hι, htr]
      isStarProjection := hproj
      commute := fun k r => by
        have h1 := congrArg star (hc k (star r))
        simp only [star_mul, map_star, star_star, (hproj k).2.star_eq] at h1
        rw [h1, ← mul_assoc, hc]
      mul_succ_mul := fun k => hf (k + 3) <| by
        simpa only [map_mul, map_smul, hι] using h.isJonesSequence.mul_succ_mul k
      corner := fun k y => by
        obtain ⟨z, hz⟩ := (E k ⟨f (k + 1) y, y, rfl⟩).2
        exact ⟨z, hmul k y z hz⟩
      markov := fun k y => by
        have h0 : f (k + 2) (ι (k + 1) y * e k) = f (k + 1) y * f (k + 2) (e k) * 1 := by
          rw [map_mul, hι, mul_one]
        have h1 := h.apply_mul_mul (k + 1) ⟨f (k + 1) y, y, rfl⟩ 1 ⟨f (k + 2) (e k), e k, rfl⟩
          ⟨f (k + 2) (ι (k + 1) y * e k), _, rfl⟩ h0
        rw [h.apply_e, mul_one, mul_smul_comm, mul_one] at h1
        have h2 := hE (k + 1) ⟨f (k + 2) (ι (k + 1) y * e k), _, rfl⟩
        rw [h1] at h2
        rw [← htr, ← h2, ← htr, ← smul_eq_mul, ← map_smul]
        rfl
      pushdown := fun k x => by
        obtain ⟨⟨_, y, rfl⟩, h1⟩ := h.pull_down k ⟨f (k + 2) x, x, rfl⟩
        refine ⟨y, hf (k + 2) ?_⟩
        rw [map_mul, map_mul, hι]
        exact h1 }

/-- **Markov towers.**  Let the algebras of a sequence of maps have finite dimension and be
subalgebras of one algebra.  Then a row of the proofs is an official Markov tower with a faithful
trace that the conditional expectations preserve. -/
theorem isMarkovTower_iff [∀ k, StarModule ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)]
    (hf : ∀ k, Function.Injective (f k)) (hι : ∀ k x, f (k + 1) (ι k x) = f k x)
    (htr : ∀ k x, tr (f k x) = φ k x) :
    ((∃ E, IsMarkovTower (fun k => (f k).range) E (fun k => ⟨f (k + 2) (e k), e k, rfl⟩) τ ∧
      ∀ k x, tr (E k x) = tr x) ∧ (∀ k x y, φ k (x * y) = φ k (y * x)) ∧
      ∀ k x, x ≠ 0 → 0 < φ k (star x * x)) ↔ Canon.Subfactor.IsRowData e ι φ τ :=
  ⟨fun ⟨⟨_, h, hE⟩, hcomm, hpos⟩ => isRowData_of_range hf hι htr h hE hcomm hpos,
    fun h => ⟨exists_of_isRowData hf hι htr h, h.trace_mul_comm, h.trace_pos⟩⟩

end Published2.Links.Subfactor
