/-
Reduction of moment algebras in stages.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentAlgebra

/-!
# Reduction in stages

A set of symmetries is averaged when there is a linear projection onto the functions fixed by it
that is linear over them and preserves the stable subspaces; the points of a reductive group are.
A reduction of a reduction by averaged symmetries is a reduction.

## Main results

* `FurtherTheorems.MooreTachikawa.MomentAlgebra.IsReduction.trans`: reduction in stages.
-/

noncomputable section

open TensorProduct

namespace FurtherTheorems.MooreTachikawa.MomentAlgebra

variable {S R S' R' S'' R'' : Type} [Monoid S] [AddCommGroup R] [Module ℂ R] [Monoid S']
  [AddCommGroup R'] [Module ℂ R'] [Monoid S''] [AddCommGroup R''] [Module ℂ R'']
  {ad : S →* Module.End ℂ R} {ad' : S' →* Module.End ℂ R'} {ad'' : S'' →* Module.End ℂ R''}

/-- The symmetries in `t` have a projection onto the functions fixed by them. -/
def HasAverage (M : MomentAlgebra ad) (t : Set S) : Prop :=
  ∃ E : M.carrier →ₗ[ℂ] M.carrier, (∀ x, E x ∈ M.fixed t) ∧
    (∀ s ∈ M.fixed t, ∀ x, E (s * x) = s * E x) ∧
    (∀ W : Submodule ℂ M.carrier, (∀ s ∈ t, ∀ x ∈ W, M.act s x ∈ W) → ∀ x ∈ W, E x ∈ W) ∧
    ∀ W : Submodule ℂ M.carrier, (∀ s ∈ t, ∀ x ∈ W, M.act s x ∈ W) →
      ∀ x, (∀ s ∈ t, M.act s x - x ∈ W) → E x - x ∈ W

variable {M : MomentAlgebra ad}

/-- Two sets of averaged symmetries that commute are averaged together. -/
theorem HasAverage.union {t t' : Set S} (h : M.HasAverage t) (h' : M.HasAverage t')
    (hcomm : ∀ s ∈ t, ∀ s' ∈ t', Commute s s') : M.HasAverage (t ∪ t') := by
  obtain ⟨E, hE₁, hE₂, hE₃, hE₄⟩ := h
  obtain ⟨F, hF₁, hF₂, hF₃, hF₄⟩ := h'
  have hfix : ∀ x, x ∈ M.fixed (t ∪ t') ↔ x ∈ M.fixed t ∧ x ∈ M.fixed t' := fun x ↦ by
    simp only [mem_fixed, Set.mem_union, or_imp, forall_and]
  refine ⟨E ∘ₗ F, fun x ↦ (hfix _).2 ⟨hE₁ _, ?_⟩, fun s hs x ↦ ?_,
    fun W hW x hx ↦ hE₃ W (fun s hs ↦ hW s (.inl hs)) _ (hF₃ W (fun s hs ↦ hW s (.inr hs)) x hx),
    fun W hW x hx ↦ ?_⟩
  · refine hE₃ (Subalgebra.toSubmodule (M.fixed t')) (fun s hs y hy ↦ ?_) _ (hF₁ x)
    refine mem_fixed.2 fun s' hs' ↦ ?_
    rw [← AlgHom.mul_apply, ← map_mul, ← (hcomm s hs s' hs').eq, map_mul, AlgHom.mul_apply,
      mem_fixed.1 hy s' hs']
  · rw [LinearMap.comp_apply, hF₂ s ((hfix s).1 hs).2, hE₂ s ((hfix s).1 hs).1]
    rfl
  · have h₁ := hE₃ W (fun s hs ↦ hW s (.inl hs)) _
      (hF₄ W (fun s hs ↦ hW s (.inr hs)) x fun s hs ↦ hx s (.inr hs))
    have h₂ := hE₄ W (fun s hs ↦ hW s (.inl hs)) x fun s hs ↦ hx s (.inl hs)
    rw [map_sub] at h₁
    simpa using add_mem h₁ h₂

/-- More symmetries that fix the same functions. -/
theorem HasAverage.mono {t t' : Set S} (h : M.HasAverage t) (htt' : t ⊆ t')
    (hfix : M.fixed t ≤ M.fixed t') : M.HasAverage t' := by
  obtain ⟨E, h₁, h₂, h₃, h₄⟩ := h
  have hle : M.fixed t' ≤ M.fixed t := fun x hx ↦ mem_fixed.2 fun s hs ↦ mem_fixed.1 hx s (htt' hs)
  exact ⟨E, fun x ↦ hfix (h₁ x), fun s hs ↦ h₂ s (hle hs),
    fun W hW ↦ h₃ W fun s hs ↦ hW s (htt' hs), fun W hW x hx ↦
      h₄ W (fun s hs ↦ hW s (htt' hs)) x fun s hs ↦ hx s (htt' hs)⟩

/-- A function fixed in the first stage lies in the radical of the ideal of all the moments exactly
when its class lies in the radical of that of the moments of the second stage. -/
theorem IsReductionMap.mem_radical_iff {t : Set S} {n : Set R} {N : MomentAlgebra ad'}
    {f : S' → S} {g : R' → R} {π : M.fixed t →ₐ[ℂ] N.carrier} (hπ : M.IsReductionMap t n N f g π)
    (ht : M.HasAverage t) (hn : ∀ s ∈ t, ∀ r ∈ n, ad s r ∈ n) (n' : Set R') (x : M.fixed t) :
    π x ∈ (N.momentIdeal n').radical ↔ (x : M.carrier) ∈ (M.momentIdeal (n ∪ g '' n')).radical := by
  obtain ⟨E, hE₁, hE₂, hE₃, hE₄⟩ := ht
  have hEfix : ∀ x ∈ M.fixed t, E x = x := fun x hx ↦ by
    have := hE₄ ⊥ (fun s _ y hy ↦ by rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact zero_mem _) x
      fun s hs ↦ by rw [mem_fixed.1 hx s hs, sub_self]; exact zero_mem _
    exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 this)
  have hsup : M.momentIdeal (n ∪ g '' n') = M.momentIdeal n ⊔ M.momentIdeal (g '' n') := by
    rw [momentIdeal, Set.image_union, Ideal.span_union]
    rfl
  choose m hm hm' using hπ.moment
  have hmap : (Ideal.span (m '' n')).map π = N.momentIdeal n' := by
    rw [Ideal.map_span, Set.image_image, momentIdeal, Set.image_congr' hm']
  constructor
  · rintro ⟨k, hk⟩
    rw [← map_pow, ← hmap, Ideal.mem_map_iff_of_surjective π hπ.surjective] at hk
    obtain ⟨y, hy, hxy⟩ := hk
    have hy' : (y : M.carrier) ∈ M.momentIdeal (g '' n') := by
      have := Ideal.mem_map_of_mem (M.fixed t).val hy
      rw [Ideal.map_span, Set.image_image] at this
      rw [momentIdeal, Set.image_image]
      exact (congrArg (_ ∈ ·) (congrArg Ideal.span (Set.image_congr' hm))).mp this
    rw [← sub_eq_zero, ← map_sub, hπ.eq_zero_iff] at hxy
    refine (M.momentIdeal (n ∪ g '' n')).radical_isRadical ⟨k, ?_⟩
    have := sub_mem (Ideal.le_radical (hsup ▸ Ideal.mem_sup_right hy'))
      (Ideal.radical_mono (hsup ▸ le_sup_left) hxy)
    simpa using this
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hsup ▸ hk)
    have hEb : ∀ b ∈ M.momentIdeal (g '' n'), ∀ c, π ⟨E (c * b), hE₁ _⟩ ∈ N.momentIdeal n' := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hb
        intro c
        rw [show (⟨E (c * M.moment (g r)), hE₁ _⟩ : M.fixed t) = m r * ⟨E c, hE₁ c⟩ from
          Subtype.ext ((congrArg E ((mul_comm c _).trans (congrArg (· * c) (hm r).symm))).trans
            (hE₂ _ (m r).2 c)), map_mul, hm']
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, hr, rfl⟩)
      | zero =>
        intro c
        rw [show (⟨E (c * 0), hE₁ _⟩ : M.fixed t) = 0 from Subtype.ext (by simp), map_zero]
        exact zero_mem _
      | add u v _ _ hu hv =>
        intro c
        rw [show (⟨E (c * (u + v)), hE₁ _⟩ : M.fixed t) =
          ⟨E (c * u), hE₁ _⟩ + ⟨E (c * v), hE₁ _⟩ from Subtype.ext (by simp [mul_add]), map_add]
        exact add_mem (hu c) (hv c)
      | smul d u _ hu => intro c; simpa [smul_eq_mul, mul_assoc] using hu (c * d)
    have hst : ∀ s ∈ t, ∀ y ∈ M.momentIdeal n, M.act s y ∈ M.momentIdeal n := fun s hs y hy ↦
      (Ideal.span_le.2 (by
        rintro _ ⟨r, hr, rfl⟩
        exact (congrArg (· ∈ M.momentIdeal n) (M.act_moment s r)).mpr
          (Ideal.subset_span ⟨_, hn s hs r hr, rfl⟩)) :
          M.momentIdeal n ≤ (M.momentIdeal n).comap (M.act s)) hy
    refine ⟨k, ?_⟩
    rw [← map_pow, show x ^ k = ⟨E a, hE₁ a⟩ + ⟨E (1 * b), hE₁ _⟩ from Subtype.ext
      ((hEfix _ (pow_mem x.2 k)).symm.trans ((congrArg E hab.symm).trans (by simp))), map_add,
      (hπ.eq_zero_iff ⟨E a, hE₁ a⟩).2 (Ideal.le_radical
        (hE₃ ((M.momentIdeal n).restrictScalars ℂ) hst a ha)), zero_add]
    exact hEb b hb 1

/-- Reduction in stages. -/
theorem IsReduction.trans {t : Set S} {n : Set R} {N : MomentAlgebra ad'} {f : S' → S}
    {g : R' → R} (h : M.IsReduction t n N f g) {t' : Set S'} {n' : Set R'}
    {P : MomentAlgebra ad''} {f' : S'' → S'} {g' : R'' → R'} (h' : N.IsReduction t' n' P f' g')
    (ht : M.HasAverage t) (ht' : M.HasAverage (f '' t')) (hn : ∀ s ∈ t, ∀ r ∈ n, ad s r ∈ n)
    (hcomm : ∀ s ∈ t', ∀ s', Commute (f s) (f (f' s')))
    (hmom : ∀ s ∈ t', ∀ r, ad (f s) (g (g' r)) = g (g' r)) :
    M.IsReduction (t ∪ f '' t') (n ∪ g '' n') P (f ∘ f') (g ∘ g') := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨ρ, hρ⟩ := h'
  have hle : M.fixed (t ∪ f '' t') ≤ M.fixed t := fun x hx ↦
    mem_fixed.2 fun s hs ↦ mem_fixed.1 hx s (.inl hs)
  let ι := Subalgebra.inclusion hle
  have hfix : ∀ x, π (ι x) ∈ N.fixed t' := fun x ↦ mem_fixed.2 fun s hs ↦ by
    obtain ⟨r, hr, hr'⟩ := hπ.act s (ι x)
    rw [← hr']
    exact congrArg π (Subtype.ext (hr.trans (mem_fixed.1 x.2 _ (.inr ⟨s, hs, rfl⟩))))
  let σ : M.fixed (t ∪ f '' t') →ₐ[ℂ] P.carrier := ρ.comp ((π.comp ι).codRestrict _ hfix)
  have key : ∀ (x : M.fixed t) (y : N.fixed t') (p : P.carrier), π x = y → ρ y = p →
      (∀ s ∈ t', M.act (f s) x = x) →
        ∃ r : M.fixed (t ∪ f '' t'), (r : M.carrier) = x ∧ σ r = p := fun x y p hx hp h ↦
    ⟨⟨x, mem_fixed.2 fun s hs ↦ hs.elim (mem_fixed.1 x.2 s) fun ⟨s', hs', e⟩ ↦ e ▸ h s' hs'⟩, rfl,
      (congrArg ρ (Subtype.ext hx)).trans hp⟩
  refine ⟨σ, fun p ↦ ?_, fun x ↦ (hρ.eq_zero_iff ⟨π (ι x), hfix x⟩).trans
    (IsReductionMap.mem_radical_iff hπ ht hn n' (ι x)), fun x y ↦ ?_, fun s x ↦ ?_, fun c x ↦ ?_,
      fun r ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hρ.surjective p
    obtain ⟨x, hx⟩ := hπ.surjective (z : N.carrier)
    obtain ⟨F, hF₁, -, hF₃, hF₄⟩ := ht'
    have hst : ∀ s ∈ f '' t', ∀ y ∈ M.fixed t, M.act s y ∈ M.fixed t := by
      rintro _ ⟨s, -, rfl⟩ y hy
      obtain ⟨r, hr, -⟩ := hπ.act s ⟨y, hy⟩
      exact hr ▸ r.2
    have hFx : F x ∈ M.fixed t := hF₃ (Subalgebra.toSubmodule (M.fixed t)) hst x x.2
    have hd : F x - x ∈ (M.momentIdeal n).radical :=
      (hF₄ (Subalgebra.toSubmodule (M.fixed t) ⊓ (M.momentIdeal n).radical.restrictScalars ℂ)
        (by
          rintro _ ⟨s, hs, rfl⟩ y hy
          refine ⟨hst _ ⟨s, hs, rfl⟩ y hy.1, ?_⟩
          obtain ⟨r, hr, hr'⟩ := hπ.act s ⟨y, hy.1⟩
          rw [(hπ.eq_zero_iff ⟨y, hy.1⟩).2 hy.2, map_zero, hπ.eq_zero_iff] at hr'
          exact hr ▸ hr') x (by
          rintro _ ⟨s, hs, rfl⟩
          obtain ⟨r, hr, hr'⟩ := hπ.act s x
          rw [hx, mem_fixed.1 z.2 s hs, ← hx, ← sub_eq_zero, ← map_sub, hπ.eq_zero_iff] at hr'
          exact hr ▸ ⟨sub_mem r.2 x.2, hr'⟩)).2
    obtain ⟨w, -, hw⟩ := key ⟨F x, hFx⟩ z _ (by
      rw [← hx, ← sub_eq_zero, ← map_sub]
      exact (hπ.eq_zero_iff _).2 hd) rfl fun s hs ↦ mem_fixed.1 (hF₁ x) _ ⟨s, hs, rfl⟩
    exact ⟨w, hw⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket (ι x) (ι y)
    obtain ⟨q, hq, hq'⟩ := hρ.bracket ⟨_, hfix x⟩ ⟨_, hfix y⟩
    obtain ⟨w, hw, hw'⟩ := key r q _ (hr'.trans hq.symm) hq' fun s hs ↦ by
      rw [hr, M.act_bracket]
      exact congrArg₂ (fun a b ↦ M.poisson.bracket a b) (mem_fixed.1 x.2 _ (.inr ⟨s, hs, rfl⟩))
        (mem_fixed.1 y.2 _ (.inr ⟨s, hs, rfl⟩))
    exact ⟨w, hw.trans hr, hw'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.act (f' s) (ι x)
    obtain ⟨q, hq, hq'⟩ := hρ.act s ⟨_, hfix x⟩
    obtain ⟨w, hw, hw'⟩ := key r q _ (hr'.trans hq.symm) hq' fun s' hs' ↦ by
      rw [hr, ← AlgHom.mul_apply, ← map_mul, (hcomm s' hs' s).eq, map_mul, AlgHom.mul_apply]
      exact congrArg _ (mem_fixed.1 x.2 _ (.inr ⟨s', hs', rfl⟩))
    exact ⟨w, hw.trans hr, hw'⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.scale c (ι x)
    obtain ⟨q, hq, hq'⟩ := hρ.scale c ⟨_, hfix x⟩
    obtain ⟨w, hw, hw'⟩ := key r q _ (hr'.trans hq.symm) hq' fun s' hs' ↦ by
      rw [hr, M.act_scale]
      exact congrArg _ (mem_fixed.1 x.2 _ (.inr ⟨s', hs', rfl⟩))
    exact ⟨w, hw.trans hr, hw'⟩
  · obtain ⟨x, hx, hx'⟩ := hπ.moment (g' r)
    obtain ⟨q, hq, hq'⟩ := hρ.moment r
    obtain ⟨w, hw, hw'⟩ := key x q _ (hx'.trans hq.symm) hq' fun s hs ↦ by
      rw [hx, M.act_moment, hmom s hs]
    exact ⟨w, hw.trans hx, hw'⟩

end FurtherTheorems.MooreTachikawa.MomentAlgebra
