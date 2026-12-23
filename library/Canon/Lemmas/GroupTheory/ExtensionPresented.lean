import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Extensions of finitely presented groups

An extension of a finitely presented group by a finitely presented group is finitely presented
(P. Hall).

## Main results

* `Group.IsFinitelyPresented.of_ker_of_surjective`
-/

open Monoid

variable {G Q : Type*} [Group G] [Group Q]

/-- A group is finitely presented if a homomorphism out of it onto a finitely presented group
has finitely presented kernel. -/
theorem Group.IsFinitelyPresented.of_ker_of_surjective (f : G →* Q)
    (hf : Function.Surjective f) [Group.IsFinitelyPresented f.ker]
    [Group.IsFinitelyPresented Q] : Group.IsFinitelyPresented G := by
  obtain ⟨m, ψ, hψ, S, hS, hSψ⟩ := Group.IsFinitelyPresented.out (G := Q)
  obtain ⟨n, ρ, hρ, -⟩ := Group.IsFinitelyPresented.out (G := f.ker)
  choose σ hσ using fun i => hf (ψ (FreeGroup.of i))
  let π : Coprod f.ker (FreeGroup (Fin m)) →* G := Coprod.lift f.ker.subtype (FreeGroup.lift σ)
  have hπf : ∀ w, f (π (Coprod.inr w)) = ψ w := by
    intro w
    have : (f.comp (FreeGroup.lift σ)) = ψ := FreeGroup.ext_hom _ _ fun i => by simp [hσ]
    rw [← this]
    simp [π]
  have hπk : ∀ k : f.ker, π (Coprod.inl k) = k := fun k => by simp [π]
  have hπ : Function.Surjective π := by
    intro g
    obtain ⟨w, hw⟩ := hψ (f g)
    refine ⟨Coprod.inl ⟨g * (π (Coprod.inr w))⁻¹, by simp [hπf, hw]⟩ * Coprod.inr w, ?_⟩
    simp [π]
  refine Group.IsFinitelyPresented.of_surjective π hπ ?_
  -- a letter, the element of the free product and its image
  let t : Fin m × Bool → Coprod f.ker (FreeGroup (Fin m)) := fun q =>
    Coprod.inr (if q.2 then FreeGroup.of q.1 else (FreeGroup.of q.1)⁻¹)
  let relC : (Fin m × Bool) × Fin n → Coprod f.ker (FreeGroup (Fin m)) := fun q =>
    t q.1 * Coprod.inl (ρ (FreeGroup.of q.2)) * (t q.1)⁻¹ *
      (Coprod.inl ⟨π (t q.1) * ρ (FreeGroup.of q.2) * (π (t q.1))⁻¹,
        f.normal_ker.conj_mem _ (ρ (FreeGroup.of q.2)).2 _⟩)⁻¹
  have hSker : ∀ s : S, π (Coprod.inr s) ∈ f.ker := fun s => by
    rw [MonoidHom.mem_ker, hπf, ← MonoidHom.mem_ker, ← hSψ]
    exact Subgroup.subset_normalClosure s.2
  let relS : S → Coprod f.ker (FreeGroup (Fin m)) := fun s =>
    Coprod.inr (s : FreeGroup (Fin m)) * (Coprod.inl ⟨_, hSker s⟩)⁻¹
  have : Finite S := hS
  refine ⟨Set.range relC ∪ Set.range relS, (Set.finite_range _).union (Set.finite_range _), ?_⟩
  set N := Subgroup.normalClosure (Set.range relC ∪ Set.range relS)
  have hN : N ≤ π.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨q, rfl⟩ | ⟨s, rfl⟩)
    · simp only [SetLike.mem_coe, MonoidHom.mem_ker, relC, map_mul, map_inv, hπk,
        mul_inv_cancel]
    · simp only [SetLike.mem_coe, MonoidHom.mem_ker, relS, map_mul, map_inv, hπk, mul_inv_cancel]
  refine le_antisymm hN fun z hz => ?_
  let μ := QuotientGroup.mk' N
  let A := (μ.comp Coprod.inl).range
  -- the image of the kernel is normal modulo the relators
  have hnorm : ∀ y, μ y ∈ Subgroup.normalizer (A : Set _) := by
    have hgen : ∀ q, ∀ a ∈ A, μ (t q) * a * (μ (t q))⁻¹ ∈ A := by
      rintro q _ ⟨k, rfl⟩
      suffices (μ.comp Coprod.inl).range ≤
          A.comap (MulAut.conj (μ (t q))).toMonoidHom from this ⟨k, rfl⟩
      have htop : (⊤ : Subgroup f.ker) = Subgroup.closure (Set.range fun i => ρ (FreeGroup.of i)) := by
        rw [← MonoidHom.range_eq_top.2 hρ, MonoidHom.range_eq_map, ← FreeGroup.closure_range_of,
          MonoidHom.map_closure, ← Set.range_comp]
        rfl
      rw [MonoidHom.range_eq_map, htop, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨⟨π (t q) * ρ (FreeGroup.of i) * (π (t q))⁻¹,
        f.normal_ker.conj_mem _ (ρ (FreeGroup.of i)).2 _⟩, ?_⟩
      have h1 : μ (relC (q, i)) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inl ⟨_, rfl⟩))
      simp only [relC, map_mul, map_inv, mul_inv_eq_one] at h1
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h1.symm
    have hletter : ∀ i, μ (Coprod.inr (FreeGroup.of i)) ∈ Subgroup.normalizer (A : Set _) := by
      intro i
      rw [Subgroup.mem_normalizer_iff]
      refine fun a => ⟨fun ha => by simpa [t] using hgen (i, true) a ha, fun ha => ?_⟩
      simpa [t, mul_assoc] using hgen (i, false) _ ha
    intro y
    suffices μ.range ≤ Subgroup.normalizer (A : Set _) from this ⟨y, rfl⟩
    rw [MonoidHom.range_eq_map, ← Coprod.range_inl_sup_range_inr, Subgroup.map_sup, sup_le_iff,
      ← MonoidHom.range_comp, ← MonoidHom.range_comp]
    refine ⟨Subgroup.le_normalizer, ?_⟩
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hletter i
  have hAnormal : A.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
    intro a _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N a
    exact hnorm y
  -- every element comes from the kernel and the free group
  obtain ⟨_, ⟨k, rfl⟩, _, ⟨w, rfl⟩, hkw⟩ :
      ∃ a ∈ A, ∃ b ∈ (μ.comp Coprod.inr).range, a * b = μ z := by
    have : μ z ∈ A ⊔ (μ.comp Coprod.inr).range := by
      simp only [A, MonoidHom.range_comp, ← Subgroup.map_sup, Coprod.range_inl_sup_range_inr]
      exact ⟨z, Subgroup.mem_top _, rfl⟩
    exact Subgroup.mem_sup_of_normal_left.1 this
  have hw : μ (Coprod.inr w) ∈ A := by
    have hker : w ∈ ψ.ker := by
      have h1 : (Coprod.inl k * Coprod.inr w)⁻¹ * z ∈ N := QuotientGroup.eq.1 hkw
      have h2 := congrArg f (MonoidHom.mem_ker.1 (hN h1))
      have hk : f (π (Coprod.inl k)) = 1 := by rw [hπk]; exact k.2
      rw [map_mul π, MonoidHom.mem_ker.1 hz, mul_one, map_inv, map_mul, map_inv, map_mul, hk,
        one_mul, hπf, map_one, inv_eq_one] at h2
      exact h2
    have hle : Subgroup.normalClosure S ≤ A.comap (μ.comp Coprod.inr) := by
      refine Subgroup.normalClosure_le_normal fun s hs => ⟨⟨_, hSker ⟨s, hs⟩⟩, ?_⟩
      have h1 : μ (relS ⟨s, hs⟩) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inr ⟨_, rfl⟩))
      simp only [relS, map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1.symm
    exact hle (hSψ.symm ▸ hker)
  obtain ⟨k', hk'⟩ : μ z ∈ A := hkw ▸ A.mul_mem ⟨k, rfl⟩ hw
  have h1 : (Coprod.inl k')⁻¹ * z ∈ N := QuotientGroup.eq.1 hk'
  have h2 := MonoidHom.mem_ker.1 (hN h1)
  rw [map_mul, MonoidHom.mem_ker.1 hz, mul_one, map_inv, inv_eq_one, hπk,
    OneMemClass.coe_eq_one] at h2
  simpa [h2] using h1
