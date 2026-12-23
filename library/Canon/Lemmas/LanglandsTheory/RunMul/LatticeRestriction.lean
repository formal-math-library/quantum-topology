import Canon.Lemmas.LanglandsSpectral.HK.Lattice.Stages

/-!
# Restricting lattices to a smaller disc

A semilinear map of modules with volume forms that respects volumes reflects multiples by ideals
and is surjective modulo an ideal whenever the map of rings is.  Two lattices in one module off a
divisor `I` whose restrictions to a smaller disc are a pair determined by its first member then
agree: the partner of an element is found modulo high powers and corrected by clearing poles.

## Main results

* `LanglandsTheory.RunMul.mem_comap_smul_top_of_map_mem`
* `LanglandsTheory.RunMul.exists_map_sub_mem_smul_top`
* `LanglandsTheory.RunMul.exists_eq_of_restrict_mem`, `LanglandsTheory.RunMul.exists_eq_of_restrict_mem_snd`
-/

noncomputable section

universe u

open LanglandsSpectral

namespace LanglandsTheory.RunMul

variable {S K N M : Type u} [CommRing S] [CommRing K] [Algebra S K] [AddCommGroup N] [Module S N]
  [AddCommGroup M] [Module K M] {n : ℕ} {ω : N [⋀^Fin n]→ₗ[S] S} {ωK : M [⋀^Fin n]→ₗ[K] K}
  {r : N →ₛₗ[algebraMap S K] M} (hr : IsLatticeMap ω ωK r)
include hr

/-- A lattice map reflects multiples by an ideal. -/
theorem mem_comap_smul_top_of_map_mem {𝔞 : Ideal K} {u : N}
    (hu : r u ∈ 𝔞 • (⊤ : Submodule K M)) :
    u ∈ 𝔞.comap (algebraMap S K) • (⊤ : Submodule S N) := by
  classical
  have hv : ∀ v, (ω v * ω v) • u ∈ 𝔞.comap (algebraMap S K) • (⊤ : Submodule S N) := fun v => by
    rw [hr.isVolumeForm.sq_smul_eq_sum]
    refine sum_mem fun l _ =>
      Submodule.smul_mem_smul (Ideal.mul_mem_left _ _ ?_) Submodule.mem_top
    have key : ∀ y ∈ 𝔞 • (⊤ : Submodule K M), ωK (Function.update (r ∘ v) l y) ∈ 𝔞 := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun t ht z _ => ?_) fun y z hy hz => ?_
      · rw [ωK.map_update_smul, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ ht
      · rw [ωK.map_update_add]
        exact add_mem hy hz
    rw [Ideal.mem_comap, ← hr.volume_eq]
    have e : (fun i => r (Function.update v l u i)) = Function.update (r ∘ v) l (r u) :=
      Function.comp_update r v l u
    rw [e]
    exact key _ hu
  let 𝔠 : Ideal S := (𝔞.comap (algebraMap S K) • (⊤ : Submodule S N)).comap
    (LinearMap.toSpanSingleton S N u)
  have hrad : volumeIdeal ω ⊤ ≤ 𝔠.radical := Ideal.span_le.2 fun _ ⟨v, _, e⟩ =>
    ⟨2, by
      show (_ ^ 2 : S) • u ∈ 𝔞.comap (algebraMap S K) • (⊤ : Submodule S N)
      rw [pow_two, ← e]
      exact hv v⟩
  have htop : 𝔠 = ⊤ := Ideal.radical_eq_top.1 (top_le_iff.1
    (hr.isVolumeForm.volumeIdeal_top.ge.trans hrad))
  have h : (1 : S) • u ∈ 𝔞.comap (algebraMap S K) • (⊤ : Submodule S N) :=
    htop.ge (Submodule.mem_top (x := (1 : S)))
  rwa [one_smul] at h

/-- A lattice map is surjective modulo an ideal when the map of rings is. -/
theorem exists_map_sub_mem_smul_top {𝔞 : Ideal K}
    (h : ∀ c : K, ∃ s, algebraMap S K s - c ∈ 𝔞) (z : M) :
    ∃ u, r u - z ∈ 𝔞 • (⊤ : Submodule K M) := by
  induction (hr.span_range_eq_top.ge (Submodule.mem_top (x := z))) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact ⟨v, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, add_sub_add_comm]; exact add_mem hu hv⟩
  | smul c x _ hx =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨s, hs⟩ := h c
    refine ⟨s • u, ?_⟩
    have e : r (s • u) - c • x =
        (algebraMap S K s - c) • r u + c • (r u - x) := by
      rw [r.map_smulₛₗ, sub_smul, smul_sub]
      abel
    rw [e]
    exact add_mem (Submodule.smul_mem_smul hs Submodule.mem_top) (Submodule.smul_mem _ c hu)

end LanglandsTheory.RunMul

namespace LanglandsTheory.RunMul

variable {S K A P₀ P₁ M N₀ N₁ : Type u} [CommRing S] [CommRing K] [CommRing A] {σ : S →+* K}
  {τ : S →+* A} [AddCommGroup P₀] [Module S P₀] [AddCommGroup P₁] [Module S P₁] [AddCommGroup M]
  [Module K M] [AddCommGroup N₀] [Module A N₀] [AddCommGroup N₁] [Module A N₁]
  {r₀ : P₀ →ₛₗ[σ] M} {r₁ : P₁ →ₛₗ[σ] M} {π₀ : P₀ →ₛₗ[τ] N₀} {π₁ : P₁ →ₛₗ[τ] N₁} {I : Ideal S}

/-- An element off the divisor is a multiple of a lattice element after multiplying by a power of
the ideal. -/
theorem exists_pow_smul_mem_range_of_span
    (hpole : ∀ c : K, ∃ E, ∀ t ∈ I ^ E, σ t * c ∈ σ.range)
    (hspan : Submodule.span K (Set.range r₁) = ⊤) (x : M) :
    ∃ e, ∀ t ∈ I ^ e, ∃ v, r₁ v = σ t • x := by
  induction (hspan.ge (Submodule.mem_top (x := x))) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact ⟨0, fun t _ => ⟨t • v, r₁.map_smulₛₗ t v⟩⟩
  | zero => exact ⟨0, fun t _ => ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', he'⟩ := hy
    refine ⟨max e e', fun t ht => ?_⟩
    obtain ⟨v, hv⟩ := he t (Ideal.pow_le_pow_right (le_max_left _ _) ht)
    obtain ⟨v', hv'⟩ := he' t (Ideal.pow_le_pow_right (le_max_right _ _) ht)
    exact ⟨v + v', by rw [map_add, hv, hv', smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', he'⟩ := hpole c
    refine ⟨e + e', fun t ht => ?_⟩
    rw [pow_add] at ht
    refine Submodule.mul_induction_on ht (fun a ha b hb => ?_) fun a b ha hb => ?_
    · obtain ⟨v, hv⟩ := he a ha
      obtain ⟨d, hd⟩ := he' b hb
      exact ⟨d • v, by rw [r₁.map_smulₛₗ, hv, hd, smul_smul, smul_smul, map_mul]; ring_nf⟩
    · obtain ⟨v, hv⟩ := ha
      obtain ⟨v', hv'⟩ := hb
      exact ⟨v + v', by rw [map_add, map_add, hv, hv', add_smul]⟩

/-- **Agreement off a divisor is checked on the disc around it.**  If the restriction of `u` is
the first member of a pair of a correspondence determined by first members, into which agreeing
elements restrict, then `u` has a partner off the divisor. -/
theorem exists_eq_of_restrict_mem (hI : I.map σ = ⊤)
    (hpole : ∀ c : K, ∃ E, ∀ t ∈ I ^ E, σ t * c ∈ σ.range)
    (hspan : Submodule.span K (Set.range r₁) = ⊤) (J : Ideal A)
    (hsurj : ∀ (E : ℕ) (z : N₁), ∃ y, π₁ y - z ∈ J ^ E • (⊤ : Submodule A N₁))
    (hker : ∀ (E : ℕ) (w : P₁),
      π₁ w ∈ J ^ E • (⊤ : Submodule A N₁) → w ∈ I ^ E • (⊤ : Submodule S P₁))
    (Γ : Submodule A (N₀ × N₁)) (hΓ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hres : ∀ a b, r₀ a = r₁ b → (π₀ a, π₁ b) ∈ Γ) {u : P₀} {q : N₀ × N₁} (hq : q ∈ Γ)
    (hqu : q.1 = π₀ u) : ∃ v, r₀ u = r₁ v := by
  classical
  obtain ⟨e, he⟩ := exists_pow_smul_mem_range_of_span hpole hspan (r₀ u)
  have hone : (1 : K) ∈ Ideal.span (Set.range fun t : ↥(I ^ e) => σ t) := by
    have h : (1 : K) ∈ (I ^ e).map σ := by
      rw [Ideal.map_pow, hI, Ideal.top_pow]
      exact Submodule.mem_top
    rwa [Ideal.map, Set.image_eq_range] at h
  obtain ⟨κ, hκ⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hone
  choose E hE using fun t : ↥(I ^ e) => hpole (κ t)
  obtain ⟨y, hy⟩ := hsurj (κ.support.sup E) q.2
  choose v hv using fun t : ↥(I ^ e) => he t t.2
  have hvπ : ∀ t : ↥(I ^ e), π₁ (v t) = τ t • q.2 := fun t => by
    have h₁ : (π₀ ((t : S) • u), π₁ (v t)) ∈ Γ := hres _ _ (by rw [r₀.map_smulₛₗ, hv])
    exact congrArg Prod.snd (sub_eq_zero.1 (hΓ _ (sub_mem h₁ (Γ.smul_mem (τ t) hq))
      (by simp [π₀.map_smulₛₗ, hqu])))
  have hw : ∀ t ∈ κ.support, ∃ z, r₁ z = κ t • r₁ (v t - (t : S) • y) := fun t ht => by
    have hmem : v t - (t : S) • y ∈ I ^ κ.support.sup E • (⊤ : Submodule S P₁) := by
      refine hker _ _ ?_
      rw [map_sub, π₁.map_smulₛₗ, hvπ, ← smul_sub, ← neg_sub (π₁ y), smul_neg]
      exact neg_mem (Submodule.smul_mem _ _ hy)
    refine Submodule.smul_induction_on hmem (fun s hs z _ => ?_) fun a b ⟨za, ha⟩ ⟨zb, hb⟩ => ?_
    · obtain ⟨d, hd⟩ := hE t s (Ideal.pow_le_pow_right (Finset.le_sup ht) hs)
      exact ⟨d • z, by rw [r₁.map_smulₛₗ, r₁.map_smulₛₗ, hd, smul_smul, mul_comm]⟩
    · exact ⟨za + zb, by rw [map_add, map_add, ha, hb, smul_add]⟩
  choose z hz using hw
  refine ⟨y + ∑ t ∈ κ.support.attach, z t t.2, ?_⟩
  rw [map_add, map_sum]
  simp only [hz]
  rw [κ.support.sum_attach fun t => κ t • r₁ (v t - (t : S) • y)]
  have h1 : ∑ t ∈ κ.support, κ t * σ t = 1 := hκ
  calc r₀ u = ∑ t ∈ κ.support, (κ t * σ t) • r₀ u := by
        rw [← Finset.sum_smul, h1, one_smul]
    _ = ∑ t ∈ κ.support, (κ t * σ t) • r₁ y +
          ∑ t ∈ κ.support, κ t • r₁ (v t - (t : S) • y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_sub, r₁.map_smulₛₗ, hv, smul_sub, smul_smul, smul_smul, add_sub_cancel]
    _ = r₁ y + ∑ t ∈ κ.support, κ t • r₁ (v t - (t : S) • y) := by
        rw [← Finset.sum_smul, h1, one_smul]

/-- The same for pairs in the other order, determined by their second members. -/
theorem exists_eq_of_restrict_mem_snd (hI : I.map σ = ⊤)
    (hpole : ∀ c : K, ∃ E, ∀ t ∈ I ^ E, σ t * c ∈ σ.range)
    (hspan : Submodule.span K (Set.range r₁) = ⊤) (J : Ideal A)
    (hsurj : ∀ (E : ℕ) (z : N₁), ∃ y, π₁ y - z ∈ J ^ E • (⊤ : Submodule A N₁))
    (hker : ∀ (E : ℕ) (w : P₁),
      π₁ w ∈ J ^ E • (⊤ : Submodule A N₁) → w ∈ I ^ E • (⊤ : Submodule S P₁))
    (Γ : Submodule A (N₁ × N₀)) (hΓ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hres : ∀ b a, r₁ b = r₀ a → (π₁ b, π₀ a) ∈ Γ) {u : P₀} {q : N₁ × N₀} (hq : q ∈ Γ)
    (hqu : q.2 = π₀ u) : ∃ v, r₁ v = r₀ u :=
  (exists_eq_of_restrict_mem hI hpole hspan J hsurj hker
    (Γ.comap (LinearEquiv.prodComm A N₀ N₁).toLinearMap)
    (fun p hp hp₁ => Prod.ext hp₁ (congrArg Prod.fst (hΓ (p.2, p.1) hp hp₁)))
    (fun a b hab => hres b a hab.symm) (q := (q.2, q.1)) hq hqu).imp fun _ hv => hv.symm

end LanglandsTheory.RunMul

end
