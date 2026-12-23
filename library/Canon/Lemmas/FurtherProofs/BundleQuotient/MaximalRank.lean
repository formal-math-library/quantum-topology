/-
Compatible maps of the largest rank.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameMaps

/-!
# Compatible maps of the largest rank

Two spaces with the same finite-dimensional space of sections over a smaller field are compared.
If there are as many compatible maps into the second as into the first, and all subspaces of the
first which are as large as possible are direct summands, then a compatible map of the largest rank
is bijective.  So the second space has at most as many compatible endomorphisms as the first.

## Main result

* `BundleQuotient.finrank_compatibleMaps_le`: the comparison of the endomorphisms.
-/

open Module

noncomputable section

namespace BundleQuotient

variable {k K X Y Y' : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [Module K Y] [IsScalarTower k K Y]
  [AddCommGroup Y'] [Module k Y'] [Module K Y'] [IsScalarTower k K Y']

/-- A map over the larger field which is injective on the span of a subspace has a left inverse
there. -/
private theorem exists_leftInverse {S : Submodule K Y} {Φ : Y →ₗ[K] Y'}
    (h : ∀ y ∈ S, Φ y = 0 → y = 0) : ∃ Ψ : Y' →ₗ[K] Y, ∀ y ∈ S, Ψ (Φ y) = y := by
  obtain ⟨g, hg⟩ := (Φ.domRestrict S).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun y hy => Subtype.ext (h y y.2 hy))
  exact ⟨S.subtype ∘ₗ g, fun y hy => congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)⟩

/-- The rank of a map on a subspace. -/
private theorem finrank_inf_ker_add [FiniteDimensional K Y] (U : Submodule K Y) (Φ : Y →ₗ[K] Y') :
    finrank K (U ⊓ LinearMap.ker Φ : Submodule K Y) + finrank K (U.map Φ) = finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict U)
  have h1 : U ⊓ LinearMap.ker Φ = (LinearMap.ker (Φ.domRestrict U)).map U.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  rw [h1, Submodule.finrank_map_subtype_eq, ← h, LinearMap.range_domRestrict, add_comm]

/-- **Compatible endomorphisms**: the second space has at most as many as the first. -/
theorem finrank_compatibleMaps_le [FiniteDimensional k X] [FiniteDimensional K Y]
    [FiniteDimensional K Y'] {φ : X →ₗ[k] Y} {φ' : X →ₗ[k] Y'} {e : ℕ}
    (hX : finrank K (Submodule.span K (Set.range φ)) * e ≤ finrank k X)
    (h₁ : ∀ S : Submodule k X, finrank k S ≤ finrank K (Submodule.span K (φ '' S)) * e)
    (h₁' : ∀ S : Submodule k X, finrank k S ≤ finrank K (Submodule.span K (φ' '' S)) * e)
    (h₂ : ∀ S : Submodule k X, finrank K (Submodule.span K (φ '' S)) * e ≤ finrank k S →
      ∃ p : Module.End k X, IsIdempotentElem p ∧ LinearMap.range p = S ∧
        ∃ P : Module.End K Y, ∀ u, P (φ u) = φ (p u))
    (h₃ : ∀ p : Module.End k X, IsIdempotentElem p →
      finrank k (compatibleMaps K φ φ p) ≤ finrank k (compatibleMaps K φ φ' p)) :
    finrank k (compatibleMaps K φ' φ' 1) ≤ finrank k (compatibleMaps K φ φ 1) := by
  rcases e.eq_zero_or_pos with rfl | he
  · have h := h₁ ⊤
    rw [mul_zero, finrank_top, Nat.le_zero, finrank_zero_iff] at h
    rw [finrank_zero_iff.2 inferInstance]
    exact Nat.zero_le _
  -- a compatible map of the largest rank
  obtain ⟨M, hM, hmax⟩ : ∃ M ∈ compatibleMaps K φ φ' 1, ∀ N ∈ compatibleMaps K φ φ' 1,
      finrank k (LinearMap.range N) ≤ finrank k (LinearMap.range M) := by
    let s : Set ℕ := {r | ∃ N ∈ compatibleMaps K φ φ' 1, finrank k (LinearMap.range N) = r}
    have hb : BddAbove s := ⟨finrank k X, by rintro _ ⟨N, -, rfl⟩; exact Submodule.finrank_le _⟩
    have hs : s.Nonempty := ⟨_, 0, zero_mem _, rfl⟩
    obtain ⟨M, hM, h⟩ := Nat.sSup_mem hs hb
    exact ⟨M, hM, fun N hN => h ▸ le_csSup hb ⟨N, hN, rfl⟩⟩
  obtain ⟨-, Φ, hΦ⟩ := hM
  set U := Submodule.span K (Set.range φ) with hU
  -- the kernel of `M` is as large as possible
  have hmap : U.map Φ = Submodule.span K (φ' '' LinearMap.range M) := by
    rw [hU, Submodule.map_span, ← Set.range_comp, LinearMap.coe_range, ← Set.range_comp]
    exact congrArg (fun f => Submodule.span K (Set.range f)) (funext hΦ)
  have hle : Submodule.span K (φ '' LinearMap.ker M) ≤ U ⊓ LinearMap.ker Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨Submodule.subset_span ⟨u, rfl⟩, (hΦ u).trans ?_⟩
    rw [LinearMap.mem_ker.1 hu, map_zero]
  have hd := finrank_inf_ker_add U Φ
  rw [hmap] at hd
  have hd1 := M.finrank_range_add_finrank_ker
  have hd2 := h₁ (LinearMap.ker M)
  have hd3 := h₁' (LinearMap.range M)
  have hd4 := Submodule.finrank_mono hle
  have hker : Submodule.span K (φ '' LinearMap.ker M) = U ⊓ LinearMap.ker Φ := by
    refine Submodule.eq_of_le_of_finrank_le hle (Nat.le_of_mul_le_mul_right ?_ he)
    rw [← hd, add_mul] at hX
    omega
  obtain ⟨p, hp, hpM, P, hP⟩ := h₂ (LinearMap.ker M) (by
    rw [hker]
    rw [← hd, add_mul] at hX
    omega)
  have hpp (u : X) : p (p u) = p u := LinearMap.congr_fun hp u
  have hMp (u : X) : M (p u) = 0 := LinearMap.mem_ker.1 (hpM ▸ LinearMap.mem_range_self p u)
  -- both maps are injective on a complement
  obtain ⟨Ψ, hΨ⟩ := exists_leftInverse (S := Submodule.span K (φ '' LinearMap.ker p)) (Φ := Φ) (by
    intro y hy hy0
    have h1 : Submodule.span K (φ '' LinearMap.ker p) ≤ LinearMap.ker P := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (hP u).trans ((congrArg φ hu).trans (map_zero φ))
    have h2 : Submodule.span K (φ '' LinearMap.ker M) ≤ LinearMap.eqLocus P LinearMap.id := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, rfl⟩ : u ∈ LinearMap.range p := hpM ▸ hu
      exact (hP _).trans (congrArg φ (hpp w))
    exact (h2 (hker ▸ ⟨Submodule.span_mono (Set.image_subset_range _ _) hy, hy0⟩)).symm.trans
      (h1 hy))
  obtain ⟨Q, hQ⟩ := exists_leftInverse (S := LinearMap.ker p) (Φ := M) (by
    intro u hu hu0
    obtain ⟨w, rfl⟩ : u ∈ LinearMap.range p := hpM ▸ hu0
    exact (hpp w).symm.trans hu)
  have hΨφ {u : X} (hu : p u = 0) : Ψ (φ' (M u)) = φ u := by
    rw [← hΦ, hΨ _ (Submodule.subset_span ⟨u, hu, rfl⟩)]
  -- the images of compatible maps that vanish on the complement
  have hrange {N : End k X} (hN : N ∈ compatibleMaps K φ φ' p) (u : X) :
      ∃ w, p w = 0 ∧ M w = N u := by
    have hNp (u : X) : N (p u) = N u := LinearMap.congr_fun hN.1 u
    have h1 (u : X) : (M + N) (u - p u) = M u := by
      rw [LinearMap.add_apply, map_sub, map_sub, hMp, hNp, sub_self, add_zero, sub_zero]
    have h2 : LinearMap.range M ≤ LinearMap.range (M + N) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨_, h1 u⟩
    have h3 := Submodule.eq_of_le_of_finrank_le h2
      (hmax _ (add_mem ⟨mul_one M, Φ, hΦ⟩ ⟨mul_one N, hN.2⟩))
    obtain ⟨w, hw⟩ : N u ∈ LinearMap.range M := by
      rw [← add_sub_cancel_left (M u) (N u)]
      exact sub_mem (h3 ▸ ⟨u, rfl⟩) ⟨u, rfl⟩
    exact ⟨w - p w, by rw [map_sub, hpp, sub_self], by rw [map_sub, hMp, sub_zero, hw]⟩
  -- the projection is zero
  have hp0 : p = 0 := by
    have h1 : ∀ N ∈ compatibleMaps K φ φ' p, LinearMap.mulLeft k Q N ∈ compatibleMaps K φ φ p := by
      rintro N hN
      obtain ⟨Φ', hΦ'⟩ := hN.2
      refine ⟨(mul_assoc Q N p).trans (congrArg (Q * ·) hN.1), Ψ ∘ₗ Φ', fun u => ?_⟩
      obtain ⟨w, hw, hwu⟩ := hrange hN u
      rw [LinearMap.comp_apply, hΦ', LinearMap.mulLeft_apply, Module.End.mul_apply, ← hwu, hQ w hw,
        hΨφ hw]
    have h2 : Function.Injective ((LinearMap.mulLeft k Q).restrict h1) := by
      refine (injective_iff_map_eq_zero _).2 fun N hN => Subtype.ext (LinearMap.ext fun u => ?_)
      obtain ⟨w, hw, hwu⟩ := hrange N.2 u
      have h3 : Q (N.1 u) = 0 := LinearMap.congr_fun (congrArg Subtype.val hN) u
      rw [← hwu, hQ w hw] at h3
      rw [← hwu, h3, map_zero]
      rfl
    obtain ⟨N, hN⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective h2).antisymm (h₃ p hp))).1 h2 ⟨p, hp, P, hP⟩
    refine LinearMap.ext fun u => ?_
    obtain ⟨w, hw, hwu⟩ := hrange N.2 u
    have h3 : Q (N.1 u) = p u := LinearMap.congr_fun (congrArg Subtype.val hN) u
    rw [← hwu, hQ w hw] at h3
    rw [← hpp, ← h3, hw]
    rfl
  subst hp0
  have hQM (u : X) : Q (M u) = u := hQ u rfl
  have hMQ : M * Q = 1 := mul_eq_one_comm.1 (LinearMap.ext hQM)
  have h1 : ∀ N ∈ compatibleMaps K φ' φ' 1,
      (LinearMap.mulLeft k Q ∘ₗ LinearMap.mulRight k M) N ∈ compatibleMaps K φ φ 1 := by
    rintro N ⟨-, Φ', hΦ'⟩
    refine ⟨mul_one _, Ψ ∘ₗ Φ' ∘ₗ Φ, fun u => ?_⟩
    have h2 : M (Q (N (M u))) = N (M u) := LinearMap.congr_fun hMQ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hΦ, hΦ', ← h2, hΨφ rfl]
    rfl
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k Q ∘ₗ LinearMap.mulRight k M).restrict h1)
    ((injective_iff_map_eq_zero _).2 fun N hN => Subtype.ext ?_)
  have h2 : Q * (N.1 * M) = 0 := congrArg Subtype.val hN
  calc N.1 = M * Q * N.1 * (M * Q) := by rw [hMQ, one_mul, mul_one]
    _ = M * (Q * (N.1 * M)) * Q := by simp only [mul_assoc]
    _ = 0 := by rw [h2, mul_zero, zero_mul]

end BundleQuotient
