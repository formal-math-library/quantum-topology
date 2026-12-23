/-
The action of the elements `T_w (E_i)` on integrable modules.
-/
import Canon.Lemmas.FurtherTheory.SymmetricPair.Letters
import Canon.Lemmas.FurtherTheory.SymmetricPair.Operators

/-!
# The action of `T_w (E_i)` on integrable modules

## Main results

* `FurtherTheory.SymmetricPair.eq_zero_of_mem_posSub`: the integrable modules detect the elements of
  the positive part of a quantum group, for every Cartan datum.
* `FurtherTheory.SymmetricPair.braidImageE_smul_eq`: on an integrable module the action of
  `T_w (E_i)` depends only on the product of the reduced word `w`, when the letters of `w` span a
  diagram of finite type and `i` is not one of them.
-/

namespace FurtherTheory.SymmetricPair

open QuantumGroup Finsupp

section Detect

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- An element of `U⁺` that acts by zero on every integrable module is zero. -/
theorem eq_zero_of_mem_posSub {z : Uq k q (RootDatum.rootLattice C)}
    (hz : z ∈ Uq.posSub q (RootDatum.rootLattice C))
    (h : ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V]
      [Module (Uq k q (RootDatum.rootLattice C)) V]
      [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V],
      ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) V (C.weight x) = ⊤ →
      (∀ i (v : V), ∃ n : ℕ, Uq.E k q (RootDatum.rootLattice C) i ^ n • v = 0) →
      (∀ i (v : V), ∃ n : ℕ, Uq.F k q (RootDatum.rootLattice C) i ^ n • v = 0) →
        ∀ v : V, z • v = 0) : z = 0 := by
  obtain ⟨y, rfl⟩ := hz
  rw [Words.eval_E_eq_zero_iff]
  set n : I → ℕ := fun i => ∑ w ∈ y.support, w.count i with hn
  set x : I → ℤ := fun i => (n i : ℤ) with hx
  set N := vermaPowSub (k := k) C q n
  set v := N.mkQ (vermaVac q (RootDatum.rootLattice C) (C.weight x)) with hvdef
  have hv : v ∈ weightSpace q (RootDatum.rootLattice C) _ (C.weight x) :=
    map_mem_weightSpace N.mkQ (K_smul_vermaVac q (RootDatum.rootLattice C) (C.weight x))
  have hE : ∀ i, Uq.E k q (RootDatum.rootLattice C) i • v = 0 := fun i => by
    rw [hvdef, ← map_smul, E_smul_vermaVac, map_zero]
  have hspan : Submodule.span (Uq k q (RootDatum.rootLattice C)) {v} = ⊤ := by
    rw [hvdef, ← Set.image_singleton, ← Submodule.map_span, span_vermaVac, Submodule.map_top,
      LinearMap.range_eq_top.mpr N.mkQ_surjective]
  have hFn := fun i => Uq.nilF_eq_top_of_span hv hE hspan (i := i) ⟨n i + 1, by
    rw [hvdef, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hEn := fun i => Uq.nilE_eq_top_of_span hv hE hspan i
  let ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k
      (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⧸ N) :=
    (Algebra.lsmul k k _).comp (Uq.chevalleyHom k q (RootDatum.rootLattice C))
  have hρ : ∀ (a : Uq k q (RootDatum.rootLattice C)) m, a • RepModule.of ρ m =
      RepModule.of ρ (Uq.chevalleyHom k q (RootDatum.rootLattice C) a • m) := fun _ _ => rfl
  have h1 := h (RepModule ρ) ?_ (fun i m => ?_) (fun i m => ?_) (RepModule.of ρ v)
  · rw [hρ, Words.map_eval] at h1
    simp only [Uq.chevalleyHom_E] at h1
    rw [map_eq_zero_iff _ (RepModule.of ρ).injective, hvdef, ← map_smul] at h1
    have h2 := (Submodule.Quotient.mk_eq_zero _).mp h1
    rw [Words.eq_sum_comp y]
    refine Submodule.sum_mem _ fun ν hν => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hν
    refine Words.comp_mem_serreSub_of_evalVec_mem n h2 fun i => ?_
    rw [Multiset.coe_count]
    exact Finset.single_le_sum (f := fun w : List I => w.count i) (fun _ _ => Nat.zero_le _) hw
  · refine eq_top_iff.2 fun m _ => ?_
    suffices hle : (⊤ : Submodule k (VermaModuleB q (RootDatum.rootLattice C) (C.weight x) ⧸ N)) ≤
        (⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x)).comap
          (RepModule.of ρ).toLinearMap from hle (x := (RepModule.of ρ).symm m) trivial
    rw [← Uq.iSup_weightSpace_of_span_multiset hv hE hspan]
    refine iSup₂_le fun wt ⟨ν, hν⟩ m hm => ?_
    refine Submodule.mem_iSup_of_mem (-(x - C.toWeight fun i => (ν.count i : ℤ))) fun μ => ?_
    have hneg : ∀ z : I → ℤ, C.weight (-z) μ = C.weight z (-μ) := fun z => by
      rw [map_neg]
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, hf, hg, map_add, neg_add]
      | single l c => simp [CartanDatum.weight]
    refine (hρ _ m).trans ?_
    rw [Uq.chevalleyHom_K, hm, map_smul, hneg, hν]
    rfl
  · obtain ⟨N, hN⟩ := Uq.mem_nilF.1 (hFn i ▸ Submodule.mem_top : (RepModule.of ρ).symm m ∈ _)
    exact ⟨N, by rw [← (RepModule.of ρ).apply_symm_apply m, hρ, map_pow, Uq.chevalleyHom_E, hN,
      map_zero]⟩
  · obtain ⟨N, hN⟩ := Uq.mem_nilE.1 (hEn i ▸ Submodule.mem_top : (RepModule.of ρ).symm m ∈ _)
    exact ⟨N, by rw [← (RepModule.of ρ).apply_symm_apply m, hρ, map_pow, Uq.chevalleyHom_F, hN,
      map_zero]⟩

end Detect

section Integrable

variable {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J] {C : CartanDatum I}
  {ι : J → I} (hι : Function.Injective ι) {k : Type*} [Field k]
  {q : kˣ} {σ : RatFunc ℚ →+* k} {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]

/-- On an integrable module `T_u (E_i)` depends only on the product of the reduced word `u` in
letters of finite type, for an index `i` that is not one of these letters. -/
theorem braidImageE_smul_eq (hσ : σ RatFunc.X = q) (hC : (C.comap ι hι).IsFiniteType)
    (hV : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) V (C.weight x) = ⊤)
    (hE : ∀ i (v : V), ∃ n : ℕ, Uq.E k q (RootDatum.rootLattice C) i ^ n • v = 0)
    (hF : ∀ i (v : V), ∃ n : ℕ, Uq.F k q (RootDatum.rootLattice C) i ^ n • v = 0)
    {u v : List J} (hu : (C.comap ι hι).IsReducedWord u) (hv : (C.comap ι hι).IsReducedWord v)
    (h : (C.comap ι hι).wordProd u = (C.comap ι hι).wordProd v) {i : I} (hi : i ∉ Set.range ι)
    (m : V) :
    Uq.braidImageE k q C (u.map ι) i • m = Uq.braidImageE k q C (v.map ι) i • m := by
  have hq := Uq.pow_ne_one_of_map_X hσ
  have hij : ∀ j, i ≠ ι j := fun j h => hi ⟨j, h.symm⟩
  have hr : ∀ j, (((-C.cartan (ι j) i).toNat : ℕ) : ℤ) = -C.cartan (ι j) i := fun j =>
    Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos _ _ (hij j).symm))
  have hd : ∀ j, (C.comap ι hι).d j = C.d (ι j) := fun _ => rfl
  let A := Uq k q (RootDatum.rootLattice (C.comap ι hι))
  let _ : Module A V := Module.compHom V (restrictHom hι k q).toRingHom
  have hA : ∀ (a : A) (x : V), a • x = restrictHom hι k q a • x := fun _ _ => rfl
  have _ : IsScalarTower k A V := ⟨fun c a x => by rw [hA, map_smul, smul_assoc, hA]⟩
  have hY := eq_of_wordProd_eq (C := C.comap ι hι) (M := V) hσ hC ?_ (fun j x => ?_)
    (fun j x => ?_) (r := fun j => (-C.cartan (ι j) i).toNat)
    (Y := fun w => Algebra.lsmul k k V (Uq.braidImageE k q C (w.map ι) i))
    (fun j x => ?_) (fun j x => ?_) (fun j x => ?_) (fun w j x => ?_) hu hv h
  · exact LinearMap.congr_fun hY m
  · refine eq_top_iff.2 (hV ▸ iSup_le fun x => ?_)
    refine le_iSup_of_le (fun j => x (ι j)) fun v hv μ => ?_
    have h1 : C.weight x (mapDomain ι μ) = (C.comap ι hι).weight (fun j => x (ι j)) μ := by
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [mapDomain_add, map_add, hf, hg]
      | single l n => simp [CartanDatum.weight, CartanDatum.comap, mapDomain_single]
    rw [hA, restrictHom_K, hv, h1]
  · obtain ⟨n, hn⟩ := hE (ι j) x
    exact ⟨n, by rw [hA, map_pow, restrictHom_E, hn]⟩
  · obtain ⟨n, hn⟩ := hF (ι j) x
    exact ⟨n, by rw [hA, map_pow, restrictHom_F, hn]⟩
  · simp only [List.map_nil, braidImageE_nil, Algebra.lsmul_coe, hA, restrictHom_F]
    rw [← mul_smul, ← mul_smul, Uq.E_mul_F_comm (hij j)]
  · simp only [List.map_nil, braidImageE_nil, Algebra.lsmul_coe, hA, restrictHom_K,
      mapDomain_single, hd, hr, neg_neg]
    rw [← mul_smul, ← mul_smul, Uq.K_single_mul_E, ← smul_assoc, one_mul,
      Units.val_zpow_eq_zpow_val]
  · simp only [List.map_nil, braidImageE_nil, Algebra.lsmul_coe, hA, map_dividedPower,
      restrictHom_E, hd]
    have h1 := congrArg (· • x) (sum_dividedPower_mul_dividedPower_eq_zero
      (Uq.pow_ne_one_of_not_root (C := C) hq (ι j))
      (Uq.qSerre_E (k := k) (q := q) (R := RootDatum.rootLattice C) (hij j).symm))
    have h2 : C.serreExp (ι j) i = (-C.cartan (ι j) i).toNat + 1 := by
      have := hr j
      rw [CartanDatum.serreExp]
      omega
    simpa only [h2, Finset.sum_smul, zero_smul, smul_assoc, mul_smul] using h1
  · simp only [List.map_append, List.map_singleton, Algebra.lsmul_coe, hA, map_dividedPower,
      restrictHom_braidImageE, hd]
    rw [braidImageE_append_singleton _ (hij j)]
    simp only [Finset.sum_smul, smul_assoc, mul_smul, Units.val_zpow_eq_zpow_val]

end Integrable

end FurtherTheory.SymmetricPair
