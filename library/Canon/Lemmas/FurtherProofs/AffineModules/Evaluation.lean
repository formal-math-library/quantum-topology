/-
The loops without positive powers act on an integrable module freely up to its relations.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Borel
import Canon.Lemmas.FurtherProofs.AffineModules.Existence
import Canon.Lemmas.FurtherProofs.AffineModules.FusionForms
import Canon.Lemmas.FurtherProofs.AffineModules.Universal

/-!
# Loops without positive powers

The loops in `t⁻¹` whose constant term is in the lowering part of a simple Lie algebra `g` take
values at `t⁻¹ = α` in `g`.  An integrable module of highest weight `w` is generated over them by
its highest weight vector `v` with the relations `f o ^ (w o + 1) v = 0` only, so a vector of a
representation of `g` with these relations is the value at `v` of a map of modules.

## Main definitions

* `LieAlgebra.AffineDatum.evaluation`: these loops, with their values.

## Main results

* `LieAlgebra.AffineDatum.exists_free_isHighest`: a highest weight module free over them.
* `LieAlgebra.AffineDatum.IsIntegrable.exists_hom_evaluation`: the universal property.
-/

noncomputable section

open scoped TensorProduct
open CFT.Propagation Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] (D : AffineDatum ι g)

/-- The coefficient of `t ^ n` in an element of the affine algebra. -/
def coeffAt (n : ℤ) : D.Affine →ₗ[ℂ] g :=
  TensorProduct.lift ((LinearMap.lsmul ℂ g).comp (HahnSeries.coeff.linearMap (R := ℂ) n)) ∘ₗ
    loopCoord D.form_inv D.form_symm

variable {D}

theorem coeffAt_loop (n : ℤ) (f : LaurentSeries ℂ) (x : g) :
    D.coeffAt n (loop _ _ (f ⊗ₜ x)) = f.coeff n • x := by
  simp [coeffAt, (coord_loop _ _ _).2]

theorem coeffAt_mono (n m : ℤ) (x : g) : D.coeffAt n (D.mono m x) = if n = m then x else 0 := by
  rw [mono, coeffAt_loop, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- The Borel subalgebra has no loops with a pole. -/
theorem coeffAt_eq_zero {b : LieSubalgebra ℂ g} {z : D.Affine} (hz : z ∈ borelSpan b) {n : ℤ}
    (hn : n < 0) : D.coeffAt n z = 0 := by
  obtain ⟨v, hv, -, hz⟩ := exists_eq_of_mem_borelSpan hz
  rw [hz, map_add, map_add, map_smul]
  have h1 : D.coeffAt n v = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (D.coeffAt n))).2 ?_ hv
    rintro _ ⟨f, hf, x, rfl⟩
    exact (coeffAt_loop n f x).trans (by rw [hf n (by omega), zero_smul])
  have h2 : D.coeffAt n (constLoop (evalZero z)) = 0 := (coeffAt_mono n 0 _).trans (if_neg hn.ne)
  have h3 : D.coeffAt n (AffineLaurent.center D.form_inv D.form_symm) = 0 := by
    simp [coeffAt, (coord_center _ _).2]
  rw [h1, h2, h3]
  simp

/-- The Borel subalgebra and the lowering part meet in zero only. -/
theorem eq_zero_of_mem_lower [IsSimple ℂ g] [FiniteDimensional ℂ g] {x : g}
    (hx : x ∈ D.gen.lower) (hx' : x ∈ D.borel) : x = 0 := by
  refine D.form_nondegenerate.1 x fun y => ?_
  obtain ⟨h, hh, l, hl, u, hu, rfl⟩ := D.gen.exists_add_add y
  rw [map_add, D.gen.symm.form_eq_zero D.form_inv hx (Submodule.add_mem_sup hh hl), zero_add,
    D.form_symm.eq, D.gen.form_eq_zero D.form_inv hu hx']

/-- The loops without positive powers whose constant term is in the lowering part, with their values
at `t⁻¹ = α`. -/
def evaluation (D : AffineDatum ι g) (α : ℂ) : LieSubalgebra ℂ (D.Affine × g) where
  __ := Submodule.span ℂ {p | ∃ (m : ℕ) (x : g), (m = 0 → x ∈ D.gen.lower) ∧
    p = (D.mono (-m) x, α ^ m • x)}
  lie_mem' {p q} hp hq := by
    change p ∈ Submodule.span ℂ _ at hp
    change q ∈ Submodule.span ℂ _ at hq
    change ⁅p, q⁆ ∈ Submodule.span ℂ _
    induction hp, hq using Submodule.span_induction₂ with
    | mem_mem p q hp hq =>
      obtain ⟨m, x, hx, rfl⟩ := hp
      obtain ⟨n, y, hy, rfl⟩ := hq
      refine Submodule.subset_span ⟨m + n, ⁅x, y⁆, fun h => ?_, Prod.ext ?_ ?_⟩
      · exact LieSubalgebra.lie_mem _ (hx (by omega)) (hy (by omega))
      · change ⁅D.mono (-m) x, D.mono (-n) y⁆ = D.mono _ _
        rw [mono_lie_mono, show (if (-m : ℤ) + -n = 0 then ((-m : ℤ) : ℂ) else 0) = 0 by
          split_ifs with h
          · obtain rfl : m = 0 := by omega
            simp
          · rfl, zero_mul, zero_smul, add_zero, ← neg_add, Nat.cast_add]
      · change ⁅α ^ m • x, α ^ n • y⁆ = _
        rw [smul_lie, lie_smul, smul_smul, pow_add]
    | zero_left => rw [zero_lie]; exact zero_mem _
    | zero_right => rw [lie_zero]; exact zero_mem _
    | add_left _ _ _ _ _ _ h h' => rw [add_lie]; exact add_mem h h'
    | add_right _ _ _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
    | smul_left _ _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ _ h
    | smul_right _ _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h

variable {α : ℂ}

/-- The second component is determined by the first. -/
theorem exists_eq_sum_of_mem_evaluation {p : D.Affine × g} (hp : p ∈ D.evaluation α) :
    centralCoord _ _ p.1 = 0 ∧ D.coeffAt 0 p.1 ∈ D.gen.lower ∧
      ∃ N, ∀ n ≥ N, p.2 = ∑ k ∈ range n, α ^ k • D.coeffAt (-k) p.1 := by
  change p ∈ Submodule.span ℂ _ at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, x, hx, rfl⟩ := hp
    refine ⟨(coord_loop _ _ _).1, ?_, m + 1, fun n hn => ?_⟩
    · rw [coeffAt_mono]
      split_ifs with h
      · exact hx (by omega)
      · exact zero_mem _
    · rw [sum_eq_single_of_mem m (mem_range.2 (by omega)) fun k _ hk => ?_]
      · rw [coeffAt_mono, if_pos rfl]
      · rw [coeffAt_mono, if_neg (by omega), smul_zero]
  | zero => exact ⟨map_zero _, by simp, 0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨h1, h2, N, hN⟩ := hp
    obtain ⟨h1', h2', N', hN'⟩ := hq
    refine ⟨?_, ?_, max N N', fun n hn => ?_⟩
    · rw [Prod.fst_add, map_add, h1, h1', add_zero]
    · rw [Prod.fst_add, map_add]
      exact add_mem h2 h2'
    · rw [Prod.snd_add, hN n (by omega), hN' n (by omega), ← sum_add_distrib]
      simp
  | smul c p _ hp =>
    obtain ⟨h1, h2, N, hN⟩ := hp
    refine ⟨?_, ?_, N, fun n hn => ?_⟩
    · rw [Prod.smul_fst, map_smul, h1, smul_zero]
    · rw [Prod.smul_fst, map_smul]
      exact Submodule.smul_mem _ _ h2
    · rw [Prod.smul_snd, hN n hn, smul_sum]
      exact sum_congr rfl fun k _ => by rw [Prod.smul_fst, map_smul, smul_comm]

/-- The affine algebra is the sum of these loops and the Borel subalgebra. -/
theorem exists_sub_mem_borelSpan (z : D.Affine) :
    ∃ p ∈ D.evaluation α, z - p.1 ∈ borelSpan D.borel := by
  suffices h : (D.evaluation α).toSubmodule.map (LinearMap.fst ℂ D.Affine g) ⊔
      borelSpan D.borel = ⊤ by
    obtain ⟨_, ⟨p, hp, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : z ∈ _)
    exact ⟨p, hp, by simpa using hq⟩
  refine eq_top_of_loop_mem (fun f x => ?_)
    (Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have hmono : ∀ k ≤ (0 : ℤ), D.mono k x ∈ (D.evaluation α).toSubmodule.map
      (LinearMap.fst ℂ D.Affine g) ⊔ borelSpan D.borel := fun k hk => by
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hk
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨h, hh, l, hl, u, hu, rfl⟩ := D.gen.exists_add_add x
      rw [add_right_comm, add_comm, mono_add]
      refine Submodule.add_mem_sup ⟨(D.mono (-(0 : ℕ)) l, α ^ 0 • l),
        Submodule.subset_span ⟨0, l, fun _ => hl, rfl⟩, rfl⟩
        (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨h + u, Submodule.add_mem_sup hh hu, rfl⟩))
    · exact Submodule.mem_sup_left ⟨(D.mono (-m) x, α ^ m • x),
        Submodule.subset_span ⟨m, x, fun h => absurd h hm.ne', rfl⟩, rfl⟩
  set s := ∑ k ∈ Icc f.order 0, f.coeff k • HahnSeries.single k (1 : ℂ)
  rw [← sub_add_cancel f s, TensorProduct.add_tmul, map_add]
  refine add_mem (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.subset_span ⟨f - s, fun k hk => ?_, x, rfl⟩)))) ?_
  · have hs : s.coeff k = if k ∈ Icc f.order 0 then f.coeff k else 0 := by
      simp [s, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    rw [HahnSeries.coeff_sub, hs]
    split_ifs with h
    · exact sub_self _
    · rw [sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by simp only [mem_Icc] at h; omega)
  · rw [TensorProduct.sum_tmul, map_sum]
    refine sum_mem fun k hk => ?_
    rw [← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ _ (hmono k (mem_Icc.1 hk).2)

end LieAlgebra.AffineDatum

namespace LieAlgebra

/-- A representation on the quotient by an invariant subspace. -/
theorem exists_rep_quotient {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V]
    [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V) {T : Submodule k V} (hT : ∀ x, ∀ y ∈ T, ρ x y ∈ T) :
    ∃ σ : L →ₗ⁅k⁆ Module.End k (V ⧸ T), ∀ x y, σ x (T.mkQ y) = T.mkQ (ρ x y) :=
  ⟨{ toFun := fun x => T.mapQ T (ρ x) (hT x)
     map_add' := fun x y => by ext w; simp
     map_smul' := fun c x => by ext w; simp
     map_lie' := fun {x y} => by ext w; simp [LieRing.of_associative_ring_bracket] },
    fun _ _ => rfl⟩

end LieAlgebra

namespace LieAlgebra.AffineDatum

open AffineLaurent

universe u

variable {ι : Type*} [Fintype ι] {g : Type u} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}

/-- The lowering generators with their values are among these loops. -/
theorem f_mem_evaluation (α : ℂ) (o : Option ι) :
    (D.f o, o.elim (α • D.E) D.gen.f) ∈ D.evaluation α := by
  refine Submodule.subset_span ?_
  cases o with
  | none => exact ⟨1, D.E, by simp, by simp [f]⟩
  | some i => exact ⟨0, D.gen.f i, fun _ => LieSubalgebra.subset_lieSpan ⟨i, rfl⟩, by simp [f]⟩

variable [IsSimple ℂ g] [FiniteDimensional ℂ g]

/-- A highest weight module which is free over the loops without positive powers: a representation
of `g` receives a map with any value at the generator, through the values at `t⁻¹ = α`. -/
theorem exists_free_isHighest (D : AffineDatum ι g) (ℓ α : ℂ)
    (w : ι → ℂ) {N : Type*} [AddCommGroup N] [Module ℂ N] (R : g →ₗ⁅ℂ⁆ Module.End ℂ N) (u : N) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : D.LevelModule ℓ V) (v : V)
      (Φ : V →ₗ[ℂ] N), D.IsHighest ρ w v ∧
      (∀ S : Submodule ℂ V, v ∈ S → (∀ x, ∀ y ∈ S, ρ.toLieHom x y ∈ S) → S = ⊤) ∧ Φ v = u ∧
      ∀ p ∈ D.evaluation α, ∀ z, Φ (ρ.toLieHom p.1 z) = R p.2 (Φ z) := by
  let A := D.evaluation α
  let j : A →ₗ⁅ℂ⁆ D.Affine := (LieHom.fst ℂ D.Affine g).comp A.incl
  let σ : A →ₗ⁅ℂ⁆ Module.End ℂ N := R.comp ((LieHom.snd ℂ D.Affine g).comp A.incl)
  let lam := D.weightForm w
  let χ : D.Affine →ₗ[ℂ] ℂ := ℓ • centralCoord _ _ + lam ∘ₗ evalZero
  have hχ : ∀ z, χ z = ℓ * centralCoord _ _ z + lam (evalZero z) := fun z => rfl
  obtain ⟨V, _, _, ρ, v, hv, hgen, huniv⟩ := exists_induced_of_sup_eq_top j
    (CFT.Propagation.borel D.borel) χ
    (fun z => by
      obtain ⟨p, hp, hz⟩ := exists_sub_mem_borelSpan (α := α) z
      exact ⟨⟨p, hp⟩, hz⟩)
    (fun p hp q hq => char_lie_eq_zero
      (fun x hx y hy => weightForm_eq_zero _ (D.lie_mem_upper hx hy)) hp hq)
  obtain ⟨Φ, hΦ, hΦ'⟩ := huniv N σ u fun p hp => by
    obtain ⟨h1, h2, n, hn⟩ := exists_eq_sum_of_mem_evaluation p.2
    obtain ⟨-, -, h3, -⟩ := exists_eq_of_mem_borelSpan hp
    have h0 : evalZero p.1.1 = 0 := eq_zero_of_mem_lower h2 h3
    have hp2 : p.1.2 = 0 := by
      rw [hn n le_rfl]
      refine sum_eq_zero fun k _ => ?_
      rcases k.eq_zero_or_pos with rfl | hk
      · exact (congrArg _ h0).trans (smul_zero _)
      · exact (congrArg _ (coeffAt_eq_zero hp (by omega))).trans (smul_zero _)
    change R p.1.2 u = χ p.1.1 • u
    rw [hp2, hχ, h0, h1]
    simp
  have hcen : ρ (AffineLaurent.center D.form_inv D.form_symm) = ℓ • 1 := by
    refine sub_eq_zero.1 (LinearMap.ker_eq_top.1 (hgen _ ?_ fun a y hy => ?_))
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, hv _ (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _)), hχ, (coord_center _ _).1,
        (evalZero_apply (0 : LaurentSeries ℂ) (0 : g)).2]
      simp
    · have h1 := rep_lie_apply ρ (AffineLaurent.center D.form_inv D.form_symm) (j a) y
      rw [center_lie, map_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at h1
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hy ⊢
      rw [h1, hy]
      simp
  refine ⟨V, inferInstance, inferInstance, ⟨ρ, hcen⟩, v, Φ,
    ⟨fun c x hc => ?_, fun i => ?_, fun i => ?_⟩, fun S hS h => hgen S hS fun a => h _, hΦ,
    fun p hp => hΦ' ⟨p, hp⟩⟩
  · change ρ _ v = 0
    rw [hv _ (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span
      ⟨c, fun k hk => hc k (by omega), x, rfl⟩))), hχ, (coord_loop _ _ _).1, (evalZero_apply c x).1,
      hc 0 le_rfl]
    simp
  · change ρ (constLoop (D.gen.e i)) v = 0
    rw [hv _ (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨_, D.e_mem_borel i, rfl⟩)), hχ,
      (coord_constLoop _).1, (coord_constLoop _).2,
      weightForm_eq_zero w (LieSubalgebra.subset_lieSpan ⟨i, rfl⟩)]
    simp
  · change ρ (constLoop (D.gen.h i)) v = _
    rw [hv _ (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨_, D.h_mem_borel i, rfl⟩)), hχ,
      (coord_constLoop _).1, (coord_constLoop _).2, weightForm_h]
    simp

omit [FiniteDimensional ℂ g] in
/-- The vectors lowered from a highest weight vector form a submodule. -/
theorem IsHighest.apply_mem_iSup_loweredSpace [DecidableEq ι] {ℓ : ℂ} {M : Type*} [AddCommGroup M]
    [Module ℂ M] {ρ : D.LevelModule ℓ M} (hρ : IsSmoothModule ρ) {w : ι → ℂ} {v : M}
    (hv : D.IsHighest ρ w v) (x : D.Affine) {y : M}
    (hy : y ∈ ⨆ c, loweredSpace ρ.toLieHom D.f v c) :
    ρ.toLieHom x y ∈ ⨆ c, loweredSpace ρ.toLieHom D.f v c := by
  have h := lieSpan_le_stabilizer D.isChevalley hv.e_apply (a := D.value ℓ w) fun o => by
    rw [e_lie_f, hv.h_apply]
  rw [LieSubalgebra.lieSpan_le] at h
  exact apply_mem_of_e_f hρ (fun o => h (.inl ⟨o, rfl⟩)) (fun o => h (.inr ⟨o, rfl⟩)) x hy

variable {K : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule (K : ℂ) M} {v : M}

/-- **The universal property for the loops without positive powers**: the powers of the lowering
generators that kill the generator of an integrable module are its only relations. -/
theorem IsIntegrable.exists_hom_evaluation {w : D.Label K}
    (h : D.IsIntegrable ρ (fun i => (w.1 i : ℂ)) v) {N : Type*} [AddCommGroup N] [Module ℂ N]
    (R : g →ₗ⁅ℂ⁆ Module.End ℂ N) (α : ℂ) {u : N}
    (hu : ∀ o : Option ι, (R (o.elim (α • D.E) D.gen.f) ^ (w.coord o + 1)) u = 0) :
    ∃ F : M →ₗ[ℂ] N, F v = u ∧
      ∀ p ∈ D.evaluation α, ∀ z, F (ρ.toLieHom p.1 z) = R p.2 (F z) := by
  classical
  obtain ⟨V, _, _, π, v₀, Φ, hv₀, hgen, hΦ, hΦ'⟩ :=
    D.exists_free_isHighest (K : ℂ) α (fun i => (w.1 i : ℂ)) R u
  have hsm := isSmoothModule_of_cyclic hv₀.pos hgen
  have hΦf : ∀ o y, Φ (π.toLieHom (D.f o) y) = R (o.elim (α • D.E) D.gen.f) (Φ y) := fun o =>
    hΦ' _ (f_mem_evaluation α o)
  let s : Option ι → V := fun o => (π.toLieHom (D.f o) ^ (w.coord o + 1)) v₀
  have hs : ∀ o, Φ (s o) = 0 := fun o => by
    have hpow : ∀ n, Φ ((π.toLieHom (D.f o) ^ n) v₀) = (R (o.elim (α • D.E) D.gen.f) ^ n) u := by
      intro n
      induction n with
      | zero => exact hΦ
      | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, hΦf, ih, Module.End.mul_apply]
    exact (hpow _).trans (hu o)
  let T : Submodule ℂ V := ⨆ o, ⨆ c, loweredSpace π.toLieHom D.f (s o) c
  have hT : ∀ x, ∀ y ∈ T, π.toLieHom x y ∈ T := fun x => by
    refine (iSup_le fun o y hy => Submodule.mem_iSup_of_mem o ?_ : T ≤ T.comap (π.toLieHom x))
    exact (isHighest_of_e hsm (hv₀.e_apply_pow (w.value_eq_coord o))
      fun i => hv₀.h_apply_pow o (some i) _).apply_mem_iSup_loweredSpace hsm x hy
  have hTΦ : T ≤ LinearMap.ker Φ := iSup_le fun o => iSup_le fun c =>
    Submodule.span_le.2 fun y hy => by
      induction hy with
      | base => exact hs o
      | lower p _ ih => exact (hΦf p _).trans (by rw [ih, map_zero])
  obtain ⟨σ, hσ⟩ := exists_rep_quotient π.toLieHom hT
  have hcen : σ (AffineLaurent.center D.form_inv D.form_symm) = (K : ℂ) • 1 :=
    Submodule.linearMap_qext _ (LinearMap.ext fun y => (hσ _ y).trans (by rw [π.map_center]; rfl))
  have hpow : ∀ x n y, (σ x ^ n) (T.mkQ y) = T.mkQ ((π.toLieHom x ^ n) y) := fun x n y => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, hσ, Module.End.mul_apply]
  obtain ⟨F, hF, hF'⟩ := h.exists_hom ⟨σ, hcen⟩ (u := T.mkQ v₀)
    ⟨fun c x hc => (hσ _ _).trans (by rw [hv₀.pos c x hc, map_zero]),
      fun i => (hσ _ _).trans (by rw [hv₀.raise, map_zero]),
      fun i => (hσ _ _).trans (by rw [hv₀.weight, map_smul])⟩
    fun o => ⟨w.coord o + 1, (hpow _ _ _).trans ((Submodule.Quotient.mk_eq_zero T).2
      (Submodule.mem_iSup_of_mem o (Submodule.mem_iSup_of_mem 0 (Submodule.subset_span .base))))⟩
  refine ⟨T.liftQ Φ hTΦ ∘ₗ F, (congrArg _ hF).trans hΦ, fun p hp z => ?_⟩
  obtain ⟨y, hy⟩ := T.mkQ_surjective (F z)
  change T.liftQ Φ hTΦ (F _) = R p.2 (T.liftQ Φ hTΦ (F z))
  rw [hF', ← hy]
  exact (congrArg _ (hσ _ _)).trans (hΦ' p hp y)

end LieAlgebra.AffineDatum
