/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# The grading of the vacuum module

The derivation `t d/dt` of the affine algebra acts on the vacuum module and kills the vacuum, which
spans the part of degree zero.  So there is a linear form with value `1` at the vacuum that kills
the images of all loops in `t⁻¹`.

## Main definition and results

* `LieAlgebra.AffineLaurent.euler`: the derivation `t d/dt` of the affine algebra.
* `HopfAlgebra.CellDatum.VacuumModule.exists_degree`: the action on the vacuum module.
* `HopfAlgebra.CellDatum.VacuumModule.exists_stable`: loops without pole and loops in `t⁻¹`.
* `HopfAlgebra.CellDatum.VacuumModule.exists_projection`: **the projection to the vacuum.**
-/

noncomputable section

open HopfAlgebra TensorProduct LieAlgebra.AffineLaurent
open LaurentSeries (degreeGE eulerDerivation eulerOperator residuePairing)
open CFT.Propagation (loopCoord coord_loop coord_center)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The residue pairing is invariant under `t d/dt`. -/
theorem LaurentSeries.residuePairing_eulerDerivation_add (f h : LaurentSeries ℂ) :
    residuePairing ℂ (eulerDerivation ℂ f) h + residuePairing ℂ f (eulerDerivation ℂ h) = 0 := by
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff 0)
    ((eulerDerivation ℂ).leibniz (eulerDerivation ℂ f) h)
  simp only [LaurentSeries.coeff_eulerDerivation _ 0, Int.cast_zero, zero_mul, HahnSeries.coeff_add,
    smul_eq_mul] at h1
  rw [add_comm, h1, mul_comm h]
  rfl

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Linear maps on the affine algebra are equal if they agree at the loops and at the centre. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {F G : AffineLaurent κ hκ hκs →ₗ[ℂ] M}
    (h : ∀ f x, F (loop hκ hκs (f ⊗ₜ x)) = G (loop hκ hκs (f ⊗ₜ x)))
    (hc : F (center hκ hκs) = G (center hκ hκs)) : F = G :=
  LinearMap.ext fun u => (eq_top_of_loop_mem (S := LinearMap.eqLocus F G) h hc ▸
    Submodule.mem_top : u ∈ LinearMap.eqLocus F G)

variable (hκ hκs) in
/-- The derivation `t d/dt` of the affine algebra. -/
def euler : AffineLaurent κ hκ hκs →ₗ[ℂ] AffineLaurent κ hκ hκs :=
  loop hκ hκs ∘ₗ (eulerOperator ℂ).rTensor g ∘ₗ loopCoord hκ hκs

/-- The derivation `t d/dt` at a loop. -/
theorem euler_loop (f : LaurentSeries ℂ) (x : g) :
    euler hκ hκs (loop hκ hκs (f ⊗ₜ x)) = loop hκ hκs (eulerDerivation ℂ f ⊗ₜ x) := by
  rw [euler, LinearMap.comp_apply, LinearMap.comp_apply, (coord_loop hκ hκs _).2,
    LinearMap.rTensor_tmul]
  rfl

/-- The derivation `t d/dt` kills the centre. -/
theorem euler_center : euler hκ hκs (center hκ hκs) = 0 := by
  rw [euler, LinearMap.comp_apply, LinearMap.comp_apply, (coord_center hκ hκs).2, map_zero,
    map_zero]

/-- The Leibniz rule for `t d/dt`. -/
theorem euler_lie (u v : AffineLaurent κ hκ hκs) :
    euler hκ hκs ⁅u, v⁆ = ⁅euler hκ hκs u, v⁆ + ⁅u, euler hκ hκs v⁆ := by
  have h1 : ∀ (f : LaurentSeries ℂ) (x : g),
      euler hκ hκs ∘ₗ LieAlgebra.ad ℂ _ (loop hκ hκs (f ⊗ₜ x)) =
        LieAlgebra.ad ℂ _ (euler hκ hκs (loop hκ hκs (f ⊗ₜ x))) +
          LieAlgebra.ad ℂ _ (loop hκ hκs (f ⊗ₜ x)) ∘ₗ euler hκ hκs := fun f x =>
    linearMap_ext (fun h y => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.ad_apply, euler_loop,
        loop_lie_loop, map_add, map_smul, euler_center, smul_zero, add_zero]
      rw [add_add_add_comm, ← map_add, ← TensorProduct.add_tmul, ← add_smul, ← add_mul,
        LaurentSeries.residuePairing_eulerDerivation_add, zero_mul, zero_smul, add_zero,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm h, add_comm]) (by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.ad_apply,
        lie_center_eq_zero, euler_center, map_zero, add_zero])
  have h2 := linearMap_ext (F := euler hκ hκs ∘ₗ LieAlgebra.ad ℂ _ v)
    (G := LieAlgebra.ad ℂ _ (euler hκ hκs v) + LieAlgebra.ad ℂ _ v ∘ₗ euler hκ hκs)
    (fun f x => by
      have h3 := LinearMap.congr_fun (h1 f x) v
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.ad_apply] at h3 ⊢
      rw [← lie_skew, map_neg, h3, neg_add, lie_skew, lie_skew, add_comm]) (by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.ad_apply,
        lie_center_eq_zero, euler_center, map_zero, add_zero])
  have h3 := LinearMap.congr_fun h2 u
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.ad_apply] at h3
  rw [← lie_skew, map_neg, h3, neg_add, lie_skew, lie_skew, add_comm]

/-- A module over the dual numbers: the element `u` acts as `u + ε (t d/dt) u`. -/
theorem exists_eulerModule (ρ : LevelModule hκ hκs ℓ V) :
    ∃ π : LevelModule hκ hκs ℓ (V × V), ∀ u v, π.toLieHom u v =
      (ρ.toLieHom u v.1, ρ.toLieHom u v.2 + ρ.toLieHom (euler hκ hκs u) v.1) := by
  refine ⟨⟨{ toFun := fun u => LinearMap.prod (ρ.toLieHom u ∘ₗ LinearMap.fst ℂ V V)
               (ρ.toLieHom u ∘ₗ LinearMap.snd ℂ V V +
                 ρ.toLieHom (euler hκ hκs u) ∘ₗ LinearMap.fst ℂ V V)
             map_add' := fun u v => by ext v <;> simp
             map_smul' := fun a u => by ext v <;> simp
             map_lie' := fun {u v} => LinearMap.ext fun w => Prod.ext ?_ ?_ }, ?_⟩,
    fun u v => rfl⟩
  · simp [LieRing.of_associative_ring_bracket]
  · change ρ.toLieHom ⁅u, v⁆ w.2 + ρ.toLieHom (euler hκ hκs ⁅u, v⁆) w.1 =
      ρ.toLieHom u (ρ.toLieHom v w.2 + ρ.toLieHom (euler hκ hκs v) w.1) +
        ρ.toLieHom (euler hκ hκs u) (ρ.toLieHom v w.1) -
      (ρ.toLieHom v (ρ.toLieHom u w.2 + ρ.toLieHom (euler hκ hκs u) w.1) +
        ρ.toLieHom (euler hκ hκs v) (ρ.toLieHom u w.1))
    simp only [euler_lie, map_add, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply]
    abel
  · refine LinearMap.ext fun w => ?_
    change (ρ.toLieHom (center hκ hκs) w.1, ρ.toLieHom (center hκ hκs) w.2 +
      ρ.toLieHom (euler hκ hκs (center hκ hκs)) w.1) = _
    rw [euler_center, map_zero, LinearMap.zero_apply, add_zero, ρ.map_center]
    rfl

end LieAlgebra.AffineLaurent

namespace HopfAlgebra.CellDatum.VacuumModule

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℕ}
  (N : D.VacuumModule hκ hκs ℓ)

/-- The derivation `t d/dt` acts on the vacuum module and kills the vacuum. -/
theorem exists_degree : ∃ L : Module.End ℂ N.V, L N.v₀ = 0 ∧ ∀ u v, L (N.ρ.toLieHom u v) =
    N.ρ.toLieHom u (L v) + N.ρ.toLieHom (euler hκ hκs u) v := by
  obtain ⟨π, hπ⟩ := exists_eulerModule N.ρ
  obtain ⟨F, hF, hFρ⟩ := N.exists_hom _ π (N.v₀, 0) (fun f hf x => by
    have h1 := N.isVacuumModule.regular_apply f x hf
    have h2 := N.isVacuumModule.regular_apply (eulerDerivation ℂ f) x fun n hn => by
      rw [LaurentSeries.coeff_eulerDerivation, hf n hn, mul_zero]
    rw [hπ, euler_loop, h1, h2, map_zero, add_zero]
    rfl) fun i => by
    obtain ⟨k, hk⟩ := N.isVacuumModule.exists_pow_apply_eq_zero i (-1) N.v₀
    set u := loop hκ hκs (HahnSeries.single (-1) 1 ⊗ₜ D.rootVector i) with hu
    have h1 : euler hκ hκs u = -u := by
      rw [hu, euler_loop, LaurentSeries.eulerDerivation_single, ← TensorProduct.smul_tmul',
        map_smul, Int.cast_neg, Int.cast_one, neg_one_smul]
    have h2 : ∀ n : ℕ, (π.toLieHom u ^ n) (N.v₀, 0) =
        ((N.ρ.toLieHom u ^ n) N.v₀, -(n : ℂ) • (N.ρ.toLieHom u ^ n) N.v₀) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, hπ, h1, pow_succ', Module.End.mul_apply]
        refine Prod.ext rfl ?_
        simp only [map_smul, map_neg, LinearMap.neg_apply]
        push_cast
        module
    exact ⟨k, by rw [h2, hk, smul_zero]; rfl⟩
  have h1 : ∀ v, (F v).1 = v := fun v => by
    have h2 := N.isVacuumModule.eq_top (LinearMap.eqLocus (LinearMap.fst ℂ N.V N.V ∘ₗ F)
      LinearMap.id) (congrArg Prod.fst hF) fun u v (hv : (F v).1 = v) => by
        change (F _).1 = _
        rw [hFρ, hπ, hv]
        rfl
    exact (h2 ▸ Submodule.mem_top : v ∈ LinearMap.eqLocus _ _)
  exact ⟨LinearMap.snd ℂ N.V N.V ∘ₗ F, congrArg Prod.snd hF, fun u v => by
    change (F _).2 = _
    rw [hFρ, hπ, h1]
    rfl⟩

/-- A subspace stable under the loops without pole lies in a subspace stable under all loops, which
is the smallest one stable under the loops in `t⁻¹`. -/
theorem exists_stable {S : Submodule ℂ N.V} (hS : ∀ f ∈ degreeGE 0, ∀ x, ∀ v ∈ S,
    N.ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v ∈ S) :
    ∃ T : Submodule ℂ N.V, S ≤ T ∧ (∀ u, ∀ v ∈ T, N.ρ.toLieHom u v ∈ T) ∧
      ∀ P : Submodule ℂ N.V, S ≤ P → (∀ (n : ℕ) (x : PointDerivation ℂ H), ∀ v ∈ P,
        modeMap N.ρ (-n) x v ∈ P) → T ≤ P := by
  let C : Set (Submodule ℂ N.V) :=
    {P | S ≤ P ∧ ∀ (n : ℕ) (x : PointDerivation ℂ H), ∀ v ∈ P, modeMap N.ρ (-n) x v ∈ P}
  have hC : sInf C ∈ C := ⟨le_sInf fun P hP => hP.1, fun n x v hv =>
    Submodule.mem_sInf.2 fun P hP => hP.2 n x v (Submodule.mem_sInf.1 hv P hP)⟩
  let C' : Submodule ℂ N.V := sInf C ⊓ ⨅ u, (sInf C).comap (N.ρ.toLieHom u)
  have hC' : C' ∈ C := by
    refine ⟨fun v hv => Submodule.mem_inf.2 ⟨hC.1 hv, (Submodule.mem_iInf _).2 fun u => ?_⟩,
      fun n x v hv => Submodule.mem_inf.2 ⟨hC.2 n x v (Submodule.mem_inf.1 hv).1,
        (Submodule.mem_iInf _).2 fun u => ?_⟩⟩
    · have h1 : (sInf C).comap (LinearMap.applyₗ v ∘ₗ N.ρ.toLieHom.toLinearMap) = ⊤ :=
        eq_top_of_loop_mem (fun f x => by
          obtain ⟨M, hM⟩ := N.isSmooth v
          change N.ρ.toLieHom _ v ∈ sInf C
          rw [loop_apply_eq_sum N.ρ (fun d hd => hM d x hd) (lo := f.order) (hi := M)
            (fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk) (by omega)]
          refine sum_mem fun k _ => (sInf C).smul_mem _ ?_
          rcases lt_or_ge k 0 with hk | hk
          · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk.le)
            rw [show k = -(n : ℤ) by omega]
            exact hC.2 n x _ (hC.1 hv)
          · exact hC.1 (hS _ (LaurentSeries.mem_degreeGE.2 fun j hj =>
              HahnSeries.coeff_single_of_ne (by omega)) x v hv)) (by
          change N.ρ.toLieHom _ v ∈ sInf C
          rw [N.ρ.map_center]
          exact (sInf C).smul_mem _ (hC.1 hv))
      exact (h1 ▸ Submodule.mem_top : u ∈ (sInf C).comap _)
    · have hv' := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hv).2
      have h1 := LinearMap.congr_fun (N.ρ.toLieHom.map_lie u
        (loop hκ hκs (HahnSeries.single (-n : ℤ) 1 ⊗ₜ x))) v
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, eq_sub_iff_add_eq] at h1
      change N.ρ.toLieHom u (N.ρ.toLieHom (loop hκ hκs (HahnSeries.single (-n : ℤ) 1 ⊗ₜ x)) v) ∈
        sInf C
      rw [← h1]
      exact add_mem (hv' _) (hC.2 n x _ (hv' u))
  exact ⟨sInf C, hC.1, fun u v hv =>
    (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 (sInf_le hC' hv)).2 u, fun P h1 h2 =>
      sInf_le ⟨h1, h2⟩⟩

/-- **The projection to the vacuum** kills the images of all loops in `t⁻¹`. -/
theorem exists_projection : ∃ χ : Module.Dual ℂ N.V, χ N.v₀ = 1 ∧
    ∀ (n : ℕ) (x : PointDerivation ℂ H) (v : N.V), χ (modeMap N.ρ (-n) x v) = 0 := by
  obtain ⟨L, hL, hLρ⟩ := N.exists_degree
  have hmode : ∀ (n : ℤ) (x : PointDerivation ℂ H) (v : N.V), L (modeMap N.ρ n x v) =
      modeMap N.ρ n x (L v) + (n : ℂ) • modeMap N.ρ n x v := fun n x v => by
    refine (hLρ _ v).trans (congrArg₂ (· + ·) rfl ?_)
    change N.ρ.toLieHom (euler hκ hκs (loop hκ hκs (HahnSeries.single n 1 ⊗ₜ x))) v = _
    rw [euler_loop, LaurentSeries.eulerDerivation_single, ← TensorProduct.smul_tmul', map_smul,
      map_smul, LinearMap.smul_apply]
    rfl
  set P : Submodule ℂ N.V := ⨆ n : ℕ, Module.End.eigenspace L (-(n + 1 : ℂ))
  have hP1 : ∀ (n : ℕ) (x : PointDerivation ℂ H), ∀ v ∈ P, modeMap N.ρ (-n) x v ∈ P :=
    fun n x => show P ≤ P.comap (modeMap N.ρ (-n) x) from iSup_le fun m v hv => by
      refine Submodule.mem_iSup_of_mem (n + m) (Module.End.mem_eigenspace_iff.2 ?_)
      rw [hmode, Module.End.mem_eigenspace_iff.1 hv, map_smul, ← add_smul]
      push_cast
      congr 1
      ring
  have hP2 : ∀ (n : ℕ) (x : PointDerivation ℂ H), modeMap N.ρ (-n) x N.v₀ ∈ P := fun n x => by
    rcases n with _ | n
    · rw [show modeMap N.ρ (-(0 : ℕ)) x N.v₀ = 0 from N.isVacuumModule.regular_apply _ x
        fun j hj => HahnSeries.coeff_single_of_ne (by simp; omega)]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem n (Module.End.mem_eigenspace_iff.2 ?_)
      rw [hmode, hL, map_zero, zero_add]
      push_cast
      rfl
  have h1 : Submodule.span ℂ {N.v₀} ⊔ P = ⊤ := by
    obtain ⟨T, hT1, hT2, hT3⟩ := N.exists_stable (S := Submodule.span ℂ {N.v₀})
      fun f hf x v hv => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
        rw [map_smul, N.isVacuumModule.regular_apply f x hf, smul_zero]
        exact zero_mem _
    rw [← top_le_iff, ← N.isVacuumModule.eq_top T (hT1 (Submodule.mem_span_singleton_self _)) hT2]
    refine hT3 _ le_sup_left fun n x v hv => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [map_add, map_smul]
    exact Submodule.mem_sup_right (add_mem (P.smul_mem c (hP2 n x)) (hP1 n x b hb))
  have h2 : N.v₀ ∉ P := fun h => N.isVacuumModule.ne_zero <| by
    have h3 := Module.End.eigenspaces_iSupIndep L 0
    refine Submodule.disjoint_def.1 h3 _ (Module.End.mem_eigenspace_iff.2 (by rw [hL, zero_smul]))
      ((iSup_le fun n => ?_ : P ≤ _) h)
    exact le_iSup₂_of_le (-(n + 1 : ℂ)) (neg_ne_zero.2 n.cast_add_one_ne_zero) le_rfl
  obtain ⟨χ, hχ, hχP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h2 inferInstance
  have h3 : ∀ v ∈ P, χ v = 0 := fun v hv => by
    have := Submodule.mem_map_of_mem (f := χ) hv
    rwa [hχP, Submodule.mem_bot] at this
  refine ⟨(χ N.v₀)⁻¹ • χ, by simp [hχ], fun n x v => ?_⟩
  have hv : v ∈ Submodule.span ℂ {N.v₀} ⊔ P := h1 ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have h4 : modeMap N.ρ (-n) x (c • N.v₀ + b) ∈ P := by
    rw [map_add, map_smul]
    exact add_mem (P.smul_mem c (hP2 n x)) (hP1 n x b hb)
  rw [LinearMap.smul_apply, h3 _ h4, smul_zero]

end HopfAlgebra.CellDatum.VacuumModule
