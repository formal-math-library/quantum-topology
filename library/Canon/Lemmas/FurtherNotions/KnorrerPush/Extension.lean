import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PresentationIso
import Canon.Lemmas.FurtherNotions.KnorrerPush.Unique
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerContraction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerFactor.Product

/-!
# Every extension from the upper space is universal

The extension of a factorization from the upper space to `𝒳_2` has corrections, which are a choice.
Whatever they are, the projection to the part without generators is universal.

## Main results

* `FurtherNotions.KnorrerPush.isUniversalProjection_scalarPart`: the universal property.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory FurtherNotions.OblomkovRozansky
open EquivariantFactorization (IsConstantMap)
open scoped TensorProduct

namespace FurtherNotions.KnorrerPush

variable {n : ℕ} {M : MixedFactorization (upperSpace n) fun z => potential n z.1}
  {P : MixedFactorization (configurationSpace n 2) (potential n)}
  {gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] P.carrier}

variable (gens) in
theorem pairOf_pairOf (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) (v : P.carrier) :
    pairOf gens u (pairOf gens u v) = (∑ a, u.1 a * u.2 a) • v :=
  LinearMap.congr_fun (pairOf_mul_pairOf gens u) v

variable (gens) in
/-- The operators of the generators and the contractions with the dual ones. -/
theorem isKoszulAction_pairOf : IsKoszulAction (fun a => pairOf gens (Pi.single a 1, 0))
    fun a => pairOf gens (0, Pi.single a 1) := by
  have h := pair_anticomm (pairOf_pairOf gens)
  refine ⟨fun a b => LinearMap.ext fun v => ?_, fun a b => LinearMap.ext fun v => ?_,
    fun a => LinearMap.ext fun v => ?_, fun a b hab => LinearMap.ext fun v => ?_⟩
  · refine (h _ _ v).trans ?_
    simp
  · refine (h _ _ v).trans ?_
    simp
  · refine (congrArg (· + _) (h _ _ v)).trans ?_
    simp [Pi.single_apply]
  · refine (h _ _ v).trans ?_
    simp [Pi.single_apply, hab]

/-- The part without generators of a product with a generator vanishes. -/
theorem scalarPart_pairOf (x : Root n 1 → ℂ) (v : P.carrier) :
    scalarPart _ _ (gens.symm (pairOf gens (x, 0) v)) = 0 := by
  have h : scalarPart _ _ ∘ₗ gens.symm.toLinearMap ∘ₗ pairOf gens (x, 0) ∘ₗ gens.toLinearMap = 0 :=
    TensorProduct.ext' fun ω w => by
      simp [pairOf_gens, scalarPart_tmul, exteriorPair_apply, ExteriorAlgebra.algebraMapInv]
  simpa using LinearMap.congr_fun h (gens.symm v)

/-- The vectors that all contractions kill are those without generators. -/
theorem exists_one_tmul_eq {v : P.carrier} (hv : ∀ y, pairOf gens (0, y) v = 0) :
    ∃ w, gens (1 ⊗ₜ w) = v := by
  let J : M.carrier →ₗ[ℂ] P.carrier := gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1
  let L := J.coprod (∑ a : Root n 1, pairOf gens (Pi.single a 1, 0) ∘ₗ LinearMap.proj a)
  suffices ∀ u, gens u ∈ LinearMap.range L by
    refine mem_of_killed (pairOf_pairOf gens) (N := LinearMap.range J) ?_ (fun v => ?_) hv
    · rintro _ ⟨w, rfl⟩ y
      simp [J, pairOf_gens, exteriorPair_apply]
    · obtain ⟨⟨w, q⟩, e⟩ := this (gens.symm v)
      rw [gens.apply_symm_apply] at e
      exact ⟨_, ⟨w, rfl⟩, q, by simp [← e, L]⟩
  intro u
  induction u with
  | zero => exact map_zero gens ▸ zero_mem _
  | add x y hx hy => exact map_add gens x y ▸ add_mem hx hy
  | tmul ω w =>
    induction ω using CliffordAlgebra.left_induction with
    | algebraMap c =>
      refine ⟨((c : ℂ) • w, 0), ?_⟩
      simp [L, J, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add]
      exact add_mem hx hy
    | ι_mul ω x h =>
      have e : (x, (0 : Root n 1 → ℂ)) = ∑ a, x a • (Pi.single a 1, 0) :=
        Prod.ext (by simpa [Prod.fst_sum] using pi_eq_sum_univ' x) (by simp [Prod.snd_sum])
      have h' : gens ((CliffordAlgebra.ι _ x * ω) ⊗ₜ w) = pairOf gens (x, 0) (gens (ω ⊗ₜ w)) := by
        rw [pairOf_gens, exteriorPair_apply]
        simp
      refine ⟨(0, fun a => x a • gens (ω ⊗ₜ w)), ?_⟩
      rw [h', e]
      simp only [L, LinearMap.coprod_apply, map_zero, zero_add, map_sum, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, map_smul, LinearMap.smul_apply]

/-- An algebra map that takes generators to generators keeps the scalar part. -/
theorem algebraMapInv_apply
    {s : ExteriorAlgebra ℂ (Root n 1 → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (Root n 1 → ℂ)}
    {θ : (Root n 1 → ℂ) → Root n 1 → ℂ}
    (hs : ∀ x, s (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ (θ x))
    (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ)) :
    ExteriorAlgebra.algebraMapInv (s ω) = ExteriorAlgebra.algebraMapInv ω :=
  AlgHom.congr_fun (ExteriorAlgebra.hom_ext (LinearMap.ext fun x => by
    simp [ExteriorAlgebra.algebraMapInv, hs]) :
      ExteriorAlgebra.algebraMapInv.comp s = ExteriorAlgebra.algebraMapInv) ω

theorem algebraMapInv_involute (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ)) :
    ExteriorAlgebra.algebraMapInv (CliffordAlgebra.involute ω) =
      ExteriorAlgebra.algebraMapInv ω :=
  algebraMapInv_apply (θ := fun x => -x) (fun x => (CliffordAlgebra.involute_ι x).trans
    (map_neg _ x).symm) ω

/-- The part without generators is a map of factorizations on the upper space. -/
theorem isConstantMap_scalarPart (h : IsKoszulProduct gens)
    (hc : ∀ T ≠ ∅, ∀ (z : (upperSpace n).Point) v, scalarPart _ _ (gens.symm (P.diff T z.1 v)) =
      M.diff T z (scalarPart _ _ (gens.symm v))) :
    IsConstantMap ((upperInclusion n).pullbackObj P) M
      (scalarPart _ _ ∘ₗ gens.symm.toLinearMap) := by
  let q : P.carrier →ₗ[ℂ] M.carrier := scalarPart _ _ ∘ₗ gens.symm.toLinearMap
  have hq ω w : q (gens (ω ⊗ₜ w)) = ExteriorAlgebra.algebraMapInv ω • w := by
    simp [q, scalarPart_tmul]
  have hext {L : Module.End ℂ P.carrier} {L' : Module.End ℂ M.carrier}
      (h : ∀ ω w, q (L (gens (ω ⊗ₜ w))) = ExteriorAlgebra.algebraMapInv ω • L' w) (v) :
      q (L v) = L' (q v) := by
    have e : q ∘ₗ L ∘ₗ gens.toLinearMap = L' ∘ₗ q ∘ₗ gens.toLinearMap :=
      TensorProduct.ext' fun ω w => (h ω w).trans (by simp [hq])
    simpa using LinearMap.congr_fun e (gens.symm v)
  refine isConstantMap_of_diff (X := (upperInclusion n).pullbackObj P) (Y := M) (fun g v => ?_)
    (hext (L := P.sign) fun ω w => by rw [h.sign_gens, hq, algebraMapInv_involute])
    fun T z v => ?_
  · have e : restrictHom _ n (upperInclusion n).copies g = g := restrictHom_copies _ g
    show q (P.rep (restrictHom _ n (upperInclusion n).copies g) v) = M.rep g (q v)
    rw [e]
    refine hext (fun ω w => ?_) v
    rw [h.rep_gens, hq, algebraMapInv_apply (ExteriorAlgebra.map_apply_ι _)]
    rfl
  · refine (congrArg (fun L : Module.End ℂ P.carrier => q (L v))
      (comap_apply (upperInclusion n) P.diff T z)).trans ?_
    rcases eq_or_ne T ∅ with rfl | hT
    · refine hext (fun ω w => ?_) v
      have e₁ : (knorrerColumns z.1).2 = 0 := funext fun a => z.2 a.row_lt_col
      have e₂ : ExteriorAlgebra.algebraMapInv (exteriorPair (knorrerColumns z.1) ω) = 0 := by
        rw [exteriorPair_apply, e₁]
        simp [ExteriorAlgebra.algebraMapInv]
      have e₃ : UpperPart.part (Z := upperSpace n) z.1 = z := upperPart_coe z
      show q (P.diff ∅ z.1 (gens (ω ⊗ₜ w))) = _
      rw [h.diff_gens, map_add, map_add, hq, hq, algebraMapInv_involute, e₂, e₃, zero_smul,
        zero_add]
    · exact hc T hT z v

variable (gens) in
/-- A pair acts by the products with generators and by the contractions with the dual ones. -/
theorem pairOf_eq (u : (Root n 1 → ℂ) × (Root n 1 → ℂ)) : pairOf gens u =
    pairOf gens (u.1, 0) + ∑ a, u.2 a • pairOf gens (0, Pi.single a 1) := by
  have e : u = (u.1, 0) + ∑ a, u.2 a • ((0 : Root n 1 → ℂ), (Pi.single a 1 : Root n 1 → ℂ)) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using pi_eq_sum_univ' u.2)
  conv_lhs => rw [e]
  simp only [map_add, map_sum, map_smul]

/-- Without the contraction with the entries below the diagonal the differential anticommutes with
the generators. -/
theorem pairOf_diff_sub (h : IsKoszulProduct gens) (z : ConfigPoint n 2) (a : Root n 1)
    (v : P.carrier) : pairOf gens (Pi.single a 1, 0)
        (P.diff ∅ z v - ∑ b, slicedEntry b z • pairOf gens (0, Pi.single b 1) v) =
      -(P.diff ∅ z (pairOf gens (Pi.single a 1, 0) v) - ∑ b, slicedEntry b z •
        pairOf gens (0, Pi.single b 1) (pairOf gens (Pi.single a 1, 0) v)) := by
  let y := (knorrerColumns z).1
  have e₁ (v : P.carrier) : P.diff ∅ z v - ∑ b, slicedEntry b z • pairOf gens (0, Pi.single b 1) v =
      (pairOf gens (y, 0) + baseOf gens (UpperPart.part z)) v := by
    have e := LinearMap.congr_fun (h.diff_eq z) v
    rw [pairOf_eq gens (knorrerColumns z)] at e
    refine sub_eq_iff_eq_add.2 (e.trans ?_)
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    exact add_right_comm _ _ _
  have e₂ := pair_anticomm (pairOf_pairOf gens) (Pi.single a 1, 0) (y, 0) v
  have e₃ : baseOf gens (UpperPart.part z) (pairOf gens (Pi.single a 1, 0) v) =
      -pairOf gens (Pi.single a 1, 0) (baseOf gens (UpperPart.part z) v) :=
    LinearMap.congr_fun (baseOf_mul_pairOf gens (UpperPart.part z) (Pi.single a 1, 0)) v
  simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_smul, zero_sub] at e₂
  rw [e₁, e₁, LinearMap.add_apply, map_add, LinearMap.add_apply, e₂, e₃, neg_add, neg_neg]

/-- The differential is the contraction with the entries below the diagonal, up to terms that do not
lower the number of generators. -/
theorem diff_sub_mem (h : IsKoszulProduct gens) (z : ConfigPoint n 2) (k : ℕ) {v : P.carrier}
    (hv : v ∈ generatorPart (fun a => pairOf gens (Pi.single a 1, 0)) k) :
    P.diff ∅ z v - ∑ a, slicedEntry a z • pairOf gens (0, Pi.single a 1) v ∈
      generatorPart (fun a => pairOf gens (Pi.single a 1, 0)) k := by
  simpa using map_mem_generatorPart
    (L := P.diff ∅ z - ∑ a, slicedEntry a z • pairOf gens (0, Pi.single a 1))
    (fun a v => by simpa using pairOf_diff_sub h z a v) hv

/-- The weight of a generator and that of its entry have the product `μ`. -/
theorem entryWeight_mul (a : Root n 1) (s : StrongGroup (GL (Fin n) ℂ) n 2) :
    entryWeight a s * (normalWeight a (strongIncl _ n 2 s))⁻¹ = s.2.2.2 := by
  have e : entryCharacter a (strongIncl _ n 2 s) = entryWeight a s := Units.ext (by
    rw [entryCharacter_apply]
    simp [strongIncl, borelDiag, entryWeight])
  show entryWeight a s * (entryCharacter a (strongIncl _ n 2 s) * (s.2.2.2)⁻¹)⁻¹ = _
  rw [e, _root_.mul_inv, inv_inv, mul_inv_cancel_left]

/-- An element of the group multiplies a generator by its weight, and the contraction with the dual
one by the inverse weight. -/
theorem rep_pairOf (h : IsKoszulProduct gens) (g : EquivGroup (GL (Fin n) ℂ) n 2) (a : Root n 1)
    (v : P.carrier) :
    P.rep g (pairOf gens (Pi.single a 1, 0) v) = (((normalWeight a g)⁻¹ : ℂˣ) : ℂ) •
        pairOf gens (Pi.single a 1, 0) (P.rep g v) ∧
      P.rep g (pairOf gens (0, Pi.single a 1) v) = (normalWeight a g : ℂ) •
        pairOf gens (0, Pi.single a 1) (P.rep g v) := by
  have e := fun u => LinearMap.congr_fun (h.rep_mul_pairOf (g := g) (fun _ => rfl) u) v
  have hs (r : ℂ) u w : r • pairOf gens u w = pairOf gens (r • u) w := by
    rw [map_smul, LinearMap.smul_apply]
  rw [hs, hs]
  refine ⟨(e _).trans (congrArg (fun u => pairOf gens u (P.rep g v))
      (Prod.ext (funext fun b => ?_) (funext fun _ => by simp))),
    (e _).trans (congrArg (fun u => pairOf gens u (P.rep g v))
      (Prod.ext (funext fun _ => by simp) (funext fun b => ?_)))⟩ <;>
  · by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]

/-- A factorization with these generators is an extension of `M`, whatever its corrections are with
generators. -/
theorem isKoszulExtension_pairOf (h : IsKoszulProduct gens)
    (hc : ∀ T ≠ ∅, ∀ (z : (upperSpace n).Point) v, scalarPart _ _ (gens.symm (P.diff T z.1 v)) =
      M.diff T z (scalarPart _ _ (gens.symm v))) :
    IsKoszulExtension (V := upperLocus n) (M := M) slicedEntry entryWeight
      (fun a => pairOf gens (Pi.single a 1, 0)) (fun a => pairOf gens (0, Pi.single a 1))
      (scalarPart _ _ ∘ₗ gens.symm.toLinearMap) (gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) where
  toIsKoszulAction := isKoszulAction_pairOf gens
  isConstant := isConstantMap_scalarPart h hc
  diff_sub_mem z k v hv := KnorrerPush.diff_sub_mem h z k hv
  sign_ext a v := LinearMap.congr_fun (h.sign_mul_pairOf _) v
  sign_int a v := LinearMap.congr_fun (h.sign_mul_pairOf _) v
  ext_rep a s v := by
    rw [(rep_pairOf h _ a v).1, smul_smul, ← Units.val_mul, entryWeight_mul]
  int_ext_rep a s v := by
    rw [(rep_pairOf h _ a _).2, (rep_pairOf h _ a _).1, map_smul, smul_smul, Units.mul_inv,
      one_smul]
  project_ext a v := scalarPart_pairOf _ v
  eq_zero v hv hv' := by
    obtain ⟨w, rfl⟩ := exists_one_tmul_eq (gens := gens) (v := v) fun y => by
      rw [pairOf_eq]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hv, smul_zero,
        Finset.sum_const_zero, add_zero]
      exact LinearMap.congr_fun (map_zero (pairOf gens)) v
    have e : w = 0 := by simpa [scalarPart_tmul] using hv'
    rw [e, TensorProduct.tmul_zero, map_zero]
  project_incl w := by simp [scalarPart_tmul]
  sign_incl w := by simp [h.sign_gens]
  rep_incl s w := by
    simp [h.rep_gens]
    rfl

variable (h : IsKoszulProduct gens)
  (hc : ∀ T ≠ ∅, ∀ (z : (upperSpace n).Point) v, scalarPart _ _ (gens.symm (P.diff T z.1 v)) =
    M.diff T z (scalarPart _ _ (gens.symm v)))

theorem mem_upperLocus_iff (z : ConfigPoint n 2) : z ∈ upperLocus n ↔ ∀ a, slicedEntry a z = 0 :=
  ⟨fun hz a => hz a.row_lt_col, fun hz i j hij => hz ⟨0, j, i, hij⟩⟩

/-- A map from a restriction to `M` is the part without generators of a map to the extension. -/
theorem exists_pullbackMap_comp_eq
    {N : MixedFactorization (configurationSpace n 2) (potential n)}
    (g : (upperInclusion n).pullbackObj N ⟶ M) : ∃ f : N ⟶ P,
      (upperInclusion n).pullbackMap f ≫ (isConstantMap_scalarPart h hc).hom = g :=
  (isKoszulExtension_pairOf h hc).exists_comp_hom isWeightedTranslation_slicedEntry
    (fun _ _ hab => slicedEntry_moveEntry_of_ne hab.symm) mem_upperLocus_iff (potential_mem n) g

include h hc in
/-- Every factorization with these generators is universal, whatever its corrections are with
generators. -/
theorem isUniversalProjection_scalarPart :
    IsUniversalProjection (upperInclusion n) P M (scalarPart _ _ ∘ₗ gens.symm.toLinearMap) :=
  (isKoszulExtension_pairOf h hc).isUniversalProjection isWeightedTranslation_slicedEntry
    (fun _ _ hab => slicedEntry_moveEntry_of_ne hab.symm) mem_upperLocus_iff (potential_mem n)

end FurtherNotions.KnorrerPush

end
