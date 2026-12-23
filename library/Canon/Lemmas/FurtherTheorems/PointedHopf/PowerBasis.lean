import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Structure.Spanning
import Canon.Lemmas.FurtherTheorems.PointedHopf.Components
import Canon.Lemmas.FurtherTheorems.PointedHopf.SkewCommuting

/-!
# The powers of the root vectors commute up to scalars

In an algebra with the group, the generators and the relations of a linking, the powers of the root
vectors of the positive components commute with each other and with the group up to scalars.  When
the algebra is the universal one, the ordered monomials in these powers are linearly independent
over the group, for every order of the positive roots.

## Main statements

* `PositiveComponents.isSkewCommuting_rootPower`: the relations.
* `PositiveComponents.linearIndependent_skewMonomial`: the independence.
-/

noncomputable section

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

/-- Products of powers of elements that commute up to nonzero scalars, in two orders. -/
theorem exists_prod_map_perm {k E σ : Type*} [Field k] [Ring E] [Algebra k E] {z : σ → E}
    (h : ∀ r s, ∃ c : kˣ, z r * z s = (c : k) • (z s * z r)) (p : σ → ℕ) {L L' : List σ}
    (hL : L.Perm L') : ∃ b : kˣ,
      (L.map fun r => z r ^ p r).prod = (b : k) • (L'.map fun r => z r ^ p r).prod := by
  induction hL with
  | nil => exact ⟨1, by simp⟩
  | cons r _ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, by rw [List.map_cons, List.prod_cons, hb, mul_smul_comm, List.map_cons,
      List.prod_cons]⟩
  | swap r s L =>
    obtain ⟨c, hc⟩ := h r s
    have h1 : z s * z r ^ p r = ((c⁻¹ ^ p r : kˣ) : k) • (z r ^ p r * z s) := by
      rw [exists_pow_mul hc, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        inv_mul_cancel, Units.val_one, one_smul]
    refine ⟨(c⁻¹ ^ p r) ^ p s, ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [exists_pow_mul h1, smul_mul_assoc, ← Units.val_pow_eq_pow_val]
  | trans _ _ ih ih' =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := ih'
    exact ⟨b * b', by rw [hb, hb', smul_smul, Units.val_mul]⟩

namespace PositiveComponents

variable {k ι Γ : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ] {D : Datum k Γ ι}
  (C : PositiveComponents D)

/-- The degree of a power of a root vector. -/
def powerDeg (r : C.Position) (i : ι) : ℕ := (C.part r.1).l * C.rootDeg r i

/-- The degree of a power as the weight of its exponent. -/
theorem sum_single_mul_rootDeg (r : C.Position) (i : ι) :
    ∑ s, (Pi.single r (C.part r.1).l : C.Position → ℕ) s * C.rootDeg s i = C.powerDeg r i := by
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_mul]) (by simp),
    Pi.single_eq_same, powerDeg]

/-- A scaling on a power. -/
theorem scaleHom_rootPower (c : ι → k) (r : C.Position) :
    scaleHom c (C.rootPower r) = (∏ i, c i ^ C.powerDeg r i) • C.rootPower r := by
  rw [rootPower, ← C.monomial_single, C.scaleHom_monomial]
  simp only [sum_single_mul_rootDeg]

variable {C} {lam : ι → ι → k} {hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1} {A : Type*}
  [Ring A] [Algebra k A] {K : Γ →* A} {x : ι → A}
  (hx : (C.linking lam hlam).IsRealisation C.bound K x)
include hx

/-- The group acts on the powers by characters. -/
theorem group_mul_rootPower (a : Γ) (r : C.Position) : K a * lift k x (C.rootPower r) =
    ((∏ i, D.χ i ^ C.powerDeg r i : Γ →* kˣ) a : k) • (lift k x (C.rootPower r) * K a) := by
  rw [hx.K_mul_lift, scaleHom_rootPower, map_smul, smul_mul_assoc]
  congr 1
  simp [MonoidHom.finsetProd_apply]

/-- The powers commute with polynomials in the generators up to scalings. -/
theorem rootPower_mul_lift (r : C.Position) (u : FreeAlgebra k ι) :
    lift k x (C.rootPower r) * lift k x u =
      lift k x (scaleHom (fun i => (D.χ i (∏ a, D.g a ^ C.powerDeg r a) : k)) u) *
        lift k x (C.rootPower r) := by
  have h := congrArg hx.toHom ((C.rootPowers lam hlam).lift_Z_mul_lift C.comp_lt_bound r u)
  rw [map_mul, map_mul, hx.toHom_lift_gen, hx.toHom_lift_gen, hx.toHom_lift_gen] at h
  have e : (C.rootPowers lam hlam).scalar r =
      fun i => ((D.χ i (∏ a, D.g a ^ C.powerDeg r a) : kˣ) : k) := funext fun i => by
    rw [Linking.RootPowers.scalar, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact congrArg (_ ^ ·) (C.sum_single_mul_rootDeg r a)
  rw [e] at h
  exact h

/-- The powers commute up to scalars. -/
theorem rootPower_mul_rootPower (r s : C.Position) :
    lift k x (C.rootPower r) * lift k x (C.rootPower s) =
      ((∏ i, D.χ i ^ C.powerDeg s i : Γ →* kˣ) (∏ i, D.g i ^ C.powerDeg r i) : k) •
        (lift k x (C.rootPower s) * lift k x (C.rootPower r)) := by
  rw [rootPower_mul_lift hx, scaleHom_rootPower, map_smul, smul_mul_assoc]
  congr 1
  simp only [MonoidHom.finsetProd_apply, MonoidHom.pow_apply, Units.coe_prod,
    Units.val_pow_eq_pow_val]

/-- **The powers commute with each other and with the group up to scalars.** -/
theorem isSkewCommuting_rootPower {m : ℕ} (σ : Fin m ≃ C.Position) :
    IsSkewCommuting (fun r s => ((∏ i, D.χ i ^ C.powerDeg (σ s) i : Γ →* kˣ)
        (∏ i, D.g i ^ C.powerDeg (σ r) i) : k))
      (fun r a => ((∏ i, D.χ i ^ C.powerDeg (σ r) i : Γ →* kˣ) a : k)) K
      fun r => lift k x (C.rootPower (σ r)) :=
  ⟨fun a r => group_mul_rootPower hx a (σ r), fun r s => rootPower_mul_rootPower hx (σ r) (σ s)⟩

omit hx in
/-- The product of the monomials of the components as an ordered product of root vectors. -/
theorem exists_lift_word_eq (x : ι → A) {n : ℕ} (hn : n ≤ C.bound) : ∃ L : List C.Position,
    L.Nodup ∧ (∀ r, r ∈ L ↔ (r.1 : ℕ) < n) ∧ ∀ α : C.Position → ℕ,
      lift k x ((C.componentBases lam hlam).word n α) =
        (L.map fun r => lift k x (C.rootVec r) ^ α r).prod := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, fun α => by simp [Linking.ComponentBases.word]⟩
  | succ n ih =>
    obtain ⟨L, hL, hmem, h⟩ := ih (by omega)
    refine ⟨(List.finRange (C.part n).w.length).map (Sigma.mk (⟨n, hn⟩ : Fin C.bound)) ++ L,
      List.nodup_append.2 ⟨?_, hL, ?_⟩, fun r => ?_, fun α => ?_⟩
    · exact (List.nodup_finRange _).map sigma_mk_injective
    · rintro a ha b hb rfl
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
      exact lt_irrefl n ((hmem _).1 hb)
    · obtain ⟨⟨m, hm⟩, r⟩ := r
      rw [List.mem_append, hmem, List.mem_map, Nat.lt_succ_iff, le_iff_eq_or_lt]
      refine or_congr_left ⟨?_, ?_⟩
      · rintro ⟨s, -, e⟩
        exact congrArg (fun t : C.Position => (t.1 : ℕ)) e.symm
      · rintro rfl
        exact ⟨r, List.mem_finRange _, rfl⟩
    · rw [Linking.ComponentBases.word, map_mul, h, List.map_append, List.prod_append]
      congr 1
      let β : C.ExpOf n := ⟨(C.componentBases lam hlam).partOf n α, fun r hr => if_neg hr⟩
      refine (congrArg _ (C.monomial_eq_incl β)).trans ?_
      rw [PositiveDatum.monomial, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
        List.map_map, ← List.ofFn_eq_map]
      refine congrArg (fun f => (List.ofFn f).prod) (funext fun r => ?_)
      have e : C.expHom n β r = α ⟨⟨n, hn⟩, r⟩ := (dif_pos hn).trans (if_pos rfl)
      simp only [Function.comp_apply, map_pow, e]
      rfl

/-- **The ordered monomials in the powers are linearly independent over the group**, for every order
of the positive roots. -/
theorem linearIndependent_skewMonomial (hinj : Function.Injective hx.toHom) {m : ℕ}
    (σ : Fin m ≃ C.Position) :
    LinearIndependent k (skewMonomial K fun r => lift k x (C.rootPower (σ r))) := by
  obtain ⟨L, hL, hmem, h⟩ := exists_lift_word_eq (lam := lam) (hlam := hlam) x le_rfl
  let P := C.componentBases lam hlam
  have hperm : ((List.finRange m).map σ).Perm L := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map σ.injective) hL).2 fun r => ?_
    simpa [hmem] using σ.surjective r
  have hcomm : ∀ r s, ∃ c : kˣ, lift k x (C.rootPower r) * lift k x (C.rootPower s) =
      (c : k) • (lift k x (C.rootPower s) * lift k x (C.rootPower r)) :=
    fun r s => ⟨_, rootPower_mul_rootPower hx r s⟩
  choose b hb using fun q : C.Position → ℕ => exists_prod_map_perm hcomm q hperm
  let f : (Fin m → ℕ) × Γ → P.ExpBelow C.bound × Γ := fun p =>
    (⟨fun r => (C.part r.1).l * p.1 (σ.symm r), fun r hr => absurd r.1.2 hr.not_gt⟩, p.2)
  have hf : Function.Injective f := fun p p' e => by
    have e1 := congrArg (fun y => (y.1 : C.Position → ℕ)) e
    refine Prod.ext (funext fun r => ?_) (congrArg (fun y => y.2) e)
    simpa [f, (Nat.zero_lt_of_lt (C.part (σ r).1).one_lt).ne'] using congrFun e1 (σ r)
  have hli := ((P.linkedBasis C.bound).linearIndependent.map' hx.toHom.toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)).comp f hf
  have e : (skewMonomial K fun r => lift k x (C.rootPower (σ r))) =
      (fun p : (Fin m → ℕ) × Γ => b (p.1 ∘ σ.symm)) •
        ((hx.toHom.toLinearMap ∘ P.linkedBasis C.bound) ∘ f) := by
    funext p
    have h1 := hb (p.1 ∘ σ.symm)
    rw [List.map_map, ← List.ofFn_eq_map] at h1
    have h2 : hx.toHom (P.linkedBasis C.bound (f p)) = (L.map fun r =>
        lift k x (C.rootPower r) ^ (p.1 ∘ σ.symm) r).prod * K p.2 := by
      rw [Linking.ComponentBases.linkedBasis_apply, map_mul, hx.toHom_lift_gen, hx.toHom_group]
      refine congrArg (· * _)
        ((h _).trans (congrArg (fun y => (L.map y).prod) (funext fun r => ?_)))
      rw [rootPower, map_pow, ← pow_mul]
      rfl
    refine Eq.trans ?_ (congrArg (b (p.1 ∘ σ.symm) • ·) h2.symm)
    rw [Units.smul_def, ← smul_mul_assoc, ← h1]
    simp [skewMonomial, Function.comp_def]
  rw [e]
  exact hli.units_smul _

end PositiveComponents

end FurtherTheorems.PointedHopf
