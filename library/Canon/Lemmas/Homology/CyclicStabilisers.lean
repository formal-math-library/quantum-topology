/-
Coinvariants of exact complexes whose vertices have cyclic stabilisers.
-/
import Canon.Lemmas.Homology.InvariantPrimitive

/-!
# Exact complexes with cyclic stabilisers

Let a group permute the bases of an exact chain complex of free abelian groups, freely in positive
degrees, and let the stabiliser of every basis element of degree zero be trivial or infinite cyclic.
Then every chain of degree three with boundary zero in the coinvariants is a boundary in the
coinvariants, since the second homology of an infinite cyclic group vanishes.

## Main results

* `EquivariantChain.exists_boundary_of_cyclic`.
-/

open Finsupp

namespace EquivariantChain

variable {G : Type*} [Group G]

/-- For an element whose powers act freely, affine difference equations have a solution. -/
theorem exists_smul_eq_smul_add {H A : Type*} [MulAction G H] [AddCommGroup A]
    [DistribMulAction G A] {γ : G} (hγ : ∀ (n : ℤ) (e : H), γ ^ n • e = e → n = 0) (η : A) :
    ∃ u : H → A, ∀ e, u (γ • e) = γ • u e + η := by
  obtain ⟨n, hn⟩ := exists_smul_eq_add hγ fun _ => (1 : ℤ)
  obtain ⟨w, hw⟩ := exists_smul_eq_add hγ fun e => γ ^ (-(n e + 1)) • η
  refine ⟨fun e => γ ^ n e • w e, fun e => ?_⟩
  dsimp only
  rw [hn, hw, smul_add, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul, add_comm (n e),
    zpow_one_add, mul_smul]

variable {S : ℕ → Type*} [∀ n, MulAction G (S n)] {d : ∀ n, S (n + 1) → S n →₀ ℤ}

/-- **Cycles of the coinvariants are boundaries.** In degree three the coinvariants of an exact
complex with a permuted basis have no homology if the action is free in positive degrees and the
stabilisers in degree zero are trivial or infinite cyclic. -/
theorem exists_boundary_of_cyclic (hd : ∀ n (g : G) s, d n (g • s) = mapDomain (g • ·) (d n s))
    (hdd : ∀ n s, linearCombination ℤ (d n) (d (n + 1) s) = 0)
    (hfree : ∀ n (g : G) (s : S (n + 1)), g • s = s → g = 1)
    (hexact : ∀ n (z : S (n + 1) →₀ ℤ), linearCombination ℤ (d n) z = 0 →
      ∃ u, linearCombination ℤ (d (n + 1)) u = z)
    (hsurj : ∀ s, ∃ u, linearCombination ℤ (d 0) u = single s 1)
    (hstab : ∀ s : S 0, ∃ γ : G, γ • s = s ∧ (γ = 1 ∨ ¬ IsOfFinOrder γ) ∧
      ∀ g : G, g • s = s → g ∈ Subgroup.zpowers γ)
    {c : S 3 →₀ ℤ} (hc : mapDomain (Quotient.mk'' : S 2 → MulAction.orbitRel.Quotient G (S 2))
      (linearCombination ℤ (d 2) c) = 0) :
    ∃ r, mapDomain (Quotient.mk'' : S 3 → MulAction.orbitRel.Quotient G (S 3))
      (c - linearCombination ℤ (d 3) r) = 0 := by
  let _ : ∀ n, DistribMulAction G (S n →₀ ℤ) := fun n => Finsupp.comapDistribMulAction
  have hsingle : ∀ {n} (g : G) (s : S n), g • single s (1 : ℤ) = single (g • s) 1 :=
    fun g s => mapDomain_single
  have hD : ∀ n (g : G) z, linearCombination ℤ (d n) (g • z) = g • linearCombination ℤ (d n) z :=
    fun n g z => linearCombination_mapDomain_smul (d n) (hd n) g z
  have hDD : ∀ n z, linearCombination ℤ (d n) (linearCombination ℤ (d (n + 1)) z) = 0 := by
    intro n z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single s m => rw [linearCombination_single, map_smul, hdd, smul_zero]
  have hcomp : ∀ {n m} (f : S n → S (m + 1) →₀ ℤ) z,
      linearCombination ℤ (d m) (linearCombination ℤ f z) =
        linearCombination ℤ (fun s => linearCombination ℤ (d m) (f s)) z :=
    fun f z => apply_linearCombination ℤ _ f z
  have hsmul : ∀ {n m} (g : G) (f : S n → S m →₀ ℤ) z,
      linearCombination ℤ (fun s => g • f s) z = g • linearCombination ℤ f z := fun g f z =>
    (apply_linearCombination ℤ (DistribSMul.toAddMonoidHom _ g).toIntLinearMap f z).symm
  have hid : ∀ {n} (z : S n →₀ ℤ), linearCombination ℤ (fun s => single s (1 : ℤ)) z = z :=
    fun z => by simp [linearCombination_apply]
  -- paths from the vertices to the edges, with their differences
  let act : MulAction G ((S 1 → S 1 →₀ ℤ) × (S 1 → S 1 → S 2 →₀ ℤ)) :=
    { smul := fun g w => (fun e => g • w.1 (g⁻¹ • e), fun e e' => g • w.2 (g⁻¹ • e) (g⁻¹ • e'))
      one_smul := fun w => by
        refine Prod.ext (funext fun e => ?_) (funext fun e => funext fun e' => ?_)
        · show (1 : G) • w.1 ((1 : G)⁻¹ • e) = _
          simp
        · show (1 : G) • w.2 ((1 : G)⁻¹ • e) ((1 : G)⁻¹ • e') = _
          simp
      mul_smul := fun g h w => by
        refine Prod.ext (funext fun e => ?_) (funext fun e => funext fun e' => ?_)
        · show (g * h) • w.1 ((g * h)⁻¹ • e) = g • h • w.1 (h⁻¹ • g⁻¹ • e)
          simp [mul_smul]
        · show (g * h) • w.2 ((g * h)⁻¹ • e) ((g * h)⁻¹ • e') =
            g • h • w.2 (h⁻¹ • g⁻¹ • e) (h⁻¹ • g⁻¹ • e')
          simp [mul_smul] }
  obtain ⟨W, hW, hWP⟩ := exists_equivariant_section (G := G) (X := S 0)
    (Y := (S 1 → S 1 →₀ ℤ) × (S 1 → S 1 → S 2 →₀ ℤ))
    (fun s w => (∀ e, linearCombination ℤ (d 0) (w.1 e) = single s 1) ∧
      (∀ e e', linearCombination ℤ (d 1) (w.2 e e') = w.1 e - w.1 e') ∧
      ∀ e e' e'', w.2 e e' + w.2 e' e'' = w.2 e e'')
    (fun g s w ⟨h₀, h₁, h₂⟩ => ⟨fun e => (hD 0 g _).trans (by rw [h₀, hsingle]),
      fun e e' => (hD 1 g _).trans (by rw [h₁, smul_sub]; rfl),
      fun e e' e'' => (smul_add g _ _).symm.trans (congrArg (g • ·) (h₂ _ _ _))⟩)
    fun s => by
      obtain ⟨γ, hγs, hγ, hcyc⟩ := hstab s
      obtain ⟨b, hb⟩ := hsurj s
      obtain ⟨η, u, hη, hu⟩ : ∃ (η : S 2 →₀ ℤ) (u : S 1 → S 2 →₀ ℤ),
          linearCombination ℤ (d 1) η = γ • b - b ∧ ∀ e, u (γ • e) = γ • u e + η := by
        rcases hγ with rfl | hγ
        · exact ⟨0, 0, by simp, fun e => by simp⟩
        · obtain ⟨η, hη⟩ := hexact 0 (γ • b - b) (by
            rw [map_sub, hD, hb, hsingle, hγs, sub_self])
          obtain ⟨u, hu⟩ := exists_smul_eq_smul_add (γ := γ) (fun n (e : S 1) he => by
            by_contra hn
            exact hγ (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, hfree 0 _ e he⟩)) η
          exact ⟨η, u, hη, hu⟩
      refine ⟨(fun e => b + linearCombination ℤ (d 1) (u e), fun e e' => u e - u e'),
        ⟨fun e => by rw [map_add, hb, hDD, add_zero], fun e e' => by
          rw [map_sub, add_sub_add_left_eq_sub], fun e e' e'' => sub_add_sub_cancel _ _ _⟩,
        fun g hg => ?_⟩
      refine (Subgroup.zpowers_le (H := MulAction.stabilizer G _)).2 ?_ (hcyc g hg)
      refine Prod.ext (funext fun e => ?_) (funext fun e => funext fun e' => ?_)
      · obtain ⟨e, rfl⟩ : ∃ e', γ • e' = e := ⟨γ⁻¹ • e, smul_inv_smul γ e⟩
        show γ • (b + linearCombination ℤ (d 1) (u (γ⁻¹ • γ • e))) =
          b + linearCombination ℤ (d 1) (u (γ • e))
        rw [inv_smul_smul, hu, map_add, hη, hD, smul_add, add_comm _ (γ • b - b), ← add_assoc,
          add_sub_cancel]
      · obtain ⟨e, rfl⟩ : ∃ e', γ • e' = e := ⟨γ⁻¹ • e, smul_inv_smul γ e⟩
        obtain ⟨e', rfl⟩ : ∃ e'', γ • e'' = e' := ⟨γ⁻¹ • e', smul_inv_smul γ e'⟩
        show γ • (u (γ⁻¹ • γ • e) - u (γ⁻¹ • γ • e')) = u (γ • e) - u (γ • e')
        rw [inv_smul_smul, inv_smul_smul, hu, hu, smul_sub, add_sub_add_right_eq_sub]
  have hφ : ∀ (g : G) s e, (W (g • s)).1 (g • e) = g • (W s).1 e := fun g s e => by
    rw [hW]
    exact congrArg (fun x => g • (W s).1 x) (inv_smul_smul g e)
  have hΔ : ∀ (g : G) s e e', (W (g • s)).2 (g • e) (g • e') = g • (W s).2 e e' := by
    intro g s e e'
    rw [hW]
    exact congrArg₂ (fun x y => g • (W s).2 x y) (inv_smul_smul g e) (inv_smul_smul g e')
  -- an equivariant chain for each edge
  obtain ⟨L, hL, hL'⟩ := exists_equivariant_section (G := G) (X := S 1) (Y := S 2 →₀ ℤ)
    (fun e x => linearCombination ℤ (d 1) x =
      single e 1 - linearCombination ℤ (fun s => (W s).1 e) (d 0 e))
    (fun g e x hx => by
      rw [hD, hx, smul_sub, hsingle, hd, linearCombination_mapDomain, ← hsmul]
      exact congrArg (fun f => single (g • e) 1 - linearCombination ℤ f (d 0 e))
        (funext fun s => (hφ g s e).symm))
    fun e => by
      obtain ⟨x, hx⟩ := hexact 0 (single e 1 - linearCombination ℤ (fun s => (W s).1 e) (d 0 e)) (by
        simp only [map_sub, linearCombination_single, one_smul, hcomp, (hWP _).1, hid, sub_self])
      exact ⟨x, hx, fun g hg => by rw [hfree 0 g e hg, one_smul]⟩
  have hne : ∀ _ : S 0, Nonempty (S 1) := fun s => by
    obtain ⟨u, hu⟩ := hsurj s
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Subsingleton.elim u 0, map_zero, eq_comm, single_eq_zero] at hu
    exact one_ne_zero hu
  let e₀ : S 0 → S 1 := fun s => (hne s).some
  let J : S 1 → S 2 →₀ ℤ := fun e => L e + linearCombination ℤ (fun s => (W s).2 e (e₀ s)) (d 0 e)
  have hJ : ∀ z, linearCombination ℤ (d 0) z = 0 →
      linearCombination ℤ (d 1) (linearCombination ℤ J z) = z := fun z hz => by
    have h : ∀ z, linearCombination ℤ (d 1) (linearCombination ℤ J z) =
        z - linearCombination ℤ (fun s => (W s).1 (e₀ s)) (linearCombination ℤ (d 0) z) := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, ha, hb]
        abel
      | single e m =>
        have h : linearCombination ℤ (fun s => (W s).1 e - (W s).1 (e₀ s)) (d 0 e) =
            linearCombination ℤ (fun s => (W s).1 e) (d 0 e) -
              linearCombination ℤ (fun s => (W s).1 (e₀ s)) (d 0 e) := by
          simp only [linearCombination_apply, smul_sub, Finsupp.sum_sub]
        simp only [linearCombination_single, map_smul, J, map_add, hL', hcomp, (hWP _).2.1, h,
          sub_add_sub_cancel, smul_sub, smul_single_one]
    rw [h, hz, map_zero, sub_zero]
  have hJg : ∀ (g : G) z, linearCombination ℤ (d 0) z = 0 →
      linearCombination ℤ J (g • z) = g • linearCombination ℤ J z := fun g z hz => by
    have h : linearCombination ℤ J (g • z) = g • linearCombination ℤ J z + linearCombination ℤ
        (fun s => (W (g • s)).2 (g • e₀ s) (e₀ (g • s))) (linearCombination ℤ (d 0) z) := by
      clear hz
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, smul_add, ha, hb]
        abel
      | single e m =>
        have h : J (g • e) = g • J e + linearCombination ℤ
            (fun s => (W (g • s)).2 (g • e₀ s) (e₀ (g • s))) (d 0 e) := by
          simp only [J, hL, hd, linearCombination_mapDomain, smul_add, ← hsmul, ← hΔ]
          rw [add_assoc]
          simp only [linearCombination_apply, ← Finsupp.sum_add, ← smul_add, (hWP _).2.2]
          rfl
        rw [show g • single e m = single (g • e) m from mapDomain_single, linearCombination_single,
          linearCombination_single, linearCombination_single, h, smul_add, smul_comm g m,
          ← map_smul (linearCombination ℤ _) m]
    rw [h, hz, map_zero, add_zero]
  obtain ⟨a, ha, ha'⟩ := exists_equivariant_section (G := G) (X := S 2) (Y := S 3 →₀ ℤ)
    (fun σ x => linearCombination ℤ (d 2) x = single σ 1 - linearCombination ℤ J (d 1 σ))
    (fun g σ x hx => by
      rw [hD, hx, smul_sub, hsingle, hd, ← hJg g _ (hdd 0 σ)]
      rfl)
    fun σ => by
      obtain ⟨x, hx⟩ := hexact 1 (single σ 1 - linearCombination ℤ J (d 1 σ)) (by
        rw [map_sub, linearCombination_single, one_smul, hJ _ (hdd 0 σ), sub_self])
      exact ⟨x, hx, fun g hg => by rw [hfree 1 g σ hg, one_smul]⟩
  have haJ : ∀ z, linearCombination ℤ (d 2) (linearCombination ℤ a z) =
      z - linearCombination ℤ J (linearCombination ℤ (d 1) z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | single σ m =>
      simp only [linearCombination_single, map_smul, ha', smul_sub, smul_single_one]
  obtain ⟨r, hr⟩ := hexact 2 (c - linearCombination ℤ a (linearCombination ℤ (d 2) c)) (by
    rw [map_sub, haJ, hDD, map_zero, sub_zero, sub_self])
  refine ⟨r, ?_⟩
  rw [hr, sub_sub_cancel, ← lmapDomain_apply ℤ ℤ, show lmapDomain ℤ ℤ (Quotient.mk'' :
    S 3 → MulAction.orbitRel.Quotient G (S 3)) (linearCombination ℤ a _) = _ from
      apply_linearCombination ℤ _ _ _]
  refine linearCombination_eq_zero_of_mapDomain_eq_zero _ (fun g σ => ?_) hc
  simp only [Function.comp_apply, ha]
  induction a σ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single τ m =>
    rw [show g • single τ m = single (g • τ) m from mapDomain_single, lmapDomain_apply,
      lmapDomain_apply, mapDomain_single, mapDomain_single]
    exact congrArg (single · m) (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))

end EquivariantChain
