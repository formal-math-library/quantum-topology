import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Coinduced

/-!
# The strict form of a factorization

A field of operators on a space pulls back along the orbit map `u ↦ u z` of each point `z` to the
unipotent radical.  The total operators of these pull-backs are the differential of a factorization
that commutes with the whole group and so needs no corrections: its strict form.

## Main definitions

* `FurtherTheory.EquivariantSplitting.strictDiff`: the differential of the strict form.

## Main results

* `FurtherTheory.EquivariantSplitting.strictDiff_smul`: it commutes with the group.
* `FurtherTheory.EquivariantSplitting.strictDiff_strictDiff`: its square is the potential.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {σ : W →ₗ[ℂ] W}

/-- The orbit maps are regular in both variables. -/
theorem orbit_mem_prodRing {a : S.Point → ℂ} (ha : a ∈ S.ring) :
    (fun p : S.Point × unipotents G n ℓ => a (p.2.1 • p.1)) ∈
      prodRing S.ring (unipotentRing G n ℓ) :=
  comp_prodMk_mem (α := fun p : S.Point × unipotents G n ℓ => p.2.1) (β := Prod.fst)
    (fun _ hb => snd_mem_prodRing (restrict_mem_unipotentRing hb)) (fun _ hb => fst_mem_prodRing hb)
    (S.regular_smul a ha)

theorem orbit_mem_unipotentRing {a : S.Point → ℂ} (ha : a ∈ S.ring) (z : S.Point) :
    (fun u : unipotents G n ℓ => a (u.1 • z)) ∈ unipotentRing G n ℓ :=
  section_mem_of_mem_prodRing (orbit_mem_prodRing ha) z

/-- The pull-back of a field of operators along the orbit map of a point. -/
def orbitField (d : S.Field W W) (z : S.Point) :
    (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).Field W W :=
  fun T u => d T (u.1 • z)

theorem orbitField_regular {d : S.Field W W}
    (hd : ∀ T w, (fun z => d T z w) ∈ regularMaps S.ring W) (z : S.Point) (T : Finset (Root n ℓ))
    (w : W) : (fun u => orbitField d z T u w) ∈
      regularMaps (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).ring W :=
  comp_mem_regularMaps (fun u : unipotents G n ℓ => u.1 • z)
    (fun _ ha => orbit_mem_unipotentRing ha z) (hd T w)

/-- The differential of the strict form at a point: the total operator of the pull-back to the
unipotent radical. -/
def strictDiff (hρ : IsRationalRep R₀ ρ) (σ : W →ₗ[ℂ] W) {d : S.Field W W}
    (hd : ∀ T w, (fun z => d T z w) ∈ regularMaps S.ring W) (z : S.Point) :
    Module.End ℂ ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :=
  totalC hρ σ (orbitField_regular hd z)

section

variable {Γ : Subgroup (StrongGroup G n ℓ)} (h : IsParityRep R₀ ρ σ) {d : S.Field W W}
  (hd : IsHomogeneousFor S Γ ρ σ ρ σ 1 d)

theorem strictDiff_regular
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    (fun z => strictDiff h.rational σ hd.regular z m) ∈
      regularMaps S.ring ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) := by
  classical
  induction m using cochains_induction with
  | const w =>
    simp only [strictDiff, totalC_apply]
    refine add_mem (const_mem_regularMaps _) (codRestrict_mem_regularMaps
      (U := (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) (f := fun z =>
        (actC σ σ _ (orbitField_regular hd.regular z) (constC w)).1) ?_ _)
    have e : (fun z => (actC σ σ _ (orbitField_regular hd.regular z) (constC w)).1) =
        ∑ T : Finset (Root n ℓ), fun z => LinearMap.single ℂ
          (fun _ : Finset (Root n ℓ) => unipotents G n ℓ → W) T fun u => d T (u.1 • z) w := by
      funext z T
      rw [coe_actC_constC, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single T]
      · simp [orbitField]
      · intro U _ hU
        simp [Pi.single_eq_of_ne hU.symm]
      · exact fun hT => absurd (Finset.mem_univ T) hT
    rw [e]
    refine Submodule.sum_mem _ fun T _ => linearMap_comp_mem_regularMaps _
      (curry_vec_mem_regularMaps (R := S.ring) (R' := unipotentRing G n ℓ)
        (f := fun p => d T (p.2.1 • p.1) w) ?_)
    exact comp_mem_regularMaps (fun p : S.Point × unipotents G n ℓ => p.2.1 • p.1)
      (fun _ ha => orbit_mem_prodRing ha) (hd.regular T w)
  | add m m' hm hm' =>
    simp_rw [map_add]
    exact add_mem hm hm'
  | mul g m hm =>
    have e : ∀ z, strictDiff h.rational σ hd.regular z (mulC g m) =
        gradC g m + mulC g (strictDiff h.rational σ hd.regular z m) := fun z =>
      totalC_mulC h.rational h.sign_sign _ (fun T u w => hd.parity T _ w) g m
    simp_rw [e]
    exact add_mem (const_mem_regularMaps _) (linearMap_comp_mem_regularMaps (mulC g) hm)
  | ext a m hm =>
    have e : ∀ z, strictDiff h.rational σ hd.regular z (extC a m) =
        bracketC a m - extC a (strictDiff h.rational σ hd.regular z m) := fun z =>
      totalC_extC h.rational h.sign_sign _ (fun T u w => hd.parity T _ w) a m
    simp_rw [e]
    exact sub_mem (const_mem_regularMaps _) (linearMap_comp_mem_regularMaps (extC a) hm)

theorem strictDiff_signC (z : S.Point)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    strictDiff h.rational σ hd.regular z (signC σ m) =
      -signC σ (strictDiff h.rational σ hd.regular z m) :=
  totalC_signC h _ (fun T _ w => hd.parity T _ w) m

/-- The differential of the strict form commutes with the group, up to its weight. -/
theorem strictDiff_smul (g : EquivGroup G n ℓ) (hg : torusPart g ∈ Γ) (z : S.Point)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    strictDiff h.rational σ hd.regular (g • z) (coindRep S.isAlgebraic ρ g m) =
      (g.2.2.2 : ℂ) • coindRep S.isAlgebraic ρ g (strictDiff h.rational σ hd.regular z m) := by
  rw [strictDiff, strictDiff, totalC_apply, totalC_apply, map_add, smul_add,
    ceC_coindRep S.isAlgebraic h.rational]
  refine congrArg _ (Subtype.ext ?_)
  refine act_pullForm (S := unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic)
    (Q := unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic) (f := orbitField d z)
    (f' := orbitField d (g • z)) (φ := fun u : unipotents G n ℓ => rightMove g u)
    (b := (g.2.2.2 : ℂ)) (κ := fun a => (rootWeight G a (torusPart g) : ℂ))
    (h.sign_rep (torusProj g)) (h.sign_rep (torusProj g)) (fun T u w => ?_) m.1
  have e : u.1 • g • z = torusProj g • (rightMove g u).1 • z := by
    rw [coe_rightMove, ← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul, mul_assoc,
      mul_inv_cancel_left]
  show d T (u.1 • g • z) (ρ (torusProj g) w) = _ • ρ (torusProj g) (d T _ w)
  rw [e]
  refine (hd.equivariant _ hg T _ w).trans ?_
  rw [monomialWeight, MonoidHom.finsetProd_apply, Units.coe_prod, zpow_one, mul_comm]
  rfl

/-! ### The square -/

/-- The pull-back of cochains along the orbit map of a point. -/
def orbitPull (z : S.Point) :
    S.cochains W →ₗ[ℂ] (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W :=
  (pullForm (fun _ => 1) (fun u : unipotents G n ℓ => u.1 • z) LinearMap.id).restrict
    fun _ hm => pullForm_mem_cochains (S := S) (Q := unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic)
      (fun _ ha => orbit_mem_unipotentRing ha z) _ _ hm

theorem coe_orbitPull (z : S.Point) (m : S.cochains W) :
    (orbitPull z m).1 = fun T (u : unipotents G n ℓ) => m.1 T (u.1 • z) :=
  funext fun T => funext fun u => by
    show (∏ a ∈ T, (1 : ℂ)) • m.1 T (u.1 • z) = _
    simp

theorem strictDiff_orbitPull (z : S.Point) (m : S.cochains W) :
    strictDiff h.rational σ hd.regular z (orbitPull z m) =
      orbitPull z (totalC h.rational σ hd.regular m) := by
  have hz : ∀ (a : Root n ℓ) (t : ℂ) (u : unipotents G n ℓ),
      (leftMove (rootSubgroup a t) u).1 • z = rootSubgroup (G := G) a (1 * t) • u.1 • z := by
    intro a t u
    rw [coe_leftMove_rootSubgroup, one_mul, SemigroupAction.mul_smul]
  have h₁ := pullForm_ceOn (S := S) (Q := unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic)
    (c := 1) (θ := fun _ => 1) (κ := fun _ => 1) (φ := fun u : unipotents G n ℓ => u.1 • z)
    (L := LinearMap.id) h.rational h.rational (fun _ ha => orbit_mem_unipotentRing ha z)
    (fun _ => (one_mul _).symm) (fun _ _ _ _ => rfl) hz (fun a t w => by simp) Finset.univ m.2
  have h₂ := act_pullForm (S := S) (Q := unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic)
    (σ := σ) (σ' := σ) (σ₁ := σ) (σ₂ := σ) (f := d) (f' := orbitField d z)
    (φ := fun u : unipotents G n ℓ => u.1 • z) (b := 1) (κ := fun _ => 1) (L := LinearMap.id)
    (L' := LinearMap.id) (fun _ => rfl) (fun _ => rfl) (fun T u w => by simp [orbitField]) m.1
  rw [one_smul] at h₁ h₂
  refine Subtype.ext ((congrArg₂ (· + ·) h₁.symm h₂).trans ?_)
  exact (map_add (pullForm _ _ _) _ _).symm

variable {F : S.Point → ℂ} (hF : ∀ m : S.cochains W,
  (totalC h.rational σ hd.regular (totalC h.rational σ hd.regular m)).1 = fun T z => F z • m.1 T z)
include hF

/-- The potential is regular. -/
theorem potential_mem_ring [Nontrivial W] : F ∈ S.ring := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ W, φ w ≠ 0 := by
    by_contra! h
    exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ w).1 h)
  have e := linearMap_comp_mem_regularMaps φ
    ((totalC h.rational σ hd.regular (totalC h.rational σ hd.regular (constC w))).2 ∅)
  rw [hF] at e
  have := S.ring.smul_mem (regularMaps_complex.1 e) (φ w)⁻¹
  convert this using 1
  funext z
  simp only [coe_constC, Forms.single_apply_self, map_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The potential is killed by the unipotent radical. -/
theorem lieC_potential [Nontrivial W] (a : Root n ℓ) :
    lieC a ⟨F, potential_mem_ring h hd hF⟩ = 0 := by
  set F' : S.ring := ⟨F, potential_mem_ring h hd hF⟩ with hF'
  have hsq : ∀ m : S.cochains W,
      totalC h.rational σ hd.regular (totalC h.rational σ hd.regular m) = mulC F' m := fun m =>
    Subtype.ext (hF m)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have e : gradC F' (constC w : S.cochains W) = 0 := by
    have h₁ := totalC_mulC h.rational h.sign_sign hd.regular hd.parity F' (constC w)
    rw [← hsq, ← hsq] at h₁
    exact add_eq_right.1 h₁.symm
  refine Subtype.ext (funext fun z => ?_)
  have h₂ := congrFun (congrFun (congrArg Subtype.val e) {a}) z
  rw [gradC_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single a] at h₂
  · rw [coe_extC, ext_coeff, if_pos (Finset.mem_singleton_self a)] at h₂
    simpa [Forms.single, hw] using h₂
  · intro b _ hb
    rw [coe_extC, ext_coeff, if_neg (by simpa using hb)]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The potential is invariant under the unipotent radical. -/
theorem potential_smul [Nontrivial W] (u : unipotents G n ℓ) (z : S.Point) : F (u.1 • z) = F z := by
  set g : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).ring :=
    ⟨fun u => F (u.1 • z), orbit_mem_unipotentRing (potential_mem_ring h hd hF) z⟩ with hg
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hlie : ∀ a, lieC a g = 0 := by
    intro a
    refine Subtype.ext ?_
    have h₁ := lie_pullForm (S := S) (Q := unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic)
      (ρ := (1 : Representation ℂ (EquivGroup G n ℓ) ℂ))
      (ρ' := (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)) isRationalRep_trivial
      (φ := fun u : unipotents G n ℓ => u.1 • z) (L := LinearMap.id) a 1
      (fun t (u : unipotents G n ℓ) => by
        show (leftMove (rootSubgroup a t) u).1 • z = rootSubgroup (G := G) a (1 * t) • u.1 • z
        rw [coe_leftMove_rootSubgroup, one_mul, SemigroupAction.mul_smul]) (fun _ _ => rfl)
      (regularMaps_complex.2 (potential_mem_ring h hd hF))
    refine h₁.trans (funext fun u => ?_)
    have h₂ := congrFun (congrArg Subtype.val (lieC_potential h hd hF a)) (u.1 • z)
    rw [one_smul]
    exact h₂
  have e : mulC g (orbitC S.isAlgebraic h.rational w) =
      F z • orbitC S.isAlgebraic h.rational w := by
    refine (bijective_coneEnd h.rational).1 ?_
    rw [map_smul, coneEnd_apply, coneEnd_apply, cartanC_mulC, cartanC_orbitC, map_zero,
      valueC_orbitC]
    have hv : valueC S.isAlgebraic (mulC g (orbitC S.isAlgebraic h.rational w)) = F z • w := by
      rw [valueC_apply, coe_mulC, ← valueC_apply, valueC_orbitC]
      exact congrArg (fun y => F y • w) (one_smul _ z)
    have h0 : ∑ a, coneField S.isAlgebraic a * lieC a g = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hlie, mul_zero]
    rw [hv, h0, map_smul, add_zero, zero_add]
    exact add_eq_right.2 (Subtype.ext (funext fun T => funext fun u => zero_smul ℂ _))
  have e' := congrFun (congrFun (congrArg Subtype.val e) ∅) u
  rw [coe_mulC, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, coe_orbitC,
    Forms.single_apply_self] at e'
  refine smul_left_injective ℂ (fun h₀ : ρ u.1 w = 0 => hw ?_) e'
  have h₁ : ρ u.1⁻¹ (ρ u.1 w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← h₁, h₀, map_zero]

/-- The square of the differential of the strict form is the potential. -/
theorem strictDiff_strictDiff (z : S.Point)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W) :
    strictDiff h.rational σ hd.regular z (strictDiff h.rational σ hd.regular z m) = F z • m := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact Subtype.ext (funext fun T => funext fun u => Subsingleton.elim _ _)
  refine Subtype.ext ((totalC_totalC_of_const h.rational h.sign_sign
    (orbitField_regular hd.regular z) (fun T _ w => hd.parity T _ w) (F := fun _ => F z)
    (fun w => ?_) m))
  have e : constC w = orbitPull z (constC w) :=
    Subtype.ext ((coe_orbitPull z (constC w)).trans (funext fun T => funext fun u => by
      by_cases hT : T = ∅ <;> simp [Forms.single, hT])).symm
  have e₁ := strictDiff_orbitPull h hd z (totalC h.rational σ hd.regular (constC w))
  rw [← strictDiff_orbitPull h hd z, ← e] at e₁
  refine (congrArg Subtype.val e₁).trans ?_
  rw [coe_orbitPull, hF]
  funext T u
  show F (u.1 • z) • (constC w : S.cochains W).1 T (u.1 • z) = _
  rw [potential_smul h hd hF]
  by_cases hT : T = ∅ <;> simp [Forms.single, hT]

end

end FurtherTheory.EquivariantSplitting
