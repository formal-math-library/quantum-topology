/-
The invariant forms on two integrable modules and a representation at three points.
-/
import Canon.Lemmas.ConformalBlock.Sewing.LevelModule
import Canon.Lemmas.FurtherProofs.AffineModules.Evaluation
import Canon.Lemmas.FurtherProofs.AffineModules.HomCurrents
import Canon.Lemmas.FurtherProofs.AffineModules.SlTwoStrings

/-!
# Integrable modules at three points of the projective line

An integrable module of highest weight `x` at zero, one of lowest weight `-y` at infinity and a
finite-dimensional representation `V` of the simple Lie algebra at a third point have as many
invariant forms as there are fusion forms on `V`: a form is determined by its value at the two
extremal vectors, and every fusion form is such a value.  For this the representation receives a
map from the module at infinity, by its universal property for the loops without positive powers.
This map is a highest weight vector of weight `x` among all maps, so the module at zero maps to it.

## Main definitions

* `LieAlgebra.AffineDatum.tripleForms`: the invariant forms.

## Main results

* `LieAlgebra.AffineDatum.exists_equivariant`: the equivariant map with a given value.
* `LieAlgebra.AffineDatum.exists_tripleForms_equiv`: invariant forms are fusion forms.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  {K : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {M' : Type*} [AddCommGroup M'] [Module ℂ M']
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The invariant forms on a module of the affine algebra at zero, one at infinity and a
representation of `g` at `α`. -/
def tripleForms (R : g →ₗ⁅ℂ⁆ Module.End ℂ V) (ρ : D.LevelModule (K : ℂ) M)
    (ρ' : D.LevelModule (K : ℂ) M') (α : ℂ) :
    Submodule ℂ (M →ₗ[ℂ] M' →ₗ[ℂ] Module.Dual ℂ V) where
  carrier := {B | ∀ (m : ℤ) (x : g) u u' z, B (ρ.toLieHom (D.mono m x) u) u' z +
    B u (ρ'.toLieHom (D.mono (-m) x) u') z + α ^ m * B u u' (R x z) = 0}
  add_mem' := fun h k m x u u' z => by
    simp only [LinearMap.add_apply]
    linear_combination h m x u u' z + k m x u u' z
  zero_mem' := by simp
  smul_mem' c B := fun h m x u u' z => by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linear_combination c * h m x u u' z

variable {R : g →ₗ⁅ℂ⁆ Module.End ℂ V} {ρ : D.LevelModule (K : ℂ) M} {ρ' : D.LevelModule (K : ℂ) M'}
  {α : ℂ}

/-- A relation between powers of operators through a pairing. -/
theorem apply_pow_eq_zero {X : Type*} [AddCommGroup X] [Module ℂ X] {b : X →ₗ[ℂ] Module.Dual ℂ V}
    {T : Module.End ℂ X} {S : Module.End ℂ V} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ u z, b (T u) z = c * b u (S z)) {n : ℕ} {u : X} (hn : (T ^ n) u = 0) (z : V) :
    b u ((S ^ n) z) = 0 := by
  have h1 : ∀ u z, b ((T ^ n) u) z = c ^ n * b u ((S ^ n) z) := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      intro u z
      rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ' S, Module.End.mul_apply, pow_succ]
      ring
  have h2 := h1 u z
  rw [hn, map_zero, LinearMap.zero_apply, eq_comm, mul_eq_zero] at h2
  exact h2.resolve_left (pow_ne_zero _ hc)

variable [IsSimple ℂ g] [FiniteDimensional ℂ g] {v : M} {l : M'} {x y : D.Label K}

/-- The exact powers of the lowering generators that kill the highest weight vector. -/
theorem IsIntegrable.pow_f_apply (h : D.IsIntegrable ρ (fun i => (x.1 i : ℂ)) v) (o : Option ι) :
    (ρ.toLieHom (D.f o) ^ (x.coord o + 1)) v = 0 := by
  classical
  exact h.pow_apply_eq_zero (isSmoothModule_of_cyclic h.pos h.gen)
    (fun _ _ hu => h.mem_span hu.e_apply) (x.value_eq_coord o)

omit [IsSimple ℂ g] [FiniteDimensional ℂ g] in
/-- The weight of a lowest weight vector. -/
theorem IsHighest.symm_weight {w : ι → ℂ} (hl : D.symm.IsHighest ρ' w l) (i : ι) :
    ρ'.toLieHom (D.mono 0 (D.gen.h i)) l = -(w i • l) := by
  have h := hl.weight i
  change ρ'.toLieHom (D.mono 0 (D.gen.symm.h i)) l = _ at h
  rw [D.gen.symm_h, Pi.neg_apply, mono_neg, map_neg, LinearMap.neg_apply] at h
  rw [← h, neg_neg]

/-- The value at the two extremal vectors is a fusion form. -/
theorem apply_mem_fusionForms (hv : D.IsIntegrable ρ (fun i => (x.1 i : ℂ)) v)
    (hl : D.symm.IsIntegrable ρ' (fun i => (y.1 i : ℂ)) l) (hα : α ≠ 0)
    {B : M →ₗ[ℂ] M' →ₗ[ℂ] Module.Dual ℂ V} (hB : B ∈ tripleForms R ρ ρ' α) :
    B v l ∈ fusionForms R x y := by
  refine ⟨fun i z => ?_, fun i => ?_, ?_⟩
  · have h1 := hB 0 (D.gen.h i) v l z
    rw [neg_zero, hv.weight, hl.symm_weight, zpow_zero] at h1
    simp only [map_smul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at h1
    linear_combination h1
  · refine apply_pow_eq_zero (b := B v) (T := ρ'.toLieHom (D.symm.f (some i))) (c := -1)
      (by norm_num) (fun u z => ?_) (hl.pow_f_apply (some i))
    have h1 := hB 0 (D.gen.e i) v u z
    rw [neg_zero, hv.raise, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, zpow_zero] at h1
    change B v (ρ'.toLieHom (D.mono 0 (D.gen.e i)) u) z = _
    linear_combination h1
  · refine apply_pow_eq_zero (b := B.flip l) (T := ρ.toLieHom (D.f none)) (c := -α⁻¹)
      (neg_ne_zero.2 (inv_ne_zero hα)) (fun u z => ?_) (hv.pow_f_apply none)
    have h1 := hB (-1) D.E u l z
    have h2 : ρ'.toLieHom (D.mono 1 D.E) l = 0 := hl.e_apply none
    rw [neg_neg, h2, map_zero, LinearMap.zero_apply, zpow_neg_one] at h1
    change B (ρ.toLieHom (D.mono (-1) D.E) u) l z = _ * B u l _
    linear_combination h1

omit [FiniteDimensional ℂ g] in
/-- An invariant form is determined by its value at the two extremal vectors. -/
theorem eq_zero_of_mem_tripleForms (hv : D.IsIntegrable ρ (fun i => (x.1 i : ℂ)) v)
    (hl : D.symm.IsIntegrable ρ' (fun i => (y.1 i : ℂ)) l)
    {B : M →ₗ[ℂ] M' →ₗ[ℂ] Module.Dual ℂ V} (hB : B ∈ tripleForms R ρ ρ' α) (h : B v l = 0) :
    B = 0 := by
  have h1 : B v = 0 := by
    refine LinearMap.ext_on_range (span_words_eq_top hl.toIsHighest hl.gen) fun s => ?_
    induction s with
    | nil => exact h
    | cons o s ih =>
      set u := (s.map fun o => ρ'.toLieHom (D.symm.f o)).prod l
      change B v u = 0 at ih
      change B v (ρ'.toLieHom (D.symm.f o) u) = 0
      refine LinearMap.ext fun z => ?_
      cases o with
      | none =>
        have h0 : ρ.toLieHom (D.mono 1 D.F) v = 0 := hv.e_apply none
        have h2 := hB 1 D.F v u z
        simp only [h0, ih, map_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add] at h2
        exact h2
      | some i =>
        have h2 := hB 0 (D.gen.e i) v u z
        simp only [hv.raise, ih, map_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add] at h2
        exact h2
  refine LinearMap.ext_on_range (span_words_eq_top hv.toIsHighest hv.gen) fun s => ?_
  induction s with
  | nil => exact h1
  | cons o s ih =>
    set u := (s.map fun o => ρ.toLieHom (D.f o)).prod v
    change B u = 0 at ih
    change B (ρ.toLieHom (D.f o) u) = 0
    refine LinearMap.ext fun u' => LinearMap.ext fun z => ?_
    cases o with
    | none =>
      have h2 := hB (-1) D.E u u' z
      simp only [ih, LinearMap.zero_apply, mul_zero, add_zero] at h2
      exact h2
    | some i =>
      have h2 := hB 0 (D.gen.f i) u u' z
      simp only [ih, LinearMap.zero_apply, mul_zero, add_zero] at h2
      exact h2

omit [IsSimple ℂ g] [FiniteDimensional ℂ g] in
/-- The triple of the highest root. -/
theorem isSl2Triple_E_F (D : AffineDatum ι g) : IsSl2Triple ⁅D.E, D.F⁆ D.E D.F where
  h_ne_zero h := by
    have h1 := D.theta_lie_E
    rw [h, zero_lie, ← Int.cast_smul_eq_zsmul ℂ, eq_comm, smul_eq_zero] at h1
    exact h1.elim (by norm_num) E_ne_zero
  lie_e_f := rfl
  lie_h_e_nsmul := by rw [theta_lie_E, two_zsmul, two_nsmul]
  lie_h_f_nsmul := by rw [theta_lie_F, two_zsmul, two_nsmul]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- A vector of a representation of `g` of weight `x - y` which is killed by the powers of the
raising generators belonging to `y` and by the power of `E` belonging to `x` is the value at the
extremal vectors of an equivariant map from the two modules to the representation at `α`. -/
theorem exists_equivariant (R : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hv : D.IsIntegrable ρ (fun i => (x.1 i : ℂ)) v)
    (hl : D.symm.IsIntegrable ρ' (fun i => (y.1 i : ℂ)) l) (hα : α ≠ 0) {ζ : W}
    (hh : ∀ i, R (D.gen.h i) ζ = ((x.1 i : ℂ) - y.1 i) • ζ)
    (he : ∀ i, (R (D.gen.e i) ^ (y.1 i + 1)) ζ = 0) (hE : (R D.E ^ (x.coord none + 1)) ζ = 0) :
    ∃ B : M →ₗ[ℂ] M' →ₗ[ℂ] W, B v l = ζ ∧ ∀ (m : ℤ) a u u',
      B (ρ.toLieHom (D.mono m a) u) u' + B u (ρ'.toLieHom (D.mono (-m) a) u') =
        α ^ m • R a (B u u') := by
  classical
  have hf : ∀ i, (R (D.gen.f i) ^ (x.1 i + 1)) ζ = 0 := fun i =>
    (D.gen.sl2 i).rep_pow_f_eq_zero R (hh i) (he i)
  have hθ : R ⁅D.E, D.F⁆ ζ = ((y.coord none : ℂ) - x.coord none) • ζ := by
    rw [D.E_lie_F, map_sum, LinearMap.sum_apply, ← x.value_eq_coord, ← y.value_eq_coord]
    simp only [map_nsmul, LinearMap.smul_apply, hh, value, sub_sub_sub_cancel_left,
      ← Finset.sum_sub_distrib, Finset.sum_smul, ← mul_sub, mul_smul, Nat.cast_smul_eq_nsmul]
  have hF : (R D.F ^ (y.coord none + 1)) ζ = 0 := D.isSl2Triple_E_F.rep_pow_f_eq_zero R hθ hE
  obtain ⟨η, hη, hη'⟩ := hl.exists_hom_evaluation R α (u := ζ) fun o => by
    cases o with
    | none =>
      change (R (α • D.F) ^ (y.coord none + 1)) ζ = 0
      rw [map_smul, smul_pow, LinearMap.smul_apply, hF, smul_zero]
    | some i => exact he i
  have hρ' : IsSmoothModule ρ' := isSmoothModule_of_cyclic hl.pos hl.gen
  obtain ⟨S, C, hC, hS⟩ := (currents ρ' hρ').exists_hom D.form_symm R hα
  obtain ⟨π, hπ, -, hmode⟩ := C.exists_levelModule D.form_inv D.form_symm
  have hact : ∀ m a (φ : S) u, (π.toLieHom (D.mono m a) φ).1 u =
      α ^ m • R a (φ.1 u) - φ.1 (ρ'.toLieHom (D.mono (-m) a) u) := fun m a φ u =>
    (congrArg (fun T : Module.End ℂ S => (T φ).1 u) (LinearMap.congr_fun (hmode m) a)).trans
      (hC m a φ u)
  have hηS : η ∈ S := hS η ⟨1, fun m hm a u => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    refine (hη' (D.mono (-n) a, α ^ n • a)
      (Submodule.subset_span ⟨n, a, fun h => by omega, rfl⟩) u).trans ?_
    rw [map_smul, zpow_natCast]
    rfl⟩
  have hηf : ∀ o u, η (ρ'.toLieHom (D.symm.f o) u) = R (o.elim (α • D.F) D.gen.e) (η u) := fun o =>
    hη' _ (f_mem_evaluation (D := D.symm) α o)
  have hacte : ∀ o (φ : S) u, (π.toLieHom (D.e o) φ).1 u =
      R (o.elim (α • D.F) D.gen.e) (φ.1 u) - φ.1 (ρ'.toLieHom (D.symm.f o) u) := fun o φ u => by
    cases o with
    | none =>
      refine (hact 1 D.F φ u).trans ?_
      rw [zpow_one, ← LinearMap.smul_apply, ← map_smul]
      rfl
    | some i =>
      refine (hact 0 (D.gen.e i) φ u).trans ?_
      rw [zpow_zero, one_smul]
      rfl
  have huniq : ∀ φ : S, (∀ o, π.toLieHom (D.e o) φ = 0) → φ.1 l = 0 → φ = 0 := fun φ hφ hφl => by
    refine Subtype.ext
      (LinearMap.ext_on_range (span_words_eq_top hl.toIsHighest hl.gen) fun s => ?_)
    induction s with
    | nil => exact hφl
    | cons o s ih =>
      set u := (s.map fun o => ρ'.toLieHom (D.symm.f o)).prod l
      change φ.1 u = 0 at ih
      change φ.1 (ρ'.toLieHom (D.symm.f o) u) = 0
      have h1 := hacte o φ u
      rw [hφ, ih, map_zero, zero_sub] at h1
      exact neg_eq_zero.1 h1.symm
  have hη0 : ∀ o, π.toLieHom (D.e o) ⟨η, hηS⟩ = 0 := fun o =>
    Subtype.ext <| LinearMap.ext fun u => by
      rw [hacte, hηf, sub_self]
      rfl
  have hhigh : D.IsHighest π (fun i => (x.1 i : ℂ)) ⟨η, hηS⟩ := isHighest_of_e hπ hη0 fun i => by
    refine sub_eq_zero.1 (huniq _ (fun o => ?_) ?_)
    · have h1 := rep_lie_apply π.toLieHom (D.h (some i)) (D.e o) ⟨η, hηS⟩
      rw [h_lie_e, map_zsmul, LinearMap.smul_apply, hη0, smul_zero, map_zero, zero_sub] at h1
      rw [map_sub, map_smul, hη0, smul_zero, sub_zero]
      exact neg_eq_zero.1 h1.symm
    · change (π.toLieHom (D.mono 0 (D.gen.h i)) ⟨η, hηS⟩).1 l - (x.1 i : ℂ) • η l = 0
      rw [hact, zpow_zero, one_smul, neg_zero, hl.symm_weight, map_neg, map_smul, hη, hh]
      module
  have hactf : ∀ o (φ : S), (π.toLieHom (D.f o) φ).1 l =
      R (o.elim (α⁻¹ • D.E) D.gen.f) (φ.1 l) := fun o φ => by
    cases o with
    | none =>
      have h1 : ρ'.toLieHom (D.mono (- -1) D.E) l = 0 := hl.e_apply none
      refine (hact (-1) D.E φ l).trans ?_
      rw [h1, map_zero, sub_zero, zpow_neg_one, ← LinearMap.smul_apply, ← map_smul]
      rfl
    | some i =>
      have h1 : ρ'.toLieHom (D.mono (-0) (D.gen.f i)) l = 0 := hl.raise i
      refine (hact 0 (D.gen.f i) φ l).trans ?_
      rw [h1, map_zero, sub_zero, zpow_zero, one_smul]
      rfl
  have hnil : ∀ o, (π.toLieHom (D.f o) ^ (x.coord o + 1)) ⟨η, hηS⟩ = 0 := fun o =>
    huniq _ (hhigh.e_apply_pow (x.value_eq_coord o)) <| by
      have hpow : ∀ k, ((π.toLieHom (D.f o) ^ k) ⟨η, hηS⟩).1 l =
          (R (o.elim (α⁻¹ • D.E) D.gen.f) ^ k) ζ := fun k => by
        induction k with
        | zero => exact hη
        | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, hactf, ih,
            Module.End.mul_apply]
      rw [hpow]
      cases o with
      | none =>
        change (R (α⁻¹ • D.E) ^ (x.coord none + 1)) ζ = 0
        rw [map_smul, smul_pow, LinearMap.smul_apply, hE, smul_zero]
      | some i => exact hf i
  obtain ⟨F, hF, hF'⟩ := hv.exists_hom π hhigh fun o => ⟨_, hnil o⟩
  refine ⟨S.subtype ∘ₗ F, ?_, fun m a u u' => ?_⟩
  · change (F v).1 l = ζ
    rw [hF, hη]
  · change (F _).1 u' + (F u).1 _ = α ^ m • R a ((F u).1 u')
    rw [hF', hact, sub_add_cancel]

/-- **The three-point blocks.**  The value at the highest weight vector at zero and at the lowest
weight vector at infinity identifies the invariant forms with the fusion forms. -/
theorem exists_tripleForms_equiv [FiniteDimensional ℂ V]
    (hv : D.IsIntegrable ρ (fun i => (x.1 i : ℂ)) v)
    (hl : D.symm.IsIntegrable ρ' (fun i => (y.1 i : ℂ)) l) (hα : α ≠ 0) :
    ∃ e : tripleForms R ρ ρ' α ≃ₗ[ℂ] fusionForms R x y, ∀ B, (e B).1 = B.1 v l := by
  let R' : g →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) :=
    { toFun := fun a => -(R a).dualMap
      map_add' := fun a b => LinearMap.ext fun ζ => LinearMap.ext fun z => by simp; abel
      map_smul' := fun c a => LinearMap.ext fun ζ => LinearMap.ext fun z => by simp
      map_lie' := fun {a b} => LinearMap.ext fun ζ => LinearMap.ext fun z => by
        simp [LieRing.of_associative_ring_bracket] }
  have hR' : ∀ a ζ z, R' a ζ z = -ζ (R a z) := fun a ζ z => rfl
  have hpow : ∀ a n ζ z, (R' a ^ n) ζ z = (-1) ^ n * ζ ((R a ^ n) z) := fun a n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro ζ z
      rw [pow_succ', Module.End.mul_apply, hR', ih, pow_succ (R a), Module.End.mul_apply]
      ring
  let f : tripleForms R ρ ρ' α →ₗ[ℂ] fusionForms R x y :=
    ((LinearMap.applyₗ l ∘ₗ LinearMap.applyₗ v) ∘ₗ (tripleForms R ρ ρ' α).subtype).codRestrict _
      fun B => apply_mem_fusionForms hv hl hα B.2
  refine ⟨LinearEquiv.ofBijective f ⟨fun B B' h => Subtype.ext ?_, fun ζ => ?_⟩, fun B => rfl⟩
  · have h1 : B.1 v l = B'.1 v l := congrArg Subtype.val h
    have h2 := eq_zero_of_mem_tripleForms hv hl
      (add_mem B.2 (Submodule.smul_mem _ (-1 : ℂ) B'.2)) (by simp [h1])
    refine LinearMap.ext fun u => LinearMap.ext fun u' => LinearMap.ext fun z => ?_
    have h3 : B.1 u u' z + -1 * B'.1 u u' z = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h2 u) u') z
    linear_combination h3
  obtain ⟨h1, h2, h3⟩ := ζ.2
  obtain ⟨B, hB, hB'⟩ := exists_equivariant R' hv hl hα (ζ := ζ.1)
    (fun i => LinearMap.ext fun z => by
      rw [hR', h1, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun i => LinearMap.ext fun z => by rw [hpow, h2, mul_zero]; rfl)
    (LinearMap.ext fun z => by rw [hpow, h3, mul_zero]; rfl)
  refine ⟨⟨B, fun m a u u' z => ?_⟩, Subtype.ext hB⟩
  have h4 := LinearMap.congr_fun (hB' m a u u') z
  rw [LinearMap.add_apply, LinearMap.smul_apply, hR', smul_eq_mul] at h4
  rw [h4]
  ring

end LieAlgebra.AffineDatum
