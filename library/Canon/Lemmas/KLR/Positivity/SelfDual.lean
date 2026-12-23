import Canon.KLR.IndecomposableProjective
import Canon.Lemmas.GradedModule.PositiveFrame
import Canon.Lemmas.KLR.DivClassSpan
import Canon.Lemmas.KLR.Duality
import Canon.Lemmas.KLR.Gamma.Bar
import Canon.Lemmas.KLR.GradedDimensionPairing
import Canon.Lemmas.KLR.K0.Effective
import Canon.Lemmas.KTheory.AmbientKrullSchmidt
import Canon.Lemmas.KTheory.GradedKrullSchmidt
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Self-dual indecomposable projective modules from a positive frame

Let the algebras `R(ν)` have positive frames. Then every indecomposable projective module has
exactly one self-dual shift, and the self-dual ones are orthonormal for the pairing up to
positive degrees: their pairings have no coefficients in negative degrees and `δ` in degree `0`.

The dual of an indecomposable projective module is one, so on the basis of `K₀(R(ν))` of their
classes the bar involution is a monomial map `[P b] ↦ T ^ d b [P (σ b)]`. It fixes the classes of
the divided power sequences, which span; evaluating the coordinates at `T = 1` and `T = -1`
gives `σ = id` and `d b` even.

* `KLRAlgebra.existsUnique_isSelfDualShift_of_hasPositiveFrame`: the self-dual shift.
* `KLRAlgebra.coeff_pairing_of_isSelfDualShift`: the pairing of self-dual modules.
-/

universe u v

open scoped DirectSum

open CategoryTheory CategoryTheory.Limits GradedModuleCatB IdemModule KTheory LaurentPolynomial

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] {c : I → I → ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous c Q)]

section Dual

variable [Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)] {ν : Multiset I}

omit [Fact (∀ i j, c i j = c j i)] in
/-- The homogeneous components of `R(ν)` are finite-dimensional and vanish in low degrees, as
`i · i = 2`. -/
theorem bddBelow_and_finite_grading :
    ∃ m₀ : ℤ, (∀ m < m₀, grading c Q ν m = ⊥) ∧ ∀ m, Module.Finite k (grading c Q ν m) :=
  exists_grading_eq_bot_and_finite Q c fun i _ => by rw [hd.out i]; norm_num

/-- Over an algebra `R(ν)` with a positive frame the dual of an indecomposable projective module
is indecomposable. -/
theorem indecomposable_projectiveDual (h : Submodule.HasPositiveFrame (grading c Q ν))
    {X : GradedModuleCatB (grading c Q ν)} (hX : GradedModuleCatB.isFGProjective _ X)
    (hind : Indecomposable X) : Indecomposable (projectiveDual c Q ν X) := by
  obtain ⟨r, e, t, he, h0, hs, -⟩ := h
  obtain ⟨m₀, -, hfin⟩ := bddBelow_and_finite_grading (c := c) (Q := Q) (ν := ν)
  obtain ⟨l, a, hne, ⟨φ⟩⟩ := exists_iso_single hfin he h0 hs hX hind
  obtain ⟨D⟩ := nonempty_dual_single_iso c Q ν (e l) (he.idem l) (h0 l) a
  obtain ⟨D'⟩ := nonempty_dual_iso c Q ν φ
  refine (indecomposable_single _ _ (fun hz => hne ?_) (fun x hx => ?_) (-a)).of_iso
    (D' ≪≫ D).symm
  · rw [← psi_psi Q (e l), hz, map_zero]
  · obtain ⟨z, hz⟩ := hs l (psi Q ν x) (psi_mem_grading Q c (Fact.out) hx)
    refine ⟨z, ?_⟩
    have h1 := congrArg (psi Q ν) hz
    rw [psi_mul, psi_mul, psi_psi, map_smul, ← mul_assoc] at h1
    exact h1

variable [DecidableEq I]

omit hd in
/-- The pairing of two projective modules counts the homomorphisms from the dual of the first to
the second, and it is symmetric. -/
theorem coeff_pairing_eq_finrank_hom
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ} (hB : K0.IsGdimPairing c Q B)
    {X Y : GradedModuleCatB (grading c Q ν)} (hX : GradedModuleCatB.isFGProjective _ X)
    (hY : GradedModuleCatB.isFGProjective _ Y) (N : ℤ) :
    (B (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))).coeff N =
      (Module.finrank k ((projectiveDual c Q ν X)⟦N⟧ ⟶ Y) : ℤ) ∧
    (B (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))).coeff N =
      (Module.finrank k ((projectiveDual c Q ν X)⟦N⟧ ⟶ Y) : ℤ) := by
  classical
  obtain ⟨n, P, ⟨e⟩⟩ := Datum.exists_iso_module ⟨X, hX⟩
  obtain ⟨n', P', ⟨e'⟩⟩ := Datum.exists_iso_module ⟨Y, hY⟩
  have hψ : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m → psi Q ν a ∈ grading c Q ν m :=
    fun m a ha => psi_mem_grading Q c (Fact.out) ha
  obtain ⟨D⟩ := IdemModule.nonempty_dual_module_iso (psiOp Q ν)
    (psiOp_mem_grading c Q ν) (psi Q ν).toAddMonoidHom (psi_mul Q) hψ (fun _ => rfl) (psi_psi Q) P
  let φ : projectiveDual c Q ν X ≅ (P.dual (psi Q ν).toAddMonoidHom (psi_mul Q) hψ).module :=
    (dualIso (psiOp Q ν) (psiOp_mem_grading c Q ν) e).symm ≪≫ D
  have hsp : pairSpace c Q ν P.shift P.matrix P'.shift P'.matrix N =
      homSpace (P.dual (psi Q ν).toAddMonoidHom (psi_mul Q) hψ) P' N := by
    ext u
    refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
    change _ ↔ u i j ∈ grading c Q ν (N + -P.shift i - P'.shift j)
    rw [← sub_eq_add_neg]
  have h1 : Module.finrank k ((projectiveDual c Q ν X)⟦N⟧ ⟶ Y) =
      Module.finrank k (pairSpace c Q ν P.shift P.matrix P'.shift P'.matrix N) := by
    rw [hsp]
    exact (Linear.homCongr k
      ((CategoryTheory.shiftFunctor (GradedModuleCatB (grading c Q ν)) N).mapIso φ) e' ≪≫ₗ
      homEquiv _ P' N).finrank_eq
  rw [GradedK0.of_eq_of_iso e hX P.isFGProjective_module,
    GradedK0.of_eq_of_iso e' hY P'.isFGProjective_module, h1]
  refine ⟨(hB.2.2 ν _ _ P.shift P.matrix P.idem P.homog P'.shift P'.matrix P'.idem P'.homog N).2,
    ?_⟩
  rw [finrank_pairSpace_symm c Q hψ]
  exact (hB.2.2 ν _ _ P'.shift P'.matrix P'.idem P'.homog P.shift P.matrix P.idem P.homog N).2

/-- The coefficients of the pairing of self-dual indecomposable projective modules over an
algebra with a positive frame. -/
theorem coeff_pairing_of_isSelfDual (h : Submodule.HasPositiveFrame (grading c Q ν))
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ} (hB : K0.IsGdimPairing c Q B)
    {X Y : GradedModuleCatB (grading c Q ν)} (hX : GradedModuleCatB.isFGProjective _ X)
    (hY : GradedModuleCatB.isFGProjective _ Y) (hXi : Indecomposable X) (hYi : Indecomposable Y)
    (hXd : IsSelfDual c Q ν X) (hYd : IsSelfDual c Q ν Y) :
    (∀ N < 0, (B (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))).coeff N = 0) ∧
    ((B (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))).coeff 0 ≠ 0 → Nonempty (X ≅ Y)) ∧
    (Nonempty (X ≅ Y) → (B (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))).coeff 0 = 1) := by
  obtain ⟨m₀, -, hfin⟩ := bddBelow_and_finite_grading (c := c) (Q := Q) (ν := ν)
  obtain ⟨τ, hτ, hτs⟩ := exists_gauge_of_hasPositiveFrame hfin h
  obtain ⟨dX⟩ := hXd
  obtain ⟨dY⟩ := hYd
  have hX' : ∀ N : ℤ, (B (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))).coeff N =
      (Module.finrank k (X⟦N⟧ ⟶ Y) : ℤ) := fun N =>
    (coeff_pairing_eq_finrank_hom hB hX hY N).1.trans (congrArg Nat.cast
      (Linear.homCongr k ((CategoryTheory.shiftFunctor (GradedModuleCatB (grading c Q ν)) N).mapIso
        dX.symm) (Iso.refl Y)).finrank_eq)
  have hY' : ∀ N : ℤ, (B (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))).coeff N =
      (Module.finrank k (Y⟦N⟧ ⟶ X) : ℤ) := fun N =>
    (coeff_pairing_eq_finrank_hom hB hY hX N).2.trans (congrArg Nat.cast
      (Linear.homCongr k ((CategoryTheory.shiftFunctor (GradedModuleCatB (grading c Q ν)) N).mapIso
        dY.symm) (Iso.refl X)).finrank_eq)
  have hexists : ∀ {U V : GradedModuleCatB (grading c Q ν)},
      Module.finrank k (U ⟶ V) ≠ 0 → ∃ f : U ⟶ V, f ≠ 0 := fun {U V} hr => by
    by_contra! hz
    have : Subsingleton (U ⟶ V) := ⟨fun f g => (hz f).trans (hz g).symm⟩
    exact hr Module.finrank_zero_of_subsingleton
  have hle : ∀ N : ℤ, (B (DirectSum.of (K₀ c Q) ν (GradedK0.of X hX))
        (DirectSum.of (K₀ c Q) ν (GradedK0.of Y hY))).coeff N ≠ 0 →
      0 ≤ N ∧ (N = 0 → Nonempty (X ≅ Y)) := by
    intro N hN
    obtain ⟨f, hf⟩ := hexists (Nat.cast_ne_zero.1 (hX' N ▸ hN))
    obtain ⟨g, hg⟩ := hexists (Nat.cast_ne_zero.1 (hY' N ▸ hN))
    have h1 := hτ (X.shift N) ((isFGProjective_shift_iff N X).2 hX)
      (indecomposable_shift hXi N) Y hY hYi f hf
    have h2 := (hτ (Y.shift N) ((isFGProjective_shift_iff N Y).2 hY)
      (indecomposable_shift hYi N) X hX hXi g hg).1
    rw [hτs X hX hXi N] at h1
    rw [hτs Y hY hYi N] at h2
    refine ⟨by omega, fun hN0 => ?_⟩
    subst hN0
    have := h1.2 (by omega)
    exact ⟨(GradedModuleCatB.shiftZeroIso X).symm ≪≫ @asIso _ _ _ _ f this⟩
  refine ⟨fun N hN => ?_, fun h0 => (hle 0 h0).2 rfl, fun ⟨φ⟩ => ?_⟩
  · by_contra hne
    have := (hle N hne).1
    omega
  · rw [hX', Nat.cast_eq_one]
    refine ((Linear.homCongr k (GradedModuleCatB.shiftZeroIso X) φ.symm).finrank_eq).trans ?_
    refine finrank_eq_one (𝟙 X) (fun h0 => hXi.1 ((IsZero.iff_id_eq_zero _).2 h0)) fun f => ?_
    obtain ⟨z, hz⟩ := exists_smul_id_of_hasPositiveFrame hfin h hX hXi f
    exact ⟨z, hz.symm⟩

end Dual

section Bar

variable [Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)] [DecidableEq I]

/-- An additive map on `K₀(R)` that evaluates at `T = ε = ±1` takes the same values on an element
and on its image under the bar involution, as the latter fixes a spanning family. -/
theorem map_bar_eq_of_map_smul (ε : ℤˣ) (φ : (⨁ ν, K₀ c Q ν) →+ ℤ)
    (hφ : ∀ (f : LaurentPolynomial ℤ) (x), φ (f • x) = eval₂ (RingHom.id ℤ) ε f * φ x)
    (x : ⨁ ν, K₀ c Q ν) : φ (K0.bar c Q x) = φ x := by
  have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
    rw [K0.span_divClass]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [K0.bar_divClass]
  | zero => rw [map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add]
  | smul f y _ hy =>
    rw [K0.bar_smul, hφ, hφ, hy]
    congr 1
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | C_mul_T n a =>
      rw [map_mul, invert_C, invert_T, map_mul, map_mul, eval₂_T, eval₂_T, zpow_neg,
        Int.units_inv_eq_self]

/-- Over algebras with positive frames every indecomposable projective module has a self-dual
shift. -/
theorem exists_isSelfDualShift_of_hasPositiveFrame
    (h : ∀ ν : Multiset I, Submodule.HasPositiveFrame (grading c Q ν))
    (P : IndecomposableProjective c Q) :
    ∃ s, P.IsSelfDualShift s := by
  classical
  obtain ⟨ν, X, hX, hXi⟩ := P
  change ∃ s, IsSelfDual c Q ν (X.shift s)
  obtain ⟨m₀, hbot, hfin⟩ := bddBelow_and_finite_grading (c := c) (Q := Q) (ν := ν)
  obtain ⟨ι, R, hR, hrep, hdec, hinj⟩ := KTheory.SplitK0.exists_representatives_of_isLocalRing
    (exists_iso_biproduct_isLocalRing_end hfin)
    (eq_zero_of_iso_shift_of_isLocalRing ⟨m₀, hbot⟩)
  obtain ⟨β, hβ⟩ := KTheory.SplitK0.exists_basis_laurent_of_isLocalRing R hR hdec hinj
  have hRi : ∀ b, Indecomposable (R b).obj := fun b =>
    K0.indecomposable_of_isLocalRing_end _ (hR b)
  have hloc : ∀ Y : (GradedModuleCatB.isFGProjective (grading c Q ν)).FullSubcategory,
      Indecomposable Y.obj → IsLocalRing (End Y) := fun Y hY =>
    have := Y.property.1
    (isLocalRing_end_obj_iff Y).1 (isLocalRing_end_of_indecomposable hfin hY)
  -- the dual of a representative is a shift of a representative
  have hD : ∀ b, ∃ (b' : ι) (d : ℤ),
      Nonempty (projectiveDual c Q ν (R b).obj ≅ (R b').obj.shift d) := by
    intro b
    obtain ⟨b', d, ⟨e⟩⟩ := hrep ⟨projectiveDual c Q ν (R b).obj,
        isFGProjective_dual c Q ν (R b).property⟩
      (hloc _ (indecomposable_projectiveDual (h ν) (R b).property (hRi b)))
    exact ⟨b', d, ⟨(GradedModuleCatB.isFGProjective _).ι.mapIso e ≪≫
      ((GradedModuleCatB.isFGProjective _).ι.commShiftIso d).app (R b')⟩⟩
  choose σ d hσ using hD
  have hbar : ∀ b, K0.bar c Q (DirectSum.of (K₀ c Q) ν (β b)) =
      DirectSum.of (K₀ c Q) ν ((T (d b) : LaurentPolynomial ℤ) • β (σ b)) := by
    intro b
    rw [hβ, hβ]
    exact (K0.bar_of_of c Q ν (R b).property).trans (congrArg (DirectSum.of (K₀ c Q) ν)
      (GradedK0.of_eq_T_smul_of_iso_shift _ (R (σ b)).property (hσ b).some))
  -- the coordinates at `T = ε`
  have key : ∀ (ε : ℤˣ) (b a : ι), eval₂ (RingHom.id ℤ) ε (T (d b)) *
      (if σ b = a then 1 else 0) = if b = a then 1 else 0 := by
    intro ε b a
    let φ : (⨁ ν, K₀ c Q ν) →+ ℤ :=
      (((eval₂ (RingHom.id ℤ) ε).toAddMonoidHom.comp (Finsupp.applyAddHom a)).comp
        β.repr.toLinearMap.toAddMonoidHom).comp
          (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν).toAddMonoidHom
    have hφ : ∀ y : K₀ c Q ν,
        φ (DirectSum.of (K₀ c Q) ν y) = eval₂ (RingHom.id ℤ) ε (β.repr y a) := fun y => by
      change eval₂ (RingHom.id ℤ) ε (β.repr (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν
        (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν y)) a) = _
      rw [DirectSum.component.lof_self]
    have h1 := map_bar_eq_of_map_smul ε φ (fun f y => by
      change eval₂ (RingHom.id ℤ) ε (β.repr (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν
        (f • y)) a) = _
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
      rfl) (DirectSum.of (K₀ c Q) ν (β b))
    rw [hbar, hφ, hφ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, β.repr_self,
      β.repr_self, Finsupp.single_apply, Finsupp.single_apply] at h1
    simpa [apply_ite (eval₂ (RingHom.id ℤ) ε)] using h1
  have hσb : ∀ b, σ b = b := fun b => by
    by_contra hne
    simpa [hne] using key 1 b b
  have hdb : ∀ b, Even (d b) := fun b => by
    have h1 := key (-1) b b
    rw [hσb, if_pos rfl, mul_one, eval₂_T, ← Int.negOnePow_def] at h1
    exact Int.negOnePow_eq_one_iff (d b) |>.1 (Units.ext h1)
  -- the given module
  obtain ⟨b, t, ⟨e⟩⟩ := hrep ⟨X, hX⟩ (hloc _ hXi)
  have e' : X ≅ (R b).obj.shift t := (GradedModuleCatB.isFGProjective _).ι.mapIso e ≪≫
    ((GradedModuleCatB.isFGProjective _).ι.commShiftIso t).app (R b)
  obtain ⟨u, hu⟩ := hdb b
  have hsd : IsSelfDual c Q ν ((R b).obj.shift u) := by
    refine (isSelfDual_shift_iff c Q ν _ u).2 ?_
    have h1 := (hσ b).some.symm
    rw [hσb, hu] at h1
    rw [two_mul]
    exact ⟨h1⟩
  obtain ⟨e1⟩ := nonempty_shift_iso (u - t) e'
  obtain ⟨e2⟩ := nonempty_shift_iso_of_eq (R b).obj (add_sub_cancel t u)
  exact ⟨u - t, IsSelfDual.of_iso c Q ν hsd (e2.symm ≪≫ shiftAddIso _ t (u - t) ≪≫ e1.symm)⟩

/-- Over algebras with positive frames every indecomposable projective module has exactly one
self-dual shift. -/
theorem existsUnique_isSelfDualShift_of_hasPositiveFrame
    (h : ∀ ν : Multiset I, Submodule.HasPositiveFrame (grading c Q ν))
    (P : IndecomposableProjective c Q) :
    ∃! s, P.IsSelfDualShift s := by
  obtain ⟨s, hs⟩ := exists_isSelfDualShift_of_hasPositiveFrame h P
  refine ⟨s, hs, fun s' hs' => ?_⟩
  obtain ⟨m₀, hbot, -⟩ := bddBelow_and_finite_grading (c := c) (Q := Q) (ν := P.ν)
  obtain ⟨e⟩ := (isSelfDual_shift_iff c Q P.ν P.module s).1 hs
  obtain ⟨e'⟩ := (isSelfDual_shift_iff c Q P.ν P.module s').1 hs'
  obtain ⟨e1⟩ := nonempty_shift_iso (-(2 * s)) (e ≪≫ e'.symm)
  obtain ⟨e2⟩ := nonempty_shift_iso_of_eq P.module
    (show 2 * s' + -(2 * s) = 2 * s' - 2 * s by ring)
  have e3 : P.module ≅ P.module.shift (2 * s' - 2 * s) :=
    (shiftShiftNegIso P.module (2 * s)).symm ≪≫ e1 ≪≫ (shiftAddIso _ _ _).symm ≪≫ e2
  let Pf : (GradedModuleCatB.isFGProjective (grading c Q P.ν)).FullSubcategory :=
    ⟨P.module, P.isFGProjective⟩
  have h0 := eq_zero_of_iso_shift_of_isFGProjective ⟨m₀, hbot⟩ Pf
    (fun hz => P.indecomposable.1 ((IsZero.iff_id_eq_zero _).2
      (congrArg (fun f : Pf ⟶ Pf => f.hom) ((IsZero.iff_id_eq_zero _).1 hz))))
    ((GradedModuleCatB.isFGProjective (grading c Q P.ν)).isoMk (e3 ≪≫
      (((GradedModuleCatB.isFGProjective (grading c Q P.ν)).ι.commShiftIso
        (2 * s' - 2 * s)).app Pf).symm))
  omega

omit hd [DecidableEq I] in
/-- A self-dual indecomposable projective module is self-dual as it stands. -/
theorem isSelfDual_of_isSelfDualShift_zero {P : IndecomposableProjective c Q}
    (hP : P.IsSelfDualShift 0) : IsSelfDual c Q P.ν P.module :=
  IsSelfDual.of_iso c Q P.ν hP (GradedModuleCatB.shiftZeroIso P.module)

open Classical in
/-- Over algebras with positive frames the pairing of two self-dual indecomposable projective
modules has no coefficient in negative degrees, and in degree `0` it is `1` for equal classes
and `0` otherwise. -/
theorem coeff_pairing_of_isSelfDualShift
    (h : ∀ ν : Multiset I, Submodule.HasPositiveFrame (grading c Q ν))
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ} (hB : K0.IsGdimPairing c Q B)
    (P P' : IndecomposableProjective c Q) (hP : P.IsSelfDualShift 0)
    (hP' : P'.IsSelfDualShift 0) :
    (∀ N < 0, (B P.k0 P'.k0).coeff N = 0) ∧
      (B P.k0 P'.k0).coeff 0 = if P.k0 = P'.k0 then 1 else 0 := by
  classical
  have hself := (coeff_pairing_of_isSelfDual (h P.ν) hB P.isFGProjective P.isFGProjective
    P.indecomposable P.indecomposable (isSelfDual_of_isSelfDualShift_zero hP)
    (isSelfDual_of_isSelfDualShift_zero hP)).2.2 ⟨Iso.refl _⟩
  by_cases hν : P.ν = P'.ν
  · obtain ⟨ν, X, hX, hXi⟩ := P
    obtain ⟨ν', Y, hY, hYi⟩ := P'
    dsimp only at hν
    subst hν
    obtain ⟨h1, h2, -⟩ := coeff_pairing_of_isSelfDual (h ν) hB hX hY hXi hYi
      (isSelfDual_of_isSelfDualShift_zero hP) (isSelfDual_of_isSelfDualShift_zero hP')
    refine ⟨h1, ?_⟩
    split_ifs with heq
    · rw [← heq]
      exact hself
    · by_contra hne
      obtain ⟨φ⟩ := h2 hne
      exact heq (congrArg (DirectSum.of (K₀ c Q) ν) (GradedK0.of_eq_of_iso φ hX hY))
  · have h0 : B P.k0 P'.k0 = 0 := hB.2.1 _ _ _ _ hν
    rw [h0]
    refine ⟨fun N _ => rfl, ?_⟩
    split_ifs with heq
    · rw [← heq] at h0
      exact absurd (congrArg (fun f : LaurentSeries ℤ => f.coeff 0) h0)
        (by rw [show (B P.k0 P.k0).coeff 0 = 1 from hself]; exact one_ne_zero)
    · rfl

end Bar

end KLRAlgebra
