import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.DualLegs
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange

/-!
# Legs into the dual numbers modulo an element

Over `A[ε]/(hε)` a map from a torsor over `R ⊗ A` along the inclusion that reduces to the identity
is the inclusion moved by `ε` times the derivation of an adjoint row.  Two rows give one map
exactly when their images over `R ⊗ A/h` are equal: such maps are the adjoint rows modulo `h`,
naturally in the parameters.

## Main definitions

* `LanglandsSpectral.PolarLeg.IsRowLeg`: the leg of a row.

## Main results

* `LanglandsSpectral.PolarLeg.exists_isRowLeg`, `exists_isRowLeg_of_retract`: rows and legs.
* `LanglandsSpectral.PolarLeg.eq_iff_mapRows_eq`: the kernel.
* `LanglandsSpectral.PolarLeg.IsRowLeg.natural`: naturality.
-/

noncomputable section

universe u

open TrivSqZeroExt HopfAlgebra
open HopfAlgebra.AffineTorsor (Hom)
open scoped TensorProduct

set_option maxSynthPendingDepth 3

namespace LanglandsSpectral.PolarLeg

attribute [local instance] AffineTorsor.rowsModule

variable {k : Type u} [Field k] {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] (h : A)

/-- The dual numbers modulo `h ε`. -/
abbrev Target : Type u :=
  DualNumber A ⧸ Ideal.span {(inr h : DualNumber A)}

variable (k) in
/-- The inclusion. -/
abbrev incl : A →ₐ[k] Target h :=
  (Ideal.Quotient.mkₐ k _).comp (inlAlgHom k A A)

variable (k) in
/-- The reduction. -/
abbrev red : Target h →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (fstHom k A A) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    simp

/-- The infinitesimal. -/
abbrev eps : R ⊗[k] Target h :=
  (1 : R) ⊗ₜ Ideal.Quotient.mk _ (inr 1 : DualNumber A)

/-- It squares to zero. -/
theorem eps_mul_self : eps (k := k) (R := R) h * eps (k := k) (R := R) h = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, inr_mul_inr, map_zero,
    TensorProduct.tmul_zero]

/-- Multiples of the element are killed by the infinitesimal. -/
theorem eps_mul_incl :
    eps (k := k) (R := R) h * Algebra.TensorProduct.map (AlgHom.id k R) (incl k h)
      ((1 : R) ⊗ₜ h) = 0 := by
  have e : (inr 1 * inl h : DualNumber A) = inr h := by ext <;> simp
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    show incl k h h = Ideal.Quotient.mk _ (inl h : DualNumber A) from rfl, ← map_mul, e,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), TensorProduct.tmul_zero]

/-- Every element has two components. -/
theorem exists_eq_incl_add (z : R ⊗[k] Target h) :
    ∃ x y, z = Algebra.TensorProduct.map (AlgHom.id k R) (incl k h) x +
      eps (k := k) (R := R) h * Algebra.TensorProduct.map (AlgHom.id k R) (incl k h) y := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [map_zero, mul_zero, add_zero]⟩
  | add a b ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨x', y', rfl⟩ := hb
    exact ⟨x + x', y + y', by rw [map_add, map_add, mul_add]; ac_rfl⟩
  | tmul r e =>
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
    refine ⟨r ⊗ₜ e.fst, r ⊗ₜ e.snd, ?_⟩
    have he : e = inl e.fst + inr 1 * inl e.snd := by ext <;> simp
    conv_lhs => rw [he]
    simp [TensorProduct.tmul_add, Algebra.TensorProduct.tmul_mul_tmul]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {T : AffineTorsor k H (R ⊗[k] A)}
  {Tz : AffineTorsor k H (R ⊗[k] Target h)}
  (G : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (incl k h)) T Tz)

/-- Every function on the torsor over the target has two components. -/
theorem exists_eq_add (z : Tz.A) :
    ∃ x y, z = G.toAlgHom x + algebraMap _ Tz.A (eps (k := k) (R := R) h) * G.toAlgHom y := by
  induction z using G.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨x', y', rfl⟩ := hb
    exact ⟨x + x', y + y', by rw [map_add, map_add, mul_add]; ac_rfl⟩
  | mul e a =>
    obtain ⟨x, y, rfl⟩ := exists_eq_incl_add h e
    refine ⟨algebraMap _ T.A x * a, algebraMap _ T.A y * a, ?_⟩
    simp only [map_add, map_mul, G.map_algebraMap]
    ring

variable {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  [Algebra.FiniteType k H] (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- **The leg of a row.** -/
def IsRowLeg (v : T.rows (fun i l ↦ antipode k (d l i)))
    (ℓ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (incl k h)) T Tz) : Prop :=
  ∀ a, ℓ.toAlgHom a =
    G.toAlgHom a + algebraMap _ Tz.A (eps (k := k) (R := R) h) * G.toAlgHom (T.rowDerivation hb v a)

/-- Every row has a leg. -/
theorem exists_isRowLeg (v : T.rows (fun i l ↦ antipode k (d l i))) :
    ∃ ℓ, IsRowLeg h G hb v ℓ := by
  have hδ := (AffineTorsor.isEquivariant_formDerivation (T := T)
    (T.isTorsor.adjointFormsEquivEquivariantRows b hb v))
  obtain ⟨f, hf⟩ := AffineTorsor.exists_dualHom_of_derivation (T := T) (d := fun _ ↦ 0)
    (v := inlAlgHom k (R ⊗[k] A) (R ⊗[k] A)) (fun x ↦ by simp)
    (T.rowDerivation hb v) hδ
    (fun x ↦ (AffineTorsor.formDerivation_algebraMap _ x).trans (map_zero _).symm)
  let ζ : DualNumber (R ⊗[k] A) →ₐ[k] R ⊗[k] Target h :=
    DualNumber.lift ⟨(Algebra.TensorProduct.map (AlgHom.id k R) (incl k h),
      eps (k := k) (R := R) h),
      eps_mul_self h, fun _ => Commute.all _ _⟩
  have hζ : ∀ x, Algebra.TensorProduct.map (AlgHom.id k R) (incl k h) x =
      ζ (inlAlgHom k (R ⊗[k] A) (R ⊗[k] A) x) := fun x ↦ by
    simp [ζ, DualNumber.lift_apply_apply]
  obtain ⟨p, hp, -⟩ := T.dualHom.existsUnique_extend (χ := ζ) hζ G
  refine ⟨p.comp f hζ, fun a ↦ ?_⟩
  refine (congrArg p.toAlgHom (hf a)).trans ?_
  rw [map_add, map_mul, p.map_algebraMap]
  have e : ζ (inr 1) = eps (k := k) (R := R) h := by simp [ζ, DualNumber.lift_apply_apply]
  rw [e]
  exact congrArg₂ (fun s t ↦ s + algebraMap _ Tz.A (eps (k := k) (R := R) h) * t)
    (DFunLike.congr_fun hp a)
    (DFunLike.congr_fun hp _)

variable {T' : AffineTorsor k H (R ⊗[k] (A ⧸ Ideal.span {h}))}
  (π : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k (Ideal.span {h}))) T T')

omit [Algebra.FiniteType k H] in
/-- The kernel of the reduction modulo `h` is the multiples of `h`. -/
theorem exists_eq_mul_of_apply_eq_zero {y : T.A} (hy : π.toAlgHom y = 0) :
    ∃ w, algebraMap _ T.A ((1 : R) ⊗ₜ[k] h) * w = y := by
  let J : Ideal T.A := Ideal.span {algebraMap _ T.A ((1 : R) ⊗ₜ[k] h)}
  let ρ : R ⊗[k] A →ₐ[k] T.A ⧸ J :=
    (Ideal.Quotient.mkₐ k J).comp (IsScalarTower.toAlgHom k (R ⊗[k] A) T.A)
  let v : R ⊗[k] (A ⧸ Ideal.span {h}) →ₐ[k] T.A ⧸ J :=
    Algebra.TensorProduct.lift (ρ.comp Algebra.TensorProduct.includeLeft)
      (Ideal.Quotient.liftₐ _ (ρ.comp Algebra.TensorProduct.includeRight) fun x hx ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
        rw [map_mul]
        have h₀ : ρ (Algebra.TensorProduct.includeRight h) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.mem_span_singleton_self _)
        exact mul_eq_zero_of_left h₀ _)
      fun _ _ ↦ Commute.all _ _
  obtain ⟨g, ⟨hg, -⟩, -⟩ := π.existsUnique_algHom (Ideal.Quotient.mkₐ k J) v fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a =>
      refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul _ _ _ r
        (Ideal.Quotient.mk (Ideal.span {h}) a)).symm
      show ρ (r ⊗ₜ a) = ρ (r ⊗ₜ 1) * ρ (1 ⊗ₜ a)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have := (DFunLike.congr_fun hg y).symm.trans ((congrArg g hy).trans (map_zero g))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 this)
  exact ⟨w, (mul_comm _ _).trans hw⟩

omit [Algebra.FiniteType k H] in
/-- The map to the dual numbers of the reduction modulo `h`. -/
theorem exists_toDualTarget :
    ∃ (ξ : R ⊗[k] Target h →ₐ[k] DualNumber (R ⊗[k] (A ⧸ Ideal.span {h})))
      (q : Hom ξ Tz T'.dualTarget),
      (∀ a, q.toAlgHom (G.toAlgHom a) = T'.dualHom.toAlgHom (π.toAlgHom a)) ∧
      ξ (eps (k := k) (R := R) h) = inr 1 ∧
      (∀ x, ξ (Algebra.TensorProduct.map (AlgHom.id k R) (incl k h) x) =
        inl (Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k _) x)) ∧
      ∀ e, (ξ e).fst = Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k _)
        (Algebra.TensorProduct.map (AlgHom.id k R) (red k h) e) := by
  let s : DualNumber (A ⧸ Ideal.span {h}) ≃ₐ[k] DualNumber (A ⧸ Ideal.span {h}) := AlgEquiv.refl
  let m : Target h →ₐ[k] DualNumber (A ⧸ Ideal.span {h}) := Ideal.Quotient.liftₐ _
    (DualNumber.mapAlgHom (Ideal.Quotient.mkₐ k (Ideal.span {h})) 1) fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
      refine (map_mul _ _ _).trans (mul_eq_zero_of_left ?_ _)
      ext <;> simp
  have hm₀ : ∀ z, m (Ideal.Quotient.mk _ z) =
      DualNumber.mapAlgHom (Ideal.Quotient.mkₐ k (Ideal.span {h})) 1 z := fun _ ↦ rfl
  have hr : ∀ z, red k h (Ideal.Quotient.mk _ z) = z.fst := fun _ ↦ rfl
  let ξ := (dualSplit R s).comp (Algebra.TensorProduct.map (AlgHom.id k R) m)
  have hm : ∀ x, m (incl k h x) = inl (Ideal.Quotient.mk (Ideal.span {h}) x) := fun x ↦ by
    refine (hm₀ (inl x)).trans ?_
    ext <;> simp
  have hξi : ∀ x, ξ (Algebra.TensorProduct.map (AlgHom.id k R) (incl k h) x) =
      inl (Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k _) x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, inl_add]
    | tmul r a =>
      refine (congrArg (dualSplit R s) (congrArg (r ⊗ₜ[k] ·) (hm a))).trans ?_
      ext <;> simp [dualSplit_tmul, s]
  obtain ⟨q, hq, -⟩ := G.existsUnique_extend (χ := ξ)
    (χ' := (inlAlgHom k _ _).comp (Algebra.TensorProduct.map (AlgHom.id k R)
      (Ideal.Quotient.mkₐ k (Ideal.span {h}))))
    (fun x ↦ (hξi x).symm) (T'.dualHom.comp π fun _ ↦ rfl)
  refine ⟨ξ, q, fun a ↦ DFunLike.congr_fun hq a, ?_, hξi, fun e ↦ ?_⟩
  · refine (congrArg (dualSplit R s) (congrArg ((1 : R) ⊗ₜ[k] ·)
      (show m (Ideal.Quotient.mk _ (inr 1)) = inr 1 by rw [hm₀]; ext <;> simp))).trans ?_
    ext <;> simp [dualSplit_tmul, s, ← Algebra.TensorProduct.one_def, -DualNumber.inr_eq_smul_eps]
  · induction e using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, fst_add, ha, hb]
    | tmul r e =>
      obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
      refine (congrArg fst (congrArg (dualSplit R s) (congrArg (r ⊗ₜ[k] ·) (hm₀ e)))).trans ?_
      simp [dualSplit_tmul, s, hr]

omit [Algebra.FiniteType k H] in
/-- Multiples of the infinitesimal depend on the reduction modulo `h`. -/
theorem eps_mul_eq_iff (y y' : T.A) :
    algebraMap _ Tz.A (eps (k := k) (R := R) h) * G.toAlgHom y =
      algebraMap _ Tz.A (eps (k := k) (R := R) h) * G.toAlgHom y' ↔
      π.toAlgHom y = π.toAlgHom y' := by
  constructor
  · intro e
    obtain ⟨ξ, q, hq, hε, -, -⟩ := exists_toDualTarget h G π
    have := congrArg (T'.dualPart ∘ q.toAlgHom) e
    simp only [Function.comp_apply, map_mul q.toAlgHom, q.map_algebraMap, hε, hq,
      T'.dualPart_eps_mul] at this
    exact this
  · intro e
    obtain ⟨w, hw⟩ := exists_eq_mul_of_apply_eq_zero h π
      (show π.toAlgHom (y - y') = 0 by rw [map_sub, e, sub_self])
    refine sub_eq_zero.1 ?_
    rw [← mul_sub, ← map_sub, ← hw, map_mul, G.map_algebraMap, ← mul_assoc, ← map_mul,
      eps_mul_incl, map_zero, zero_mul]

variable {hb}

/-- The derivation of a row vanishes on the base. -/
theorem rowDerivation_algebraMap {B : Type u} [CommRing B] [Algebra k B] {U : AffineTorsor k H B}
    (v : U.rows (fun i l ↦ antipode k (d l i))) (x : B) :
    U.rowDerivation hb v (algebraMap B U.A x) = 0 :=
  AffineTorsor.formDerivation_algebraMap _ x

omit [Algebra.FiniteType k H] in
/-- The zero derivation is a connection over zero. -/
theorem isConnectionOver_zero {B : Type u} [CommRing B] [Algebra k B] (U : AffineTorsor k H B) :
    U.IsConnectionOver (0 : Derivation k B B) 0 where
  isEquivariant := LinearMap.ext fun a ↦ by simp
  apply_algebraMap x := by simp

/-- A row is determined by its derivation. -/
theorem rowDerivation_injective {B : Type u} [CommRing B] [Algebra k B] {U : AffineTorsor k H B}
    {v w : U.rows (fun i l ↦ antipode k (d l i))}
    (e : U.rowDerivation hb v = U.rowDerivation hb w) : v = w := by
  obtain ⟨z, -, hu⟩ := (isConnectionOver_zero U).existsUnique_row hb
    ((isConnectionOver_zero U).add_row hb v)
  exact (hu v rfl).trans (hu w (congrArg (0 + ·) e)).symm

/-- **Two rows have one leg exactly when they agree modulo `h`.** -/
theorem eq_iff_mapRows_eq {v w : T.rows (fun i l ↦ antipode k (d l i))}
    {ℓ ℓ' : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (incl k h)) T Tz}
    (hv : IsRowLeg h G hb v ℓ) (hw : IsRowLeg h G hb w ℓ') :
    ℓ = ℓ' ↔ π.mapRows v = π.mapRows w := by
  have key : (ℓ = ℓ') ↔ ∀ a, π.toAlgHom (T.rowDerivation hb v a) =
      π.toAlgHom (T.rowDerivation hb w a) := by
    refine ⟨fun e a ↦ ?_, fun e ↦ Hom.ext (AlgHom.ext fun a ↦ ?_)⟩
    · subst e
      exact (eps_mul_eq_iff h G π _ _).1 (add_left_cancel ((hv a).symm.trans (hw a)))
    · rw [hv, hw, (eps_mul_eq_iff h G π _ _).2 (e a)]
  refine key.trans ⟨fun e ↦ rowDerivation_injective (hb := hb)
    (π.derivation_ext (fun a ↦ ?_) fun x ↦ ?_),
    fun e a ↦ ?_⟩
  · exact (π.apply_rowDerivation hb v a).symm.trans ((e a).trans (π.apply_rowDerivation hb w a))
  · rw [rowDerivation_algebraMap, rowDerivation_algebraMap]
  · rw [π.apply_rowDerivation hb, π.apply_rowDerivation hb, e]

omit [Algebra.FiniteType k H] in
/-- Rows reduce surjectively modulo `h`. -/
theorem surjective_mapRows {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) :
    Function.Surjective (π.mapRows (c := c)) := by
  let ψ := Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k (Ideal.span {h}))
  let _ : Algebra (R ⊗[k] A) (R ⊗[k] (A ⧸ Ideal.span {h})) := ψ.toRingHom.toAlgebra
  let _ : Algebra (R ⊗[k] A) T'.A := ((algebraMap _ T'.A).comp ψ.toRingHom).toAlgebra
  have : IsScalarTower (R ⊗[k] A) (R ⊗[k] (A ⧸ Ideal.span {h})) T'.A :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : T.rows c →ₗ[R ⊗[k] A] T'.rows c :=
    { toFun := π.mapRows
      map_add' := map_add π.mapRows
      map_smul' := fun x v ↦ (π.mapRows_smul x v).trans (algebraMap_smul _ x _) }
  intro v'
  obtain ⟨t, rfl⟩ := (π.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl).2 v'
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | tmul x v =>
    obtain ⟨y, rfl⟩ := TensorProduct.map_surjective (g := (LinearMap.id : R →ₗ[k] R))
      (g' := (Ideal.Quotient.mkₐ k (Ideal.span {h})).toLinearMap) Function.surjective_id
      Ideal.Quotient.mk_surjective x
    exact ⟨y • v, (π.mapRows_smul y v).trans (LinearMap.liftBaseChange_tmul (l := g) ..).symm⟩

include π in
/-- **Every leg reducing to the identity is the leg of a row.** -/
theorem exists_isRowLeg_of_retract (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (Q : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (red k h)) Tz T)
    (hQ : ∀ a, Q.toAlgHom (G.toAlgHom a) = a)
    (ℓ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (incl k h)) T Tz)
    (hℓ : ∀ a, Q.toAlgHom (ℓ.toAlgHom a) = a) : ∃ v, IsRowLeg h G hb v ℓ := by
  obtain ⟨ξ, q, hq, hε, hξi, hξf⟩ := exists_toDualTarget h G π
  let μ := Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k (Ideal.span {h}))
  obtain ⟨f, hf, -⟩ := π.existsUnique_extend (χ := inlAlgHom k _ _)
    (χ' := (inlAlgHom k _ _).comp μ) (fun _ ↦ rfl) (q.comp ℓ fun x ↦ (hξi x).symm)
  have hret : ∀ z, T'.dualRetract.toAlgHom (q.toAlgHom z) = π.toAlgHom (Q.toAlgHom z) := by
    refine DFunLike.congr_fun (G.algHom_ext (h := T'.dualRetract.toAlgHom.comp q.toAlgHom)
      (h' := π.toAlgHom.comp Q.toAlgHom) (fun a ↦ ?_) fun e ↦ ?_)
    · simp only [AlgHom.comp_apply, hq, T'.dualRetract_dualHom, hQ]
    · simp only [AlgHom.comp_apply, q.map_algebraMap, T'.dualRetract.map_algebraMap,
        Q.map_algebraMap, π.map_algebraMap]
      exact congrArg _ (hξf e)
  have hπ : ∀ a, T'.dualRetract.toAlgHom (f.toAlgHom (π.toAlgHom a)) = π.toAlgHom a := fun a ↦ by
    rw [show f.toAlgHom (π.toAlgHom a) = _ from DFunLike.congr_fun hf a]
    exact (hret _).trans (congrArg π.toAlgHom (hℓ a))
  obtain ⟨δ, hδ, hd, hδf⟩ := AffineTorsor.exists_derivation_of_dualHom (d := fun _ ↦ 0)
    (fun x ↦ by simp) f
    (DFunLike.congr_fun (π.algHom_ext (h := T'.dualRetract.toAlgHom.comp f.toAlgHom)
      (h' := AlgHom.id k T'.A) hπ fun e ↦ by
        simp only [AlgHom.comp_apply, f.map_algebraMap, T'.dualRetract.map_algebraMap]
        rfl))
  obtain ⟨v', hv', -⟩ := (isConnectionOver_zero T').existsUnique_row hb
    (δ' := δ) ⟨hδ, fun x ↦ by simpa using hd x⟩
  obtain ⟨v, rfl⟩ := surjective_mapRows h π hc v'
  refine ⟨v, fun a ↦ ?_⟩
  obtain ⟨x, y, e⟩ := exists_eq_add h G (ℓ.toAlgHom a)
  have hQε : ∀ z, Q.toAlgHom (algebraMap _ Tz.A (eps (k := k) (R := R) h) * z) = 0 := fun z ↦ by
    rw [map_mul, Q.map_algebraMap,
      show Algebra.TensorProduct.map (AlgHom.id k R) (red k h) (eps (k := k) (R := R) h) = 0 from
        (congrArg ((1 : R) ⊗ₜ[k] ·) (fst_inr A (1 : A))).trans (TensorProduct.tmul_zero _ _),
      map_zero, zero_mul]
  have hxa : x = a := by
    have := hℓ a
    rwa [e, map_add, hQ, hQε, add_zero] at this
  subst hxa
  rw [e]
  refine congrArg _ ((eps_mul_eq_iff h G π _ _).2 ?_)
  have hy : T'.dualPart (q.toAlgHom (ℓ.toAlgHom x)) = π.toAlgHom y := by
    rw [e, map_add, map_mul, q.map_algebraMap, hε, hq, hq, map_add, T'.dualPart_dualHom, zero_add,
      T'.dualPart_eps_mul]
  have hfx : f.toAlgHom (π.toAlgHom x) = q.toAlgHom (ℓ.toAlgHom x) := DFunLike.congr_fun hf x
  rw [← hy, ← hfx, ← hδf, hv', Derivation.add_apply, π.apply_rowDerivation hb]
  simp

variable {R₂ : Type u} [CommRing R₂] [Algebra k R₂] {T₂ : AffineTorsor k H (R₂ ⊗[k] A)} {h}
  {Tz₂ : AffineTorsor k H (R₂ ⊗[k] Target h)}
  {G₂ : Hom (Algebra.TensorProduct.map (AlgHom.id k R₂) (incl k h)) T₂ Tz₂} {χ : R →ₐ[k] R₂}

/-- **Legs of rows are natural.** -/
theorem IsRowLeg.natural {v : T.rows (fun i l ↦ antipode k (d l i))}
    {ℓ : Hom (Algebra.TensorProduct.map (AlgHom.id k R) (incl k h)) T Tz}
    (hv : IsRowLeg h G hb v ℓ) (φ : Hom (Algebra.TensorProduct.map χ (AlgHom.id k A)) T T₂)
    (θ : Hom (Algebra.TensorProduct.map χ (AlgHom.id k (Target h))) Tz Tz₂)
    (hθ : ∀ a, θ.toAlgHom (G.toAlgHom a) = G₂.toAlgHom (φ.toAlgHom a))
    {ℓ₂ : Hom (Algebra.TensorProduct.map (AlgHom.id k R₂) (incl k h)) T₂ Tz₂}
    (hw : IsRowLeg h G₂ hb (φ.mapRows v) ℓ₂) (a : T.A) :
    θ.toAlgHom (ℓ.toAlgHom a) = ℓ₂.toAlgHom (φ.toAlgHom a) := by
  rw [hv, hw, map_add, map_mul, θ.map_algebraMap, hθ, hθ, φ.apply_rowDerivation hb]
  simp [-DualNumber.inr_eq_smul_eps]

end LanglandsSpectral.PolarLeg

end
