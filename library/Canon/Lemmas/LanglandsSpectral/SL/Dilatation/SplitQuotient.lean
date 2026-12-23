import Canon.DerivedGeometry.DG.TensorMaps
import Canon.Lemmas.DerivedGeometry.Cells.PushExtension
import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulCells

/-!
# Quotients by a regular cycle of degree zero, split by linear maps

A map `q : B ⟶ C` of commutative dg algebras is the quotient by a cycle `h` of degree zero that is
regular, split by graded linear maps `s` and `D`, when `q h = 0`, `s` is a section of `q`, `D`
divides by `h` and `h * D p + s (q p) = p`.  So `h` is injective and generates the kernel, and this
persists after adjoining free generators and after tensoring with an algebra.

## Main definitions and results

* `LanglandsSpectral.IsSplitQuotient`: the condition, with `mul_left_cancel` and `mul_divide`.
* `LanglandsSpectral.IsSplitQuotient.ofIso`: transport along an isomorphism.
* `LanglandsSpectral.IsSplitQuotient.tensor`: tensoring with an algebra.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {B B' C : CommDGAlgCat.{u} k}

/-- `q` is the quotient by the regular cycle `h`, split by the linear maps `s` and `D`. -/
structure IsSplitQuotient (q : B ⟶ C) (h : zeroCycles B) (s : C.obj.carrier →ₗ[k] B.obj.carrier)
    (D : B.obj.carrier →ₗ[k] B.obj.carrier) : Prop where
  map_cycle : q.hom.toAlgHom h.1 = 0
  section_mem : ∀ {N : ℤ} {c}, c ∈ C.obj.deg N → s c ∈ B.obj.deg N
  divide_mem : ∀ {N : ℤ} {p}, p ∈ B.obj.deg N → D p ∈ B.obj.deg N
  map_section : ∀ c, q.hom.toAlgHom (s c) = c
  divide_mul : ∀ p, D (h.1 * p) = p
  mul_divide_add : ∀ p, h.1 * D p + s (q.hom.toAlgHom p) = p

namespace IsSplitQuotient

variable {q : B ⟶ C} {h : zeroCycles B} {s : C.obj.carrier →ₗ[k] B.obj.carrier}
  {D : B.obj.carrier →ₗ[k] B.obj.carrier}

/-- The cycle is regular. -/
theorem mul_left_cancel (H : IsSplitQuotient q h s D) {p p' : B.obj.carrier}
    (e : h.1 * p = h.1 * p') : p = p' := by
  rw [← H.divide_mul p, e, H.divide_mul]

/-- The cycle divides the kernel. -/
theorem mul_divide (H : IsSplitQuotient q h s D) {p : B.obj.carrier}
    (hp : q.hom.toAlgHom p = 0) : h.1 * D p = p := by
  simpa [hp] using H.mul_divide_add p

/-- Multiples of the cycle map to zero. -/
theorem map_mul (H : IsSplitQuotient q h s D) (p : B.obj.carrier) :
    q.hom.toAlgHom (h.1 * p) = 0 := by
  rw [_root_.map_mul, H.map_cycle, zero_mul]

/-- The quotient is surjective. -/
theorem surjective (H : IsSplitQuotient q h s D) : Function.Surjective q.hom.toAlgHom :=
  fun c => ⟨s c, H.map_section c⟩

/-- Split quotients transport along isomorphisms of the source. -/
theorem ofIso (H : IsSplitQuotient q h s D) (σ : B' ≅ B) {q' : B' ⟶ C} (hq : σ.hom ≫ q = q')
    (h' : zeroCycles B') (hh : σ.hom.hom.toAlgHom h'.1 = h.1) :
    IsSplitQuotient q' h' (σ.inv.hom.toAlgHom.toLinearMap ∘ₗ s)
      (σ.inv.hom.toAlgHom.toLinearMap ∘ₗ D ∘ₗ σ.hom.hom.toAlgHom.toLinearMap) := by
  subst hq
  have h₁ : ∀ p, σ.hom.hom.toAlgHom (σ.inv.hom.toAlgHom p) = p := fun p =>
    congrArg (fun F : B ⟶ B => F.hom.toAlgHom p) σ.inv_hom_id
  have h₂ : ∀ p, σ.inv.hom.toAlgHom (σ.hom.hom.toAlgHom p) = p := fun p =>
    congrArg (fun F : B' ⟶ B' => F.hom.toAlgHom p) σ.hom_inv_id
  refine ⟨(congrArg q.hom.toAlgHom hh).trans H.map_cycle,
    fun hc => σ.inv.hom.map_mem (H.section_mem hc),
    fun hp => σ.inv.hom.map_mem (H.divide_mem (σ.hom.hom.map_mem hp)),
    fun c => (congrArg q.hom.toAlgHom (h₁ _)).trans (H.map_section c), fun p => ?_, fun p => ?_⟩
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, _root_.map_mul, hh, H.divide_mul]
    exact h₂ p
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    conv_lhs => arg 1; arg 1; rw [← h₂ h'.1, hh]
    rw [← _root_.map_mul, ← map_add]
    exact (congrArg σ.inv.hom.toAlgHom (H.mul_divide_add _)).trans (h₂ p)

section Cells

variable [Algebra ℚ k] (E : CellExtension B)

attribute [local instance] CellExtension.order

/-- A linear map acting on the coefficients of free extensions. -/
noncomputable def coeffMap {X Y : CommDGAlgCat.{u} k} {ι : Type u} (n : ι → ℕ)
    (f : X.obj.carrier →ₗ[k] Y.obj.carrier) : FreeExtension X n →ₗ[k] FreeExtension Y n :=
  Finsupp.mapRange.linearMap (α := FreeExtension.Exponent n) f

omit [Algebra ℚ k] in
/-- A coefficient map acts on the terms of a free extension coefficientwise. -/
theorem coeffMap_monomial {X Y : CommDGAlgCat.{u} k} (f : X.obj.carrier →ₗ[k] Y.obj.carrier)
    {ι : Type u} {n : ι → ℕ} (e : ι →₀ ℕ) (a : X.obj.carrier) :
    coeffMap n f (FreeExtension.monomial X n e a) = FreeExtension.monomial Y n e (f a) := by
  by_cases he : FreeExtension.IsAllowed n e
  · rw [FreeExtension.monomial_coe ⟨e, he⟩, FreeExtension.monomial_coe ⟨e, he⟩]
    exact Finsupp.mapRange_single (hf := map_zero f)
  · rw [FreeExtension.monomial_of_not_isAllowed he, FreeExtension.monomial_of_not_isAllowed he]
    exact map_zero _

omit [Algebra ℚ k] in
/-- A coefficient map that keeps degrees does so on free extensions. -/
theorem coeffMap_mem {X Y : CommDGAlgCat.{u} k} {f : X.obj.carrier →ₗ[k] Y.obj.carrier}
    {ι : Type u} {n : ι → ℕ} (hf : ∀ {N : ℤ} {a}, a ∈ X.obj.deg N → f a ∈ Y.obj.deg N) {N : ℤ}
    {p : FreeExtension X n} (hp : p ∈ FreeExtension.deg X n N) :
    coeffMap n f p ∈ FreeExtension.deg Y n N :=
  fun e => hf (hp e)

/-- Adjoining free generators keeps the identities of a split quotient. -/
theorem pushCoeff_identities (H : IsSplitQuotient q h s D) :
    E.pushCoeff q (FreeExtension.monomial B E.degree 0 h.1) = 0 ∧
      (∀ c, E.pushCoeff q (coeffMap E.degree s c) = c) ∧
      (∀ p, coeffMap E.degree D (FreeExtension.monomial B E.degree 0 h.1 * p) = p) ∧
      ∀ p, FreeExtension.monomial B E.degree 0 h.1 * coeffMap E.degree D p +
        coeffMap E.degree s (E.pushCoeff q p) = p := by
  let h₀ : FreeExtension B E.degree := FreeExtension.monomial B E.degree 0 h.1
  let D' : FreeExtension B E.degree →ₗ[k] FreeExtension B E.degree :=
    coeffMap E.degree D
  let s' : FreeExtension C E.degree →ₗ[k] FreeExtension B E.degree := coeffMap E.degree s
  have hmul : ∀ e a, h₀ * FreeExtension.monomial B E.degree e a =
      FreeExtension.monomial B E.degree e (h.1 * a) := fun e a => by
    rw [FreeExtension.monomial_mul_monomial]
    simp
  have hD : ∀ e a, D' (FreeExtension.monomial B E.degree e a) =
      FreeExtension.monomial B E.degree e (D a) := coeffMap_monomial D
  have hs : ∀ e a, s' (FreeExtension.monomial C E.degree e a) =
      FreeExtension.monomial B E.degree e (s a) := coeffMap_monomial s
  have hq := E.pushCoeff_monomial q
  have h₀q : E.pushCoeff q h₀ = 0 := by rw [hq, H.map_cycle, map_zero]
  have hqs : ∀ c, E.pushCoeff q (s' c) = c := fun c => by
    induction c using FreeExtension.induction_homogeneous with
    | zero => simp
    | add c c' hc hc' => rw [map_add, map_add, hc, hc']
    | mono e i a _ => rw [hs, hq, H.map_section]
  have hDh : ∀ p, D' (h₀ * p) = p := fun p => by
    induction p using FreeExtension.induction_homogeneous with
    | zero => simp
    | add p p' hp hp' => rw [mul_add, map_add, hp, hp']
    | mono e i a _ => rw [hmul, hD, H.divide_mul]
  have hdec : ∀ p, h₀ * D' p + s' (E.pushCoeff q p) = p := fun p => by
    induction p using FreeExtension.induction_homogeneous with
    | zero => simp
    | add p p' hp hp' =>
      rw [map_add, map_add, map_add, mul_add, add_add_add_comm, hp, hp']
    | mono e i a _ => rw [hD, hmul, hq, hs, ← map_add, H.mul_divide_add]
  exact ⟨h₀q, hqs, hDh, hdec⟩

end Cells

section OneCell

variable [Algebra ℚ k] {a : B.obj.carrier} (ha : a ∈ B.obj.deg 0) (hda : B.obj.d a = 0)
  {a' : C.obj.carrier} (ha' : a' ∈ C.obj.deg 0) (hda' : C.obj.d a' = 0)

attribute [local instance] CellExtension.order

/-- The map of cells over `q` is the action on coefficients. -/
theorem oneCellMap_apply (q : B ⟶ C) (hqa : q.hom.toAlgHom a = a')
    (p : FreeExtension B (DerivedGeometry.oneCell ha hda).degree) :
    (oneCellMap q ha hda ha' hda' hqa).hom.toAlgHom p =
      (DerivedGeometry.oneCell ha hda).pushCoeff q p := by
  let _ : LinearOrder PUnit.{u + 1} := (DerivedGeometry.oneCell ha hda).order
  refine DFunLike.congr_fun (FreeExtension.algHom_ext
    (f := (oneCellMap q ha hda ha' hda' hqa).hom.toAlgHom)
    (g := (DerivedGeometry.oneCell ha hda).pushCoeff q) (fun x => ?_) fun i => ?_) p
  · exact (congrArg (fun F : B ⟶ (DerivedGeometry.oneCell ha' hda').total => F.hom.toAlgHom x)
      (incl_oneCellMap q ha hda ha' hda' hqa)).trans
        ((DerivedGeometry.oneCell ha hda).pushCoeff_coeff q x).symm
  · exact (oneCellMap_gen q ha hda ha' hda' hqa).trans
      ((DerivedGeometry.oneCell ha hda).pushCoeff_gen q i).symm

/-- **Attaching a cell of degree one along matching cycles keeps split quotients.** -/
theorem oneCell (H : IsSplitQuotient q h s D) (hqa : q.hom.toAlgHom a = a') :
    IsSplitQuotient (oneCellMap q ha hda ha' hda' hqa)
      (zeroCyclesMap (DerivedGeometry.oneCell ha hda).incl h)
      (coeffMap (DerivedGeometry.oneCell ha hda).degree s)
      (coeffMap (DerivedGeometry.oneCell ha hda).degree D) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pushCoeff_identities (DerivedGeometry.oneCell ha hda) H
  refine ⟨?f1, ?f2, ?f3, ?f4, ?f5, ?f6⟩
  case f1 => exact (oneCellMap_apply ha hda ha' hda' q hqa _).trans h₁
  case f2 => exact fun hc => coeffMap_mem H.section_mem hc
  case f3 => exact fun hp => coeffMap_mem H.divide_mem hp
  case f4 => exact fun c => (oneCellMap_apply ha hda ha' hda' q hqa _).trans (h₂ c)
  case f5 => exact h₃
  case f6 =>
    intro p
    have e := oneCellMap_apply ha hda ha' hda' q hqa p
    rw [e]
    exact h₄ p

end OneCell

section Tensor

variable (F : CommDGAlgCat.{u} k)

/-- A linear map on the first factor of a tensor product. -/
noncomputable def tensorLinear {X Y : CommDGAlgCat.{u} k}
    (f : X.obj.carrier →ₗ[k] Y.obj.carrier) : TensorCarrier X F →ₗ[k] TensorCarrier Y F :=
  (GradedTensorProduct.of k Y.obj.deg F.obj.deg).toLinearMap ∘ₗ
    TensorProduct.map f LinearMap.id ∘ₗ
    (GradedTensorProduct.of k X.obj.deg F.obj.deg).symm.toLinearMap

theorem tensorLinear_tm {X Y : CommDGAlgCat.{u} k} (f : X.obj.carrier →ₗ[k] Y.obj.carrier)
    (a : X.obj.carrier) (b : F.obj.carrier) : tensorLinear F f (tm a b) = tm (f a) b :=
  rfl

theorem tensorLinear_mem {X Y : CommDGAlgCat.{u} k} {f : X.obj.carrier →ₗ[k] Y.obj.carrier}
    (hf : ∀ {N : ℤ} {a}, a ∈ X.obj.deg N → f a ∈ Y.obj.deg N) {N : ℤ} {x : TensorCarrier X F}
    (hx : x ∈ tensorDeg X F N) : tensorLinear F f x ∈ tensorDeg Y F N := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [tensorLinear_tm]
    exact tm_mem (hf ha) hb

/-- **Tensoring keeps split quotients.** -/
theorem tensor (H : IsSplitQuotient q h s D) :
    IsSplitQuotient (tensorMap q (𝟙 F)) (zeroCyclesMap (tensorLeft B F) h) (tensorLinear F s)
      (tensorLinear F D) := by
  let h₀ : TensorCarrier B F := tm h.1 1
  let q' : TensorCarrier B F →ₗ[k] TensorCarrier C F := tensorMapLinear q (𝟙 F)
  have hmul : ∀ (i : ℤ) (a : B.obj.carrier) (b : F.obj.carrier), a ∈ B.obj.deg i →
      h₀ * tm a b = tm (h.1 * a) b := fun i a b ha => by
    rw [tm_mul h.1 b (SetLike.one_mem_graded F.obj.deg) ha]
    simp
  have hq : ∀ a b, q' (tm a b) = tm (q.hom.toAlgHom a) b := fun a b => rfl
  have h₀q : q' h₀ = 0 := (congrArg (tm · _) H.map_cycle).trans (zero_tm _)
  have hqs : ∀ c, q' (tensorLinear F s c) = c := fun c => by
    induction c using tensor_induction with
    | h0 => simp
    | hadd c c' hc hc' => rw [map_add, map_add, hc, hc']
    | h i j a b _ _ => rw [tensorLinear_tm, hq, H.map_section]
  have hDh : ∀ p, tensorLinear F D (h₀ * p) = p := fun p => by
    induction p using tensor_induction with
    | h0 => simp
    | hadd p p' hp hp' => rw [mul_add, map_add, hp, hp']
    | h i j a b ha _ => rw [hmul i a b ha, tensorLinear_tm, H.divide_mul]
  have hdec : ∀ p, h₀ * tensorLinear F D p + tensorLinear F s (q' p) = p := fun p => by
    induction p using tensor_induction with
    | h0 => simp
    | hadd p p' hp hp' =>
      rw [map_add, map_add, map_add, mul_add, add_add_add_comm, hp, hp']
    | h i j a b ha _ =>
      rw [tensorLinear_tm, hmul i _ b (H.divide_mem ha), hq, tensorLinear_tm, ← add_tm,
        H.mul_divide_add]
  exact ⟨h₀q, fun hc => tensorLinear_mem F H.section_mem hc,
    fun hp => tensorLinear_mem F H.divide_mem hp, hqs, hDh, hdec⟩

end Tensor

end IsSplitQuotient

end LanglandsSpectral
