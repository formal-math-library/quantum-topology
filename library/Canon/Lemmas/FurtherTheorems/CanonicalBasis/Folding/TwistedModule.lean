import Canon.Lemmas.GradedModule.PositiveFrame
import Canon.Lemmas.KLR.Positivity.RealFrame
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.SeqPart
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Twist

/-!
# Graded modules with a semilinear automorphism

Let an automorphism `σ` of the algebra `R(N)` of a quiver permute the idempotents of the sequences.
A twisted module is a graded module with a `σ`-semilinear automorphism `φ` of finite order. For an
element `u` that leads from the image of a sequence `s` back to `s`, the map `u φ` acts on every
component of `1_s M`, and has a trace there.

* `KLRAlgebra.TwistedModule`: the twisted modules.
* `KLRAlgebra.TwistedModule.partTrace`: the traces.
* `KLRAlgebra.TwistedModule.single`: the module of an idempotent of degree `0`.
* `KLRAlgebra.exists_twistedModule`: the module of a twisted piece.
-/

open CategoryTheory IdemModule QuantumGroup QuantumGroup.PositivityRoute

noncomputable section

namespace KLRAlgebra

/-- A map of finite order is bijective. -/
private theorem bijective_of_iterate_eq_id {α : Type*} {f : α → α} {k : ℕ} (hk : 0 < k)
    (h : f^[k] = id) : Function.Bijective f := by
  have h1 := Function.bijOn_periodicPts f
  rw [show Function.periodicPts f = Set.univ from
    Set.eq_univ_of_forall fun x => ⟨k, hk, congrFun h x⟩] at h1
  exact Set.bijOn_univ.1 h1

variable {I : Type} {c : I → I → ℤ} {Q : I → I → MvPolynomial (Fin 2) ℝ}
  [Fact (IsHomogeneous c Q)] {N : Multiset I}

variable (c) in
/-- A graded module with a semilinear automorphism of finite order that preserves the degree. -/
structure TwistedModule (σ : KLRAlgebra Q N ≃ₐ[ℝ] KLRAlgebra Q N) where
  /-- The module. -/
  module : GradedModuleCatB (grading c Q N)
  /-- The automorphism. -/
  map : module ≃+ module
  /-- The automorphism is semilinear. -/
  map_smul : ∀ (a : KLRAlgebra Q N) (m : module), map (a • m) = σ a • map m
  /-- The automorphism preserves the degree. -/
  map_mem : ∀ {n : ℤ} {m : module}, m ∈ module.deg n → map m ∈ module.deg n
  /-- The automorphism has finite order. -/
  exists_iterate : ∃ k > 0, map^[k] = id

namespace TwistedModule

variable {σ : KLRAlgebra Q N ≃ₐ[ℝ] KLRAlgebra Q N} (M : TwistedModule c σ)

/-- The map `u φ` on a component of `1_s M`, for an element `u` of `1_s R` of degree `0`. -/
def partMap {s : Seq N} {u : KLRAlgebra Q N} (hu : u ∈ grading c Q N 0) (hs : idem Q s * u = u)
    (n : ℤ) : seqPart M.module s n →ₗ[ℝ] seqPart M.module s n where
  toFun m := ⟨u • M.map m, by
    have h1 := M.module.smul_mem hu (M.map_mem m.2.1)
    rw [zero_add] at h1
    exact ⟨h1, by rw [smul_smul, hs]⟩⟩
  map_add' m m' := Subtype.ext (by simp)
  map_smul' r m := Subtype.ext <| by
    change u • M.map (algebraMap ℝ (KLRAlgebra Q N) r • (m : M.module)) =
      algebraMap ℝ (KLRAlgebra Q N) r • u • M.map m
    rw [M.map_smul, AlgEquiv.commutes, smul_smul, ← Algebra.commutes, ← smul_smul]

/-- The trace of `u φ` on a component of `1_s M`. -/
def partTrace {s : Seq N} {u : KLRAlgebra Q N} (hu : u ∈ grading c Q N 0) (hs : idem Q s * u = u)
    (n : ℤ) : ℝ := LinearMap.trace ℝ _ (M.partMap hu hs n)

end TwistedModule

section Single

variable (σ : KLRAlgebra Q N ≃ₐ[ℝ] KLRAlgebra Q N) {e v : KLRAlgebra Q N} (he : e * e = e)
  (he0 : e ∈ grading c Q N 0) (hv : v * e = v) (a : ℤ)

/-- The map `x ↦ σ(x) v` of the module `R e {a}`. -/
def singleMap : (Datum.single e he he0 a).module →+ (Datum.single e he he0 a).module :=
  AddMonoidHom.mk' (fun x : carrier _ => (⟨fun _ => σ (x.1 ()) * v, mem_carrier.2 <| funext fun _ =>
      by simp [Matrix.vecMul, dotProduct, Datum.single, mul_assoc, hv]⟩ : carrier _))
    fun _ _ => Subtype.ext <| funext fun _ =>
      (congrArg (· * v) (map_add σ _ _)).trans (add_mul _ _ _)

variable {σ}

/-- If `σ` and `v` have finite order, the map `x ↦ σ(x) v` has finite order. -/
theorem iterate_singleMap {k : ℕ} (h : σ^[k] = id) (h' : (fun x => σ x * v)^[k] e = e) :
    (singleMap σ he he0 hv a)^[k] = id := by
  have h1 : ∀ (n : ℕ) (x : carrier (Datum.single e he he0 a).matrix),
      ((singleMap σ he he0 hv a)^[n] x : carrier _).1 () =
        σ^[n] (x.1 ()) * (fun x => σ x * v)^[n] e := by
    intro n x
    induction n with
    | zero => exact (Datum.single_coe_mul e he he0 a x).symm
    | succ n ih =>
      refine (congrArg (fun y : carrier _ => y.1 ()) (Function.iterate_succ_apply' _ _ _)).trans ?_
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← mul_assoc, ← map_mul, ← ih]
      rfl
  refine funext fun x => Subtype.ext (funext fun _ => (h1 k x).trans ?_)
  rw [h, h']
  exact Datum.single_coe_mul e he he0 a x

/-- The module `R e {a}` with the automorphism `x ↦ σ(x) v`. -/
def TwistedModule.single (hσ : ∀ {n x}, x ∈ grading c Q N n → σ x ∈ grading c Q N n)
    (hv0 : v ∈ grading c Q N 0) (hk : ∃ k > 0, σ^[k] = id ∧ (fun x => σ x * v)^[k] e = e) :
    TwistedModule c σ where
  module := (Datum.single e he he0 a).module
  map := AddEquiv.ofBijective (singleMap σ he he0 hv a) <| by
    obtain ⟨k, hk, h, h'⟩ := hk
    exact bijective_of_iterate_eq_id hk (iterate_singleMap he he0 hv a h h')
  map_smul b m := Subtype.ext (funext fun _ => by
    change σ (b * _) * v = σ b * (σ _ * v)
    rw [map_mul, mul_assoc])
  map_mem {n m} hm i := by
    have h1 := SetLike.mul_mem_graded (hσ (hm i)) hv0
    rwa [add_zero] at h1
  exists_iterate := by
    obtain ⟨k, hk, h, h'⟩ := hk
    exact ⟨k, hk, iterate_singleMap he he0 hv a h h'⟩

end Single

attribute [local instance] fintype_word

variable [Fintype I] [LinearOrder I] {Γ : Quiver I} (C : CartanDatum I)
  (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y) (hC : ∀ x, C.pairing x x = 2)
  (hc : ∀ x y, c x y = C.pairing x y) [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))]
  {σ : KLRAlgebra (orientedDatum (k := ℝ) Γ) N ≃ₐ[ℝ] KLRAlgebra (orientedDatum (k := ℝ) Γ) N}
  {r : Seq N → Seq N} {τ : Twist ((operatorLaws C hC).wordHoms (seqWeight N))}

section Matrix

variable {n : ℤ} {a : KLRAlgebra (orientedDatum (k := ℝ) Γ) N} {x y : Word (seqWeight N)}
  {f : Module.End ℝ (Pol (seqWeight N))}

include hΓ hC hc

/-- The entries of an element of degree `n` are operators of degree `n`. -/
theorem operatorMatrixHom_apply_mem (ha : a ∈ grading c _ N n) (x y : Word (seqWeight N)) :
    operatorMatrixHom Γ a x y ∈ gradedOperators C (seqWeight N) y x n := by
  have h := Submodule.mem_map_of_mem (f := (operatorMatrixHom Γ).toLinearMap) ha
  rw [map_operatorMatrixHom Γ C hΓ hC c hc] at h
  exact h x y

/-- Every operator is the only entry of an element of its degree. -/
theorem exists_operatorMatrixHom_eq_single (hf : f ∈ gradedOperators C (seqWeight N) x y n) :
    ∃ a ∈ grading c (orientedDatum Γ) N n, operatorMatrixHom Γ a = Matrix.single y x f := by
  have h := single_mem_operatorMatrices hf
  rw [← map_operatorMatrixHom Γ C hΓ hC c hc] at h
  exact h

omit hΓ hc [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))]

variable (hr : ∀ s, seqWord (r s) = τ.obj (seqWord s))
  (hσ : ∀ j i a, operatorEntry Γ (r j) (r i) (σ a) = τ.map (operatorEntry Γ j i a))

include hr hσ

/-- The entries of an image under the automorphism. -/
theorem operatorMatrixHom_twist (a : KLRAlgebra (orientedDatum (k := ℝ) Γ) N)
    (x y : Word (seqWeight N)) :
    operatorMatrixHom Γ (σ a) (τ.obj x) (τ.obj y) = τ.map (operatorMatrixHom Γ a x y) := by
  obtain ⟨j, rfl⟩ := seqWord_bijective.2 x
  obtain ⟨i, rfl⟩ := seqWord_bijective.2 y
  rw [← hr, ← hr, operatorMatrixHom_apply, operatorMatrixHom_apply, hσ]

/-- The image of an element with one entry has one entry. -/
theorem operatorMatrixHom_twist_single (h : operatorMatrixHom Γ a = Matrix.single x y f) :
    operatorMatrixHom Γ (σ a) = Matrix.single (τ.obj x) (τ.obj y) (τ.map f) := by
  have hτ := bijective_of_iterate_eq_id τ.order_pos τ.iterate_obj
  refine Matrix.ext fun j i => ?_
  obtain ⟨j, rfl⟩ := hτ.2 j
  obtain ⟨i, rfl⟩ := hτ.2 i
  simp only [operatorMatrixHom_twist C hC hr hσ, h, Matrix.single_apply, hτ.1.eq_iff,
    apply_ite τ.map, map_zero]

/-- The automorphism has finite order. -/
theorem iterate_twist : σ^[τ.order] = id := by
  have h : ∀ n a x y, operatorMatrixHom Γ (σ^[n] a) (τ.obj^[n] x) (τ.obj^[n] y) =
      τ.map^[n] (operatorMatrixHom Γ a x y) := by
    intro n a x y
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', operatorMatrixHom_twist C hC hr hσ, ih]
  refine funext fun a => operatorMatrixHom_injective Γ (Matrix.ext fun x y => ?_)
  have h1 := h τ.order a x y
  rwa [τ.iterate_obj, τ.iterate_map] at h1

include hΓ hc in
/-- The automorphism preserves the degree. -/
theorem twist_mem_grading [Fact (IsHomogeneous c (orientedDatum (k := ℝ) Γ))]
    (ha : a ∈ grading c _ N n) : σ a ∈ grading c _ N n := by
  have hτ := bijective_of_iterate_eq_id τ.order_pos τ.iterate_obj
  have h : operatorMatrixHom Γ (σ a) ∈ operatorMatrices C (seqWeight N) n := fun x y => by
    obtain ⟨x, rfl⟩ := hτ.2 x
    obtain ⟨y, rfl⟩ := hτ.2 y
    rw [operatorMatrixHom_twist C hC hr hσ]
    exact τ.map_mem (operatorMatrixHom_apply_mem C hΓ hC hc ha x y)
  rw [← map_operatorMatrixHom Γ C hΓ hC c hc] at h
  obtain ⟨b, hb, hba⟩ := h
  exact operatorMatrixHom_injective Γ hba ▸ hb

end Matrix

include hΓ hc

/-- **The components of the module `R e {-d}`**, where the idempotent of a piece of shift `d` is the
entry of `e`, are the homomorphisms from the piece to the words. -/
theorem exists_part_equiv {P : Piece ((operatorLaws C hC).wordHoms (seqWeight N))}
    {e v : KLRAlgebra (orientedDatum (k := ℝ) Γ) N} (hee : e * e = e) (he0 : e ∈ grading c _ N 0)
    (he : operatorMatrixHom Γ e = Matrix.single P.obj P.obj P.idem) (hve : v * e = v)
    (hσ : ∀ {n x}, x ∈ grading c _ N n → σ x ∈ grading c _ N n) (hv0 : v ∈ grading c _ N 0)
    (hk : ∃ k > 0, σ^[k] = id ∧ (fun x => σ x * v)^[k] e = e) (s : Seq N) (n : ℤ) :
    ∃ ε : seqPart (TwistedModule.single hee he0 hve (-P.shift) hσ hv0 hk).module s n ≃ₗ[ℝ]
        P.homs ((operatorLaws C hC).wordPiece (seqWord s)) n,
      ∀ x, operatorMatrixHom Γ ((x.1 : carrier _).1 ()) =
        Matrix.single (seqWord s) P.obj (ε x : Module.End ℝ (Pol (seqWeight N))) := by
  set M := TwistedModule.single hee he0 hve (-P.shift) hσ hv0 hk
  have h1 : ∀ x : seqPart M.module s n, operatorMatrixHom Γ ((x.1 : carrier _).1 ()) =
      Matrix.single (seqWord s) P.obj
        (operatorMatrixHom Γ ((x.1 : carrier _).1 ()) (seqWord s) P.obj * P.idem) := fun x => by
    have h2 : idem _ s * (x.1 : carrier _).1 () * e = (x.1 : carrier _).1 () := by
      rw [show idem _ s * (x.1 : carrier _).1 () = (x.1 : carrier _).1 () from
        congrArg (fun y : carrier _ => y.1 ()) x.2.2]
      exact Datum.single_coe_mul e hee he0 _ x.1
    conv_lhs => rw [← h2]
    rw [map_mul, map_mul, operatorMatrixHom_idem, he, Matrix.single_mul_mul_single, one_mul]
  have h2 : ∀ x : seqPart M.module s n,
      operatorMatrixHom Γ ((x.1 : carrier _).1 ()) (seqWord s) P.obj * P.idem =
        operatorMatrixHom Γ ((x.1 : carrier _).1 ()) (seqWord s) P.obj := fun x => by
    conv_rhs => rw [h1, Matrix.single_apply_same]
  let F : seqPart M.module s n →ₗ[ℝ] P.homs ((operatorLaws C hC).wordPiece (seqWord s)) n :=
    { toFun x := ⟨operatorMatrixHom Γ ((x.1 : carrier _).1 ()) (seqWord s) P.obj,
        ((operatorLaws C hC).wordHoms _).mem_of_eq
          (operatorMatrixHom_apply_mem C hΓ hC hc (x.2.1 ()) _ _) (by simp [Datum.single]),
        one_mul _, h2 x⟩
      map_add' x y := Subtype.ext (congrFun (congrFun (map_add (operatorMatrixHom Γ)
        ((x.1 : carrier _).1 ()) ((y.1 : carrier _).1 ())) _) _)
      map_smul' z x := Subtype.ext <| by
        change operatorMatrixHom Γ (algebraMap ℝ _ z * (x.1 : carrier _).1 ()) _ _ = _
        rw [← Algebra.smul_def, map_smul]
        rfl }
  have h3 : ∀ x, operatorMatrixHom Γ ((x.1 : carrier _).1 ()) =
      Matrix.single (seqWord s) P.obj (F x : Module.End ℝ (Pol (seqWeight N))) := fun x =>
    (h1 x).trans (congrArg _ (h2 x))
  refine ⟨.ofBijective F ⟨fun x y h => ?_, fun f => ?_⟩, h3⟩
  · refine Subtype.ext (Subtype.ext (funext fun _ => operatorMatrixHom_injective Γ ?_))
    exact (h3 x).trans ((congrArg _ (congrArg Subtype.val h)).trans (h3 y).symm)
  · obtain ⟨a, ha, haf⟩ := exists_operatorMatrixHom_eq_single C hΓ hC hc f.2.1
    have h4 : a * e = a := operatorMatrixHom_injective Γ (by
      rw [map_mul, haf, he, Matrix.single_mul_single_same, f.2.2.2])
    have h5 : idem _ s * a = a := operatorMatrixHom_injective Γ (by
      rw [map_mul, haf, operatorMatrixHom_idem, Matrix.single_mul_single_same, one_mul])
    refine ⟨⟨(⟨fun _ => a, mem_carrier.2 (funext fun _ => by
      simp [Matrix.vecMul, dotProduct, Datum.single, h4])⟩ : carrier _), fun _ => ?_,
      Subtype.ext (funext fun _ => h5)⟩, Subtype.ext ?_⟩
    · convert ha using 2
      simp [Datum.single]
    · change operatorMatrixHom Γ a _ _ = _
      rw [haf, Matrix.single_apply_same]

/-- **The module of a twisted piece.** -/
theorem exists_twistedModule (hr : ∀ s, seqWord (r s) = τ.obj (seqWord s))
    (hσ : ∀ j i a, operatorEntry Γ (r j) (r i) (σ a) = τ.map (operatorEntry Γ j i a))
    (P : TwistedPiece τ) (h0 : P.idem ≠ 0)
    (hs : ∀ f ∈ P.homs P.toPiece 0, ∃ z : ℝ, f = z • P.idem) :
    ∃ M : TwistedModule c σ, GradedModuleCatB.isFGProjective _ M.module ∧
      Indecomposable M.module ∧
      (∀ s n, Module.finrank ℝ (seqPart M.module s n) =
        Module.finrank ℝ (P.homs ((operatorLaws C hC).wordPiece (seqWord s)) n)) ∧
      ∀ (s : Seq N) (S : TwistedPiece τ), S.toPiece = (operatorLaws C hC).wordPiece (seqWord s) →
        ∀ (u : KLRAlgebra (orientedDatum Γ) N) (hu : u ∈ grading c _ N 0) (hu' : idem _ s * u = u),
          operatorEntry Γ s (r s) u = S.inv → ∀ n, M.partTrace hu hu' n = P.twistTrace S n := by
  obtain ⟨e, he0, he⟩ := exists_operatorMatrixHom_eq_single C hΓ hC hc P.idem_mem
  obtain ⟨v, hv0, hv⟩ := exists_operatorMatrixHom_eq_single C hΓ hC hc (n := 0)
    (((operatorLaws C hC).wordHoms _).mem_of_eq P.iso_mem.1 (by simp))
  have hee : e * e = e := operatorMatrixHom_injective Γ (by
    rw [map_mul, he, Matrix.single_mul_single_same, P.idem_mul_idem])
  have hve : v * e = v := operatorMatrixHom_injective Γ (by
    rw [map_mul, he, hv, Matrix.single_mul_single_same, P.iso_mem.2.2])
  have hk : ∃ k > 0, σ^[k] = id ∧ (fun x => σ x * v)^[k] e = e := by
    obtain ⟨m, hm, h⟩ := P.exists_iterate
    have h1 : ∀ n, operatorMatrixHom Γ ((fun x => σ x * v)^[n] e) =
        Matrix.single (τ.obj^[n] P.obj) P.obj ((fun f => τ.map f * P.iso)^[n] P.idem) := by
      intro n
      induction n with
      | zero => exact he
      | succ n ih =>
        simp only [Function.iterate_succ_apply', map_mul, hv, Matrix.single_mul_single_same,
          operatorMatrixHom_twist_single C hC hr hσ ih]
    refine ⟨τ.order * m, Nat.mul_pos τ.order_pos hm, ?_, operatorMatrixHom_injective Γ ?_⟩
    · rw [Function.iterate_mul, iterate_twist C hC hr hσ, Function.iterate_id]
    · rw [h1, he, Function.iterate_mul, τ.iterate_obj, Function.iterate_id, mul_comm,
        Function.iterate_mul, Function.iterate_fixed h]
      rfl
  have key := exists_part_equiv C hΓ hC hc hee he0 he hve
    (twist_mem_grading C hΓ hC hc hr hσ) hv0 hk
  refine ⟨.single hee he0 hve (-P.shift) (twist_mem_grading C hΓ hC hc hr hσ) hv0 hk,
    Datum.isFGProjective_module _, GradedModuleCatB.indecomposable_single hee he0 ?_
      (fun x hx => ?_) _, fun s n => ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at he
    exact h0 (by rw [← Matrix.single_apply_same P.obj P.obj P.idem, ← he, Matrix.zero_apply])
  · obtain ⟨z, hz⟩ := hs (P.idem * operatorMatrixHom Γ x P.obj P.obj * P.idem)
      ⟨((operatorLaws C hC).wordHoms _).mem_of_eq (((operatorLaws C hC).wordHoms _).mul_mem
        P.idem_mem (((operatorLaws C hC).wordHoms _).mul_mem
          (operatorMatrixHom_apply_mem C hΓ hC hc hx _ _) P.idem_mem)) (by simp),
        by rw [← mul_assoc, ← mul_assoc, P.idem_mul_idem], by rw [mul_assoc, P.idem_mul_idem]⟩
    refine ⟨z, operatorMatrixHom_injective Γ ?_⟩
    rw [map_mul, map_mul, he, Matrix.single_mul_mul_single, hz, map_smul, he, Matrix.smul_single]
  · obtain ⟨ε, -⟩ := key s n
    exact ε.finrank_eq
  · rintro s ⟨S, iso, inv, _, _, _, _, _⟩ hS u hu hu' hu'' n
    obtain rfl : S = _ := hS
    obtain ⟨ε, hε⟩ := key s n
    refine (LinearMap.trace_conj' (N := P.homs _ n) _ ε).symm.trans
      (congrArg (LinearMap.trace ℝ _) (LinearMap.ext fun f => Subtype.ext ?_))
    obtain ⟨x, rfl⟩ := ε.surjective f
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    have h1 := hε (TwistedModule.partMap _ hu hu' n x)
    have h2 : ((TwistedModule.partMap _ hu hu' n x).1 : carrier _).1 () =
      u * (σ ((x.1 : carrier _).1 ()) * v) := rfl
    rw [h2, map_mul, map_mul, operatorMatrixHom_twist_single C hC hr hσ (hε x), hv,
      Matrix.single_mul_single_same] at h1
    have h3 := congrFun (congrFun h1 (seqWord s)) P.obj
    rw [Matrix.mul_single_apply_same, Matrix.single_apply_same, ← hr, operatorMatrixHom_apply, hu'',
      ← mul_assoc] at h3
    exact h3.symm

end KLRAlgebra

end
