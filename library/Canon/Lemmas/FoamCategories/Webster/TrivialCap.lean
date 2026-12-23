import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.KLR.StendhalDividedIdempotent

/-!
# A cap of the trivial colour

For one letter and the labels `0`, `0` at the two ends the cap has no black strands, the blocks at
its two sides without black strands have nothing but scalars and the relations of its bimodule
vanish there: the bimodule is the ground field. So the derived tensor product is computed
termwise. Above black strands the bimodule is zero.

## Main results

* `FoamCat.Webster.capKilled_trivialEnds`: no relation is left without black strands.
* `FoamCat.Webster.isDerivedTensor_trivialCapBlock`: the derived tensor products.
-/

universe u v

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (idem)

/-- The labels `0`, `0` of the two ends. -/
def trivialEnds {I : Type u} : Fin 2 → I → ℕ := ![fun _ => 0, fun _ => 0]

section Finite

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- A cyclic left module over the tensor product of two algebras of finite dimension has finite
dimension as a bimodule with the sides exchanged. -/
theorem finite_bimoduleOfLeftSwap [Module.Finite k A] [Module.Finite k B] (φ : A →ₐ[k] Aᵐᵒᵖ)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (f : A ⊗[k] B →ₗ[A ⊗[k] B] N) (hf : Function.Surjective f) :
    Module.Finite k (RestrictScalars k B (bimoduleOfLeftSwap φ hφ N).carrier) := by
  let c : B ⊗[k] A ≃ₐ[k] A ⊗[k] B := Algebra.TensorProduct.comm k B A
  let N' := GradedModuleCatB.restrictObj c.toAlgHom.toRingHom.toNonUnitalRingHom
    (fun _ _ ha => Submodule.comm_mem_tensorGrading ha) N
  let f' : B ⊗[k] A →ₗ[B ⊗[k] A] N' :=
    { toFun := fun x => ⟨f (c x), by
        show c 1 • f (c x) = f (c x)
        rw [map_one, one_smul]⟩
      map_add' := fun x y => Subtype.ext ((congrArg f (map_add c x y)).trans (map_add f _ _))
      map_smul' := fun r x =>
        Subtype.ext ((congrArg f (map_mul c r x)).trans (f.map_smul (c r) (c x))) }
  refine finite_bimoduleOfLeft φ hφ N' f' fun y => ?_
  obtain ⟨x, hx⟩ := hf y.1
  exact ⟨c.symm x, Subtype.ext ((congrArg f (c.apply_symm_apply x)).trans hx)⟩

end Finite

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) {k : Type v}
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Without black strands the idempotent of the arrangement is `1`. -/
theorem idem_eq_one {l : ℕ} {ls : Fin l → I → ℕ} (s : StendhalTriple ls (0 : Multiset I)) :
    idem Q ls s = 1 := by
  have := StendhalTriple.subsingleton_zero (lam := ls)
  rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]

omit [Fintype I] in
/-- The bimodule of a cap has finite dimension. -/
theorem finite_capBimodule (w : List I) {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1))
    (ν : Multiset I) :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lamPlus
        (ν + capContent C w lamPlus j))
      (capBimodule C Q D w lamPlus j ν).carrier) := by
  have h₁ : Module.Finite k (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  have h₂ : Module.Finite k (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  let T := TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)
  let S : Submodule T T := Submodule.span T (capKilled C Q D w lamPlus j ν : Set T)
  exact finite_bimoduleOfLeftSwap _ _ _ S.mkQ S.mkQ_surjective

variable (i : I)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The box is `1`. -/
theorem boxIdem_trivialEnds (mu : I → ℕ) :
    (boxIdem C Q [i] (fun _ => 0) mu : TensorProductAlgebra Q ![fun _ => 0, mu] (0 : Multiset I)) =
      1 := by
  classical
  let b := StendhalAlgebra.dividedIdem.block (extremalSequence C [i] fun _ => ((0 : ℕ) : ℤ))
    (redPlaces C [i] fun _ => 0)
  have hb : ∀ j, b j = [] ∨ b j = [(i, 0)] := fun j => by
    fin_cases j
    exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl]
  have hone : ∀ w : List (I × ℕ), (w = [] ∨ w = [(i, 0)]) → KLRAlgebra.dividedSeqIdem Q w = 1 := by
    rintro w (rfl | rfl)
    · rfl
    · rw [KLRAlgebra.dividedSeqIdem_singleton]
      change KLRAlgebra.congr Q _ (KLRAlgebra.nilIdem Q i 0) = 1
      rw [KLRAlgebra.nilIdem_zero, map_one]
  have h1 : StendhalAlgebra.dividedIdem Q ![fun _ => 0, mu]
      (extremalSequence C [i] fun _ => ((0 : ℕ) : ℤ)) (redPlaces C [i] fun _ => 0) = 1 := by
    show StendhalAlgebra.ofTensorKLR Q _ (fun j => KLRAlgebra.divContent (b j))
      (PiTensorProduct.tprod k fun j => KLRAlgebra.dividedSeqIdem Q (b j)) = 1
    rw [funext fun j => hone (b j) (hb j)]
    refine StendhalAlgebra.ofTensorKLR_one_of_forall_eq_zero Q _ _ fun j => ?_
    rcases hb j with h | h <;> rw [h] <;> rfl
  obtain ⟨s⟩ : Nonempty (StendhalTriple ![fun _ => 0, mu] (0 : Multiset I)) :=
    ⟨⟨⟨Fin.elim0, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩⟩
  refine (congrArg (fun z => TensorProductAlgebra.flip Q ![fun _ => 0, mu]
    (TensorProductAlgebra.mk Q ![fun _ => 0, mu] z)) h1).trans ?_
  show TensorProductAlgebra.flip Q _ (TensorProductAlgebra.mk Q _
    (1 : StendhalAlgebra Q ![fun _ => 0, mu] (0 : Multiset I))) = 1
  rw [map_one, ← idem_eq_one Q s, TensorProductAlgebra.flip_idem]

omit [Fintype I] in
/-- Without black strands no relation is left. -/
theorem isCapRelation_trivialEnds_eq_zero
    {z : TensorProductAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (trivialEnds (I := I))
        ((0 : Multiset I) + capContent C [i] trivialEnds (0 : Fin 1))}
    (h : IsCapRelation C Q D [i] (lamPlus := trivialEnds) (j := (0 : Fin 1)) z) : z = 0 := by
  have hflip : TensorProductAlgebra.flip Q (trivialEnds (I := I))
      (1 : TensorProductAlgebra Q (trivialEnds (I := I)) (0 : Multiset I)) = 1 := by
    obtain ⟨s⟩ : Nonempty (StendhalTriple (trivialEnds (I := I)) (0 : Multiset I)) :=
      ⟨⟨⟨Fin.elim0, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩⟩
    rw [← idem_eq_one Q s, TensorProductAlgebra.flip_idem]
  have hsub : Subsingleton (CapPlace (trivialEnds (I := I)) (0 : Fin 1) (0 : Multiset I)) := by
    have := StendhalTriple.subsingleton_zero (lam := trivialEnds (I := I) ∘ gapSkip (0 : Fin 1))
    exact ⟨fun x y => Subtype.ext
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := Fin 1) _ _))⟩
  have hidem : ∀ x : CapPlace (trivialEnds (I := I)) (0 : Fin 1) (0 : Multiset I),
      (capIdem C Q [i] x : TensorProductAlgebra Q trivialEnds (0 : Multiset I)) = 1 := fun x => by
    let s₀ : StendhalTriple (capPair (trivialEnds (I := I)) (0 : Fin 1)) (0 : Multiset I) :=
      ⟨⟨Fin.elim0, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
    have := StendhalTriple.subsingleton_zero (lam := capPair (trivialEnds (I := I)) (0 : Fin 1))
    exact (finsum_eq_single _ ⟨s₀, rfl, rfl⟩ fun s hs => absurd
      (Subtype.ext (Subsingleton.elim (α := StendhalTriple (capPair (trivialEnds (I := I))
        (0 : Fin 1)) (0 : Multiset I)) s.1 s₀)) hs).trans (idem_eq_one Q _)
  cases h with
  | unit =>
    obtain ⟨t⟩ : Nonempty (StendhalTriple (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1))
        (0 : Multiset I)) := ⟨⟨⟨Fin.elim0, rfl⟩, ⟨Fin.elim0, fun a => a.elim0⟩⟩⟩
    let x₀ : CapPlace (trivialEnds (I := I)) (0 : Fin 1) (0 : Multiset I) :=
      ⟨(t, 0), fun m => m.elim0⟩
    refine sub_eq_zero.2 (Eq.symm ((finsum_eq_single _ x₀ fun y hy =>
      absurd (Subsingleton.elim y x₀) hy).trans ?_))
    rw [capTensor, idem_eq_one, one_mul, mul_one, hidem]
    exact congrArg _ hflip
  | box x v hv =>
    let lam : Fin 2 → I → ℕ := capPair (trivialEnds (I := I)) (0 : Fin 1)
    let μ : FreeAlgebra k (StendhalAlgebra.Gen lam (0 : Multiset I)) →ₐ[k]
        TensorProductAlgebra Q (trivialEnds (I := I)) (0 : Multiset I) :=
      (TensorProductAlgebra.mk Q _).comp (StendhalAlgebra.mk Q _)
    have hins : (insertDiagram (Q := Q) x : _ →ₐ[k]
        TensorProductAlgebra Q (trivialEnds (I := I)) (0 : Multiset I)) = μ := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      refine (FreeAlgebra.lift_ι_apply _ _).trans ?_
      rcases g with s | ⟨b, s⟩ | ⟨y, hy⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
      · exact (idem_eq_one Q (insertTriple x s :
          StendhalTriple (trivialEnds (I := I)) (0 : Multiset I))).trans (idem_eq_one Q s).symm
      · exact b.elim0
      · exact y.1.elim0
      all_goals
        have h1 : (t.kappa m : ℕ) < 1 := (t.kappa m).isLt
        have h2 : (t.kappa m : ℕ) = Nat.succ (s.kappa m) := h.2.1
        omega
    have hbox : (boxIdem C Q [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1)))
        (trivialEnds (Fin.succ (0 : Fin 1))) :
          TensorProductAlgebra Q (trivialEnds (I := I)) (0 : Multiset I)) = 1 :=
      boxIdem_trivialEnds C Q i _
    have hzero : ∀ y ∈ (killed C Q D [i] ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1)))
        (trivialEnds (Fin.succ (0 : Fin 1))) : Set (Block C Q [i]
          ((trivialEnds (I := I)) (Fin.castSucc (0 : Fin 1)))
          (trivialEnds (Fin.succ (0 : Fin 1))))), y = 0 := by
      rintro y (rfl | ⟨s, hs, -⟩)
      · exact sub_eq_zero.2 hbox.symm
      · exact absurd hs (Nat.not_lt_zero _)
    have hv0 : TensorProductAlgebra.flip Q lam (μ v :
        TensorProductAlgebra Q lam (0 : Multiset I)) = 0 := by
      have h := Submodule.span_mono (t := {0}) (fun y hy => hzero y hy) hv
      rw [Submodule.span_singleton_eq_bot.2 rfl] at h
      have h' := (Submodule.mem_bot _).1 h
      exact h'
    have hμ : μ v = 0 := (TensorProductAlgebra.flip_flip Q lam _).symm.trans
      ((congrArg (TensorProductAlgebra.flip Q lam) hv0).trans (map_zero _))
    show _ ⊗ₜ[k] _ = 0
    rw [show (insertDiagram (Q := Q) x v : TensorProductAlgebra Q (trivialEnds (I := I))
      (0 : Multiset I)) = 0 from (DFunLike.congr_fun hins v).trans hμ]
    refine Eq.trans ?_ (TensorProduct.tmul_zero _
      ((1 : TensorProductAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) *
        idem Q _ x.triple))
    exact congrArg _ ((congrArg (TensorProductAlgebra.flip Q trivialEnds) (mul_zero _)).trans
      (map_zero _))
  | dot x b => exact b.elim0
  | cross x y b h hy hpos hb => exact b.elim0
  | up x y m h hpos => exact m.elim0
  | down x y m h hpos => exact m.elim0
  | fromLeft x y b => exact b.elim0
  | fromRight x y b => exact b.elim0

omit [Fintype I] in
/-- The homogeneous parts of the relations are zero. -/
theorem capKilled_trivialEnds :
    ∀ y ∈ capKilled C Q D [i] (trivialEnds (I := I)) (0 : Fin 1) (0 : Multiset I), y = 0 := by
  rintro y ⟨z, hz, n, rfl⟩
  rw [isCapRelation_trivialEnds_eq_zero C D Q i hz]
  exact map_zero _

omit [Fintype I] in
/-- Above black strands the bimodule is zero, as the empty sequence has no such block. -/
theorem subsingleton_capBimodule (w : List I) (lamPlus : Fin 2 → I → ℕ) {ν : Multiset I}
    (hν : ν ≠ 0) : Subsingleton (capBimodule C Q D w lamPlus (0 : Fin 1) ν).carrier := by
  let A := TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin 1)) ν
  let B := TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus (0 : Fin 1))
  have hA : Subsingleton A := TensorProductAlgebra.subsingleton_of_no_red Q _ hν
  have h0 : ∀ x : A ⊗[k] B, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  have hT : Subsingleton (A ⊗[k] B) := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  have hN : Subsingleton (coevaluationBimodule C Q D w lamPlus (0 : Fin 1) ν) :=
    Module.subsingleton (A ⊗[k] B) _
  exact ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hN a.1 b.1)⟩

/-- The derived tensor product with the bimodule of the cap of the trivial colour, from the block
`ν + 0` to the block `ν`. -/
noncomputable def trivialCapBlock (ν : Multiset I) :
    ScaledDerivedCategory C Q D (trivialEnds (I := I))
        (ν + capContent C [i] trivialEnds (0 : Fin 1)) ⥤
      ScaledDerivedCategory C Q D (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) ν :=
  if h : ν = 0 then
    haveI := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) ν
    scalarTensor (capBimodule C Q D [i] trivialEnds (0 : Fin 1) ν)
      (h ▸ (TensorProductAlgebra.algebraMap_zero_bijective Q (trivialEnds (I := I))).2)
  else (Functor.const _).obj ((scaledQuasiIso C Q D _ _).Q.obj (zeroCplx C Q D _ _))

omit [Fintype I] in
/-- It is the derived tensor product. -/
theorem isDerivedTensor_trivialCapBlock (ν : Multiset I) :
    IsDerivedTensor (capBimodule C Q D [i] trivialEnds (0 : Fin 1) ν)
      (trivialCapBlock C D Q i ν) := by
  unfold trivialCapBlock
  split_ifs with h
  · have := finite_capBimodule C D Q [i] (trivialEnds (I := I)) (0 : Fin 1) ν
    exact isDerivedTensor_scalarTensor _ _
  · have := subsingleton_capBimodule C D Q [i] (trivialEnds (I := I)) h
    exact isDerivedTensor_zero _

/-- The tensor products, on the families of blocks. -/
noncomputable def trivialCap :
    Cat C Q D (trivialEnds (I := I)) ⥤ Cat C Q D (trivialEnds ∘ gapSkip (0 : Fin 1)) :=
  Functor.pi' fun ν => Pi.eval _ (ν + capContent C [i] trivialEnds (0 : Fin 1)) ⋙
    trivialCapBlock C D Q i ν

end FoamCat.Webster
