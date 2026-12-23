import Canon.Lemmas.FloerLinks.Webster.CapModule
import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The reflected bimodule of a cap at one triple above

By the description of the part of the bimodule of a coevaluation at the triple of a place `x`,
tensoring a module `N` with the reflected bimodule and cutting by that triple gives the quotient
of `N` by what the box at `x` kills.

## Main definitions

* `FloerLinks.Webster.killedPart`: what the box at a place kills in a module.
* `FloerLinks.Webster.quotDim`: the dimensions of the quotient.

## Main results

* `FloerLinks.Webster.finrank_piece_tensorWith_capBimodule`
-/

universe u v

open CategoryTheory MulOpposite
open RightGradedModuleCat.GradedBimodule
open scoped TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Algebras

variable {k : Type v} [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- A product of two pure tensors of algebras. -/
theorem pureTensor_mul (a a' : A) (b b' : B) :
    (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b') = (a * a') ⊗ₜ[k] (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

/-- The action on a graded module is associative. -/
theorem mul_smul_obj {R : Type u} [Ring R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
    {𝒜 : ℤ → σ} [GradedRing 𝒜] (N : GradedModuleCatB 𝒜) (a b : R) (n : N.carrier) :
    (a * b) • n = a • b • n :=
  mul_smul a b n

/-- A pure tensor of homogeneous elements is homogeneous. -/
theorem pureTensor_mem {P : ℤ → Submodule k A} {R : ℤ → Submodule k B} {i i' : ℤ} {a : A}
    {b : B}
    (ha : a ∈ P i) (hb : b ∈ R i') : a ⊗ₜ[k] b ∈ Submodule.tensorGrading P R (i + i') :=
  Submodule.tmul_mem_tensorGrading ha hb

end Algebras

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ}
  {w : List I}
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

/-- The subspace of a module that the box at `x` kills. -/
noncomputable def killedPart (x : CapPlace lamPlus j ν)
    (N : Mod C Q D lamPlus (ν + capContent C w lamPlus j)) :
    Submodule k ((toVector C Q D lamPlus).obj N) :=
  Submodule.span k {y | ∃ g ∈ boxKilled C Q D w x, ∃ n : N.obj.carrier, ofVector y = g • n}

/-- The part of a module in one degree. -/
noncomputable def degreePart {n : ℕ} {ls : Fin n → I → ℕ} {μ : Multiset I} (i : ℤ)
    (N : Mod C Q D ls μ) : Submodule k ((toVector C Q D ls).obj N) where
  carrier := {y | ofVector y ∈ N.obj.deg i}
  zero_mem' := (N.obj.deg i).zero_mem
  add_mem' hy hy' := (N.obj.deg i).add_mem hy hy'
  smul_mem' r y hy := by
    have h := N.obj.smul_mem (SetLike.algebraMap_mem_graded (grading C Q D ls μ) r) hy
    rwa [zero_add] at h

/-- The dimension of the degree `i` of the quotient of a module by what the box at `x` kills. -/
noncomputable def quotDim (x : CapPlace lamPlus j ν)
    (N : Mod C Q D lamPlus (ν + capContent C w lamPlus j)) (i : ℤ) : ℕ :=
  Module.finrank k ((degreePart i N).map (killedPart x N).mkQ)

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The idempotent of a place has degree zero. -/
theorem capIdem_mem_grading (x : CapPlace lamPlus j ν) :
    capIdem C Q w x ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := by
  classical
  refine finsum_induction _ (zero_mem _) (fun _ _ ha hb => add_mem ha hb) fun s => ?_
  exact TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ _

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- An element with a place under the maximum keeps its degree in the tensor product. -/
theorem capTensor_mem_grading (x : CapPlace lamPlus j ν) {i : ℤ}
    {z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : z ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) i) :
    capTensor C Q w 1 x z ∈ capGrading C Q D w lamPlus j ν i := by
  have h1 : TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ∈
      grading C Q D (lamPlus ∘ gapSkip j) ν 0 :=
    TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ _
  have h2 : TensorProductAlgebra.flip Q lamPlus (capIdem C Q w x * z) ∈
      grading C Q D lamPlus (ν + capContent C w lamPlus j) (0 + i) :=
    TensorProductAlgebra.flip_mem_grading Q lamPlus (form C D) (symmetrizer C D) (form_comm C D)
      (SetLike.mul_mem_graded (capIdem_mem_grading x) hz)
  have h : TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ⊗ₜ[k]
      TensorProductAlgebra.flip Q lamPlus (capIdem C Q w x * z) ∈
        capGrading C Q D w lamPlus j ν (0 + (0 + i)) := pureTensor_mem h1 h2
  rw [zero_add, zero_add] at h
  rw [capTensor, one_mul]
  exact h

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- An element under the maximum at `x` is additive in it. -/
theorem capTensor_add (x : CapPlace lamPlus j ν)
    (z z' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capTensor C Q w 1 x (z + z') = capTensor C Q w 1 x z + capTensor C Q w 1 x z' := by
  rw [capTensor, capTensor, capTensor, mul_add, map_add, TensorProduct.tmul_add]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The algebra at the bottom acts on it from the right. -/
theorem tmul_mul_capTensor (x : CapPlace lamPlus j ν)
    (a z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    (1 ⊗ₜ a) * capTensor C Q w 1 x z =
      capTensor C Q w 1 x (z * TensorProductAlgebra.flip Q lamPlus a) := by
  simp only [capTensor, one_mul]
  refine (pureTensor_mul _ _ _ _).trans ?_
  rw [one_mul, TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_mul,
    TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_flip, mul_assoc]

/-- The class of an element in the bimodule of the coevaluation. -/
noncomputable abbrev capClassOf
    (z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    (coevaluationBimodule C Q D w lamPlus j ν).carrier :=
  Submodule.Quotient.mk (p := Submodule.span
    (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (capKilled C Q D w lamPlus j ν : Set (GradedModuleCatB.regular
      (capGrading C Q D w lamPlus j ν)))) z

omit [Fintype I] in
/-- The class of a homogeneous element has its degree, less that of the box. -/
theorem capClassOf_mem_deg {i : ℤ}
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : z ∈ capGrading C Q D w lamPlus j ν i) :
    capClassOf (D := D) z ∈ (coevaluationBimodule C Q D w lamPlus j ν).deg
      (i - D * boxShift C w (lamPlus j.castSucc)) :=
  ⟨z, by
    show z ∈ capGrading C Q D w lamPlus j ν (i - D * boxShift C w (lamPlus j.castSucc) -
      -(D * boxShift C w (lamPlus j.castSucc) : ℤ))
    rwa [sub_neg_eq_add, sub_add_cancel], rfl⟩

variable (hcap : HasCapModules C Q D w lamPlus j ν) (x : CapPlace lamPlus j ν)

include hcap

omit [Fintype I] in
/-- A part of the bimodule at the triple of `x` is a class below the maximum at `x`. -/
theorem exists_smul_eq_capClassOf (p : (coevaluationBimodule C Q D w lamPlus j ν).carrier) :
    ∃ z, (TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) • p =
      capClassOf (D := D) (capTensor C Q w 1 x z) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ p
  obtain ⟨z, hz⟩ := (hcap x).2 a
  exact ⟨z, (Submodule.Quotient.eq _).2 hz⟩

omit [Fintype I] in
/-- A homogeneous part is the class of a homogeneous element. -/
theorem exists_mem_smul_eq_capClassOf {b : ℤ}
    {p : (coevaluationBimodule C Q D w lamPlus j ν).carrier}
    (hp : p ∈ (coevaluationBimodule C Q D w lamPlus j ν).deg b) :
    ∃ z ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j)
        (b + D * boxShift C w (lamPlus j.castSucc)),
      (TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) • p =
        capClassOf (D := D) (capTensor C Q w 1 x z) := by
  classical
  obtain ⟨z, hz⟩ := exists_smul_eq_capClassOf hcap x p
  let K := coevaluationBimodule C Q D w lamPlus j ν
  let A := GradedModuleCatB.regular (grading C Q D lamPlus (ν + capContent C w lamPlus j))
  let f : A.carrier →+ K.carrier := AddMonoidHom.mk' (fun z => capClassOf (D := D)
      (capTensor C Q w 1 x z)) fun z z' =>
    (congrArg (capClassOf (D := D)) (capTensor_add x _ _)).trans (Submodule.Quotient.mk_add _)
  have hf : ∀ i, ∀ y ∈ A.deg i, f y ∈ K.deg (i - D * boxShift C w (lamPlus j.castSucc)) :=
    fun i y hy => capClassOf_mem_deg (capTensor_mem_grading x hy)
  have hb : (TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ⊗ₜ[k]
      (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) • p ∈ K.deg b := by
    have h1 : TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ∈
        grading C Q D (lamPlus ∘ gapSkip j) ν 0 :=
      TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ _
    have h2 : (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) ∈
        grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 := SetLike.GradedOne.one_mem
    have h3 : TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) ∈
          capGrading C Q D w lamPlus j ν (0 + 0) := pureTensor_mem h1 h2
    have h := K.smul_mem h3 hp
    rwa [add_zero, zero_add] at h
  obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ A
    (isFiniteDimensional_regular C Q D lamPlus _)
  refine ⟨GradedModule.component A.isInternal (b + D * boxShift C w (lamPlus j.castSucc)) z,
    GradedModule.component_mem A.isInternal _ z, hz.trans ?_⟩
  show f z = f _
  have h1 : f z = GradedModule.component K.isInternal b (f z) :=
    (GradedModule.component_of_mem _
      (show f z ∈ K.deg b from Eq.mp (congrArg (· ∈ K.deg b) hz) hb)).symm
  rw [h1]
  conv_lhs => rw [← hS z, map_sum, map_sum]
  rw [Finset.sum_eq_single (b + D * boxShift C w (lamPlus j.castSucc))]
  · refine GradedModule.component_of_mem _ ?_
    have h := hf _ _ (GradedModule.component_mem A.isInternal
      (b + D * boxShift C w (lamPlus j.castSucc)) z)
    rwa [add_sub_cancel_right] at h
  · intro i _ hi
    exact GradedModule.component_of_mem_ne _ (hf _ _ (GradedModule.component_mem _ i z))
      fun h => hi (by rw [← h, sub_add_cancel])
  · intro hi
    have h0 : GradedModule.component A.isInternal (b + D * boxShift C w (lamPlus j.castSucc))
        z = 0 := by
      rw [← hS z, map_sum]
      exact Finset.sum_eq_zero fun i hi' => GradedModule.component_of_mem_ne _
        (GradedModule.component_mem _ i z) fun h : i = _ => hi (h ▸ hi')
    rw [h0, map_zero, map_zero]

omit [Fintype I] in
/-- The class under `x` depends on the element modulo what the box kills. -/
theorem mkQ_smul_eq_of_capClassOf_eq (N : Mod C Q D lamPlus (ν + capContent C w lamPlus j))
    {z z' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (h : capClassOf (D := D) (capTensor C Q w 1 x z) = capClassOf (D := D) (capTensor C Q w 1 x z'))
    (n : N.obj.carrier) :
    (killedPart x N).mkQ (show (toVector C Q D lamPlus).obj N from z • n) =
      (killedPart x N).mkQ (show (toVector C Q D lamPlus).obj N from z' • n) := by
  refine (Submodule.Quotient.eq _).2
    (Submodule.subset_span ⟨z - z', ?_, n, (sub_smul z z' n).symm⟩)
  refine ((hcap x).1 (z - z')).1 ?_
  have h1 : capTensor C Q w 1 x (z - z') = capTensor C Q w 1 x z - capTensor C Q w 1 x z' :=
    eq_sub_of_add_eq (by rw [← capTensor_add, sub_add_cancel])
  rw [h1]
  exact (Submodule.Quotient.eq _).1 h

omit [Fintype I] in
/-- **Tensoring with the reflected bimodule and cutting by the triple of `x`** gives the quotient
by what the box at `x` kills. -/
theorem finrank_piece_tensorWith_capBimodule
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (capBimodule C Q D w lamPlus j ν).carrier)]
    (N : Mod C Q D lamPlus (ν + capContent C w lamPlus j)) (i : ℤ) :
    Module.finrank k ((piece C Q D (lamPlus ∘ gapSkip j) x.triple i).obj
        ((tensorWith (capBimodule C Q D w lamPlus j ν)).obj N)) =
      quotDim x N (i + D * boxShift C w (lamPlus j.castSucc)) := by
  let A := TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)
  let P := capBimodule C Q D w lamPlus j ν
  let et := TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) x.triple
  let M := rightModule (TensorProductAlgebra.flipHom Q lamPlus) (unop_flipHom_mem C Q D) N.obj
  let T := BalancedTensorProduct A M.carrier P.carrier
  let Z := (toVector C Q D lamPlus).obj N
  let S := TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k] A
  let val : P.carrier → (coevaluationBimodule C Q D w lamPlus j ν).carrier := fun p => p.1
  let rel : P.carrier → A → Prop := fun p z =>
    ((et ⊗ₜ[k] (1 : A) : S)) • val p = capClassOf (D := D) (capTensor C Q w 1 x z)
  have hrel : ∀ p, ∃ z, rel p z := fun p => exists_smul_eq_capClassOf hcap x (val p)
  choose zOf hzOf using hrel
  let q : M.carrier → A → Z ⧸ killedPart x N := fun n z =>
    (killedPart x N).mkQ (show Z from z • (show N.obj.carrier from n))
  have hq : ∀ n p z, rel p z → q n (zOf p) = q n z := fun n p z h =>
    mkQ_smul_eq_of_capClassOf_eq hcap x N ((hzOf p).symm.trans h) _
  have rel_add : ∀ {p p' z z'}, rel p z → rel p' z' → rel (p + p') (z + z') := by
    intro p p' z z' h h'
    show _ • (val p + val p') = _
    rw [smul_add, h, h', capTensor_add]
    exact (Submodule.Quotient.mk_add _).symm
  have rel_smul : ∀ {p z} (a : A), rel p z →
      rel (a • p) (z * TensorProductAlgebra.flip Q lamPlus a) := by
    intro p z a h
    show (et ⊗ₜ[k] (1 : A) : S) • ((1 ⊗ₜ[k] a : S) • val p) = _
    rw [← mul_smul,
      show (et ⊗ₜ[k] (1 : A) : S) * (1 ⊗ₜ[k] a) = (1 ⊗ₜ[k] a) * (et ⊗ₜ[k] 1) by
      refine (pureTensor_mul _ _ _ _).trans (Eq.trans ?_ (pureTensor_mul _ _ _ _).symm)
      rw [mul_one, one_mul, mul_one, one_mul], mul_smul, h, ← tmul_mul_capTensor]
    rfl
  let bwdPair : M.carrier →+ P.carrier →+ Z ⧸ killedPart x N :=
    AddMonoidHom.mk' (fun n => AddMonoidHom.mk' (fun p => q n (zOf p)) fun p p' => by
        rw [hq n (p + p') _ (rel_add (hzOf p) (hzOf p'))]
        exact (congrArg (killedPart x N).mkQ (add_smul (zOf p) (zOf p')
          (show N.obj.carrier from n))).trans (map_add _ _ _))
      fun n n' => AddMonoidHom.ext fun p => (congrArg (killedPart x N).mkQ
        (smul_add (zOf p) (show N.obj.carrier from n) (show N.obj.carrier from n'))).trans
          (map_add _ _ _)
  let bwd : T →+ Z ⧸ killedPart x N := BalancedTensorProduct.lift bwdPair fun n a p => by
    show q (op a • n) (zOf p) = q n (zOf (a • p))
    rw [hq n _ _ (rel_smul a (hzOf p))]
    exact congrArg (killedPart x N).mkQ (mul_smul_obj N.obj _ _ _).symm
  have hbwd : ∀ n p z, rel p z → bwd (tmulHom n p) = q n z := hq
  have hcomm : ∀ y : S, (Algebra.TensorProduct.comm k A
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)) 1 * y = y := fun y => by
    rw [map_one, one_mul]
  let γ : P.carrier := ⟨capClassOf (D := D) (capTensor C Q w 1 x 1), by
    show (Algebra.TensorProduct.comm k A (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)) 1 •
      capClassOf (D := D) _ = _
    rw [map_one, one_smul]⟩
  have hγ : rel γ 1 := by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg _ ?_
    show (et ⊗ₜ[k] (1 : A) : S) * capTensor C Q w 1 x 1 = _
    rw [capTensor]
    refine (pureTensor_mul _ _ _ _).trans ?_
    rw [one_mul, one_mul, TensorProductAlgebra.idem_mul_idem Q (lamPlus ∘ gapSkip j)]
  have hflipγ : ∀ g : A, val ((TensorProductAlgebra.flip Q lamPlus g) • γ) =
      capClassOf (D := D) (capTensor C Q w 1 x g) := fun g => by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg _ ?_
    show (1 ⊗ₜ[k] TensorProductAlgebra.flip Q lamPlus g : S) * capTensor C Q w 1 x 1 = _
    rw [tmul_mul_capTensor, one_mul, TensorProductAlgebra.flip_flip]
  let fwd₀ : Z →+ T := (tmulHom (A := A) (M := M.carrier) (P := P.carrier)).flip γ
  have hfwd₀ : ∀ (g : A) (n : N.obj.carrier),
      fwd₀ (show Z from g • n) =
        tmulHom (show M.carrier from n) (TensorProductAlgebra.flip Q lamPlus g • γ) := fun g n =>
    (congrArg (fun y => tmulHom (A := A) (M := M.carrier) y γ)
      (congrArg (· • n) (TensorProductAlgebra.flip_flip Q lamPlus g).symm)).trans
      (tmulHom_smul _ _ _)
  have hker : ∀ y ∈ killedPart x N, fwd₀ y = 0 := by
    intro y hy
    have key : ∀ g ∈ boxKilled C Q D w x, ∀ n : N.obj.carrier,
        fwd₀ (show Z from g • n) = 0 := by
      intro g hg n
      have h0 : TensorProductAlgebra.flip Q lamPlus g • γ = 0 := Subtype.ext
        ((hflipγ g).trans ((Submodule.Quotient.mk_eq_zero _).2 (((hcap x).1 g).2 hg)))
      rw [hfwd₀, h0, map_zero]
    let V : Submodule k Z :=
      { carrier := {y | ∀ r : k, fwd₀ (r • y) = 0}
        zero_mem' := fun r => by rw [smul_zero, map_zero]
        add_mem' := fun hy hy' r => by rw [smul_add, map_add, hy r, hy' r, add_zero]
        smul_mem' := fun c y hy r => by rw [smul_smul]; exact hy _ }
    have hle : killedPart x N ≤ V := Submodule.span_le.2 fun y ⟨g, hg, n, hy⟩ r => by
      have : r • y = (show Z from g • (algebraMap k A r • n)) :=
        (congrArg (fun u : N.obj.carrier => algebraMap k A r • u) hy).trans
          ((mul_smul_obj N.obj _ g n).symm.trans ((congrArg (fun a : A => a • n)
            (Algebra.commutes r g)).trans (mul_smul_obj N.obj g _ n)))
      rw [this]
      exact key g hg _
    simpa only [one_smul] using hle hy 1
  let fwd : Z ⧸ killedPart x N →+ T :=
    QuotientAddGroup.lift (killedPart x N).toAddSubgroup fwd₀ hker
  have hfb : ∀ y, fwd (bwd y) =
      rightAct (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j) et) y := fun y =>
    DFunLike.congr_fun (balanced_ext (A := A) (M := M.carrier) (P := P.carrier)
      (f := fwd.comp bwd)
      (g := rightAct (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j) et))
      fun n p => by
        show fwd₀ (show Z from zOf p • (show N.obj.carrier from n)) = _
        refine (hfwd₀ _ _).trans ((congrArg (tmulHom n) ?_).trans (rightAct_tmul _ _ _).symm)
        refine Subtype.ext ((hflipγ _).trans ((hzOf p).symm.trans ?_))
        show (et ⊗ₜ[k] (1 : A) : S) • val p =
          (TensorProductAlgebra.flip Q (lamPlus ∘ gapSkip j)
            (unop (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j) et)) ⊗ₜ[k]
              (1 : A) : S) •
              val p
        exact congrArg (fun e => (e ⊗ₜ[k] (1 : A) : S) • val p)
          (TensorProductAlgebra.flip_flip Q (lamPlus ∘ gapSkip j) et).symm) y
  have hbf : ∀ y, bwd (fwd y) = y := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (hbwd _ _ _ hγ).trans
      (congrArg (killedPart x N).mkQ (one_smul A (show N.obj.carrier from y)))
  have hdeg : ∀ y ∈ tensorDeg P M i,
      bwd y ∈ (degreePart (i + D * boxShift C w (lamPlus j.castSucc)) N).map
        (killedPart x N).mkQ := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hmem =>
      obtain ⟨a, b, n, hn, p, hp, hab, rfl⟩ := hmem
      obtain ⟨z, hz, hpz⟩ := exists_mem_smul_eq_capClassOf hcap x hp
      refine ⟨(show Z from z • (show N.obj.carrier from n)), ?_, (hbwd n p z hpz).symm⟩
      have h := N.obj.smul_mem hz hn
      show z • (show N.obj.carrier from n) ∈ N.obj.deg _
      rw [show b + (D * boxShift C w (lamPlus j.castSucc) : ℤ) + a =
        i + D * boxShift C w (lamPlus j.castSucc) by omega] at h
      exact h
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
    | neg y _ hy => rw [map_neg]; exact neg_mem hy
  have hfwdmem : ∀ y ∈ (degreePart (i + D * boxShift C w (lamPlus j.castSucc)) N).map
      (killedPart x N).mkQ, fwd y ∈ tensorDeg P M i := by
    rintro _ ⟨y, hy, rfl⟩
    refine AddSubgroup.subset_closure ⟨i + D * boxShift C w (lamPlus j.castSucc),
      -(D * boxShift C w (lamPlus j.castSucc) : ℤ), y, hy, γ, ?_, by omega, rfl⟩
    have h1 : (1 : A) ∈ grading C Q D lamPlus (ν + capContent C w lamPlus j) 0 :=
      SetLike.GradedOne.one_mem
    have h := capClassOf_mem_deg (capTensor_mem_grading x h1)
    rwa [zero_sub] at h
  have hfix : ∀ y : Z ⧸ killedPart x N,
      rightAct (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j) et) (fwd y) = fwd y :=
    fun y => (hfb (fwd y)).symm.trans (congrArg fwd (hbf y))
  refine LinearEquiv.finrank_eq
    { toFun := fun y => ⟨bwd y.1, hdeg y.1 y.2.1⟩
      invFun := fun y => ⟨fwd y.1, hfwdmem y.1 y.2, hfix y.1⟩
      left_inv := fun y => Subtype.ext ((hfb y.1).trans y.2.2)
      right_inv := fun y => Subtype.ext (hbf y.1)
      map_add' := fun y y' => Subtype.ext (map_add bwd y.1 y'.1)
      map_smul' := fun r y => Subtype.ext ?_ }
  show bwd (rightAct (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j)
    (algebraMap k _ r)) y.1) = r • bwd y.1
  rw [AlgHom.commutes, MulOpposite.algebraMap_apply]
  exact DFunLike.congr_fun (balanced_ext (A := A) (M := M.carrier) (P := P.carrier)
    (f := bwd.comp
      (rightAct (op (algebraMap k (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) r))))
    (g := (DistribSMul.toAddMonoidHom _ r).comp bwd) fun n p => by
      show bwd (rightAct (op (algebraMap k _ r)) (tmulHom n p)) = r • q n (zOf p)
      rw [rightAct_tmul, ← P.central r p, hbwd n _ _ (rel_smul (algebraMap k A r) (hzOf p))]
      show (killedPart x N).mkQ _ = r • (killedPart x N).mkQ _
      rw [← map_smul]
      refine congrArg (killedPart x N).mkQ ?_
      show (zOf p * TensorProductAlgebra.flip Q lamPlus (algebraMap k A r)) •
          (show N.obj.carrier from n) =
        algebraMap k A r • zOf p • (show N.obj.carrier from n)
      rw [← mul_smul_obj, show TensorProductAlgebra.flip Q lamPlus (algebraMap k A r) =
        algebraMap k A r from congrArg unop (AlgHom.commutes
          (TensorProductAlgebra.flipHom Q lamPlus) r), Algebra.commutes]) y.1

end FloerLinks.Webster
