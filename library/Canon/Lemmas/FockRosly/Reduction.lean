/-
The reduction of the graph algebra to functions on the power of the group.
-/
import Canon.Lemmas.FockRosly.ClassicalData
import Canon.Lemmas.FockRosly.ModelEval
import Canon.Lemmas.FockRosly.ModelHom

/-!
# The reduction of the graph algebra

* `pointHom D hS g`: the character of the graph algebra at a family of elements of the group.
* `reductionHom D hS`: the reduction, a homomorphism to the regular functions on the power.
* `reductionHom_freeEntry`: it takes entries to matrix coefficients.
* `reductionHom_eq_zero_of_pow_smul`: it kills the torsion.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct Combinatorics LinearAlgebraicGroup

open Combinatorics.CiliatedGraph (EntrySpace EntryModule freeEntry RelationAlgebra)

namespace FockRoslyModel

/-- The complex numbers, with the series acting through their constant terms. -/
def Red : Type := ℂ

instance : CommRing Red := inferInstanceAs (CommRing ℂ)

instance : Algebra ℂ⟦X⟧ Red :=
  RingHom.toAlgebra (show ℂ⟦X⟧ →+* Red from (constantCoeff : ℂ⟦X⟧ →+* ℂ))

/-- The underlying number. -/
def Red.toComplex : Red →+* ℂ := RingHom.id ℂ

theorem Red.toComplex_algebraMap (r : ℂ⟦X⟧) :
    Red.toComplex (algebraMap ℂ⟦X⟧ Red r) = constantCoeff r :=
  rfl

theorem Red.algebraMap_X : algebraMap ℂ⟦X⟧ Red X = 0 :=
  constantCoeff_X

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H} [DecidableEq S]
  [Fintype S] {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} (D : ClassicalData Λ B α G)

omit [DecidableEq S] [Fintype S] [Finite V] [Finite H] in
/-- The lifts are natural modulo `X`. -/
theorem isNatural_lift (g : S → G) :
    IsNatural (S := S) Red fun e W => D.lift (g e) W :=
  fun e _ _ f φ v => D.dual_congr φ (D.π_hom_lift f (g e) v)

omit [DecidableEq S] [Fintype S] [Finite V] [Finite H] in
include D in
/-- The crossings are trivial modulo `X`. -/
theorem flatCrossings : FlatCrossings Λ B α := by
  intro Y U z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, smul_zero, add_zero]⟩
  | tmul u v => exact D.braiding_flat Y U v u
  | add a b ha hb =>
    obtain ⟨w, hw⟩ := ha
    obtain ⟨w', hw'⟩ := hb
    exact ⟨w + w', by rw [map_add, hw, hw', smul_add]; abel⟩

/-- The lifts respect tensor products modulo `X`. -/
theorem lift_mul (g : G) (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    algebraMap ℂ⟦X⟧ Red
        (dualTensorMap W W' (ψ ⊗ₜ[ℂ⟦X⟧] φ) (D.lift g (W ⊗ W') (v ⊗ₜ[ℂ⟦X⟧] w))) =
      algebraMap ℂ⟦X⟧ Red (φ (D.lift g W v)) * algebraMap ℂ⟦X⟧ Red (ψ (D.lift g W' w)) :=
  (D.dual_congr (W := W ⊗ W') (dualTensorMap W W' (ψ ⊗ₜ[ℂ⟦X⟧] φ))
    (D.π_lift_tmul g W W' v w)).trans (map_mul constantCoeff _ _)

variable (hS : Γ.IsOrientation S)

/-- The evaluation of the coend algebra at a family of elements of the group. -/
def pointEval (g : S → G) : GraphModel (Λ := Λ) (B := B) (α := α) hS →ₐ[ℂ⟦X⟧] Red :=
  AlgHom.ofLinearMap (evalModel (covers_vertexList hS) (isNatural_lift D g))
    (by
      rw [← cls_one, evalModel_cls]
      refine Finset.prod_eq_one fun e _ => ?_
      change constantCoeff ((1 : ℂ⟦X⟧) *
        (show ℂ⟦X⟧ from D.lift (g e) (𝟙_ (HadicWeightRep Λ B α)) (1 : ℂ⟦X⟧))) = 1
      rw [one_mul]
      exact (D.dual_congr (W := 𝟙_ (HadicWeightRep Λ B α)) (LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧)
        ((D.π_lift (g e) _ _).trans (D.unit_equivariant (g e) (1 : ℂ⟦X⟧)))).trans
          constantCoeff_one)
    (evalModel_mul (covers_vertexList hS) (isNatural_lift D g) (flatCrossings D)
      Red.algebraMap_X fun e W W' φ v ψ w => lift_mul D (g e) W W' φ v ψ w)

/-- The value of an entry at a family of elements of the group. -/
theorem pointEval_entry (g : S → G) (e : S) (W : HadicWeightRep Λ B α)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    pointEval D hS g (entry (covers_vertexList hS) e W (φ ⊗ₜ[ℂ⟦X⟧] v)) =
      algebraMap ℂ⟦X⟧ Red (φ (D.lift (g e) W v)) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, SingleAt x e ∧ x e = W :=
    ⟨_, singleAt_singleFam e W, singleFam_self e W⟩
  rw [entry_eq_entryAt _ hx]
  change evalModel (covers_vertexList hS) (isNatural_lift D g)
    (cls (vertexList hS) x (entryLegs x e φ v)) = _
  rw [evalModel_cls, edgesValue, Finset.prod_eq_single e]
  · exact congrArg₂ (fun a b => pairValue Red (D.lift (g e) (x e)) a b)
      (entryLegs_tgt e φ v) (entryLegs_src e φ v)
  · intro e' _ he
    refine (congrArg₂ (fun a b => pairValue Red (D.lift (g e') (x e')) a b)
      (entryLegs_unit_tgt he (hx e' he) φ v) (entryLegs_unit_src he (hx e' he) φ v)).trans ?_
    have key : ∀ {U : HadicWeightRep Λ B α} (h : U = 𝟙_ (HadicWeightRep Λ B α)),
        pairValue Red (D.lift (g e') U) (unitTgt h) (unitSrc h) = 1 := fun {U} h => by
      subst h
      change constantCoeff ((1 : ℂ⟦X⟧) *
        (show ℂ⟦X⟧ from D.lift (g e') (𝟙_ (HadicWeightRep Λ B α)) (1 : ℂ⟦X⟧))) = 1
      rw [one_mul]
      exact (D.dual_congr (W := 𝟙_ (HadicWeightRep Λ B α)) (LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧)
        ((D.π_lift (g e') _ _).trans (D.unit_equivariant (g e') (1 : ℂ⟦X⟧)))).trans
          constantCoeff_one
    exact key (hx e' he)
  · exact fun h => absurd (Finset.mem_univ e) h

/-- The character of the graph algebra at a family of elements of the group. -/
def pointHom (g : S → G) : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧] Red :=
  (pointEval D hS g).comp (modelHom hS)

theorem pointHom_freeEntry (g : S → G) (e : S) (W : HadicWeightRep Λ B α)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    Red.toComplex (pointHom D hS g (RelationAlgebra.mk Γ S (freeEntry S e W (φ ⊗ₜ[ℂ⟦X⟧] v)))) =
      constantCoeff (φ (D.lift (g e) W v)) := by
  rw [pointHom, AlgHom.comp_apply, modelHom_freeEntry, pointEval_entry, Red.toComplex_algebraMap]

omit [DecidableEq S] [Fintype S] [Finite V] [Finite H] in
/-- The coefficient of a form at the image of a vector is a regular function of the group. -/
theorem exists_regular (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M)
    (v : W.M) : ∃ f ∈ regularFunctions n ℂ,
      ∀ g : G, constantCoeff (φ (D.lift g W v)) = f g := by
  obtain ⟨f, hf, hfg⟩ := D.rational W (D.π W v) (D.formRed W φ)
  refine ⟨f, hf, fun g => ?_⟩
  rw [← hfg g, ← D.π_lift, D.formRed_π]

omit [DecidableEq S] [Fintype S] in
/-- The generators of the graph algebra generate it: a property closed under sums and products
that holds for scalars and entries holds everywhere. -/
theorem graphAlgebra_induction {p : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S → Prop}
    (hC : ∀ r, p (algebraMap ℂ⟦X⟧ _ r))
    (he : ∀ (e : S) (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
      p (RelationAlgebra.mk Γ S (freeEntry S e W (φ ⊗ₜ[ℂ⟦X⟧] v))))
    (ha : ∀ a b, p a → p b → p (a + b)) (hm : ∀ a b, p a → p b → p (a * b))
    (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) : p s := by
  let _ : DecidableEq (↥S × HadicWeightRep Λ B α) := Classical.decEq _
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ⟦X⟧
    (CiliatedGraph.GraphRel (Λ := Λ) (B := B) (α := α) Γ S) s
  change p (RelationAlgebra.mk Γ S t)
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact hC r
  | mul a b iha ihb => rw [map_mul]; exact hm _ _ iha ihb
  | add a b iha ihb => rw [map_add]; exact ha _ _ iha ihb
  | ι z =>
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; simpa using hC 0
    | add a b iha ihb => rw [map_add, map_add]; exact ha _ _ iha ihb
    | of i z =>
      obtain ⟨e, W⟩ := i
      change p (RelationAlgebra.mk Γ S (TensorAlgebra.ι ℂ⟦X⟧
        (DirectSum.lof ℂ⟦X⟧ _ (fun q => EntrySpace q.2) (e, W) z)))
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]; simpa using hC 0
      | add a b iha ihb => rw [map_add, map_add, map_add]; exact ha _ _ iha ihb
      | tmul φ v =>
        have h := he e W φ v
        simp only [freeEntry, LinearMap.comp_apply] at h
        convert h

/-- The character at a family is regular in the family. -/
theorem pointHom_mem (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :
    (fun g => Red.toComplex (pointHom D hS g s)) ∈ powerRegularFunctions G S := by
  induction s using graphAlgebra_induction with
  | hC r =>
    have : (fun g : S → G => Red.toComplex (pointHom D hS g (algebraMap ℂ⟦X⟧ _ r))) =
        algebraMap ℂ ((S → G) → ℂ) (constantCoeff r) := funext fun g => by
      rw [AlgHom.commutes, Red.toComplex_algebraMap]
      rfl
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | he e W φ v =>
    obtain ⟨f, hf, hfg⟩ := exists_regular D W φ v
    have : (fun g : S → G => Red.toComplex (pointHom D hS g
        (RelationAlgebra.mk Γ S (freeEntry S e W (φ ⊗ₜ[ℂ⟦X⟧] v))))) =
        fun g => f (g e : GL n ℂ) := funext fun g => by
      rw [pointHom_freeEntry, hfg]
    rw [this]
    exact Algebra.subset_adjoin ⟨(e, ⟨f, hf⟩), rfl⟩
  | ha a b iha ihb =>
    simp only [map_add]
    exact Subalgebra.add_mem _ iha ihb
  | hm a b iha ihb =>
    simp only [map_mul]
    exact Subalgebra.mul_mem _ iha ihb

/-- The reduction of the graph algebra. -/
def reductionHom : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →+* powerRegularFunctions G S :=
  RingHom.codRestrict (RingHom.pi fun g => Red.toComplex.comp (pointHom D hS g).toRingHom)
    _ (pointHom_mem D hS)

theorem reductionHom_apply (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) (g : S → G) :
    (reductionHom D hS s).1 g = Red.toComplex (pointHom D hS g s) :=
  rfl

/-- The reduction takes entries to matrix coefficients. -/
theorem reductionHom_freeEntry (g : S → G) (e : S) (W : HadicWeightRep Λ B α)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    (reductionHom D hS (RelationAlgebra.mk Γ S (freeEntry S e W (φ ⊗ₜ[ℂ⟦X⟧] v)))).1 g =
      constantCoeff (φ (D.lift (g e) W v)) :=
  pointHom_freeEntry D hS g e W φ v

omit [DecidableEq S] [Fintype S] [Finite V] [Finite H]
  [BraidedCategory (HadicWeightRep Λ B α)] in
/-- Polynomials in the generators are natural. -/
theorem isNatural_wordOp (w : S → FreeAlgebra ℂ⟦X⟧ (Letter 𝔥 ι)) :
    IsNatural (S := S) (Λ := Λ) (B := B) (α := α) ℂ⟦X⟧ fun e W => wordOp W (w e) :=
  fun e _ _ f φ v => congrArg (fun u => algebraMap ℂ⟦X⟧ ℂ⟦X⟧ (φ u))
    (LinearMap.congr_fun (hom_wordOp f (w e)) v)

omit [Finite V] [Finite H] in
/-- On one class of the coend algebra the evaluation at polynomials in the generators gives that
at the elements of the group. -/
theorem exists_support {LL : List (List (S × Bool))} (hLL : Covers LL) (g : S → G)
    (q : Model (Λ := Λ) (B := B) (α := α) LL) :
    ∃ Xs : List (S → HadicWeightRep Λ B α), ∀ w : S → FreeAlgebra ℂ⟦X⟧ (Letter 𝔥 ι),
      (∀ x ∈ Xs, ∀ e v, D.π (x e) (wordOp (x e) (w e) v) = D.R (x e) (g e) (D.π (x e) v)) →
        algebraMap ℂ⟦X⟧ Red (evalModel hLL (isNatural_wordOp w) q) =
          evalModel hLL (isNatural_lift D g) q := by
  induction q using CoendAlgebra.induction with
  | h0 => exact ⟨[], fun w _ => by rw [map_zero, map_zero, map_zero]⟩
  | ha a b iha ihb =>
    obtain ⟨l, hl⟩ := iha
    obtain ⟨l', hl'⟩ := ihb
    exact ⟨l ++ l', fun w hw => by
      rw [map_add, map_add, map_add, hl w fun x hx => hw x (List.mem_append_left _ hx),
        hl' w fun x hx => hw x (List.mem_append_right _ hx)]⟩
  | hi x t =>
    refine ⟨[x], fun w hw => ?_⟩
    have key : (Algebra.linearMap ℂ⟦X⟧ Red ∘ₗ evalModel hLL (isNatural_wordOp w)) ∘ₗ
        CoendAlgebra.incl _ x =
          evalModel hLL (isNatural_lift D g) ∘ₗ CoendAlgebra.incl _ x := by
      refine graph_hom_ext hLL.1 fun a => ?_
      change algebraMap ℂ⟦X⟧ Red (evalModel hLL (isNatural_wordOp w) (cls LL x a)) =
        evalModel hLL (isNatural_lift D g) (cls LL x a)
      rw [evalModel_cls, evalModel_cls, edgesValue, map_prod]
      refine Finset.prod_congr rfl fun e _ => ?_
      refine D.dual_congr (a (e, true)) ?_
      exact (hw x (List.mem_singleton_self x) e (a (e, false))).trans
        (D.π_lift (g e) (x e) (a (e, false))).symm
    exact LinearMap.congr_fun key t

/-- The reduction kills elements killed by a power of `X`. -/
theorem reductionHom_eq_zero_of_pow_smul {k : ℕ}
    {s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S} (h : (X ^ k : ℂ⟦X⟧) • s = 0) :
    reductionHom D hS s = 0 := by
  refine Subtype.ext (funext fun g => ?_)
  rw [reductionHom_apply]
  change Red.toComplex (evalModel (covers_vertexList hS) (isNatural_lift D g) (modelHom hS s)) = 0
  obtain ⟨Xs, hXs⟩ := exists_support D (covers_vertexList hS) g (modelHom hS s)
  choose w hw using fun e => D.exists_word (g e) (Xs.map fun x => x e)
  rw [← hXs w fun x hx e v => hw e (x e) (List.mem_map.2 ⟨x, hx, rfl⟩) v]
  have hz : evalModel (covers_vertexList hS) (isNatural_wordOp w) (modelHom hS s) = 0 := by
    have h' := congrArg (fun t => evalModel (covers_vertexList hS) (isNatural_wordOp w)
      (modelHom hS t)) h
    simp only [map_smul, map_zero, smul_eq_mul] at h'
    exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ X_ne_zero)
  rw [hz, map_zero, map_zero]

end FockRoslyModel
