/-
The net of the Fock spaces of the square-integrable functions on intervals.
-/
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.FurtherNotions.FockNet.HalfDensity
import Canon.Lemmas.FurtherNotions.FockNet.Quantisation
import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic

/-!
# The Fock net

An interval gets all operators on the Fock space of its real square-integrable functions. An
embedding moves functions as half-densities, and so acts on the operators; a reversing one
transposes them as well. The algebras are factors of type I, and a smaller interval has a smaller
algebra.

## Main definitions

* `FurtherNotions.FockNet.net`: the net.

## Main results

* `FurtherNotions.FockNet.isGeneratedBy`, `FurtherNotions.FockNet.exists_splitHom`,
  `FurtherNotions.FockNet.exists_unitary`: strong additivity, the split property and inner covariance.
* `FurtherNotions.FockNet.isIrreducible`: its algebras are factors.
* `FurtherNotions.FockNet.not_surjective_map`: proper subintervals have proper subalgebras.
-/

open ConformalNet Filter GroupVonNeumann Interval Topology VonNeumannAlgebra
open PairNet (orient)
open SmallNets (reverses)
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.FockNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {I J K : Interval}

/-- The operators on the space of an interval. -/
abbrev Op (I : Interval) : Type := Fock (Square I) →L[ℂ] Fock (Square I)

/-- The algebra of an interval. -/
def alg (I : Interval) : VonNeumannAlgCat.{0} :=
  { space := Fock (Square I), alg := allOperators (Fock (Square I)) }

/-- Two steps, each of which may transpose an operator, transpose it exactly when one of them does
and the other does not. -/
theorem orient_orient {X : Type} (a b : Bool) (x : GroupL2 X →L[ℂ] GroupL2 X) :
    orient a (orient b x) = orient (xor a b) x := by
  cases a <;> cases b
  exacts [rfl, rfl, rfl, transpose_transpose EllTwo.conj_conj x]

/-- The action of an embedding on operators. -/
def op (f : Emb I J) (x : Op I) : Op J := quant (halfDensity f) (orient (reverses f) x)

/-- Moving an operator first and transposing it then, if at all, gives the same action. -/
theorem op_eq (f : Emb I J) (x : Op I) :
    op f x = orient (reverses f) (quant (halfDensity f) x) := by
  rw [op]
  cases reverses f
  exacts [rfl, quant_transpose _ x]

/-- An embedding that preserves the orientation moves operators and does not transpose them. -/
theorem op_of_isPreserving {f : Emb I J} (hf : f.IsPreserving) (x : Op I) :
    op f x = quant (halfDensity f) x := by
  rw [op, SmallNets.reverses_eq_false hf]
  rfl

/-- An embedding that reverses the orientation transposes operators before it moves them. -/
theorem op_of_not_isPreserving {f : Emb I J} (hf : ¬ f.IsPreserving) (x : Op I) :
    op f x = quant (halfDensity f) (transpose (EllTwo.conj _) x) := by
  rw [op, SmallNets.reverses_eq_true hf]
  rfl

/-- The identity of an interval acts as the identity. -/
theorem op_id (x : Op I) : op (Emb.id I) x = x := by
  rw [op_of_isPreserving Emb.isPreserving_id, halfDensity_id, quant_id]

/-- A composite of embeddings acts as the composite of their actions. -/
theorem op_comp (g : Emb J K) (f : Emb I J) (x : Op I) : op (g.comp f) x = op g (op f x) := by
  rw [op_eq f, op, op, orient_orient, ← SmallNets.reverses_comp, halfDensity_comp, quant_comp]
  cases reverses (g.comp f)
  exacts [rfl, congrArg _ (quant_transpose _ x)]

/-- The action of an embedding sends the identity operator to the identity operator. -/
theorem op_one (f : Emb I J) : op f 1 = 1 := by
  rw [op]
  cases reverses f
  · exact map_one (quant _)
  · exact (congrArg (quant _) (transpose_one EllTwo.conj_conj)).trans (map_one (quant _))

/-- The action of an embedding respects adjoints. -/
theorem op_star (f : Emb I J) (x : Op I) : op f (star x) = star (op f x) := by
  rw [op, op, ← map_star]
  cases reverses f
  · rfl
  · exact congrArg (quant _) (transpose_star EllTwo.conj_conj x)

/-- The action of an embedding is injective. -/
theorem op_injective (f : Emb I J) : Function.Injective (op f) := fun x y h => by
  have h' := congrArg (orient (reverses f)) (quant_injective _ h)
  rw [orient_orient, orient_orient, Bool.xor_self] at h'
  exact h'

/-- The action of an embedding that preserves the orientation respects products. -/
theorem op_mul {f : Emb I J} (hf : f.IsPreserving) (x y : Op I) :
    op f (x * y) = op f x * op f y := by
  rw [op_of_isPreserving hf, op_of_isPreserving hf, op_of_isPreserving hf, map_mul]

/-- The action of an embedding that reverses the orientation reverses the order in products. -/
theorem op_mul_rev {f : Emb I J} (hf : ¬ f.IsPreserving) (x y : Op I) :
    op f (x * y) = op f y * op f x := by
  rw [op_of_not_isPreserving hf, op_of_not_isPreserving hf, op_of_not_isPreserving hf,
    transpose_mul EllTwo.conj_conj, map_mul]

/-- The action of an embedding is a normal map. -/
theorem isNormalMap_op (f : Emb I J) :
    IsNormalMap fun x : (allOperators (Fock (Square I))).toStarSubalgebra => op f x.1 := by
  simp only [op_eq]
  have h := isNormalMap_quant (halfDensity f) (allOperators (Fock (Square I)))
  cases reverses f
  exacts [h, h.transpose EllTwo.conj_conj]

/-- The map of an embedding. -/
def map (f : Emb I J) : (alg I).Elements →ₗ[ℂ] (alg J).Elements where
  toFun x := ⟨op f x.1, mem_allOperators _⟩
  map_add' x y := Subtype.ext
    ((congrArg (quant _) (map_add (orient (reverses f)) x.1 y.1)).trans (map_add (quant _) _ _))
  map_smul' c x := Subtype.ext
    ((congrArg (quant _) (map_smul (orient (reverses f)) c x.1)).trans (map_smul (quant _) _ _))

/-- **The Fock net.** -/
def net : Net where
  alg := alg
  map := map
  map_one f := Subtype.ext (op_one f)
  map_star f x := Subtype.ext (op_star f x.1)
  map_mul _ hf x y := Subtype.ext (op_mul hf x.1 y.1)
  map_mul_rev _ hf x y := Subtype.ext (op_mul_rev hf x.1 y.1)
  map_normal := isNormalMap_op
  map_injective f _ _ h := Subtype.ext (op_injective f (congrArg Subtype.val h))
  map_id _ x := Subtype.ext (op_id x.1)
  map_comp g f x := Subtype.ext (op_comp g f x.1)

/-- What commutes with the operators of two intervals that cover a third is a scalar. -/
theorem exists_eq_smul_one_of_cover (f : Emb I K) (g : Emb J K)
    (h : f.range ∪ g.range = K.carrier) (T : Op K) (hf : ∀ x, op f x * T = T * op f x)
    (hg : ∀ y, op g y * T = T * op g y) : ∃ c : ℂ, T = c • 1 := by
  have key : ∀ {I : Interval} (f : Emb I K), (∀ x, op f x * T = T * op f x) →
      ∀ x, quant (halfDensity f) x * T = T * quant (halfDensity f) x := fun f hf x => by
    have h' := hf (orient (reverses f) x)
    rw [op, orient_orient, Bool.xor_self] at h'
    exact h'
  obtain ⟨U, hU⟩ := exists_comp_eq (restIncl (halfDensity f)) (halfDensity g) fun k =>
    exists_halfDensity_eq f g h k fun ξ => inner_apply_rest _ ξ k
  refine exists_eq_smul_one (halfDensity f) T (key f hf) fun y => ?_
  rw [← hU, quant_comp]
  exact key g hg _

/-- Strong additivity: the images of the algebras of two subintervals that cover an interval
generate the algebra of this interval. -/
theorem isGeneratedBy (f : Emb I K) (g : Emb J K) (h : f.range ∪ g.range = K.carrier) :
    (alg K).alg.IsGeneratedBy
      (Set.range (fun x => (net.map f x).1) ∪ Set.range (fun y => (net.map g y).1)) := by
  refine ⟨fun x _ => mem_allOperators x, fun Q hQ x _ => ?_⟩
  rw [← SetLike.mem_coe, ← Q.commutant_commutant]
  refine mem_commutant_iff.2 fun z hz => ?_
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_cover f g h z
    (fun x => mem_commutant_iff.1 hz _ (hQ (Or.inl ⟨⟨x, mem_allOperators _⟩, rfl⟩)))
    (fun y => mem_commutant_iff.1 hz _ (hQ (Or.inr ⟨⟨y, mem_allOperators _⟩, rfl⟩)))
  exact ((Commute.one_left (x : Op K)).smul_left c).eq

/-- The split property. -/
theorem exists_splitHom (f : Emb I K) (g : Emb J K) (hf : f.IsPreserving) (hg : g.IsPreserving)
    (h : Disjoint f.range g.range) :
    ∃ Φ : NormalStarAlgHom (spatialTensor (net.alg I).alg (net.alg J).alg) (net.alg K).alg,
      (∀ x, Φ (leftFactor _ x) = net.map f x) ∧ ∀ y, Φ (rightFactor _ y) = net.map g y := by
  have ho := inner_halfDensity f g (h.mono interior_subset interior_subset)
  refine ⟨NormalStarAlgHom.ofRep ((joinHom _ _ ho).comp
    (spatialTensor (net.alg I).alg (net.alg J).alg).toStarSubalgebra.subtype)
    (isNormalMap_joinHom _ _ ho _) fun _ => mem_allOperators _, fun x => Subtype.ext ?_,
    fun y => Subtype.ext ?_⟩
  · exact (joinHom_leftAmp _ _ ho x.1).trans (op_of_isPreserving hf x.1).symm
  · exact (joinHom_rightAmp _ _ ho y.1).trans (op_of_isPreserving hg y.1).symm

/-- Inner covariance. -/
theorem exists_unitary (f : Emb I I) (hr : f.range = I.carrier) (hf : f.IsPreserving) :
    ∃ u ∈ unitary (net.alg I).Elements, ∀ x, net.map f x = u * x * star u := by
  obtain ⟨U, h1, h2, h3⟩ := exists_unitary_quant_eq (halfDensity f) (surjective_halfDensity f hr)
  exact ⟨⟨U, mem_allOperators U⟩, Unitary.mem_iff.2 ⟨Subtype.ext h1, Subtype.ext h2⟩,
    fun x => Subtype.ext ((op_of_isPreserving hf x.1).trans (h3 x.1))⟩

/-- The algebras of the Fock net are of type I. -/
theorem isTypeI (I : Interval) : (net.alg I).alg.IsTypeI := isTypeI_allOperators

/-- The algebras of the Fock net are factors. -/
theorem isIrreducible : net.IsIrreducible := fun I => (isTypeI I).1

/-- **A smaller interval has a smaller algebra.** -/
theorem not_surjective_map (f : Emb I J) (h : f.range ≠ J.carrier) :
    ¬ Function.Surjective (net.map f) := fun hs => by
  obtain ⟨k, hk, hk'⟩ := exists_ne_zero f h
  refine not_surjective_quant (halfDensity f) hk hk' fun z => ?_
  obtain ⟨x, hx⟩ := hs ⟨z, mem_allOperators z⟩
  exact ⟨orient (reverses f) x.1, congrArg Subtype.val hx⟩

/-- The projection onto the vacuum is neither zero nor one. -/
theorem exists_isStarProjection (J : Interval) :
    ∃ p : Op J, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
  have hm : (J.lo + J.hi) / 2 < J.hi := by linarith [J.lt]
  let I : Interval := ⟨J.lo, (J.lo + J.hi) / 2, by linarith [J.lt]⟩
  obtain ⟨k, hk, -⟩ := exists_ne_zero (Emb.incl (I := I) (J := J) le_rfl hm.le) fun h =>
    hm.not_ge ((show (Emb.incl (I := I) (J := J) le_rfl hm.le).range =
      Set.Icc J.lo ((J.lo + J.hi) / 2) from Subtype.range_coe) ▸ h ▸ J.hi_mem).2
  have h0 : ‖exponential (0 : Square J)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    two_ne_zero).1 (by rw [norm_exponential_sq, inner_zero_left, Real.exp_zero])
  refine ⟨_, InnerProductSpace.isStarProjection_rankOne_self h0, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun T : Op J => ‖T (exponential 0)‖) h
    simp [h0] at h1
  · have h1 := congrArg (fun T : Op J => ‖T (exponential k)‖ ^ 2) h
    simp only [InnerProductSpace.rankOne_apply, inner_exponential, inner_zero_left, Real.exp_zero,
      Complex.ofReal_one, one_smul, one_apply_eq_self, norm_exponential_sq] at h1
    exact hk (inner_self_eq_zero.1 ((Real.exp_eq_one_iff _).1 h1.symm))

end FurtherNotions.FockNet
