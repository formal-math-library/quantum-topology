/-
The graded dimension of the tensor product of two modules of a block.
-/
import Canon.Lemmas.FloerLinks.Webster.EmptyRowCohomology
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite
import Canon.Lemmas.FloerLinks.Webster.TensorCorner

/-!
# The graded dimension of a tensor product over a block

A module of a block is a bimodule over the block and the algebra of no strands, which is the
ground field. So the tensor product over the block of two modules, the first read on the right
through the reflection, is a graded vector space; its graded dimension is a pairing, symmetric in
the two modules and additive along the short exact sequences that stay exact.

## Main definitions

* `FloerLinks.Webster.moduleBimodule`: a module as a bimodule to the algebra of no strands.
* `FloerLinks.Webster.tensorPairing`: the pairing.

## Main results

* `FloerLinks.Webster.pieceSeries_of_exact`: graded dimensions along short exact sequences.
* `FloerLinks.Webster.finrank_ker_piece_map`: the kernel at the start of an exact sequence.
* `FloerLinks.Webster.tensorPairing_comm`, `FloerLinks.Webster.tensorPairing_projObj`
* `FloerLinks.Webster.tensorPairing_of_exact`
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite
open RightGradedModuleCat.GradedBimodule

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

variable (I) in
/-- No labels. -/
abbrev noLabels : Fin 0 → I → ℕ := fun m => m.elim0

variable (I) in
/-- The triple of no strands. -/
def noTriple : StendhalTriple (noLabels I) (0 : Multiset I) :=
  ⟨⟨fun m => (Nat.not_lt_zero _ m.isLt).elim, rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩

variable (Q) in
/-- The algebra of no strands is the ground field. -/
def noScalar : TensorProductAlgebra Q (noLabels I) (0 : Multiset I) →+* k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (TensorProductAlgebra Q (noLabels I) (0 : Multiset I)))
    (TensorProductAlgebra.algebraMap_zero_bijective Q _)).symm.toRingEquiv.toRingHom

/-- It is inverse to the map of the scalars. -/
theorem noScalar_algebraMap (r : k) :
    noScalar Q (algebraMap k (TensorProductAlgebra Q (noLabels I) (0 : Multiset I)) r) = r :=
  AlgEquiv.symm_apply_apply _ r

variable (Q) in
/-- The action of the algebra of no strands on the modules of a block. -/
def noAction (ls : Fin l → I → ℕ) (ν : Multiset I) :
    (TensorProductAlgebra Q (noLabels I) (0 : Multiset I))ᵐᵒᵖ →+*
      TensorProductAlgebra Q ls ν :=
  ((algebraMap k (TensorProductAlgebra Q ls ν)).comp (noScalar Q)).fromOpposite
    fun x _ => Algebra.commute_algebraMap_left (A := TensorProductAlgebra Q ls ν) (noScalar Q x) _

/-- A module of a block as a bimodule to the algebra of no strands. -/
def moduleBimodule (M : Mod C Q D ls ν) : RightGradedModuleCat.GradedBimodule
    (grading C Q D ls ν) (grading C Q D (noLabels I) (0 : Multiset I)) ℤ where
  carrier := M.obj.carrier
  isRightModule := Module.compHom M.obj.carrier (noAction Q ls ν)
  smulComm :=
    letI := Module.compHom M.obj.carrier (noAction Q ls ν)
    ⟨fun a b p => by
      show a • algebraMap k (TensorProductAlgebra Q ls ν) (noScalar Q b.unop) • p =
        algebraMap k (TensorProductAlgebra Q ls ν) (noScalar Q b.unop) • a • p
      rw [smul_smul, smul_smul, Algebra.commutes]⟩
  central r p := by
    show _ = algebraMap k (TensorProductAlgebra Q ls ν) (noScalar Q (algebraMap k _ r)) • p
    rw [noScalar_algebraMap]
  deg := M.obj.deg
  isInternal := M.obj.isInternal
  smul_mem ha hp := by
    rw [Int.cast_id]
    exact M.obj.smul_mem ha hp
  op_smul_mem {n z b p} hb hp := by
    show algebraMap k (TensorProductAlgebra Q ls ν) (noScalar Q b) • p ∈ M.obj.deg (z + (n : ℤ))
    by_cases hn : n = 0
    · subst hn
      have h := M.obj.smul_mem (SetLike.algebraMap_mem_graded (grading C Q D ls ν)
        (noScalar Q b)) hp
      simpa using h
    · rw [TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q _ hn hb, map_zero, map_zero,
        zero_smul]
      exact zero_mem _
  algebraMap_smul_mem r {z p} hp := by
    have h := M.obj.smul_mem (SetLike.algebraMap_mem_graded (grading C Q D ls ν) r) hp
    rwa [zero_add] at h

instance (M : Mod C Q D ls ν) : Module.Finite k
    (RestrictScalars k (TensorProductAlgebra Q ls ν) (moduleBimodule M).carrier) :=
  M.property

/-- The graded dimension of the tensor product of `M` with `X`, read on the right through the
reflection. -/
def tensorPairing (M X : Mod C Q D ls ν) : QSeries :=
  pieceSeries (noTriple I) ((tensorWith (moduleBimodule M)).obj X)

/-- Against the projective module of a triple it reads the graded dimension at the triple. -/
theorem tensorPairing_projObj (M : Mod C Q D ls ν) (t : StendhalTriple ls ν) :
    tensorPairing M (projObj C Q D t) = pieceSeries t M := by
  refine qSeries_ext fun j => ?_
  rw [tensorPairing, coeff_pieceSeries, coeff_pieceSeries, finrank_piece_tensorWith_projObj]
  refine congrArg Nat.cast (LinearEquiv.finrank_eq ?_)
  have hone : ∀ p : (moduleBimodule M).carrier,
      op (TensorProductAlgebra.idem Q (noLabels I) (noTriple I)) • p = p := fun p => by
    rw [idem_eq_one, op_one, one_smul]
  exact
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1⟩
      invFun := fun x => ⟨x.1, x.2.1, x.2.2, hone _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The parts at a triple of an exact pair of maps are exact. -/
theorem range_piece_map_eq_ker (s : StendhalTriple ls ν) (j : ℤ) {K P M : Mod C Q D ls ν}
    (f : K ⟶ P) (g : P ⟶ M) (hfg : Function.Exact (asRightLinear f) (asRightLinear g)) :
    LinearMap.range ((piece C Q D ls s j).map f).hom =
      LinearMap.ker ((piece C Q D ls s j).map g).hom := by
  refine le_antisymm ?_ fun (y : pieceSubspace C Q D ls s j P) hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact Subtype.ext (hfg.apply_apply_eq_zero x.1)
  · obtain ⟨x, hx⟩ := (hfg y.1).1 (congrArg Subtype.val hy)
    refine ⟨((pieceπ C Q D ls s j).app K).hom x, ?_⟩
    refine ((congrArg (fun ψ => ψ.hom x) ((pieceπ C Q D ls s j).naturality f)).symm).trans ?_
    refine (congrArg ((pieceπ C Q D ls s j).app P).hom hx).trans ?_
    exact Subtype.ext ((congrArg (fun z => (TensorProductAlgebra.idem Q ls s • z : P.obj.carrier))
      (GradedModule.component_of_mem P.obj.isInternal y.2.1)).trans y.2.2)

/-- The part at a triple of a surjection is surjective. -/
theorem surjective_piece_map (s : StendhalTriple ls ν) (j : ℤ) {P M : Mod C Q D ls ν}
    (g : P ⟶ M) (hg : Function.Surjective (asRightLinear g)) :
    Function.Surjective ((piece C Q D ls s j).map g).hom :=
  fun (y : pieceSubspace C Q D ls s j M) => by
  obtain ⟨x, hx⟩ := hg y.1
  refine ⟨((pieceπ C Q D ls s j).app P).hom x, ?_⟩
  refine ((congrArg (fun ψ => ψ.hom x) ((pieceπ C Q D ls s j).naturality g)).symm).trans ?_
  refine (congrArg ((pieceπ C Q D ls s j).app M).hom hx).trans ?_
  exact Subtype.ext ((congrArg (fun z => (TensorProductAlgebra.idem Q ls s • z : M.obj.carrier))
    (GradedModule.component_of_mem M.obj.isInternal y.2.1)).trans y.2.2)

/-- Along an exact pair of maps with the second one surjective, the kernel of the first has the
graded dimension left over. -/
theorem finrank_ker_piece_map (s : StendhalTriple ls ν) (j : ℤ) {K P M : Mod C Q D ls ν}
    (f : K ⟶ P) (g : P ⟶ M) (hfg : Function.Exact (asRightLinear f) (asRightLinear g))
    (hg : Function.Surjective (asRightLinear g)) :
    (Module.finrank k (LinearMap.ker ((piece C Q D ls s j).map f).hom) : ℤ) =
      QSeries.coeff (pieceSeries s K - pieceSeries s P + pieceSeries s M) j := by
  have hc : QSeries.coeff (pieceSeries s K - pieceSeries s P + pieceSeries s M) j =
      QSeries.coeff (pieceSeries s K) j - QSeries.coeff (pieceSeries s P) j +
        QSeries.coeff (pieceSeries s M) j := by
    refine (map_add (coeffHom j) _ _).trans ?_
    rw [map_sub]
    rfl
  have : ∀ X, Module.Finite k (pieceSubspace C Q D ls s j X) := finite_pieceSubspace s j
  let f' : pieceSubspace C Q D ls s j K →ₗ[k] pieceSubspace C Q D ls s j P :=
    ((piece C Q D ls s j).map f).hom
  let g' : pieceSubspace C Q D ls s j P →ₗ[k] pieceSubspace C Q D ls s j M :=
    ((piece C Q D ls s j).map g).hom
  have hex : LinearMap.range f' = LinearMap.ker g' := range_piece_map_eq_ker s j f g hfg
  have h1 := f'.finrank_range_add_finrank_ker
  have h2 := g'.finrank_range_add_finrank_ker
  rw [← hex, LinearMap.range_eq_top.2
    (show Function.Surjective g' from surjective_piece_map s j g hg), finrank_top] at h2
  show (Module.finrank k (LinearMap.ker f') : ℤ) = _
  rw [hc, coeff_pieceSeries, coeff_pieceSeries, coeff_pieceSeries]
  show _ = (Module.finrank k (pieceSubspace C Q D ls s j K) : ℤ) -
    (Module.finrank k (pieceSubspace C Q D ls s j P) : ℤ) +
      (Module.finrank k (pieceSubspace C Q D ls s j M) : ℤ)
  omega

/-- Graded dimensions add along a short exact sequence. -/
theorem pieceSeries_of_exact (s : StendhalTriple ls ν) {K P M : Mod C Q D ls ν} (f : K ⟶ P)
    (g : P ⟶ M) (hf : Function.Injective (asRightLinear f))
    (hfg : Function.Exact (asRightLinear f) (asRightLinear g))
    (hg : Function.Surjective (asRightLinear g)) :
    pieceSeries s P = pieceSeries s K + pieceSeries s M := by
  refine qSeries_ext fun j => ?_
  have h := finrank_ker_piece_map s j f g hfg hg
  rw [LinearMap.ker_eq_bot.2 (show Function.Injective ((piece C Q D ls s j).map f).hom from
    fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))), finrank_bot] at h
  have e : QSeries.coeff (pieceSeries s K - pieceSeries s P + pieceSeries s M) j =
      QSeries.coeff (pieceSeries s K) j - QSeries.coeff (pieceSeries s P) j +
        QSeries.coeff (pieceSeries s M) j :=
    (map_add (coeffHom j) _ _).trans (congrArg (· + _) (map_sub (coeffHom j) _ _))
  refine Eq.trans ?_ (map_add (coeffHom j) _ _).symm
  show QSeries.coeff (pieceSeries s P) j =
    QSeries.coeff (pieceSeries s K) j + QSeries.coeff (pieceSeries s M) j
  omega

/-- A scalar acts on a tensor product through the second factor. -/
theorem algebraMap_smul_tmul {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) G.carrier)]
    (X : Mod C Q D ls ν) (x : (asRightModule X).carrier) (p : G.carrier) (r : k) :
    algebraMap k (TensorProductAlgebra Q ls' ν') r •
        (show ((tensorWith G).obj X).obj.carrier from tmulHom x p) =
      (show ((tensorWith G).obj X).obj.carrier from
        tmulHom x (algebraMap k (TensorProductAlgebra Q ls ν) r • p)) := by
  show rightAct (TensorProductAlgebra.flipHom Q ls' (algebraMap k _ r)) (tmulHom x p) = _
  rw [AlgHom.commutes, MulOpposite.algebraMap_apply]
  exact (rightAct_tmul _ _ _).trans (congrArg (tmulHom x) (G.central r p).symm)

/-- The exchange of the two factors. -/
def tensorExchange (M X : Mod C Q D ls ν) :
    BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule X).carrier M.obj.carrier →+
      BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule M).carrier X.obj.carrier :=
  BalancedTensorProduct.lift
    (show (asRightModule X).carrier →+ M.obj.carrier →+ BalancedTensorProduct
        (TensorProductAlgebra Q ls ν) (asRightModule M).carrier X.obj.carrier from
      (tmulHom (A := TensorProductAlgebra Q ls ν) (M := (asRightModule M).carrier)
        (P := X.obj.carrier)).flip)
    fun x a m => by
      show tmulHom (show (asRightModule M).carrier from m)
          (TensorProductAlgebra.flip Q ls a • (show X.obj.carrier from x)) =
        tmulHom (show (asRightModule M).carrier from a • m) (show X.obj.carrier from x)
      refine (tmulHom_smul _ _ _).symm.trans (congrArg (fun y => tmulHom y _) ?_)
      show TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls a) • m = a • m
      rw [TensorProductAlgebra.flip_flip]

/-- Exchanging twice does nothing. -/
theorem tensorExchange_tensorExchange (M X : Mod C Q D ls ν) (z) :
    tensorExchange X M (tensorExchange M X z) = z :=
  DFunLike.congr_fun (balanced_ext (f := (tensorExchange X M).comp (tensorExchange M X))
    (g := AddMonoidHom.id _) fun _ _ => rfl) z

/-- The exchange keeps degrees. -/
theorem tensorExchange_mem (M X : Mod C Q D ls ν) {j : ℤ}
    {z : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule X).carrier
      M.obj.carrier}
    (hz : z ∈ tensorDeg (moduleBimodule M) (asRightModule X) j) :
    tensorExchange M X z ∈ tensorDeg (moduleBimodule X) (asRightModule M) j := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, b, m, hm, p, hp, hab, rfl⟩ := hz
    exact AddSubgroup.subset_closure ⟨b, a, p, hp, m, hm, (add_comm b a).trans hab, rfl⟩
  | zero => exact (congrArg (· ∈ _) (map_zero _)).mpr (zero_mem _)
  | add x y _ _ hx hy => exact (congrArg (· ∈ _) (map_add _ x y)).mpr (add_mem hx hy)
  | neg x _ hx => exact (congrArg (· ∈ _) (map_neg _ x)).mpr (neg_mem hx)

/-- **The pairing is symmetric.** -/
theorem tensorPairing_comm (M X : Mod C Q D ls ν) :
    tensorPairing M X = tensorPairing X M := by
  refine qSeries_ext fun j => ?_
  rw [tensorPairing, tensorPairing, coeff_pieceSeries, coeff_pieceSeries]
  refine congrArg Nat.cast (LinearEquiv.finrank_eq ?_)
  have hone : ∀ (M X : Mod C Q D ls ν) (z : ((tensorWith (moduleBimodule M)).obj X).obj.carrier),
      TensorProductAlgebra.idem Q (noLabels I) (noTriple I) • z = z := fun M X z => by
    rw [idem_eq_one, one_smul]
  refine
    { toFun := fun z => ⟨tensorExchange M X z.1, tensorExchange_mem M X z.2.1, hone X M _⟩
      invFun := fun z => ⟨tensorExchange X M z.1, tensorExchange_mem X M z.2.1, hone M X _⟩
      left_inv := fun z => Subtype.ext (tensorExchange_tensorExchange M X z.1)
      right_inv := fun z => Subtype.ext (tensorExchange_tensorExchange X M z.1)
      map_add' := fun z z' => Subtype.ext (map_add (tensorExchange M X) z.1 z'.1)
      map_smul' := fun r z => Subtype.ext ?_ }
  let c := algebraMap k (TensorProductAlgebra Q (noLabels I) (0 : Multiset I)) r
  let e : ((tensorWith (moduleBimodule M)).obj X).obj.carrier →+
      ((tensorWith (moduleBimodule X)).obj M).obj.carrier := tensorExchange M X
  show e (c • (show ((tensorWith (moduleBimodule M)).obj X).obj.carrier from z.1)) =
    c • e (show ((tensorWith (moduleBimodule M)).obj X).obj.carrier from z.1)
  let L : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule X).carrier
      M.obj.carrier →+
      ((tensorWith (moduleBimodule X)).obj M).obj.carrier :=
    e.comp (DistribSMul.toAddMonoidHom ((tensorWith (moduleBimodule M)).obj X).obj.carrier c)
  let R : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule X).carrier
      M.obj.carrier →+
      ((tensorWith (moduleBimodule X)).obj M).obj.carrier :=
    (DistribSMul.toAddMonoidHom ((tensorWith (moduleBimodule X)).obj M).obj.carrier c).comp e
  refine DFunLike.congr_fun (balanced_ext (f := L) (g := R) fun x m => ?_) z.1
  refine (congrArg e (algebraMap_smul_tmul (moduleBimodule M) X x m r)).trans
    (Eq.trans ?_ (algebraMap_smul_tmul (moduleBimodule X) M m x r).symm)
  show tmulHom (show (asRightModule M).carrier from
      algebraMap k (TensorProductAlgebra Q ls ν) r • m)
      (show X.obj.carrier from x) = _
  refine Eq.trans (congrArg (fun y => tmulHom y (show X.obj.carrier from x)) ?_)
    (tmulHom_smul _ _ _)
  show algebraMap k (TensorProductAlgebra Q ls ν) r • m =
    TensorProductAlgebra.flip Q ls (algebraMap k (TensorProductAlgebra Q ls ν) r) • m
  rw [show TensorProductAlgebra.flip Q ls (algebraMap k (TensorProductAlgebra Q ls ν) r) =
    algebraMap k _ r from congrArg unop
      ((AlgHom.commutes (TensorProductAlgebra.flipHom Q ls) r).trans
      (MulOpposite.algebraMap_apply r))]

/-- The pairing adds along a short exact sequence that stays exact. -/
theorem tensorPairing_of_exact (M : Mod C Q D ls ν) {X X' X'' : Mod C Q D ls ν} (f : X ⟶ X')
    (g : X' ⟶ X'') (hfg : Function.Exact (asRightLinear f) (asRightLinear g))
    (hg : Function.Surjective (asRightLinear g))
    (hinj : Function.Injective
      (BalancedTensorProduct.map (asRightLinear f) (LinearMap.id :
        (moduleBimodule M).carrier →ₗ[TensorProductAlgebra Q ls ν] (moduleBimodule M).carrier))) :
    tensorPairing M X' = tensorPairing M X + tensorPairing M X'' := by
  let F := tensorWith (moduleBimodule M)
  refine pieceSeries_of_exact (noTriple I) (F.map f) (F.map g) (fun a b hab => ?_) (fun y => ?_)
    fun y => ?_
  · exact hinj ((tensorWith_map_apply _ f a).symm.trans (hab.trans (tensorWith_map_apply _ f b)))
  · have h := BalancedTensorProduct.exact_map_left (N := (moduleBimodule M).carrier) hfg hg y
    exact ⟨fun hy => (h.1 ((tensorWith_map_apply _ g y).symm.trans hy)).imp fun x hx =>
        (tensorWith_map_apply _ f x).trans hx,
      fun ⟨x, hx⟩ => (tensorWith_map_apply _ g y).trans
        (h.2 ⟨x, (tensorWith_map_apply _ f x).symm.trans hx⟩)⟩
  · obtain ⟨x, hx⟩ := BalancedTensorProduct.map_surjective (N := (moduleBimodule M).carrier) hg
      (g := LinearMap.id) Function.surjective_id y
    exact ⟨x, (tensorWith_map_apply _ g x).trans hx⟩

end FloerLinks.Webster

end
