/-
The Massey invariant of a closed 3-manifold as the first map of an exact sequence.
-/
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.SecondHomology
import Canon.FurtherTheorems.TreeLevel

/-!
# The Massey invariant by labels and by cup products

The Massey invariant of a closed 3-manifold is a homomorphism on `H₂(M; ℤ)` after Poincaré duality.
This homomorphism is minus the one that the defects of labels of the edges give, and its values on
`u ∩ w` are the products `u ∪ ⟨u_I⟩` on the fundamental class `w`.

## Main results

* `FurtherTheorems.TreeLevel.isMasseyInvariant_iff_of_hom`: the invariant by the defects of labels.
* `FurtherTheorems.TreeLevel.isMasseyInvariant_of_sum`: the invariant by the products `u ∪ ⟨u_I⟩`.
-/

open CategoryTheory AlgebraicTopology Simplicial TopManifold
open FurtherTheorems.JohnsonMassey FurtherTheorems.EdgeLabel

namespace FurtherTheorems.TreeLevel

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k r : ℕ}
  {θ : (singularHomologyB ℤ 2).obj (TopCat.of M) →+ Additive (Group.lowerCentralPiece F k)}
  {w : (singularHomologyB ℤ 3).obj (TopCat.of M)}
  {μ : singularCohomologyB ℤ M ℤ 1 →+ Additive (Group.lowerCentralPiece F k)}

/-- Chains that differ by a boundary have the same class. -/
private theorem cycleClass_eq_of_d {z z' : (singularChainComplexB ℤ M).X 2}
    (b : (singularChainComplexB ℤ M).X 3)
    (h : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 3 2)) b = z - z') :
    cycleClass ℤ (singularChainComplexB ℤ M) 2 z =
      cycleClass ℤ (singularChainComplexB ℤ M) 2 z' := by
  have hz : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).g) z =
      (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).g) z' := by
    have h2 : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 2
        ((ComplexShape.down ℕ).next 2))) (z - z') = 0 := by
      rw [← h]
      exact congrArg (fun f => (ModuleCat.Hom.hom f) b)
        ((singularChainComplexB ℤ M).d_comp_d 3 2 ((ComplexShape.down ℕ).next 2))
    exact sub_eq_zero.1 ((map_sub (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 2
      ((ComplexShape.down ℕ).next 2))) z z').symm.trans h2)
  have hi : ∀ t : LinearMap.ker (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).g),
      (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 2))
        ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).moduleCatCyclesIso.inv) t) = t.1 :=
    fun t => congrArg (fun f => (ModuleCat.Hom.hom f) t)
      ((singularChainComplexB ℤ M).sc 2).moduleCatCyclesIso_inv_iCycles
  have hinj := (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ M).iCycles 2)).1
    inferInstance
  have hs : ∀ t t' : LinearMap.ker (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).g),
      t.1 = z → t'.1 = z' →
      (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).homologyπ 2))
        ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).moduleCatCyclesIso.inv) t) =
      (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).homologyπ 2))
        ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).moduleCatCyclesIso.inv) t') := by
    intro t t' ht ht'
    have he := hinj ((map_sub (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 2)) _ _).trans
      ((congrArg₂ (· - ·) ((hi t).trans ht) ((hi t').trans ht')).trans
        (h.symm.trans (congrArg (fun f => (ModuleCat.Hom.hom f) b)
          ((singularChainComplexB ℤ M).toCycles_i 3 2)).symm)))
    exact sub_eq_zero.1
      ((map_sub (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).homologyπ 2)) _ _).symm.trans
        ((congrArg (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).homologyπ 2)) he).trans
          (congrArg (fun f => (ModuleCat.Hom.hom f) b)
            ((singularChainComplexB ℤ M).toCycles_comp_homologyπ 3 2))))
  unfold cycleClass
  by_cases hx : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).g) z = 0
  · rw [dif_pos hx, dif_pos (hz.symm.trans hx)]
    exact hs ⟨z, hx⟩ ⟨z', hz.symm.trans hx⟩ rfl rfl
  · rw [dif_neg hx, dif_neg fun hx' => hx (hz.trans hx')]

/-- Equal composites of maps of simplices give equal faces. -/
private theorem map_map_eq (X : SSet.{0}) {a b b' c : ℕ} {f : ⦋a⦌ ⟶ ⦋b⦌} {g : ⦋b⦌ ⟶ ⦋c⦌}
    {f' : ⦋a⦌ ⟶ ⦋b'⦌} {g' : ⦋b'⦌ ⟶ ⦋c⦌} (h : f ≫ g = f' ≫ g')
    (s : X.obj (Opposite.op ⦋c⦌)) :
    X.map f.op (X.map g.op s) = X.map f'.op (X.map g'.op s) := by
  have h' := congrArg (fun e : ⦋a⦌ ⟶ ⦋c⦌ => X.map e.op s) h
  simpa only [op_comp, Functor.map_comp, comp_apply] using h'

/-- The inclusions of a coproduct of copies of a module are the functions on one point. -/
private theorem sigmaConst_ι (S : Type) (A : ModuleCat.{0} ℤ) (s : S) (a : A) :
    sigmaConstLinearEquivFinsupp S A
      ((ModuleCat.Hom.hom (Limits.Sigma.ι (fun _ : S => A) s)) a) = Finsupp.single s a := by
  classical
  first
  | (simp; done)
  | (rw [← LinearEquiv.eq_symm_apply]; simp; done)
  | exact congrArg (fun f => (ModuleCat.Hom.hom f) a) (Limits.Sigma.ι_desc _ _)
  | exact congrArg (fun f => (ModuleCat.Hom.hom f) a)
      (Limits.colimit.comp_coconePointUniqueUpToIso_hom _ ⟨s⟩)
  | exact (congrArg (finsuppLEquivDirectSum ℤ A S).symm
      (congrArg (fun f => (ModuleCat.Hom.hom f) a)
        (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : S => A) s))).trans
      (finsuppLEquivDirectSum_symm_lof _ _ _ _ _)
  | exact (congrArg (finsuppLequivDFinsupp ℤ).symm
      (congrArg (fun f => (ModuleCat.Hom.hom f) a)
        (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : S => A) s))).trans
      (DFinsupp.toFinsupp_single _ _)
  | simp [sigmaConstLinearEquivFinsupp]

/-- A map of index sets takes inclusions to inclusions. -/
private theorem ι_sigmaConst_map {S T : Type} (A : ModuleCat.{0} ℤ) (f : S ⟶ T) (s : S) :
    Limits.Sigma.ι (fun _ : S => A) s ≫ (Limits.sigmaConst.obj A).map f =
      Limits.Sigma.ι (fun _ : T => A) (f s) := by
  first
  | exact (Limits.Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
  | simp [Limits.sigmaConst]

/-- The chain of a simplex as an element of the coproduct. -/
private theorem chain_ι (n : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n⦌)) :
    singularChainLinearEquivFinsupp ℤ M n
      ((ModuleCat.Hom.hom (Limits.Sigma.ι
        (fun _ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n⦌) =>
          ModuleCat.of ℤ (ULift.{0, 0} ℤ)) s)) (ULift.up (1 : ℤ))) = Finsupp.single s 1 := by
  have h := sigmaConst_ι ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n⦌))
    (ModuleCat.of ℤ (ULift.{0, 0} ℤ)) s (ULift.up (1 : ℤ))
  refine (congrArg (Finsupp.mapRange (fun a : ULift.{0, 0} ℤ => a.down) rfl) h).trans ?_
  exact Finsupp.mapRange_single

/-- An additive map on an alternating sum of morphisms. -/
private theorem map_alternating {C : Type*} [Category C] [Preadditive C] {A B : C} {S : Type}
    {m : ℕ} (φ : (A ⟶ B) →+ (S →₀ ℤ)) (f : Fin m → (A ⟶ B)) (t : Fin m → S)
    (h : ∀ i, φ (f i) = Finsupp.single (t i) 1) :
    φ (∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • f i) =
      ∑ i : Fin m, Finsupp.single (t i) ((-1 : ℤ) ^ (i : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, h]
  first
  | exact (map_zsmul (Finsupp.singleAddHom (t i)) ((-1 : ℤ) ^ (i : ℕ)) (1 : ℤ)).symm.trans
      (congrArg (Finsupp.single (t i)) (by simp))
  | simp

/-- The boundary of a simplex is the alternating sum of its faces. -/
private theorem d_single (n : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n + 1⦌)) :
    singularChainLinearEquivFinsupp ℤ M n
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d (n + 1) n))
        ((singularChainLinearEquivFinsupp ℤ M (n + 1)).symm (Finsupp.single s 1))) =
      ∑ i : Fin (n + 2), Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ i s)
        ((-1 : ℤ) ^ (i : ℕ)) := by
  let Y : SimplicialObject (ModuleCat.{0} ℤ) :=
    ((SimplicialObject.whiskering (Type) (ModuleCat.{0} ℤ)).obj
      (Limits.sigmaConst.obj (ModuleCat.of ℤ (ULift.{0, 0} ℤ)))).obj
        (TopCat.toSSet.obj (TopCat.of M))
  have hs : (singularChainLinearEquivFinsupp ℤ M (n + 1)).symm (Finsupp.single s 1) =
      (ModuleCat.Hom.hom (Limits.Sigma.ι
        (fun _ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n + 1⦌) =>
          ModuleCat.of ℤ (ULift.{0, 0} ℤ)) s)) (ULift.up (1 : ℤ)) :=
    (LinearEquiv.symm_apply_eq _).2 (chain_ι (n + 1) s).symm
  refine (congrArg (fun z => singularChainLinearEquivFinsupp ℤ M n
    ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d (n + 1) n)) z)) hs).trans ?_
  let e : Y.obj (Opposite.op ⦋n + 1⦌) :=
    (ModuleCat.Hom.hom (Limits.Sigma.ι
      (fun _ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n + 1⦌) =>
        ModuleCat.of ℤ (ULift.{0, 0} ℤ)) s)) (ULift.up (1 : ℤ))
  let φ : (Y.obj (Opposite.op ⦋n + 1⦌) ⟶ Y.obj (Opposite.op ⦋n⦌)) →+
      ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n⦌) →₀ ℤ) :=
    AddMonoidHom.mk' (fun g => singularChainLinearEquivFinsupp ℤ M n ((ModuleCat.Hom.hom g) e))
      (fun g g' => (singularChainLinearEquivFinsupp ℤ M n).map_add
        ((ModuleCat.Hom.hom g) e) ((ModuleCat.Hom.hom g') e))
  exact (congrArg φ (AlternatingFaceMapComplex.obj_d_eq Y n)).trans
    (map_alternating φ (fun i => Y.δ i) (fun i => (TopCat.toSSet.obj (TopCat.of M)).δ i s)
      fun i => (congrArg
        (fun g : ModuleCat.of ℤ (ULift.{0, 0} ℤ) ⟶ Y.obj (Opposite.op ⦋n⦌) =>
          singularChainLinearEquivFinsupp ℤ M n ((ModuleCat.Hom.hom g) (ULift.up (1 : ℤ))))
        (ι_sigmaConst_map (ModuleCat.of ℤ (ULift.{0, 0} ℤ))
          ((TopCat.toSSet.obj (TopCat.of M)).δ i) s)).trans
        (chain_ι n ((TopCat.toSSet.obj (TopCat.of M)).δ i s)))

/-- The boundary of a multiple of a simplex. -/
private theorem d_single_smul (n : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋n + 1⦌)) (a : ℤ) :
    singularChainLinearEquivFinsupp ℤ M n
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d (n + 1) n))
        ((singularChainLinearEquivFinsupp ℤ M (n + 1)).symm (Finsupp.single s a))) =
      a • ∑ i : Fin (n + 2), Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ i s)
        ((-1 : ℤ) ^ (i : ℕ)) := by
  have hs : Finsupp.single s a = a • Finsupp.single s (1 : ℤ) := by simp
  rw [hs]
  exact (congrArg (singularChainLinearEquivFinsupp ℤ M n)
    ((congrArg (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d (n + 1) n))
      ((singularChainLinearEquivFinsupp ℤ M (n + 1)).symm.map_smul a (Finsupp.single s 1))).trans
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d (n + 1) n)).map_smul a
        ((singularChainLinearEquivFinsupp ℤ M (n + 1)).symm (Finsupp.single s 1))))).trans
    (((singularChainLinearEquivFinsupp ℤ M n).map_smul a
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d (n + 1) n))
        ((singularChainLinearEquivFinsupp ℤ M (n + 1)).symm (Finsupp.single s 1)))).trans
      (congrArg (a • ·) (d_single n s)))

/-- A sum over the faces of a simplex of dimension three. -/
private theorem sum_four {N : Type*} [AddCommMonoid N] (f : Fin (2 + 2) → N) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-- A sum over the faces of a simplex of dimension four. -/
private theorem sum_five {N : Type*} [AddCommMonoid N] (f : Fin (3 + 2) → N) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

/-- The cap product of a simplex. -/
private theorem capChain_single (α : singularCochain M ℤ 1)
    (s : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋3⦌)) (a : ℤ) :
    capChain 2 1 3 α (Finsupp.single s a) =
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 2 3).op s)
        (a * α ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 1 3).op s)) := by
  simp [capChain]

/-- The cap product with a cocycle commutes with the boundary. -/
private theorem d_cap (α : singularCochain M ℤ 1) (hα : singularCoboundary ℤ M ℤ 1 α = 0)
    (y : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋4⦌) →₀ ℤ) :
    singularChainLinearEquivFinsupp ℤ M 2
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 3 2))
        ((singularChainLinearEquivFinsupp ℤ M 3).symm
          (Finsupp.linearCombination ℤ (fun s => Finsupp.single
            ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 3 4).op s)
            (α ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 1 4).op s))) y))) =
      capChain 2 1 3 α (singularChainLinearEquivFinsupp ℤ M 3
        ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 4 3))
          ((singularChainLinearEquivFinsupp ℤ M 4).symm y))) := by
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | single s a =>
    let X := TopCat.toSSet.obj (TopCat.of M)
    have f0 : X.map (frontFace 2 3).op (X.δ 0 s) = X.δ 0 (X.map (frontFace 3 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have f1 : X.map (frontFace 2 3).op (X.δ 1 s) = X.δ 1 (X.map (frontFace 3 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have f2 : X.map (frontFace 2 3).op (X.δ 2 s) = X.δ 2 (X.map (frontFace 3 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have f3 : X.map (frontFace 2 3).op (X.δ 3 s) = X.δ 3 (X.map (frontFace 3 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have f4 : X.map (frontFace 2 3).op (X.δ 4 s) = X.δ 3 (X.map (frontFace 3 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b0 : X.map (backFace 1 3).op (X.δ 0 s) = X.δ 0 (X.map (backFace 2 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b1 : X.map (backFace 1 3).op (X.δ 1 s) = X.δ 0 (X.map (backFace 2 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b2 : X.map (backFace 1 3).op (X.δ 2 s) = X.δ 0 (X.map (backFace 2 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b3 : X.map (backFace 1 3).op (X.δ 3 s) = X.δ 1 (X.map (backFace 2 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b4 : X.map (backFace 1 3).op (X.δ 4 s) = X.δ 2 (X.map (backFace 2 4).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b5 : X.map (backFace 1 4).op s = X.δ 0 (X.map (backFace 2 4).op s) := by
      rw [← b0]
      have h : backFace 1 4 = backFace 1 3 ≫ SimplexCategory.δ 0 := by
        ext i; fin_cases i <;> rfl
      rw [h, op_comp, Functor.map_comp]
      rfl
    have h0 : α (X.δ 0 (X.map (backFace 2 4).op s)) =
        α (X.δ 1 (X.map (backFace 2 4).op s)) - α (X.δ 2 (X.map (backFace 2 4).op s)) := by
      have h := congrFun hα (X.map (backFace 2 4).op s)
      simp [singularCoboundary, Fin.sum_univ_three] at h
      linarith
    rw [Finsupp.linearCombination_single, Finsupp.smul_single, d_single_smul 2,
      d_single_smul 3, map_smul, map_sum]
    simp only [capChain_single, sum_four, sum_five]
    change (a • α (X.map (backFace 1 4).op s)) • _ = _
    rw [f0, f1, f2, f3, f4, b0, b1, b2, b3, b4, b5, h0]
    generalize X.δ 0 (X.map (frontFace 3 4).op s) = u0
    generalize X.δ 1 (X.map (frontFace 3 4).op s) = u1
    generalize X.δ 2 (X.map (frontFace 3 4).op s) = u2
    generalize X.δ 3 (X.map (frontFace 3 4).op s) = u3
    classical
    ext t
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      show ((0 : Fin (2 + 2)) : ℕ) = 0 from rfl, show ((1 : Fin (2 + 2)) : ℕ) = 1 from rfl,
      show ((2 : Fin (2 + 2)) : ℕ) = 2 from rfl, show ((3 : Fin (2 + 2)) : ℕ) = 3 from rfl,
      show ((0 : Fin (3 + 2)) : ℕ) = 0 from rfl, show ((1 : Fin (3 + 2)) : ℕ) = 1 from rfl,
      show ((2 : Fin (3 + 2)) : ℕ) = 2 from rfl, show ((3 : Fin (3 + 2)) : ℕ) = 3 from rfl,
      show ((4 : Fin (3 + 2)) : ℕ) = 4 from rfl]
    split_ifs <;> ring

/-- The cap products with cohomologous cochains differ by a boundary on cycles. -/
private theorem d_cap_zero (α α' : singularCochain M ℤ 1) (β : singularCochain M ℤ 0)
    (hβ : singularCoboundary ℤ M ℤ 0 β = α - α')
    (y : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋3⦌) →₀ ℤ) :
    singularChainLinearEquivFinsupp ℤ M 2
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 3 2))
        ((singularChainLinearEquivFinsupp ℤ M 3).symm
          (Finsupp.linearCombination ℤ (fun s => Finsupp.single s
            (β ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 0 3).op s))) y))) =
      Finsupp.linearCombination ℤ (fun s => Finsupp.single s
          (β ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 0 2).op s)))
        (singularChainLinearEquivFinsupp ℤ M 2
          ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 3 2))
            ((singularChainLinearEquivFinsupp ℤ M 3).symm y))) +
        (-capChain 2 1 3 α y + capChain 2 1 3 α' y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero, neg_zero, add_zero]
  | add y z hy hz =>
    simp only [map_add, hy, hz]
    abel
  | single s a =>
    let X := TopCat.toSSet.obj (TopCat.of M)
    have f3 : X.map (frontFace 2 3).op s = X.δ 3 s := by
      have h : frontFace 2 3 = SimplexCategory.δ 3 := by
        ext i; fin_cases i <;> rfl
      rw [h]
      rfl
    have b0 : X.map (backFace 0 2).op (X.δ 0 s) = X.δ 0 (X.map (backFace 1 3).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b1 : X.map (backFace 0 2).op (X.δ 1 s) = X.δ 0 (X.map (backFace 1 3).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b2 : X.map (backFace 0 2).op (X.δ 2 s) = X.δ 0 (X.map (backFace 1 3).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b3 : X.map (backFace 0 2).op (X.δ 3 s) = X.δ 1 (X.map (backFace 1 3).op s) :=
      map_map_eq X (by ext i; fin_cases i <;> rfl) s
    have b5 : X.map (backFace 0 3).op s = X.δ 0 (X.map (backFace 1 3).op s) := by
      rw [← b0]
      have h : backFace 0 3 = backFace 0 2 ≫ SimplexCategory.δ 0 := by
        ext i; fin_cases i <;> rfl
      rw [h, op_comp, Functor.map_comp]
      rfl
    have h0 : α (X.map (backFace 1 3).op s) = α' (X.map (backFace 1 3).op s) +
        β (X.δ 0 (X.map (backFace 1 3).op s)) - β (X.δ 1 (X.map (backFace 1 3).op s)) := by
      have h := congrFun hβ (X.map (backFace 1 3).op s)
      simp [singularCoboundary, Fin.sum_univ_two] at h
      linarith
    rw [Finsupp.linearCombination_single, Finsupp.smul_single, d_single_smul 2,
      d_single_smul 2, map_smul, map_sum, capChain_single, capChain_single]
    simp only [Finsupp.linearCombination_single, sum_four]
    change (a • β (X.map (backFace 0 3).op s)) • _ = _
    rw [f3, b0, b1, b2, b3, b5, h0]
    generalize X.δ 3 s = u3
    classical
    ext t
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul,
      show ((0 : Fin (2 + 2)) : ℕ) = 0 from rfl, show ((1 : Fin (2 + 2)) : ℕ) = 1 from rfl,
      show ((2 : Fin (2 + 2)) : ℕ) = 2 from rfl, show ((3 : Fin (2 + 2)) : ℕ) = 3 from rfl]
    split_ifs <;> ring

/-- Two classes have only one cap product. -/
private theorem eq_of_isCapProduct {u : singularCohomologyB ℤ M ℤ 1}
    {y y' : (singularHomologyB ℤ 2).obj (TopCat.of M)}
    (h : IsCapProduct (p := 2) (q := 1) u w y) (h' : IsCapProduct (p := 2) (q := 1) u w y') :
    y = y' := by
  obtain ⟨α, c, hα, hc, rfl⟩ := h
  obtain ⟨α', c', hα', hc', rfl⟩ := h'
  have hb : ∃ b, (ModuleCat.Hom.hom
      ((singularChainComplexB ℤ M).toCycles (2 + 1 + 1) (2 + 1))) b = c - c' := by
    have he := (ShortComplex.mk _ _ ((singularChainComplexB ℤ M).toCycles_comp_homologyπ
      (2 + 1 + 1) (2 + 1))).exact_of_g_is_cokernel
        ((singularChainComplexB ℤ M).homologyIsCokernel (2 + 1 + 1) (2 + 1) (by simp))
    exact (ShortComplex.moduleCat_exact_iff _).1 he (c - c')
      ((map_sub (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).homologyπ (2 + 1))) c c').trans
        (sub_eq_zero.2 (hc.trans hc'.symm)))
  obtain ⟨b, hb⟩ := hb
  have hβ := (Submodule.Quotient.eq _).1 (hα.trans hα'.symm)
  have hα₀ := α.2
  unfold singularCocyclesB at hα₀
  obtain ⟨β, hβ⟩ := hβ
  have hd : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 3 2))
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 3)) c') = 0 :=
    congrArg (fun f => (ModuleCat.Hom.hom f) c') ((singularChainComplexB ℤ M).iCycles_d (2 + 1) 2)
  have hi : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 4 3)) b =
      (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 3)) c -
        (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 3)) c' :=
    (congrArg (fun f => (ModuleCat.Hom.hom f) b)
      ((singularChainComplexB ℤ M).toCycles_i 4 3)).symm.trans
      ((congrArg (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 3)) hb).trans
        (map_sub (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 3)) c c'))
  have h1 := d_cap α.1 (LinearMap.mem_ker.1 hα₀) (singularChainLinearEquivFinsupp ℤ M 4 b)
  rw [LinearEquiv.symm_apply_apply, hi, map_sub, map_sub] at h1
  have h2 := d_cap_zero α.1 α'.1 β hβ (singularChainLinearEquivFinsupp ℤ M 3
    ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 3)) c'))
  rw [LinearEquiv.symm_apply_apply, hd, map_zero, map_zero, zero_add] at h2
  have key : ∀ e f g : singularChain M 2, (e - f) - (-f + g) = e - g := fun e f g => by abel
  refine cycleClass_eq_of_d ((singularChainLinearEquivFinsupp ℤ M 3).symm
    (Finsupp.linearCombination ℤ (fun s => Finsupp.single
        ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 3 (3 + 1)).op s)
        (α.1 ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 1 (3 + 1)).op s)))
      (singularChainLinearEquivFinsupp ℤ M (3 + 1) b) -
    Finsupp.linearCombination ℤ (fun s => Finsupp.single s
        (β ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 0 3).op s)))
      (singularChainLinearEquivFinsupp ℤ M 3
        ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 3)) c')))) ?_
  apply (singularChainLinearEquivFinsupp ℤ M 2).injective
  simp only [map_sub, LinearEquiv.apply_symm_apply]
  exact (congrArg₂ (· - ·) h1 h2).trans (key _ _ _)

/-- Elements of the lower central series are central modulo the next term. -/
private theorem mk_mul_comm {f : F} (g : F) (hf : f ∈ (⊤ : Subgroup F).lowerCentralSeries k) :
    (QuotientGroup.mk (f * g) : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (g * f) := by
  refine QuotientGroup.eq.2 ?_
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top g⁻¹) (Subgroup.inv_mem _ hf)
  rw [Subgroup.commutator_comm] at h
  have e : (f * g)⁻¹ * (g * f) = g⁻¹ * f⁻¹ * (g⁻¹)⁻¹ * (f⁻¹)⁻¹ := by simp [mul_assoc]
  rw [e]
  exact h

/-- The pieces of the lower central series are commutative. -/
private theorem piece_add_comm (a b : Additive (Group.lowerCentralPiece F k)) :
    a + b = b + a := by
  obtain ⟨f, hf, e⟩ : ∃ f ∈ (⊤ : Subgroup F).lowerCentralSeries k,
      (QuotientGroup.mk f : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) = a.toMul.1 := by
    first
    | exact a.toMul.2
    | exact Subgroup.mem_map.1 a.toMul.2
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective b.toMul.1
  apply Additive.toMul.injective
  apply Subtype.ext
  change a.toMul.1 * b.toMul.1 = b.toMul.1 * a.toMul.1
  rw [← e, ← hg]
  exact mk_mul_comm g hf

/-- Conjugate elements have the same defect. -/
private theorem mk_conj (t : F) {a b c : F}
    (h : a * b * c⁻¹ ∈ (⊤ : Subgroup F).lowerCentralSeries k) :
    (QuotientGroup.mk (a * b * c⁻¹) : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (t * a * t⁻¹ * (t * b * t⁻¹) * (t * c * t⁻¹)⁻¹) := by
  have e : t * a * t⁻¹ * (t * b * t⁻¹) * (t * c * t⁻¹)⁻¹ = t * (a * b * c⁻¹) * t⁻¹ := by
    simp [mul_assoc]
  have e₁ := congrArg
    (QuotientGroup.mk : F → F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1))
    (mul_inv_cancel_right (a * b * c⁻¹) t)
  have e₂ := congrArg (· * (QuotientGroup.mk t⁻¹ :
    F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1))) (mk_mul_comm t h)
  rw [e]
  exact e₁.symm.trans e₂

/-- The defects of a section are a cocycle. -/
private theorem defect_cocycle {s : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F}
    (hs : ∀ g, QuotientGroup.mk (s g) = g)
    {K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    (g h j : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) :
    K (Finsupp.single (h, j) 1) + K (Finsupp.single (g, h * j) 1) =
      K (Finsupp.single (g, h) 1) + K (Finsupp.single (g * h, j) 1) := by
  have hf : s h * s j * (s (h * j))⁻¹ ∈ (⊤ : Subgroup F).lowerCentralSeries k := by
    refine (QuotientGroup.eq_one_iff _).1 ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs, hs,
      mul_inv_cancel]
  have e := congrArg (· * (QuotientGroup.mk (s (h * j) * (s (g * (h * j)))⁻¹) :
    F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1))) (mk_mul_comm (s g) hf)
  have e₁ : s h * s j * (s (h * j))⁻¹ * (s g * s (h * j) * (s (g * (h * j)))⁻¹) =
      s h * s j * (s (h * j))⁻¹ * s g * (s (h * j) * (s (g * (h * j)))⁻¹) := by
    simp only [mul_assoc]
  have e₂ : s g * (s h * s j * (s (h * j))⁻¹) * (s (h * j) * (s (g * (h * j)))⁻¹) =
      s g * s h * (s (g * h))⁻¹ * (s (g * h) * s j * (s (g * (h * j)))⁻¹) := by
    simp [mul_assoc]
  have e₁' := congrArg
    (QuotientGroup.mk : F → F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) e₁
  have e₂' := congrArg
    (QuotientGroup.mk : F → F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) e₂
  apply Additive.toMul.injective
  apply Subtype.ext
  change (K (Finsupp.single (h, j) 1)).toMul.1 * (K (Finsupp.single (g, h * j) 1)).toMul.1 =
    (K (Finsupp.single (g, h) 1)).toMul.1 * (K (Finsupp.single (g * h, j) 1)).toMul.1
  rw [hK, hK, hK, hK, mul_assoc g h j]
  exact e₁'.trans (e.trans e₂')

/-- An additive map that satisfies the relation of a cocycle is zero on its multiples. -/
private theorem map_single_cocycle {X A : Type*} [AddCommGroup A] (K : (X →₀ ℤ) →+ A)
    {a b c d : X} (h : K (Finsupp.single a 1) + K (Finsupp.single c 1) =
      K (Finsupp.single d 1) + K (Finsupp.single b 1)) (n : ℤ) :
    K (Finsupp.single a n - Finsupp.single b n + Finsupp.single c n - Finsupp.single d n) = 0 := by
  have hz : ∀ q, K (Finsupp.single q n) = n • K (Finsupp.single q 1) := by
    intro q
    rw [← map_zsmul]
    simp
  have key : ∀ P Q R S : A, P + R = S + Q → P - Q + R - S = 0 := fun P Q R S e =>
    (by abel : P - Q + R - S = P + R - (S + Q)).trans (sub_eq_zero.2 e)
  rw [map_sub, map_add, map_sub, hz a, hz b, hz c, hz d]
  exact key _ _ _ _ (by rw [← zsmul_add, ← zsmul_add, h])

/-- The defects of a section have the same sum on homologous cycles. -/
private theorem defect_eq {s : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F}
    (hs : ∀ g, QuotientGroup.mk (s g) = g)
    {K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    (c c' : groupHomology.cycles₂
      (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ))
    (h : groupHomology.H2π _ c = groupHomology.H2π _ c') : K c.1 = K c'.1 := by
  obtain ⟨b, hb⟩ := (groupHomology.H2π_eq_iff c c').1 h
  have h0 : K ((groupHomology.d₃₂
      (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)).hom b) = 0 := by
    clear hb
    induction b using Finsupp.induction_linear with
    | zero => exact (congrArg K (map_zero _)).trans (map_zero K)
    | add y z hy hz =>
      exact (congrArg K (map_add _ y z)).trans ((map_add K _ _).trans (by rw [hy, hz, add_zero]))
    | single q a =>
      obtain ⟨g, h, j⟩ := q
      letI : AddCommGroup (Additive (Group.lowerCentralPiece F k)) :=
        { (inferInstance : AddGroup (Additive (Group.lowerCentralPiece F k))) with
          add_comm := piece_add_comm }
      have hm := map_single_cocycle K (defect_cocycle hs hK g h j) a
      exact (congrArg K (groupHomology.d₃₂_single (g, h, j) a)).trans hm
  exact sub_eq_zero.1 ((map_sub K c.1 c'.1).symm.trans ((congrArg K hb.symm).trans h0))

/-- The map on the second homology with trivial coefficients. -/
private noncomputable abbrev homologyMap {G H : Type} [Group G] [Group H] (f : G →* H) :
    groupHomology.H2 (Rep.trivial ℤ G ℤ) ⟶ groupHomology.H2 (Rep.trivial ℤ H ℤ) :=
  groupHomology.map f (groupHomology.trivialResHom f) 2

/-- The map on homology takes the class of a cycle to the class of its image. -/
private theorem homologyMap_H2π {G H : Type} [Group G] [Group H] (f : G →* H)
    (c : groupHomology.cycles₂ (Rep.trivial ℤ G ℤ)) :
    ∃ c' : groupHomology.cycles₂ (Rep.trivial ℤ H ℤ),
      homologyMap f (groupHomology.H2π _ c) = groupHomology.H2π _ c' ∧
      @Eq (H × H →₀ ℤ) c'.1 (Finsupp.mapDomain (M := ℤ) (Prod.map f f) c.1) := by
  refine ⟨groupHomology.mapCycles₂ f (groupHomology.trivialResHom f) c, ?_, ?_⟩
  · first
    | exact congrArg (fun m => (ModuleCat.Hom.hom m) c)
        (groupHomology.H2π_comp_map f (groupHomology.trivialResHom f))
    | exact congrArg (fun m => (ModuleCat.Hom.hom m) c) groupHomology.H2π_comp_map
    | simp
  · first
    | exact (groupHomology.coe_mapCycles₂ _ _ c).trans (Finsupp.ext fun _ => rfl)
    | exact (groupHomology.coe_mapCycles₂ c).trans (Finsupp.ext fun _ => rfl)
    | exact Finsupp.ext fun _ => rfl
    | (simp [groupHomology.chainsMap₂]; rfl)

/-- The maps on homology respect composites. -/
private theorem homologyMap_comp {G H J : Type} [Group G] [Group H] [Group J] (f : G →* H)
    (f' : H →* J) (f'' : G →* J) (hf : ∀ a, f' (f a) = f'' a)
    (c : groupHomology.cycles₂ (Rep.trivial ℤ G ℤ)) :
    homologyMap f' (homologyMap f (groupHomology.H2π _ c)) =
      homologyMap f'' (groupHomology.H2π _ c) := by
  obtain ⟨c₁, h₁, e₁⟩ := homologyMap_H2π f c
  obtain ⟨c₂, h₂, e₂⟩ := homologyMap_H2π f' c₁
  obtain ⟨c₃, h₃, e₃⟩ := homologyMap_H2π f'' c
  have hc : ∀ y : G × G →₀ ℤ, Finsupp.mapDomain (Prod.map f' f')
      (Finsupp.mapDomain (Prod.map f f) y) = Finsupp.mapDomain (Prod.map f'' f'') y := by
    intro y
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (fun m => Finsupp.mapDomain m y)
      (funext fun q => Prod.ext (hf q.1) (hf q.2))
  have e : c₂ = c₃ := Subtype.ext (e₂.trans
    ((congrArg (Finsupp.mapDomain (M := ℤ) (Prod.map f' f')) e₁).trans ((hc c.1).trans e₃.symm)))
  rw [h₁, h₂, h₃, e]

/-- A bijective homomorphism is injective on homology. -/
private theorem H2π_eq_of_homologyMap_eq {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Bijective f) (c c' : groupHomology.cycles₂ (Rep.trivial ℤ G ℤ))
    (h : homologyMap f (groupHomology.H2π _ c) = homologyMap f (groupHomology.H2π _ c')) :
    groupHomology.H2π _ c = groupHomology.H2π _ c' := by
  obtain ⟨φ, hφ⟩ : ∃ φ : H →* G, ∀ g, φ (f g) = g :=
    ⟨(MulEquiv.ofBijective f hf).symm.toMonoidHom,
      fun g => (MulEquiv.ofBijective f hf).symm_apply_apply g⟩
  have hi : ∀ c : groupHomology.cycles₂ (Rep.trivial ℤ G ℤ),
      homologyMap (MonoidHom.id G) (groupHomology.H2π _ c) = groupHomology.H2π _ c := by
    intro c
    obtain ⟨c₁, h₁, e₁⟩ := homologyMap_H2π (MonoidHom.id G) c
    have e : c₁ = c := Subtype.ext (e₁.trans (Finsupp.mapDomain_id (M := ℤ)))
    rw [h₁, e]
  exact (hi c).symm.trans ((homologyMap_comp f φ (MonoidHom.id G) hφ c).symm.trans
    ((congrArg (fun t => homologyMap φ t) h).trans
      ((homologyMap_comp f φ (MonoidHom.id G) hφ c').trans (hi c'))))

/-- The class that labels of the edges give to a singular cycle, by a cycle of the group. -/
private theorem singularClass_eq_H2π {G : Type} [Group G]
    (L : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → G) (hL) (z) :
    ∃ d : groupHomology.cycles₂ (Rep.trivial ℤ G ℤ),
      groupHomology.singularClass L hL z = groupHomology.H2π _ d ∧
      @Eq (G × G →₀ ℤ) d.1 (Finsupp.mapDomain (M := ℤ)
        (fun σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌) =>
          (L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ),
            L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ))) z.1) := by
  unfold groupHomology.singularClass
  refine ⟨_, rfl, ?_⟩
  first
  | rfl
  | simp [Finsupp.mapDomain]

/-- A loop with paths to its ends is a conjugate of the loop. -/
private theorem conj_eq (γ : (a : M) → Path x a) (δ : Path x x) {a b : M} (q : Path a b)
    (hq : ∀ t, q t = δ t) :
    FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((γ a).trans (q.trans (γ b).symm))) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x)))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x)) ∧
    FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((γ a).trans q).trans (γ b).symm)) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x)))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x)) := by
  have ha : a = x := q.source.symm.trans ((hq 0).trans δ.source)
  have hb : b = x := q.target.symm.trans ((hq 1).trans δ.target)
  subst ha
  subst hb
  have h : q = δ := Path.ext (funext hq)
  subst h
  constructor
  · rfl
  · rw [mul_assoc]
    rfl

/-- The label of a loop is a conjugate of its class. -/
private theorem edgeLabel_loop (γ : (a : M) → Path x a) (δ : Path x x) :
    FundamentalGroup.edgeLabel γ (Hurewicz.pathSimplex δ) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x)))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x)) := by
  unfold FundamentalGroup.edgeLabel
  first
  | refine (conj_eq γ δ _ fun t => ?_).1
  | refine (conj_eq γ δ _ fun t => ?_).2
  first
  | rfl
  | (simp; done)
  | simp [Hurewicz.pathSimplex]

/-- Elements over the classes of loops that are multiplicative on triangles are a lifting. -/
private theorem isLifting_of_mul
    {ℓ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → F}
    (h₁ : ∀ δ : Path x x, (QuotientGroup.mk (p (ℓ (Hurewicz.pathSimplex δ))) :
      FundamentalGroup M x ⧸ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
        QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))
    (h₂ : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
      (QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ)) :
        F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ))) : IsLifting p k ℓ := by
  have h₃ : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
      ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) * ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
        (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹ ∈
          (⊤ : Subgroup F).lowerCentralSeries k := by
    intro σ
    refine (QuotientGroup.eq_one_iff _).1 ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← h₂ σ, mul_inv_cancel]
  have h₄ : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
      (QuotientGroup.mk (p (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))) :
        FundamentalGroup M x ⧸ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
          QuotientGroup.mk (p (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ))) :=
    fun σ => congrArg (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)) (h₂ σ)
  have h₅ : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
      (QuotientGroup.mk (p (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))) :
        FundamentalGroup M x ⧸ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
          QuotientGroup.mk (p (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ)) *
            p (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ))) := by
    intro σ
    rw [h₄ σ, map_mul]
  unfold IsLifting
  refine ⟨h₁, ?_⟩
  first
  | exact h₃
  | exact fun σ => (h₂ σ).symm
  | exact h₄
  | exact fun σ => (h₄ σ).symm
  | exact h₅
  | exact fun σ => (h₅ σ).symm
  | exact h₂

/-- Elements over the labels of the edges are a lifting after a conjugation. -/
private theorem isLifting_of_edgeLabel
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (γ : (a : M) → Path x a) :
    ∃ t : F, ∀ ℓ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → F,
      (∀ e, (QuotientGroup.mk (p (ℓ e)) : FundamentalGroup M x ⧸
        (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
          QuotientGroup.mk (FundamentalGroup.edgeLabel γ e)) →
      (∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
        FundamentalGroup.edgeLabel γ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) =
          FundamentalGroup.edgeLabel γ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            FundamentalGroup.edgeLabel γ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)) →
      IsLifting p k (fun e => t * ℓ e * t⁻¹) := by
  obtain ⟨q, hq⟩ := hp.2 (QuotientGroup.mk
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x))))
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  have ht : (QuotientGroup.mk (p t) : FundamentalGroup M x ⧸
      (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
        QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ x))) := hq
  refine ⟨t, fun ℓ h hL => ?_⟩
  have h₁ : ∀ δ : Path x x, (QuotientGroup.mk (p (t * ℓ (Hurewicz.pathSimplex δ) * t⁻¹)) :
      FundamentalGroup M x ⧸ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
        QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
    intro δ
    rw [map_mul, map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, ht, h, edgeLabel_loop, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
    simp [mul_assoc]
  have h₂ : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
      (QuotientGroup.mk (t * ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) * t⁻¹) :
        F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) =
          QuotientGroup.mk (t * ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) * t⁻¹ *
            (t * ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) * t⁻¹)) := by
    intro σ
    have e : (QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ)) :
        F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)) := by
      refine hp.1 ?_
      change (QuotientGroup.mk (p (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))) :
        FundamentalGroup M x ⧸ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
          QuotientGroup.mk (p (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)))
      rw [map_mul, QuotientGroup.mk_mul, h, h, h, hL σ, QuotientGroup.mk_mul]
    have e₁ := congrArg (fun z => (QuotientGroup.mk t :
      F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) * z * QuotientGroup.mk t⁻¹) e
    have e₂ : t * (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)) * t⁻¹ =
          t * ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) * t⁻¹ *
            (t * ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) * t⁻¹) := by
      simp [mul_assoc]
    have e₂' := congrArg
      (QuotientGroup.mk : F → F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) e₂
    exact e₁.trans e₂'
  exact isLifting_of_mul h₁ h₂

/-- The labels give a cycle of the quotient, on which the defects have the sum `θ`. -/
private theorem exists_label_cycle
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hθ : ∀ ℓ, IsLifting p k ℓ →
      ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 → θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    {s : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F}
    (hs : ∀ g, QuotientGroup.mk (s g) = g)
    {K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    (L : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → FundamentalGroup M x) (hL) (z)
    (hlift : ∃ t : F, ∀ ℓ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → F,
      (∀ e, (QuotientGroup.mk (p (ℓ e)) : FundamentalGroup M x ⧸
        (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
          QuotientGroup.mk (L e)) →
      (∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
        L ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) =
          L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)) →
      IsLifting p k (fun e => t * ℓ e * t⁻¹)) :
    ∃ d : groupHomology.cycles₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ),
      homologyMap (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))
          (groupHomology.H2π _ d) =
        homologyMap (QuotientGroup.mk'
          ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k))
          (groupHomology.singularClass L hL z) ∧
      K d.1 = θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm z.1)) := by
  have hL' : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
      L ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) =
        L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
          L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) := by
    first
    | exact fun σ => (hL σ).symm
    | exact fun σ => hL σ
  have hz : singularChainBoundary M 2 z.1 = 0 := by
    first
    | exact LinearMap.mem_ker.1 z.2
    | exact z.2
  obtain ⟨t, hlift⟩ := hlift
  obtain ⟨g, hg⟩ : ∃ g : FundamentalGroup M x →* F ⧸ (⊤ : Subgroup F).lowerCentralSeries k,
      ∀ a, QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k) (g a) =
        QuotientGroup.mk' ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) a :=
    ⟨(MulEquiv.ofBijective _ hp).symm.toMonoidHom.comp (QuotientGroup.mk' _),
      fun a => (MulEquiv.ofBijective _ hp).apply_symm_apply _⟩
  obtain ⟨d₀, h₀, e₀⟩ := singularClass_eq_H2π L hL z
  obtain ⟨d, h₁, e₁⟩ := homologyMap_H2π g d₀
  refine ⟨d, ?_, ?_⟩
  · rw [h₀, ← h₁]
    exact homologyMap_comp g _ _ hg d₀
  · have hl : ∀ e, (QuotientGroup.mk (p (s (g (L e)))) : FundamentalGroup M x ⧸
        (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) = QuotientGroup.mk (L e) :=
      fun e => (congrArg (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))
        (hs (g (L e)))).trans (hg (L e))
    have h := hθ (fun e => t * s (g (L e)) * t⁻¹) (hlift (fun e => s (g (L e))) hl hL')
      (K.comp (Finsupp.mapDomain.addMonoidHom
        (fun σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌) =>
          (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ)),
            g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)))))) (by
        intro σ
        have hm : g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ)) =
            g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ)) *
              g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)) := by
          rw [hL' σ, map_mul]
        have hf : s (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ))) *
            s (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ))) *
              (s (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))))⁻¹ ∈
                (⊤ : Subgroup F).lowerCentralSeries k := by
          refine (QuotientGroup.eq_one_iff _).1 ?_
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs, hs, hm,
            mul_inv_cancel]
        have e := hK (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ)))
          (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)))
        rw [← hm] at e
        have e' : Finsupp.mapDomain
            (fun τ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌) =>
              (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 τ)),
                g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 τ)))) (Finsupp.single σ (1 : ℤ)) =
            Finsupp.single (g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ)),
              g (L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ))) (1 : ℤ) :=
          Finsupp.mapDomain_single
        exact ((congrArg (fun t => (K t).toMul.1) e').trans e).trans (mk_conj t hf)) z.1 hz
    refine Eq.trans ?_ h.symm
    exact congrArg K (e₁.trans ((congrArg (Finsupp.mapDomain (M := ℤ) (Prod.map g g)) e₀).trans
      Finsupp.mapDomain_comp.symm))

/-- The defects have the sum `-θ` on a cycle whose class is minus that of the labels. -/
private theorem defect_eq_neg
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hθ : ∀ ℓ, IsLifting p k ℓ →
      ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 → θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    {s : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F}
    (hs : ∀ g, QuotientGroup.mk (s g) = g)
    {K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    (L : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → FundamentalGroup M x) (hL) (z)
    (c : groupHomology.cycles₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ))
    (h : -homologyMap (QuotientGroup.mk'
          ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k))
          (groupHomology.singularClass L hL z) =
      homologyMap (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))
        (groupHomology.H2π _ c))
    (hlift : ∃ t : F, ∀ ℓ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → F,
      (∀ e, (QuotientGroup.mk (p (ℓ e)) : FundamentalGroup M x ⧸
        (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
          QuotientGroup.mk (L e)) →
      (∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
        L ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) =
          L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)) →
      IsLifting p k (fun e => t * ℓ e * t⁻¹)) :
    K c.1 = -θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm z.1)) := by
  obtain ⟨d, hd, hKd⟩ := exists_label_cycle hp hθ hs hK L hL z hlift
  have hn := (congrArg (fun t => homologyMap
      (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)) t)
      (map_neg (ModuleCat.Hom.hom (groupHomology.H2π _)) d)).trans
    ((map_neg (ModuleCat.Hom.hom (homologyMap
      (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))) _).trans
      (congrArg Neg.neg hd))
  have hc := H2π_eq_of_homologyMap_eq _ hp c (-d) (h.symm.trans hn.symm)
  exact (defect_eq hs hK c (-d) hc).trans ((map_neg K d.1).trans (congrArg Neg.neg hKd))

/-- There is a cycle of the quotient whose class is minus that of the labels. -/
private theorem exists_neg_cycle
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hθ : ∀ ℓ, IsLifting p k ℓ →
      ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 → θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    (L : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → FundamentalGroup M x) (hL) (z)
    (hlift : ∃ t : F, ∀ ℓ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋1⦌) → F,
      (∀ e, (QuotientGroup.mk (p (ℓ e)) : FundamentalGroup M x ⧸
        (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
          QuotientGroup.mk (L e)) →
      (∀ σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌),
        L ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) =
          L ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            L ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ)) →
      IsLifting p k (fun e => t * ℓ e * t⁻¹)) :
    ∃ v : groupHomology.H2 (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ),
      -homologyMap (QuotientGroup.mk'
          ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k))
          (groupHomology.singularClass L hL z) =
        homologyMap (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)) v ∧
      ∃ (c : groupHomology.cycles₂
          (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ))
        (s : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F)
        (K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
          (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+
            Additive (Group.lowerCentralPiece F k)),
        groupHomology.H2π _ c = v ∧ (∀ g, QuotientGroup.mk (s g) = g) ∧
        (∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
          QuotientGroup.mk (s g * s h * (s (g * h))⁻¹)) ∧
        K c.1 = -θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
          ((singularChainLinearEquivFinsupp ℤ M 2).symm z.1)) := by
  have hsurj : ∀ g : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k,
      ∃ f : F, QuotientGroup.mk f = g := QuotientGroup.mk_surjective
  choose s hs using hsurj
  have hmem : ∀ g h, (QuotientGroup.mk (s g * s h * (s (g * h))⁻¹) :
      F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) ∈ Group.lowerCentralPiece F k := by
    intro g h
    have hf : s g * s h * (s (g * h))⁻¹ ∈ (⊤ : Subgroup F).lowerCentralSeries k := by
      refine (QuotientGroup.eq_one_iff _).1 ?_
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs, hs,
        mul_inv_cancel]
    first
    | exact ⟨_, hf, rfl⟩
    | exact Subgroup.mem_map_of_mem _ hf
  obtain ⟨K, hK⟩ : ∃ K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+
        Additive (Group.lowerCentralPiece F k),
      ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
        QuotientGroup.mk (s g * s h * (s (g * h))⁻¹) := by
    letI : AddCommGroup (Additive (Group.lowerCentralPiece F k)) :=
      { (inferInstance : AddGroup (Additive (Group.lowerCentralPiece F k))) with
        add_comm := piece_add_comm }
    let v : (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
        (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) → Additive (Group.lowerCentralPiece F k) :=
      fun q => Additive.ofMul (⟨_, hmem q.1 q.2⟩ : Group.lowerCentralPiece F k)
    have hv : ∀ q, Finsupp.linearCombination ℤ v (Finsupp.single q 1) = v q := fun q => by
      rw [Finsupp.linearCombination_single, one_smul]
    exact ⟨(Finsupp.linearCombination ℤ v).toAddMonoidHom,
      fun g h => congrArg (fun t : Additive (Group.lowerCentralPiece F k) => t.toMul.1)
        (hv (g, h))⟩
  obtain ⟨d, hd, hKd⟩ := exists_label_cycle hp hθ hs hK L hL z hlift
  have hn := (congrArg (fun t => homologyMap
      (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)) t)
      (map_neg (ModuleCat.Hom.hom (groupHomology.H2π _)) d)).trans
    ((map_neg (ModuleCat.Hom.hom (homologyMap
      (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))) _).trans
      (congrArg Neg.neg hd))
  exact ⟨groupHomology.H2π _ (-d), hn.symm, -d, s, K, rfl, hs, hK,
    (map_neg K d.1).trans (congrArg Neg.neg hKd)⟩

/-- The boundary of singular chains of degree two is that of the complex. -/
private theorem singularChainBoundary_two
    (c : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋2⦌) →₀ ℤ) :
    singularChainBoundary M 2 c = singularChainLinearEquivFinsupp ℤ M 1
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 2 1))
        ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | single s a =>
    refine Eq.trans ?_ (d_single_smul 1 s a).symm
    simp [singularChainBoundary, Finsupp.smul_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    classical
    ext t
    simp only [Finsupp.mul_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Every class of degree two is the class of a cycle. -/
private theorem exists_cycle_two (y : (singularHomologyB ℤ 2).obj (TopCat.of M)) :
    ∃ a : singularChain M 2, singularChainBoundary M 2 a = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm a) = y := by
  obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective
    ((singularChainComplexB ℤ M).homologyπ 2)).1 inferInstance y
  have h1 : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).d 2 1))
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 2)) t) = 0 :=
    congrArg (fun f => (ModuleCat.Hom.hom f) t) ((singularChainComplexB ℤ M).iCycles_d 2 1)
  have hg : (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).g)
      ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 2)) t) = 0 :=
    congrArg (fun f => (ModuleCat.Hom.hom f) t)
      ((singularChainComplexB ℤ M).iCycles_d 2 ((ComplexShape.down ℕ).next 2))
  have hi : ∀ t : LinearMap.ker (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).g),
      (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 2))
        ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).sc 2).moduleCatCyclesIso.inv) t) = t.1 :=
    fun t => congrArg (fun f => (ModuleCat.Hom.hom f) t)
      ((singularChainComplexB ℤ M).sc 2).moduleCatCyclesIso_inv_iCycles
  have hinj := (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ M).iCycles 2)).1
    inferInstance
  refine ⟨singularChainLinearEquivFinsupp ℤ M 2
    ((ModuleCat.Hom.hom ((singularChainComplexB ℤ M).iCycles 2)) t), ?_, ?_⟩
  · refine (singularChainBoundary_two _).trans ?_
    rw [LinearEquiv.symm_apply_apply, h1, map_zero]
  · rw [LinearEquiv.symm_apply_apply]
    unfold cycleClass
    rw [dif_pos hg]
    exact (congrArg (ModuleCat.Hom.hom ((singularChainComplexB ℤ M).homologyπ 2))
      (hinj (hi ⟨_, hg⟩))).trans ht

/-- A pair whose first element is known. -/
private theorem exists_exists_of {α β : Type*} {A : α → Prop} {B : α → β → Prop} (v : α)
    (hA : A v) (h : ∃ v', B v v') : ∃ v v', A v ∧ B v v' :=
  h.elim fun v' h' => ⟨v, v', hA, h'⟩

/-- The invariant is minus the homomorphism given by the defects of labels, after the cap
product. -/
theorem IsMasseyInvariant.apply_eq_neg (h : IsMasseyInvariant p k w μ)
    (hθ : ∀ ℓ, IsLifting p k ℓ →
      ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 → θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    {u : singularCohomologyB ℤ M ℤ 1} {y : (singularHomologyB ℤ 2).obj (TopCat.of M)}
    (hy : IsCapProduct (p := 2) (q := 1) u w y) : μ u = -θ y := by
  have hp := h.bijective
  cases h
  rename_i hμ
  obtain ⟨y', hy', hI⟩ := hμ u
  have hyy : y' = y := eq_of_isCapProduct hy' hy
  subst hyy
  unfold IsLowerCentralImage at hI
  obtain ⟨v, v', hv, hv', c, s, K, hc, hs, hK, hKc⟩ := hI
  refine hKc.symm.trans ?_
  unfold IsHopfImage at hv
  obtain ⟨a, b, ha, hb⟩ := hv
  subst_vars
  have hn := (map_neg (ModuleCat.Hom.hom (homologyMap (QuotientGroup.mk'
    ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k)))) _).symm.trans hv'
  refine defect_eq_neg hp hθ hs hK _ _ _ c hn ?_
  exact isLifting_of_edgeLabel hp _

/-- **The invariant by labels**: this homomorphism gives the invariant. -/
theorem isMasseyInvariant_iff_of_hom [PathConnectedSpace M] (b : FreeGroupBasis (Fin r) F)
    (hM : IsClosedManifold 3 M) (hw : ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o w)
    (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hθ : ∀ ℓ, IsLifting p k ℓ →
      ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 → θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c) :
    IsMasseyInvariant p k w μ ↔
      ∀ u y, IsCapProduct (p := 2) (q := 1) u w y → μ u = -θ y := by
  constructor
  · exact fun h u y hy => h.apply_eq_neg hθ hy
  · intro h
    refine ⟨hM, inferInstance, hw, b.isFreeGroup, hk, hp, fun u => ?_⟩
    have hcap : ∃ y, IsCapProduct (p := 2) (q := 1) u w y := by
      obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
        ((singularChainComplexB ℤ M).homologyπ (2 + 1))).1 inferInstance w
      exact ⟨_, α, c, hα, hc, rfl⟩
    obtain ⟨y, hy⟩ := hcap
    refine ⟨y, hy, ?_⟩
    rw [h u y hy]
    obtain ⟨a, ha, rfl⟩ := exists_cycle_two y
    unfold IsLowerCentralImage IsHopfImage
    refine exists_exists_of _
      ⟨⟨a, LinearMap.mem_ker.2 ha⟩, fun t => PathConnectedSpace.somePath x t, rfl, rfl⟩ ?_
    refine (exists_neg_cycle hp hθ
      (FundamentalGroup.edgeLabel fun t => PathConnectedSpace.somePath x t) _
      ⟨a, LinearMap.mem_ker.2 ha⟩ ?_).imp fun _ h => ⟨(map_neg (ModuleCat.Hom.hom
        (homologyMap (QuotientGroup.mk'
          ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k)))) _).trans h.1, h.2⟩
    exact isLifting_of_edgeLabel hp _

/-- **The invariant by cup products**: a homomorphism whose values are given by the products
`u ∪ ⟨u_I⟩` is the invariant. -/
theorem isMasseyInvariant_of_sum [PathConnectedSpace M] (b : FreeGroupBasis (Fin r) F)
    (hM : IsClosedManifold 3 M) (hw : ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o w)
    (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {v : Fin r → singularCohomologyB ℤ M ℤ 1}
    (hv : ∀ i j, singularCohomologyB.kronecker ℤ M ℤ 1 (v i) (hurewicz x (.ofMul (p (b j)))) =
      if i = j then 1 else 0)
    {m : (Fin (k + 1) → Fin r) → singularCohomologyB ℤ M ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun s => v (I s)) (m I))
    (hμ : ∀ u f, (μ u).toMul.1 = QuotientGroup.mk f →
      GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin r)) (k + 1)
          (FreeGroup.magnusHom r (b.repr f)) =
        ∑ I, singularCohomologyB.kronecker ℤ M ℤ 3
          (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) u (m I)) w •
            (List.ofFn fun s => FreeAlgebra.ι ℤ (I s)).prod) :
    IsMasseyInvariant p k w μ := by
  obtain ⟨θ, hθ⟩ := exists_classHom hp
  refine (isMasseyInvariant_iff_of_hom b hM hw hk hp hθ).2 fun u y hy => ?_
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (μ u).toMul.1
  refine (component_eq_sum_iff b hk hp hθ hv hm hf.symm).1 ((hμ u f hf.symm).trans ?_)
  exact Finset.sum_congr rfl fun I _ => congrArg (· • _)
    ((kronecker_cupProduct_comm u (m I) w).symm.trans
      (kronecker_cupProduct_eq_of_isCapProduct (m I) hy))

end FurtherTheorems.TreeLevel
