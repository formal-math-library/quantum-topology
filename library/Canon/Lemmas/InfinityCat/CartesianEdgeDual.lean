import Canon.Lemmas.InfinityCat.CartesianOpposite
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction

/-!
# Cartesian edges are the edges with coCartesian opposites

A horn of first index in the opposite is the opposite of a horn of last index, so the opposite
of a Cartesian edge is coCartesian.  With the converse this turns statements about coCartesian
edges into statements about Cartesian edges.

## Main results

* `InfinityCat.isCartesianEdge_iff_isCoCartesianEdge_op`.
* `InfinityCat.IsCartesianEdge.long_of_triangle`, `InfinityCat.IsCartesianEdge.first_of_triangle`:
  composites and cancellation.
* `InfinityCat.isCartesianEdge_of_isInvertibleEdge`,
  `InfinityCat.IsCartesianEdge.isInvertibleEdge_of_degenerate`: invertible edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- An edge is Cartesian exactly when its opposite is coCartesian. -/
theorem isCartesianEdge_iff_isCoCartesianEdge_op (e : X _⦋1⦌) :
    SSet.IsCartesianEdge q e ↔
      IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm e) := by
  refine ⟨fun he n σ₀ τ₀ w hd => ?_, isCartesianEdge_of_isCoCartesianEdge_op⟩
  have h : (0 : Fin (n + 3)).rev = Fin.last (n + 2) := Fin.rev_zero _
  let adj := opEquivalence.{u}.toAdjunction
  let φ := SSet.JoyalHorn.opHornArrowIso.{u} (0 : Fin (n + 3))
  suffices H : ∀ (i : Fin (n + 3)) (hi : i = Fin.last (n + 2))
      (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ X) (v : Δ[n + 2] ⟶ S) (z : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌),
      (z.1 0).val = n + 1 → (z.1 1).val = n + 2 → σ.app _ z = e →
        ∀ sq : CommSq σ Λ[n + 2, i].ι q v, sq.HasLift by
    have sq₀ : CommSq σ₀ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι (opFunctor.map q) τ₀ :=
      ⟨w⟩
    have sq' : CommSq ((adj.homEquiv _ _).symm σ₀)
        (opFunctor.map (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) q
        ((adj.homEquiv _ _).symm τ₀) := sq₀.left_adjoint adj
    have hsq : CommSq (φ.inv.left ≫ (adj.homEquiv _ _).symm σ₀)
        (Λ[n + 2, (0 : Fin (n + 3)).rev] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι q
        (φ.inv.right ≫ (adj.homEquiv _ _).symm τ₀) := by
      exact ⟨(Category.assoc _ _ _).trans ((congrArg (φ.inv.left ≫ ·) sq'.w).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) φ.inv.w).trans
          (Category.assoc _ _ _))))⟩
    have hlift : hsq.HasLift := by
      refine H _ h _ _ (φ.hom.left.app _ (opObjEquiv.symm (hornInitialEdge n))) rfl rfl ?_ hsq
      refine (congrArg (((adj.homEquiv _ _).symm σ₀).app _) (congrArg (fun f :
        opFunctor.obj (Λ[n + 2, 0] : SSet.{u}) ⟶ opFunctor.obj (Λ[n + 2, 0] : SSet.{u}) =>
          f.app _ (opObjEquiv.symm (hornInitialEdge n))) (Arrow.hom_inv_id_left φ))).trans ?_
      exact congrArg opObjEquiv hd
    have hsq' : sq'.HasLift := by
      refine .mk' ⟨φ.hom.right ≫ hsq.lift, ?_, ?_⟩
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hsq.lift) φ.hom.w.symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (φ.hom.left ≫ ·) hsq.fac_left).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Arrow.hom_inv_id_left φ)).trans
              (Category.id_comp _))))))
      · exact (Category.assoc _ _ _).trans ((congrArg (φ.hom.right ≫ ·) hsq.fac_right).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Arrow.hom_inv_id_right φ)).trans
            (Category.id_comp _))))
    have : sq₀.HasLift := (sq₀.left_adjoint_hasLift_iff adj).1 hsq'
    exact ⟨sq₀.lift, sq₀.fac_left, sq₀.fac_right⟩
  intro i hi σ v z hz₀ hz₁ hz sq
  subst hi
  refine he n σ v (Eq.trans (congrArg (σ.app _) (Subtype.ext ?_)) hz) sq
  refine SSet.stdSimplex.ext _ _ fun (j : Fin 2) => Fin.ext ?_
  fin_cases j
  · exact hz₀.symm
  · exact hz₁.symm

/-- The opposite of the face of a triangle. -/
theorem δ_opObjEquiv_symm (t : X _⦋2⦌) (i : Fin 3) :
    X.op.δ i (opObjEquiv.symm t) = opObjEquiv.symm (X.δ i.rev t) := by
  rw [op_δ, Equiv.apply_symm_apply]

variable [Quasicategory S]

/-- A composite of Cartesian edges is Cartesian. -/
theorem IsCartesianEdge.long_of_triangle (hq : InnerFibration q) (t : X _⦋2⦌)
    (hg : SSet.IsCartesianEdge q (X.δ 0 t)) (hf : SSet.IsCartesianEdge q (X.δ 2 t)) :
    SSet.IsCartesianEdge q (X.δ 1 t) := by
  have := hq
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at hg hf ⊢
  have := IsCoCartesianEdge.long_of_triangle (SSet.JoyalHorn.innerFibration_op (F := q))
    (opObjEquiv.symm t) (by rw [δ_opObjEquiv_symm]; exact hg) (by rw [δ_opObjEquiv_symm]; exact hf)
  rwa [δ_opObjEquiv_symm] at this

/-- The first edge of a triangle is Cartesian when the other two are. -/
theorem IsCartesianEdge.first_of_triangle (hq : InnerFibration q) (t : X _⦋2⦌)
    (hg : SSet.IsCartesianEdge q (X.δ 0 t)) (hh : SSet.IsCartesianEdge q (X.δ 1 t)) :
    SSet.IsCartesianEdge q (X.δ 2 t) := by
  have := hq
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at hg hh ⊢
  have := IsCoCartesianEdge.second_of_triangle (SSet.JoyalHorn.innerFibration_op (F := q))
    (opObjEquiv.symm t) (by rw [δ_opObjEquiv_symm]; exact hg) (by rw [δ_opObjEquiv_symm]; exact hh)
  rwa [δ_opObjEquiv_symm] at this

/-- In an inner fibration over a quasicategory an invertible edge is Cartesian. -/
theorem isCartesianEdge_of_isInvertibleEdge (hq : InnerFibration q) {x y : X _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) : SSet.IsCartesianEdge q e.edge := by
  have := hq
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  have : Quasicategory X.op := quasicategory_of_innerFibration (opFunctor.map q)
  obtain ⟨g, l, ⟨a⟩, ⟨b⟩⟩ := he.opEdge
  obtain ⟨I⟩ := SSet.isInvertibleEdge_of_left_right (opEdge e) a b
  exact (isCartesianEdge_iff_isCoCartesianEdge_op _).2
    (isCoCartesianEdge_of_isInvertibleEdge (SSet.JoyalHorn.innerFibration_op (F := q)) (opEdge e) ⟨I⟩)

omit [Quasicategory S] in
/-- A Cartesian edge over a degenerate edge is invertible. -/
theorem IsCartesianEdge.isInvertibleEdge_of_degenerate (hq : InnerFibration q) {x y : X _⦋0⦌}
    (e : Edge x y) (he : SSet.IsCartesianEdge q e.edge) {s : S _⦋0⦌}
    (hs : q.app _ e.edge = S.σ 0 s) : IsInvertibleEdge e := by
  have := hq
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he
  obtain ⟨I⟩ := he.invStruct_of_degenerate (p := opFunctor.map q) (s := opObjEquiv.symm s) (by
    rw [op_σ]
    exact congrArg opObjEquiv.symm hs)
  exact (isInvertibleEdge_opEdge_iff e).1 (isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (opObjEquiv.symm e.edge)) rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)

end InfinityCat
