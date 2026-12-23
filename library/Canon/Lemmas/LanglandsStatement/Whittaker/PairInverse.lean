import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.LanglandsStatement.Whittaker.PairClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.SingleModuleSections

/-!
# Invertible maps of pairs and natural families on classes

A map of pairs whose edge is invertible has a map of pairs back that is coCartesian and inverse
to it on classes of degree zero.  A homotopy between families of single modules commutes with the
maps on classes of degree zero.

## Main results

* `DerivedGeometry.SemifreePair.exists_inverse`;
* `DerivedGeometry.SemifreePair.pushClass_naturality`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {X Y : SemifreePair k}

/-- The edge of an identity is degenerate. -/
theorem edge_id (X : SemifreePair k) :
    edge (𝟙 X) = (moduleFamily k).σ 0 ((toFamily k).app (op ⦋0⦌) (nerveEquiv.symm X)) := by
  refine Eq.trans ?_ (SSet.σ_naturality_apply (toFamily k) 0 (nerveEquiv.symm X))
  exact congrArg ((toFamily k).app (op ⦋1⦌)) (Edge.ext_iff.1 (nerve.edgeMk_id X))

/-- The vertex of a pair has one position. -/
theorem toNFin_toFamily_vertex (X : SemifreePair k) :
    (moduleFamilyToNFin k).app _ ((toFamily k).app (op ⦋0⦌) (nerveEquiv.symm X)) =
      NFin.pt.{u + 1} 1 :=
  ComposableArrows.ext₀ rfl

/-- The start of the edge of a map of pairs. -/
theorem δ_one_edge (f : X ⟶ Y) :
    (moduleFamily k).δ 1 (edge f) = (toFamily k).app (op ⦋0⦌) (nerveEquiv.symm X) :=
  (SSet.δ_naturality_apply (toFamily k) 1 _).symm.trans
    (congrArg ((toFamily k).app _) (ComposableArrows.ext₀ rfl))

/-- The end of the edge of a map of pairs. -/
theorem δ_zero_edge (f : X ⟶ Y) :
    (moduleFamily k).δ 0 (edge f) = (toFamily k).app (op ⦋0⦌) (nerveEquiv.symm Y) :=
  (SSet.δ_naturality_apply (toFamily k) 0 _).symm.trans
    (congrArg ((toFamily k).app _) (ComposableArrows.ext₀ rfl))

/-- The identity pushes every class to itself. -/
theorem pushClass_id (c : X.module.toDGModule.homology 0) : pushClass (𝟙 X) c = c := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (pushClass_mk _ v).trans (congrArg QuotientAddGroup.mk (Subtype.ext rfl))

variable [Algebra ℚ k]

/-- **An invertible map of pairs** has a coCartesian map back, inverse to it on classes. -/
theorem exists_inverse (t : X ⟶ Y) (ht : (moduleFamily k).IsInvertibleEdge (edge t)) :
    ∃ s : Y ⟶ X, IsCoCartesianEdge (moduleFamilyProj k) (edge s) ∧
      (∀ c, pushClass s (pushClass t c) = c) ∧ ∀ c, pushClass t (pushClass s c) = c := by
  have := quasicategory_moduleFamily (k := k)
  obtain ⟨I⟩ := ht
  have hI : InfinityCat.IsInvertibleEdge I.inv :=
    ⟨Edge.mk (edge t) rfl rfl, Edge.mk (edge t) rfl rfl, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hN : (moduleFamilyToNFin k).app _ I.inv.edge = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) :=
    NFin.eq_σ_pt_one_of_invertible (I.inv.map (moduleFamilyToNFin k))
      ((congrArg _ (δ_zero_edge t)).trans (toNFin_toFamily_vertex Y))
      ((congrArg _ (δ_one_edge t)).trans (toNFin_toFamily_vertex X)) (hI.map _)
  obtain ⟨Y', X', s, hs⟩ := exists_edge_eq
    (⟨I.inv.edge, (mem_ofSimplex_vertex_iff _ _).2 (hN.trans rfl)⟩ :
      (singleModules k : SSet.{u + 1}) _⦋1⦌)
  obtain rfl : Y' = Y := eq_of_tuple_eq ((tupleOf_δ_one_edge s).symm.trans
    ((congrArg tupleOf ((congrArg _ hs).trans I.inv.src_eq)).trans (tupleOf_δ_zero_edge t)))
  obtain rfl : X' = X := eq_of_tuple_eq ((tupleOf_δ_zero_edge s).symm.trans
    ((congrArg tupleOf ((congrArg _ hs).trans I.inv.tgt_eq)).trans (tupleOf_δ_one_edge t)))
  have hs' : edge s = I.inv.edge := hs
  refine ⟨s, ?_, fun c => ?_, fun c => ?_⟩
  · have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
    rw [hs']
    exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) I.inv
      ⟨I.invStructInv.ofEq rfl⟩
  · exact (pushClass_of_triangle (t := I.homInvId.simplex) I.homInvId.d₂
      (I.homInvId.d₀.trans hs'.symm)
      (I.homInvId.d₁.trans ((congrArg _ (δ_one_edge t)).trans (edge_id _).symm)) c).trans
        (pushClass_id c)
  · exact (pushClass_of_triangle (t := I.invHomId.simplex) (I.invHomId.d₂.trans hs'.symm)
      I.invHomId.d₀
      (I.invHomId.d₁.trans ((congrArg _ (δ_zero_edge t)).trans (edge_id _).symm)) c).trans
        (pushClass_id c)

/-- **A homotopy of families of single modules** commutes with the maps on classes. -/
theorem pushClass_naturality {C : Type (u + 1)} [Category.{u} C]
    {H : nerve C ⊗ Δ[1] ⟶ moduleFamily k}
    (hH : H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1)) {x y : C} (f : x ⟶ y)
    {X₀ Y₀ X₁ Y₁ : SemifreePair k} {a : X₀ ⟶ Y₀} {b : X₁ ⟶ Y₁} {tx : X₀ ⟶ X₁} {ty : Y₀ ⟶ Y₁}
    (ha : edge a = (ι₀ ≫ H).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (hb : edge b = (ι₁ ≫ H).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (hx : edge tx = SSet.yonedaEquiv (lift (const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ H))
    (hy : edge ty = SSet.yonedaEquiv (lift (const (nerveEquiv.symm y)) (𝟙 Δ[1]) ≫ H))
    (c : X₀.module.toDGModule.homology 0) :
    pushClass ty (pushClass a c) = pushClass b (pushClass tx c) := by
  have := quasicategory_moduleFamily (k := k)
  let e : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))
  let d : (nerve C) _⦋1⦌ := ComposableArrows.mk₁ f
  have hcomp : ∀ z : C, SSet.yonedaEquiv (lift (const (nerveEquiv.symm z)) (𝟙 Δ[1]) ≫ H) =
      H.app (op ⦋1⦌) (((nerve C).σ 0 (nerveEquiv.symm z), e) : (nerve C ⊗ Δ[1]) _⦋1⦌) := fun z =>
    (SSet.yonedaEquiv_comp _ _).trans
      (congrArg (H.app (op ⦋1⦌))
        (Prod.ext (SSet.yonedaEquiv_const_one (X := nerve C) (nerveEquiv.symm z)) rfl))
  -- the diagonal
  obtain ⟨g, hg⟩ : ∃ g : X₀ ⟶ Y₁, edge g = H.app (op ⦋1⦌) ((d, e) : (nerve C ⊗ Δ[1]) _⦋1⦌) := by
    refine exists_edgeMap H hH _ ?_ ?_
    · refine Eq.trans ?_ (tupleOf_δ_one_edge tx)
      refine congrArg tupleOf (Eq.trans ?_ (congrArg _ (hx.trans (hcomp x))).symm)
      refine Eq.trans ?_ (SSet.δ_naturality_apply H 1
        (((nerve C).σ 0 (nerveEquiv.symm x), e) : (nerve C ⊗ Δ[1]) _⦋1⦌))
      exact congrArg (H.app (op ⦋0⦌)) (Prod.ext (ComposableArrows.ext₀ rfl) rfl)
    · refine Eq.trans ?_ (tupleOf_δ_zero_edge ty)
      refine congrArg tupleOf (Eq.trans ?_ (congrArg _ (hy.trans (hcomp y))).symm)
      refine Eq.trans ?_ (SSet.δ_naturality_apply H 0
        (((nerve C).σ 0 (nerveEquiv.symm y), e) : (nerve C ⊗ Δ[1]) _⦋1⦌))
      exact congrArg (H.app (op ⦋0⦌)) (Prod.ext (ComposableArrows.ext₀ rfl) rfl)
  have face : ∀ (j : Fin 3) (s : (nerve C) _⦋2⦌) (r : (Δ[1] : SSet.{u + 1}) _⦋2⦌)
      (v : (nerve C ⊗ Δ[1]) _⦋1⦌), (nerve C).δ j s = v.1 → (Δ[1] : SSet.{u + 1}).δ j r = v.2 →
      (moduleFamily k).δ j (H.app (op ⦋2⦌) ((s, r) : (nerve C ⊗ Δ[1]) _⦋2⦌)) =
        H.app (op ⦋1⦌) v := fun j s r v h₁ h₂ =>
    (SSet.δ_naturality_apply H j _).symm.trans (congrArg (H.app (op ⦋1⦌)) (Prod.ext h₁ h₂))
  have hid : ∀ z : C, (nerve C).σ 0 (nerveEquiv.symm z) = ComposableArrows.mk₁ (𝟙 z) := fun z =>
    (Edge.ext_iff.1 (nerve.edgeMk_id z)).symm
  trans pushClass g c
  · refine pushClass_of_triangle (t := H.app (op ⦋2⦌)
      ((ComposableArrows.mk₂ f (𝟙 y), (Δ[1] : SSet.{u + 1}).σ 0 e) : (nerve C ⊗ Δ[1]) _⦋2⦌))
      ?_ ?_ ?_ c
    · refine (face 2 _ _ (ι₀.app (op ⦋1⦌) d) (nerve.δ₂_mk₂_eq f (𝟙 y)) ?_).trans ha.symm
      ext i
      fin_cases i <;> rfl
    · refine (face 0 _ _ _ ((nerve.δ₀_mk₂_eq f (𝟙 y)).trans (hid y).symm) ?_).trans
        ((hy.trans (hcomp y)).symm)
      ext i
      fin_cases i <;> rfl
    · refine (face 1 _ _ (d, e) ((nerve.δ₁_mk₂_eq f (𝟙 y)).trans ?_) ?_).trans hg.symm
      · rw [Category.comp_id]
      · ext i
        fin_cases i <;> rfl
  · refine (pushClass_of_triangle (t := H.app (op ⦋2⦌)
      ((ComposableArrows.mk₂ (𝟙 x) f, (Δ[1] : SSet.{u + 1}).σ 1 e) : (nerve C ⊗ Δ[1]) _⦋2⦌))
      ?_ ?_ ?_ c).symm
    · refine (face 2 _ _ _ ((nerve.δ₂_mk₂_eq (𝟙 x) f).trans (hid x).symm) ?_).trans
        ((hx.trans (hcomp x)).symm)
      ext i
      fin_cases i <;> rfl
    · refine (face 0 _ _ (ι₁.app (op ⦋1⦌) d) (nerve.δ₀_mk₂_eq (𝟙 x) f) ?_).trans hb.symm
      ext i
      fin_cases i <;> rfl
    · refine (face 1 _ _ (d, e) ((nerve.δ₁_mk₂_eq (𝟙 x) f).trans ?_) ?_).trans hg.symm
      · rw [Category.id_comp]
      · ext i
        fin_cases i <;> rfl

end DerivedGeometry.SemifreePair

end
