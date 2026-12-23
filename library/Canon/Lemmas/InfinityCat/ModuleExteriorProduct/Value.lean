import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.InfinityCat.FunctorModuleVertices
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Tensor

/-!
# The values of the external product

Over a set without acting points a pair is an object `b` of `B` and an object `c` of `C`, and the
value of the external product is a tensor product of `hB b` and `hC c`: the family `(hB b, hC c)`
goes to its entries by inert edges and to the value by the multiplication.

## Main results

* `InfinityCat.IsExternalTensorProduct.isTensorOf`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The edges of a family, as edges between its ends. -/
theorem exists_edge_eq_ihomEdge {K M : SSet.{u}} {ε : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M}
    {F G : K ⟶ M} (hF : ε ≫ arrowEnd M 0 = F) (hG : ε ≫ arrowEnd M 1 = G) (x : K _⦋0⦌) :
    ∃ e : Edge (F.app _ x) (G.app _ x), e.edge = ihomEdge (ε.app _ x) := by
  subst hF hG
  exact ⟨Edge.mk _ (ihomEdge_δ ε x).1 (ihomEdge_δ ε x).2, rfl⟩

/-- The images of the edges of a family. -/
theorem app_ihomEdge_of_comp {K L M N : SSet.{u}} {s : M ⟶ N}
    {ε : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M} {p : K ⟶ L} {φ : L ⟶ (ihom (Δ[1] : SSet.{u})).obj N}
    (h : ε ≫ (ihom (Δ[1] : SSet.{u})).map s = p ≫ φ) {x : K _⦋0⦌} {y : L _⦋0⦌}
    (hx : p.app _ x = y) : s.app _ (ihomEdge (ε.app _ x)) = ihomEdge (φ.app _ y) := by
  subst hx
  rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply]

variable {V B C T : SSet.{u}} {qB : B ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}}
  {fB : V ⟶ B} {fC : V ⟶ C} {fT : V ⟶ T} {hB : B ⟶ T} {hC : C ⟶ T}

namespace selfModule

/-- The edge of an object of `T`, as a module over itself, forgets the marked point. -/
theorem arrow_map : selfModule.arrow qT ≫ (ihom (Δ[1] : SSet.{u})).map qT =
    selfModule.toBase qT ≫ NMarked.forgetMarkedArrow :=
  (Category.assoc _ _ _).trans pullback.condition

/-- The pointed set with the marked point as a further point. -/
noncomputable def withMarked : NMarked.{u} Unit ⟶ NFin.{u} :=
  nerveMap MarkedFin.withMarked

/-- The family of an object of `T`, as a module over itself, has the marked point as a point. -/
theorem arrow_start :
    (selfModule.arrow qT ≫ arrowEnd T 0) ≫ qT = selfModule.toBase qT ≫ withMarked := by
  rw [Category.assoc, ← map_arrowEnd, reassoc_of% arrow_map]
  exact congrArg (_ ≫ ·) (transformationArrow_arrowEnd_zero MarkedFin.forgetMarked)

/-- CoCartesian edges of `T`, as a module over itself, over a natural map of marked sets give
coCartesian edges of the families. -/
theorem exists_edge {K : SSet.{u}} (hT : IsSymmetricMonoidal qT)
    {R R' : MarkedFin.{u} (Fin 2) ⥤ MarkedFin.{u} Unit} (α : R ⟶ R') {F G : K ⟶ selfModule qT}
    {p : K ⟶ NMarked.{u} (Fin 2)} {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj T}
    (h : HasCoCartesianEdges (selfModule.toBase qT) (selfModule.toAlgebra qT) F G
      (p ≫ transformationArrow α) e) {a b : K ⟶ T}
    (ha : F ≫ selfModule.arrow qT ≫ arrowEnd T 0 = a)
    (hb : G ≫ selfModule.arrow qT ≫ arrowEnd T 0 = b) {x : K _⦋0⦌} {n : ℕ}
    (hx : p.app _ x = NMarked.pt n) :
    ∃ e : Edge (a.app _ x) (b.app _ x), IsCoCartesianEdge qT e.edge ∧ qT.app _ e.edge =
      (nerve.edgeMk (MarkedFin.withMarked.map (α.app (MarkedFin.of n)))).edge := by
  obtain ⟨ε, hε, rfl, rfl, hs, -⟩ := h
  let S := selfModule.arrow qT ≫ arrowEnd T 0
  obtain ⟨c, hc⟩ := exists_edge_eq_ihomEdge (ε := ε ≫ (ihom (Δ[1] : SSet.{u})).map S)
    (by rw [Category.assoc, map_arrowEnd, ← Category.assoc, ha])
    (by rw [Category.assoc, map_arrowEnd, ← Category.assoc, hb]) x
  replace hc : c.edge = S.app _ (ihomEdge (ε.app _ x)) := hc.trans (ihomEdge_map_app S _)
  refine ⟨c, hc ▸ (selfModule.isCoCartesianEdge_toBase_iff hT.isCoCartesianFibration _).1 (hε x),
    (congrArg (qT.app _) hc).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app arrow_start _) _).trans ?_)⟩
  exact (congrArg (withMarked.app _)
    ((app_ihomEdge_of_comp hs hx).trans (ihomEdge_curry_nerveHomotopy α (MarkedFin.of n)))).trans
      (nerveMap_app_mk₁ _ _)

end selfModule

/-- **The values of the external product**: `P (b, c)` is a tensor product of `hB b` and `hC c`. -/
theorem IsExternalTensorProduct.isTensorOf {P : functorPairs qB qC fB fC ⟶ functorModule qT fT}
    (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P) {x : (functorPairs qB qC fB fC) _⦋0⦌}
    (hx : (bilinearDomain.toBase _ _ _ _).app _ x = NMarked.pt 0) :
    IsTensorOf qT ![(bilinearDomain.fstVar _ _ _ _ ≫ functorModule.marked qB fB ≫ hB).app _ x,
      (bilinearDomain.sndVar _ _ _ _ ≫ functorModule.marked qC fC ≫ hC).app _ x]
      ((P ≫ functorModule.marked qT fT).app _ x) := by
  obtain ⟨⟨-, -, -, hT⟩, -, -, F, G, hG, hFG, hFP⟩ := hP
  have hF : (F ≫ selfModule.arrow qT) ≫ arrowEnd T 1 =
      bilinearDomain.fstVar _ _ _ _ ≫ functorModule.marked qB fB ≫ hB := by
    obtain ⟨ε, -, rfl, -, -, hr⟩ := hFG
    have h := congrArg (· ≫ arrowEnd T 0) hr
    simp only [Category.assoc, map_arrowEnd, functorModule.arrow] at h ⊢
    exact h
  have hb : F ≫ selfModule.toBase qT =
      bilinearDomain.toBase _ _ _ _ ≫ (nerveMap MarkedFin.promote : NMarked.{u} (Fin 2) ⟶ _) := by
    obtain ⟨ε, -, rfl, -, hs, -⟩ := hFG
    rw [Category.assoc, ← map_arrowEnd, reassoc_of% hs]
    exact congrArg (_ ≫ ·) (transformationArrow_arrowEnd_zero MarkedFin.forgetPromoted)
  obtain ⟨a, hac, ha⟩ := selfModule.exists_edge hT MarkedFin.forgetPromoted hFG rfl
    (b := bilinearDomain.sndVar _ _ _ _ ≫ functorModule.marked qC fC ≫ hC) (by
      rw [reassoc_of% hG]
      simp only [functorModule.arrow, Category.assoc, map_arrowEnd]) hx
  obtain ⟨b, hbc, hb'⟩ := selfModule.exists_edge hT MarkedFin.mergePromoted hFP rfl
    (Category.assoc _ _ _) hx
  obtain ⟨c, hc⟩ :=
    exists_edge_eq_ihomEdge (ε := F ≫ selfModule.arrow qT) (Category.assoc _ _ _) hF x
  refine ⟨(F ≫ selfModule.arrow qT ≫ arrowEnd T 0).app _ x, Fin.forall_fin_two.2
    ⟨⟨c, ?_, ?_⟩, ⟨a, hac, ha.trans ?_⟩⟩, ⟨b, hbc, hb'.trans ?_⟩⟩
  · exact (congrArg (IsCoCartesianEdge qT) hc).mpr ((vertex_mem_fullSubcomplex_iff _).1
      ((pullback.fst _ _ : selfModule qT ⟶ _).app _ (F.app _ x)).2)
  · have h : (F ≫ selfModule.arrow qT) ≫ (ihom (Δ[1] : SSet.{u})).map qT =
        (bilinearDomain.toBase _ _ _ _ ≫ (nerveMap MarkedFin.promote : NMarked.{u} (Fin 2) ⟶ _)) ≫
          NMarked.forgetMarkedArrow := by
      rw [Category.assoc, selfModule.arrow_map, reassoc_of% hb]
      exact (Category.assoc _ _ _).symm
    refine (congrArg (qT.app _) hc).trans ((app_ihomEdge_of_comp h ((congrArg ((nerveMap _ :
      NMarked.{u} (Fin 2) ⟶ _).app _) hx).trans (nerveMap_app_mk₀ MarkedFin.promote _))).trans ?_)
    exact (ihomEdge_curry_nerveHomotopy MarkedFin.forgetMarked (MarkedFin.of 1)).trans
      (congrArg (fun f => (nerve.edgeMk f).edge) MarkedPos.forgetKept_one)
  · exact congrArg (fun f => (nerve.edgeMk f).edge) MarkedFin.withMarked_map_forgetPromoted.{u, u}
  · exact congrArg (fun f => (nerve.edgeMk f).edge) MarkedFin.withMarked_map_mergePromoted.{u, u}

end InfinityCat
