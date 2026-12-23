/-
The jets acting on graphs on the right.
-/
import Canon.Lemmas.LanglandsSatake.Exact.GraphTranslation
import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.LanglandsSatake.Graph.LocalProductValues
import Canon.Lemmas.LanglandsSatake.Graph.SliceLoop
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints

/-!
# The jets acting on graphs

The matrices of the jets of order `2a` give a family of graphs from the window of radius `a` to
itself. Composing a graph with it on the right is an action of the jets over the lattice: at a
loop and an arc it is the translate of the loop by the arc.

## Main definitions

* `LanglandsSatake.jetGraph`: the graphs of the jets.
* `LanglandsSatake.rightJetAction`: composition with the graphs of the jets.

## Main results

* `LanglandsSatake.jetPoint_jetGraph`: at an arc the graph is that of its loop.
* `LanglandsSatake.rightJetAction_graphLattice`: the action is over the lattice.
* `LanglandsSatake.graphPoint_rightJetAction`: the values on loops.
* `LanglandsSatake.rightJetAction_mem_graphLocus`: the loci are stable.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open LanglandsStatement.MatrixRealisation (subspacePoint)
open scoped Matrix

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a : ℕ)

/-- **The graphs of the jets**: the spans of `[1 C]`, `C` the matrix of the jet. -/
def jetGraph : affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a a :=
  translationGraph ρ (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a

variable {ρ a}

/-- The equations of the graph of a jet in any algebra. -/
theorem isPointOf_jetGraph {A : Type u} [CommRing A] [Algebra k A]
    (φ : JetAlgebra k H (2 * a) →ₐ[k] A) (j : Fin ρ.count) :
    IsPointOf (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (jetGraph ρ a ≫ graphProj ρ a a j ≫
          graphFactorι k (ρ.Slots j a) (ρ.Slots j a)).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
        ((ρ.jetMatrix j a).map φ)).mulVecLin) := by
  let _ : Algebra (JetAlgebra k H (2 * a)) A := φ.toRingHom.toAlgebra
  have : IsScalarTower k (JetAlgebra k H (2 * a)) A := ⟨fun c r x => by
    show φ (c • r) * x = c • (φ r * x)
    rw [map_smul, smul_mul_assoc]⟩
  have h := isPointOf_matrixGraphHom_map (k := k) (A := A) _
    (fromRows_rightInverse (ρ.jetMatrix_rightInverse j a))
  have hp : jetGraph ρ a ≫ graphProj ρ a a j =
      matrixGraphHom _ (fromRows_rightInverse (ρ.jetMatrix_rightInverse j a)) :=
    translationGraph_proj ρ _ _ j
  rw [← Category.assoc, hp]
  convert h using 1
  · rfl
  simp only [Matrix.fromRows_map, Matrix.map_zero _ (map_zero (algebraMap _ A))]
  exact (ker_matrixGraph_fromRows _ _ _).symm

/-- The equations of the graph of an arc. -/
theorem orth_graphWindow_arc (η : ArcGroup k H k) (j : Fin ρ.count) :
    Grassmannian.orth (graphWindow ρ a (a + 0) (ArcGroup.toLoopGroup k H k η) j) =
      LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k)
        ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)))).mulVecLin := by
  classical
  have hone : ρ.matrix (1 : LoopGroup k H k) j = 1 :=
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  have hX : ∀ p : ρ.Slots j a, (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k) p =
      translateClass ρ 1 j (a + 0)
        (Pi.single p.down.1 (HahnSeries.single ((p.down.2.1 : ℤ) - a) 1)) := fun p => by
    funext q
    rw [translateClass_single, hone, show ((a + 0 : ℕ) : ℤ) = a from rfl, Matrix.one_apply,
      Matrix.one_apply]
    by_cases h : p = q
    · subst h
      simp
    · rw [if_neg h]
      by_cases hc : q.down.1 = p.down.1
      · rw [if_pos hc, HahnSeries.coeff_one, if_neg]
        exact fun e => h (ULift.ext _ _ (Prod.ext hc.symm (Fin.ext (by omega))))
      · rw [if_neg hc, HahnSeries.coeff_zero]
  have hY : Submodule.span k
      (Set.range (0 : Matrix (Fin 0) (ρ.Slots j (a + 0)) k).row) =
      upperImage ρ 1 j a (a + 0) := by
    rw [Set.range_eq_empty, Submodule.span_empty]
    refine (eq_bot_iff.2 ?_).symm
    rintro _ ⟨v, hv, rfl⟩
    exact (Submodule.mem_bot k).2 (translateClass_eq_zero j (isBounded_one ρ 0) hv)
  have hw := graphWindow_mul_arc_eq_span ρ (y := 1) η j
    (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k) (0 : Matrix (Fin 0) (ρ.Slots j (a + 0)) k) hX hY
  rw [one_mul] at hw
  let e := (Fintype.equivFin (ρ.Slots j a ⊕ Fin 0)).symm
  rw [hw, ← e.surjective.range_comp]
  refine (ker_mulVecLin_eq_orth ((Matrix.fromBlocks
    (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k)
    ((ρ.jetMatrix j a).map (ArcGroup.jetPoint η (2 * a)) *
      (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k))
    (0 : Matrix (Fin 0) (ρ.Slots j a) k) (0 : Matrix (Fin 0) (ρ.Slots j a) k)).submatrix e
      id)).symm.trans ?_
  rw [ker_mulVecLin_submatrix_equiv, Matrix.mul_one]
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    funext x
    exact congrFun hv (Sum.inl x)
  · intro hv
    funext x
    rcases x with x | x
    · exact congrFun hv x
    · exact x.elim0

/-- The loop of an arc has level zero. -/
theorem isBounded_toLoopGroup (η : ArcGroup k H k) :
    ρ.IsBounded 0 (ArcGroup.toLoopGroup k H k η) := by
  simpa using (isBounded_one ρ 0).arc_mul_mul_arc η 1

/-- The rational point of the jets of an arc. -/
def arcJetPoint (η : ArcGroup k H k) (m : ℕ) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ affineJetScheme k H m :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ArcGroup.jetPoint η m).toRingHom)) (by
    refine (Spec.map_comp _ _).symm.trans ?_
    congr 1
    ext c
    exact (ArcGroup.jetPoint η m).commutes c)

/-- **The graph of the jet of an arc is that of its loop.** -/
theorem jetPoint_jetGraph (η : ArcGroup k H k) :
    arcJetPoint η (2 * a) ≫ jetGraph ρ a =
      graphPoint ρ a 0 (ArcGroup.toLoopGroup k H k η) (isBounded_toLoopGroup η) := by
  have h := eq_graphPoint_of_factor ρ (M := a) (L := a) (P := 0) rfl
    (isBounded_toLoopGroup η) (arcJetPoint η (2 * a) ≫ jetGraph ρ a) fun j => ?_
  · rwa [eqToHom_refl, Category.comp_id] at h
  ext1
  refine IsPointOf.unique ?_ (isPointOf_subspacePoint _ _)
  rw [show graphWindow ρ a a (ArcGroup.toLoopGroup k H k η) j =
    graphWindow ρ a (a + 0) (ArcGroup.toLoopGroup k H k η) j from rfl, orth_graphWindow_arc,
    Category.assoc, Over.comp_left]
  exact isPointOf_jetGraph _ j

/-- **The lattice of a jet is the trivial one.** -/
theorem jetGraph_graphLattice :
    jetGraph ρ a ≫ graphLattice ρ a a = originMap ρ _ a := by
  classical
  refine latticeAmbient_hom_ext ρ fun j => ?_
  set C := ρ.jetMatrix j a
  have hg : IsPointOf (𝟙 _ ≫ ((jetGraph ρ a ≫ graphProj ρ a a j) ≫
      graphFactorι k (ρ.Slots j a) (ρ.Slots j a)).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) _) C).mulVecLin) := by
    have h := isPointOf_jetGraph (ρ := ρ) (AlgHom.id k (JetAlgebra k H (2 * a))) j
    rw [show (AlgHom.id k (JetAlgebra k H (2 * a))).toRingHom = RingHom.id _ from rfl] at h
    simpa [C] using h
  have hV : IsPointOf (𝟙 _ ≫ (originMap ρ (affineJetScheme k H (2 * a)) a ≫
      latticeProj ρ a j).left)
      (LinearMap.ker (originRows ρ a j (JetAlgebra k H (2 * a))).mulVecLin) := by
    have h := isPointOf_originMap ρ (Z := affineJetScheme k H (2 * a))
      (A := JetAlgebra k H (2 * a)) (𝟙 _) (Category.id_comp _) a j
    refine (congrArg (fun x => IsPointOf x _) ?_).mp h
    exact Category.assoc _ _ _
  have hl := isPointOf_lift_imageHom hg hV
  have e : relationImage (LinearMap.ker (Matrix.fromCols
      (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) _) C).mulVecLin)
      (LinearMap.ker (originRows ρ a j (JetAlgebra k H (2 * a))).mulVecLin) =
      LinearMap.ker (originRows ρ a j (JetAlgebra k H (2 * a))).mulVecLin := by
    have hblock : IsUnit (C.submatrix (Subtype.val : NonnegSlot ρ a j → _) Subtype.val).det := by
      obtain ⟨D, hD⟩ := ρ.jetMatrix_rightInverse j a
      have hdet := Matrix.isUnit_det_of_right_inverse hD
      rw [Matrix.twoBlockTriangular_det' C (fun p => a ≤ p.down.2.1)] at hdet
      · exact isUnit_of_mul_isUnit_left hdet
      · intro p hp q hq
        simp only [C, MatrixRealisation.jetMatrix, Matrix.of_apply]
        exact if_neg fun h => hq (le_trans hp (Fin.le_def.1 h))
    have hmul : ∀ η : ρ.Slots j a → JetAlgebra k H (2 * a),
        originRows ρ a j _ *ᵥ (C *ᵥ η) =
          C.submatrix (Subtype.val : NonnegSlot ρ a j → _) Subtype.val *ᵥ
            (originRows ρ a j _ *ᵥ η) := fun η => by
      funext p
      simp only [originRows, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_subtype (Finset.univ.filter fun q : ρ.Slots j a => a ≤ q.down.2.1)
        (fun q => by simp) fun q => C p.1 q * η q, Finset.sum_filter_of_ne]
      intro q _ hq
      refine by_contra fun hlt => hq ?_
      simp only [C, MatrixRealisation.jetMatrix, Matrix.of_apply]
      rw [if_neg fun h => hlt (le_trans p.2 (Fin.le_def.1 h)), zero_mul]
    ext η
    rw [mem_relationImage]
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.one_mulVec]
    constructor
    · rintro ⟨ζ, hζ, h⟩
      rw [eq_neg_of_add_eq_zero_left h, Matrix.mulVec_neg, neg_eq_zero, hmul] at hζ
      exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hblock)
        (hζ.trans (Matrix.mulVec_zero _).symm)
    · intro h
      exact ⟨-(C *ᵥ η), by rw [Matrix.mulVec_neg, hmul, h, Matrix.mulVec_zero, neg_zero],
        neg_add_cancel _⟩
  rw [e] at hl
  have e' : prod.lift (jetGraph ρ a ≫ graphProj ρ a a j)
      (originMap ρ (affineJetScheme k H (2 * a)) a ≫ latticeProj ρ a j) ≫
        imageHom k (ρ.Slots j a) (ρ.Slots j a) =
      (jetGraph ρ a ≫ graphLattice ρ a a) ≫ latticeProj ρ a j := by
    rw [graphLattice]
    simp only [Category.assoc, graphAct_proj, prod.lift_map_assoc, prod.comp_lift_assoc,
      comp_originMap, Category.comp_id]
  rw [e'] at hl
  ext1
  exact (Category.id_comp _).symm.trans ((hl.unique hV).trans (Category.id_comp _))

variable (ρ a) in
/-- **The jets acting on graphs on the right**: composition with the graphs of the jets. -/
def rightJetAction (b : ℕ) :
    graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a b :=
  prod.map (𝟙 _) (jetGraph ρ a) ≫ graphComp ρ a a b

/-- **The action is over the lattice.** -/
@[reassoc]
theorem rightJetAction_graphLattice (b : ℕ) :
    rightJetAction ρ a b ≫ graphLattice ρ a b = prod.fst ≫ graphLattice ρ a b := by
  rw [rightJetAction, Category.assoc, graphComp_lattice, prod.map_map_assoc, Category.id_comp,
    jetGraph_graphLattice, graphLattice, ← Category.assoc prod.fst]
  refine congrArg (· ≫ _) ?_
  ext1 <;> simp [comp_originMap, prod.lift_fst, prod.lift_snd]

/-- Composition with a translate on the left is translation of the composite. -/
theorem graphComp_rightJetAction (b c : ℕ) :
    prod.map (graphComp ρ a b c) (𝟙 (affineJetScheme k H (2 * a))) ≫ rightJetAction ρ a c =
      (Limits.prod.associator _ _ _).hom ≫
        prod.map (𝟙 (graphAmbient ρ b c)) (rightJetAction ρ a b) ≫ graphComp ρ a b c := by
  have e : prod.map (graphComp ρ a b c) (𝟙 (affineJetScheme k H (2 * a))) ≫
      prod.map (𝟙 (graphAmbient ρ a c)) (jetGraph ρ a) =
        prod.map (𝟙 _) (jetGraph ρ a) ≫ prod.map (graphComp ρ a b c) (𝟙 _) := by simp
  rw [rightJetAction, rightJetAction, ← Category.assoc, e, Category.assoc, graphComp_assoc,
    ← Category.assoc (prod.map _ _),
    ← Limits.prod.map_id_id, Limits.prod.associator_naturality, Category.assoc,
    prod.map_map_assoc, Category.comp_id]

/-- **Composition is balanced**: a jet on the right of the first graph goes to the left of the
second. -/
theorem rightJetAction_graphComp (b c : ℕ) :
    prod.map (rightJetAction ρ b c) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b c =
      (Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 (graphAmbient ρ b c))
        (prod.map (jetGraph ρ b) (𝟙 _) ≫ graphComp ρ a b b) ≫ graphComp ρ a b c := by
  rw [rightJetAction, ← Category.comp_id (𝟙 (graphAmbient ρ a b)), ← prod.map_map_assoc,
    graphComp_assoc, ← Category.assoc (prod.map _ _),
    Limits.prod.associator_naturality, Category.assoc, prod.map_map_assoc, Category.comp_id,
    Category.id_comp]

/-- **The values on loops**: `(Γ_g, η) ↦ Γ_{g η}`. -/
theorem graphPoint_rightJetAction {N : ℕ} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (η : ArcGroup k H k) (hgη : ρ.IsBounded N (g * ArcGroup.toLoopGroup k H k η)) :
    prod.lift (graphPoint ρ a N g hg) (arcJetPoint η (2 * a)) ≫ rightJetAction ρ a (a + N) =
      graphPoint ρ a N (g * ArcGroup.toLoopGroup k H k η) hgη := by
  rw [rightJetAction, prod.lift_map_assoc, jetPoint_jetGraph, Category.comp_id]
  have h := eq_graphPoint_of_factor ρ (M := a) (L := a + N) (P := N) rfl hgη
    (prod.lift (graphPoint ρ a N g hg)
      (graphPoint ρ a 0 (ArcGroup.toLoopGroup k H k η) (isBounded_toLoopGroup η)) ≫
        graphComp ρ a a (a + N))
    fun j => (Category.assoc _ _ _).trans
      (graphPoint_graphComp_factor ρ (M := a) (N := 0) hg (isBounded_toLoopGroup η) j)
  rwa [eqToHom_refl, Category.comp_id] at h

variable [IsAlgClosed k] [Algebra.Smooth k H]

/-- The graphs of the jets are in the locus of the loops of level zero. -/
theorem jetGraph_mem_graphLocus (x : (affineJetScheme k H (2 * a)).left) :
    (jetGraph ρ a).left.base x ∈ graphLocus ρ a a := by
  have := JetAlgebra.smooth k H (2 * a)
  have : LocallyOfFiniteType (affineJetScheme k H (2 * a)).hom := by
    have : Smooth (affineJetScheme k H (2 * a)).hom :=
      (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2
        ((RingHom.smooth_algebraMap).2 inferInstance)
    infer_instance
  refine subset_of_forall_point (X := affineJetScheme k H (2 * a)) (S := Set.univ)
    (T := (jetGraph ρ a).left.base ⁻¹' (graphLocus ρ a a : Set _)) isClosed_univ
    ((graphLocus ρ a a).isClosed.preimage (jetGraph ρ a).left.continuous) (fun z _ => ?_)
    (Set.mem_univ x)
  obtain ⟨φ, hφ⟩ : ∃ φ : JetAlgebra k H (2 * a) →ₐ[k] k,
      z.left = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    have hw := (congrArg (· ≫ (affineJetScheme k H (2 * a)).hom)
      (Spec.map_preimage z.left)).trans (Over.w z)
    refine ⟨⟨(Spec.preimage z.left).hom, fun c => ?_⟩, (Spec.map_preimage z.left).symm⟩
    exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom c)
      (Spec.map_injective (a₁ := CommRingCat.ofHom (algebraMap k _) ≫ Spec.preimage z.left)
        (a₂ := CommRingCat.ofHom (algebraMap k k)) ((Spec.map_comp _ _).trans hw))
  obtain ⟨η, rfl⟩ := ArcGroup.exists_jetPoint_eq φ
  obtain rfl : z = arcJetPoint η (2 * a) := Over.OverMorphism.ext hφ
  refine ((coe_graphLocus ρ a 0).symm ▸ subset_closure ?_ :
    ((arcJetPoint η (2 * a) ≫ jetGraph ρ a).left.base (IsLocalRing.closedPoint k)) ∈
      (graphLocus ρ a (a + 0) : Set _))
  rw [jetPoint_jetGraph]
  exact ⟨⟨_, isBounded_toLoopGroup η⟩, rfl⟩

/-- **The loci are stable under the jets.** -/
theorem rightJetAction_mem_graphLocus {b : ℕ} (hab : a ≤ b)
    {p : (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left}
    (hp : (prod.fst : _ ⟶ graphAmbient ρ a b).left.base p ∈ graphLocus ρ a b) :
    (rightJetAction ρ a b).left.base p ∈ graphLocus ρ a b := by
  refine graphComp_mem_graphLocus ρ le_rfl hab
    (p := (prod.map (𝟙 (graphAmbient ρ a b)) (jetGraph ρ a)).left.base p) ?_ ?_
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.map_fst, Category.comp_id]
    exact hp
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.map_snd, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact jetGraph_mem_graphLocus _

end LanglandsSatake

end
