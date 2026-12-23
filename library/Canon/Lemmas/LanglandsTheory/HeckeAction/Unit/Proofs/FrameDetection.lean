import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.FlatEdgeDetection
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.FrameCover
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ReducedSmoothCover
import Canon.Lemmas.LanglandsTheory.Spherical.Values
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceEdges

/-!
# Values on the local space of one colour are detected on the Grassmannian

At the identity operation of a Hecke colour the dg points of the Grassmannian with roots reach
those of the local space flat locally: the chain of a point is trivialised after a smooth covering
of the reduced components, which lifts to flat maps of dg algebras.  So a section over the local
space has values without homology in a degree as soon as its restriction to the Grassmannian has
them at all points under the chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1; Gaitsgory and Raskin, *Geometric Langlands conjecture I*, Section 1.5.

## Main results

* `LanglandsTheory.exists_grassmannianParts_cover`: the points of the Grassmannian reach the
  local space.
* `LanglandsTheory.homologyVanishes_of_grassmannianRestriction`: vanishing of values descends.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory SSet LanglandsStatement
  FactorisationOperation CommDGAlgCat

namespace LanglandsTheory

/-- An edge of pairs at a fixed first component as the image of a morphism. -/
theorem prod'_const_eq {C D W : Type (u + 1)} [Category.{0} C] [Category.{u} D] [Category.{u} W]
    (T : W ⥤ C × D) {A B : W} (m : A ⟶ B) (ρ : C) {x y : ComposableArrows D 0}
    (e : (nerve D).Edge x y) (hA₁ : (T.obj A).1 = ρ) (hA₂ : (T.obj A).2 = nerveEquiv x)
    (hB₁ : (T.obj B).1 = ρ) (hB₂ : nerveEquiv y = (T.obj B).2)
    (h₁ : (T.map m).1 = eqToHom (hA₁.trans hB₁.symm))
    (h₂ : (T.map m).2 = eqToHom hA₂ ≫ nerve.homEquiv e ≫ eqToHom hB₂) :
    ComposableArrows.mk₁ m ⋙ T = (CategoryTheory.Functor.prod' ((nerve C).σ 0
      (ComposableArrows.mk₀ ρ) : ComposableArrows C 1) e.edge : ComposableArrows (C × D) 1) := by
  symm
  refine ComposableArrows.ext₁ (Prod.ext hA₁.symm ((congrArg nerveEquiv e.src_eq).trans hA₂.symm))
    (Prod.ext hB₁.symm ((congrArg nerveEquiv e.tgt_eq).trans hB₂)) (Prod.ext ?_ ?_)
  · simp only [prod_comp, eqToHom_fst]
    change 𝟙 ρ = eqToHom _ ≫ (T.map m).1 ≫ eqToHom _
    rw [h₁]
    erw [eqToHom_trans, eqToHom_trans]
    rfl
  · simp only [prod_comp, eqToHom_snd]
    change e.edge.hom = eqToHom _ ≫ (T.map m).2 ≫ eqToHom _
    simp [h₂, nerve.homEquiv]
    erw [eqToHom_trans_assoc, eqToHom_trans]
    simp

/-- The only part over the colour. -/
theorem eq_singlePart {n : ℕ} (x : SubOperation FactorisationOperad.toFinPtd
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))) :
    x = singlePart (heckeColour n) := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : la = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg (SubOperation.mk (0 : Fin 1) 0 0 h₁ h₂) (Subsingleton.elim (α := Fin 1) _ _)

section Space

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

variable (k H X n) in
/-- The local space of the colour. -/
abbrev colourSpace : SSet.{u + 1} :=
  partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))

variable (k H X n) in
/-- The parts of the points of the local space. -/
abbrev colourSpaceParts : colourSpace k H X n ⟶ nerve (SubOperation FactorisationOperad.toFinPtd
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))) :=
  pullback.fst _ _

variable (k H X n) in
/-- The dg points under the points of the local space. -/
abbrev colourSpacePoints : colourSpace k H X n ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X) :=
  pullback.snd _ _

/-- The chain with roots of a point of the local space. -/
abbrev colourSpaceChain (w : (colourSpace k H X n) _⦋0⦌) : RootedChainPoint.{u, u + 1} k H X :=
  (chainsOf ((colourSpacePoints k H X n).app (op ⦋0⦌) w)).obj 0

/-- The part of a point of the local space. -/
theorem colourSpace_part (w : (colourSpace k H X n) _⦋0⦌) :
    (colourSpaceParts k H X n).app _ w = ComposableArrows.mk₀ (singlePart (heckeColour.{u} n)) :=
  ComposableArrows.ext₀ (eq_singlePart _)

/-- **A point of the local space is its chain and its dg algebra.** -/
theorem colourSpace_ext {w w' : (colourSpace k H X n) _⦋0⦌}
    (hc : chainsOf ((colourSpacePoints k H X n).app _ w) =
      chainsOf ((colourSpacePoints k H X n).app _ w'))
    (hR : algebrasOf ((colourSpacePoints k H X n).app _ w) =
      algebrasOf ((colourSpacePoints k H X n).app _ w')) : w = w' :=
  eq_of_pullback_projections ((colourSpace_part w).trans (colourSpace_part w').symm)
    (eq_of_chains_algebra hc hR)

/-- The operation and the algebra of the chain of a point of the local space. -/
theorem colourSpaceChain_base (w : (colourSpace k H X n) _⦋0⦌) :
    (RootedChainPoint.toBase k H X).obj (colourSpaceChain w) =
      (identity (heckeColour n),
        reducedAlgebraOf (algebrasOf ((colourSpacePoints k H X n).app _ w))) := by
  have hop : operationsOf ((colourSpacePoints k H X n).app (op ⦋0⦌) w) =
      ComposableArrows.mk₀ (identity (heckeColour.{u} n)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
        (FactorisationOperad.single (heckeColour.{u} n)))))
      (g := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)) (op ⦋0⦌)) w).symm.trans
      ((congrArg (fun z => (nerveMap (SubOperation.toOperation _)).app (op ⦋0⦌) z)
        (colourSpace_part w)).trans (ComposableArrows.ext₀ rfl))
  exact (congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 0 => c.obj 0)
    (chainsOf_base ((colourSpacePoints k H X n).app (op ⦋0⦌) w))).trans
      (Prod.ext (congrArg (fun c : ComposableArrows _ 0 => c.obj 0) hop) rfl)

/-- **A morphism of chains over a map of dg algebras to a point of the Grassmannian is an edge**
of the local space. -/
theorem exists_colourSpace_edge (w : (colourSpace k H X n) _⦋0⦌)
    {R T : (semifreeAlgebras k).Obj}
    (hR : algebrasOf ((colourSpacePoints k H X n).app _ w) = algebraVertex R) (φ : R.1 ⟶ T.1)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex T)
    (m : colourSpaceChain w ⟶
      (RootedGrassmannianPoint.toRooted k H X n).obj (ClassicalPrestack.classicalPointAt y))
    {h : _ = _} (hop : (RootedChainPoint.Hom.chain m).operation = eqToHom h)
    (a : (colourSpaceChain w).chain.algebra =
      (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R))
    (b : (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra T) =
      ((RootedGrassmannianPoint.toRooted k H X n).obj
        (ClassicalPrestack.classicalPointAt y)).chain.algebra)
    (hmap : (RootedChainPoint.Hom.chain m).map = eqToHom a ≫
      nerve.homEquiv ((algebraEdge φ).map (ClosedSupport.dgReducedPiZero k)) ≫ eqToHom b) :
    ∃ e : (colourSpace k H X n) _⦋1⦌, (colourSpace k H X n).δ 1 e = w ∧
      (colourSpace k H X n).δ 0 e = (grassmannianParts k H X n).app _ y ∧
      algebrasOf ((colourSpacePoints k H X n).app _ e) = (algebraEdge φ).edge := by
  let N := nerve (SubOperation FactorisationOperad.toFinPtd
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))))
  let O := nerve FactorisationOperation.{u + 1}
  have hm := prod'_const_eq (RootedChainPoint.toBase k H X) m (identity (heckeColour.{u} n))
    ((algebraEdge φ).map (ClosedSupport.dgReducedPiZero k))
    (congrArg Prod.fst (colourSpaceChain_base w)) a
    (ClassicalPrestack.classicalPointAt y).obj.operation_eq b hop hmap
  rw [SSet.Edge.map_edge, NatTrans.comp_app_apply] at hm
  obtain ⟨z, hc, hE, hx⟩ := exists_spaceSimplex (algebraEdge φ).edge (ComposableArrows.mk₁ m) _ hm
  have hp : (nerveMap (SubOperation.toOperation _)).app (op ⦋1⦌)
      (N.σ 0 (ComposableArrows.mk₀ (singlePart (heckeColour.{u} n)))) =
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X).app _ z :=
    ((SSet.σ_naturality_apply _ 0 _).trans (congrArg (O.σ 0) (ComposableArrows.ext₀ rfl))).trans
      hx.symm
  obtain ⟨e, -, he⟩ := exists_pullbackSimplex (nerveMap (SubOperation.toOperation
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))))) _ _ z hp
  have hface : ∀ i : Fin 2,
      chainsOf ((colourSpacePoints k H X n).app _ ((colourSpace k H X n).δ i e)) =
          (nerve _).δ i (ComposableArrows.mk₁ m) ∧
        algebrasOf ((colourSpacePoints k H X n).app _ ((colourSpace k H X n).δ i e)) =
          (DGAlgebra k).δ i (algebraEdge φ).edge := by
    intro i
    rw [SSet.δ_naturality_apply, he]
    exact ⟨((congrArg ((automorphicPoints.toChains k H X).app _)
      (SSet.δ_naturality_apply _ i z)).trans (SSet.δ_naturality_apply _ i _)).trans
        (congrArg _ hc), (SSet.δ_naturality_apply _ i z).trans (congrArg _ hE)⟩
  refine ⟨e, colourSpace_ext ((hface 1).1.trans (ComposableArrows.ext₀ rfl))
      ((hface 1).2.trans ((algebraEdge φ).src_eq.trans hR.symm)),
    colourSpace_ext ((hface 0).1.trans
        ((ComposableArrows.ext₀ rfl : (nerve (RootedChainPoint.{u, u + 1} k H X)).δ 0
          (ComposableArrows.mk₁ m) = ComposableArrows.mk₀
          ((RootedGrassmannianPoint.toRooted k H X n).obj
            (ClassicalPrestack.classicalPointAt y))).trans
            (grassmannianParts_chains y).symm))
      ((hface 0).2.trans ((algebraEdge φ).tgt_eq.trans
        (hy.symm.trans (grassmannianParts_algebra y).symm))), ?_⟩
  exact (congrArg algebrasOf he).trans hE

/-- **An extension of the chain of a point to a point of the Grassmannian, lifted along a map of
dg algebras, is an edge** of the local space to the Grassmannian, ending under that point. -/
theorem exists_grassmannianParts_edge [CharZero k] (w : (colourSpace k H X n) _⦋0⦌)
    {R T : (semifreeAlgebras k).Obj}
    (hR : algebrasOf ((colourSpacePoints k H X n).app _ w) = algebraVertex R) (φ : R.1 ⟶ T.1)
    {G : (grassmannianGerbe k H X n).obj} (m : colourSpaceChain w ⟶ G.obj.point)
    (hA : (colourSpaceChain w).chain.operation = identity (FactorisationColour.whole n true))
    (hm : (RootedChainPoint.Hom.chain m).operation = eqToHom (hA.trans G.obj.operation_eq.symm))
    (a : (colourSpaceChain w).chain.algebra =
      (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R))
    {W : CommAlgCat.{u} k} (e : G.obj.point.chain.algebra = W)
    (v : W ⟶ (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra T))
    (hv : (eqToHom a.symm ≫ (RootedChainPoint.Hom.chain m).map ≫ eqToHom e) ≫ v =
      nerve.homEquiv ((algebraEdge φ).map (ClosedSupport.dgReducedPiZero k))) :
    ∃ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
        SSet.{u + 1}) _⦋0⦌) (e : (colourSpace k H X n) _⦋1⦌),
      (colourSpace k H X n).δ 1 e = w ∧
      (colourSpace k H X n).δ 0 e = (grassmannianParts k H X n).app _ y ∧
      algebrasOf ((colourSpacePoints k H X n).app _ e) = (algebraEdge φ).edge ∧
      Nonempty (G ⟶ ClassicalPrestack.classicalPointAt y) ∧
      ∃ (m : colourSpaceChain w ⟶
          (RootedGrassmannianPoint.toRooted k H X n).obj (ClassicalPrestack.classicalPointAt y))
        (h : _ = _), (RootedChainPoint.Hom.chain m).operation = eqToHom h := by
  obtain ⟨G', g, hg⟩ := (grassmannianGerbe k H X n).exists_lift G (eqToHom e ≫ v)
  have he' := @IsHomLift.codomain_eq _ _ _ _ (grassmannianGerbe k H X n).p _ _ _ _
    (eqToHom e ≫ v) g hg
  have hg' := @IsHomLift.fac' _ _ _ _ (grassmannianGerbe k H X n).p _ _ _ _
    (eqToHom e ≫ v) g hg
  obtain ⟨y, hy₁, hy₂⟩ := InfinityCat.exists_app_of_isPullback (Δ := op ⦋0⦌)
    (ClassicalPrestack.isPullback_classicalPoints (grassmannianGerbe k H X n))
    (ComposableArrows.mk₀ G' : (nerve (grassmannianGerbe k H X n).obj) _⦋0⦌)
    (algebraVertex T) (ComposableArrows.ext₀ he')
  obtain rfl : G' = ClassicalPrestack.classicalPointAt y := (congrArg nerveEquiv hy₁).symm
  let m' : colourSpaceChain w ⟶
      (RootedGrassmannianPoint.toRooted k H X n).obj (ClassicalPrestack.classicalPointAt y) :=
    m ≫ g.hom.hom
  have hop : (RootedChainPoint.Hom.chain m').operation =
      eqToHom ((hA.trans G.obj.operation_eq.symm).trans
        (G.obj.operation_eq.trans (ClassicalPrestack.classicalPointAt y).obj.operation_eq.symm)) :=
    (congrArg₂ (· ≫ ·) hm g.hom.operation_eq).trans (eqToHom_trans _ _)
  have key : ∀ {A A' Z U D D' : CommAlgCat.{u} k} (p : A = A') (f : A ⟶ Z) (q : Z = U)
      (u : U ⟶ D) (r : D' = D) (j : A' ⟶ D) (g : Z ⟶ D') (q₁ : Z = Z),
      g = eqToHom q₁ ≫ (eqToHom q ≫ u) ≫ eqToHom r.symm →
      (eqToHom p.symm ≫ f ≫ eqToHom q) ≫ u = j →
      f ≫ g = eqToHom p ≫ j ≫ eqToHom r.symm := by
    rintro A A' Z U D D' rfl f rfl u rfl j g q₁ rfl rfl
    simp
  have hmap := key a (RootedChainPoint.Hom.chain m).map e v he' _
    ((grassmannianGerbe k H X n).p.map g) rfl hg' hv
  obtain ⟨c, hc₁, hc₀, hcR⟩ := exists_colourSpace_edge w hR φ hy₂ m' hop a he'.symm hmap
  exact ⟨y, c, hc₁, hc₀, hcR, ⟨g⟩, m', _, hop⟩

end Space

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

omit [IsAlgClosed k] [CharZero k] in
/-- Smooth coverings compose with identifications. -/
theorem smooth_surjective_eqToHom_comp {A B W : CommAlgCat.{u} k} (a : B = A) (ι : A ⟶ W)
    (hι : ι.hom.toRingHom.Smooth)
    (hW : Function.Surjective (PrimeSpectrum.comap ι.hom.toRingHom)) :
    (eqToHom a ≫ ι).hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap (eqToHom a ≫ ι).hom.toRingHom) := by
  subst a
  rw [eqToHom_refl, Category.id_comp]
  exact ⟨hι, hW⟩

/-- **The Grassmannian reaches the local space flat locally.** -/
theorem exists_grassmannianParts_cover (hH : HopfAlgebra.IsReductive k H)
    (w : (colourSpace k H X n) _⦋0⦌) {R : (semifreeAlgebras k).Obj}
    (hR : algebrasOf ((colourSpacePoints k H X n).app _ w) = algebraVertex R) :
    ∃ (ι : Type u) (T : ι → (semifreeAlgebras k).Obj) (φ : ∀ i, R.1 ⟶ (T i).1),
      Finite ι ∧ (∀ i, IsFlatMap (φ i)) ∧
      (∀ p : PrimeSpectrum R.1.homologyZero, ∃ i q,
        PrimeSpectrum.comap (homologyZeroMap (φ i)) q = p) ∧
      ∀ i, ∃ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
          SSet.{u + 1}) _⦋0⦌) (e : (colourSpace k H X n) _⦋1⦌),
        (colourSpace k H X n).δ 1 e = w ∧
        (colourSpace k H X n).δ 0 e = (grassmannianParts k H X n).app _ y ∧
        algebrasOf ((colourSpacePoints k H X n).app _ e) = (algebraEdge (φ i)).edge ∧
        ∃ (m : colourSpaceChain w ⟶
            (RootedGrassmannianPoint.toRooted k H X n).obj (ClassicalPrestack.classicalPointAt y))
          (h : _ = _), (RootedChainPoint.Hom.chain m).operation = eqToHom h := by
  have hbase := colourSpaceChain_base w
  have hA : (colourSpaceChain w).chain.operation =
      identity (FactorisationColour.whole n true) := congrArg Prod.fst hbase
  have a : (colourSpaceChain w).chain.algebra =
      (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) :=
    (congrArg Prod.snd hbase).trans (congrArg reducedAlgebraOf hR)
  obtain ⟨W, ι₀, hι, hW, G, m, hm, e, hme⟩ :=
    exists_grassmannianPoint_after_smooth_cover hH _ hA
  obtain ⟨hs, hsurj⟩ := smooth_surjective_eqToHom_comp a.symm ι₀ hι hW
  obtain ⟨I, T, φ, v, hfin, hflat, hcover, hv⟩ := exists_flat_cover_of_smooth R _ hs hsurj
  subst hme
  refine ⟨I, T, φ, hfin, hflat, hcover, fun i => ?_⟩
  obtain ⟨y, c, h₁, h₀, hcR, -, hc⟩ :=
    exists_grassmannianParts_edge w hR (φ i) m hA hm a e (v i) (hv i)
  exact ⟨y, c, h₁, h₀, hcR, hc⟩

/-- **Vanishing of values descends from the Grassmannian.** -/
theorem homologyVanishes_of_grassmannianRestriction (hH : HopfAlgebra.IsReductive k H)
    {s : colourSpace k H X n ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection _ (pullback.snd _ _) (moduleFamilyProj k) _ s)
    (w : (colourSpace k H X n) _⦋0⦌) (j : ℤ)
    (h : ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
        SSet.{u + 1}) _⦋0⦌) (m : colourSpaceChain w ⟶
          (RootedGrassmannianPoint.toRooted k H X n).obj (ClassicalPrestack.classicalPointAt y))
        (h : _ = _), (RootedChainPoint.Hom.chain m).operation = eqToHom h →
      ValueVanishes _ (grassmannianRestriction ⟨_, s, hs⟩ rfl) y j) :
    ∀ a, ((tupleOf (s.app _ w)).obj a).toDGModule.HomologyVanishes j := by
  obtain ⟨R, hR⟩ : ∃ R, algebrasOf ((colourSpacePoints k H X n).app _ w) = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨ι, T, φ, -, hflat, hcover, he⟩ := exists_grassmannianParts_cover hH w hR
  have hbase : ∀ {d : SimplexCategoryᵒᵖ} (x : (colourSpace k H X n).obj d),
      (moduleFamilyToAlgebra k).app d (s.app d x) =
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app d
          ((colourSpacePoints k H X n).app d x) ∧
      (moduleFamilyToNFin k).app d (s.app d x) =
        (nerveMap (SubOperation.toFinPtd _)).app d ((colourSpaceParts k H X n).app d x) :=
    fun {d} x => by
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 d) x
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  refine homologyVanishes_of_coCartesianEdges φ hflat hcover ((hbase w).1.trans hR)
    ((hbase w).2.trans ((congrArg _ (colourSpace_part w)).trans
      (ComposableArrows.ext₀ (congrArg FinPtd.of (leaves_singlePart _))))) fun i => ?_
  obtain ⟨y, e, he₁, he₀, heR, m, hm, hm'⟩ := he i
  refine ⟨s.app _ e, ?_, hs.2 e (Subsingleton.elim (α := Fin 1) _ _), (hbase e).1.trans heR,
    (hbase e).2.trans ?_, ?_⟩
  · exact (SSet.δ_naturality_apply s 1 e).symm.trans (congrArg _ he₁)
  · rw [show (colourSpaceParts k H X n).app _ e =
        (nerve _).σ 0 (ComposableArrows.mk₀ (singlePart (heckeColour.{u} n))) from
      ComposableArrows.ext₁ (eq_singlePart _) (eq_singlePart _)
        (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)]
    exact (SSet.σ_naturality_apply _ 0 _).trans
      (congrArg _ (ComposableArrows.ext₀ (congrArg FinPtd.of (leaves_singlePart _))))
  · have hv := h y m hm hm'
    unfold ValueVanishes at hv
    rw [sectionValue_grassmannianRestriction] at hv
    rw [← SSet.δ_naturality_apply s 0 e, he₀]
    exact hv

end LanglandsTheory

end
