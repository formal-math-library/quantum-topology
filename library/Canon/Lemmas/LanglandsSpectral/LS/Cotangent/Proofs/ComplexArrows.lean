import Canon.Lemmas.DerivedGeometry.CotangentSpace.Proofs.DerivedLocalisation
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.InfinityCat.DerivedRectification.InvertibleEdge
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComplexLocality
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DiscreteFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.HomComplexSquares
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LocalityAlong
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareLocality

/-!
# The arrows out of a complex over complexes

The arrows out of a complex in the differential graded nerve, pulled back to the category of
complexes and chain maps.  For a complex of projective modules without terms below degree minus
one they are local over complexes, their components are the images of one component along the
chain maps, and over a module in degree minus one they have contractible loops.

## Main definitions

* `LanglandsSpectral.complexArrows`.

## Main results

* `LanglandsSpectral.isLocalOverComplexes_complexArrows`.
* `LanglandsSpectral.exists_map_identityPoint_eq`.
* `LanglandsSpectral.isWeakEquivalence_toUnit_loops_complexArrows`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve EnrichedDGCategory DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- An arrow out of a vertex receives an edge from the degenerate one, over itself. -/
theorem exists_edge_idVertex {X : SSet.{u}} {a : X _⦋0⦌} (x : (underVertex a) _⦋0⦌) :
    ∃ ε : Edge (underVertex.idVertex a) x, (underVertex.forget a).app _ ε.edge = x.1 := by
  let s : (underVertex a) _⦋1⦌ := ⟨X.σ 0 x.1, by
    refine Eq.trans ?_ x.2
    show X.map _ (X.map _ x.1) = _
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
    rfl⟩
  refine ⟨Edge.mk s ?_ ?_, ?_⟩
  · refine Subtype.ext ((underVertex.δ_val _ s).trans ?_)
    show _ = X.map (SimplexCategory.const ⦋0 + 1⦌ ⦋0⦌ 0).op a
    conv_rhs => rw [← x.2]
    show X.map _ (X.map _ x.1) = X.map _ (X.map _ x.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    refine congrArg (fun g => X.map g x.1) (congrArg Quiver.Hom.op ?_)
    ext i; fin_cases i <;> rfl
  · refine Subtype.ext ((underVertex.δ_val _ s).trans ?_)
    show X.map _ (X.map _ x.1) = x.1
    rw [← Functor.map_comp_apply, ← op_comp]
    erw [SimplexCategory.δ_comp_σ_succ]
    simp
  · refine (underVertex.forget_app_eq_δ s).trans ?_
    show X.map _ (X.map _ x.1) = x.1
    rw [← Functor.map_comp_apply, ← op_comp]
    erw [SimplexCategory.δ_comp_σ_self]
    simp

/-- Every edge of the differential graded nerve of complexes is that of a chain map. -/
theorem exists_toComplexes_edgeMk {E E' : ChainComplex (ModuleCat.{u} K) ℤ}
    (x : Simplex ℤ (ChainComplex (ModuleCat.{u} K) ℤ) 1) (h₀ : x.obj 0 = E) (h₁ : x.obj 1 = E') :
    ∃ f : E ⟶ E', (toComplexes K).app (op ⦋1⦌) (nerve.edgeMk f).edge = x := by
  subst h₀ h₁
  let A := ModuleCat.{u} K
  let z := x.edgeCycle 0 1 (by decide)
  let ψ := CochainComplex.HomComplex.Cocycle.homOf (CochainComplex.HomComplex.Cocycle.mk
    (F := reindexUp A (x.obj 0)) (G := reindexUp A (x.obj 1)) z.1 1 (by omega)
    (LinearMap.mem_ker.1 z.2))
  let χ := (ChainComplex.cochainComplexEquivalence A).fullyFaithfulFunctor.preimage ψ
  refine ⟨χ, DerivedRectification.simplex_one_ext (funext fun i => by fin_cases i <;> rfl)
    (heq_of_eq ?_)⟩
  have hψ : (ChainComplex.cochainComplexEquivalence A).functor.map χ = ψ :=
    Functor.FullyFaithful.map_preimage _ ψ
  show CochainComplex.HomComplex.Cochain.ofHom
    ((ChainComplex.cochainComplexEquivalence A).functor.map χ) = _
  rw [hψ]
  exact (CochainComplex.HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe _).trans
    (x.f_zero_congr 0 1 _ _ _ _)

/-- The arrows out of a complex, over the category of complexes and chain maps. -/
abbrev complexArrows (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    Over (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1}) :=
  pullbackOver (toComplexes K) (Over.mk (underVertex.forget (complexVertex L)))

variable (L : ChainComplex (ModuleCat.{u} K) ℤ)

/-- A complex maps to its vertex. -/
theorem toComplexes_app_objectVertex :
    (toComplexes K).app _ (objectVertex L) = complexVertex L :=
  congrArg ((nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).app _)
    (ComposableArrows.ext₀ (G := ComposableArrows.mk₀
      ((chainMapCycles (ModuleCat.{u} K)).obj L)) rfl)

/-- They form a left fibration. -/
theorem leftFibrations_complexArrows : leftFibrations (complexArrows L).hom :=
  MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
    (underVertex.leftFibrations_forget (complexVertex L))

/-- The families of morphisms out of the complex are the fibre of the arrows. -/
def complexArrowsFibreIso (E : ChainComplex (ModuleCat.{u} K) ℤ) :
    (familiesSpace L).obj ((chainMapCycles (ModuleCat.{u} K)).obj E) ≅
      objectFibre (complexArrows L) E :=
  @asIso _ _ _ _ _ (isIso_fibreArrows L ((chainMapCycles (ModuleCat.{u} K)).obj E)) ≪≫
    pullback.congrHom rfl (congrArg SSet.const
      (congrArg ((nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).app _)
        (ComposableArrows.ext₀ (F := ComposableArrows.mk₀
          ((chainMapCycles (ModuleCat.{u} K)).obj E)) rfl))) ≪≫
    (asIso (fibreMapAlong (X := complexArrows L)
      (Y := Over.mk (underVertex.forget (complexVertex L)))
      (pullback.fst _ _) pullback.condition (objectVertex E))).symm

variable {L}

/-- Morphisms into a complex vanishing above each term of the source have only degree zero. -/
theorem subsingleton_hom_of_vanishing {E : ChainComplex (ModuleCat.{u} K) ℤ}
    (h : ∀ i j, i < j → IsZero (L.X i) ∨ IsZero (E.X j)) (m : ℕ) :
    Subsingleton (((homFunctor L).obj ((chainMapCycles (ModuleCat.{u} K)).obj E)).X
      ((m + 1 : ℕ) : ℤ)) :=
  ⟨fun x y => CochainComplex.HomComplex.Cochain.ext (asCochain x) (asCochain y) fun p q hpq =>
    (h (-p) (-q) (by omega)).elim (fun h => h.eq_of_src _ _) fun h => h.eq_of_tgt _ _⟩

/-- **The fibre over zero is contractible.** -/
theorem isWeakEquivalence_toUnit_complexArrows_zero {Z : ChainComplex (ModuleCat.{u} K) ℤ}
    (hZ : IsZero Z) : HigherCat.IsWeakEquivalence (toUnit (objectFibre (complexArrows L) Z)) := by
  refine (HigherCat.isWeakEquivalence_toUnit_iff
    (HigherCat.isWeakEquivalence_of_isIso (complexArrowsFibreIso L Z).hom)).1 ?_
  have hX : ∀ j, IsZero (Z.X j) := fun j => (HomologicalComplex.eval _ _ j).map_isZero hZ
  have hs : ∀ m : ℤ, Subsingleton
      (((homFunctor L).obj ((chainMapCycles (ModuleCat.{u} K)).obj Z)).X m) := fun m =>
    ⟨fun x y => CochainComplex.HomComplex.Cochain.ext (asCochain x) (asCochain y) fun p q _ =>
      (hX (-q)).eq_of_tgt _ _⟩
  have : IsIso (toUnit ((familiesSpace L).obj ((chainMapCycles (ModuleCat.{u} K)).obj Z))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun n => (isIso_iff_bijective _).2 ⟨fun φ ψ _ => ?_, fun _ => ⟨ULift.up 0, rfl⟩⟩
    exact ULift.ext φ ψ (Subtype.ext (funext fun m => funext fun g => (hs m).elim _ _))
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- **Where morphisms have only degree zero the fibre has contractible loops.** -/
theorem isWeakEquivalence_toUnit_loops_complexArrows {E : ChainComplex (ModuleCat.{u} K) ℤ}
    (h : ∀ i j, i < j → IsZero (L.X i) ∨ IsZero (E.X j))
    (x : Δ[0] ⟶ objectFibre (complexArrows L) E) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x)) := by
  refine isWeakEquivalence_toUnit_loops_of_hasConstantPaths ?_ x
  have hP := chainFamilies.hasConstantPaths_of_subsingleton (subsingleton_hom_of_vanishing h)
    (AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙ forget AddCommGrpCat.{u + 1})
  exact hP.of_mono (complexArrowsFibreIso L E).inv

/-- The arrows are local along the image of a quasi-isomorphism. -/
theorem isLocalAlong_complexArrows_quasiIso (hK : IsField (K : Type u))
    {E E' : ChainComplex (ModuleCat.{u} K) ℤ} (f : E ⟶ E') (hf : QuasiIso f) :
    IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ⟶
        Over.mk (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) (complexArrows L) := by
  let v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  refine isLocalAlong_pullbackOver _ _ _ ?_
  have key : ∀ (p : (Δ[1] : SSet.{u + 1}) ⟶ _) (p₀ : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (hp : v ≫ p = p₀), p = SSet.yonedaEquiv.symm ((nerve.edgeMk f).map (toComplexes K)).edge →
        IsLocalAlong (Over.homMk v hp : Over.mk p₀ ⟶ Over.mk p)
          (Over.mk (underVertex.forget (complexVertex L))) := by
    rintro p p₀ rfl rfl
    refine isLocalAlong_intervalOne (underVertex.leftFibrations_forget _) _
      (c := (nerve.edgeMk f).map (toComplexes K))
      ((isInvertibleEdge_iff_edge _).2 ((isLocalizationAt_toComplexes hK).1 _ hf)) ?_
    exact SSet.yonedaEquiv.apply_symm_apply ((nerve.edgeMk f).map (toComplexes K)).edge
  exact key _ _ (Category.assoc _ _ _).symm (SSet.yonedaEquiv_symm_comp _ _)

/-- **The arrows are local along exact squares.** -/
theorem isLocalAlong_complexArrows_square (hproj : ∀ i, Projective (L.X i))
    (hL : ∀ i < -1, IsZero (L.X i))
    {S : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℤ}
    (hS : IsExactComplexSquare S) :
    IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ chainsDiagram S) ⟶ Over.mk (chainsDiagram S)) (complexArrows L) := by
  refine isLocalAlong_pullbackOver _ _ _ ?_
  let G : AsSmall.{u + 1} (WithInitial WalkingCospan) ⥤
      ZeroCycles ℤ (ChainComplex (ModuleCat.{u} K) ℤ) :=
    AsSmall.down ⋙ S ⋙ chainMapCycles (ModuleCat.{u} K)
  have key : ∀ (p : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ _)
      (p₀ : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ _) (hp : cospanShape ≫ p = p₀),
      p = diagramMap G → IsLocalAlong (Over.homMk cospanShape hp : Over.mk p₀ ⟶ Over.mk p)
        (Over.mk (underVertex.forget (complexVertex L))) := by
    rintro p p₀ rfl rfl
    exact isLocalAlong_forget_of_exactSquare L G
      (fun m x y h => existsUnique_postCycle_of_exactSquare hS m x y h)
      (fun m => surjective_postCycle_of_exactSquare hS hproj hL m)
  exact key _ _ (Category.assoc _ _ _).symm
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => rfl)

/-- **The arrows out of a complex of projectives are local over complexes.** -/
theorem isLocalOverComplexes_complexArrows (hK : IsField (K : Type u))
    (hproj : ∀ i, Projective (L.X i)) (hL : ∀ i < -1, IsZero (L.X i)) :
    IsLocalOverComplexes (complexArrows L) where
  leftFibration := leftFibrations_complexArrows L
  inverts f hf := isLocalAlong_complexArrows_quasiIso hK f hf
  square hS := isLocalAlong_complexArrows_square hproj hL hS
  zero hZ := isWeakEquivalence_toUnit_complexArrows_zero hZ

variable (L)

/-- The identity of the complex is a point of the fibre over it. -/
theorem exists_identityPoint :
    ∃ z : (objectFibre (complexArrows L) L) _⦋0⦌,
      (pullback.fst _ _ : _ ⟶ underVertex (complexVertex L)).app _
          ((pullback.fst _ _ : _ ⟶ (complexArrows L).left).app _ z) =
        underVertex.idVertex (complexVertex L) := by
  have hc : (underVertex.forget (complexVertex L)).app _ (underVertex.idVertex _) =
      (toComplexes K).app _ (objectVertex L) :=
    (underVertex.forget_idVertex _).trans (toComplexes_app_objectVertex L).symm
  let y : (complexArrows L).left _⦋0⦌ := SSet.yonedaEquiv (pullback.lift
    (SSet.const (X := Δ[0]) (underVertex.idVertex (complexVertex L)))
    (SSet.const (X := Δ[0]) (objectVertex L)) (by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hc))
  obtain ⟨z, hz⟩ := exists_fibre_point (W := complexArrows L) (u := objectVertex L) y
    ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (pullback.lift_snd _ _ _)).trans (SSet.yonedaEquiv_const _)))
  refine ⟨z, ?_⟩
  rw [hz]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _))

/-- **The components are the images of the identity along the chain maps.** -/
theorem exists_map_identityPoint_eq (z : (objectFibre (complexArrows L) L) _⦋0⦌)
    (hz : (pullback.fst _ _ : _ ⟶ underVertex (complexVertex L)).app _
        ((pullback.fst _ _ : _ ⟶ (complexArrows L).left).app _ z) =
      underVertex.idVertex (complexVertex L))
    (E : ChainComplex (ModuleCat.{u} K) ℤ)
    (c : (componentsFunctor (leftFibrations_complexArrows L)).obj E) :
    ∃ f : L ⟶ E,
      (componentsFunctor (leftFibrations_complexArrows L)).map f (π₀.mk z) = c := by
  let W := Over.mk (underVertex.forget (complexVertex L))
  let φ := fun E : ChainComplex (ModuleCat.{u} K) ℤ => fibreMapAlong (X := complexArrows L)
    (Y := W) (pullback.fst _ _) pullback.condition (objectVertex E)
  obtain ⟨a, rfl⟩ := π₀.mk_surjective c
  let x : (underVertex (complexVertex L)) _⦋0⦌ :=
    (pullback.fst _ _ : _ ⟶ W.left).app _ ((φ E).app _ a)
  have hx : (dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).δ 0 x.1 =
      (toComplexes K).app _ (objectVertex E) :=
    (underVertex.forget_app_eq_δ x).symm.trans (hom_app_fst (W := W) _)
  obtain ⟨f, hf⟩ := exists_toComplexes_edgeMk (E := L) (E' := E) x.1
    (congrArg (fun s : Simplex ℤ (ChainComplex (ModuleCat.{u} K) ℤ) 0 => s.obj 0) x.2)
    (congrArg (fun s : Simplex ℤ (ChainComplex (ModuleCat.{u} K) ℤ) 0 => s.obj 0) hx)
  refine ⟨f, componentsFunctor_map_mk _ f
    (transports_of_fibreMapAlong (X := complexArrows L) (Y := W) _ pullback.condition
      (leftFibrations_complexArrows L) (underVertex.leftFibrations_forget _)
      (HigherCat.isWeakEquivalence_of_isIso (φ E)).bijective_mapπ₀.1 ?_)⟩
  change Transports (edgeClass ((nerve.edgeMk f).map (toComplexes K))) ((φ L).app _ z)
    ((φ E).app _ a)
  obtain ⟨ε, hε⟩ := exists_edge_idVertex x
  exact Transports.of_edge _
    (ε.ofEq ((fst_app_fibreMapAlong (Y := W) _ _ z).trans hz).symm rfl) (hε.trans hf.symm)

end LanglandsSpectral

end
