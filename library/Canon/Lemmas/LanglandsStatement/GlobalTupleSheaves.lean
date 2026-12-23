import Canon.LanglandsStatement.HeckeActionOperad.Positions
import Canon.Lemmas.LanglandsStatement.GlobalRestrictionValues
import Canon.Lemmas.LanglandsStatement.TupleSheaves

/-!
# Sheaves on the global spaces with one module for each colour

For a module for each colour, scalar and the module of a tuple of colours of Hecke actions, zero
at the module and at the colours of Hecke kind, there is an object of the automorphic family.  Its
restrictions to the colours and to the scalars have the modules of these colours and scalars.

## Main definitions and results

* `LanglandsStatement.slotSheaf χ hχ Y M`: the object with a given module at each position.
* `LanglandsStatement.slotSheaf_mem`: it lies in the automorphic family.
* `LanglandsStatement.keepColours_slotSheaf`, `LanglandsStatement.keepScalars_slotSheaf`: its
  restrictions.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
  LanglandsStatement.GrassmannianValueFixtures
open LanglandsSpectral (partAt isNegationEdge_section localOperations localAlgebras)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- The zero modules as zero tuples. -/
theorem zeroTuples_pt :
    lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) ≫ zeroTuples k = (zeroModules k).map := by
  ext d S
  refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' p
  exact Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroTupleAt_ext rfl rfl)

/-- Where the module is zero a loop of constant part and algebra acts by negation. -/
theorem isNegationEdge_tupleSection {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {W : SSet.{u + 1}} (ω : W ⟶ nerve (InfinityCat.Operation π)) (β : W ⟶ DGAlgebra k)
    (σ : ComposableArrows O 0) {M : ∀ i, Fin (π.obj (σ.obj i)).card → AlgebraSection k}
    (e : (partPoints ω σ) _⦋1⦌)
    (h₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e =
      (nerve (SubOperation π σ)).σ 0 ((nerve (SubOperation π σ)).δ 1
        ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e)))
    (h₂ : β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e) =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1
        (β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e))))
    (hM : partModule M (partAt ω σ e 0) = zeroModules k) :
    Prestack.IsNegationEdge
      ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω ≫ β).app _
        ((partPoints ω σ).δ 1 e))
      ((tupleSection ω β σ M).app _ ((partPoints ω σ).δ 1 e)) ((tupleSection ω β σ M).app _ e) := by
  refine isNegationEdge_section ω β σ (tupleSection ω β σ M) e h₁ h₂ ?_
  have h : partPoints.base ω β σ =
      (pullback.snd _ _ ≫ β) ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [partPoints.base, toFinPtd_tuple, comp_lift, Category.comp_id, SSet.comp_const]
    rfl
  rw [h, Category.assoc, zeroTuples_pt]
  exact congrArg (fun s : AlgebraSection k => s.map.app _ _) hM

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

omit [CharZero k] in
/-- The parts of a loop that changes the sign of a root on discs have a colour of Hecke kind as
output. -/
theorem isHecke_of_loop {n : ℕ} (σ : ComposableArrows FactorisationOperad.{u + 1} n)
    (e : (partPoints (localOperations k H X) σ) _⦋1⦌)
    (he : IsNegationLoop ((pullback.snd (nerveMap (SubOperation.toOperation σ)) _).app _ e)) :
    ((σ.obj (partAt _ σ e 0).last).colour (partAt _ σ e 0).root).isHecke = true := by
  obtain ⟨-, -, A, f, ⟨⟨D⟩, -⟩, hc⟩ := he
  have h := operation_discChainAt σ e 0
  rw [discChainAt, hc] at h
  exact (congrArg (fun o : FactorisationOperation.{u + 1} =>
    (o.tgt.colour o.root).isHecke = true) h).mp D.isHecke

variable {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L)
  (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- The parts of a loop that changes the signs of the roots on the curve have the module as
output. -/
theorem slot_root_of_loop {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    (e : (partPoints (globalOperations χ hχ) σ) _⦋1⦌)
    (he : IsGlobalNegationLoop χ hχ
      ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app _ e)) :
    (σ.obj (partAt (globalOperations χ hχ) σ e 0).last).slot
      (partAt (globalOperations χ hχ) σ e 0).root = .module := by
  obtain ⟨-, -, A, f, -, hc⟩ := he
  have h := operation_chainAt χ hχ σ e 0
  rw [chainAt, hc] at h
  have h' : A.chain.operation.tgt.slot (ModuleOperation.modulePosition _) = .module :=
    (slot_natAdd _).trans Fin.lastCases_last
  exact (congrArg (fun o : HeckeOperation.{u} => o.tgt.slot o.root = .module) h).mp h'

/-- The sheaf on the global spaces over a tuple with a given module at each position. -/
def slotSheaf (Y : HeckeActionOperad.{u + 1}) (M : Slot Y → AlgebraSection k) :
    (globalHeckeSheaves χ hχ) _⦋0⦌ :=
  tupleSheaf (globalOperations χ hχ) (pullback.snd _ _) (ComposableArrows.mk₀ Y)
    fun _ p => M (Y.slot p)

/-- The colours of the sheaf. -/
theorem keep_slotSheaf (Y : HeckeActionOperad.{u + 1}) (M : Slot Y → AlgebraSection k) :
    (globalHeckeSheaves.keepColours χ hχ).app _ (slotSheaf χ hχ Y M) =
      tupleSheaf (localOperations k H X) (localAlgebras k H X)
        (ComposableArrows.mk₀ Y ⋙ algebraPart) fun _ a => M (.colour a) :=
  (keep_tupleSheaf _ _ _ _ _ _).trans
    (congrArg (tupleSheaf _ _ _) (funext₂ fun _ a => congrArg M (slot_castAdd a)))

variable {χ hχ}

/-- It is half-twisted when it is zero at the module and at the colours of Hecke kind. -/
theorem slotSheaf_mem {Y : HeckeActionOperad.{u + 1}} {M : Slot Y → AlgebraSection k}
    (h₀ : M .module = zeroModules k)
    (h₁ : ∀ a, (Y.points.colour a).isHecke = true → M (.colour a) = zeroModules k) :
    slotSheaf χ hχ Y M ∈ (globalAutomorphicFamily χ hχ).obj _ := by
  refine (vertex_mem_fullSubcomplex_iff _).2 ⟨fun e he hloop => ?_, ?_⟩
  · exact isNegationEdge_tupleSection _ _ _ e he hloop.2.1
      ((congrArg M (slot_root_of_loop χ hχ (ComposableArrows.mk₀ Y) e hloop)).trans h₀)
  · rw [keep_slotSheaf]
    exact fun e he hloop => isNegationEdge_tupleSection _ _ _ e he hloop.2.1
      (h₁ _ (isHecke_of_loop (ComposableArrows.mk₀ Y ⋙ algebraPart) e hloop))

/-- **The restriction to the colours** has the modules of the colours. -/
theorem keepColours_slotSheaf {Y : HeckeActionOperad.{u + 1}} {M : Slot Y → AlgebraSection k}
    (h : slotSheaf χ hχ Y M ∈ (globalAutomorphicFamily χ hχ).obj _) :
    ((globalAutomorphicFamily.keepColours χ hχ).app _ ⟨slotSheaf χ hχ Y M, h⟩).1 =
      tupleSheaf (localOperations k H X) (localAlgebras k H X)
        (ComposableArrows.mk₀ Y ⋙ algebraPart) fun _ a => M (.colour a) :=
  keep_slotSheaf χ hχ Y M

/-- **The restriction to the scalars** has the modules of the scalars. -/
theorem keepScalars_slotSheaf {Y : HeckeActionOperad.{u + 1}} {M : Slot Y → AlgebraSection k}
    (h : slotSheaf χ hχ Y M ∈ (globalAutomorphicFamily χ hχ).obj _) :
    (globalAutomorphicFamily.keepScalars χ hχ).app _ ⟨slotSheaf χ hχ Y M, h⟩ =
      tupleSheaf (scalarOperations k) (scalarAlgebras k) (ComposableArrows.mk₀ Y ⋙ scalarPart)
        fun _ i => M (.scalar i) :=
  (keep_tupleSheaf scalarEmbedding (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _) _ _).trans (congrArg (tupleSheaf _ _ _) (funext₂ fun _ _ =>
      congrArg M ((slot_natAdd _).trans (Fin.lastCases_castSucc _))))

end LanglandsStatement

end
