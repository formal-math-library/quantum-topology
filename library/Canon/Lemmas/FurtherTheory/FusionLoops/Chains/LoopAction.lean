import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.ActionSpaces
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromAssociativeAction
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopHorizontal
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingFactor

/-!
# Loops at the target act on endomorphisms

* `isPairSpan_endChains`: a chain of `a + 1` endomorphisms is its first arrow and the chain of the
  others.
* `loopAction`: the action of the loops at the target on the endomorphisms of an arrow.
* `loopActionMonoidal`: the action is monoidal.
* `isReadingFactor_loopAction`: the action carries the pairs to the composites.
* `exists_actionAssociator_loopAction`: the action is unital and associative.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)}

/-- A chain of `a + 1` endomorphisms is its first arrow and the chain of the others. -/
theorem isPairSpan_endChains (hY : IsCompleteNFoldSegal Y) (y : Y.Obj) (a : ℕ) :
    IsPairSpan (chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
      (endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2)))) :=
  ⟨isNFoldSegal_endChainSpace hY.1 y _, PairEquivalence.isCompleteNFoldSegal_homSpace hY y y,
    isCompleteNFoldSegal_endChainSpace hY y a, isWeakEquivalence_lift_firstEdge hY.1 y a⟩

end HigherFusion

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

universe u v w v' w'

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

section Point

variable {m : ℕ}

/-- A power of a space with terminal levels has terminal levels. -/
theorem nonempty_isTerminal_power {P : NUpleSimplicialSpace.{u} m}
    (hP : ∀ K, Nonempty (IsTerminal (P.obj K))) :
    ∀ (a : ℕ) (K : (Fin m → SimplexCategory)ᵒᵖ),
      Nonempty (IsTerminal ((∏ᶜ fun _ : Fin a => P).obj K))
  | 0, K => ⟨IsTerminal.ofIso SSet.stdSimplex.isTerminalObj₀ ((powerZero P).app K)⟩
  | a + 1, K => ⟨IsTerminal.ofIso
      (isTerminalTensor (hP K).some (nonempty_isTerminal_power hP a K).some)
      ((powerSplit P a).symm.app K)⟩

/-- The chains of a space with terminal levels have terminal levels. -/
theorem nonempty_isTerminal_endChainSpace {Y : NUpleSimplicialSpace.{u} (m + 1)}
    (hY : ∀ K, Nonempty (IsTerminal (Y.obj K))) (y : Y.Obj) (a : SimplexCategory)
    (K : (Fin m → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((endChainSpace Y y a).obj K)) :=
  ⟨hoPullback.isTerminal _ _ (hY (op ((consFunctor m).obj (a, K.unop)))).some
    SSet.stdSimplex.isTerminalObj₀
    (nonempty_isTerminal_power (P := Y.curry.obj (op ⦋0⦌))
      (fun L => hY (op ((consFunctor m).obj (⦋0⦌, L.unop)))) _ K).some⟩

end Point

section Equivalences

variable {m : ℕ} {P A C : NUpleSimplicialSpace.{u} (m + 2)}

/-- A span of pairs gives pairs of arrows. -/
theorem isEquivalence_pushArrows {α : P ⟶ A} {β : P ⟶ C} (h : IsPairSpan α β) (p : P.Obj)
    {a : A.Obj} {c : C.Obj} (ha : objMap α p = a) (hc : objMap β p = c) :
    ((pushArrow α ha).prod' (pushArrow β hc)).IsEquivalence := by
  subst ha hc
  simp only [pushArrow, homSpaceMapOfEq_rfl]
  exact (h.homSpace p p).isEquivalence

/-- A levelwise weak equivalence gives an equivalence on arrows. -/
theorem isEquivalence_pushArrow (g : P ⟶ A) (hP : IsNFoldSegal P) (hA : IsCompleteNFoldSegal A)
    (hg : ∀ K, IsWeakEquivalence (g.app K)) (p : P.Obj) {a : A.Obj} (h : objMap g p = a) :
    (pushArrow g h).IsEquivalence := by
  let T : NUpleSimplicialSpace.{u} (m + 2) :=
    (Functor.const (Fin (m + 2) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})
  have hT : ∀ K, Nonempty (IsTerminal (T.obj K)) := fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have hpt : IsCompleteNFoldSegal T :=
    ⟨isNFoldSegal_const_point, fun _ => kanComplex_stdSimplex_zero, satisfiesCSS_const_point⟩
  have hs : IsPairSpan g (toPoint P) := ⟨hP, hA, hpt, fun K => by
    have hi : IsIso (lift (𝟙 (A.obj K)) (SSet.stdSimplex.isTerminalObj₀.{u}.from (A.obj K))) :=
      ⟨fst _ _, lift_fst _ _, by
        ext : 1
        · simp
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have e : (lift g (toPoint P)).app K = g.app K ≫
        lift (𝟙 (A.obj K)) (SSet.stdSimplex.isTerminalObj₀.{u}.from (A.obj K)) := by
      rw [comp_lift, Category.comp_id]
      exact congrArg (lift (g.app K)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [e]
    exact (hg K).comp (@isWeakEquivalence_of_isIso _ _ _ hi)⟩
  have he := isEquivalence_pushArrows hs p h (c := objMap (toPoint P) p) rfl
  let H := hoCat (T.homSpace (objMap (toPoint P) p) (objMap (toPoint P) p))
  have hH := nonempty_isTerminal_homSpace_obj T hT (objMap (toPoint P) p) (objMap (toPoint P) p)
  have hobj : Subsingleton H := hoCat.subsingleton_of_isTerminal _ hH
  have hhom : ∀ s t : H, Subsingleton (s ⟶ t) := hoCat.subsingleton_hom_of_isTerminal _ hH
  let q : H := hoCat.mk (idHom T (objMap (toPoint P) p))
  have : (CategoryTheory.Prod.fst (hoCat (A.homSpace a a)) H).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (CategoryTheory.Prod.fst _ _)
      (Prod.sectL (hoCat (A.homSpace a a)) q)
      (NatIso.ofComponents (fun s => Iso.prod (Iso.refl s.1) (eqToIso (Subsingleton.elim s.2 q)))
        fun _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((hhom _ _).elim _ _))
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
    (pushArrow g h).prod' (pushArrow (toPoint P) (rfl : _ = objMap (toPoint P) p)) ⋙
      CategoryTheory.Prod.fst _ _ ≅ pushArrow g h)

/-- Chains of two are pairs of their two arrows. -/
theorem isPairSpan_chainEdges {Y : NUpleSimplicialSpace.{u} (m + 2)} (hY : IsCompleteNFoldSegal Y)
    (y : Y.Obj) :
    IsPairSpan (chainEdge y (SimplexCategory.δ (2 : Fin 3)))
      (chainEdge y (SimplexCategory.δ (0 : Fin 3))) := by
  have h := isPairSpan_endChains hY y 1
  rw [show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 by
    ext i; fin_cases i <;> rfl] at h
  refine ⟨h.segal, h.fst_complete, isCompleteNFoldSegal_homSpace hY y y, fun K => ?_⟩
  have hiso : IsIso ((endChainsOneToHom y).app K) := by
    let c : (∏ᶜ fun _ : Fin 2 => Y.curry.obj (op ⦋0⦌)) ⟶
        Y.curry.obj (op ⦋0⦌) ⊗ Y.curry.obj (op ⦋0⦌) := lift (Pi.π _ 0) (Pi.π _ 1)
    have : IsIso c := ⟨Pi.lift (fun i => if i = 0 then fst _ _ else snd _ _), by
      refine Pi.hom_ext _ _ fun i => ?_
      fin_cases i <;> simp [c], by
      ext : 1 <;> simp [c]⟩
    have : IsIso (c.app K) := inferInstance
    dsimp only [endChainsOneToHom, hoPullbackFunctor.map]
    exact hoPullback.isIso_map _ _ _ _ _
  have e : lift (chainEdge y (SimplexCategory.δ (2 : Fin 3)))
      (chainEdge y (SimplexCategory.δ (0 : Fin 3))) =
      lift (chainEdge y (SimplexCategory.δ (2 : Fin 3)))
        (endChainsMap y (SimplexCategory.δ (0 : Fin 3))) ≫ (𝟙 _ ⊗ₘ endChainsOneToHom y) := by
    rw [lift_map, Category.comp_id]
    rfl
  rw [e, NatTrans.comp_app]
  have : IsIso ((𝟙 (Y.homSpace y y) ⊗ₘ endChainsOneToHom y).app K) := by
    change IsIso (𝟙 _ ⊗ₘ (endChainsOneToHom y).app K)
    infer_instance
  exact (h.weak K).comp (isWeakEquivalence_of_isIso _)

end Equivalences

section Triples

variable {T W A K L D G : Type*} [Category T] [Category W] [Category A] [Category K] [Category L]
  [Category D] [Category G]

/-- An arrow and a pair read as a triple give an equivalence. -/
theorem isEquivalence_triple {K₃ K₁ : T ⥤ W} {F₁ : W ⥤ A} {F₂ : W ⥤ L} {P : T ⥤ A} {C : T ⥤ K}
    {e₂ e₀ : K ⥤ L} (RA : A ⥤ D) (RL : L ⥤ G) [RA.IsEquivalence] [RL.IsEquivalence]
    (ea : K₃ ⋙ F₁ = P) (e2 : K₃ ⋙ F₂ = C ⋙ e₂) (e0 : K₁ ⋙ F₂ = C ⋙ e₀)
    (he : (e₂.prod' e₀).IsEquivalence) (hP : (P.prod' C).IsEquivalence) :
    ((K₃ ⋙ (F₁ ⋙ RA).prod' (F₂ ⋙ RL)).prod' (K₁ ⋙ F₂ ⋙ RL)).IsEquivalence := by
  have : ((𝟭 A).prod (e₂.prod' e₀)).IsEquivalence :=
    ((CategoryTheory.Equivalence.refl (C := A)).prod
      (e₂.prod' e₀).asEquivalence).isEquivalence_functor
  have : ((RA.prod RL).prod RL).IsEquivalence :=
    ((RA.asEquivalence.prod RL.asEquivalence).prod RL.asEquivalence).isEquivalence_functor
  have h : ((P.prod' (C ⋙ e₂)).prod' (C ⋙ e₀)).IsEquivalence :=
    Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
      (P.prod' C ⋙ (𝟭 A).prod (e₂.prod' e₀)) ⋙ prod.inverseAssociator _ _ _ ≅
        (P.prod' (C ⋙ e₂)).prod' (C ⋙ e₀))
  rw [← ea, ← e2, ← e0] at h
  exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
    ((K₃ ⋙ F₁).prod' (K₃ ⋙ F₂)).prod' (K₁ ⋙ F₂) ⋙ (RA.prod RL).prod RL ≅
      (K₃ ⋙ (F₁ ⋙ RA).prod' (F₂ ⋙ RL)).prod' (K₁ ⋙ F₂ ⋙ RL))

variable {m : ℕ} {P' W' A' K' L' : NUpleSimplicialSpace.{u} (m + 2)} {t : P'.Obj} {q : W'.Obj}
  {a : A'.Obj} {k : K'.Obj} {l : L'.Obj}
  {g₃ g₁ : P' ⟶ W'} {w₁ : W' ⟶ A'} {w₂ : W' ⟶ L'} {c : P' ⟶ K'} {d₂ d₀ : K' ⟶ L'}

/-- Two readings of a square of maps agree. -/
theorem pushArrow_square {g : P' ⟶ W'} {d : K' ⟶ L'} (e : g ≫ w₂ = c ≫ d) (hg : objMap g t = q)
    (hw : objMap w₂ q = l) (hc : objMap c t = k) (hd : objMap d k = l) :
    pushArrow g hg ⋙ pushArrow w₂ hw = pushArrow c hc ⋙ pushArrow d hd :=
  (pushArrow_comp g hg w₂ hw (c ≫ d) (by subst hc hd; rfl) e).trans
    (pushArrow_comp c hc d hd (c ≫ d) _ rfl).symm

variable {D' : Type w'} [Category.{v'} D'] [MonoidalCategory D'] {G' : Type w} [Category.{v} G']
  [MonoidalCategory G'] (RA : EndReading A' a D') (RL : EndReading L' l G')

/-- An arrow and a chain of two read as a triple give an equivalence. -/
theorem isEquivalence_tripleValues [RA.realize.IsEquivalence] [RL.realize.IsEquivalence]
    (h₃ : objMap g₃ t = q) (h₁ : objMap g₁ t = q) (hw₁ : objMap w₁ q = a) (hw₂ : objMap w₂ q = l)
    (hc : objMap c t = k) (hd₂ : objMap d₂ k = l) (hd₀ : objMap d₀ k = l)
    (e₃ : g₃ ≫ w₂ = c ≫ d₂) (e₁ : g₁ ≫ w₂ = c ≫ d₀) (hs : IsPairSpan (g₃ ≫ w₁) c)
    (hd : IsPairSpan d₂ d₀) :
    (((((RA.pull w₁ hw₁).prod (RL.pull w₂ hw₂))).pull g₃ h₃).prod
      ((RL.pull w₂ hw₂).pull g₁ h₁)).realize.IsEquivalence :=
  isEquivalence_triple RA.realize RL.realize
    (pushArrow_comp g₃ h₃ w₁ hw₁ (g₃ ≫ w₁) (by subst h₃ hw₁; rfl) rfl)
    (pushArrow_square e₃ h₃ hw₂ hc hd₂) (pushArrow_square e₁ h₁ hw₂ hc hd₀)
    (isEquivalence_pushArrows hd k hd₂ hd₀) (isEquivalence_pushArrows hs t _ hc)

end Triples

attribute [local instance] prodFstMonoidal prodSndMonoidal constUnitMonoidal

section Projections

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (P Q : C × D)

/-- The first projection is strict. -/
theorem prodFst_μ : μ (CategoryTheory.Prod.fst C D) P Q = 𝟙 (P.1 ⊗ Q.1) :=
  rfl

/-- The second projection is strict. -/
theorem prodSnd_μ : μ (CategoryTheory.Prod.snd C D) P Q = 𝟙 (P.2 ⊗ Q.2) :=
  rfl

end Projections

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {u x : X.Obj} {f : (X.homSpace u x).Obj}
  {Φ : Type w'} [Category.{v'} Φ] [MonoidalCategory Φ] (E : EndComparisons (X.homSpace u x) f Φ)
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons X x B) (h : (ArrowOver u x).Obj) (hh : objMap (arrowOverFst u x) h = f)
  (hX : IsCompleteNFoldSegal X)

section Base

include hh in
/-- The first arrow at the base. -/
theorem objMap_witnessFirst_base :
    objMap (witnessFirst u x) (objMap (overWitness u x) h) = f :=
  (congrArg (fun g => objMap g h) (overWitness_comp_first u x)).trans hh

include hh in
/-- The composite at the base. -/
theorem objMap_witnessComposite_base :
    objMap (witnessComposite u x) (objMap (overWitness u x) h) = f :=
  (congrArg (fun g => objMap g h) (overWitness_comp_composite u x)).trans hh

/-- The chosen arrow at the base. -/
theorem objMap_witnessSecond_base :
    objMap (witnessSecond u x) (objMap (overWitness u x) h) = X.idHom x :=
  (congrArg (fun g => objMap g h) (overWitness_comp_second u x)).trans
    (objMap_spacePoint _ (objMap (toPoint (ArrowOver u x)) h))

/-- The chosen chain at the base. -/
theorem objMap_tripleChain_base :
    objMap (tripleChain u x) (objMap (overTriple u x) h) = idChain X x ⦋2⦌ :=
  (congrArg (fun g => objMap g h) (overTriple_comp_chain u x)).trans
    (objMap_spacePoint _ (objMap (toPoint (ArrowOver u x)) h))

/-- The faces carry the base of the triples to that of the witnesses. -/
theorem objMap_tripleWitness₁_base :
    objMap (tripleWitness₁ u x) (objMap (overTriple u x) h) = objMap (overWitness u x) h :=
  congrArg (fun g => objMap g h) (overTriple_comp_face₁ u x)

/-- The second face carries the base of the triples to that of the witnesses. -/
theorem objMap_tripleWitness₂_base :
    objMap (tripleWitness₂ u x) (objMap (overTriple u x) h) = objMap (overWitness u x) h :=
  congrArg (fun g => objMap g h) (overTriple_comp_face₂ u x)

/-- The third face carries the base of the triples to that of the witnesses. -/
theorem objMap_tripleWitness₃_base :
    objMap (tripleWitness₃ u x) (objMap (overTriple u x) h) = objMap (overWitness u x) h :=
  congrArg (fun g => objMap g h) (overTriple_comp_face₃ u x)

end Base

/-- The reading of the witnesses at their first arrow. -/
abbrev firstReading : EndReading (WitnessSpace u x) (objMap (overWitness u x) h) Φ :=
  E.toReading.pull (witnessFirst u x) (objMap_witnessFirst_base h hh)

/-- The reading of the witnesses at the chosen arrow. -/
abbrev secondReading : EndReading (WitnessSpace u x) (objMap (overWitness u x) h) B :=
  LC.toEndComparisons.toReading.pull (witnessSecond u x) (objMap_witnessSecond_base h)

/-- The reading of the witnesses as pairs. -/
abbrev sourceReading : EndReading (WitnessSpace u x) (objMap (overWitness u x) h) (Φ × B) :=
  (firstReading E h hh).prod (secondReading LC h)

/-- The reading of the witnesses at the composite. -/
abbrev compositeReading : EndReading (WitnessSpace u x) (objMap (overWitness u x) h) Φ :=
  E.toReading.pull (witnessComposite u x) (objMap_witnessComposite_base h hh)

include hX in
/-- The witnesses are read as pairs by an equivalence. -/
theorem isEquivalence_sourceReading : (sourceReading E LC h hh).realize.IsEquivalence := by
  have h₁ := isEquivalence_pushArrows (isPairSpan_witness u x hX) (objMap (overWitness u x) h)
    (objMap_witnessFirst_base h hh) (objMap_witnessSecond_base h)
  have : E.toReading.realize.IsEquivalence := E.isEquivalence
  have : LC.toEndComparisons.toReading.realize.IsEquivalence := LC.isEquivalence
  have : (E.toReading.realize.prod LC.toEndComparisons.toReading.realize).IsEquivalence :=
    (E.toReading.realize.asEquivalence.prod
      LC.toEndComparisons.toReading.realize.asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
    (pushArrow (witnessFirst u x) (objMap_witnessFirst_base h hh)).prod'
        (pushArrow (witnessSecond u x) (objMap_witnessSecond_base h)) ⋙
      E.toReading.realize.prod LC.toEndComparisons.toReading.realize ≅
    (sourceReading E LC h hh).realize)

/-- **The action of the loops at the target on the endomorphisms of an arrow.** -/
def loopAction : Φ × B ⥤ Φ :=
  haveI := isEquivalence_sourceReading E LC h hh hX
  EndReading.functor (sourceReading E LC h hh) (compositeReading E h hh)

/-- The action is monoidal. -/
@[implicit_reducible]
def loopActionMonoidal : (loopAction E LC h hh hX).Monoidal :=
  haveI := isEquivalence_sourceReading E LC h hh hX
  EndReading.functorMonoidal (sourceReading E LC h hh) (compositeReading E h hh)
    (isSegalChains _ (isCompleteNFoldSegal_witness u x hX))

attribute [local instance] loopActionMonoidal

/-- The action carries the pairs to the composites. -/
theorem isReadingFactor_loopAction :
    IsReadingFactor (sourceReading E LC h hh) (compositeReading E h hh)
      (loopAction E LC h hh hX) := by
  have := isEquivalence_sourceReading E LC h hh hX
  exact ⟨_, EndReading.isReadingMap_functor _ _
    (isSegalChains _ (isCompleteNFoldSegal_witness u x hX))⟩

/-- The endomorphisms of the arrow, read at the arrows with a contraction of their target. -/
abbrev overReading : EndReading (ArrowOver u x) h Φ :=
  E.toReading.pull (arrowOverFst u x) hh

include hX in
/-- They are read by an equivalence. -/
theorem isEquivalence_overReading : (overReading E h hh).realize.IsEquivalence := by
  have := isEquivalence_pushArrow (arrowOverFst u x) (isCompleteNFoldSegal_arrowOver u x hX).1
    (isCompleteNFoldSegal_homSpace hX u x) (isWeakEquivalence_arrowOverFst u x hX) h hh
  have : E.toReading.realize.IsEquivalence := E.isEquivalence
  change (pushArrow (arrowOverFst u x) hh ⋙ E.toReading.realize).IsEquivalence
  infer_instance

/-- Composition with the identity of the target. -/
abbrev unitInsertion : Φ ⥤ Φ × B :=
  (𝟭 Φ).prod' ((Functor.const Φ).obj (𝟙_ B))

/-- The arrows with a contraction of their target are composed with the unit. -/
theorem isReadingFactor_unitInsertion :
    IsReadingFactor (overReading E h hh)
      ((sourceReading E LC h hh).pull (overWitness u x) rfl) (unitInsertion (Φ := Φ) (B := B)) := by
  refine IsReadingFactor.trans_target (IsReadingFactor.prod'
    ((IsReadingFactor.id (overReading E h hh)).trans_target
      (IsReadingFactor.pull_comp (overWitness u x) rfl (witnessFirst u x)
        (objMap_witnessFirst_base h hh) hh (overWitness_comp_first u x) E.toReading).symm)
    ?_) (IsReadingFactor.pull_prod _ _ _ _)
  let T : NUpleSimplicialSpace.{u} (n + 2) :=
    (Functor.const (Fin (n + 2) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})
  let p : T.Obj := objMap (toPoint (ArrowOver u x)) h
  have hT : ∀ K, Nonempty (IsTerminal (T.obj K)) := fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have hH := nonempty_isTerminal_homSpace_obj T hT p p
  have : Subsingleton (hoCat (T.homSpace p p)) := hoCat.subsingleton_of_isTerminal _ hH
  have : ∀ s t : hoCat (T.homSpace p p), Subsingleton (s ⟶ t) :=
    hoCat.subsingleton_hom_of_isTerminal _ hH
  have : Subsingleton (hoCat (endChainSpace T p ⦋0⦌)) :=
    hoCat.subsingleton_of_isTerminal _ (nonempty_isTerminal_endChainSpace hT p _)
  have : Subsingleton (hoCat (endChainSpace T p ⦋2⦌)) :=
    hoCat.subsingleton_of_isTerminal _ (nonempty_isTerminal_endChainSpace hT p _)
  have hp : objMap (spacePoint (X.homSpace x x) (X.idHom x)) p = X.idHom x := objMap_spacePoint _ _
  exact (IsReadingFactor.const
    (LC.toEndComparisons.toReading.pull (spacePoint (X.homSpace x x) (X.idHom x)) hp)
    (overReading E h hh) (toPoint (ArrowOver u x)) rfl).trans_target
      (IsReadingFactor.pull_eq (overWitness u x) rfl rfl hp (overWitness_comp_second u x)
        LC.toEndComparisons.toReading).symm

/-- Acting by the unit does nothing. -/
theorem exists_loopAction_unitor :
    ∃ θ : unitInsertion ⋙ loopAction E LC h hh hX ≅ 𝟭 Φ, NatTrans.IsMonoidal θ.hom := by
  have := isEquivalence_overReading E h hh hX
  refine IsReadingFactor.exists_iso (isSegalChains _ (isCompleteNFoldSegal_arrowOver u x hX))
    (((isReadingFactor_unitInsertion E LC h hh).comp
      ((isReadingFactor_loopAction E LC h hh hX).pull (overWitness u x) rfl)).trans_target
        (IsReadingFactor.pull_comp (overWitness u x) rfl (witnessComposite u x)
          (objMap_witnessComposite_base h hh) hh (overWitness_comp_composite u x) E.toReading))
    (IsReadingFactor.id _)

/-- The triples read as an arrow and two loops. -/
abbrev tripleReading :
    EndReading (TripleWitness u x) (objMap (overTriple u x) h) ((Φ × B) × B) :=
  ((sourceReading E LC h hh).pull (tripleWitness₃ u x) (objMap_tripleWitness₃_base h)).prod
    ((secondReading LC h).pull (tripleWitness₁ u x) (objMap_tripleWitness₁_base h))

include hX in
/-- The triples are read by an equivalence. -/
theorem isEquivalence_tripleReading : (tripleReading E LC h hh).realize.IsEquivalence :=
  haveI : E.toReading.realize.IsEquivalence := E.isEquivalence
  haveI : LC.toEndComparisons.toReading.realize.IsEquivalence := LC.isEquivalence
  isEquivalence_tripleValues E.toReading LC.toEndComparisons.toReading
    (objMap_tripleWitness₃_base h) (objMap_tripleWitness₁_base h) (objMap_witnessFirst_base h hh)
    (objMap_witnessSecond_base h) (objMap_tripleChain_base h) (objMap_chainEdge_idChain x _)
    (objMap_chainEdge_idChain x _) (tripleWitness₃_second u x) (tripleWitness₁_second u x)
    (isPairSpan_triple u x hX) (isPairSpan_chainEdges hX x)

/-- Acting twice. -/
abbrev actTwice : (Φ × B) × B ⥤ Φ :=
  (CategoryTheory.Prod.fst (Φ × B) B ⋙ loopAction E LC h hh hX).prod'
      (CategoryTheory.Prod.snd (Φ × B) B) ⋙ loopAction E LC h hh hX

/-- Acting by the product. -/
abbrev actProduct : (Φ × B) × B ⥤ Φ :=
  (CategoryTheory.Prod.fst (Φ × B) B ⋙ CategoryTheory.Prod.fst Φ B).prod'
      ((CategoryTheory.Prod.fst (Φ × B) B ⋙ CategoryTheory.Prod.snd Φ B).prod'
        (CategoryTheory.Prod.snd (Φ × B) B) ⋙ tensor B) ⋙ loopAction E LC h hh hX

/-- On triples acting twice is composition of all three. -/
theorem isReadingFactor_actTwice :
    IsReadingFactor (tripleReading E LC h hh)
      ((compositeReading E h hh).pull (tripleWitness₁ u x) (objMap_tripleWitness₁_base h))
      (actTwice E LC h hh hX) := by
  have hN := isReadingFactor_loopAction E LC h hh hX
  refine IsReadingFactor.comp (IsReadingFactor.trans_target
    (IsReadingFactor.prod' (R := (firstReading E h hh).pull (tripleWitness₁ u x)
        (objMap_tripleWitness₁_base h)) ?_ (IsReadingFactor.snd _ _))
    (IsReadingFactor.pull_prod _ _ _ _)) (hN.pull _ _)
  exact ((IsReadingFactor.fst _ _).comp (hN.pull _ _)).trans_target
    (IsReadingFactor.pull_eq _ _ _ _ (tripleWitness_left u x) E.toReading)

/-- On triples acting by the product is composition of all three. -/
theorem isReadingFactor_actProduct :
    IsReadingFactor (tripleReading E LC h hh)
      ((compositeReading E h hh).pull (tripleWitness₁ u x) (objMap_tripleWitness₁_base h))
      (actProduct E LC h hh hX) := by
  have hN := isReadingFactor_loopAction E LC h hh hX
  refine IsReadingFactor.trans_target (R := (compositeReading E h hh).pull (tripleWitness₂ u x)
    (objMap_tripleWitness₂_base h)) (IsReadingFactor.comp (IsReadingFactor.trans_target
      (IsReadingFactor.prod'
        (R := (firstReading E h hh).pull (tripleWitness₂ u x) (objMap_tripleWitness₂_base h))
        (R₂ := (secondReading LC h).pull (tripleWitness₂ u x) (objMap_tripleWitness₂_base h))
        ?_ ?_)
      (IsReadingFactor.pull_prod _ _ _ _)) (hN.pull _ _))
    (IsReadingFactor.pull_eq _ _ _ _ (tripleWitness_total u x).symm E.toReading)
  · exact ((IsReadingFactor.fst _ _).comp
      ((IsReadingFactor.fst (firstReading E h hh) (secondReading LC h)).pull _ _)).trans_target
        (IsReadingFactor.pull_eq _ _ _ _ (tripleWitness_first u x) E.toReading)
  · refine IsReadingFactor.trans_target
      (R := (edgeReading LC (SimplexCategory.δ (1 : Fin 3))).pull (tripleChain u x)
        (objMap_tripleChain_base h)) ?_
      (IsReadingFactor.pull_eq _ _ _ _ (tripleWitness₂_second u x)
        LC.toEndComparisons.toReading).symm
    refine IsReadingFactor.comp (IsReadingFactor.trans_target
      (IsReadingFactor.prod'
        (R := (edgeReading LC (SimplexCategory.δ (2 : Fin 3))).pull (tripleChain u x)
          (objMap_tripleChain_base h))
        (R₂ := (edgeReading LC (SimplexCategory.δ (0 : Fin 3))).pull (tripleChain u x)
          (objMap_tripleChain_base h)) ?_ ?_)
      (IsReadingFactor.pull_prod _ _ _ _))
      (IsReadingFactor.pull _ _ ⟨_, isReadingMap_horizontal LC⟩)
    · exact ((IsReadingFactor.fst _ _).comp
        ((IsReadingFactor.snd (firstReading E h hh) (secondReading LC h)).pull _ _)).trans_target
          (IsReadingFactor.pull_eq _ _ _ _ (tripleWitness₃_second u x)
            LC.toEndComparisons.toReading)
    · exact (IsReadingFactor.snd _ _).trans_target
        (IsReadingFactor.pull_eq _ _ _ _ (tripleWitness₁_second u x)
          LC.toEndComparisons.toReading)

/-- Acting twice is acting by the product. -/
theorem exists_loopAction_assoc :
    ∃ θ : actTwice E LC h hh hX ≅ actProduct E LC h hh hX, NatTrans.IsMonoidal θ.hom := by
  have := isEquivalence_tripleReading E LC h hh hX
  exact IsReadingFactor.exists_iso (isSegalChains _ (isCompleteNFoldSegal_triple u x hX))
    (isReadingFactor_actTwice E LC h hh hX) (isReadingFactor_actProduct E LC h hh hX)

/-- **The action is unital and associative.** -/
theorem exists_actionAssociator_loopAction :
    Nonempty (ActionAssociator (loopAction E LC h hh hX)) := by
  obtain ⟨θ, hθ⟩ := exists_loopAction_unitor E LC h hh hX
  obtain ⟨τ, hτ⟩ := exists_loopAction_assoc E LC h hh hX
  refine ⟨{
    unitor := fun φ => θ.app φ
    unitor_natural := fun f => θ.hom.naturality f
    unitor_tensor := fun φ ψ => ?_
    unitor_unit := ?_
    assoc := fun φ w z => τ.app ((φ, w), z)
    assoc_natural := fun f g h => τ.hom.naturality (Prod.mkHom (Prod.mkHom f g) h)
    assoc_tensor := fun φ φ' w w' z z' => ?_ }⟩
  · have e := hθ.tensor φ ψ
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.LaxMonoidal.id_μ,
      Category.comp_id] at e
    refine Eq.trans ?_ e
    refine congrArg (μ (loopAction E LC h hh hX) _ _ ≫ ·) (congrArg (· ≫ _) (congrArg _ ?_))
    exact Prod.ext (by simp) (by simp; rfl)
  · have e := hθ.unit
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, Functor.LaxMonoidal.id_ε] at e
    rw [show ε (unitInsertion (Φ := Φ) (B := B)) = 𝟙 _ from Prod.ext (by simp) (by simp; rfl),
      CategoryTheory.Functor.map_id, Category.id_comp] at e
    exact e
  · have e := hτ.tensor ((φ, w), z) ((φ', w'), z')
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at e
    refine Eq.trans ?_ (e.trans ?_)
    · refine congrArg (μ (loopAction E LC h hh hX) _ _ ≫ ·) (congrArg (· ≫ _) (congrArg _ ?_))
      refine Prod.ext ?_ (by simp [prodSnd_μ])
      simp [Prod.mkHom, prodFst_μ]
      exact (Category.comp_id _).symm.trans
        (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)
    · refine congrArg ((τ.hom.app _ ⊗ₘ τ.hom.app _) ≫ ·)
        (congrArg (μ (loopAction E LC h hh hX) _ _ ≫ ·) (congrArg _ ?_))
      exact Prod.ext (by simp [Prod.mkHom, prodFst_μ]) (by simp [Prod.mkHom, prodFst_μ, prodSnd_μ])

end HigherFusion

end

end FurtherTheory.FusionLoops
