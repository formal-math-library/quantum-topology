import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Segal
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredMonoidal
import Canon.Lemmas.InfinityCat.ModuleCategory.ModuleSegal

/-!
# The left-tensored infinity-category over `N(Δᵒᵖ)` of one over the operad

Let `q : M^⊗ ⟶ LM^⊗` be a left-tensored infinity-category.  Then the map `M^⊛ ⟶ C^⊛` that takes the
ends of inert edges exhibits the infinity-category of its modules as left tensored over `C^⊛`
(Lurie, *Higher algebra*, Notation 4.2.2.17).  An inert edge over the morphism that forgets the
module of `(a, …, a, m)` is determined by its start, that is by its end and the module.

## Main results

* `InfinityCat.isLeftTensored_operadicTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory.AssociativeCut (simplexIso)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat

namespace LinearFunctors

/-- The inclusion of the last vertex selects the module. -/
theorem lcut_map_const_fibre (n : ℕ) (j : Fin 1) :
    (lcut.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op).toAss.fibre j = [Fin.last n] := by
  have h : LCut.rightCone.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) =
      SimplexCategory.mkOfSucc (n := n + 1) (Fin.last n) := by
    ext i : 3
    fin_cases i <;> rfl
  refine Eq.trans ?_ (cutFunctor_mkOfSucc_fibre (n := ⦋n + 1⦌) (Fin.last n) j)
  rw [← h]
  rfl

/-- The values of the inverse of an isomorphism. -/
theorem inv_app_eq {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] {n : SimplexCategoryᵒᵖ} {x : X.obj n}
    {y : Y.obj n} (h : f.app n x = y) : (inv f).app n y = x := by
  rw [← h, ← NatTrans.comp_app_apply, IsIso.hom_inv_id]
  rfl

/-- The morphism at `[n]` that forgets the module. -/
theorem edgeAt_gammaArrows (n : ℕ) : (coCartesianArrowsOver.edgeAt gammaArrows.{u}
    ((inv (asSmallDown.{u} ≫ simplexIso.inv)).app _ (NDelta.pt fun _ => ⦋n⦌))).edge =
      (nerve.edgeMk (x := ULift.up.{u} (LM.tuple n)) (y := ULift.up ⟨n, fun _ => .a⟩)
        (ULift.upFunctor.map (LCut.gammaApp n))).edge := by
  have h : (inv (asSmallDown.{u} ≫ simplexIso.inv)).app _ (NDelta.pt fun _ => ⦋n⦌) =
      ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌)) := inv_app_eq _ (ComposableArrows.ext₀ rfl)
  change ihomEdge _ = _
  rw [h, gammaArrows_eq]
  exact (ihomEdge_ihomMap _ _).trans ((congrArg _ (ihomEdge_lcutGammaNerve _)).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The starts of these morphisms, at the inclusion of the last vertex. -/
theorem gammaArrows_lastVertexEdge (n : ℕ) :
    (((NDelta.lastVertexEdge n).map (inv (asSmallDown.{u} ≫ simplexIso.inv))).map
      (gammaArrows ≫ arrowEnd _ 0)).edge =
      (nerve.edgeMk (x := ULift.up.{u} (LM.tuple n)) (y := ULift.up (LM.tuple 0))
        (ULift.upFunctor.map (lcut.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op))).edge := by
  have h : (inv (asSmallDown.{u} ≫ simplexIso.inv)).app _ (NDelta.lastVertexEdge n).edge =
      ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op) :=
    inv_app_eq _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [Edge.map_edge, Edge.map_edge, h, gammaArrows, curry_arrowEnd]
  exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id (obj := LM) _).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

end LinearFunctors

open LinearFunctors

variable {M : SSet.{u}} {q : M ⟶ lmNerve.{u}} (hq : SSet.IsLeftTensored q)

include hq

/-- An object of `M^⊗` over `(a, …, a, m)` is determined by its part over `(a, …, a)` and by its
module. -/
theorem LinearFunctors.isEquivalence_lift_gamma {n : ℕ} {v v' v'' : (nerve (ULift.{u} LM)) _⦋0⦌}
    {g : Edge v v'} {l : Edge v v''}
    (hg : g.edge = (nerve.edgeMk (x := ULift.up.{u} (LM.tuple n)) (y := ULift.up ⟨n, fun _ => .a⟩)
      (ULift.upFunctor.map (LCut.gammaApp n))).edge)
    (hl : l.edge = (nerve.edgeMk (x := ULift.up.{u} (LM.tuple n)) (y := ULift.up (LM.tuple 0))
      (ULift.upFunctor.map (lcut.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op))).edge)
    {G : (fibre (q ≫ lmNerveIso.hom) v : SSet.{u}) ⟶ fibre (q ≫ lmNerveIso.hom) v'}
    {H : (fibre (q ≫ lmNerveIso.hom) v : SSet.{u}) ⟶ fibre (q ≫ lmNerveIso.hom) v''}
    (hG : IsAssociatedFunctor (q ≫ lmNerveIso.hom) g G)
    (hH : IsAssociatedFunctor (q ≫ lmNerveIso.hom) l H) : IsEquivalence (lift G H) := by
  have hp := ComplementaryLemmas.TensorFunctor.isCoCartesianFibration
    (LeftModuleApproximation.isOMonoidal hq)
  have := hp.1
  have := quasicategory_fibre (q ≫ lmNerveIso.hom) v''
  obtain rfl := (g.src_eq.symm.trans (congrArg _ hg)).trans (Edge.src_eq _)
  obtain rfl := (g.tgt_eq.symm.trans (congrArg _ hg)).trans (Edge.tgt_eq _)
  obtain rfl := (l.tgt_eq.symm.trans (congrArg _ hl)).trans (Edge.tgt_eq _)
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hl
  let y : ULift.{u} LM := ULift.up ⟨n, fun _ => .a⟩
  let c := LeftModuleApproximation.component y
  choose K hK using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (c i))
  choose L hL using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (ULift.upFunctor.map (LCut.gammaApp n) ≫ c i))
  have hKE := LeftModuleApproximation.isEquivalence_pi_lift hq (Equiv.refl (Fin n)) c
    (fun _ => rfl) (fun _ _ => rfl) hK
  -- the points of `(a, …, a, m)`, with the module as the last one
  let z : Option (Fin n) → ULift.{u} LM := fun o => match o with
    | none => ULift.up (LM.tuple 0)
    | some i => ULift.up (LM.ofColor (y.down.col i))
  let a : ∀ o, ULift.up (LM.tuple n) ⟶ z o := fun o => match o with
    | none => ULift.upFunctor.map (lcut.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op)
    | some i => ULift.upFunctor.map (LCut.gammaApp n) ≫ c i
  let F : ∀ o, (fibre (q ≫ lmNerveIso.hom) (nerveEquiv.symm (ULift.up (LM.tuple n))) : SSet.{u}) ⟶
      fibre (q ≫ lmNerveIso.hom) (nerveEquiv.symm (z o)) := fun o => match o with
    | none => H
    | some i => L i
  have ha : ∀ o j, (ULift.downFunctor.map (a o)).toAss.fibre j = [finSuccEquivLast.symm o] :=
    fun o j => by
      cases o with
      | none => exact lcut_map_const_fibre n j
      | some i =>
        rw [finSuccEquivLast_symm_some]
        exact List.flatMap_singleton _ _
  have hE := IsLeftModuleObject.isEquivalence_lift_of_option F
    (LeftModuleApproximation.isEquivalence_pi_lift hq (y := ULift.up (LM.tuple n))
      finSuccEquivLast.symm a (fun o => by cases o <;> rfl) ha fun o => by
        cases o with
        | none => exact hH
        | some i => exact hL i)
  obtain ⟨-, _, -⟩ := id hKE
  refine (LanglandsTheory.isEquivalence_tensorHom hKE (isEquivalence_of_isIso (𝟙 _))).of_comp_right
    (hE.of_areNaturallyEquivalent ?_)
  have hpi : (Pi.lift fun i => G ≫ K i) = G ≫ Pi.lift K := Pi.hom_ext _ _ fun i => by simp
  rw [lift_map, Category.comp_id, ← hpi]
  exact (AreNaturallyEquivalent.pi_lift fun i =>
    hG.areNaturallyEquivalent_comp hp rfl (hK i) (hL i)).symm.lift_left _

/-- **The Segal condition**: an object of `M^⊛` over `[n]` is determined by its end and by its
module. -/
theorem LinearFunctors.exists_isEquivalence_lift_operadicTensored (n : ℕ) :
    ∃ F : (fibre (operadicTensored q ≫ operadicMonoidal q) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        tensoredUnderlying (operadicMonoidal q) (operadicTensored q),
      IsAssociatedFunctor (operadicTensored q ≫ operadicMonoidal q) (NDelta.lastVertexEdge n) F ∧
        IsEquivalence (lift (fibreMap (operadicTensored q) rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
          F) := by
  have hp := ComplementaryLemmas.TensorFunctor.isCoCartesianFibration
    (LeftModuleApproximation.isOMonoidal hq)
  let b := inv (asSmallDown.{u} ≫ simplexIso.inv)
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋n⦌
  let e := (NDelta.lastVertexEdge n).map b
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (coCartesianArrowsOver.edgeAt gammaArrows (b.app _ s))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (e.map (gammaArrows ≫ arrowEnd _ 0))
  obtain ⟨F, hF, hE⟩ := coCartesianArrowsOver.exists_isEquivalence_lift_finishAt hp e hG hH
    (isEquivalence_lift_gamma hq (edgeAt_gammaArrows n) (gammaArrows_lastVertexEdge n) hG hH)
  refine ⟨_, hF.of_isPullback (isPullback_arrowsIso_inv q) (NDelta.lastVertexEdge n), ?_⟩
  have sq : IsPullback (pullback.fst (lmAlgebraProj q) cutNerve ≫ pullback.fst q assToLM)
      (operadicMonoidal q) (q ≫ lmNerveIso.hom) (b ≫ gammaArrows ≫ arrowEnd _ 1) :=
    (isPullback_operadicMonoidal q).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) lmNerveIso
      (by simp) (by simp) (by simp) (by simp [b, gammaArrows_arrowEnd])
  let Φ := fibreIsoOfIsPullback (isPullback_arrowsIso_inv q)
  obtain ⟨Ψ, hΨ⟩ := exists_fibre_iso_of_isPullback sq
    (s := s) (v := (gammaArrows ≫ arrowEnd _ 1).app _ (b.app _ s)) rfl
  have hΦ : (Φ s).hom ≫ coCartesianArrowsOver.finishAt _ gammaArrows _ =
      fibreMap (operadicTensored q) rfl s ≫ Ψ.hom := by
    rw [← cancel_mono (fibre (q ≫ lmNerveIso.hom) _).ι, Category.assoc, Category.assoc, hΨ,
      fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, operadicTensored_fst,
      ← naturalToArrows_arrow]
    refine (congrArg ((Φ _).hom ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    rw [← Category.assoc, fibreIsoOfIsPullback_hom_ι]
    simp only [Category.assoc]
    rfl
  have h := hE.iso_comp_iso (Φ s) (Ψ.symm ⊗ᵢ (Φ (NDelta.pt fun _ => ⦋0⦌)).symm)
  rwa [tensorIso_hom, lift_map, comp_lift, ← Category.assoc, hΦ, Category.assoc, Iso.symm_hom,
    Iso.hom_inv_id, Category.comp_id] at h

/-- **The left-tensored infinity-category over `N(Δᵒᵖ)`.**  The ends of the inert edges that forget
the module exhibit the modules as left tensored over the monoidal infinity-category `C^⊛`. -/
theorem isLeftTensored_operadicTensored :
    IsLeftTensored (operadicMonoidal q) (operadicTensored q) := by
  have hc := (ComplementaryLemmas.isCocartesianFibration_iff _).1 hq.1
  exact ⟨isDeltaMonoidal_operadicMonoidal hq, isIsofibration_operadicTensored hc,
    isCoCartesianFibration_operadicTensored hc, fun _ => isCoCartesianEdge_operadicTensored hc,
    exists_isEquivalence_lift_operadicTensored hq⟩

end InfinityCat
