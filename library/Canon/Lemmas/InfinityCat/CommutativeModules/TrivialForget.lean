import Canon.Lemmas.FurtherTheory.LocallyCoCartesian.BaseChange
import Canon.Lemmas.InfinityCat.CommutativeModules.AdmissibleExistence
import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianProj
import Canon.Lemmas.InfinityCat.CommutativeModules.ForgetOperadMap
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.InitialFamilyExtension

/-!
# Modules over a trivial algebra

A commutative algebra is trivial if it carries all maps of pointed finite sets to coCartesian edges.
The forgetful map of the modules over a trivial algebra keeps all coCartesian edges: it is symmetric
monoidal (compare Lurie, *Higher algebra*, Proposition 3.4.2.1).

## Main results

* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_forget_of_isTrivial`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The null maps over a constant edge of algebras have the values of the algebra. -/
theorem algebraPart_const (σ : ComposableArrows FinPtd.{u} 1) :
    SemiInertOver.algebraPart (SSet.yonedaEquiv.symm
      ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A)) =
        SemiInertOver.target σ ≫ algebraSection q A := by
  rw [show SSet.yonedaEquiv.symm ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A) =
    SSet.const A from SSet.yonedaEquiv.symm_apply_eq.2 (congrArg (fun φ =>
      (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map (Quiver.Hom.op φ) A)
        (Subsingleton.elim _ _))]
  rfl

variable [hq : IsSymmetricMonoidal q]
  (hA : ∀ g, IsCoCartesianEdge q ((algebraSection q A).app (op ⦋1⦌) g))
include hA

/-- Over a trivial algebra, every map of pointed finite sets has a lift of coCartesian edges. -/
theorem exists_edge_of_isTrivial {x : (commutativeModules q) _⦋0⦌}
    (hx : (commutativeModules.toAlgebras q).app _ x = A) (σ : ComposableArrows FinPtd.{u} 1)
    (hσ : NFin.{u}.δ 1 σ = (commutativeModules.toFinPointed q).app _ x) :
    ∃ e : (commutativeModules q) _⦋1⦌, (commutativeModules q).δ 1 e = x ∧
      (commutativeModules.toAlgebras q).app _ e =
        (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A ∧
      ∃ he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm σ,
        ∀ g, IsCoCartesianEdge q ((CommutativeModuleSimplex.toNerve e he).app (op ⦋1⦌) g) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine commutativeModules.exists_edge_of_extension x _ σ ?_ hσ
    (P := fun G => ∀ g, IsCoCartesianEdge q (G.app (op ⦋1⦌) g)) fun H hHq hi hn => ?_
  · exact (δ_comp_σ_succ_apply 0 _).trans hx.symm
  obtain ⟨G, hGH, hGq, hG⟩ := exists_coCartesian_family_of_isInitial hq.isCoCartesianFibration
    (SemiInertOver.isInitialStart σ) _ (Or.inl rfl) H (SemiInertOver.target σ) hHq
    (SemiInertOver.isCoCartesianEdge_initialPart σ hHq hi fun a b g ha hb => by
      rw [hn _ (nerve.edgeMk g).edge (by
        intro i
        fin_cases i
        exacts [ha, hb]), algebraPart_const]
      exact hA _)
  exact ⟨G, ⟨hGq, fun _ _ _ _ _ => hG _⟩, hG, hGH⟩

/-- **Over a trivial algebra the forgetful map keeps coCartesian edges.** -/
theorem isCoCartesianEdge_forget_of_isTrivial (hp : IsCoCartesianFibration (proj q A))
    {e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (proj q A) e) :
    IsCoCartesianEdge q
      (((commutativeModulesOver q A).ι ≫ commutativeModules.forget q).app _ e) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let σ : ComposableArrows FinPtd.{u} 1 := (proj q A).app _ e
  obtain ⟨w, hws, hwA, hw, hwc⟩ := exists_edge_of_isTrivial hA
    (x := ((commutativeModulesOver q A : SSet.{u}).δ 1 e).1) (by
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff A _).1
        ((commutativeModulesOver q A : SSet.{u}).δ 1 e).2
      rw [← hf, Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]) σ
    (δ_naturality_apply (proj q A) 1 e).symm
  let w' : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌ := ⟨w, edge_mem_commutativeModulesOver hwA⟩
  have hwσ : (proj q A).app _ w' = σ :=
    (congrArg SSet.yonedaEquiv hw).trans (Equiv.apply_symm_apply _ _)
  refine IsCoCartesianEdge.app_of_same_source hp.1 ‹_› _ he (w := w') ?_ (Subtype.ext hws.symm)
    hwσ ?_
  · rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp,
      FurtherTheory.LocallyCoCartesian.iff_of_isPullback (isPullback_proj q A),
      FurtherTheory.LocallyCoCartesian.iff_fillsHornsOverEdge]
    exact commutativeModules.fillsHornsOverEdge_of_isTransport _
      (fun _ hF => ⟨LabelledSemiInert.isRightKanExtension_isPure hF,
        LabelledSemiInert.isRightKanExtension_initialPart hF⟩)
      (fun _ => LabelledSemiInert.exists_isAdmissible)
      ((commutativeModules.isTransport_toNerve_iff w hw).1
        (LabelledSemiInert.isTransport_of_isCoCartesianEdge hwc))
  · obtain ⟨z, -, hz⟩ := CommutativeModuleSimplex.exists_toNerve_eq w hw
      (commutativeModules.diagonalPoint w)
    exact (congrArg (IsCoCartesianEdge q) hz).mpr (hwc z)

end InfinityCat.commutativeModulesOver
