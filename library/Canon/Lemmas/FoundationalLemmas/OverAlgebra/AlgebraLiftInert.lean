import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.OverAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.NerveHornUnique

/-!
# The lift of an algebra is a map of operads

For a fibration of ∞-operads `q : C^⊗ → BM^⊗` and an algebra `A` in `C₋` the map
`A' : RM^⊗ → Alg(C₋)^⊗` sends inert edges to inert edges: their components are inert in `C^⊗`,
hence coCartesian over `BM^⊗`, and pointwise coCartesian transformations are coCartesian.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable {C : SSet.{u}} {q : C ⟶ bmNerve.{u}}

/-- Over an inner fibration, an edge of `C^⊗` inert over pointed sets with inert image in `BM^⊗`
is coCartesian over `BM^⊗`. -/
theorem isCoCartesianEdge_of_isInertOver [InnerFibration q] {e : C _⦋1⦌}
    (he : IsInertOver (q ≫ bmProj) e) (hb : IsInertOver bmProj (q.app _ e)) :
    InfinityCat.IsCoCartesianEdge q e := by
  have key : ∀ {X S : SSet.{u}} {p : X ⟶ S} {f : X _⦋1⦌}, IsCocartesianEdge p f →
      InfinityCat.IsCoCartesianEdge p f := fun {X S p f} h n σ₀ τ w hf => by
    obtain ⟨⟨l⟩⟩ := h n σ₀ τ hf ⟨w⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  exact (key he.2).of_comp inferInstance (key hb.2)

variable (q) (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)

/-- The transformation of an edge under `A'` is coCartesian among functors. -/
theorem isCoCartesianEdge_algebraRightModuleLift_fst [InnerFibration q]
    (hq : ∀ e, IsInertOver (q ≫ bmProj) e → IsInertOver bmProj (q.app _ e))
    (e : rmNerve.{u} _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge ((ihom assNerve.{u}).map q)
      ((algebraRightModuleLift q A ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _).app _ e) := by
  refine InfinityCat.isCoCartesianEdge_ihom_map (p := q) inferInstance _ fun k => ?_
  have h := algebraRightModuleLift_inert q A e k
  refine cast (congrArg (InfinityCat.IsCoCartesianEdge q) ?_)
    (isCoCartesianEdge_of_isInertOver h (hq _ h))
  rw [natTransComponent, yonedaEquiv_comp, MonoidalClosed.uncurry_eq, NatTrans.comp_app_apply]
  refine congrArg (((ihom.ev assNerve.{u}).app C).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => assNerve.{u}.map r.op k) (Subsingleton.elim _ _)
  · exact (show SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((algebraRightModuleLift q A ≫
      (minusAlgebraOperad q).ι ≫ pullback.fst _ _).app (op ⦋1⦌) e)) = _ from
        Equiv.apply_symm_apply _ _)

/-- An edge of `Alg(C₋)^⊗` with coCartesian transformation is coCartesian over `RM^⊗`. -/
theorem isCoCartesianEdge_minusAlgebras (f : (minusAlgebraOperad q : SSet.{u}) _⦋1⦌)
    (hf : InfinityCat.IsCoCartesianEdge ((ihom assNerve.{u}).map q)
      (((minusAlgebraOperad q).ι ≫ pullback.fst _ _).app _ f)) :
    InfinityCat.IsCoCartesianEdge (relativeAlgebraOperad.proj minusBifunctor q assProj bmProj) f := by
  intro n σ₀ τ w h₁
  obtain ⟨σ, hσ, hσq⟩ := hf n (σ₀ ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _)
    (τ ≫ curry minusBifunctor) (by
      rw [← Category.assoc Λ[n + 2, 0].ι, ← w, relativeAlgebraOperad.proj]
      simp only [Category.assoc, pullback.condition]) (by rw [← h₁]; rfl)
  set l : Δ[n + 2] ⟶ relativeAlgebraFamily minusBifunctor q := pullback.lift σ τ hσq with hl
  have hhorn : Λ[n + 2, 0].ι ≫ l = σ₀ ≫ (minusAlgebraOperad q).ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [hl, Category.assoc, pullback.lift_fst, hσ, Category.assoc]
    · rw [hl, Category.assoc, pullback.lift_snd, ← w, relativeAlgebraOperad.proj, Category.assoc]
  have hle : Subcomplex.range l ≤ minusAlgebraOperad q :=
    SSet.OverAlgebra.range_le_largestWith_zero _ fun x => by
      have hx : x ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]
        trivial
      have h : l.app _ x = (minusAlgebraOperad q).ι.app _ (σ₀.app _ ⟨x, hx⟩) :=
        congrArg (fun φ : (Λ[n + 2, 0] : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) ⟨x, hx⟩) hhorn
      rw [h]
      exact SSet.OverAlgebra.of_mem_largestWith_zero (σ₀.app _ ⟨x, hx⟩).2
  refine ⟨Subcomplex.lift l hle, ?_, ?_⟩
  · exact (cancel_mono (minusAlgebraOperad q).ι).1 (by
      rw [Category.assoc, Subcomplex.lift_ι, hhorn])
  · rw [relativeAlgebraOperad.proj, Subcomplex.lift_ι_assoc, hl, pullback.lift_snd]

/-- `A'` is a map of ∞-operads: for a fibration of ∞-operads `q` it sends inert edges of `RM^⊗`
to inert edges of `Alg(C₋)^⊗`. -/
theorem isInertOver_algebraRightModuleLift (hq : IsFibrationOfOperads bmProj q)
    (e : rmNerve.{u} _⦋1⦌) (he : IsInertOver rmProj e) :
    IsInertOver (relativeAlgebraOperad.proj minusBifunctor q assProj bmProj ≫ rmProj)
      ((algebraRightModuleLift q A).app _ e) := by
  have : InnerFibration q := ⟨hq.1.1⟩
  have hv : (relativeAlgebraOperad.proj minusBifunctor q assProj bmProj).app _
      ((algebraRightModuleLift q A).app _ e) = e :=
    congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app (op ⦋1⦌) e)
      (algebraRightModuleLift_proj q A)
  have hc : InfinityCat.IsCoCartesianEdge rmProj e := fun n σ₀ τ w h => by
    obtain ⟨⟨l⟩⟩ := he.2 n σ₀ τ h ⟨w⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  have h := (isCoCartesianEdge_minusAlgebras q _
    (isCoCartesianEdge_algebraRightModuleLift_fst q A hq.2.2.1 e)).comp_of_app
      (q := rmProj) (cast (congrArg (InfinityCat.IsCoCartesianEdge rmProj) hv.symm) hc)
  refine ⟨?_, fun n σ₀ τ h₁ sq => ?_⟩
  · change FinPointed.inert (rmProj.app _ ((relativeAlgebraOperad.proj _ _ _ _).app _ _)).down.hom
    rw [hv]
    exact he.1
  · obtain ⟨l, hl, hlp⟩ := h n σ₀ τ sq.w h₁
    exact ⟨⟨⟨l, hl, hlp⟩⟩⟩

end FoundationalLemmas.OverAlgebra

end
