import Canon.InfinityCat.MonoidalFunctorModule
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration

/-!
# Objects of a monoidal infinity-category, as tensored over another one

An object of `A`, a coCartesian edge of `B` that ends at its image and forgets a last vertex:
these are the objects of `B` as tensored over `A`.  A functor associated to an edge of the base
pushes the marked source forward.

## Main results

* `FurtherTheory.ModuleObjects.exists_vertex`
* `FurtherTheory.ModuleObjects.exists_source_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.ModuleObjects

open InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The marked source lies over the base with a last vertex added. -/
theorem source_comp (hf : f ≫ q = p) : leftModuleOfFunctor.source q f ≫ q =
    (leftModuleOfFunctor.toAlgebra q f ≫ p) ≫ NDelta.addMarked := by
  have hw : leftModuleOfFunctor.toAlgebra q f ≫ f =
      pullback.snd _ _ ≫ selfTensored.toOperad q := pullback.condition
  rw [← hf, leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp,
    selfTensored.toBase]
  simp only [← Category.assoc]
  rw [hw]

/-- A coCartesian edge that forgets a last vertex and ends at the image of `a` is an object over
`a` with its source as marked source. -/
theorem exists_vertex (a : A _⦋0⦌) {e : B _⦋1⦌} (he : IsCoCartesianEdge q e)
    (h₀ : B.δ 0 e = f.app _ a)
    (hqe : q.app _ e = ihomEdge (NDelta.markedArrow.{u}.app _ (q.app _ (f.app _ a)))) :
    ∃ z : (leftModuleOfFunctor q f) _⦋0⦌, (leftModuleOfFunctor.toAlgebra q f).app _ z = a ∧
      (leftModuleOfFunctor.source q f).app _ z = B.δ 1 e := by
  obtain ⟨R, hR⟩ := exists_ihomEdge_eq e
  have hend : (arrowEnd B 1).app _ R = f.app _ a :=
    (ihomEdge_δ_zero_eq R).symm.trans ((congrArg (B.δ 0) hR).trans h₀)
  have hmem : R ∈ (selfTensored q).obj (op ⦋0⦌) :=
    ⟨(vertex_mem_fullSubcomplex_iff _).2 (show IsCoCartesianEdge q (ihomEdge R) by rwa [hR]),
      ihomEdge_injective (by
        rw [ihomEdge_ihomMap, hR, hqe, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hend])⟩
  obtain ⟨z, hz, hz'⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback f
    (selfTensored.toOperad q)) (Δ := op ⦋0⦌) a ⟨R, hmem⟩ hend.symm
  refine ⟨z, hz, ?_⟩
  rw [leftModuleOfFunctor.source, NatTrans.comp_app_apply, hz']
  exact (ihomEdge_δ_one_eq R).symm.trans (congrArg (B.δ 1) hR)

/-- A functor associated to an edge of the base pushes the marked source forward along that edge
with a last vertex added. -/
theorem exists_source_edge (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hf : IsMonoidalFunctor p q f) {s t : (NDelta.{u} 1) _⦋0⦌} {g : Edge s t}
    {G : (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s : SSet.{u}) ⟶
      fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) t}
    (hG : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra q f ≫ p) g G)
    (z : (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s : SSet.{u}) _⦋0⦌) :
    ∃ e : B _⦋1⦌, IsCoCartesianEdge q e ∧ q.app _ e = NDelta.addMarked.{u}.app _ g.edge ∧
      B.δ 1 e = (leftModuleOfFunctor.source q f).app _ z.1 ∧
      B.δ 0 e = (leftModuleOfFunctor.source q f).app _ (G.app _ z).1 := by
  obtain ⟨e, he₁, he₀, he, hc⟩ := hG.exists_isCoCartesianEdge z
  refine ⟨(leftModuleOfFunctor.source q f).app _ e,
    ((hf.isCoCartesianEdge_module_iff hp hq e).1 hc).2, ?_, ?_, ?_⟩
  · rw [← he]
    exact congrArg (fun φ => φ.app _ e) (source_comp hf.1)
  · rw [← δ_naturality_apply, he₁]
  · rw [← δ_naturality_apply, he₀]

/-- **Values of the action.**  Let `e₀`, `e₁`, `e₂` be coCartesian edges of `B` out of one object
over `[2]`: `e₀` forgets the last vertex and ends at the image of `a`, `e₁` keeps the last
interval and `e₂` joins the two.  Then some object over `a` has the end of `e₁` as marked object
and the end of `e₂` as value of the action. -/
theorem exists_action_value (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hf : IsMonoidalFunctor p q f)
    {m d : (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f)}
    (hm : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra q f ≫ p)
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) m)
    (hd : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra q f ≫ p)
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) d)
    {S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})}
    (hS : S ≫ (deltaUnderlying 1 q).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source q f)
    {a : A _⦋0⦌} (ha : p.app _ a = NDelta.corolla 1) {e₀ e₁ e₂ : B _⦋1⦌}
    (h₀ : IsCoCartesianEdge q e₀) (h₁ : IsCoCartesianEdge q e₁) (h₂ : IsCoCartesianEdge q e₂)
    (hs₁ : B.δ 1 e₁ = B.δ 1 e₀) (hs₂ : B.δ 1 e₂ = B.δ 1 e₀) (ht₀ : B.δ 0 e₀ = f.app _ a)
    (hq₀ : q.app _ e₀ = ihomEdge (NDelta.markedArrow.{u}.app _ (NDelta.corolla 1)))
    (hq₁ : q.app _ e₁ = NDelta.addMarked.{u}.app _
      (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge)
    (hq₂ : q.app _ e₂ = NDelta.addMarked.{u}.app _
      (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).edge)
    {c₁ c₂ : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌} (hc₁ : B.δ 0 e₁ = c₁.1)
    (hc₂ : B.δ 0 e₂ = c₂.1) :
    ∃ z, (leftModuleOfFunctor.toAlgebra q f).app _ z.1 = a ∧
      (deltaUnderlying 1 q : SSet.{u}).VertexIso (S.app _ (m.app _ z)) c₁ ∧
      (deltaUnderlying 1 q : SSet.{u}).VertexIso (S.app _ (d.app _ z)) c₂ := by
  have := quasicategory_nDelta_one.{u}
  have hfa : q.app _ (f.app _ a) = NDelta.corolla 1 := by
    rw [← NatTrans.comp_app_apply, hf.1, ha]
  obtain ⟨z, hz, hz'⟩ := exists_vertex (q := q) a h₀ ht₀ (by rw [hfa, hq₀])
  let z' : (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ => ⦋1⦌) :
      SSet.{u}) _⦋0⦌ := ⟨z, (vertex_mem_fibre_iff _ _ _).2 (by
    rw [NatTrans.comp_app_apply, hz, ha]; rfl)⟩
  have hSι : ∀ w : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) _⦋0⦌,
      (S.app (op ⦋0⦌) w).1 = (leftModuleOfFunctor.source q f).app (op ⦋0⦌) w.1 := fun w =>
    congrArg (fun φ => φ.app (op ⦋0⦌) w) hS
  refine ⟨z', hz, ?_, ?_⟩
  · obtain ⟨e, he, hqe, he₁, he₀⟩ := exists_source_edge hp hq hf hm z'
    exact hq.nonempty_iso_of_isCoCartesianEdge he h₁ (hq₁.trans hqe.symm)
      (hs₁.trans (hz'.symm.trans he₁.symm)) (he₀.trans (hSι _).symm) hc₁
  · obtain ⟨e, he, hqe, he₁, he₀⟩ := exists_source_edge hp hq hf hd z'
    exact hq.nonempty_iso_of_isCoCartesianEdge he h₂ (hq₂.trans hqe.symm)
      (hs₂.trans (hz'.symm.trans he₁.symm)) (he₀.trans (hSι _).symm) hc₂

end FurtherTheory.ModuleObjects
