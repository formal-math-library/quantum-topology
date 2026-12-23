/-
Surfaces can be cut twice along every finite family of disjoint circles.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.OutwardArcBalls
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutExists

/-!
# Surfaces can be cut twice

## Main results

* `FurtherNotions.SurfaceGluing.exists_isSpheres`: round spheres with given colours at their poles.
* `FurtherNotions.SurfaceGluing.exists_twiceCut_of_pieces`: a decorated surface can be cut twice along
  circles, if the underlying surface can be cut once.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.RoundSphere (S2)
open FurtherTheory.FRSGluing FurtherNotions.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {C : Type u}

/-- Round spheres with given colours at their poles. -/
theorem exists_isSpheres {ι : Type} [Finite ι] (U U' : ι → C) :
    ∃ (H : DecoratedSurface C) (sphere : ι → S2 → H.surface.carrier), IsSpheres sphere U U' := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨H, sphere, h⟩ := ih (fun i => U (e i)) fun i => U' (e i)
    exact ⟨H, _, h.congr e⟩
  | h_empty =>
    exact ⟨DecoratedSurface.empty, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun y => isEmptyElim y, fun i => i.elim, fun m _ => isEmptyElim m.pt⟩
  | @h_option α _ ih =>
    let e : α ⊕ Unit ≃ Option α := (Equiv.optionEquivSumPUnit α).symm
    obtain ⟨H, sphere, h⟩ := ih (fun i => U (some i)) fun i => U' (some i)
    exact ⟨_, _, (IsSpheres.sum (U := fun i => U (e i)) (V := fun i => U' (e i)) h
      (isSpheres_outwardSphere (U none) (U' none))).congr e⟩

/-- If a surface is cut a second time and only spheres come off, a class of the new surface that
agrees with an old one off the circles is the old one on what is left. -/
theorem map_inl_eq {M N P : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}
    {K : CutPieces f ε N}
    {K₂ : CutPieces (M := N) (fun i u => K.cap i false (halfTurn u)) ε (N.sum P)}
    (h : ∀ x ∉ equators f, K₂.rest (K.rest x) = Sum.inl (K.rest x))
    {X : singularCohomologyB ℝ (N.sum P).carrier ℝ 1} {c : singularCohomologyB ℝ N.carrier ℝ 1}
    (hX : singularCohomologyB.map ℝ ℝ 1 K₂.restMap X = singularCohomologyB.map ℝ ℝ 1
      (offCircles fun i u => K.cap i false (halfTurn u)) c) :
    singularCohomologyB.map ℝ ℝ 1
      (⟨Sum.inl, continuous_inl⟩ : C(N.carrier, (N.sum P).carrier)) X = c := by
  let g : C(↥(equators f)ᶜ, ↥(equators fun i u => K.cap i false (halfTurn u))ᶜ) :=
    ⟨fun s => ⟨K.restMap s, fun hm => by
      obtain ⟨i, u, hu, e⟩ := mem_equators_iff.1 hm
      exact K.rest_ne_cap s.2 (b := false) (by simp [hu]) e.symm⟩, by fun_prop⟩
  have e1 : (⟨Sum.inl, continuous_inl⟩ : C(N.carrier, (N.sum P).carrier)).comp K.restMap =
      K₂.restMap.comp g := ContinuousMap.ext fun s => (h s s.2).symm
  refine K.map_restMap_injective
    (Eq.trans ?_ ((congrArg (singularCohomologyB.map ℝ ℝ 1 g) hX).trans ?_))
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e1, singularCohomologyB.map_comp,
      LinearMap.comp_apply]
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}
  {N : ClosedOrientedManifold 2} {L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}

/-- **A decorated surface can be cut twice along circles**, if the underlying surface can be cut. -/
theorem exists_twiceCut_of_pieces (K : CutPieces (M := E.surface) f ε N)
    (hE : ∀ m ∈ E.marks, m.pt ∉ equators f) (hL : N.IsLagrangianB L)
    {sphere : ι → S2 → H.surface.carrier} (hs : IsSpheres sphere U U') :
    ∃ S, ∃ T : TwiceCut E f ε U U' S H, T.sphere = sphere := by
  have hm (L') (h : N.IsLagrangianB L') := isMarked_marked K hE (fun _ => false)
    (fun i b => if b then U i else U' i) h
  obtain ⟨P, proj, h⟩ := exists_isCobordism (isMarked_markedCut (hm L hL) (! ·) fun i _ => U i)
  obtain ⟨β, hβ, -⟩ := id hL
  obtain ⟨β', hβ', hβL⟩ := E.isLagrangian
  have hL' : N.IsLagrangianB (P.toBordismB.pullLagrangian E.lagrangian) :=
    ⟨β, hβ, P.toBordismB.isLagrangianB_pullLagrangian hβ hβ' hβL⟩
  have hm' := hm _ hL'
  let S' := markedCut hm' (! ·) fun i _ => U i
  let P' : DecoratedCobordism S' E :=
    { toBordismB := P.toBordismB
      graph := { P.graph with }
      weight := P.weight }
  have h' : CutPieces.IsCobordism (E := E) (Γ := S') K P' proj := { h with }
  let S := marked K hE (fun _ => false) (fun i b => if b then U i else U' i) hL'
  obtain ⟨Q, proj₂, h₂⟩ := exists_isCobordism (isMarked_second hm' hs)
  have ht := isTwicePieces_second hm' hs
  have hQ : (S.sum H).lagrangian = Q.toBordismB.pullLagrangian S'.lagrangian := by
    have hle : Q.toBordismB.pullLagrangian S'.lagrangian ≤ (S.sum H).lagrangian := by
      rintro _ ⟨w, hw, rfl⟩
      have h1 := map_inl_eq ht.rest (h₂.map_inEnd w)
      have h2 (c) : c ∈ H.lagrangian := hs.eq_zero c ▸ zero_mem _
      refine ⟨?_, h2 _⟩
      show singularCohomologyB.map ℝ ℝ 1 _ _ ∈ S'.lagrangian
      exact h1.symm ▸ hw
    obtain ⟨β, hβ, hβL⟩ := (S.sum H).isLagrangian
    obtain ⟨β', hβ', hβL'⟩ := S'.isLagrangian
    exact le_antisymm ((Q.toBordismB.isLagrangianB_pullLagrangian hβ hβ' hβL').2 _ hle hβL.1) hle
  let K₁ : SurfaceCut E f ε U S' :=
    .ofPieces (Γ := S') K P' proj (isMarked_markedCut hm' _ _) h' rfl
  let K₂ : SurfaceCut S' (fun i u => K.cap i false (halfTurn u)) ε U' (S.sum H) :=
    .ofPieces (second K hs.oriented hs.injective hs.surjective) Q proj₂ (isMarked_second hm' hs) h₂
      hQ
  exact ⟨S, ⟨S', K₁, K₂, K.rest, K.cap, sphere, ht.rest, ht.upper, ht.lower, ht.south, ht.north⟩,
    rfl⟩

end FurtherNotions.SurfaceGluing

end
