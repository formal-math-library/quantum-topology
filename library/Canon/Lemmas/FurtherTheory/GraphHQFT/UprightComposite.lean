/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Theory
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Maps
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism

/-!
# Composites of upright coloured cobordisms

Two upright coloured `G`-cobordisms between surfaces without marked points have a composite.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_exact`: the class of maps contains one that
  restricts to given maps of both surfaces.
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_composite_of_isUpright`: the composites.
* `DefectTQFT.ExtendedColouredXGraph.exists_isComposite`: those of extended coloured graphs.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : XManifold.{0} X x 2}

/-- A surface without marked points that is identified with an end off a coloured graph, such that a
map in the class of the graph restricts to that of the surface, is an end of the graph. -/
def ColouredSurface.EndIso.ofNotMem {P : ColouredXGraph S φ} (o : Bool)
    (f : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface P.space o).M)
    (hf : M.orientation.IsPreserving (endSurface P.space o).orientation f)
    (hp : f '' M.basepoints = (endSurface P.space o).basepoints)
    (hm : ∀ m, endIncl P.space o (f m) ∉ P.graph.support) (g : P.mapClass.Rep)
    (hg : ∀ m, g.1.1 ⟨endIncl P.space o (f m), hm m⟩ = M.charMap m) :
    (ColouredSurface.ofXManifold S φ M).EndIso P o where
  toDiffeomorph := f
  isPreserving := hf
  image_basepoints := hp
  mem_marks m := iff_of_false (hm m) (notMem_empty m)
  tip a := a.2.elim
  apply_mark a := a.2.elim
  direction_eq a := a.2.elim
  sign_eq a := a.2.elim
  mapClass_eq := ⟨⟨_, rfl⟩, g, fun m _ h =>
    (hg m.1).symm.trans (congrArg g.1.1 (Subtype.ext h.symm))⟩
  colourIso {_ _ a} := a.2.elim
  colourIso_comp {_ _ a} := a.2.elim

namespace ColouredCobordism

open ColouredXGraph

/-- **The class of maps** of a coloured cobordism contains a map that restricts to given maps in the
classes of both surfaces. -/
theorem exists_exact {M N : ColouredSurface S φ} (P : ColouredCobordism M N) (a : M.mapClass.Rep)
    (b : N.mapClass.Rep) : ∃ p : P.mapClass.Rep, (∀ m, p.1.1 (P.source.offMarks m) = a.1.1 m) ∧
      ∀ m, p.1.1 (P.target.offMarks m) = b.1.1 m := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
  obtain ⟨H⟩ := P.source.homotopicRel ⟨g, hg⟩ a
  obtain ⟨K⟩ := P.target.homotopicRel ⟨g, hg⟩ b
  obtain ⟨p, L, h₁, h₂⟩ := P.exists_homotopyRel _ H K
  exact ⟨p, fun m => (L.apply_one _).symm.trans ((h₁ 1 m).trans (H.apply_one m)),
    fun m => (L.apply_one _).symm.trans ((h₂ 1 m).trans (K.apply_one m))⟩

/-- **Two upright coloured cobordisms** between surfaces without marked points have a composite,
which is upright. -/
theorem exists_composite_of_isUpright
    (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ M)) (hP : P.graph.IsUpright)
    (R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N)) (hR : R.graph.IsUpright) :
    ∃ Q : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N), Q.graph.IsUpright ∧
      Nonempty (P.Composite R Q) := by
  obtain ⟨p₀, hp₀, hp₁⟩ := P.exists_exact ⟨_, rfl⟩ ⟨_, rfl⟩
  obtain ⟨r₀, hr₀, hr₁⟩ := R.exists_exact ⟨_, rfl⟩ ⟨_, rfl⟩
  obtain ⟨Z, ⟨g⟩⟩ := exists_gluing P.bare R.bare
    ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph, isPreserving_seam P R,
      image_basepoints_seam P R, fun _ => rfl⟩
  let P₂ : Bool → ColouredMappedGraph S φ := fun b => cond b (P.withMap p₀) (R.withMap r₀)
  let j : ∀ b, (P₂ b).space.W → Z.toCobordism.W := fun b => match b with
    | true => g.j₀
    | false => g.j₁
  have hg := disjoint_interior_of_gluing g
  have hseam : ∀ p q, g.j₀ p = g.j₁ q → ∃ m, P.target.toFun m = p ∧ R.source.toFun m = q :=
    fun p q hpq => by
      obtain ⟨m, rfl, rfl⟩ := exists_eq_of_gluing g hpq
      exact ⟨P.target.toDiffeomorph.symm m,
        congrArg P.space.incl₁ (P.target.toDiffeomorph.apply_symm_apply m), rfl⟩
  have hmap : ∀ (p : ↥P.graph.supportᶜ) (q : ↥R.graph.supportᶜ), g.j₀ p.1 = g.j₁ q.1 →
      p₀.1.1 p = r₀.1.1 q := fun p q hpq => by
    obtain ⟨m, hm, hm'⟩ := hseam _ _ hpq
    exact (congrArg p₀.1.1 (Subtype.ext hm.symm)).trans ((hp₁ ⟨m, notMem_empty m⟩).trans
      ((hr₀ ⟨m, notMem_empty m⟩).symm.trans (congrArg r₀.1.1 (Subtype.ext hm'))))
  obtain ⟨Γ, hΓ, p, h₁, h₂, m, h₃, u, F, F', ha, hc, p', hp', hp⟩ :=
    ColouredMappedGraph.exists_embedding P₂ (fun b => by cases b; exacts [hR, hP]) j
    (fun b => by cases b; exacts [g.contMDiff₁, g.contMDiff₀])
    (fun b => by cases b; exacts [g.isPreserving₁, g.isPreserving₀])
    (fun b => by cases b; exacts [g.isClosedEmbedding₁, g.isClosedEmbedding₀])
    g.range_union (by
      rintro (_ | _) (_ | _) hb
      exacts [(hb rfl).elim, hg.2, hg.1, (hb rfl).elim]) hmap
    (fun p hp => (boundaryPoints_subset_of_gluing g hp).elim (fun h => mem_iUnion.2 ⟨true, h⟩)
      fun h => mem_iUnion.2 ⟨false, h⟩)
  let Q : ColouredMappedGraph S φ := { MappedGraph.ofMap Γ p h₁ h₂ m h₃ with colouring := u }
  have hQ : Q.graph.IsUpright := hΓ
  have hM : IsEmpty (ColouredSurface.ofXManifold S φ M).marks := ⟨fun a => a.2.elim⟩
  have hc' (f : (ColouredSurface.ofXManifold S φ M).marks → Fin Q.graph.coupons) :=
    (bijective_elim_of_isEmpty (bijective_of_isCompl_range F.injective_coupon
      F'.injective_coupon hc) f).comp (Equiv.sumComm _ _).bijective
  let Q' : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N) :=
    { toColouredXGraph := Q.toColouredXGraph
      source := .ofNotMem false (P.source.toDiffeomorph.trans g.base₀.toDiffeomorph)
        (g.base₀.isPreserving.comp P.source.isPreserving
          (g.base₀.toDiffeomorph.mdifferentiable (by simp))
          (P.source.toDiffeomorph.mdifferentiable (by simp)))
        ((image_comp g.base₀.toDiffeomorph P.source.toDiffeomorph _).trans
          ((congrArg (g.base₀.toDiffeomorph '' ·) P.source.image_basepoints).trans
            g.base₀.image_basepoints))
        (fun _ => GGraph.incl₀_mem hQ.support_subset _) Q.rep
        fun m => (F.map_eq ⟨_, GGraph.incl₀_mem hP.support_subset _⟩ _
          (g.incl₀_comp _).symm).trans (hp₀ ⟨m, notMem_empty m⟩)
      target := .ofNotMem true (R.target.toDiffeomorph.trans g.base₁.toDiffeomorph)
        (g.base₁.isPreserving.comp R.target.isPreserving
          (g.base₁.toDiffeomorph.mdifferentiable (by simp))
          (R.target.toDiffeomorph.mdifferentiable (by simp)))
        ((image_comp g.base₁.toDiffeomorph R.target.toDiffeomorph _).trans
          ((congrArg (g.base₁.toDiffeomorph '' ·) R.target.image_basepoints).trans
            g.base₁.image_basepoints))
        (fun _ => GGraph.incl₁_mem hQ.support_subset _) Q.rep
        fun m => (F'.map_eq ⟨_, GGraph.incl₁_mem hR.support_subset _⟩ _
          (g.incl₁_comp _).symm).trans (hr₁ ⟨m, notMem_empty m⟩) }
  exact ⟨Q', hQ, ⟨{
    toManifoldGluing := g
    gluedMap := Q.rep
    part₀ := F.part (keepsBoundary_gluing₀ g) fun w hw => hp.ge (.inl (.inl ⟨w, hw, rfl⟩))
    part₁ := F'.part (keepsBoundary_gluing₁ g) fun w hw => hp.ge (.inl (.inr ⟨w, hw, rfl⟩))
    map_eq := hmap
    junction := fun a => a.2.elim
    bijective_arc := bijective_of_isCompl_range F.injective_arc F'.injective_arc ha
    bijective_coupon := Sum.elim_swap ▸ hc' _
    points_eq := ⟨p', fun q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := ColouredXGraph.mem_of_notMem_boundary g (hp' hq) fun hb =>
        disjoint_left.1 (h₁ q (hp ▸ .inr hq)).2.1 mem_connectedComponent hb
      obtain ⟨m, hm', rfl⟩ := P.target.image_basepoints.symm.subset hm
      exact ⟨m, hm', rfl⟩, hp⟩
    source_eq := ⟨fun m => (g.incl₀_comp _).symm, fun {_ a} => a.2.elim⟩
    target_eq := ⟨fun m => (g.incl₁_comp _).symm, fun {_ a} => a.2.elim⟩ }⟩⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

namespace DefectTQFT.ExtendedColouredXGraph

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ExtendedXSurface X x}

/-- **Two upright extended coloured graphs** between surfaces without marked points have a
composite, which is upright. -/
theorem exists_isComposite (P : ExtendedColouredXGraph (L.coloured S φ) (M.coloured S φ))
    (hP : P.graph.IsUpright) (R : ExtendedColouredXGraph (M.coloured S φ) (N.coloured S φ))
    (hR : R.graph.IsUpright) :
    ∃ Q : ExtendedColouredXGraph (L.coloured S φ) (N.coloured S φ), Q.graph.IsUpright ∧
      P.IsComposite R Q := by
  obtain ⟨Q, hQ, h⟩ := P.toCobordism.exists_composite_of_isUpright hP R.toCobordism hR
  obtain ⟨β, hβ, -⟩ := id M.isLagrangian
  exact ⟨⟨Q, _⟩, hQ, h, β, hβ, rfl⟩

end DefectTQFT.ExtendedColouredXGraph
