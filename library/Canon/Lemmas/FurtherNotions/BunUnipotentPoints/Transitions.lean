import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint

/-!
# The points of `Bun_{N,F}` and their transition points

Sections of the torus bundle on two charts lift to the bundle of a point of `Bun_{N,F}`, and the two
lifts differ by a point of `N`. Every point of `N` occurs, and the morphisms between two points of
`Bun_{N,F}` over a map of algebras are the arrows between their transition points.

## Main results

* `FurtherNotions.BunUnipotent.exists_hasTransition`: every point has a transition point.
* `FurtherNotions.BunUnipotent.exists_point_hasTransition`: every point of `N` is one.
* `FurtherNotions.BunUnipotent.exists_hom_iff_carries`: morphisms are arrows.
* `FurtherNotions.BunUnipotent.nonempty_iso_iff_carries`: isomorphisms are arrows.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus
open MonoidalCategory LanglandsStatement BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open BeilinsonDrinfeldGrassmannian
open scoped TensorProduct MonObj

namespace FurtherNotions.BunUnipotent

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} (c : TwoCharts X C F R₀ R₁ R a₀ a₁)
  (r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel)

/-- Lifts of the two sections of the torus bundle to the bundle of a point differ by `g`. -/
def HasTransition (y : BunUnipotentPoint P C F)
    (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj y.borel.algebra)) : Prop :=
  ∃ x₀ x₁, (c.frame y.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
    P.radicalInclusion y.borel.torsor y.toFixed x₀ x₁ (radicalPoint _ g)

variable {r} [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hA hinj hr

/-- Every point has a transition point. -/
theorem exists_hasTransition (y : BunUnipotentPoint P C F) : ∃ g, HasTransition c r y g :=
  exists_transition_point hA hinj hr c y.fixed

/-- Every point of the radical is the transition point of a point of `Bun_{N,F}`. -/
theorem exists_point_hasTransition (A : CommAlgCat.{u} k)
    (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) :
    ∃ (T : SchemeTorsor P.borelGroup (C ⊗ affineBase A)) (v : T.tot ⟶ F.tot)
      (hv : InducesTorusTorsor (fst C _) T F v)
      (E : SchemeTorsor P.ambientGroup (C ⊗ affineBase A)) (w : T.tot ⟶ E.tot)
      (hw : InducesGroupTorsor (𝟙 _) T E w), HasTransition c r ⟨⟨A, T⟩, v, hv, E, w, hw⟩ g := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨T, v, x₀, x₁, h⟩ := SchemeTorsor.TwoPieceFrame.exists_isTransition
    (torusInclusion_borelProjection hr) (radicalInclusion_borelProjection hr) (c.frame A)
    (radicalPoint _ g)
  have hv : InducesTorusTorsor (fst C _) T F v :=
    (inducesTorusTorsor_iff hinj hr).2 ⟨h.proj, h.equivariant⟩
  obtain ⟨E, w, hw⟩ := BunUnipotentPoint.exists_inducedGroupTorsor hA hinj hr c ⟨A, T⟩ hv
  exact ⟨T, v, hv, E, w, hw, x₀, x₁, h⟩

/-- The morphisms between two points over a map of algebras are the arrows between their transition
points. -/
theorem exists_hom_iff_carries {y y' : BunUnipotentPoint P C F}
    {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj y.borel.algebra)}
    {g' : Points k (H ⧸ P.radical) ((chartFunctor R).obj y'.borel.algebra)}
    (hy : HasTransition c r y g) (hy' : HasTransition c r y' g')
    (f : y.borel.algebra ⟶ y'.borel.algebra) :
    (∃ m : y ⟶ y', m.borel.map = f) ↔ ∃ q, (P.radicalCospan a₀ a₁ c.point).Carries g'
      ((P.radicalCospan a₀ a₁ c.point).M.map f g) q := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨x₀, x₁, h⟩ := hy
  obtain ⟨x₀', x₁', h'⟩ := hy'
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨⟨n₀, n₁⟩, ⟨-, -, hn⟩, -⟩ := h.existsUnique_arrow (c.frameMap m.borel.map)
      (fun b hb => existsUnique_radical_point hinj hr b hb)
      (fun b hb => existsUnique_radical_point hinj hr b hb) h'
      ⟨m.borel.torsor.isPullback, m.borel.torsor.act_hom⟩ m.hom_toFixed
    obtain ⟨l, rfl⟩ := (radicalPoint _).surjective n₀
    obtain ⟨l', rfl⟩ := (radicalPoint _).surjective n₁
    exact ⟨(l, l'), (carries_frame_iff c m.borel.map l l').2 hn⟩
  · rintro ⟨q, hq⟩
    obtain ⟨u, ⟨hu, hu', -⟩, -⟩ := h.existsUnique_map (c.frameMap f)
      (radicalInclusion_borelProjection hr) h' _ _ ((carries_frame_iff c f q.1 q.2).1 hq)
    obtain ⟨m, hm, -⟩ := BunUnipotentPoint.existsUnique_hom hA hinj hr c (A := y) (A' := y')
      ⟨f, ⟨u, hu.isPullback, hu.act⟩⟩ hu'
    exact ⟨m, congrArg ClassicalLanglands.BunPoint.Hom.map hm⟩

/-- Two points are isomorphic if and only if an arrow joins their transition points over an
isomorphism of their algebras. -/
theorem nonempty_iso_iff_carries {y y' : BunUnipotentPoint P C F}
    {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj y.borel.algebra)}
    {g' : Points k (H ⧸ P.radical) ((chartFunctor R).obj y'.borel.algebra)}
    (hy : HasTransition c r y g) (hy' : HasTransition c r y' g') :
    Nonempty (y ≅ y') ↔ ∃ (f : y.borel.algebra ≅ y'.borel.algebra) (q : _),
      (P.radicalCospan a₀ a₁ c.point).Carries g'
        ((P.radicalCospan a₀ a₁ c.point).M.map f.hom g) q := by
  refine ⟨fun ⟨i⟩ => ⟨(BunUnipotentPoint.toAlgebra P C F).mapIso i,
    (exists_hom_iff_carries c hA hinj hr hy hy' _).1 ⟨i.hom, rfl⟩⟩, fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨m, hm⟩ := (exists_hom_iff_carries c hA hinj hr hy hy' f.hom).2 hf
  have : IsIso ((BunUnipotentPoint.toAlgebra P C F).map m) := by
    change IsIso m.borel.map
    rw [hm]
    infer_instance
  have := BunUnipotentPoint.isStronglyCocartesian m
  have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (BunUnipotentPoint.toAlgebra P C F) ((BunUnipotentPoint.toAlgebra P C F).map m) m
  exact ⟨asIso m⟩

end FurtherNotions.BunUnipotent

end
