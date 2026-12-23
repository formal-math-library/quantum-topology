import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CentredAtlas
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.Points
import Canon.Lemmas.LanglandsStatement.Whittaker.AffinePoints

/-!
# Maps of bundles with fixed torus bundle and their transitions

With sections of the torus bundle on two charts, a bundle with fixed torus bundle is given by its
transition, a point of the unipotent radical. Maps of bundles relate the transitions, and bundles
with equal transitions have a map that takes sections to sections. So the bundles of a centred atlas
have trivial transition at the origin alone.

## Main results

* `LanglandsStatement.BunUnipotentPoint.exists_isTransition`: every transition occurs.
* `LanglandsStatement.BunUnipotentPoint.exists_carries`
* `LanglandsStatement.BunUnipotentPoint.exists_hom_of_isTransition`
* `LanglandsStatement.BunUnipotentPoint.exists_hom_of_isCentredAtlas`,
  `LanglandsStatement.BunUnipotentPoint.eq_zero_of_hom`: the bundles of a centred atlas.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan
open PositiveGradedBialgebra
open scoped MonObj

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} [CharZero k]
  [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁)

include hA hinj hr in
/-- **Every point of the radical is the transition of a bundle.** -/
theorem exists_isTransition {A : CommAlgCat.{u} k}
    (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) :
    ∃ (E : SchemeTorsor P.borelGroup (C ⊗ affineBase A)) (u : E.tot ⟶ F.tot)
      (_ : InducesTorusTorsor (fst C _) E F u)
      (G : SchemeTorsor P.ambientGroup (C ⊗ affineBase A)) (w : E.tot ⟶ G.tot)
      (_ : InducesGroupTorsor (𝟙 _) E G w) (x₀ : _) (x₁ : _),
      (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion E u x₀ x₁
        (radicalPoint _ g) := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨E, u, x₀, x₁, hE⟩ := SchemeTorsor.TwoPieceFrame.exists_isTransition
    (torusInclusion_borelProjection hr) (radicalInclusion_borelProjection hr) (c.frame A)
    (radicalPoint _ g)
  have hu := (inducesTorusTorsor_iff hinj hr).mpr ⟨hE.proj, hE.equivariant⟩
  obtain ⟨G, w, hw⟩ := exists_inducedGroupTorsor hA hinj hr c ⟨A, E⟩ hu
  exact ⟨E, u, hu, G, w, hw, x₀, x₁, hE⟩

variable {y y' : BunUnipotentPoint P C F}
  {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj y.borel.algebra)}
  {x₀ : (c.frame y.borel.algebra).piece₀ ⟶ y.borel.torsor.tot}
  {x₁ : (c.frame y.borel.algebra).piece₁ ⟶ y.borel.torsor.tot}
  (hy : (c.frame y.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
    P.radicalInclusion y.borel.torsor y.toFixed x₀ x₁ (radicalPoint _ g))

include hA hinj hr hy in
/-- **Two maps to one bundle** relate the transitions over its base. -/
theorem exists_carries (f f' : y ⟶ y') : ∃ q, (P.radicalCospan a₀ a₁ c.point).Carries
    ((P.radicalCospan a₀ a₁ c.point).M.map f.borel.map g)
      ((P.radicalCospan a₀ a₁ c.point).M.map f'.borel.map g) q := by
  have hker : ∀ {D : Over (Spec (CommRingCat.of k))} (b : D ⟶ P.borelGroup),
      b ≫ borelProjection r = 1 → ∃! n : D ⟶ P.radicalGroup, n ≫ P.radicalInclusion = b :=
    fun b hb ↦ existsUnique_radical_point hinj hr b hb
  obtain ⟨g', x₀', x₁', hy'⟩ := exists_transition_point hA hinj hr c y'.fixed
  have key (m : y ⟶ y') : ∃ q, (P.radicalCospan a₀ a₁ c.point).Carries g'
      ((P.radicalCospan a₀ a₁ c.point).M.map m.borel.map g) q := by
    obtain ⟨⟨n₀, n₁⟩, ⟨-, -, hn⟩, -⟩ := hy.existsUnique_arrow (c.frameMap m.borel.map) hker hker hy'
      ⟨m.borel.torsor.isPullback, m.borel.torsor.act_hom⟩ m.hom_toFixed
    obtain ⟨n₀, rfl⟩ := (radicalPoint _).surjective n₀
    obtain ⟨n₁, rfl⟩ := (radicalPoint _).surjective n₁
    exact ⟨(n₀, n₁), (carries_frame_iff c m.borel.map n₀ n₁).2 hn⟩
  obtain ⟨q, hq⟩ := key f
  obtain ⟨q', hq'⟩ := key f'
  exact ⟨_, hq.mul_inv hq'⟩

include hA hinj hr hy in
/-- **Bundles with equal transitions** have a map that takes sections to sections. -/
theorem exists_hom_of_isTransition (f : y.borel.algebra ⟶ y'.borel.algebra)
    {x₀' : (c.frame y'.borel.algebra).piece₀ ⟶ y'.borel.torsor.tot}
    {x₁' : (c.frame y'.borel.algebra).piece₁ ⟶ y'.borel.torsor.tot}
    (hy' : (c.frame y'.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
      P.radicalInclusion y'.borel.torsor y'.toFixed x₀' x₁'
        (radicalPoint _ ((P.radicalCospan a₀ a₁ c.point).M.map f g))) :
    ∃ m : y ⟶ y', m.borel.map = f ∧
      x₀' ≫ m.borel.torsor.hom = (c.frameMap m.borel.map).map₀ ≫ x₀ := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨u, ⟨hu, huh, h₀, -⟩, -⟩ := hy.existsUnique_map (c.frameMap f)
    (radicalInclusion_borelProjection hr) hy' (radicalPoint _ 1) (radicalPoint _ 1)
      ((carries_frame_iff c f 1 1).1 (carries_one _))
  obtain ⟨m, hm, -⟩ := existsUnique_hom hA hinj hr c
    (⟨f, ⟨u, hu.isPullback, hu.act⟩⟩ : y.borel ⟶ y'.borel) huh
  rw [map_one, MonObj.one_comp, y.borel.torsor.action.act_one_point] at h₀
  refine ⟨m, congrArg BunPoint.Hom.map hm, ?_⟩
  obtain ⟨mb, _, _, _, _⟩ := m
  subst hm
  exact h₀

variable {n N : ℕ}
  {s : ∀ A : CommAlgCat.{u} k, (Fin n → A) → (P.radicalCospan a₀ a₁ c.point).M.obj A}
  (hs : (P.radicalCospan a₀ a₁ c.point).IsCentredAtlas s N) {v : Fin n → y.borel.algebra}
  (hv : (c.frame y.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
    P.radicalInclusion y.borel.torsor y.toFixed x₀ x₁ (radicalPoint _ (s _ v)))

include hA hinj hr hs hv

/-- **The bundles of a centred atlas** have trivial transition at the origin. -/
theorem exists_hom_of_isCentredAtlas
    {x₀' : (c.frame y'.borel.algebra).piece₀ ⟶ y'.borel.torsor.tot}
    {x₁' : (c.frame y'.borel.algebra).piece₁ ⟶ y'.borel.torsor.tot}
    (hy' : (c.frame y'.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
      P.radicalInclusion y'.borel.torsor y'.toFixed x₀' x₁' (radicalPoint _ 1))
    (f : y.borel.algebra ⟶ y'.borel.algebra) (hf : ∀ i, f (v i) = 0) :
    ∃ m : y ⟶ y', m.borel.map = f ∧
      x₀' ≫ m.borel.torsor.hom = (c.frameMap m.borel.map).map₀ ≫ x₀ := by
  refine exists_hom_of_isTransition hA hinj hr c hv f (x₁' := x₁') ?_
  rw [hs.map_apply, show (fun i ↦ f (v i)) = 0 from funext hf, hs.map_zero]
  exact hy'

/-- **The bundles of a centred atlas** have trivial transition at the origin alone. -/
theorem eq_zero_of_hom (f f' : y ⟶ y') (hf' : ∀ i, f'.borel.map (v i) = 0) (i : Fin n) :
    f.borel.map (v i) = 0 := by
  obtain ⟨q, hq⟩ := exists_carries hA hinj hr c hv f f'
  rw [hs.map_apply, hs.map_apply, show (fun i ↦ f'.borel.map (v i)) = 0 from funext hf',
    hs.map_zero] at hq
  exact congrFun (hs.eq_zero hq) i

end LanglandsStatement.BunUnipotentPoint
