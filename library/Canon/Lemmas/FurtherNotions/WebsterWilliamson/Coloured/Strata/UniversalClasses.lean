import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.GeometricPoints
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.TwistCocycles
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# The torsion cocycles of classes on a variety of projectors

Let a web have no vertices. Then classes on the stack of the projectors on its edges have torsion
cocycles on the variety of the projectors over an algebraically closed field. For every family of
projectors over a chart, their inverse images are cocycles of the inverse images of the classes.

## Main definitions

* `WebsterWilliamson.Web.pointChart`: the chart with the functions `F`.
* `FurtherNotions.WebsterWilliamson.universalCocycle`: the cocycle of a class.

## Main results

* `FurtherNotions.WebsterWilliamson.hasCocycle_map_universalCocycle`: the inverse images.
* `FurtherNotions.WebsterWilliamson.isTorsionBoundary_universalCocycle_sub`: conjugate projectors.
* `FurtherNotions.WebsterWilliamson.isTorsionBasis_universalCocycle`: bases.
-/

universe w

open CategoryTheory Opposite Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} (V : Web N) [IsEmpty V.Vertex] {k : Type}

section

variable [CommRing k] {A : Type} [CommRing A] [Algebra k A]

/-- All points over smooth algebras are smooth. -/
theorem isSmooth_point [Algebra.FormallySmooth k A] (x : (V.stack k).Points A) : IsSmooth x := by
  intro B _ _ I hI y f g _
  obtain ⟨f', rfl⟩ := Algebra.FormallySmooth.comp_surjective k A I hI f
  obtain ⟨g', rfl⟩ := V.surjective_mapGroup hI g
  exact ⟨f', g', rfl, rfl, (V.points B).injective (funext isEmptyElim)⟩

end

variable [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

variable (k F) in
/-- The spectrum of the field, as a chart of the quotient stack of a web without vertices. -/
def pointChart (m : ℕ) : Chart (V.stack k) F :=
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  .mk F ((V.points F).symm isEmptyElim) (V.isSmooth_point _) m

variable {V} [Finite V.Edge] {D : V.Edge → Set (Fin N)} {r : Chart (V.projectors D k) F} {m : ℕ}

/-- Projectors over a chart, conjugated by some matrices, give a map to the universal ones. -/
def toUniversal {p : ∀ e, BlockProjector (V.edge e) (D e) r.ring} (g : (V.stack k).Group r.ring)
    (hg : ∀ e, V.group _ g e • r.point.2 e = p e) (h : r.level ≤ m) :
    r ⟶ projectorChart D (V.pointChart k F m) :=
  let a : BlockProjector.UniversalRing V.edge D F →ₐ[k] r.ring :=
    (BlockProjector.lift F p).restrictScalars k
  .mk a 0 (BlockProjector.lift F p).commutes g
    (Prod.ext ((V.points r.ring).injective (funext isEmptyElim)) (funext fun e ↦
      (hg e).trans (BlockProjector.map_lift_universal (A := F) p e).symm)) h

end WebsterWilliamson.Web

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson.Web

variable {N : ℕ} {V W : Web N} [IsEmpty V.Vertex] [Finite V.Edge] {D : V.Edge → Set (Fin N)}
  {D' : W.Edge → Set (Fin N)} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (J : UnitsResolution.{0, 0} k) {d : ℕ} (z : TwistClasses F ℓ (V.projectors D k) d) (m : ℕ) (b : ℤ)
  (n : ℕ)

theorem exists_hasCocycle_pointChart : ∃ c : J.obj n (BlockProjector.UniversalRing V.edge D F),
    HasCocycle J (p := projectorChart D (V.pointChart k F m)) (z.toExt b n) c :=
  exists_isClassOf (p := projectorChart D (V.pointChart k F m)) _

/-- The torsion cocycle of a class on the variety of the projectors. -/
def universalCocycle : J.obj n (BlockProjector.UniversalRing V.edge D F) :=
  (exists_hasCocycle_pointChart J z m b n).choose

theorem universalCocycle_smul_eq_zero : ℓ ^ m • universalCocycle J z m b n = 0 ∧
    J.d n _ (universalCocycle J z m b n) = 0 :=
  IsClassOf.smul_eq_zero (p := projectorChart D (V.pointChart k F m))
    (exists_hasCocycle_pointChart J z m b n).choose_spec

variable {J m b n} {f : W.Hom V} (hD : ∀ x, D' (f.edge x) = D x)
  (hf : (f.mapProjectors hD k).IsSmooth)

/-- The inverse image of a class on projectors over a chart has the inverse image of the universal
cocycle. -/
theorem hasCocycle_map_universalCocycle {r : Chart (W.projectors D' k) F}
    {p : ∀ e, BlockProjector (V.edge e) (D e) r.ring} (g : (V.stack k).Group r.ring)
    (hg : ∀ e, V.group _ g e • (r.point.2 (f.edge e)).coarsen (f.edge_eq e) (hD e) = p e)
    (h : r.level = m) : HasCocycle J ((z.pull @hf).toExt b n)
      (J.map n ((BlockProjector.lift F p).restrictScalars k) (universalCocycle J z m b n)) := by
  have h₁ := (exists_hasCocycle_pointChart J z m b n).choose_spec.pull @hf
    (f := toUniversal (r := (chartMap hf).obj r) g hg h.le) rfl h
  rw [TwistClasses.twistMap_toExt _ @hf] at h₁
  exact h₁

/-- The universal cocycles do not change under conjugation, up to boundaries. -/
theorem isTorsionBoundary_universalCocycle_sub {r : Chart (W.projectors D' k) F}
    {p p' : ∀ e, BlockProjector (V.edge e) (D e) r.ring} (g g' : (V.stack k).Group r.ring)
    (hg : ∀ e, V.group _ g e • (r.point.2 (f.edge e)).coarsen (f.edge_eq e) (hD e) = p e)
    (hg' : ∀ e, V.group _ g' e • (r.point.2 (f.edge e)).coarsen (f.edge_eq e) (hD e) = p' e)
    (h : r.level = m) : J.IsTorsionBoundary (ℓ ^ m) n
      (J.map n ((BlockProjector.lift F p).restrictScalars k) (universalCocycle J z m b n) -
        J.map n ((BlockProjector.lift F p').restrictScalars k) (universalCocycle J z m b n)) := by
  have hf : (f.mapProjectors hD k).IsSmooth := f.isSmooth_mapProjectors hD k
  subst h
  exact (hasCocycle_map_universalCocycle z hD @hf g hg rfl).isTorsionBoundary_sub
    (hasCocycle_map_universalCocycle z hD @hf g' hg' rfl)

/-- If the products with some classes are a basis, then the inverse images of the universal cocycles
are a basis of the cohomology of the variety of projectors. -/
theorem isTorsionBasis_universalCocycle [IsEmpty W.Vertex] [Finite W.Edge] {Λ : Type} [Fintype Λ]
    {d : Λ → ℕ} (z : ∀ i, TwistClasses F ℓ (V.projectors D k) (d i))
    (hφ : (W.ofProjectors D' k).IsSmooth)
    (hz : ∀ Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]), Function.Bijective
      fun y : Λ → Classes Y ↦
        ∑ i, Classes.product ((z i).pull @hf) (Classes.pull @hφ Y (y i)))
    {a : BlockProjector.UniversalRing V.edge D F →ₐ[F] BlockProjector.UniversalRing W.edge D' F}
    (ha : ∀ x, ((BlockProjector.universal V.edge D F x).map a.toRingHom).matrix =
      (BlockProjector.universal W.edge D' F (f.edge x)).matrix) :
    J.IsTorsionBasis (ℓ ^ m) n (fun i ↦ J.map n (a.restrictScalars k)
      (universalCocycle J (z i) m b n)) {i | 2 * d i = n} := by
  let q := W.pointChart k F m
  have hq : Function.Bijective (algebraMap F q.ring) := Function.bijective_id
  have := hq.1.nontrivial
  have := projective_freeYoneda hq (R := ℤ_[ℓ])
  have h : ((W.projectorAdjunction D' k F).counit.app q).power = 0 := by
    rw [counit_projectorAdjunction]
    rfl
  refine isTorsionBasis_of_bijective (b := b) (W.projectorAdjunction D' k F) (hφ := @hφ) h rfl
    (fun _ _ ↦ Ext.eq_zero_of_projective) (fun b ↦ exists_zsmul_chartUnit_eq hq) (hz _) fun i ↦ ?_
  let p (e) := (BlockProjector.universal W.edge D' F (f.edge e)).coarsen (f.edge_eq e) (hD e)
  obtain rfl : BlockProjector.lift F p = a := BlockProjector.hom_ext fun e ↦
    (BlockProjector.map_lift_universal p e).trans (BlockProjector.ext (ha e)).symm
  exact hasCocycle_map_universalCocycle (z i) hD @hf (r := projectorChart D' q) 1
    (fun e ↦ one_smul _ _) rfl

end FurtherNotions.WebsterWilliamson
