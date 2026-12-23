import Canon.Lemmas.ClassicalLanglands.CurveBridge.QuasiCompact
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.StructureShifts
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.OpenSections
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SectionCovers

/-!
# Crystals on a section of the Grassmannian of a torus over open parts

Let a crystal on the Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` be the pushforward of a shift of
the structure sheaf along the section through two points `a` and `b`.  Over an open part that meets
the closure of the stratum of `a` and `b` its maps to the same shift of the structure sheaf of the
Grassmannian are the restrictions of those on the whole, and over the other open parts it is zero.

## Main results

* `LanglandsStatement.nonempty_linearEquiv_hom_pairSection`: these maps are a line.
* `LanglandsStatement.bijective_restriction_pairSection`: their restriction to an open part.
* `LanglandsStatement.isZero_restriction_pairSection`: the open parts apart from the stratum.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology DerivedGeometry SSet InfinityCat
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus LanglandsTheory
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory (CoversLocus StableHomotopy)
open SatakeTheory.CoarseFunctor (hoPull isShift_underlyingPullback)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh structureSheaf
  underlyingPullback_structureSheaf)

attribute [local instance] zariskiTopologyPoints

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left]

variable (X) in
/-- The square of a smooth connected curve is smooth, separated and of finite type. -/
theorem smoothSeparatedFiniteType_power :
    smoothSeparatedFiniteType k (power X (ULift.{u} Bool)) :=
  have : QuasiCompact X.hom := ClassicalLanglands.CurveBridge.quasiCompact_of_isSeparated X.hom
  ⟨(smooth_and_connectedSpace_power (X := X) (I := ULift.{u} Bool)).1,
    property_power_hom @IsSeparated inferInstance _, inferInstance⟩

variable {a b : TorusGrassmannianPoints k M}
  {s : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}

omit [IsAlgClosed k] in
/-- The points that avoid a set of rational points have no points of its closure under them. -/
theorem avoids_iff {F : CommAlgCat.{u} k ⥤ Type (u + 1)} {Z : Set (F.obj (CommAlgCat.of k k))}
    {a : (setPrestack F).obj} : avoids F Z a ↔ ∀ (S : CommAlgCat.{u} k) (φ : a.1 ⟶ S),
      Nontrivial S → F.map φ a.2 ∉ (pointsClosure F Z).obj S :=
  forall₂_congr fun _ _ => by rw [← not_subsingleton_iff_nontrivial, not_imp_not]

variable [CharZero k] {S O : Set (pairPrestack M X).obj} (hcut : CutOut (pairPrestack M X) S O)
  (hΦ : CoversLocus (pairSection s) S)
  {N J : StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham)}
  (hN : N.as.as ∈ zeroCrystals (pairPrestack M X) O)

include hcut hΦ hN

section Maps

variable {n : ℤ} (hJ : IsShift _ n (structureSheaf _) J.as.as)
  (hN' : IsShift _ n (structureSheaf _) ((hoPull (deRhamMap (pairSection s))).obj N).as.as)

include hJ hN'

/-- The maps from the pushforward of a shift of the structure sheaf along a section to the same
shift of the structure sheaf of the Grassmannian are a line. -/
theorem nonempty_linearEquiv_hom_pairSection : Nonempty ((N ⟶ J) ≃ₗ[k] k) := by
  let Y : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_power X⟩
  have : IsIntegral Y.obj.left := isIntegral_power
  exact hΦ.nonempty_linearEquiv_hom (X := Y) hcut (fun a b _ => powerSection_map_bijective s a b)
    hN hN' (underlyingPullback_structureSheaf (deRhamMap (pairSection s)) ▸
      isShift_underlyingPullback _ hJ)

variable [Module.Free ℤ M] [Module.Finite ℤ M] (hs : IsFusionSection a b s)
  {V : Opens (PairPoint M X)}

include hs

/-- **Restriction of these maps to an open part** that meets the closure of the stratum is
bijective. -/
theorem bijective_restriction_pairSection
    (hV : ((V : Set (PairPoint M X)) ∩ closure (pairStratum a b)).Nonempty) :
    Function.Bijective ((hoPull (deRhamMap (openPartι (V : Set (PairPoint M X))))).map :
      (N ⟶ J) → _) := by
  let Y : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_power X⟩
  have : IsIntegral Y.obj.left := isIntegral_power
  obtain ⟨U, hU, hUV⟩ := exists_opens_sectionPoint hs V
  exact hΦ.bijective_restriction (X := Y) (hL := avoids.map) hcut
    (fun a b _ => powerSection_map_bijective s a b) hN hN'
    (underlyingPullback_structureSheaf (deRhamMap (pairSection s)) ▸
      isShift_underlyingPullback _ hJ) (hUV.2 hV) fun b => avoids_iff.trans (hU b.1 b.2)

end Maps

variable [Module.Free ℤ M] [Module.Finite ℤ M] (hs : IsFusionSection a b s)
  {V : Opens (PairPoint M X)}

include hs

/-- Over an open part that does not meet the closure of the stratum crystals supported on the
section are zero. -/
theorem isZero_restriction_pairSection
    (hV : ¬((V : Set (PairPoint M X)) ∩ closure (pairStratum a b)).Nonempty) :
    Limits.IsZero ((hoPull (deRhamMap (openPartι (V : Set (PairPoint M X))))).obj N) := by
  obtain ⟨U, hU, hUV⟩ := exists_opens_sectionPoint hs V
  refine hΦ.isZero_restriction (hL := avoids.map) hcut hN fun b hb => ?_
  have h := (avoids_iff.trans (hU b.1 b.2)).1 hb
  exact PrimeSpectrum.isEmpty_iff_subsingleton.1 ⟨fun q => hV (hUV.1 ⟨_, h ⟨q, rfl⟩⟩)⟩

end LanglandsStatement

end
