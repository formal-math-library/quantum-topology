/-
The lasagna machine over a commutative ring: drawn classes (foam homology).
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnClasses
import Canon.Lemmas.KhovanovStudies.RingMachine.Algebra.Theory
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.MirrorTheory
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.ShellValues

/-!
# Over a commutative ring: drawn classes

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnClasses`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `mirrorSphereTheory`: the homology of the sphere made of the mirrored theory.
* `drawnRead`: a class on a vertically framed drawn link, read in the homology of the diagram.
* `map_eval_part`: evaluation at a picture carries a bidegree onto that bidegree.
* `map_drawnRead`: the reading carries a bidegree onto the framed degree.
-/

open FoamCat Knot Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff

noncomputable section

open FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {m m' : ℕ}

variable (hM : Ball.HasLinkMaps N k) (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

/-- The homology of the sphere made of the mirrored theory. -/
abbrev mirrorSphereTheory : SphereTheory (mirrorTheory hM hN hblind hturn) :=
  Grading.sphereTheory (mirrorTheory hM hN hblind hturn)

/-- A class on a vertically framed drawn link, read in the homology of the diagram. -/
def drawnRead (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (h : ℤ) :
    (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound K) h →ₗ[k]
      KhR N k X.diagram :=
  (LinkKhR.eval (drawnPicture X)).comp ((classMap hM hN hblind hturn
    ⟨X.numComponents, X.link.mirror⟩ h).comp
      (((mirrorSphereTheory hM hN hblind hturn).transport _
          (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ (isImage_drawn hK) h).trans
        ((mirrorSphereTheory hM hN hblind hturn).chart
          ⟨X.numComponents, X.link.mirror⟩ h)).toLinearMap)

variable (hO : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k)

include hO in
theorem drawnRead_injective (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link)
    (h : ℤ) : Function.Injective (drawnRead hM hN hblind hturn X hK h) :=
  (eval_injective hO _).comp ((classMap_injective hM hN hblind hturn _ h).comp
    (LinearEquiv.injective _))

include hO hD in
/-- Evaluation at a picture carries a bidegree onto that bidegree. -/
theorem map_eval_part {L : Link (𝓡 3) R3 m} (P : LinkPicture L) (p : ℤ × ℤ) :
    (LinkKhR.part (N := N) (k := k) L p).map (LinkKhR.eval P) =
      KhR.part N k P.target.diagram p := by
  classical
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => eval_mem_part hx P) ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨x, hx⟩ := (eval_bijective hO hD P).2 (KhR.of N k _ p.1 p.2 v)
  refine ⟨DirectSum.lof k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p
    (DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x),
    LinearMap.mem_range_self _ _, ?_⟩
  rw [LinkKhR.eval_lof, ← LinkKhR.component_eval, hx, KhR.proj_of_self]

theorem map_classMap_exactPart (L : SpaceLink) (h j : ℤ) :
    (exactPart hM hN hblind hturn L h j).map (classMap hM hN hblind hturn L h) =
      LinkKhR.part L.2.mirror (h, -j) := by
  refine le_antisymm (Submodule.map_comap_le _ _) fun y hy => ?_
  exact ⟨(⟨y, part_le_column _ _ _ hy⟩ : column (N := N) (k := k) L.2.mirror h), hy, rfl⟩

include hO hD in
/-- The reading carries a bidegree onto the framed degree. -/
theorem map_drawnRead (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (p : ℤ × ℤ) :
    ((mirrorGrading hM hN hblind hturn).bidegreePart K p).map
        (drawnRead hM hN hblind hturn X hK p.1) =
      KhR.part N k X.diagram (framedDegree N X p) := by
  set B := mirrorSphereTheory hM hN hblind hturn
  have h1 : ((mirrorGrading hM hN hblind hturn).bidegreePart K p).map
      ((B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ (isImage_drawn hK)
          p.1).trans (B.chart ⟨X.numComponents, X.link.mirror⟩ p.1)).toLinearMap =
      exactPart hM hN hblind hturn ⟨X.numComponents, X.link.mirror⟩ p.1
        (-p.2 - ((N : ℤ) - 1) * framingNumber K) := by
    rw [LinearEquiv.coe_trans, Submodule.map_comp, Grading.bidegreePart,
      Grading.spherePart_transport, Grading.spherePart_chart]
    rfl
  refine (Submodule.map_comp _ _ _).trans ((congrArg _ ((Submodule.map_comp _ _ _).trans
    ((congrArg _ h1).trans (map_classMap_exactPart hM hN hblind hturn _ _ _)))).trans
      ((map_eval_part hO hD (drawnPicture X) _).trans ?_))
  rw [framingNumber_eq_sum_crossingSign X hK]
  show KhR.part N k X.diagram _ = _
  congr 2
  ring

/-- **The identification in a bidegree.** -/
def drawnEquiv (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (p : ℤ × ℤ) :
    (mirrorGrading hM hN hblind hturn).bidegreePart K p ≃ₗ[k]
      KhR.part N k X.diagram (framedDegree N X p) :=
  (Submodule.equivMapOfInjective (drawnRead hM hN hblind hturn X hK p.1)
    (drawnRead_injective hM hN hblind hturn hO X hK p.1) _).trans
      (LinearEquiv.ofEq _ _ (map_drawnRead hM hN hblind hturn hO hD X hK p))

/-- **A map of a mirrored cobordism, read at the drawn ends, is the map of every movie that
presents the cobordism.** -/
theorem drawnRead_map {X Y : DrawnLink} (S : LinkCobordism X.link Y.link)
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hf : IsMovieMap N k X Y S f) (h : ℤ)
    (z : (mirrorTheory hM hN hblind hturn).space ⟨X.numComponents, X.link.mirror⟩ h) :
    LinkKhR.eval (drawnPicture Y) (classMap hM hN hblind hturn ⟨Y.numComponents, Y.link.mirror⟩ h
        ((mirrorTheory hM hN hblind hturn).map (L := ⟨X.numComponents, X.link.mirror⟩)
          (M := ⟨Y.numComponents, Y.link.mirror⟩) (mirrorCobordism S) h z)) =
      f (LinkKhR.eval (drawnPicture X)
        (classMap hM hN hblind hturn ⟨X.numComponents, X.link.mirror⟩ h z)) := by
  rw [classMap_map]
  refine (isKhRMap_linkMap hM (mirrorCobordism (mirrorCobordism S)) _ (drawnPicture X)
    (drawnPicture Y) S f hf (isotopicB_castSource
      (mirror_mirror X.link) (mirror_mirror Y.link) S _ (Set.ext fun p => ?_) fun p _ => ?_)).symm
  · rw [mem_mirrorCobordism, mem_mirrorCobordism, mirrorMap_mirrorMap]
  · show mirrorForms (mirrorForms (S.coframe (heightMirror (heightMirror p)))) = _
    rw [heightMirror_heightMirror]
    refine Prod.ext (ContinuousLinearMap.ext fun q => ?_) (ContinuousLinearMap.ext fun q => ?_) <;>
      simp [mirrorForms]

end KhovanovStudies.RingMachine

end
