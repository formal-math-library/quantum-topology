/-
The classes of the algebra on vertically framed drawn links.
-/
import Canon.Lemmas.FloerLinks.Algebra.Theory
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.Lasagna.GlTwo.Clause.ShellReading
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorTheory
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.ShellValues
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.VerticalFraming

/-!
# The classes on vertically framed drawn links

A class of the algebra on the vertically framed link of a drawn link is read in the mirrored link
of space, so in the homology of the link itself, and evaluated at the picture that the link is.
The readings are isomorphisms onto the framed degrees, and they turn the maps of mirrored
cobordisms into the maps of movies.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.drawnEquiv`: the identification in a bidegree.
* `drawnRead_map`: the reading turns maps of mirrored cobordisms into maps of movies.
-/

open FoamCat Knot Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k] {m m' : ℕ}

/-- A cobordism from a link, from an equal link. -/
def castSource {L L' : Link (𝓡 3) R3 m} {M : Link (𝓡 3) R3 m'} (h : L' = L)
    (S : LinkCobordism L M) : LinkCobordism L' M :=
  h ▸ S

/-- The picture of the twice mirrored link that the drawn link is. -/
def drawnPicture (X : DrawnLink) : LinkPicture X.link.mirror.mirror where
  target := X
  track := castSource (mirror_mirror X.link) (LinkCobordism.cylinder X.link)
  isTrack := by
    have key : ∀ (L : Link (𝓡 3) R3 X.numComponents) (h : L = X.link),
        ∃ (A B : Link (𝓡 3) R3 X.numComponents) (φ : Link.Isotopy A B),
          (castSource h (LinkCobordism.cylinder X.link)).IsTrackOf φ := by
      rintro _ rfl
      exact ⟨_, _, Link.Isotopy.refl X.link, isTrackOf_cylinder X.link⟩
    exact key _ (mirror_mirror X.link)

/-- A cobordism between equal links with the same points and forms, seen through the two
cylinders, is the cobordism. -/
theorem isotopicB_castSource {L L' : Link (𝓡 3) R3 m} {M M' : Link (𝓡 3) R3 m'}
    (hL : L' = L) (hM : M' = M) (S : LinkCobordism L M) (S' : LinkCobordism L' M')
    (hc : S'.carrier = S.carrier) (hf : ∀ p ∈ S'.carrier, S'.coframe p = S.coframe p) :
    ((castSource hL (LinkCobordism.cylinder L)).stack S).IsotopicB
      (S'.stack (castSource hM (LinkCobordism.cylinder M))) := by
  subst hL hM
  exact isotopicB_trans (LinkCobordism.isotopic_cylinder_stack S).symm
    (isotopicB_trans (isotopicB_of_eqOn hc hf).symm (LinkCobordism.isotopic_stack_cylinder S'))

/-- The carrier of a vertically framed link. -/
theorem carrier_of_isVerticalLink {L : Link (𝓡 3) R3 m} {K : SphereLink}
    (h : IsVerticalLink K L) : K.carrier = stereoInv '' L.carrier := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [h.1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    exact ⟨L i t, Link.mem_carrier.2 ⟨i, t, rfl⟩, (Link.toSphere_apply ..).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
    refine ⟨⟨L.toSphere i t,
      (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩, ?_, Link.toSphere_apply ..⟩
    rw [h.1]
    exact ⟨i, t, 1, one_pos, rfl⟩

/-- The mirror round of a vertically framed link is the mirror of its link of space. -/
theorem isImage_drawn {L : Link (𝓡 3) R3 m} {K : SphereLink} (h : IsVerticalLink K L) :
    RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound K)
      (SpaceLink.inSphere ⟨m, L.mirror⟩) :=
  isImage_mirrorRound_of_isVerticalMirror (isVerticalMirror_mirror h)

variable (hM : Ball.HasLinkMaps N k) (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

/-- A class on a vertically framed drawn link, read in the homology of the diagram. -/
def drawnRead (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (h : ℤ) :
    (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)).space (mirrorRound K) h →ₗ[k]
      KhR N k X.diagram :=
  (LinkKhR.eval (drawnPicture X)).comp ((classMap hM hN hblind hturn
    ⟨X.numComponents, X.link.mirror⟩ h).comp
      (((Grading.sphereTheory (mirrorTheory hM hN hblind hturn)).transport _
          (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ (isImage_drawn hK) h).trans
        ((Grading.sphereTheory (mirrorTheory hM hN hblind hturn)).chart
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
  set B := Grading.sphereTheory (mirrorTheory hM hN hblind hturn)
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

/-- The values of an injective map on a submodule with a given image. -/
theorem coe_equivMapOfInjective_trans {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (f : V →ₗ[R] W) (hf : Function.Injective f)
    {P : Submodule R V} {Q : Submodule R W} (h : P.map f = Q) (x : P) :
    ((Submodule.equivMapOfInjective f hf P).trans (LinearEquiv.ofEq _ _ h) x : W) = f x :=
  rfl

theorem coe_drawnEquiv (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (p : ℤ × ℤ)
    (x : (mirrorGrading hM hN hblind hturn).bidegreePart K p) :
    (drawnEquiv hM hN hblind hturn hO hD X hK p x : KhR N k X.diagram) =
      drawnRead hM hN hblind hturn X hK p.1 x.1 :=
  coe_equivMapOfInjective_trans _ _ _ _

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

end FurtherProofs.LasagnaAlgebra

end
