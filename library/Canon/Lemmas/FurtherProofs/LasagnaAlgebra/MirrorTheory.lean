/-
Khovanov–Rozansky homology of the mirrors of links of space, as a link homology in space.
-/
import Canon.Lemmas.FloerLinks.Algebra.Grading
import Canon.Lemmas.FloerLinks.Ball.CoordChange.LinkTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorCobordism

/-!
# The mirrored link theory

The lasagna machine reads a framed link of the sphere in the mirror of a link of space.  So it is
fed with the theory that gives a link `L` the foam homology of its mirror and a cobordism the map
of its mirror image.  Its exact quantum grading is a `FloerLinks.Grading` moved by `(N - 1) χ`,
the degree `j` being the quantum degree `-j`.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.mirrorTheory`: the theory.
* `FurtherProofs.LasagnaAlgebra.mirrorGrading`: its grading.
-/

open FoamCat Knot CategoryTheory Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

variable {N : ℕ} {k : Type} [Field k] {n : ℕ}

/-- The mirror of an associated link of the sphere is the associated link of the mirror. -/
theorem associatedSphereLink_mirror_apply (L : Link (𝓡 3) R3 n) (i : Fin n) (s : ℝ) :
    L.mirror.associatedSphereLink i s = mirrorSphere (L.associatedSphereLink i s) := by
  rw [Link.Isotopy.associatedSphereLink_coe, Link.Isotopy.associatedSphereLink_coe,
    mirrorSphere_stereoInv, mirror_apply]

/-- An isotopy of links of the sphere between two mirrored links, mirrored back. -/
def mirrorSphereIsotopy {A B : Link (𝓡 3) R3 n}
    (f : A.associatedSphereLink.Isotopy B.associatedSphereLink) :
    A.mirror.associatedSphereLink.Isotopy B.mirror.associatedSphereLink where
  toFun t := (f.toFun t).mapDiffeo mirrorSphere
  contMDiff' i :=
    (mirrorSphere.contMDiff.comp (f.contMDiff' i)).congr fun _ => Link.mapDiffeo_apply ..
  start' := by
    obtain ⟨ε, hε, h⟩ := f.start'
    exact ⟨ε, hε, fun t ht => Link.ext fun i s => by
      rw [Link.mapDiffeo_apply, h t ht, associatedSphereLink_mirror_apply]⟩
  finish' := by
    obtain ⟨ε, hε, h⟩ := f.finish'
    exact ⟨ε, hε, fun t ht => by rw [h t ht]⟩
  isReparametrization' := by
    obtain ⟨σ, θ, hθ⟩ := f.isReparametrization'
    exact ⟨σ, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => by
      rw [Link.mapDiffeo_apply, associatedSphereLink_mirror_apply, (hθ i).2.2.2 t]⟩⟩

/-- The isotopies of the sphere of mirrored isotopies are mirrored isotopies of the sphere. -/
theorem toSphere_mirrorIsotopy {A B : Link (𝓡 3) R3 n} (f : A.Isotopy B) :
    (mirrorIsotopy f).toSphere = mirrorSphereIsotopy f.toSphere := by
  have e : (mirrorIsotopy f).toSphere.toFun = (mirrorSphereIsotopy f.toSphere).toFun :=
    funext fun t => Link.ext fun i s => by
      show (f.toFun t).mirror.associatedSphereLink i s = _
      rw [associatedSphereLink_mirror_apply]
      exact (Link.mapDiffeo_apply ..).symm
  revert e
  generalize (mirrorIsotopy f).toSphere = a
  generalize mirrorSphereIsotopy f.toSphere = b
  intro e
  cases a
  cases b
  cases e
  rfl

/-- Isotopies that are isotopic in the sphere have mirrors that are. -/
theorem isIsotopic_toSphere_mirror {A B : Link (𝓡 3) R3 n} {f g : A.Isotopy B}
    (h : f.toSphere.IsIsotopic g.toSphere) :
    (mirrorIsotopy f).toSphere.IsIsotopic (mirrorIsotopy g).toSphere := by
  obtain ⟨F, h0, h1, hF⟩ := h
  rw [toSphere_mirrorIsotopy, toSphere_mirrorIsotopy]
  exact ⟨fun u => mirrorSphereIsotopy (F u), congrArg _ h0, congrArg _ h1, fun i =>
    (mirrorSphere.contMDiff.comp (hF i)).congr fun _ => Link.mapDiffeo_apply ..⟩

/-- The mirror commutes with turns about the vertical axis. -/
theorem mirrorMap_turn (θ : ℝ) (x : R3) : mirrorMap (turn θ x) = turn θ (mirrorMap x) := by
  ext i
  fin_cases i <;> simp [turn, mirrorMap_apply]

/-- The mirror of the track of a turn is one. -/
theorem isTurnTrack_mirrorCobordism {L M : SpaceLink} {a : ℝ} {θ : ℝ → ℝ}
    {S : LinkCobordism L.2 M.2} (h : IsTurnTrack a θ S) :
    IsTurnTrack (L := ⟨L.1, L.2.mirror⟩) (M := ⟨M.1, M.2.mirror⟩) a θ (mirrorCobordism S) := by
  refine ⟨h.1, h.2.1, fun t x => ?_⟩
  rw [mem_mirrorCobordism, h.2.2]
  simp only [carrier_mirror, Set.image_image, Set.mem_image]
  exact exists_congr fun y => and_congr_right fun _ =>
    ⟨fun e => by rw [← mirrorMap_turn, e, mirrorMap_mirrorMap],
      fun e => by rw [← e, ← mirrorMap_turn, mirrorMap_mirrorMap]⟩

variable (hM : Ball.HasLinkMaps N k)

/-- The map of the mirror of a cobordism. -/
def mirrorMapOf {L M : SpaceLink} (S : LinkCobordism L.2 M.2) :
    LinkKhR N k L.2.mirror →ₗ[k] LinkKhR N k M.2.mirror :=
  linkMap hM (mirrorCobordism S)

/-- Isotopic cobordisms have mirrors with one map. -/
theorem mirrorMapOf_isotopic {L M : SpaceLink} {S T : LinkCobordism L.2 M.2}
    (h : S.IsotopicB T) : mirrorMapOf hM S = mirrorMapOf hM T :=
  linkMap_isotopic hM (isotopicB_mirrorCobordism h)

/-- The link of space of the mirror. -/
abbrev mirrorSpaceLink (L : SpaceLink) : SpaceLink := ⟨L.1, L.2.mirror⟩

/-- **The foam homology of mirrors, as a link homology in space.** -/
abbrev mirrorTheory (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
    (hturn : ∀ n, ForgetsTurns (linkFunctor hM n)) : SpaceTheory k where
  space L h := ModuleCat.of k (column (N := N) (k := k) L.2.mirror h)
  part L h j := (coarsePart L.2.mirror h j).comap (column L.2.mirror h).subtype
  part_isInternal' L h := isInternal_coarsePart L.2.mirror h
  map S h := (linkMap hM (mirrorCobordism S)).restrict (linkMap_mem_column hM _ h)
  map_isotopic' {L M} _ _ e :=
    (linkTheory hM hN hblind hturn).map_isotopic' (L := mirrorSpaceLink L)
      (M := mirrorSpaceLink M) _ _ (isotopicB_mirrorCobordism e)
  map_cylinder' L h :=
    (congrFun ((linkTheory hM hN hblind hturn).map_isotopic' (L := mirrorSpaceLink L)
      (M := mirrorSpaceLink L) _ _ (mirrorCobordism_cylinder L.2)) h).trans
      ((linkTheory hM hN hblind hturn).map_cylinder' (mirrorSpaceLink L) h)
  map_stack' {L M P} S T h :=
    (congrFun ((linkTheory hM hN hblind hturn).map_isotopic' (L := mirrorSpaceLink L)
      (M := mirrorSpaceLink P) _ _ (mirrorCobordism_stack S T)) h).trans
      ((linkTheory hM hN hblind hturn).map_stack' (L := mirrorSpaceLink L)
        (M := mirrorSpaceLink M) (N := mirrorSpaceLink P) _ _ h)
  map_part' {L M} S h j := by
    have e := (linkTheory hM hN hblind hturn).map_part' (L := mirrorSpaceLink L)
      (M := mirrorSpaceLink M) (mirrorCobordism S) h j
    rwa [eulerCharacteristic_mirrorCobordism] at e
  map_toSphere' {_ _ _} f g {L M} S T hS hT e :=
    (linkTheory hM hN hblind hturn).map_toSphere' (mirrorIsotopy f) (mirrorIsotopy g)
      (L := mirrorSpaceLink L) (M := mirrorSpaceLink M) (mirrorCobordism S) (mirrorCobordism T)
      (isTrackOf_mirrorCobordism hS) (isTrackOf_mirrorCobordism (f := g) (S := T) hT)
      (isIsotopic_toSphere_mirror e)
  map_turn' {L} θ S e h :=
    (linkTheory hM hN hblind hturn).map_turn' (L := mirrorSpaceLink L) θ (mirrorCobordism S)
      (isTurnTrack_mirrorCobordism e) h

variable (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

/-- A class of the theory as a class of the mirror. -/
def classMap (L : SpaceLink) (h : ℤ) :
    (mirrorTheory hM hN hblind hturn).space L h →ₗ[k] LinkKhR N k L.2.mirror :=
  (column (N := N) (k := k) L.2.mirror h).subtype

theorem classMap_injective (L : SpaceLink) (h : ℤ) :
    Function.Injective (classMap hM hN hblind hturn L h) :=
  Submodule.subtype_injective _

/-- The map of the theory is the map of the mirror image. -/
theorem classMap_map {L M : SpaceLink} (S : LinkCobordism L.2 M.2) (h : ℤ)
    (x : (mirrorTheory hM hN hblind hturn).space L h) :
    classMap hM hN hblind hturn M h ((mirrorTheory hM hN hblind hturn).map S h x) =
      mirrorMapOf hM S (classMap hM hN hblind hturn L h x) :=
  rfl

theorem classMap_mem_column (L : SpaceLink) (h : ℤ)
    (x : (mirrorTheory hM hN hblind hturn).space L h) :
    classMap hM hN hblind hturn L h x ∈ column L.2.mirror h :=
  Subtype.property _

/-- The classes of quantum degree `-j` in a column. -/
def exactPart (L : SpaceLink) (h j : ℤ) :
    Submodule k ((mirrorTheory hM hN hblind hturn).space L h) :=
  (LinkKhR.part (N := N) (k := k) L.2.mirror (h, -j)).comap (classMap hM hN hblind hturn L h)

theorem part_le_column (L : Link (𝓡 3) R3 n) (h q : ℤ) :
    LinkKhR.part (N := N) (k := k) L (h, q) ≤ column L h :=
  le_iSup (fun q => LinkKhR.part (N := N) (k := k) L (h, q)) q

theorem isInternal_exactPart (L : SpaceLink) (h : ℤ) :
    DirectSum.IsInternal (exactPart hM hN hblind hturn L h) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  set c := classMap hM hN hblind hturn L h
  constructor
  · refine fun j => Submodule.disjoint_def.2 fun x hx hx' =>
      classMap_injective hM hN hblind hturn L h
        ((DirectSum.ext_component k fun p => ?_ : c x = 0).trans (map_zero c).symm)
    refine Eq.trans ?_ (map_zero (component (N := N) (k := k) L.2.mirror p)).symm
    show component L.2.mirror p (c x) = 0
    by_cases hp : p = (h, -j)
    · subst hp
      have key : (⨆ (i) (_ : i ≠ j), exactPart hM hN hblind hturn L h i) ≤
          (LinearMap.ker (component L.2.mirror (h, -j))).comap c :=
        iSup₂_le fun i hi => Submodule.comap_mono
          (part_le_ker_component _ (by simpa using hi))
      exact key hx'
    · exact part_le_ker_component L.2.mirror (Ne.symm hp) hx
  · refine eq_top_iff.2 fun x _ => ?_
    have hle : column (N := N) (k := k) L.2.mirror h ≤
        (⨆ j, exactPart hM hN hblind hturn L h j).map c := by
      refine iSup_le fun q y hy => ?_
      rw [Submodule.map_iSup]
      refine Submodule.mem_iSup_of_mem (-q)
        ⟨(⟨y, part_le_column _ _ _ hy⟩ : column (N := N) (k := k) L.2.mirror h), ?_, rfl⟩
      show y ∈ LinkKhR.part L.2.mirror (h, - -q)
      rwa [neg_neg]
    obtain ⟨y, hy, e⟩ := hle (classMap_mem_column hM hN hblind hturn L h x)
    rwa [← classMap_injective hM hN hblind hturn L h e]

/-- **The exact quantum grading of the theory**, moved by `(N - 1) χ`. -/
def mirrorGrading : Grading (mirrorTheory hM hN hblind hturn) ((N : ℤ) - 1) where
  part := exactPart hM hN hblind hturn
  part_isInternal' := isInternal_exactPart hM hN hblind hturn
  map_part' {L M} S h j := by
    rintro _ ⟨x, hx, rfl⟩
    have e := hM.mem_part (isKhRMap_linkMap hM (mirrorCobordism S)) _ _
      (show classMap hM hN hblind hturn L h x ∈ LinkKhR.part L.2.mirror (h, -j) from hx)
    rw [eulerCharacteristic_mirrorCobordism, Prod.mk_add_mk, add_zero] at e
    show linkMap hM (mirrorCobordism S) (classMap hM hN hblind hturn L h x) ∈
      LinkKhR.part M.2.mirror _
    convert e using 3
    ring

end FurtherProofs.LasagnaAlgebra

end
