/-
The lasagna machine over a commutative ring: mirror theory (foam homology).
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorTheory
import Canon.Lemmas.KhovanovStudies.RingMachine.Algebra.Grading
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.LinkTheory
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Image

/-!
# Over a commutative ring: mirror theory

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorTheory`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `mirrorMapOf`: the map of the mirror of a cobordism.
* `mirrorTheory`: **The foam homology of mirrors, as a link homology in space.**
* `classMap`: a class of the theory as a class of the mirror.
* `classMap_map`: the map of the theory is the map of the mirror image.
-/

open FoamCat Knot CategoryTheory Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff Real

noncomputable section

open FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

variable (hM : Ball.HasLinkMaps N k)

/-- The map of the mirror of a cobordism. -/
def mirrorMapOf {L M : SpaceLink} (S : LinkCobordism L.2 M.2) :
    LinkKhR N k L.2.mirror →ₗ[k] LinkKhR N k M.2.mirror :=
  linkMap hM (mirrorCobordism S)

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

end KhovanovStudies.RingMachine

end
