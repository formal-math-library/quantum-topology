/-
The unit of the product of the mirrored theory.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.EmptyClass
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.MirrorProduct

/-!
# The unit of the product

The homology of a link without components is spanned by the class that is the class of the empty
foam at every picture.  Beside such a link a picture of a second link is a picture of the union,
so this class is a unit of the product of separated links and of the mirrored theory.

## Main definitions and results

* `KhovanovStudies.LasagnaAlgebra.linkUnit`: the class of a link without components.
* `KhovanovStudies.LasagnaAlgebra.sideMul_linkUnit`: **it is a unit of the product.**
* `KhovanovStudies.LasagnaAlgebra.mirrorOne`: the unit of the mirrored theory, with
  `mirrorOne_spans`, `mirrorOne_mem_exactPart`, `mirrorMul_one`.
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball Set
open GlFoam.Witness (emptyDiagram)
open FurtherProofs.LasagnaAlgebra
open scoped Manifold ContDiff Real

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k]

/-! ## Links without components -/

/-- The pictures of a link without components have no points and the empty diagram. -/
theorem emptyPicture_facts {A : SpaceLink} (hA : A.1 = 0) (P : LinkPicture A.2) :
    P.track.carrier = ∅ ∧ P.target.link.carrier = ∅ ∧ P.target.diagram = emptyDiagram := by
  obtain ⟨n, L⟩ := A
  obtain rfl : n = 0 := hA
  obtain ⟨L₀, L₁, φ, hφ⟩ := P.isTrack
  obtain ⟨h, h'⟩ := EmptyMovie.track_eq_empty hφ
  exact ⟨h, h', (EmptyMovie.facts_of_carrier_eq_empty _ h').2⟩

/-- A positive chart on a surface without points is one on every surface. -/
theorem isPositiveChart_of_empty {S S' : Set (R3 × ℝ)}
    {c c' : R3 × ℝ → ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ)}
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ} (hφ : IsPositiveChart S c V φ) (hS : S = ∅) :
    IsPositiveChart S' c' V φ := by
  obtain rfl : V = ∅ := eq_empty_iff_forall_notMem.2 fun q hq => by
    have h := hφ.mapsTo hq
    rw [hS] at h
    exact h
  exact ⟨isOpen_empty, contDiffOn_empty, injOn_empty _, fun V' hV' _ =>
    ⟨∅, isOpen_empty, by rw [subset_empty_iff.1 hV', image_empty, inter_empty]⟩,
    fun q hq => hq.elim⟩

variable (hone : HasOneMovieMap N k) (hD : HasMovieDegree N k) {A : SpaceLink} (hA : A.1 = 0)

include hone hD hA in
/-- A link without components has a class that is the class of the empty foam at every picture. -/
theorem exists_linkUnit :
    ∃ x : LinkKhR N k A.2, ∀ P : LinkPicture A.2, HEq (LinkKhR.eval P x) (emptyUnit N k) := by
  obtain ⟨P₀, -, -⟩ := exists_linkPicture_mem A.2 isOpen_univ fun x _ => mem_univ x
  obtain ⟨h₀, hc₀, -⟩ := emptyPicture_facts hA P₀
  obtain ⟨w, hw⟩ := EmptyMovie.exists_class P₀.target hc₀ (emptyUnit N k)
  obtain ⟨x, rfl⟩ := (eval_bijective hone hD P₀).2 w
  refine ⟨x, fun P => ?_⟩
  obtain ⟨h₁, hc₁, -⟩ := emptyPicture_facts hA P
  obtain ⟨S, f, hS, hf⟩ := EmptyMovie.exists_movie (N := N) (k := k) P₀.target P.target hc₀ hc₁
  have hst : (P₀.track.stack S).IsotopicB P.track := EmptyMovie.isotopicB_of_empty
    (eq_empty_iff_forall_notMem.2 fun p hp => hp.elim
      (fun h => (eq_empty_iff_forall_notMem.1 h₀ _ h.2 :))
      fun h => (eq_empty_iff_forall_notMem.1 hS _ h.2 :)) h₁
  rw [← LinkKhR.map_eval_eq x hf hst]
  exact (EmptyMovie.eq_id hf hc₀ hc₁ hS _).trans hw

/-- **The class of a link without components.** -/
def linkUnit : LinkKhR N k A.2 :=
  (exists_linkUnit hone hD hA).choose

/-- Its value at every picture is the class of the empty foam. -/
theorem eval_linkUnit (P : LinkPicture A.2) :
    HEq (LinkKhR.eval P (linkUnit hone hD hA)) (emptyUnit N k) :=
  (exists_linkUnit hone hD hA).choose_spec P

/-- It has bidegree `(0, 0)`. -/
theorem linkUnit_mem_part : linkUnit hone hD hA ∈ LinkKhR.part A.2 (0, 0) := by
  refine mem_part_of_forall fun P => ?_
  have h := (emptyPicture_facts hA P).2.2
  have e := eval_linkUnit hone hD hA P
  revert e
  generalize LinkKhR.eval P (linkUnit hone hD hA) = u
  generalize P.target.diagram = D at h u
  subst h
  intro e
  rw [eq_of_heq e]
  exact emptyUnit_mem_part N k

/-- It is not zero. -/
theorem linkUnit_ne_zero : linkUnit hone hD hA ≠ 0 := by
  intro h0
  obtain ⟨P, -, -⟩ := exists_linkPicture_mem A.2 isOpen_univ fun x _ => mem_univ x
  have h := (emptyPicture_facts hA P).2.2
  have e := eval_linkUnit hone hD hA P
  rw [h0, map_zero] at e
  revert e
  generalize P.target.diagram = D at h
  subst h
  exact fun e => emptyUnit_ne_zero N k (eq_of_heq e).symm

/-- It spans the homology of the link. -/
theorem exists_eq_smul_linkUnit (x : LinkKhR N k A.2) : ∃ a : k, x = a • linkUnit hone hD hA := by
  obtain ⟨P, -, -⟩ := exists_linkPicture_mem A.2 isOpen_univ fun x _ => mem_univ x
  suffices h : ∃ a : k, LinkKhR.eval P x = a • LinkKhR.eval P (linkUnit hone hD hA) from
    h.imp fun a ha => eval_injective hone P (ha.trans (map_smul _ _ _).symm)
  have h := (emptyPicture_facts hA P).2.2
  have e := eval_linkUnit hone hD hA P
  revert e
  generalize LinkKhR.eval P (linkUnit hone hD hA) = u
  generalize LinkKhR.eval P x = z
  generalize P.target.diagram = D at h u z
  subst h
  intro e
  rw [eq_of_heq e]
  exact exists_eq_smul_emptyUnit N k z

/-- A link without components beside another gives a union with the slices of that one. -/
theorem isSliceAt_join {K₀ K₁ : Canon.Link} {T : Canon.LinkCobordism K₀ K₁} {t : ℝ}
    {B : SpaceLink} (hA : A.1 = 0) (h : IsSeparated A B)
    (hT : T.IsSliceAt t B.2.toPeriodOne) : T.IsSliceAt t (A.join B h).2.toPeriodOne := by
  refine ⟨hT.1.trans ?_, fun i s => ?_⟩
  · rw [Link.image_toPeriodOne, Link.image_toPeriodOne]
    ext x
    rw [SpaceLink.mem_carrier_join, or_iff_right fun hx => ?_]
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact absurd i.isLt (by omega)
  · refine Fin.addCases (fun a => absurd a.isLt (by omega)) (fun j => ?_) i
    have e : (A.join B h).2.toPeriodOne.curve (Fin.natAdd A.1 j) = B.2.toPeriodOne.curve j :=
      funext fun r => Link.append_natAdd A.2 B.2 h.disjoint j _
    rw [e]
    exact hT.2 j s

variable (hM : HasLinkMaps N k) (hμ : IsMovieNatural (diagramMul N k))

include hM hμ in
set_option maxHeartbeats 800000 in
/-- **The class of a link without components is a unit of the product of separated links.** -/
theorem sideMul_linkUnit {B : SpaceLink} (h : IsSeparated A B) {U : Link (𝓡 3) R3 (A.1 + B.1)}
    (e : U = (A.join B h).2) {C : LinkCobordism B.2 U}
    (hC : ∀ t x, (x, t) ∈ C.carrier ↔ x ∈ B.2.carrier) (y : LinkKhR N k B.2) :
    linkCast e.symm (sideMul hone hD h (linkUnit hone hD hA) y) = linkMap hM C y := by
  subst e
  obtain ⟨c, hAc, hBc⟩ := id h
  obtain ⟨P, hP, -⟩ := exists_linkPicture_mem A.2 isOpen_univ fun x _ => mem_univ x
  obtain ⟨hP₀, hPc, hPd⟩ := emptyPicture_facts hA P
  obtain ⟨Q₀, hQ₀, hQc⟩ := exists_linkPicture_mem B.2
    (isOpen_lt (g := fun x : R3 => x 0) continuous_const (by fun_prop)) hBc
  obtain ⟨w, hw⟩ := exists_tail_gt Q₀.target
  set Q := translatedPicture Q₀ w
  obtain ⟨T, hT⟩ := Q.track.exists_sameFrames_of_isSliceAt (M₀ := (A.join B h).2)
    (M₁ := Q.target.link) (isSliceAt_join hA h Q.track.toSlab.slice_zero) Q.track.toSlab.slice_one
  have hTu : IsUnionOf (L := A) (L' := ⟨_, P.target.link⟩) (K := B) (K' := ⟨_, Q.target.link⟩)
      (U := A.join B h) (U' := ⟨_, Q.target.link⟩) T P.track Q.track :=
    ⟨by rw [hP₀, empty_union, hT.carrier_eq], fun V φ hφ => isPositiveChart_of_empty hφ hP₀,
      fun V φ hφ => hT.isPositiveChart hφ⟩
  obtain ⟨L₁, f, hf⟩ := hTu.isTrack hP hQ₀ (by rw [hP₀]; exact empty_disjoint _)
  have hbeside : FurtherProofs.SplitProduct.IsBeside P.target Q.target Q.target := by
    refine ⟨by rw [hPc, empty_union], hPd ▸ isSideBySide_empty hw, fun p hp => ?_, fun _ _ => rfl⟩
    rw [hPd] at hp
    obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact i.elim0
  let σ : SplitPictures h c c :=
    ⟨P, Q, ⟨Q.target, T, _, L₁, f, hf⟩, hbeside, hTu, fun p hp => by rw [hP₀] at hp; exact hp.elim,
      fun p hp => hQc p hp⟩
  refine eval_injective hone σ.whole ?_
  show LinkKhR.eval σ.whole (sideMul hone hD h (linkUnit hone hD hA) y) = _
  rw [eval_sideMul hone hD hμ hM h le_rfl σ]
  obtain ⟨C₀, hC₀⟩ := (LinkCobordism.cylinder B.2).exists_sameFrames_of_isSliceAt (M₀ := B.2)
    (M₁ := (A.join B h).2) (LinkCobordism.cylinder B.2).toSlab.slice_zero
    (isSliceAt_join hA h (LinkCobordism.cylinder B.2).toSlab.slice_one)
  have hiso : (Q.track.stack (LinkCobordism.cylinder Q.target.link)).IsotopicB (C.stack T) := by
    have h₁ : C.IsotopicB C₀ := IsProductOver.isotopicB (L := B) (L' := A.join B h) hC
      fun t x => by rw [← hC₀.carrier_eq]; exact Iff.rfl
    exact ((LinkCobordism.isotopic_stack_cylinder _).symm.comp
      (LinkCobordism.isotopic_cylinder_stack _)).comp
        ((hC₀.stack hT).isotopicB.comp (h₁.symm.stack_left T))
  have key := isKhRMap_linkMap hM C y Q σ.whole _ LinearMap.id (isMovieMap_cylinder k Q.target) hiso
  refine Eq.trans ?_ key
  have hu := eval_linkUnit hone hD hA P
  have hQu : Q.target.diagram.IsUncoloured := Q.target.uncoloured
  revert hu
  show HEq (LinkKhR.eval P (linkUnit hone hD hA)) (emptyUnit N k) →
    FurtherProofs.SplitProduct.splitMul N k hbeside.sideBySide
      (LinkKhR.eval P (linkUnit hone hD hA)) (LinkKhR.eval Q y) = LinkKhR.eval Q y
  generalize hbeside.sideBySide = hs
  generalize LinkKhR.eval P (linkUnit hone hD hA) = u
  generalize P.target.diagram = D at hPd hs u
  subst hPd
  intro hu
  rw [eq_of_heq hu]
  exact splitMul_emptyUnit hQu hs _

/-! ## The mirrored theory -/

variable (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

/-- **The unit of the mirrored theory.** -/
def mirrorOne (L : SpaceLink) (hL : L.1 = 0) :
    (mirrorTheory hM hN hblind hturn).space L 0 :=
  ⟨linkUnit hone hD (A := mirrorSpaceLink L) hL,
    part_le_column _ 0 0 (linkUnit_mem_part hone hD (A := mirrorSpaceLink L) hL)⟩

/-- It lies in the exact quantum degree zero. -/
theorem mirrorOne_mem_exactPart (L : SpaceLink) (hL : L.1 = 0) :
    mirrorOne hone hD hM hN hblind hturn L hL ∈ exactPart hM hN hblind hturn L 0 0 := by
  show linkUnit hone hD (A := mirrorSpaceLink L) hL ∈ LinkKhR.part L.2.mirror (0, -0)
  rw [neg_zero]
  exact linkUnit_mem_part hone hD (A := mirrorSpaceLink L) hL

set_option maxHeartbeats 800000 in
/-- **It spans the homology of the link without components**, which sits in bidegree `(0, 0)`. -/
theorem mirrorOne_spans (L : SpaceLink) (hL : L.1 = 0) :
    mirrorOne hone hD hM hN hblind hturn L hL ∈ (mirrorTheory hM hN hblind hturn).part L 0 0 ∧
      mirrorOne hone hD hM hN hblind hturn L hL ≠ 0 ∧
      Submodule.span k {mirrorOne hone hD hM hN hblind hturn L hL} = ⊤ ∧
      ∀ h ≠ 0, Subsingleton ((mirrorTheory hM hN hblind hturn).space L h) := by
  refine ⟨?_, fun e => linkUnit_ne_zero hone hD (A := mirrorSpaceLink L) hL
    (congrArg Subtype.val e), eq_top_iff.2 fun x _ => ?_, fun h hh => ⟨fun x x' => ?_⟩⟩
  · exact Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem
      (by simp) (linkUnit_mem_part hone hD (A := mirrorSpaceLink L) hL)))
  · obtain ⟨a, ha⟩ := exists_eq_smul_linkUnit hone hD (A := mirrorSpaceLink L) hL x.1
    exact Submodule.mem_span_singleton.2 ⟨a, Subtype.ext ha.symm⟩
  · suffices h0 : ∀ z : (mirrorTheory hM hN hblind hturn).space L h, z.1 = 0 from
      Subtype.ext ((h0 x).trans (h0 x').symm)
    intro z
    obtain ⟨a, ha⟩ := exists_eq_smul_linkUnit hone hD (A := mirrorSpaceLink L) hL z.1
    have hcol : column (N := N) (k := k) L.2.mirror h ≤
        LinearMap.ker (component L.2.mirror (0, 0)) :=
      iSup_le fun q => part_le_ker_component _ fun e => hh (congrArg Prod.fst e)
    have h1 : component L.2.mirror (0, 0) z.1 = 0 := hcol z.2
    have hm : z.1 ∈ LinkKhR.part (N := N) (k := k) L.2.mirror ((0 : ℤ), (0 : ℤ)) :=
      ha.symm ▸ Submodule.smul_mem _ a (linkUnit_mem_part hone hD (A := mirrorSpaceLink L) hL)
    refine (DirectSum.ext_component k fun p => ?_ : z.1 = 0)
    refine Eq.trans ?_ (map_zero (component (N := N) (k := k) L.2.mirror p)).symm
    show component L.2.mirror p z.1 = 0
    by_cases hp : p = ((0 : ℤ), (0 : ℤ))
    · subst hp
      exact h1
    · exact part_le_ker_component L.2.mirror (Ne.symm hp) hm

include hμ in
/-- **An empty first factor is a unit.** -/
theorem mirrorMul_one {L K : SpaceLink} (hL : L.1 = 0) (h : IsSeparated L K) {c : ℤ}
    (hc : 0 + c = c) (C : LinkCobordism K.2 (L.join K h).2) (hC : IsProductOver C)
    (y : (mirrorTheory hM hN hblind hturn).space K c) :
    mirrorMul hone hD hM hμ hN hblind hturn h hc (mirrorOne hone hD hM hN hblind hturn L hL) y =
      (mirrorTheory hM hN hblind hturn).map C c y :=
  Subtype.ext (sideMul_linkUnit hone hD (A := mirrorSpaceLink L) hL hM hμ (isSeparated_mirror h)
    (mirror_join h) (C := mirrorCobordism C)
    (fun t x => ((mem_mirrorCobordism C (x, t)).trans (hC t _)).trans
      (mem_carrier_mirror K.2 x).symm) _)

end KhovanovStudies.LasagnaAlgebra

end
