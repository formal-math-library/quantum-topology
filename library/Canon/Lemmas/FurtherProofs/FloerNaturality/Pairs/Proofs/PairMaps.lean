/-
Diffeomorphisms act on the complexes of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.TrivialMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.MovedPairs

/-!
# Diffeomorphisms and the complexes of pairs

A pair of handlebodies is read on the surface of a diagram.  A diffeomorphism of the based surface
carries the circles, the generators and the settings of the pair to those of the image.  So it gives
isomorphisms of the complexes of the two pairs, which compose.  For a diffeomorphism that is
isotopic to the identity they are the identifications of the transitive system.

## Main definitions

* `FurtherProofs.FloerNaturality.readMotion`: the diffeomorphism of the surface of the diagram.
* `FurtherProofs.FloerNaturality.pairMap`: the isomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.carries_pair`: the system of a pair is carried along.
* `FurtherProofs.FloerNaturality.pairMap_trans`: the isomorphisms compose.
* `FurtherProofs.FloerNaturality.pairMap_of_isTrivial`: isotopies act as the identifications.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {X : SurfaceMotion E} {g : Diffeo F F}
  (hX : ∀ x, g (d x) = d (X.map x)) {P P' : BodyPair F} (hP : BodyPair.move g P = P')

include hX in
/-- The circles of a handlebody are carried to those of its image. -/
theorem Body.IsReadBy.family {V : Body F} {c : CircleFamily E} (h : V.IsReadBy d c) :
    Body.IsReadBy (V.map g.loops) d (X.family c) := by
  obtain ⟨a, ha, hr⟩ := h.map g
  refine ⟨a, ha, fun i => (hr i).trans ?_⟩
  rw [← range_comp, ← range_comp]
  exact congrArg range (funext fun t => hX _)

include hX in
/-- Pulled back classes. -/
theorem pullback_toMap (κ : H1 F) :
    pullback X.toMap (pullback (d.toHomeomorph : C(E.Surface, F)) κ) =
      pullback (d.toHomeomorph : C(E.Surface, F)) (g.pullback κ) := by
  rw [← pullback_comp]
  refine Eq.trans ?_ (pullback_comp _ _ _)
  exact congrArg (pullback · κ) (ContinuousMap.ext fun x => (hX x).symm)

include hX hP in
/-- A diffeomorphism carries the pairings of a pair to those of its image. -/
theorem push_mem_pairPairings {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : χ ∈ pairPairings d P) : X.push χ ∈ pairPairings d P' := by
  subst hP
  obtain ⟨κ, hκ, hχ⟩ := hχ
  obtain ⟨κ, rfl⟩ := g.pullback_surjective κ
  exact ⟨κ, (congrArg g.label hκ).trans (g.label_chernLabel _ _ _), hχ.map X (pullback_toMap hX κ)⟩

include hk hd hX hP in
/-- **A diffeomorphism carries the system of a pair** to that of its image. -/
theorem carries_pair : X.Carries m (pairTuples d m P) (IsPairSetting d m P)
    (bodyCircles d m P.lower) (bodyCircles d m P.upper) (pairTuples d m P') (IsPairSetting d m P')
    (bodyCircles d m P'.lower) (bodyCircles d m P'.upper) := by
  subst hP
  obtain ⟨κ, hκ⟩ := P.exists_label
  obtain ⟨κ, rfl⟩ := g.pullback_surjective κ
  have key : ∀ {V : Body F} (_ : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F),
      V.IsCompleteSystem a), AreEquivalentFamilies (E.w m) (bodyCircles d m (V.map g.loops))
        (X.family (bodyCircles d m V)) := fun hV => by
    have h := bodyCircles_spec hk hd hV
    exact (h.2.family hX).areEquivalentFamilies_bodyCircles hk hd fun i =>
      isSmoothEmbedding_comp_surfaceDiffeomorph X.map (h.1.isSmoothEmbedding i)
  have hl := key P.exists_lower
  have hu := key P.exists_upper
  refine ⟨fun h => hl.trans (X.areEquivalentFamilies h),
    fun h => hu.trans (X.areEquivalentFamilies h), ?_, ?_⟩
  · exact fun ⟨χ, hχ, h⟩ => ⟨X.push χ, push_mem_pairPairings hX rfl hχ, h.map X hl hu⟩
  · intro a b ha hb hx ha' hb' x hxt
    have hκ' : (BodyPair.move g P).label = chernLabel (BodyPair.move g P).lower
      (BodyPair.move g P).upper κ := (congrArg g.label hκ).trans (g.label_chernLabel _ _ _)
    rw [pairTuples_eq hk hd hκ ha hb hx ha' hb', pairTuples_eq hk hd hκ' (X.isDiagramFamily ha)
      (X.isDiagramFamily hb) (X.crosses ha hb hx) (hl.trans (X.areEquivalentFamilies ha'))
      (hu.trans (X.areEquivalentFamilies hb')), ← pullback_toMap hX]
    have h := mem_chernTuples_pushforward_iff X.map X.isOrientationPreservingOn ha hb hx m
      (pullback (d.toHomeomorph : C(E.Surface, F)) κ) hxt
    refine Iff.trans (iff_of_eq ?_) h
    exact congrArg (fun w => HasLabel _ (X.family a) (X.family b) w _) (congrFun X.comp_w m).symm

/-- **A diffeomorphism of the based surface**, read on the surface of the diagram. -/
def readMotion (g : Diffeo F F) : SurfaceMotion E where
  map := (d.trans g.toDiffeomorph).trans d.symm
  isOrientationPreservingOn := (hd.trans g).isOrientationPreservingOn hd
  comp_w := funext fun j => by
    have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
    obtain rfl : m = j := Subsingleton.elim _ _
    show d.symm (g (d (E.w m))) = E.w m
    rw [hd.map_point, show g F.point = F.point from g.map_point, ← hd.map_point, d.symm_apply_apply]

/-- Its values. -/
theorem apply_readMotion (g : Diffeo F F) (x : E.Surface) :
    g (d x) = d ((readMotion hk hd g).map x) :=
  (d.apply_symm_apply _).symm

/-- Motions with the same values are equal. -/
theorem SurfaceMotion.ext {X X' : SurfaceMotion E} (h : ∀ x, X.map x = X'.map x) : X = X' := by
  obtain ⟨g, _, _⟩ := X
  obtain ⟨g', _, _⟩ := X'
  obtain rfl : g = g' := Diffeomorph.ext h
  rfl

/-- Isotopies of the based surface, read on the surface of the diagram. -/
theorem isTrivial_readMotion {g : Diffeo F F} (hg : g.IsTrivial) :
    (readMotion hk hd g).IsTrivial := by
  obtain ⟨A, B, hA, hB, hBA, hAB, hP, h0, h1⟩ := hg
  have hs : ∀ (C : ℝ × F → F), ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ C →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × E.Surface => d.symm (C (p.1, d p.2)) :=
    fun C hC => d.symm.contMDiff.comp
      (hC.comp (contMDiff_fst.prodMk (d.contMDiff.comp contMDiff_snd)))
  refine ⟨fun t =>
    { toFun := fun x => d.symm (A (t, d x))
      invFun := fun x => d.symm (B (t, d x))
      left_inv := fun x => by simp [hBA]
      right_inv := fun x => by simp [hAB]
      contMDiff_toFun := (hs A hA).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hs B hB).comp (contMDiff_const.prodMk contMDiff_id) },
    ⟨hs A hA, fun x => ?_, fun _ _ h => (h (mem_univ _)).elim, ?_⟩, Diffeomorph.ext fun x => ?_⟩
  · show d.symm (A (0, d x)) = x
    rw [h0, d.symm_apply_apply]
  · rintro t _ ⟨j, rfl⟩
    have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
    obtain rfl : m = j := Subsingleton.elim _ _
    show d.symm (A (t, d (E.w m))) = E.w m
    rw [hd.map_point, hP t _ rfl, ← hd.map_point, d.symm_apply_apply]
  · exact congrArg d.symm (h1 _)

include hd in
/-- Isotopies of the surface of the diagram are read on the based surface. -/
theorem SurfaceMotion.IsTrivial.exists_diffeo (h : X.IsTrivial) :
    ∃ g : Diffeo F F, g.IsTrivial ∧ ∀ x, g (d x) = d (X.map x) := by
  have hw : X.map (E.w m) = E.w m := congrFun X.comp_w m
  obtain ⟨g, hg⟩ := hd.exists_diffeo (BasedSurface.IsReadOn.comp (v := E.w m) (hw.symm ▸ hd)
    X.isOrientationPreservingOn)
  obtain ⟨Φ, hΦ, hΦX⟩ := h
  have hs : ∀ (Ψ : ℝ × E.Surface → E.Surface), ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ Ψ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => d (Ψ (p.1, d.symm p.2)) :=
    fun Ψ hΨ => d.contMDiff.comp
      (hΨ.comp (contMDiff_fst.prodMk (d.symm.contMDiff.comp contMDiff_snd)))
  refine ⟨g, ⟨fun p => d (Φ p.1 (d.symm p.2)), fun p => d ((Φ p.1).symm (d.symm p.2)),
    hs (fun p => Φ p.1 p.2) hΦ.contMDiff, hs (fun p => (Φ p.1).symm p.2) fun p =>
      Manifold.contMDiffAt_symm_family hΦ.contMDiff BoundarylessManifold.isInteriorPoint,
    fun t x => by simp, fun t x => by simp, ?_, fun x => ?_, fun x => ?_⟩, hg⟩
  · rintro t _ rfl
    show d (Φ t (d.symm F.point)) = F.point
    rw [← hd.map_point, d.symm_apply_apply, hΦ.eq_of_mem t _ (mem_range_self m)]
  · show d (Φ 0 (d.symm x)) = x
    rw [hΦ.apply_zero, d.apply_symm_apply]
  · have h := hg (d.symm x)
    rw [d.apply_symm_apply] at h
    exact (congrArg (fun Ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface => d (Ψ (d.symm x)))
      hΦX).trans h.symm

section Maps

variable {f : Flavour} {P'' : BodyPair F}

include hk hd in
/-- Isotopies carry the system of a pair to itself. -/
theorem carries_pair_of_isTrivial (h : X.IsTrivial) : X.Carries m (pairTuples d m P)
    (IsPairSetting d m P) (bodyCircles d m P.lower) (bodyCircles d m P.upper) (pairTuples d m P)
    (IsPairSetting d m P) (bodyCircles d m P.lower) (bodyCircles d m P.upper) :=
  let ⟨_, hg, hX⟩ := h.exists_diffeo hd
  carries_pair hk hd hX (bodyPairs.move_of_isTrivial _ hg P)

/-- **The isomorphism of a diffeomorphism** of the based surface. -/
def pairMap (v : PairVertex d m f P) (v' : PairVertex d m f P') : v.complex ≅ v'.complex :=
  moveIso (carries_pair hk hd (apply_readMotion hk hd g) hP) (isSidedClass_isPairSetting hk hd)
    (hasReferences_isPairSetting hk hd) (isSidedClass_isPairSetting hk hd)
    (hasReferences_isPairSetting hk hd) v v'

/-- It is the isomorphism of the diffeomorphism of the surface of the diagram. -/
theorem moveIso_eq_pairMap (v : PairVertex d m f P) (v' : PairVertex d m f P') :
    moveIso (carries_pair hk hd hX hP) (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) v v' = pairMap hk hd hP v v' := by
  obtain rfl : X = readMotion hk hd g := SurfaceMotion.ext fun x =>
    d.injective ((hX x).symm.trans (apply_readMotion hk hd g x))
  rfl

/-- The isomorphisms are natural. -/
theorem vertexIso_pairMap (u v : PairVertex d m f P) (v' : PairVertex d m f P') :
    vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) u v ≪≫
      pairMap hk hd hP v v' = pairMap hk hd hP u v' :=
  vertexIso_moveIso _ _ _ _ _ u v v'

/-- The isomorphisms are natural. -/
theorem pairMap_vertexIso (v : PairVertex d m f P) (v' u' : PairVertex d m f P') :
    pairMap hk hd hP v v' ≪≫ vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) v' u' = pairMap hk hd hP v u' :=
  moveIso_vertexIso _ _ _ _ _ v v' u'

/-- **The isomorphism of a product** is the composite. -/
theorem pairMap_trans {g' : Diffeo F F} (hP' : BodyPair.move g' P' = P'')
    (hP'' : BodyPair.move (g.trans g') P = P'') (v : PairVertex d m f P) (v' : PairVertex d m f P')
    (v'' : PairVertex d m f P'') :
    pairMap hk hd hP v v' ≪≫ pairMap hk hd hP' v' v'' = pairMap hk hd hP'' v v'' :=
  (moveIso_trans _ _ _ _ _ _ _ _ v v' v'').trans (moveIso_eq_pairMap hk hd (fun x =>
    (congrArg g' (apply_readMotion hk hd g x)).trans (apply_readMotion hk hd g' _)) hP'' v v'')

/-- **Isotopies act as the identifications.** -/
theorem pairMap_of_isTrivial (hg : g.IsTrivial) (hP : BodyPair.move g P = P)
    (v v' : PairVertex d m f P) : pairMap hk hd hP v v' =
      vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v v' :=
  moveIso_eq_vertexIso _ _ (fun _ => carries_pair_of_isTrivial hk hd)
    (isTrivial_readMotion hk hd hg) v v'

end Maps

end FurtherProofs.FloerNaturality
