/-
Diffeomorphisms that reverse the orientation act on the complexes of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.TurnedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairMaps

/-!
# Mirrors and the complexes of pairs

From the other side of their common boundary the two handlebodies of a pair are exchanged, and the
boundary has the opposite orientation.  Let this surface be read on the old one by a diffeomorphism.
On the surface of a diagram this is a diffeomorphism that reverses the orientation.  It carries the
circles, the generators and the settings of the pair to those of the image of the pair from the
other side.  So it gives isomorphisms of the complexes of the two pairs.

## Main definitions

* `FurtherProofs.FloerNaturality.readMirror`: the diffeomorphism of the surface of the diagram.
* `FurtherProofs.FloerNaturality.pairMirror`: the isomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsReadOn.conj`: the conjugate surface is read from
  the other side.
* `FurtherProofs.FloerNaturality.carries_mirror`: the system of a pair is carried along.
* `FurtherProofs.FloerNaturality.pairMirror_pairMap`,
  `FurtherProofs.FloerNaturality.pairMap_pairMirror`: mirrors and diffeomorphisms of the based
  surface.
-/

open CategoryTheory Set Function Canon HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality Bruschlinsky
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- **The conjugate surface is read from the other side.** -/
theorem BasedSurface.IsReadOn.conj {F : BasedSurface} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {w : S} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (hd : F.IsReadOn w d) :
    F.reverse.IsReadOn (toConj S w) ((conjDiffeo S).symm.trans d) where
  map_point := hd.map_point
  exists_preserves := by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
    have : IsManifold 𝓘(ℝ, ℂ) ∞ (ConjSurface S) := RiemannSurface.isManifold_real
    obtain ⟨o, ho, h⟩ := hd.exists_preserves
    obtain ⟨o', ho'⟩ := Diag.exists_complexPositive_orientation (ConjSurface S)
    refine ⟨o', ho', fun x => ?_⟩
    exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h _)).comp
      (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (ho' x) (ho _)
        ((hasMFDerivAt_ofConj x).mfderiv.trans (hasMFDerivAt_toConj (S := S) x).mfderiv.symm)
        (det_mfderiv_toConj _))
      (d.mdifferentiable (by simp) _) ((conjDiffeo S).symm.mdifferentiable (by simp) _)

/-- The label of the pair from the other side, as the values of a class. -/
theorem BodyPair.label_turn {F : BasedSurface} (P : BodyPair F) {κ : H1 F}
    (hκ : P.label = chernLabel P.lower P.upper κ) :
    P.turn.label = chernLabel P.turn.lower P.turn.upper κ := by
  refine hκ.trans ?_
  rw [chernLabel, inf_comm]
  rfl

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {X : SurfaceMirror E}
  {g : Diffeo F.reverse F} (hX : ∀ x, g (d x) = d (X.map x)) {P P' : BodyPair F}
  (hP : BodyPair.move g P.turn = P')

include hX in
/-- The circles of a handlebody are carried to those of its image. -/
theorem Body.IsReadBy.mirror {V : Body F} {c : CircleFamily E} (h : V.IsReadBy d c) :
    Body.IsReadBy (F := F) (Subgroup.map g.loops V) d (X.family c) := by
  obtain ⟨b, hb, hbr⟩ := h
  obtain ⟨a, ha, hr⟩ := Body.IsReadBy.map (F := F.reverse) (d := d) ⟨b, hb.reverse, hbr⟩ g
  refine ⟨a, ha, fun i => (hr i).trans ?_⟩
  rw [← range_comp, ← range_comp]
  exact congrArg range (funext fun t => hX _)

include hX in
/-- Pulled back classes. -/
theorem pullback_mirror (κ : H1 F) :
    pullback X.toMap (pullback (d.toHomeomorph : C(E.Surface, F)) κ) =
      pullback (d.toHomeomorph : C(E.Surface, F)) (g.pullback κ) := by
  rw [← pullback_comp]
  refine Eq.trans ?_ (pullback_comp _ _ _)
  exact congrArg (pullback · κ) (ContinuousMap.ext fun x => (hX x).symm)

include hX hP in
/-- A mirror carries the pairings of a pair to those of its image. -/
theorem push_mem_pairPairings_mirror {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : χ ∈ pairPairings d P) : X.push χ ∈ pairPairings d P' := by
  subst hP
  obtain ⟨κ, hκ, hχ⟩ := hχ
  obtain ⟨κ, rfl⟩ := g.pullback_surjective κ
  exact ⟨κ, (congrArg g.label (P.label_turn hκ)).trans (g.label_chernLabel _ _ _),
    hχ.mirror X (pullback_mirror hX κ)⟩

include hk hd hX hP in
/-- **A mirror carries the system of a pair** to that of its image, where the two handlebodies
change places. -/
theorem carries_mirror : X.Carries m (pairTuples d m P) (IsPairSetting d m P)
    (bodyCircles d m P.lower) (bodyCircles d m P.upper) (pairTuples d m P') (IsPairSetting d m P')
    (bodyCircles d m P'.lower) (bodyCircles d m P'.upper) := by
  subst hP
  obtain ⟨κ, hκ⟩ := P.exists_label
  obtain ⟨κ, rfl⟩ := g.pullback_surjective κ
  have key : ∀ {V : Body F} (_ : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F),
      V.IsCompleteSystem a), AreEquivalentFamilies (E.w m)
        (bodyCircles (F := F) d m (Subgroup.map g.loops V)) (X.family (bodyCircles d m V)) :=
    fun hV => by
      have h := bodyCircles_spec hk hd hV
      exact (h.2.mirror hX).areEquivalentFamilies_bodyCircles hk hd fun i =>
        isSmoothEmbedding_comp_surfaceDiffeomorph X.map (h.1.isSmoothEmbedding i)
  have hl := key P.exists_lower
  have hu := key P.exists_upper
  refine ⟨fun h => hl.trans (X.areEquivalentFamilies h),
    fun h => hu.trans (X.areEquivalentFamilies h), ?_, ?_⟩
  · exact fun ⟨χ, hχ, h⟩ => ⟨X.push χ, push_mem_pairPairings_mirror hX rfl hχ,
      h.mirror X hχ.choose_spec.2.apply_realClass hl hu⟩
  · intro a b ha hb hx ha' hb' x hxt
    have hκ' : (BodyPair.move g P.turn).label = chernLabel (BodyPair.move g P.turn).lower
      (BodyPair.move g P.turn).upper κ :=
        (congrArg g.label (P.label_turn hκ)).trans (g.label_chernLabel _ _ _)
    rw [pairTuples_eq hk hd hκ ha hb hx ha' hb', pairTuples_eq hk hd hκ' (X.isDiagramFamily hb)
      (X.isDiagramFamily ha) (X.crosses ha hb hx) (hu.trans (X.areEquivalentFamilies hb'))
      (hl.trans (X.areEquivalentFamilies ha')), ← pullback_mirror hX]
    have h := mem_chernTuples_mirror_iff X.map X.det_neg ha hb hx m
      (pullback (d.toHomeomorph : C(E.Surface, F)) κ) hxt
    refine Iff.trans (iff_of_eq ?_) h
    exact congrArg (fun w => HasLabel _ (X.family b) (X.family a) w _) (congrFun X.comp_w m).symm

/-- **A diffeomorphism to the based surface** from the one with the opposite orientation, read on
the surface of the diagram. -/
def readMirror (g : Diffeo F.reverse F) : SurfaceMirror E where
  map := (d.trans g.toDiffeomorph).trans d.symm
  det_neg p := by
    have h := (hd.conj.trans g).isOrientationPreservingOn hd (toConj E.Surface p) trivial
    have h' := det_mfderiv_comp (g := ((((conjDiffeo E.Surface).symm.trans d).trans
      g.toDiffeomorph).trans d.symm)) (f := toConj E.Surface) (x := p)
      (((((conjDiffeo E.Surface).symm.trans d).trans g.toDiffeomorph).trans
        d.symm).contMDiff.mdifferentiableAt (by simp))
      ((conjDiffeo E.Surface).contMDiff.mdifferentiableAt (by simp))
    exact h'.trans_lt (mul_neg_of_pos_of_neg h (det_mfderiv_toConj p))
  comp_w := funext fun j => by
    have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
    obtain rfl : m = j := Subsingleton.elim _ _
    show d.symm (g (d (E.w m))) = E.w m
    rw [hd.map_point, show g F.point = F.point from g.map_point, ← hd.map_point, d.symm_apply_apply]

/-- Its values. -/
theorem apply_readMirror (g : Diffeo F.reverse F) (x : E.Surface) :
    g (d x) = d ((readMirror hk hd g).map x) :=
  (d.apply_symm_apply _).symm

/-- Mirrors with the same values are equal. -/
theorem SurfaceMirror.ext {X X' : SurfaceMirror E} (h : ∀ x, X.map x = X'.map x) : X = X' := by
  obtain ⟨g, _, _⟩ := X
  obtain ⟨g', _, _⟩ := X'
  obtain rfl : g = g' := Diffeomorph.ext h
  rfl

section Maps

variable {f : Flavour} {P'' : BodyPair F}

/-- **The isomorphism of a diffeomorphism** to the based surface from the one with the opposite
orientation: from the complex of a pair to that of the image of the pair from the other side. -/
def pairMirror (v : PairVertex d m f P) (v' : PairVertex d m f P') : v.complex ≅ v'.complex :=
  mirrorIso (carries_mirror hk hd (apply_readMirror hk hd g) hP) (isSidedClass_isPairSetting hk hd)
    (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
    (hasReferences_isPairSetting hk hd) v v'

/-- It is the isomorphism of the diffeomorphism of the surface of the diagram. -/
theorem mirrorIso_eq_pairMirror (v : PairVertex d m f P) (v' : PairVertex d m f P') :
    mirrorIso (carries_mirror hk hd hX hP) (isSidedClass_isPairSetting hk hd)
      (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) v v' = pairMirror hk hd hP v v' := by
  obtain rfl : X = readMirror hk hd g := SurfaceMirror.ext fun x =>
    d.injective ((hX x).symm.trans (apply_readMirror hk hd g x))
  rfl

/-- The isomorphisms are natural. -/
theorem vertexIso_pairMirror (u v : PairVertex d m f P) (v' : PairVertex d m f P') :
    vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) u v ≪≫
      pairMirror hk hd hP v v' = pairMirror hk hd hP u v' :=
  vertexIso_mirrorIso _ _ _ _ _ u v v'

/-- The isomorphisms are natural. -/
theorem pairMirror_vertexIso (v : PairVertex d m f P) (v' u' : PairVertex d m f P') :
    pairMirror hk hd hP v v' ≪≫ vertexIso (isSidedClass_isPairSetting hk hd)
      (hasReferences_isPairSetting hk hd) v' u' = pairMirror hk hd hP v u' :=
  mirrorIso_vertexIso _ _ _ _ _ v v' u'

/-- **A mirror, followed by a diffeomorphism** of the based surface. -/
theorem pairMirror_pairMap {h : Diffeo F F} (hP' : BodyPair.move h P' = P'')
    (hP'' : BodyPair.move (g.trans h) P.turn = P'') (v : PairVertex d m f P)
    (v' : PairVertex d m f P') (v'' : PairVertex d m f P'') :
    pairMirror hk hd hP v v' ≪≫ pairMap hk hd hP' v' v'' = pairMirror hk hd hP'' v v'' :=
  (mirrorIso_moveIso _ _ _ _ _ _ _ _ v v' v'').trans (mirrorIso_eq_pairMirror hk hd (fun x =>
    (congrArg h (apply_readMirror hk hd g x)).trans (apply_readMotion hk hd h _)) hP'' v v'')

/-- **A diffeomorphism of the based surface, followed by a mirror.** -/
theorem pairMap_pairMirror {h : Diffeo F F} (hP : BodyPair.move h P = P')
    (hP' : BodyPair.move g P'.turn = P'')
    (hP'' : BodyPair.move (h.reverse.trans g) P.turn = P'') (v : PairVertex d m f P)
    (v' : PairVertex d m f P') (v'' : PairVertex d m f P'') :
    pairMap hk hd hP v v' ≪≫ pairMirror hk hd hP' v' v'' = pairMirror hk hd hP'' v v'' :=
  (moveIso_mirrorIso _ _ _ _ _ _ _ _ v v' v'').trans (mirrorIso_eq_pairMirror hk hd (fun x =>
    (congrArg g (apply_readMotion hk hd h x)).trans (apply_readMirror hk hd g _)) hP'' v v'')

end Maps

end FurtherProofs.FloerNaturality
