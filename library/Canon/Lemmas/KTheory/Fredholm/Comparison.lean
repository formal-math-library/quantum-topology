import Canon.Lemmas.ComplementaryLemmas.CWExtension
import Canon.Lemmas.FurtherTheory.KTheory.PairReal
import Canon.Lemmas.FreeFermion.Excision
import Canon.Lemmas.KTheory.Fredholm.CollapsedFamilies
import Canon.Lemmas.KTheory.Fredholm.EqualIndex
import Canon.Lemmas.KTheory.Fredholm.IndexValues
import Canon.Lemmas.KTheory.Fredholm.Kuiper
import Canon.Lemmas.FurtherNotions.FredholmPaths.Parity

/-!
# Real K-theory by Fredholm operators and by vector bundles

Families of Fredholm operators over the product of a compact Hausdorff space `X` with a ball which
are invertible over the sphere are, up to homotopy, families over the space in which the part over
the sphere is collapsed.  Their indices are the classes of the relative group of Real bundles.

## Main definitions

* `KTheory.relativeKR.pullback`: the map of relative groups of an equivariant map of pairs.
* `KTheory.higherKR.pullbackTrivial`: the map in degree `-q` for trivial involutions.

## Main result

* `KTheory.exists_koClasses_equiv_higherKR`: the comparison.
-/

open Metric Set Topology unitInterval FreeFermion.Relative
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace KTheory

/-! ### Pullbacks of relative groups -/

section Pullback

variable {X W : RealSpace} {Y : Set X.carrier} {V : Set W.carrier} (hY : MapsTo X.conj Y Y)
  (hV : MapsTo W.conj V V) (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w))
  (hVY : MapsTo f V Y)

include hf in
/-- The map of collapsed spaces of an equivariant map is equivariant. -/
theorem collapseMap_conj (z : (W.collapse V hV).carrier) :
    collapseMap f hVY ((W.collapse V hV).conj z) = (X.collapse Y hY).conj (collapseMap f hVY z) :=
  collapse_cases (motive := fun z => collapseMap f hVY ((W.collapse V hV).conj z) =
    (X.collapse Y hY).conj (collapseMap f hVY z)) (fun w => congrArg (collapseIncl Y) (hf w)) rfl z

/-- The map `KR(X, Y) → KR(W, V)` of an equivariant map of pairs. -/
def relativeKR.pullback : relativeKR X Y hY →+ relativeKR W V hV :=
  ((KR.pullback (X := X.collapse Y hY) (W := W.collapse V hV) (collapseMap f hVY)
    (collapseMap_conj hY hV f hf hVY)).comp (relativeKR X Y hY).subtype).codRestrict _ fun a =>
      (FurtherTheory.KPair.KR_pullback_pullback _ _ _ _ _ _ rfl _).trans a.2

end Pullback

/-- The map `KR^{-q}(X) → KR^{-q}(W)` of a map of spaces with trivial involution. -/
def higherKR.pullbackTrivial (q : ℕ) {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    (f : C(W, X)) : higherKR q (RealSpace.trivial X) ∅ (mapsTo_empty _ _) →+
      higherKR q (RealSpace.trivial W) ∅ (mapsTo_empty _ _) :=
  relativeKR.pullback _ _ (f.prodMap (ContinuousMap.id _)) (fun _ => rfl) fun _ h => h.imp id id

/-! ### Families over the ball -/

variable {q : ℕ} {X : Type} [TopologicalSpace X]

variable (q X) in
/-- The product of a space with a ball, with the trivial involution. -/
abbrev ballSpace : RealSpace :=
  (RealSpace.trivial X).prod (RealSpace.ball 0 q)

variable (q X) in
/-- The part of the product over the sphere. -/
abbrev overSphere : Set (ballSpace q X).carrier :=
  (RealSpace.trivial X).suspensionBoundary q ∅

variable (q X) in
/-- The product with the part over the sphere collapsed. -/
abbrev collapsedBall : RealSpace :=
  (ballSpace q X).collapse (overSphere q X)
    ((RealSpace.trivial X).mapsTo_suspensionBoundary q ∅ (mapsTo_empty _ _))

variable (q) in
/-- The two models of the ball. -/
def ballHomeo : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 ≃ₜ (RealSpace.ball 0 q).carrier :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.emptySum (Fin 0) (Fin q)).symm).toHomeomorph.subtype fun v => by simp

/-- The models have the same norm. -/
theorem norm_ballHomeo (v : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :
    ‖((ballHomeo q v).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin q))‖ = ‖(v : EuclideanSpace ℝ (Fin q))‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.emptySum (Fin 0) (Fin q)).symm).norm_map v.1

/-- The part over the sphere is cofibred. -/
theorem cofibred_overSphere : Cofibred (overSphere q X) := by
  have h := (cofibred_empty (X := X)).prod
    (ComplementaryLemmas.cofibred_sphere (EuclideanSpace ℝ (Fin 0 ⊕ Fin q)))
  refine (congrArg Cofibred (Set.ext fun z => ?_)).mp h
  exact or_congr (and_iff_right trivial) (and_iff_left trivial)

/-- The involution of the collapsed space is trivial. -/
theorem collapsedBall_conj (z : (collapsedBall q X).carrier) : (collapsedBall q X).conj z = z := by
  refine collapse_cases (motive := fun z => (collapsedBall q X).conj z = z)
    (fun x => congrArg (collapseIncl _) (Prod.ext rfl (Subtype.ext ?_))) rfl z
  ext (i | i)
  · exact i.elim0
  · rfl

/-- Families of Fredholm operators over `X × B` that are invertible over the sphere. -/
def IsFamily (f : C((ballSpace q X).carrier, RealHilbert →L[ℝ] RealHilbert)) : Prop :=
  ∀ z, IsFredholm (f z) ∧ (z ∈ overSphere q X → IsUnit (f z))

namespace FredholmFamily

/-- A family over the other model of the ball. -/
def onBall (F : FredholmFamily q X) : C((ballSpace q X).carrier, RealHilbert →L[ℝ] RealHilbert) :=
  F.toMap.comp ((ContinuousMap.id X).prodMap (ballHomeo q).symm)

/-- The value over a point of the ball. -/
theorem onBall_apply (F : FredholmFamily q X) (x : X) (v) :
    F.onBall (x, ballHomeo q v) = F.toMap (x, v) :=
  congrArg (fun v => F.toMap (x, v)) ((ballHomeo q).symm_apply_apply v)

/-- The conditions on a family over the other model. -/
theorem isFamily_onBall (F : FredholmFamily q X) : IsFamily F.onBall := fun z =>
  ⟨F.isFredholm _, fun hz => F.isUnit_of_norm_eq_one _ (by
    have h := norm_ballHomeo ((ballHomeo q).symm z.2)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm.trans (hz.resolve_right id))⟩

/-- The homotopies of families are the homotopies over the other model. -/
theorem homotopic_iff {F F' : FredholmFamily q X} :
    F.Homotopic F' ↔ F.onBall.HomotopicWith F'.onBall IsFamily := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    exact ⟨⟨⟨⟨fun z => G.onBall ((z.2.1, z.1), z.2.2), G.onBall.continuous.comp (by fun_prop)⟩,
      fun _ => rfl, fun _ => rfl⟩, fun t z => ⟨(G.isFamily_onBall _).1, fun hz =>
        (G.isFamily_onBall ((z.1, t), z.2)).2 (Or.inl (hz.resolve_right id))⟩⟩⟩
  · rintro ⟨H⟩
    exact ⟨⟨⟨fun z => H (z.1.2, (z.1.1, ballHomeo q z.2)), H.continuous.comp (by fun_prop)⟩,
      fun z => (H.prop _ _).1, fun z hz => (H.prop _ _).2 (Or.inl ((norm_ballHomeo _).trans hz))⟩,
      FredholmFamily.ext (ContinuousMap.ext fun z => (H.apply_zero _).trans (F.onBall_apply _ _)),
      FredholmFamily.ext (ContinuousMap.ext fun z => (H.apply_one _).trans (F'.onBall_apply _ _))⟩

/-- Every family over the other model arises. -/
theorem exists_onBall_eq {T : C((ballSpace q X).carrier, RealHilbert →L[ℝ] RealHilbert)}
    (hT : IsFamily T) : ∃ F : FredholmFamily q X, F.onBall = T :=
  ⟨⟨T.comp ((ContinuousMap.id X).prodMap (ballHomeo q)), fun _ => (hT _).1, fun _ hz =>
    (hT _).2 (Or.inl ((norm_ballHomeo _).trans hz))⟩, ContinuousMap.ext fun z =>
      congrArg (fun v => T (z.1, v)) ((ballHomeo q).apply_symm_apply z.2)⟩

/-- The value at a point of the collapsed part. -/
theorem isFamily_comp {T : C((collapsedBall q X).carrier, RealHilbert →L[ℝ] RealHilbert)}
    (hT : ∀ z, IsFredholm (T z)) (hT' : IsUnit (T (collapsePoint (overSphere q X)))) :
    IsFamily (T.comp (collapseIncl (overSphere q X))) := fun _ => ⟨hT _, fun hz =>
  (congrArg (IsUnit <| T ·) (collapseIncl_of_mem hz)).mpr hT'⟩

variable [CompactSpace X] [T2Space X]

instance : CompactSpace (ballSpace q X).carrier :=
  inferInstanceAs (CompactSpace (X × closedBall (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin q)) 1))

instance : T2Space (ballSpace q X).carrier :=
  inferInstanceAs (T2Space (X × closedBall (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin q)) 1))

instance : CompactSpace (collapsedBall q X).carrier :=
  inferInstanceAs (CompactSpace (Collapse _ (overSphere q X)))

instance : T2Space (collapsedBall q X).carrier :=
  t2Space_collapse (cofibred_overSphere (q := q) (X := X)).isClosed

/-- The class of a family is the index of a family over the collapsed space that is homotopic to
it. -/
def IsIndex (F : FredholmFamily q X) (k : relativeKR _ (overSphere q X)
    ((RealSpace.trivial X).mapsTo_suspensionBoundary q ∅ (mapsTo_empty _ _))) : Prop :=
  ∃ T : C((collapsedBall q X).carrier, RealHilbert →L[ℝ] RealHilbert), (∀ z, IsFredholm (T z)) ∧
    IsUnit (T (collapsePoint (overSphere q X))) ∧
      F.onBall.HomotopicWith (T.comp (collapseIncl (overSphere q X))) IsFamily ∧
        fredholmIndex collapsedBall_conj T = k

/-- Every family has a class. -/
theorem exists_isIndex (F : FredholmFamily q X) : ∃ k, F.IsIndex k := by
  obtain ⟨T, hT, hT', h⟩ := exists_homotopicWith_collapse (P := IsFredholm) (Q := IsUnit)
    cofibred_overSphere (fun _ => FurtherNotions.isFredholm_of_isUnit) isUnit_one
      homotopicWith_one_of_isUnit F.isFamily_onBall
  exact ⟨⟨_, (exists_fredholmIndex_eq_iff collapsedBall_conj _ _).2 ⟨T, hT, hT', rfl⟩⟩, T, hT, hT',
    h, rfl⟩

/-- Every class is that of a family. -/
theorem exists_isIndex_eq (k : relativeKR _ (overSphere q X)
    ((RealSpace.trivial X).mapsTo_suspensionBoundary q ∅ (mapsTo_empty _ _))) :
    ∃ F : FredholmFamily q X, F.IsIndex k := by
  obtain ⟨T, hT, hT', e⟩ := (exists_fredholmIndex_eq_iff collapsedBall_conj _ k.1).1 k.2
  obtain ⟨F, hF⟩ := exists_onBall_eq (isFamily_comp hT hT')
  exact ⟨F, T, hT, hT', hF ▸ .refl _ (isFamily_onBall F), e⟩

/-- Two families are homotopic if and only if they have the same class. -/
theorem IsIndex.eq_iff {F F' : FredholmFamily q X} {k k'} (h : F.IsIndex k)
    (h' : F'.IsIndex k') : k = k' ↔ F.Homotopic F' := by
  obtain ⟨T, hT, hT', hF, e⟩ := h
  obtain ⟨S, hS, hS', hF', e'⟩ := h'
  rw [← SetLike.coe_eq_coe, ← e, ← e', fredholmIndex_eq_iff _ _ hT hS hT' hS', homotopic_iff]
  constructor
  · rintro ⟨K⟩
    exact hF.trans (.trans ⟨⟨⟨⟨fun p => K (p.1, collapseIncl _ p.2), by fun_prop⟩,
      fun _ => K.apply_zero _, fun _ => K.apply_one _⟩, fun t =>
        isFamily_comp (T := K.toHomotopy.curry t) (K.prop t).1 (K.prop t).2⟩⟩ hF'.symm)
  · exact fun h => homotopicWith_of_collapse (Q := IsUnit) cofibred_overSphere
      (fun _ => FurtherNotions.isFredholm_of_isUnit) isUnit_one homotopicWith_one_of_isUnit hT' hS'
        (hF.symm.trans (h.trans hF'))

/-- The class of a family pulled back. -/
theorem IsIndex.pullback {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {F : FredholmFamily q X} {k} (h : F.IsIndex k) (f : C(W, X)) :
    (F.pullback f).IsIndex (higherKR.pullbackTrivial q f k) := by
  obtain ⟨T, hT, hT', ⟨H⟩, e⟩ := h
  refine ⟨T.comp (collapseMap (f.prodMap (ContinuousMap.id _)) fun _ h => h.imp id id),
    fun _ => hT _, hT', ⟨⟨⟨⟨fun p => H (p.1, (f p.2.1, p.2.2)), by fun_prop⟩,
      fun _ => H.apply_zero _, fun _ => H.apply_one _⟩,
        fun t z => ⟨(H.prop t _).1, fun hz => (H.prop t _).2 ?_⟩⟩⟩, ?_⟩
  · exact hz.imp id id
  · exact (pullback_fredholmIndex collapsedBall_conj collapsedBall_conj _ _ hT).symm.trans
      (congrArg (KR.pullback _ _) e)

end FredholmFamily

open FredholmFamily

/-- **Real K-theory by Fredholm operators and by vector bundles.**  Over compact Hausdorff spaces
`KO^n(X)` is Atiyah's group `KR^{-q}(X)` of the space with the trivial involution, for
`0 ≤ q ≤ 7` congruent to `-n` modulo eight, naturally in the space. -/
theorem exists_koClasses_equiv_higherKR (n : ℤ) :
    ∃ e : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
        KOClasses n X ≃ higherKR (koShift n) (RealSpace.trivial X) ∅ (mapsTo_empty _ _),
      ∀ (X W : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace W]
        [CompactSpace W] [T2Space W] (f : C(W, X)) (a : KOClasses n X),
        e W (a.pullback f) = higherKR.pullbackTrivial (koShift n) f (e X a) := by
  choose k hk using @exists_isIndex
  refine ⟨fun X _ _ _ => .ofBijective (Quot.lift k fun F F' h => ((hk F).eq_iff (hk F')).2 h)
    ⟨?_, fun c => ?_⟩, fun X W _ _ _ _ _ _ f => ?_⟩
  · rintro ⟨F⟩ ⟨F'⟩ h
    exact Quot.sound (((hk F).eq_iff (hk F')).1 h)
  · obtain ⟨F, hF⟩ := exists_isIndex_eq c
    exact ⟨Quot.mk _ F, ((hk F).eq_iff hF).2 (homotopic_iff.2 (.refl _ F.isFamily_onBall))⟩
  · rintro ⟨F⟩
    exact ((hk _).eq_iff ((hk F).pullback f)).2 (homotopic_iff.2 (.refl _ (isFamily_onBall _)))

end KTheory
