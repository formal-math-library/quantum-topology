/-
The map from the realisation that an augmentation gives.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Kernel
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentedSpace
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Augmentation

/-!
# Augmentations and realisations

An augmentation of a truncated semi-simplicial space `D` to a space `T` gives a map from the
realisation of `D` to `T`.  If the cochains of the augmented space are exact, it is bijective on
cohomology in low degrees.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.realisationMap`: the map `|D| → T`.
* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.comp`: the pull-back of an augmentation
  along a map of truncated semi-simplicial spaces.
* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.push`: the push-forward along a map from
  `T`.

## Main results

* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.map_realisationMap_bijective`
-/

open AlgebraicTopology

noncomputable section

namespace FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation

universe u v w

variable {m r : ℕ} {D : TruncatedSpace.{u} m} {D' : TruncatedSpace.{u} r} {T : Type u}
  [TopologicalSpace T] (ε : D.Augmentation T)

/-- The map of a level to `T`. -/
def toBase : ∀ p (hp : p < m), C(D.obj ⟨p, hp⟩, T)
  | 0, hp => ε.toFun hp
  | p + 1, hp => (toBase p (Nat.lt_of_succ_lt hp)).comp (D.face p hp 0)

/-- The maps of the levels to `T` commute with the face maps. -/
theorem toBase_face : ∀ p (hp : p + 1 < m) i x,
    ε.toBase p (Nat.lt_of_succ_lt hp) (D.face p hp i x) = ε.toBase (p + 1) hp x
  | 0, hp, i, x => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rfl
    · obtain rfl : i = 0 := by omega
      exact (ε.toFun_face hp x).symm
  | p + 1, hp, i, x => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rfl
    · refine (congrArg (ε.toBase p _) (D.face_face p hp 0 i (Fin.zero_le _) x)).trans ?_
      exact toBase_face p _ i _

/-- An augmentation as a map to the constant semi-simplicial space. -/
def constantHom : Hom le_rfl D (constant T m) where
  toFun := ε.toBase
  face_toFun p hp i x := (ε.toBase_face p hp i x).symm

/-- The map from the realisation to `T`. -/
def realisationMap : C(D.Realisation, T) := (constantProj T m).comp ε.constantHom.realisation

/-- The **pull-back** of an augmentation. -/
def comp {h : r ≤ m} (f : Hom h D' D) : D'.Augmentation T where
  toFun h0 := (ε.toFun (h0.trans_le h)).comp (f.toFun 0 h0)
  toFun_face h1 x := by
    simp only [ContinuousMap.comp_apply, ← f.face_toFun]
    exact ε.toFun_face (h1.trans_le h) _

/-- The **push-forward** of an augmentation along a map `g : T → T'`. -/
def push {T' : Type u} [TopologicalSpace T'] (g : C(T, T')) : D.Augmentation T' where
  toFun h := g.comp (ε.toFun h)
  toFun_face h x := congrArg g (ε.toFun_face h x)

/-- The map from the realisation of a push-forward is the composite with `g`. -/
theorem realisationMap_push {T' : Type u} [TopologicalSpace T'] (g : C(T, T')) :
    (ε.push g).realisationMap = g.comp ε.realisationMap := by
  have h : ∀ p (hp : p < m) x, (ε.push g).toBase p hp x = g (ε.toBase p hp x) := by
    intro p
    induction p with
    | zero => exact fun _ _ => rfl
    | succ p ih => exact fun _ _ => ih _ _
  ext u : 1
  exact Quot.inductionOn u fun u => h u.1.1 u.1.2 u.2.1

/-- The maps of the levels to `T` of a pull-back are the composites with the maps of the levels. -/
theorem toBase_comp {h : r ≤ m} (f : Hom h D' D) : ∀ p (hp : p < r) x,
    (ε.comp f).toBase p hp x = ε.toBase p (hp.trans_le h) (f.toFun p hp x)
  | 0, _, _ => rfl
  | p + 1, hp, x => (toBase_comp f p _ _).trans
      (congrArg (ε.toBase p _) (f.face_toFun p hp 0 x).symm)

/-- The map from the realisation of a pull-back is the composite with the map of realisations. -/
theorem realisationMap_comp {h : r ≤ m} (f : Hom h D' D) :
    (ε.comp f).realisationMap = ε.realisationMap.comp f.realisation := by
  ext u : 1
  exact Quot.inductionOn u fun u => ε.toBase_comp f u.1.1 u.1.2 u.2.1

variable {k : Type w} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]

/-- In the total complex of the levels, the pull-back of a class of `T` to the realisation is its
pull-back to the lowest level. -/
theorem comparisonMap_realisationMap {i : ℕ} (hi : i + 1 < m) (c : singularCohomologyB k T A i) :
    D.comparisonMap k A i (singularCohomologyB.map k A i ε.realisationMap c) =
      ε.cohomologyMap k A i c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine (Submodule.Quotient.eq _).2 (comparison_sub_mem_coboundaries ε.constantHom hi φ.2
    (fun h => ?_) fun p q hpq => ?_)
  · exact (ε.augment_apply_zero (k := k) (Pi.single i φ.1) i h).trans
      (congrArg _ (Pi.single_eq_same i φ.1))
  · rcases p with _ | p
    · exact ε.pullback_mem_homogeneous k φ.1 0 q (by omega)
    · rfl

/-- **Cohomological descent**: if the cochains of the augmented space are exact, the pull-back to
the realisation is bijective in the degrees `i` with `i + 1 < m`. -/
theorem map_realisationMap_bijective
    (h : (augmentedCochains ε.face_face k A).IsExactBelow m) {i : ℕ} (hi : i + 1 < m) :
    Function.Bijective (singularCohomologyB.map k A i ε.realisationMap) := by
  refine (Function.Bijective.of_comp_iff' (D.comparisonMap_bijective k A i) _).1 ?_
  exact (congrArg Function.Bijective (funext (ε.comparisonMap_realisationMap hi))).mpr
    (ε.cohomologyMap_bijective_of k (h i (by omega)) (h (i + 1) hi))

end FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation
