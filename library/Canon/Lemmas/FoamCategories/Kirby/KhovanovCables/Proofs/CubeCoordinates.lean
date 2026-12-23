/-
Cubes of closed smoothings and dotted cobordisms are Khovanov's.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.SeamDots
import Canon.Lemmas.Khovanov.MarkedCubeMaps

/-!
# Cubes of closed smoothings

The maps from the empty smoothing to a closed one have a basis of the disks with dots on some of
them, so of the labellings of its circles.  Let the states of a planar code be closed smoothings.
Maps between them that go along the edges of the cube, commute with the dots, do not vanish on an
edge and have square zero are the maps of Khovanov's cube up to a scalar at every state, over a
field of characteristic zero.

## Main definitions

* `FoamCat.labelBasis`: the basis.
* `FoamCat.arcDot`: the dot on the circle of a state through an arc.

## Main results

* `FoamCat.exists_cubeCoordinates`
-/

open CategoryTheory BarNatan KhovanovB Function

noncomputable section

namespace FoamCat

variable {k : Type}

/-- The labellings of the circles of a closed smoothing are the sets of the circles with a dot. -/
def labelSet (O : Smoothing 0) {C : Type} (e : O.Loop ≃ C) : Finset O.Loop ≃ (C → Bool) where
  toFun T c := decide (e.symm c ∈ T)
  invFun ℓ := Finset.univ.filter fun l => ℓ (e l) = true
  left_inv T := by ext; simp
  right_inv ℓ := by funext; simp

section Ring

variable [CommRing k] (O : Smoothing 0) {C : Type} (e : O.Loop ≃ C)

variable (k) in
/-- The disks under a closed smoothing, with dots on the circles labelled `true`. -/
def labelBasis :
    Module.Basis (C → Bool) k (Cob3Dotl.of k (Smoothing.circles 0) ⟶ Cob3Dotl.of k O) :=
  (dottedDisksBasis k (Smoothing.circles 0) O).reindex (labelSet O e)

theorem labelBasis_apply (ℓ : C → Bool) :
    labelBasis k O e ℓ = Cob3Dotl.homMk k (DottedCobordism.dotDisks (Smoothing.circles 0) O
      ((labelSet O e).symm ℓ)) := by
  rw [labelBasis, Module.Basis.reindex_apply, dottedDisksBasis_apply]

/-- A dot on one more circle. -/
theorem labelBasis_comp_dotAt [DecidableEq C] (ℓ : C → Bool) (c : C) :
    labelBasis k O e ℓ ≫ Cob3Dotl.homMk k (dotAt O (.inr (.inl (e.symm c)))) =
      if ℓ c = true then 0 else labelBasis k O e (update ℓ c true) := by
  rw [labelBasis_apply, Cob3Dotl.homMk_comp]
  split_ifs with h
  · refine Cob3Dotl.homMk_eq_zero_of_two_le_dots k _ (.inr (.inr (e.symm c))) ?_
    rw [comp_dotAt]
    refine (congrArg₂ (· + ·) (DottedCobordism.dotDisks_dots _ (e.symm c)) (if_pos ?_)).ge.trans'
      (by simp [labelSet, h])
    exact Setoid.refl' _ _
  · rw [dotDisks_comp_dotAt _ (by simp [labelSet, h]), labelBasis_apply]
    congr 2
    ext l
    by_cases hl : e l = c
    · subst hl
      simp [labelSet]
    · simp [labelSet, hl, (e.eq_symm_apply).not.2 hl]

/-- The degrees of the disks. -/
theorem labelBasis_mem [Fintype C] (ℓ : C → Bool) :
    labelBasis k O e ℓ ∈ Cob3Dotl.homDeg k (Smoothing.circles 0) O
      ((Finset.univ.filter fun c => ℓ c = false).card -
        (Finset.univ.filter fun c => ℓ c = true).card) := by
  rw [labelBasis_apply]
  convert Cob3Dotl.homMk_mem_homDeg k _
  rw [← DottedCobordism.deg_eq_degree, DottedCobordism.deg_dotDisks, Smoothing.stateDegree]
  have h1 : ((labelSet O e).symm ℓ).card = (Finset.univ.filter fun c => ℓ c = true).card :=
    Finset.card_equiv e fun l => by simp [labelSet]
  have h2 : (Finset.univ.filter fun c => ℓ c = false).card +
      (Finset.univ.filter fun c => ℓ c = true).card = Fintype.card O.Loop := by
    simpa [Fintype.card_congr e] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) fun c => ℓ c = false
  rw [h1]
  omega

end Ring

variable [Field k] {Q : Diagram.PD} {X : Q.State → ShiftedDotted k 0}
  (e : ∀ s, (X s).smoothing.Loop ≃ Q.Circle s)

/-- The dot on the circle of a state through an arc. -/
def arcDot (s : Q.State) (a : Q.Edge) : DottedCobordism (X s).smoothing (X s).smoothing :=
  dotAt _ (.inr (.inl ((e s).symm (Q.circleOf s a))))

/-- The dots on the circles of the states are the markings of the labels. -/
theorem actsByMarking_labelBasis (s : Q.State) :
    CubeCommutes.ActsByMarking (Q.circleOf s)
      (fun a => Linear.rightComp k (Cob3Dotl.of k (Smoothing.circles 0))
        (Cob3Dotl.homMk k (arcDot e s a))) (labelBasis k (X s).smoothing (e s)) := fun a ℓ =>
  labelBasis_comp_dotAt _ (e s) ℓ (Q.circleOf s a)

/-- **A cube of closed smoothings is Khovanov's cube**, up to a scalar at every state. -/
theorem exists_cubeCoordinates [CharZero k] {q : ℤ} (hX : ∀ s, (X s).shift = stateHeight s + q)
    (d : ∀ s t, X s ⟶ X t)
    (hsupp : ∀ s t, d s t ≠ 0 → ∃ c, s c = false ∧ t = update s c true)
    (hpass : ∀ s t a, Cob3Dotl.homMk k (arcDot e s a) ≫ (d s t).hom =
      (d s t).hom ≫ Cob3Dotl.homMk k (arcDot e t a))
    (hsplit : ∀ s c, s c = false → ∃ (a a' : Q.Edge)
      (g : (X (update s c true)).obj.obj ⟶ (X s).obj.obj), (d s (update s c true)).hom ≫ g =
        Cob3Dotl.homMk k (arcDot e s a) + Cob3Dotl.homMk k (arcDot e s a'))
    (hsq : ∀ s u, ∑ t, d s t ≫ d t u = 0) :
    ∃ μ : Q.State → kˣ, ∀ v : ∀ s, Cob3Dotl.of k (Smoothing.circles 0) ⟶ (X s).obj.obj,
      differential k Q (vertexScaling μ
          (stateCoordinates (fun s => labelBasis k (X s).smoothing (e s)) v)) =
        vertexScaling μ (stateCoordinates (fun s => labelBasis k (X s).smoothing (e s))
          fun t => ∑ s, v s ≫ (d s t).hom) := by
  refine exists_vertexScaling_of_maps _ _ (actsByMarking_labelBasis e)
    (fun s j => Cob3Dotl.homDeg k (Smoothing.circles 0) (X s).smoothing (j + q - (X s).shift))
    (fun s => ?_) (fun s ℓ => ?_) (fun s t => Linear.rightComp k _ (d s t).hom) (fun s t h => ?_)
    (fun s t j v hv => ?_) (fun s c hc a v => ?_) (fun s c hc => ?_) (fun s u => ?_)
  · exact (Cob3Dotl.iSupIndep_homDeg k _ _).comp fun i j h => by simpa using h
  · convert labelBasis_mem (X s).smoothing (e s) ℓ using 2
    rw [hX, EnhancedState.qDegree, EnhancedState.height, stateHeight]
    ring
  · exact hsupp s t fun h0 => h (LinearMap.ext fun v =>
      (congrArg (fun f : X s ⟶ X t => v ≫ f.hom) h0).trans Limits.comp_zero)
  · have h1 : (d s t).hom ∈ Cob3Dotl.homDeg k (X s).smoothing (X t).smoothing
        ((X s).shift - (X t).shift) :=
      Cob3Dotl.homogeneous_eq_homDeg (R := k) _ _ _ ▸ (d s t).property
    have h2 := Cob3Dotl.comp_mem_homDeg k hv h1
    rwa [show j + q - (X s).shift + ((X s).shift - (X t).shift) = j + q - (X t).shift by ring]
      at h2
  · exact ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (hpass _ _ a))).trans
      (Category.assoc _ _ _).symm
  · obtain ⟨a, a', g, hg⟩ := hsplit s c hc
    intro h0
    refine (actsByMarking_labelBasis e s).add_ne_zero a a' (LinearMap.ext fun v => ?_)
    refine (Preadditive.comp_add _ _ _ v _ _).symm.trans ((congrArg (v ≫ ·) hg.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (LinearMap.congr_fun h0 v)).trans
      Limits.zero_comp)
  · refine LinearMap.ext fun v => (LinearMap.sum_apply _ _ _).trans ?_
    have h := congrArg (fun f => v ≫ (ShiftedDotted.forget k 0).map f) (hsq s u)
    simp only [Functor.map_sum, Functor.map_comp, Functor.map_zero] at h
    exact (Finset.sum_congr rfl fun t _ => Category.assoc _ _ _).trans
      ((Preadditive.comp_sum _ _ _).symm.trans (h.trans Limits.comp_zero))

end FoamCat

end
