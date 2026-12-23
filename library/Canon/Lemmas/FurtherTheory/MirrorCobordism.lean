/-
Mirror images of cobordisms of once-bordered surfaces.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.NoncommutingLagrangian
import Canon.Lemmas.Topology.CircleClass

/-!
# Mirror images of cobordisms

The reflection in the plane of the last two axes keeps the standard surfaces, their handlebodies
and the boundary model of a cobordism.  Put before the parametrisation of a cobordism it gives the
mirror image, on the same manifold with the opposite orientation.  Mirror images of stacked
cobordisms are stacked, those of Lagrangian cobordisms are Lagrangian, and the mapping cylinder of
the twist of the handle of `F₁` is not equivalent to its mirror image, which twists the other way.

## Main results

* `FurtherTheory.MirrorCobordism.mirror`: the mirror image.
* `FurtherTheory.MirrorCobordism.isComposite_mirror`, `isLagrangian_mirror`.
* `FurtherTheory.MirrorCobordism.exists_not_equivalent_mirror`.
-/

open Set Topology SingularHomology

noncomputable section

namespace FurtherTheory.MirrorCobordism

open FiniteTypeFoundations FiniteTypeFoundations.HandleTwist FiniteTypeFoundations.Windings

/-- The reflection of three-space in the plane of the last two axes. -/
def reflect (q : Space) : Space :=
  !₂[-q 0, q 1, q 2]

theorem reflect_reflect (q : Space) : reflect (reflect q) = q := by
  ext k
  fin_cases k <;> simp [reflect]

theorem continuous_reflect : Continuous reflect := by
  unfold reflect
  fun_prop

theorem handleCoord_reflect {g : ℕ} (i : Fin g) (q : Space) :
    handleCoord g i (reflect q) = -handleCoord g i.rev q := by
  have h : ((i.rev : ℕ) : ℝ) = (g : ℝ) - (i + 1) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [handleCoord, reflect, h]
  simp
  ring

theorem coreDistSq_reflect {g : ℕ} (i : Fin g) (q : Space) :
    coreDistSq g i (reflect q) = coreDistSq g i.rev q := by
  rw [coreDistSq, handleCoord_reflect, neg_sq]
  rfl

theorem reflect_mem_standardSurface {g : ℕ} {q : Space} (hq : q ∈ standardSurface g) :
    reflect q ∈ standardSurface g := by
  refine ⟨by simpa [reflect] using hq.1, hq.2.1, hq.2.2.1, ?_⟩
  rcases hq.2.2.2 with ⟨h, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨h, fun i => by rw [coreDistSq_reflect]; exact hi _⟩
  · exact Or.inr ⟨i.rev, by rw [coreDistSq_reflect, Fin.rev_rev, hi]⟩

/-- The reflection of the standard surface. -/
def surfaceReflection (g : ℕ) : standardSurface g ≃ₜ standardSurface g where
  toFun x := ⟨reflect x, reflect_mem_standardSurface x.2⟩
  invFun x := ⟨reflect x, reflect_mem_standardSurface x.2⟩
  left_inv x := Subtype.ext (reflect_reflect x)
  right_inv x := Subtype.ext (reflect_reflect x)
  continuous_toFun := (continuous_reflect.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_reflect.comp continuous_subtype_val).subtype_mk _

theorem reflect_mem_sideFaces {q : Space} (hq : q ∈ sideFaces) : reflect q ∈ sideFaces := by
  simpa [sideFaces, reflect] using hq

theorem reflect_mem_modelSurface {g f : ℕ} {q : Space} (hq : q ∈ modelSurface g f) :
    reflect q ∈ modelSurface g f := by
  have hv : ∀ x : Space, reflect x + vertical = reflect (x + vertical) ∧
      reflect x - vertical = reflect (x - vertical) := fun x => by
    constructor <;> ext k <;> fin_cases k <;> simp [reflect, vertical]
  rcases hq with (⟨x, hx, rfl⟩ | hs) | ⟨x, hx, rfl⟩
  · exact Or.inl (Or.inl ⟨_, reflect_mem_standardSurface hx, (hv x).1⟩)
  · exact Or.inl (Or.inr (reflect_mem_sideFaces hs))
  · exact Or.inr ⟨_, reflect_mem_standardSurface hx, (hv x).2⟩

/-- The reflection of the boundary model. -/
def modelReflection (g f : ℕ) : modelSurface g f ≃ₜ modelSurface g f where
  toFun x := ⟨reflect x, reflect_mem_modelSurface x.2⟩
  invFun x := ⟨reflect x, reflect_mem_modelSurface x.2⟩
  left_inv x := Subtype.ext (reflect_reflect x)
  right_inv x := Subtype.ext (reflect_reflect x)
  continuous_toFun := (continuous_reflect.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_reflect.comp continuous_subtype_val).subtype_mk _

variable {g h f : ℕ}

/-- The **mirror image** of a cobordism: the same manifold with the opposite orientation, the
parametrisation being composed with the reflection of the boundary model. -/
def mirror (M : Cobordism g f) : Cobordism g f :=
  have hi : IsEmbedding (M.param.comp (modelReflection g f : C(modelSurface g f, _))) :=
    M.isEmbedding_param.comp (modelReflection g f).isEmbedding
  have hr : range (M.param.comp (modelReflection g f : C(modelSurface g f, _))) =
      TopManifold.manifoldBoundary 3 M.carrier := by
    rw [← M.range_param]
    exact (modelReflection g f).surjective.range_comp M.param
  have := M.compactSpace
  { carrier := M.carrier
    isTopologicalManifold := M.isTopologicalManifold
    compactSpace := M.compactSpace
    connectedSpace := M.connectedSpace
    orientation := (exists_preservesBoundaryOrientation M.isTopologicalManifold hi hr
      ⟨M.orientation⟩).choose
    param := M.param.comp (modelReflection g f : C(modelSurface g f, _))
    isEmbedding_param := hi
    range_param := hr
    preservesBoundaryOrientation := (exists_preservesBoundaryOrientation M.isTopologicalManifold
      hi hr ⟨M.orientation⟩).choose_spec }

theorem mirror_top (M : Cobordism g f) (x : standardSurface g) :
    (mirror M).top x = M.top (surfaceReflection g x) :=
  congrArg M.param (Subtype.ext (by
    show reflect ((x : Space) + vertical) = reflect x + vertical
    ext k; fin_cases k <;> simp [reflect, vertical]))

theorem mirror_bottom (M : Cobordism g f) (x : standardSurface f) :
    (mirror M).bottom x = M.bottom (surfaceReflection f x) :=
  congrArg M.param (Subtype.ext (by
    show reflect ((x : Space) - vertical) = reflect x - vertical
    ext k; fin_cases k <;> simp [reflect, vertical]))

theorem mirror_side (M : Cobordism g f) (x : sideFaces) :
    (mirror M).side x = M.side ⟨reflect x, reflect_mem_sideFaces x.2⟩ :=
  rfl

/-- Mirror images of equivalent cobordisms are equivalent. -/
theorem equivalent_mirror {M N : Cobordism g f} (e : M.Equivalent N) :
    (mirror M).Equivalent (mirror N) := by
  obtain ⟨F, hF, -⟩ := e
  exact Cobordism.equivalent_of_homeomorph (M := mirror M) (N := mirror N) F fun p => hF _

/-- **The mirror image of a stack is the stack of the mirror images.** -/
theorem isComposite_mirror {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hP : Cobordism.IsComposite M N P) :
    Cobordism.IsComposite (mirror M) (mirror N) (mirror P) := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, hs, hs'⟩ := hP
  refine ⟨i, j, hi, hj, hc, fun a b => (hm a b).trans ⟨?_, ?_⟩, fun x => ?_, fun x => ?_,
    fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨y, rfl⟩ := (surfaceReflection h).surjective x
    exact ⟨y, (mirror_bottom M y).symm, (mirror_top N y).symm⟩
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨_, mirror_bottom M x, mirror_top N x⟩
  · rw [mirror_top, ht]
    exact congrArg i (mirror_top M x).symm
  · rw [mirror_bottom, hb]
    exact congrArg j (mirror_bottom N x).symm
  · exact hs ⟨reflect p, reflect_mem_sideFaces p.2⟩ ⟨reflect q, reflect_mem_sideFaces q.2⟩
      (by simpa [reflect] using h0) h1 h2
  · exact hs' ⟨reflect p, reflect_mem_sideFaces p.2⟩ ⟨reflect q, reflect_mem_sideFaces q.2⟩
      (by simpa [reflect] using h0) h1 h2

/-- The ends of the mirror image in first homology. -/
theorem firstHomologyMap_mirror (M : Cobordism g f) :
    (∀ a, firstHomologyMap (mirror M).top a = firstHomologyMap M.top (firstHomologyMap
        (surfaceReflection g : C(standardSurface g, standardSurface g)) a)) ∧
      ∀ a, firstHomologyMap (mirror M).bottom a = firstHomologyMap M.bottom (firstHomologyMap
        (surfaceReflection f : C(standardSurface f, standardSurface f)) a) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [← firstHomologyMap_comp_apply]
    exact congrArg (fun u => firstHomologyMap u a) (ContinuousMap.ext (mirror_top M))
  · rw [← firstHomologyMap_comp_apply]
    exact congrArg (fun u => firstHomologyMap u a) (ContinuousMap.ext (mirror_bottom M))

/-- The reflection is an involution in first homology. -/
theorem firstHomologyMap_surfaceReflection_twice (a : firstHomology (standardSurface g)) :
    firstHomologyMap (surfaceReflection g : C(standardSurface g, standardSurface g))
      (firstHomologyMap (surfaceReflection g : C(standardSurface g, standardSurface g)) a) = a := by
  rw [← firstHomologyMap_comp_apply,
    show (surfaceReflection g : C(standardSurface g, standardSurface g)).comp
      (surfaceReflection g : C(standardSurface g, standardSurface g)) = ContinuousMap.id _ from
        ContinuousMap.ext (surfaceReflection g).left_inv]
  exact LinearMap.congr_fun integralH1.map_id a

/-- The reflection keeps the classes which vanish in the handlebody. -/
theorem surfaceReflection_mem {a : firstHomology (standardSurface g)}
    (ha : a ∈ surfaceLagrangian g) :
    firstHomologyMap (surfaceReflection g : C(standardSurface g, standardSurface g)) a ∈
      surfaceLagrangian g := by
  have hmem : ∀ q ∈ standardHandlebody g, reflect q ∈ standardHandlebody g := fun q hq => by
    refine ⟨by simpa [reflect] using hq.1, hq.2.1, hq.2.2.imp id ?_⟩
    rintro ⟨h, i, hi⟩
    exact ⟨h, i.rev, by rw [coreDistSq_reflect, Fin.rev_rev]; exact hi⟩
  let R : C(standardHandlebody g, standardHandlebody g) :=
    ⟨fun x => ⟨reflect x, hmem x x.2⟩,
      (continuous_reflect.comp continuous_subtype_val).subtype_mk _⟩
  refine Eq.trans (b := firstHomologyMap R (firstHomologyMap (handlebodyInclusion g) a)) ?_
    (by rw [LinearMap.mem_ker.1 ha, map_zero])
  rw [← firstHomologyMap_comp_apply, ← firstHomologyMap_comp_apply]
  rfl

/-- **The mirror image of a Lagrangian cobordism is Lagrangian.** -/
theorem isLagrangian_mirror {M : Cobordism g f} (hM : M.IsLagrangian) :
    (mirror M).IsLagrangian := by
  obtain ⟨et, eb⟩ := firstHomologyMap_mirror M
  have key : ∀ y : firstHomology M.carrier, ∃ a ∈ surfaceLagrangian f, ∃ b,
      firstHomologyMap M.bottom a + firstHomologyMap M.top b = y := fun y => by
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, rfl⟩, e⟩ := Submodule.mem_sup.1
      (hM.1.symm ▸ Submodule.mem_top : y ∈ (surfaceLagrangian f).map (firstHomologyMap M.bottom) ⊔
        LinearMap.range (firstHomologyMap M.top))
    exact ⟨a, ha, b, e⟩
  refine ⟨eq_top_iff.2 fun y _ => ?_, ?_⟩
  · obtain ⟨a, ha, b, e⟩ := key y
    refine Submodule.mem_sup.2 ⟨_, ⟨_, surfaceReflection_mem ha, eb _⟩, _, ⟨firstHomologyMap
      (surfaceReflection g : C(standardSurface g, standardSurface g)) b, et _⟩, ?_⟩
    rw [firstHomologyMap_surfaceReflection_twice, firstHomologyMap_surfaceReflection_twice]
    exact e
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, e⟩ := hM.2 ⟨_, surfaceReflection_mem ha, rfl⟩
    exact ⟨_, surfaceReflection_mem hb, (eb _).trans
      ((congrArg _ (firstHomologyMap_surfaceReflection_twice b)).trans (e.trans (et a).symm))⟩

/-- The winding of the pointwise inverse of a map to the circle. -/
theorem winding_inv (F : C(standardSurface g, Circle)) (x : firstHomology (standardSurface g)) :
    winding F⁻¹ x = -winding F x := by
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    (surfaceBasepoint g) x
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective p
  have key : ∀ G : C(standardSurface g, Circle), winding G (Hurewicz.loopClass
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (surfaceBasepoint g) (Additive.ofMul q)) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (G (surfaceBasepoint g))
        (FundamentalGroup.map G (surfaceBasepoint g) q)) := fun G => by
    show (Hurewicz.circleHomologyOneEquiv _) (firstHomologyMap G (Hurewicz.loopClass _ _
      (Additive.ofMul q))) = _
    rw [firstHomologyMap]
    erw [Hurewicz.loopClass_map, Hurewicz.circleHomologyOneEquiv_loopClass]
    rfl
  rw [key, key, Circle.fundamentalGroupEquiv_map_inv']
  rfl

theorem radius_reflect (i : Fin g) (q : Space) : radius i (reflect q) = radius i.rev q := by
  rw [radius, handleCoord_reflect, neg_sq]
  rfl

/-- The angle round the core of a handle at the mirror image of a point. -/
theorem angleMap_comp_surfaceReflection (i : Fin g) :
    (angleMap i).comp (surfaceReflection g : C(standardSurface g, standardSurface g)) =
      angleMap i.rev := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  have e : position i (reflect x) = position i.rev x := by
    rw [position, radius_reflect]
    rfl
  show position i (reflect x) / ‖position i (reflect x)‖ = _
  rw [e]
  rfl

/-- The angle along a handle at the mirror image of a point. -/
theorem alongMap_comp_surfaceReflection (i : Fin g) :
    (alongMap i).comp (surfaceReflection g : C(standardSurface g, standardSurface g)) =
      (alongMap i.rev)⁻¹ := by
  refine ContinuousMap.ext fun x => ?_
  show (if coreDistSq g i (reflect x) = (1 / 12) ^ 2 then Circle.exp (angle i (reflect x))
    else 1) = (if coreDistSq g i.rev x = (1 / 12) ^ 2 then Circle.exp (angle i.rev x) else 1)⁻¹
  rw [coreDistSq_reflect]
  split_ifs with h
  · have e : angle i (reflect x) = -angle i.rev x + 2 * Real.pi := by
      rw [angle, angle, handleCoord_reflect, radius_reflect]
      ring
    rw [e, Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_neg]
  · rw [inv_one]

/-- The reflection exchanges the handles, keeps the meridians and reverses the parallels. -/
theorem firstHomologyMap_surfaceReflection (i : Fin g) :
    firstHomologyMap (surfaceReflection g : C(standardSurface g, standardSurface g))
        (meridianClass i) = meridianClass i.rev ∧
      firstHomologyMap (surfaceReflection g : C(standardSurface g, standardSurface g))
        (parallelClass i) = -parallelClass i.rev := by
  have hr : ∀ j : Fin g, j.rev = i ↔ j = i.rev := fun j => by rw [Fin.rev_eq_iff]
  constructor
  · rw [eq_winding_combination (firstHomologyMap _ (meridianClass i))]
    simp [← winding_comp_apply, angleMap_comp_surfaceReflection, alongMap_comp_surfaceReflection,
      winding_inv, core_meridianClass, along_meridianClass, hr]
  · rw [eq_winding_combination (firstHomologyMap _ (parallelClass i))]
    simp [← winding_comp_apply, angleMap_comp_surfaceReflection, alongMap_comp_surfaceReflection,
      winding_inv, core_parallelClass, along_parallelClass, hr]

/-- **A Lagrangian cobordism which is not equivalent to its mirror image**: the mapping cylinder
of the twist of the handle of `F₁`. -/
theorem exists_not_equivalent_mirror :
    ∃ M : Cobordism 1 1, M.IsLagrangian ∧ ¬ (mirror M).Equivalent M := by
  have hφ := fixesRim_handleTwist (0 : Fin 1)
  obtain ⟨et, eb⟩ := Cobordism.firstHomologyMap_mappingCylinder hφ
  obtain ⟨hα, hβ⟩ := firstHomologyMap_surfaceReflection (0 : Fin 1)
  obtain ⟨hTα, hTβ⟩ := firstHomologyMap_handleTwist_one (zero_mem (surfaceLagrangian 1))
  refine ⟨Cobordism.mappingCylinder (handleTwist (0 : Fin 1)) hφ,
    (Cobordism.isLagrangian_mappingCylinder_iff hφ).2 (map_surfaceLagrangian_handleTwist 0), ?_⟩
  set M := Cobordism.mappingCylinder (handleTwist (0 : Fin 1)) hφ with hM
  rintro ⟨F, hF, -⟩
  let r : C(standardSurface 1, standardSurface 1) := surfaceReflection 1
  let Φ : C(M.carrier, M.carrier) := ⟨F, F.continuous⟩
  have ht : ∀ a, firstHomologyMap Φ (firstHomologyMap M.top (firstHomologyMap r a)) =
      firstHomologyMap M.top a := fun a => by
    rw [← firstHomologyMap_comp_apply, ← firstHomologyMap_comp_apply]
    exact congrArg (fun u => firstHomologyMap u a) (ContinuousMap.ext fun x =>
      (congrArg F (mirror_top M x)).symm.trans (hF _))
  have hb : ∀ a, firstHomologyMap Φ (firstHomologyMap M.bottom (firstHomologyMap r a)) =
      firstHomologyMap M.bottom a := fun a => by
    rw [← firstHomologyMap_comp_apply, ← firstHomologyMap_comp_apply]
    exact congrArg (fun u => firstHomologyMap u a) (ContinuousMap.ext fun x =>
      (congrArg F (mirror_bottom M x)).symm.trans (hF _))
  let B : firstHomology (standardSurface 1) →ₗ[ℤ] firstHomology M.carrier :=
    firstHomologyMap (Cobordism.identity 1).top
  have hB : Function.Injective B :=
    (Cobordism.firstHomologyMap_identity_ends 1).1.1
  set T := firstHomologyMap (handleTwist (0 : Fin 1) : C(standardSurface 1, standardSurface 1))
  have et' : ∀ a, firstHomologyMap M.top a = B (T a) := LinearMap.congr_fun et
  have eb' : ∀ a, firstHomologyMap M.bottom a = B a := LinearMap.congr_fun eb
  simp only [et'] at ht
  simp only [eb'] at hb
  have hT : T (parallelClass 0) = parallelClass 0 - meridianClass 0 := by
    rw [sub_zero] at hTβ
    rw [sub_eq_iff_eq_add.1 hTβ]
    abel
  have hα' : firstHomologyMap r (meridianClass 0) = meridianClass 0 := hα
  have hβ' : firstHomologyMap r (parallelClass 0) = -parallelClass 0 := hβ
  have key := ht (parallelClass 0)
  rw [hβ', map_neg, hT, neg_sub,
    show meridianClass 0 - parallelClass 0 = firstHomologyMap r (meridianClass 0 + parallelClass 0)
      by rw [map_add, hα', hβ', sub_eq_add_neg], hb] at key
  have h := congrArg (winding (angleMap (0 : Fin 1))) (hB key)
  rw [map_add, map_sub, core_meridianClass, core_parallelClass, if_pos rfl] at h
  norm_num at h

end FurtherTheory.MirrorCobordism

end
