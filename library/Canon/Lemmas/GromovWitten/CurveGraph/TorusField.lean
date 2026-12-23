/-
The vector field by which a torus acts on a joined curve.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.JoinedCurve
import Canon.Lemmas.GromovWitten.CurveGraph.Nodes
import Canon.Lemmas.GromovWitten.FixedMaps.Rotation
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations

/-!
# The torus on a joined curve

A curve is put together along a graph from stable curves at the vertices and spheres at the edges.
A torus turns these spheres with given weights.  So it acts on the curve by a vector field that is
zero on the curves of the vertices.  Isomorphisms of joined curves respect this.

## Main definitions

* `GromovWitten.CurveGraph.JoinedCurve.torusField`: the vector field.
* `GromovWitten.CurveGraph.JoinedCurve.Iso.pullFields`: the pull-back of vector fields.

## Main results

* `GromovWitten.CurveGraph.JoinedCurve.isRotation`.
* `GromovWitten.CurveGraph.JoinedCurve.Iso.tensorMap_torusField`,
  `GromovWitten.CurveGraph.JoinedCurve.Iso.fieldAction_pullFields`,
  `GromovWitten.CurveGraph.JoinedCurve.Iso.fieldValue_torusField`: isomorphisms respect the torus.
-/

open Canon.Models.RiemannSphereOnePoint Filter Function GromovWitten.FixedMaps RiemannSurface Set
  StableMappingClass.Moduli Topology
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold OnePoint

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] {n : ℕ} {Γ : CurveGraph V E n}

namespace IsJoined

variable {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
  (hD : Γ.IsJoined C D i j)
include hD

/-- The special points on the spheres are ends. -/
theorem exists_eq_endPoint_of_mem_specialSet (hΓ : Γ.IsConnected) {k : E} {z : OnePoint ℂ}
    (hz : j k z ∈ D.specialSet) : ∃ s, z = endPoint s := by
  obtain h | ⟨y, hy⟩ := hz
  · rw [NodalCurve.mem_branchSet_iff_exists_pair, ← mem_branches_iff] at h
    exact hD.exists_eq_endPoint h
  · by_cases hp : Γ.IsPoint (Γ.slotVertex (.inr y))
    · obtain ⟨t, ht⟩ := hΓ.exists_ends_eq k (Γ.slotVertex (.inr y))
      exact ⟨t.2, (hD.cover_injective (hy.symm.trans
        (hD.mark_cover y t ht.symm (by rwa [slotVertex_inl, ht])))).2⟩
    · obtain ⟨x, hx, hxy⟩ := exists_getElem?_slots (Γ := Γ) (.inr y)
      rw [← numPoints_of_not_isPoint hp] at hx
      exact (hD.curve_ne_cover hp _ _ _ ((hD.mark_curve _ ⟨x, hx⟩ y hp hxy).symm.trans hy)).elim

/-- **The torus lifts to the curve.** -/
theorem exists_isRotation [Finite E] (hΓ : Γ.IsConnected) (c : E → ℂ) :
    ∃ ζ, IsRotation D.specialSet j c ζ := by
  refine FixedMaps.exists_isRotation (fun k => (hD.cover k).1) (fun k => (hD.cover k).2)
    (fun k l hkl => disjoint_left.2 ?_) (fun k z hz => ?_) c
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact hkl (hD.cover_injective hz').1.symm
  · obtain ⟨_ | _, rfl⟩ := hD.exists_eq_endPoint_of_mem_specialSet hΓ hz
    exacts [.inl rfl, .inr rfl]

end IsJoined

namespace JoinedCurve

open scoped Classical in
/-- **The vector field by which the torus acts** on a joined curve: it turns the sphere of the edge
`k` with the weight `c k` at its first end, and vanishes on the curves of the vertices. -/
def torusField (A : JoinedCurve Γ) (c : E → ℂ) : atlas ℂ A.domain.carrier → ℂ → ℂ :=
  if h : ∃ ζ, IsRotation A.domain.specialSet A.cover c ζ then h.choose else 0

/-- The homeomorphism of the curves. -/
abbrev Iso.homeomorph {A A' : JoinedCurve Γ} (I : A.Iso A') :
    OpenPartialHomeomorph A.domain.carrier A'.domain.carrier :=
  (biholHomeomorph I.domain).toOpenPartialHomeomorph

/-- An isomorphism makes the one curve a part of the other: the whole curve. -/
theorem Iso.isPart {A A' : JoinedCurve Γ} (I : A.Iso A') :
    IsPart A.domain A'.domain I.domain.toEquiv :=
  .of_biholomorph I.image_nodePairs I.domain_mark

variable [Finite E] (hΓ : Γ.IsConnected) {A A' : JoinedCurve Γ} (c : E → ℂ)
include hΓ

variable (A) in
theorem isRotation : IsRotation A.domain.specialSet A.cover c (A.torusField c) := by
  have h := A.isJoined.exists_isRotation hΓ c
  rw [torusField, dif_pos h]
  exact h.choose_spec

/-- **The torus acts naturally**: isomorphisms carry the vector fields to each other. -/
theorem Iso.tensorMap_torusField (I : A.Iso A') :
    tensorMap (-1) I.homeomorph.symm (A'.torusField c) = A.torusField c := by
  have h := A.isRotation hΓ c
  have h' := A'.isRotation hΓ c
  have hv := h'.mem.1
  have hm : tensorMap (-1) I.homeomorph.symm (A'.torusField c) ∈ vectorFields A.domain.carrier :=
    tensorMap_mem_vectorFields (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ))
      (by simp) (fun _ _ _ => differentiableAt_of_mem_vectorFields hv)
      fun x _ => isTensorAt_of_mem_vectorFields hv x
  funext F z
  by_cases hz : ∃ k, F.1.symm z ∈ range (A.cover k)
  · obtain ⟨k, hz⟩ := hz
    rw [← h.tensorMap_tensorMap hm hz, ← h.tensorMap_tensorMap h.mem.1 hz, h.tensorMap_eq,
      ← h'.tensorMap_eq k]
    have : Nonempty A.domain.carrier := ⟨F.1.symm z⟩
    have hI : I.homeomorph = I.isOpenEmbedding.toOpenPartialHomeomorph I.domain.toEquiv := by
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun x => ?_) (by simp)
      obtain ⟨y, rfl⟩ := I.domain.toEquiv.surjective x
      exact ((biholHomeomorph I.domain).symm_apply_apply y).trans
        (I.isOpenEmbedding.toOpenPartialHomeomorph_left_inv _).symm
    rw [hI]
    exact congrArg (tensorMap (-1) (h.sphere k) · F z) (tensorMap_comp
      I.domain.mdifferentiable_toFun I.isOpenEmbedding (h.mdifferentiable k) (h.isOpenEmbedding k)
      (h'.isOpenEmbedding k) (I.domain_cover k) (isTensorAt_of_mem_vectorFields hv))
  · rw [h.eq_zero F z (not_exists.1 hz)]
    refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (h'.eq_zero _ _ fun k => ?_) _
    rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
    rintro ⟨x, hx⟩
    exact hz ⟨k, x, I.domain.toEquiv.injective ((I.domain_cover k x).trans hx)⟩

omit [Finite E] hΓ in
/-- The **pull-back of vector fields** that vanish at the special points. -/
def Iso.pullFields (I : A.Iso A') :
    vectorFieldsVanishing A'.domain.specialSet →ₗ[ℂ] vectorFieldsVanishing A.domain.specialSet where
  toFun v := ⟨tensorMap (-1) I.homeomorph.symm v.1,
    tensorMap_mem_vectorFields (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ))
      (by simp) (fun _ _ _ => differentiableAt_of_mem_vectorFields v.2.1)
      fun x _ => isTensorAt_of_mem_vectorFields v.2.1 x, fun x hx => by
        refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (v.2.2 _ ?_) _
        rw [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        exact (I.isPart.mem_specialSet_iff x).2 hx⟩
  map_add' v w := Subtype.ext (tensorMap_add v.1 w.1)
  map_smul' c v := Subtype.ext (tensorMap_smul c v.1)

/-- The pull-back of vector fields respects the torus. -/
theorem Iso.fieldAction_pullFields (I : A.Iso A')
    (v : vectorFieldsVanishing A'.domain.specialSet) :
    fieldAction ⟨A.torusField c, (A.isRotation hΓ c).mem⟩ (I.pullFields v) =
      I.pullFields (fieldAction ⟨A'.torusField c, (A'.isRotation hΓ c).mem⟩ v) := by
  refine Eq.trans (congrArg Neg.neg (Subtype.ext (funext₂ fun F z => ?_))) (map_neg I.pullFields
    (lieField ⟨A'.torusField c, (A'.isRotation hΓ c).mem⟩ v)).symm
  by_cases hz : z ∈ F.1.target
  · have h := tensorMap_lieDerivative (k := -1) (E := I.homeomorph.symm)
      (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (A'.isRotation hΓ c).mem.1
      (f := F) ⟨hz, by simp⟩ (.of_forall (isTensorAt_of_mem_vectorFields v.2.1))
      (differentiableAt_of_mem_vectorFields v.2.1 (mem_chart_source ℂ _))
    rw [I.tensorMap_torusField hΓ] at h
    exact h.symm
  · exact ((Subtype.prop (lieField _ _)).1 F F).2.1 hz |>.trans
      ((Subtype.prop (I.pullFields _)).1 F F |>.2.1 hz).symm

omit [Finite E] hΓ in
/-- The value of the image of a vector field. -/
theorem Iso.fieldValue_pullFields_symm (I : A.Iso A')
    (v : vectorFieldsVanishing A.domain.specialSet) (x : A.domain.carrier) :
    fieldValue (I.domain.toEquiv x) (I.symm.pullFields v).1 =
      curveDeriv I.domain.toEquiv x (fieldValue x v.1) :=
  fieldValue_tensorMap (E := I.symm.homeomorph.symm) (x := x) (I.domain.mdifferentiable_toFun x)
    (I.symm.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (by simp) v.1

/-- The values of the vector fields of the torus correspond. -/
theorem Iso.fieldValue_torusField (I : A.Iso A') (x : A.domain.carrier) :
    fieldValue (I.domain.toEquiv x) (A'.torusField c) =
      curveDeriv I.domain.toEquiv x (fieldValue x (A.torusField c)) := by
  rw [← I.symm.tensorMap_torusField hΓ c]
  exact I.fieldValue_pullFields_symm ⟨A.torusField c, (A.isRotation hΓ c).mem⟩ x

/-- The weights of the torus at the special points correspond. -/
theorem Iso.zeroWeight_torusField (I : A.Iso A') {x : A.domain.carrier}
    (hx : x ∈ A.domain.specialSet) :
    zeroWeight (A'.torusField c) (I.domain.toEquiv x) = zeroWeight (A.torusField c) x := by
  have h := zeroWeight_tensorMap (E := I.symm.homeomorph.symm) (x := x)
    (I.symm.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (by simp)
    (A.isRotation hΓ c).mem.1 ((A.isRotation hΓ c).mem.2 x hx)
  rwa [I.symm.tensorMap_torusField hΓ] at h

end JoinedCurve

end GromovWitten.CurveGraph
