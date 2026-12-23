/-
The infinitesimal deformations of a curve that is a part of another.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CurveAction
import Canon.Lemmas.GromovWitten.FixedMaps.FieldValue
import Canon.Lemmas.GromovWitten.FixedMaps.QuadraticMap
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Stable
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Deformations of parts of curves

A curve with nodes can be cut at some of them.  A deformation of a piece then gives a deformation of
the whole curve.  This map respects the actions of corresponding vector fields.  An isomorphism is
the case in which the piece is the whole curve.

## Main definitions

* `RiemannSurface.pullQuadratic`: the pull-back of quadratic differentials.
* `GromovWitten.FixedMaps.IsPart`: a curve is a part of another one.
* `GromovWitten.FixedMaps.IsPart.pushDeformations`: the image of a deformation.

## Main result

* `GromovWitten.FixedMaps.IsPart.pushDeformations_deformationAction`
-/

open Filter Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold TensorProduct

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- A vector field is determined by its values. -/
theorem eq_of_fieldValue_eq {v w : atlas ℂ X → ℂ → ℂ} (hv : v ∈ vectorFields X)
    (hw : w ∈ vectorFields X) (h : ∀ x, fieldValue x v = fieldValue x w) : v = w := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · have h1 := isTensorAt_of_mem_vectorFields hv (e.1.symm z) ⟨_, chart_mem_atlas ℂ (e.1.symm z)⟩ e
      (mem_chart_source ℂ _) (e.1.map_target hz)
    have h2 := isTensorAt_of_mem_vectorFields hw (e.1.symm z) ⟨_, chart_mem_atlas ℂ (e.1.symm z)⟩ e
      (mem_chart_source ℂ _) (e.1.map_target hz)
    rw [e.1.right_inv hz] at h1 h2
    rw [h1, h2]
    exact congrArg (· * _) (h _)
  · rw [(hv e e).2.1 hz, (hw e e).2.1 hz]

variable [Nonempty X] {i : X → Y} (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (ho : IsOpenEmbedding i)
  {v : atlas ℂ X → ℂ → ℂ} {v' : atlas ℂ Y → ℂ → ℂ} {S : Set X} {S' : Set Y}
include hi

/-- A vector field is the pull-back of another if `i` carries its values to those of the other. -/
theorem tensorMap_eq_of_fieldValue_eq (hv : v ∈ vectorFields X) (hv' : v' ∈ vectorFields Y)
    (h : ∀ x, fieldValue (i x) v' = curveDeriv i x (fieldValue x v)) :
    tensorMap (-1) (ho.toOpenPartialHomeomorph i).symm v' = v := by
  set E := ho.toOpenPartialHomeomorph i
  have hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source := hi.mdifferentiableOn
  refine eq_of_fieldValue_eq (tensorMap_mem_vectorFields (E := E.symm) hE isClosed_univ
    (fun e y _ hy => differentiableAt_of_mem_vectorFields hv' hy)
    fun y _ => isTensorAt_of_mem_vectorFields hv' y) hv fun x => ?_
  have hx : i x ∈ E.target := E.map_source (mem_univ x)
  have hE' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E.symm (i x) :=
    (mdifferentiableOn_symm_of_holomorphic hE).mdifferentiableAt (E.open_target.mem_nhds hx)
  have h1 := fieldValue_tensorMap (E := E.symm) hE' hE hx v'
  have h2 : (curveDeriv E.symm (i x)).comp (curveDeriv i x) = curveDeriv (E.symm ∘ i) x :=
    (mfderiv_comp x hE' (hi x)).symm
  rw [show E.symm ∘ i = id from funext fun x => E.left_inv (mem_univ x), curveDeriv_id] at h2
  rw [h] at h1
  refine (congrArg (fieldValue · _) (E.left_inv (mem_univ x))).symm.trans (h1.trans ?_)
  exact DFunLike.congr_fun h2 _

/-- The weights at corresponding zeros are the same. -/
theorem zeroWeight_eq_of_fieldValue_eq (ho : IsOpenEmbedding i) (hv : v ∈ vectorFields X)
    (hv' : v' ∈ vectorFields Y) (h : ∀ x, fieldValue (i x) v' = curveDeriv i x (fieldValue x v))
    {x : X} (h0 : fieldValue x v = 0) : zeroWeight v' (i x) = zeroWeight v x := by
  set E := ho.toOpenPartialHomeomorph i
  have h1 := zeroWeight_tensorMap (E := E.symm) (hi.mdifferentiableOn (s := univ))
    (E.map_source (mem_univ x)) hv' ((h x).trans (by rw [h0, map_zero]))
  rw [tensorMap_eq_of_fieldValue_eq hi ho hv hv' h] at h1
  exact h1.symm.trans (congrArg (zeroWeight v) (E.left_inv (mem_univ x)))

/-- The **pull-back of quadratic differentials**. -/
def pullQuadratic (hS' : S'.Finite) (hS : ∀ x, i x ∈ S' ↔ x ∈ S) :
    quadraticDifferentials S' →ₗ[ℂ] quadraticDifferentials S where
  toFun q := ⟨tensorMap 2 (ho.toOpenPartialHomeomorph i).symm q.1,
    tensorMap_mem_quadraticDifferentials hS'.isClosed q.2 (hi.mdifferentiableOn (s := univ))
      isClosed_univ fun y hy => by
        rw [← hS]
        exact (congrArg (· ∈ S') ((ho.toOpenPartialHomeomorph i).right_inv hy)).to_iff⟩
  map_add' p q := Subtype.ext (tensorMap_add p.1 q.1)
  map_smul' c q := Subtype.ext (tensorMap_smul c q.1)

/-- The pull-back respects Lie derivatives. -/
theorem pullQuadratic_lieQuadratic (hS' : S'.Finite) (hS : ∀ x, i x ∈ S' ↔ x ∈ S)
    (hSf : S.Finite) {v : vectorFieldsVanishing S} {v' : vectorFieldsVanishing S'}
    (h : ∀ x, fieldValue (i x) v'.1 = curveDeriv i x (fieldValue x v.1))
    (q : quadraticDifferentials S') :
    pullQuadratic hi ho hS' hS (lieQuadratic hS' v' q) =
      lieQuadratic hSf v (pullQuadratic hi ho hS' hS q) := by
  refine Subtype.ext (funext fun e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' Sᶜ
  · refine (tensorMap_lieDerivative (E := (ho.toOpenPartialHomeomorph i).symm)
      (hi.mdifferentiableOn (s := univ)) v'.2.1 ⟨hz.1, mem_univ _⟩
      (Eventually.of_forall (isTensorAt_of_mem_quadraticDifferentials q.2))
      (differentiableAt_of_mem_quadraticDifferentials hS'.isClosed q.2 (mem_chart_source ℂ _)
        fun h' => hz.2 ((hS _).1 h'))).trans ?_
    rw [tensorMap_eq_of_fieldValue_eq hi ho v.2.1 v'.2.1 h]
    rfl
  · exact (((pullQuadratic hi ho hS' hS (lieQuadratic hS' v' q)).2.1 e e).2.1 hz).trans
      (((lieQuadratic hSf v (pullQuadratic hi ho hS' hS q)).2.1 e e).2.1 hz).symm

end RiemannSurface

namespace GromovWitten.FixedMaps

open RiemannSurface

variable {n n' : ℕ} {C : NodalCurve n} {C' : NodalCurve n'} {i : C.carrier → C'.carrier}

/-- A point is a branch of one node at most. -/
theorem eq_of_mem_node {k l : Fin C.nodes} {x : C.carrier} (hk : x ∈ s((C.node k).1, (C.node k).2))
    (hl : x ∈ s((C.node l).1, (C.node l).2)) : k = l := by
  have h (k : Fin C.nodes) (hk : x ∈ s((C.node k).1, (C.node k).2)) :
      ∃ b : Bool, (if b then (C.node k).2 else (C.node k).1) = x := by
    rcases Sym2.mem_iff.1 hk with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  obtain ⟨b, hb⟩ := h k hk
  obtain ⟨b', hb'⟩ := h l hl
  exact congrArg Prod.fst (C.injective_branch (a₁ := (k, b)) (a₂ := (l, b')) (hb.trans hb'.symm))

/-- The coordinate of the tensor of tangent vectors by which a deformation smooths a node, in the
charts at the branches. -/
def smoothingCoordinate (k : Fin C.nodes) : Deformations C →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ LinearMap.proj k ∘ₗ
    LinearMap.snd ℂ (Module.Dual ℂ (quadraticDifferentials C.specialSet)) (∀ k, SmoothingLine C k)

/-- A node is not smoothed if the coordinate of the tensor of tangent vectors is `0`. -/
theorem smoothingCoordinate_eq_zero {x : Deformations C} {k : Fin C.nodes} :
    smoothingCoordinate k x = 0 ↔ x.2 k = 0 := by
  refine ⟨fun h => (TensorProduct.lid ℂ ℂ).injective (Eq.trans ?_ (map_zero _).symm), fun h =>
    (congrArg (LinearMap.mul' ℂ ℂ) h).trans (map_zero _)⟩
  rw [← h]
  exact DFunLike.congr_fun (TensorProduct.ext' fun _ _ => rfl :
    (TensorProduct.lid ℂ ℂ).toLinearMap = LinearMap.mul' ℂ ℂ) _

/-- The map `i` carries the branches of the node `k` to those of the node `k'`. -/
def MapsNode (i : C.carrier → C'.carrier) (k : Fin C.nodes) (k' : Fin C'.nodes) : Prop :=
  Sym2.map i s((C.node k).1, (C.node k).2) = s((C'.node k').1, (C'.node k').2)

/-- The curve `C` **is a part** of the curve `C'`, by the map `i` of the normalisations.  If `C'` is
cut at some nodes, with two new marked points for each, then `C` consists of some of the pieces. -/
structure IsPart (C : NodalCurve n) (C' : NodalCurve n') (i : C.carrier → C'.carrier) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i
  isOpenEmbedding : IsOpenEmbedding i
  mem_specialSet_iff (x : C.carrier) : i x ∈ C'.specialSet ↔ x ∈ C.specialSet
  exists_mapsNode (k : Fin C.nodes) : ∃ k', MapsNode i k k'

namespace IsPart

/-- An isomorphism of curves makes the one a part of the other: the whole curve. -/
theorem of_biholomorph {C C' : NodalCurve n} {H : Biholomorph C.carrier C'.carrier}
    (hn : Sym2.map H.toEquiv '' C.nodePairs = C'.nodePairs)
    (hm : ∀ k, H.toEquiv (C.mark k) = C'.mark k) : IsPart C C' H.toEquiv where
  mdifferentiable := H.mdifferentiable_toFun
  isOpenEmbedding := (biholHomeomorph H).isOpenEmbedding
  mem_specialSet_iff x := by
    simp only [NodalCurve.specialSet, mem_union, NodalCurve.mem_branchSet_iff_exists_pair, ← hn,
      exists_mem_image, Sym2.mem_map, mem_range, ← hm, H.toEquiv.injective.eq_iff,
      exists_eq_right]
  exists_mapsNode k := by
    obtain ⟨k', hk'⟩ := hn.le ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k', hk'.symm⟩

variable [Nonempty C.carrier] (hi : IsPart C C' i)
include hi

open scoped Classical in
/-- The **image of a deformation** of a part.  The tensors of tangent vectors by which a node is
smoothed are carried along by the derivative; the order of the branches of the node does not matter,
as `a ⊗ b = b ⊗ a` for complex numbers.  The other nodes are not smoothed. -/
def pushDeformations : Deformations C →ₗ[ℂ] Deformations C' :=
  (pullQuadratic hi.mdifferentiable hi.isOpenEmbedding C'.finite_specialSet
    hi.mem_specialSet_iff).dualMap.prodMap
      (LinearMap.pi fun k' => ∑ k with MapsNode i k k', (TensorProduct.map
        (curveDeriv i (C.node k).1 : ℂ →ₗ[ℂ] ℂ) (curveDeriv i (C.node k).2 : ℂ →ₗ[ℂ] ℂ) :
          SmoothingLine C k →ₗ[ℂ] SmoothingLine C' k') ∘ₗ LinearMap.proj k)

open scoped Classical in
theorem pushDeformations_snd (x : Deformations C) (k' : Fin C'.nodes) :
    (hi.pushDeformations x).2 k' = ∑ k with MapsNode i k k', (TensorProduct.map
      (curveDeriv i (C.node k).1 : ℂ →ₗ[ℂ] ℂ) (curveDeriv i (C.node k).2 : ℂ →ₗ[ℂ] ℂ) (x.2 k) :
        SmoothingLine C' k') :=
  LinearMap.sum_apply ..

/-- The nodes off the part are not smoothed. -/
theorem pushDeformations_snd_eq_zero (x : Deformations C) {k' : Fin C'.nodes}
    (hk' : ∀ k, ¬ MapsNode i k k') : (hi.pushDeformations x).2 k' = 0 := by
  classical
  exact (hi.pushDeformations_snd x k').trans
    (Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).2 (hk' k))

/-- **The images of deformations respect the actions** of corresponding vector fields. -/
theorem pushDeformations_deformationAction {v : vectorFieldsVanishing C.specialSet}
    {v' : vectorFieldsVanishing C'.specialSet}
    (hv : ∀ x, fieldValue (i x) v'.1 = curveDeriv i x (fieldValue x v.1))
    (x : Deformations C) : hi.pushDeformations (deformationAction v x) =
      deformationAction v' (hi.pushDeformations x) := by
  classical
  refine Prod.ext (LinearMap.ext fun q => ?_) (funext fun k' => ?_)
  · exact (congrArg x.1 (pullQuadratic_lieQuadratic _ _ _ _ C.finite_specialSet hv q)).symm
  · have h (p : C.carrier) (hp : p ∈ C.specialSet) : zeroWeight v'.1 (i p) = zeroWeight v.1 p :=
      zeroWeight_eq_of_fieldValue_eq hi.mdifferentiable hi.isOpenEmbedding v.2.1 v'.2.1 hv
        (v.2.2 p hp)
    refine (hi.pushDeformations_snd _ k').trans (Eq.trans ?_ (congrArg ((zeroWeight v'.1
      (C'.node k').1 + zeroWeight v'.1 (C'.node k').2) • ·) (hi.pushDeformations_snd x k').symm))
    refine (Finset.sum_congr rfl fun k hk => ?_).trans
      (map_sum (LinearMap.lsmul ℂ (SmoothingLine C' k') _) _ _).symm
    have h1 : zeroWeight v.1 (C.node k).1 + zeroWeight v.1 (C.node k).2 =
        zeroWeight v'.1 (C'.node k').1 + zeroWeight v'.1 (C'.node k').2 := by
      rw [← h (C.node k).1 (.inl ⟨(k, false), rfl⟩), ← h (C.node k).2 (.inl ⟨(k, true), rfl⟩)]
      rcases Sym2.eq_iff.1 (Finset.mem_filter.1 hk).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, add_comm]
    rw [← h1]
    exact (TensorProduct.map (curveDeriv i (C.node k).1 : ℂ →ₗ[ℂ] ℂ)
      (curveDeriv i (C.node k).2 : ℂ →ₗ[ℂ] ℂ)).map_smul _ _

/-- The image smooths the image of a node by the image of the tensor of tangent vectors. -/
theorem smoothingCoordinate_pushDeformations (x : Deformations C) {k : Fin C.nodes}
    {k' : Fin C'.nodes} (hk : MapsNode i k k') :
    smoothingCoordinate k' (hi.pushDeformations x) = curveDeriv i (C.node k).1 1 *
      curveDeriv i (C.node k).2 1 * smoothingCoordinate k x := by
  classical
  have h1 (a b : ℂ →L[ℂ] ℂ) (y : ℂ ⊗[ℂ] ℂ) : LinearMap.mul' ℂ ℂ (TensorProduct.map
      (a : ℂ →ₗ[ℂ] ℂ) (b : ℂ →ₗ[ℂ] ℂ) y) = a 1 * b 1 * LinearMap.mul' ℂ ℂ y := by
    refine DFunLike.congr_fun (f := LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (a : ℂ →ₗ[ℂ] ℂ)
      (b : ℂ →ₗ[ℂ] ℂ)) (g := (a 1 * b 1) • LinearMap.mul' ℂ ℂ) (TensorProduct.ext' fun c c' => ?_) y
    have h2 (a : ℂ →L[ℂ] ℂ) (c : ℂ) : a c = c * a 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    change a c * b c' = a 1 * b 1 * (c * c')
    rw [h2 a, h2 b, mul_mul_mul_comm, mul_comm (c * c')]
  refine (congrArg (LinearMap.mul' ℂ ℂ) ((hi.pushDeformations_snd x k').trans
    (Finset.sum_eq_single k (fun l hl hlk => (hlk ?_).elim) fun h =>
      (h (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)).elim))).trans (h1 _ _ _)
  have h := Sym2.map.injective hi.isOpenEmbedding.injective
    ((Finset.mem_filter.1 hl).2.trans hk.symm)
  exact eq_of_mem_node (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)

end IsPart

namespace StableMap.IsIso

variable {g d : ℕ} {f f' : StableMap g n d} {H : Biholomorph f.curve.carrier f'.curve.carrier}
  (hH : f.IsIso f' H)
include hH

/-- An isomorphism of stable maps makes the one domain a part of the other: the whole curve. -/
theorem isPart : IsPart f.curve f'.curve H.toEquiv :=
  .of_biholomorph hH.1 hH.2.1

/-- The **image of a deformation** of the domain under an isomorphism. -/
abbrev pushDeformations : Deformations f.curve →ₗ[ℂ] Deformations f'.curve :=
  have : Nonempty f.curve.carrier := f.connected.toNonempty.map Quot.out
  hH.isPart.pushDeformations

/-- **An isomorphism respects the actions** of corresponding vector fields. -/
theorem pushDeformations_deformationAction {v : vectorFieldsVanishing f.curve.specialSet}
    {v' : vectorFieldsVanishing f'.curve.specialSet}
    (hv : ∀ x, fieldValue (H.toEquiv x) v'.1 = curveDeriv H.toEquiv x (fieldValue x v.1))
    (x : Deformations f.curve) : hH.pushDeformations (deformationAction v x) =
      deformationAction v' (hH.pushDeformations x) :=
  have : Nonempty f.curve.carrier := f.connected.toNonempty.map Quot.out
  hH.isPart.pushDeformations_deformationAction hv x

/-- The image smooths the image of a node by the image of the tensor of tangent vectors. -/
theorem smoothingCoordinate_pushDeformations (x : Deformations f.curve) {k : Fin f.curve.nodes}
    {k' : Fin f'.curve.nodes} (hk : MapsNode H.toEquiv k k') :
    smoothingCoordinate k' (hH.pushDeformations x) = curveDeriv H.toEquiv (f.curve.node k).1 1 *
      curveDeriv H.toEquiv (f.curve.node k).2 1 * smoothingCoordinate k x :=
  have : Nonempty f.curve.carrier := f.connected.toNonempty.map Quot.out
  hH.isPart.smoothingCoordinate_pushDeformations x hk

end StableMap.IsIso

end GromovWitten.FixedMaps
