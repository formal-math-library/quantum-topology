/-
Deformations of a curve with nodes that come from disjoint parts of it.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DefFibre

/-!
# Deformations of disjoint parts of a curve

Let some disjoint parts of a curve with nodes be given, such that the quadratic differentials vanish
on the other components.  Then a deformation of the curve that does not smooth the other nodes is
given by a deformation of every part.

## Main definition

* `GromovWitten.FixedMaps.IsPart.gluedDeformations`: the deformation of the curve.

## Main results

* `RiemannSurface.bijective_pullQuadratic`: quadratic differentials on disjoint parts.
* `GromovWitten.FixedMaps.IsPart.injective_gluedDeformations`,
  `GromovWitten.FixedMaps.IsPart.mem_range_gluedDeformations`.
-/

open Filter Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold TensorProduct

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {S : Set X}
  {ι : Type*} [Finite ι] {Y : ι → Type*} [∀ v, TopologicalSpace (Y v)] [∀ v, ChartedSpace ℂ (Y v)]
  [∀ v, RiemannSurface (Y v)] [∀ v, Nonempty (Y v)] {i : ∀ v, Y v → X} {T : ∀ v, Set (Y v)}

/-- **Quadratic differentials on parts of a surface**: if they vanish off some disjoint parts, then
they are given by their restrictions to these parts, and the restrictions are arbitrary. -/
theorem bijective_pullQuadratic (hi : ∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v))
    (ho : ∀ v, IsOpenEmbedding (i v)) (hc : ∀ v, IsClosed (range (i v)))
    (hd : ∀ v w x y, i v x = i w y → v = w) (hS : S.Finite) (hT : ∀ v x, i v x ∈ S ↔ x ∈ T v)
    (hq : ∀ q ∈ quadraticDifferentials S, ∀ (e : atlas ℂ X) z, (∀ v, e.1.symm z ∉ range (i v)) →
      q e z = 0) :
    Bijective (LinearMap.pi fun v => pullQuadratic (hi v) (ho v) hS (hT v)) := by
  have := Fintype.ofFinite ι
  set E := fun v => (ho v).toOpenPartialHomeomorph (i v)
  have hEd (v : ι) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (E v) (E v).source := (hi v).mdifferentiableOn
  have hEd' (v : ι) := mdifferentiableOn_symm_of_holomorphic (hEd v)
  have hEt (v : ι) : (E v).target = range (i v) := (ho v).toOpenPartialHomeomorph_target
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun q h0 => Subtype.ext (funext₂ fun e z => ?_)
    by_cases hz : ∃ v, e.1.symm z ∈ range (i v)
    · obtain ⟨v, hz⟩ := hz
      by_cases hze : z ∈ e.1.target
      · have h1 : tensorMap 2 (E v).symm q.1 = 0 := congrArg Subtype.val (congrFun h0 v)
        have h2 := tensorMap_symm_tensorMap (E := (E v).symm) (k := 2) (t := q.1) (e := e) (z := z)
          (hEd' v) (hEd v) hze (mem_of_mem_of_subset hz (hEt v).ge)
          (isTensorAt_of_mem_quadraticDifferentials q.2 _)
        rw [h1] at h2
        refine h2.symm.trans (indicator_apply_eq_zero.2 fun _ => zero_mul _)
      · exact (q.2.1 e e).2.1 fun h => hze h.1
    · exact hq _ q.2 e z (not_exists.1 hz)
  · intro q
    have hTc (v : ι) : IsClosed (T v) := by
      rw [show T v = i v ⁻¹' S from Set.ext fun x => (hT v x).symm]
      exact hS.isClosed.preimage (hi v).continuous
    have hm (v : ι) : tensorMap 2 (E v) (q v).1 ∈ quadraticDifferentials S :=
      tensorMap_mem_quadraticDifferentials (hTc v) (q v).2 (hEd' v) ((hEt v).symm ▸ hc v)
        fun x _ => hT v x
    refine ⟨∑ v, ⟨_, hm v⟩, funext fun v => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single v (fun w _ hw => ?_)
      fun h => absurd (Finset.mem_univ v) h]
    · refine Subtype.ext (funext₂ fun e z => ?_)
      by_cases hze : z ∈ e.1.target
      · exact tensorMap_symm_tensorMap (hEd v) (hEd' v) hze (mem_univ _)
          (isTensorAt_of_mem_quadraticDifferentials (q v).2 _)
      · exact (indicator_of_notMem (fun h' => hze h'.1) _).trans
          (((q v).2.1 e e).2.1 fun h => hze h.1).symm
    · refine Subtype.ext (funext₂ fun e z => ?_)
      refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (indicator_of_notMem ?_ _) _
      rintro ⟨-, h⟩
      rw [mem_preimage, (chartAt ℂ _).left_inv (mem_chart_source ℂ _), hEt] at h
      obtain ⟨y, hy⟩ := h
      exact hw (hd _ _ _ _ hy)

end RiemannSurface

namespace GromovWitten.FixedMaps

open RiemannSurface

namespace IsPart

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {n' : ℕ} {C : ∀ v, NodalCurve (n v)}
  {C' : NodalCurve n'} {i : ∀ v, (C v).carrier → C'.carrier} [∀ v, Nonempty (C v).carrier]
  (hi : ∀ v, IsPart (C v) C' (i v))

/-- Deformations of some parts of a curve give a deformation of the curve. -/
def gluedDeformations : (∀ v, Deformations (C v)) →ₗ[ℂ] Deformations C' :=
  ∑ v, (hi v).pushDeformations ∘ₗ LinearMap.proj v

theorem gluedDeformations_apply (x : ∀ v, Deformations (C v)) :
    gluedDeformations hi x = ∑ v, (hi v).pushDeformations (x v) :=
  LinearMap.sum_apply ..

theorem gluedDeformations_fst (x : ∀ v, Deformations (C v))
    (q : quadraticDifferentials C'.specialSet) : (gluedDeformations hi x).1 q =
      ∑ v, (x v).1 (pullQuadratic (hi v).mdifferentiable (hi v).isOpenEmbedding C'.finite_specialSet
        (hi v).mem_specialSet_iff q) := by
  rw [gluedDeformations_apply, Prod.fst_sum, LinearMap.sum_apply]
  rfl

variable (hd : ∀ v w x y, i v x = i w y → v = w)
include hd

theorem smoothingCoordinate_gluedDeformations (x : ∀ v, Deformations (C v)) {v : ι}
    {k : Fin (C v).nodes} {k' : Fin C'.nodes} (hk : MapsNode (i v) k k') :
    smoothingCoordinate k' (gluedDeformations hi x) = curveDeriv (i v) ((C v).node k).1 1 *
      curveDeriv (i v) ((C v).node k).2 1 * smoothingCoordinate k (x v) := by
  rw [gluedDeformations_apply, map_sum, Finset.sum_eq_single v (fun w _ hw => ?_)
    fun h => absurd (Finset.mem_univ v) h, (hi v).smoothingCoordinate_pushDeformations _ hk]
  refine smoothingCoordinate_eq_zero.2 ((hi w).pushDeformations_snd_eq_zero _ fun l hl => hw ?_)
  have h := Sym2.mem_mk_left (C'.node k').1 (C'.node k').2
  have h1 := h
  rw [← hk] at h
  rw [← hl] at h1
  obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 h
  obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 h1
  exact hd _ _ _ _ (hy.trans hx.symm)

variable (hq : ∀ q ∈ quadraticDifferentials C'.specialSet, ∀ (e : atlas ℂ C'.carrier) z,
  (∀ v, e.1.symm z ∉ range (i v)) → q e z = 0)
include hq

/-- **Deformations of parts of a curve.**  If the quadratic differentials vanish on the components
that are not in the parts, then the deformation of the curve determines those of the parts. -/
theorem injective_gluedDeformations : Injective (gluedDeformations hi) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun v => Prod.ext
    (LinearMap.ext fun q => ?_) (funext fun k => ?_)
  · obtain ⟨-, h1⟩ := bijective_pullQuadratic (fun v => (hi v).mdifferentiable)
      (fun v => (hi v).isOpenEmbedding)
      (fun v => (isCompact_range (hi v).mdifferentiable.continuous).isClosed) hd
      C'.finite_specialSet (fun v => (hi v).mem_specialSet_iff) hq
    obtain ⟨q', hq'⟩ := h1 (Pi.single v q)
    have h2 : ∑ w, (x w).1
        (Pi.single (M := fun v => quadraticDifferentials (C v).specialSet) v q w) = 0 := by
      rw [← hq']
      exact (gluedDeformations_fst hi x q').symm.trans (by rw [hx]; rfl)
    rw [Finset.sum_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw, map_zero])
      fun h => absurd (Finset.mem_univ v) h, Pi.single_eq_same] at h2
    exact h2
  · obtain ⟨k', hk⟩ := (hi v).exists_mapsNode k
    have h1 := smoothingCoordinate_gluedDeformations hi hd x hk
    rw [hx, map_zero, eq_comm, mul_eq_zero] at h1
    refine smoothingCoordinate_eq_zero.1 (h1.resolve_left (mul_ne_zero ?_ ?_)) <;>
    exact curveDeriv_ne_zero (hi v).mdifferentiable (hi v).isOpenEmbedding.injective _

/-- **Deformations of parts of a curve.**  If the quadratic differentials vanish on the components
that are not in the parts, then the deformations of the curve that do not smooth the other nodes
come from deformations of the parts. -/
theorem mem_range_gluedDeformations {y : Deformations C'} :
    y ∈ LinearMap.range (gluedDeformations hi) ↔
      ∀ k', (∀ v k, ¬ MapsNode (i v) k k') → y.2 k' = 0 := by
  classical
  have h0 (x) (k') (hk' : ∀ v k, ¬ MapsNode (i v) k k') : (gluedDeformations hi x).2 k' = 0 := by
    rw [gluedDeformations_apply, Prod.snd_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun v _ => (hi v).pushDeformations_snd_eq_zero _ (hk' v)
  constructor
  · rintro ⟨x, rfl⟩
    exact h0 x
  · intro hy
    let P := LinearEquiv.ofBijective _ (bijective_pullQuadratic (fun v => (hi v).mdifferentiable)
      (fun v => (hi v).isOpenEmbedding)
      (fun v => (isCompact_range (hi v).mdifferentiable.continuous).isClosed) hd
      C'.finite_specialSet (fun v => (hi v).mem_specialSet_iff) hq)
    choose σ hσ using fun v => (hi v).exists_mapsNode
    let x (v : ι) : Deformations (C v) := (y.1 ∘ₗ P.symm.toLinearMap ∘ₗ
      LinearMap.single ℂ (fun v => quadraticDifferentials (C v).specialSet) v,
        fun k => (curveDeriv (i v) ((C v).node k).1 1 * curveDeriv (i v) ((C v).node k).2 1)⁻¹ •
          y.2 (σ v k))
    refine ⟨x, Prod.ext (LinearMap.ext fun q => ?_) (funext fun k' => ?_)⟩
    · have h1 := (congrArg P.symm (Finset.univ_sum_single (P q))).trans (P.symm_apply_apply q)
      exact (gluedDeformations_fst hi x q).trans
        ((map_sum (y.1 ∘ₗ P.symm.toLinearMap) _ _).symm.trans (congrArg y.1 h1))
    · by_cases hk' : ∃ v k, MapsNode (i v) k k'
      · obtain ⟨v, k, hk⟩ := hk'
        obtain rfl : σ v k = k' := eq_of_mem_node (Sym2.mem_mk_left _ _)
          ((hσ v k).symm.trans hk ▸ Sym2.mem_mk_left _ _)
        rw [← sub_eq_zero]
        refine smoothingCoordinate_eq_zero (x := gluedDeformations hi x - y).1 ?_
        rw [map_sub, smoothingCoordinate_gluedDeformations hi hd x (hσ v k), sub_eq_zero]
        refine (congrArg (_ * ·) (map_smul (LinearMap.mul' ℂ ℂ) _ (y.2 (σ v k)))).trans
          (mul_inv_cancel_left₀ (mul_ne_zero ?_ ?_) _) <;>
        exact curveDeriv_ne_zero (hi v).mdifferentiable (hi v).isOpenEmbedding.injective _
      · simp only [not_exists] at hk'
        rw [h0 x k' hk', hy k' hk']

end IsPart

end GromovWitten.FixedMaps
