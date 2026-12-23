/-
The labelled cylinder over the sphere with one vertex.
-/
import Canon.Lemmas.StringNet.ExtendedCylinderUnit

/-!
# The labelled cylinder over the sphere with one vertex

On the sphere with one vertex, one edge and two faces, each an ordinary 2-cell or a disc coloured by
the unit object with a half-braiding, the labelled cylinder is the multiplication by a scalar: a
loop around the vertex crosses the legs of the discs and bounds a disc.

## Main results

* `FurtherNotions.TuraevViro.discProject_comp_discLoopsTensor_loopSphere`: the scalar.
-/

universe w v u t

namespace FurtherNotions.TuraevViro

open StringNet CombinatorialMapB
open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB
open scoped DirectSum

variable (k : Type w) [Field k]

/-- A map between two summands of a direct sum as a component of an operator on the whole sum. -/
private theorem exists_component_eq {Λ σ : Type*} [Finite Λ] [Finite σ] {H : Λ → Type*}
    [∀ l, AddCommGroup (H l)] [∀ l, Module k (H l)] [DecidableEq Λ] (κ : σ) (a : σ → k)
    (ha : ∀ κ', κ' ≠ κ → a κ' = 0) (G : ∀ l, σ → ∀ l', H l →ₗ[k] H l') :
    ∃ T : (⨁ l, H l) →ₗ[k] ⨁ l, H l,
      (∀ l y, T (DirectSum.lof k Λ H l y) =
        (∑ᶠ l', ∑ᶠ κ', a κ' • (DirectSum.lof k Λ H l' ∘ₗ G l κ' l')) y) ∧
      ∀ l y, DirectSum.component k Λ H l (T (DirectSum.lof k Λ H l y)) = a κ • G l κ l y := by
  let _ : Fintype Λ := Fintype.ofFinite _
  let _ : Fintype σ := Fintype.ofFinite _
  refine ⟨DirectSum.toModule k Λ _ fun l ↦
      ∑ᶠ l', ∑ᶠ κ', a κ' • (DirectSum.lof k Λ H l' ∘ₗ G l κ' l'),
    fun l y ↦ DirectSum.toModule_lof k l y, fun l y ↦ ?_⟩
  rw [DirectSum.toModule_lof]
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl fun l' _ ↦ Finset.sum_eq_single (M := H l →ₗ[k] ⨁ l, H l) κ
    (fun κ' _ h ↦ by rw [ha κ' h, zero_smul]) fun h ↦ absurd (Finset.mem_univ κ) h]
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, LinearMap.comp_apply]
  refine (Finset.sum_eq_single l (fun l' _ h ↦ ?_) fun h ↦ absurd (Finset.mem_univ l) h).trans ?_
  · exact (congrArg _ ((DirectSum.component.of _ _ _ _).trans (dif_neg h))).trans (smul_zero _)
  · exact congrArg _ (DirectSum.component.lof_self _ _ _)

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsSpherical C] in
open Classical in
/-- The labelled cylinder as a component of an operator on the whole state space: the sum over all
labels at the top, with the labels `κ` over the vertices. -/
private theorem exists_labelledCylinder_eq {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
    (κ : V → SimpleClass C) (a : (V → SimpleClass C) → k) (ha : ∀ κ', κ' ≠ κ → a κ' = 0) :
    ∃ T : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M o base Y,
      (∀ l y, T (discLabelIncl k M o base Y l y) =
        (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ' : V → SimpleClass C, a κ' •
          (discLabelIncl k M o base Y l' ∘ₗ
            discProject k M o base.1 Y (loopColour o (fun v ↦ (κ' v).out) fun e ↦ (l e).out)
              (fun e ↦ (l' e).out) ∘ₗ
            discLoopsTensor k M o base.1 Y (fun v ↦ (κ' v).out) fun e ↦ (l e).out)) y) ∧
      ∀ (l : E → SimpleClass C)
        (y : extendedLabelledStateSpace k M o base Y fun e ↦ (l e).out),
        DirectSum.component k (E → SimpleClass C)
          (fun l ↦ extendedLabelledStateSpace k M o base Y fun e ↦ (l e).out) l
          (T (discLabelIncl k M o base Y l y)) =
        a κ • (discProject k M o base.1 Y (loopColour o (fun v ↦ (κ v).out) fun e ↦ (l e).out)
          (fun e ↦ (l e).out) ∘ₗ
            discLoopsTensor k M o base.1 Y (fun v ↦ (κ v).out) fun e ↦ (l e).out) y := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  exact exists_component_eq k
    (H := fun l : E → SimpleClass C ↦ extendedLabelledStateSpace k M o base Y fun e ↦ (l e).out)
    κ a ha fun l κ' l' ↦
      discProject k M o base.1 Y (loopColour o (fun v ↦ (κ' v).out) fun e ↦ (l e).out)
          (fun e ↦ (l' e).out) ∘ₗ
        discLoopsTensor k M o base.1 Y (fun v ↦ (κ' v).out) fun e ↦ (l e).out

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The component of a vector with the labelling `l` is the vector. -/
private theorem component_discLabelIncl {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : StringNet.Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
    (l : E → SimpleClass C) (y : extendedLabelledStateSpace k M o base Y fun e ↦ (l e).out) :
    DirectSum.component k (E → SimpleClass C)
      (fun l ↦ extendedLabelledStateSpace k M o base Y fun e ↦ (l e).out) l
      (discLabelIncl k M o base Y l y) = y := by
  classical exact DirectSum.component.lof_self _ _ _

omit [IsSpherical C] in
/-- On the sphere with one vertex, one edge and two faces, let each face `f` be an ordinary 2-cell,
with `c f i = 1`, or a disc coloured by the unit object with a half-braiding whose inverse at the
dual of the chosen object of every class `i` is `c f i` times the unit isomorphisms.  The cylinder
whose edges are labelled by `l` at the bottom and the top and by `κ` over the vertex is the
multiplication by `c 0 κ * c 1 κ * dim κ / dim l`. -/
theorem discProject_comp_discLoopsTensor_loopSphere (Y : Fin 2 → Option (Center C))
    (c : Fin 2 → SimpleClass C → k)
    (hY : ∀ f, (Y f = none ∧ ∀ i, c f i = 1) ∨
      ∃ β : HalfBraiding (𝟙_ C), Y f = some ⟨𝟙_ C, β⟩ ∧ ∀ i : SimpleClass C,
        (β.β ((i.out)ᘁ)).inv = c f i • ((ρ_ ((i.out)ᘁ)).hom ≫ (λ_ ((i.out)ᘁ)).inv))
    (l κ : Fin 1 → SimpleClass C) :
    discProject k loopSphere loopSphereOrientation loopSphereBase.1 Y
          (loopColour loopSphereOrientation (fun v ↦ (κ v).out) fun e ↦ (l e).out)
          (fun e ↦ (l e).out) ∘ₗ
        discLoopsTensor k loopSphere loopSphereOrientation loopSphereBase.1 Y
          (fun v ↦ (κ v).out) (fun e ↦ (l e).out) =
      (c 0 (κ 0) * c 1 (κ 0) * scalarDim k (κ 0).out / scalarDim k (l 0).out) • LinearMap.id := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hex : ∀ f, ∃ bf : Option (HalfBraiding (𝟙_ C)), Y f = unitDisc bf ∧
      ∀ i : SimpleClass C, IsCrossScalar k bf ((i.out)ᘁ) (c f i) := fun f ↦ by
    rcases hY f with ⟨h, hc⟩ | ⟨β, h, hc⟩
    · exact ⟨none, h, hc⟩
    · exact ⟨some β, h, hc⟩
  choose b hb hc using hex
  obtain rfl : Y = fun f ↦ unitDisc (b f) := funext hb
  let a : SimpleClass C → k := fun i ↦ if i = κ 0 then 1 else 0
  have ha : ∀ κ' : Fin 1 → SimpleClass C, κ' ≠ κ → a (κ' 0) = 0 := fun κ' h ↦
    if_neg fun h0 ↦ h (funext fun v ↦ by rwa [Subsingleton.elim v 0])
  have ha1 : a (κ 0) = 1 := if_pos rfl
  obtain ⟨T, hT, hTl⟩ := exists_labelledCylinder_eq k loopSphere loopSphereOrientation
    loopSphereBase (fun f ↦ unitDisc (b f)) κ (fun κ' ↦ a (κ' 0)) ha
  refine LinearMap.ext fun y ↦ ?_
  have h := apply_discLabelIncl_loopSphere_unitDisc k b c hc (fun i ↦ scalarDim k i.out)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun i ↦ one_mul _) (fun i ↦ scalarDim_ne_zero_of_simple k ‹_› i.out)
    a (fun _ _ κ' ↦ a (κ' 0)) (fun l l' κ' ↦ by rw [mul_one, mul_one]) T hT l y
  have h' := (hTl l y).symm.trans (congrArg (DirectSum.component k (Fin 1 → SimpleClass C) _ l) h)
  have hsum : ∑ᶠ i, a i * (c 0 i * c 1 i) * scalarDim k i.out =
      c 0 (κ 0) * c 1 (κ 0) * scalarDim k (κ 0).out := by
    rw [finsum_eq_single _ (κ 0) fun i hi ↦ by rw [show a i = 0 from if_neg hi, zero_mul, zero_mul],
      ha1, one_mul]
  rw [ha1, one_smul, hsum, mul_one_div] at h'
  exact h'.trans ((map_smul _ _ _).trans (congrArg _ (component_discLabelIncl k _ _ _ _ l y)))

end FurtherNotions.TuraevViro
