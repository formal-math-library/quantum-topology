/-
The signs of tetrahedra and the official signs of ordered simplices.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Faces
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Orientation
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderSign

/-!
# The signs of ordered tetrahedra

The proofs orient the tetrahedra of a simplicial complex by a relation `P` between four points,
which holds for the positive orders of the vertices of a tetrahedron.  The sign of a tetrahedron
says whether the increasing order of its vertices is positive.  Officially an orientation is a
function with values `1` and `-1` on the ordered tetrahedra, and the sign is the first one of
`Geometry.SimplicialComplex.Orientation.orderSigns`.  Both notions agree.

## Main results

* `Published2.Links.BaseWeight.isTetrahedralOrientation_iff`: the relations come from orientations.
* `Published2.Links.BaseWeight.orderSigns_eq_baseWeight`: the signs agree.
-/

open Geometry
open Canon (topFaces mem_topFaces)
open Canon.TriangleSurface (IsTetrahedralOrientation)
open TorusTheorem (baseWeight pointOrder)
open scoped Classical

noncomputable section

namespace Published2.Links.BaseWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {P : E → E → E → E → Prop}

/-- The relation `P` holds for those orders of the vertices of a tetrahedron of `K` that are
positive for the orientation `ω`. -/
def IsSignOf (P : E → E → E → E → Prop) (ω : K.Orientation 3) : Prop :=
  ∀ v : Fin 4 → E, K.IsOrderedFace v → (P (v 0) (v 1) (v 2) (v 3) ↔ ω.toFun v = 1)

/-- **Orientations of tetrahedra.**  For every finite simplicial complex `K`: a relation between
four points orients the tetrahedra of `K` in the sense of the proofs exactly when it holds for the
positive orders of an official orientation of `K` in dimension three. -/
theorem isTetrahedralOrientation_iff (hK : K.faces.Finite) :
    IsTetrahedralOrientation (topFaces hK 3) P ↔ ∃ ω : K.Orientation 3, IsSignOf P ω := by
  have hQ : ∀ q ∈ topFaces hK 3, q.card = 4 := fun q hq => ((mem_topFaces hK).1 hq).2
  have hmem : ∀ v : Fin 4 → E, Function.Injective v →
      (Finset.univ.image v ∈ topFaces hK 3 ↔ K.IsOrderedFace v) := fun v hv => by
    rw [mem_topFaces, Finset.card_image_of_injective _ hv, Finset.card_fin]
    exact ⟨fun h => ⟨hv, h.1⟩, fun h => ⟨h.2, rfl⟩⟩
  have hface : ∀ v : Fin 4 → E, Function.Injective v →
      (Finset.univ.image v ∈ (TriangleSurface.complex (topFaces hK 3)).faces ↔
        K.IsOrderedFace v) := fun v hv =>
    (TriangleSurface.mem_complex_iff_mem hQ four_ne_zero
      ((Finset.card_image_of_injective _ hv).trans (Finset.card_fin 4))).trans (hmem v hv)
  have himg : ∀ (v : Fin 4 → E) (π : Equiv.Perm (Fin 4)), K.IsOrderedFace v →
      K.IsOrderedFace (v ∘ π) := fun v π hv =>
    ⟨hv.1.comp π.injective, by rw [← Finset.image_image, Finset.image_univ_equiv]; exact hv.2⟩
  rw [TriangleSurface.isTetrahedralOrientation_iff hQ]
  constructor
  · rintro ⟨-, hperm, hopp, -, -⟩
    have hS : ∀ v, K.IsOrderedFace v → (v ∈ {v : Fin 4 → E | Finset.univ.image v ∈ topFaces hK 3 ∧
        P (v 0) (v 1) (v 2) (v 3)} ↔ P (v 0) (v 1) (v 2) (v 3)) := fun v hv =>
      and_iff_right ((hmem v hv.1).2 hv)
    refine ⟨⟨fun v => if K.IsOrderedFace v then if P (v 0) (v 1) (v 2) (v 3) then 1 else -1 else 0,
      fun v hv => if_neg hv, fun v hv => ?_, fun v π => ?_, fun a b g hab hg ha hb => ?_⟩,
      fun v hv => ?_⟩
    · rw [if_pos hv]
      exact (em _).imp (fun h => if_pos h) fun h => if_neg h
    · by_cases hv : K.IsOrderedFace v
      · have h := hperm v hv.1 ((hface v hv.1).2 hv) π
        rw [hS v hv, hS _ (himg v π hv)] at h
        rw [if_pos hv, if_pos (himg v π hv), if_congr h rfl rfl]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;> 
          by_cases hP : P (v 0) (v 1) (v 2) (v 3) <;> simp [hπ, hP]
      · rw [if_neg hv, if_neg fun h => hv ?_, mul_zero]
        have := himg _ π⁻¹ h
        rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel] at this
    · have h := hopp _ _ ha.1 ((hface _ ha.1).2 ha) hb.1 ((hface _ hb.1).2 hb) hab fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        rfl
      rw [hS _ ha, hS _ hb] at h
      simp only [if_pos ha, if_pos hb, h]
      split_ifs <;> rfl
    · simp only [if_pos hv]
      split_ifs with h <;> simp [h]
  · rintro ⟨ω, hω⟩
    have hinj : ∀ v : Fin 4 → E, Finset.univ.image v ∈ topFaces hK 3 → Function.Injective v :=
      fun v hv => by
        have h := Finset.card_image_iff.1 ((hQ _ hv).trans (Finset.card_fin 4).symm)
        rwa [Finset.coe_univ, Set.injOn_univ] at h
    have hS : ∀ v, K.IsOrderedFace v → (v ∈ {v : Fin 4 → E | Finset.univ.image v ∈ topFaces hK 3 ∧
        P (v 0) (v 1) (v 2) (v 3)} ↔ ω.toFun v = 1) := fun v hv =>
      (and_iff_right ((hmem v hv.1).2 hv)).trans (hω v hv)
    refine ⟨fun v hv => ?_, fun v hv hv' π => ?_, fun v w hv hv' hw hw' h0 hi => ?_, ?_, ?_⟩
    · have h := hinj v hv.1
      exact ⟨h, (hface v h).2 ((hmem v h).1 hv.1)⟩
    · have h := (hface v hv).1 hv'
      rw [hS v h, hS _ (himg v π h), ω.toFun_comp_perm]
      rcases ω.toFun_eq_one_or v h with e | e <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;> simp [e, hπ]
    · have h := (hface v hv).1 hv'
      have h' := (hface w hw).1 hw'
      have hvw : Fin.tail w = Fin.tail v := funext fun i => (hi _ (Fin.succ_ne_zero i)).symm
      have hg : Finset.univ.image (Fin.tail v) ∈ K.faces :=
        K.down_closed h.2 (Finset.image_subset_iff.2 fun i _ =>
          Finset.mem_image_of_mem v (Finset.mem_univ i.succ)) (Finset.univ_nonempty.image _)
      have hop := ω.opposite (v 0) (w 0) (Fin.tail v) h0 hg
      rw [← hvw, Fin.cons_self_tail, hvw, Fin.cons_self_tail] at hop
      rw [hS v h, hS w h', hop h h']
      rcases ω.toFun_eq_one_or w h' with e | e <;> simp [e]
    · exact hK.subset fun s ⟨hs, t, ht, hst⟩ => K.down_closed ((mem_topFaces hK).1 ht).1 hst hs
    · exact fun s ⟨_, t, ht, hst⟩ => (Finset.card_le_card hst).trans (hQ t ht).le

/-- **Signs of tetrahedra.**  For every orientation `ω` of a simplicial complex `K` in dimension
three and every relation `P` that holds for its positive orders: the official sign `ε_o(μ)` of a
tetrahedron `μ` of `K`, with the vertices in their order as points, is the sign of the proofs. -/
theorem orderSigns_eq_baseWeight {ω : K.Orientation 3} (hP : IsSignOf P ω)
    [LinearOrder K.vertices] (ho : ∀ x y : K.vertices, x ≤ y → (pointOrder E).le x y)
    (μ : K.Simplices 3) :
    (ω.orderSigns.1 μ : ℚ) = baseWeight P (μ.1.map (.subtype _)) := by
  let v : Fin 4 → E := fun i => μ.1.orderEmbOfFin μ.2.2 i
  have hle : ∀ i j, i < j → (pointOrder E).le (v i) (v j) ∧ v i ≠ v j := fun i j hij =>
    ⟨ho _ _ ((μ.1.orderEmbOfFin μ.2.2).monotone hij.le), fun h =>
      hij.ne ((μ.1.orderEmbOfFin μ.2.2).injective (Subtype.ext h))⟩
  have hmem : ∀ i, v i ∈ μ.1.map (.subtype _) := fun i =>
    Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ i)
  have hs : (μ.1.map (.subtype _)).card = 4 := (Finset.card_map _).trans μ.2.2
  let _ := pointOrder E
  have hv : StrictMono v := fun i j hij => (hle i j hij).1.lt_of_ne (hle i j hij).2
  have he : v = (μ.1.map (.subtype _)).orderEmbOfFin hs := Finset.orderEmbOfFin_unique hs hmem hv
  have hface : K.IsOrderedFace v := by
    refine ⟨hv.injective, ?_⟩
    rw [he]
    exact (Finset.image_orderEmbOfFin_univ _ hs).symm ▸ μ.2.1
  have h := hP v hface
  change (ω.toFun v : ℚ) = _
  rw [baseWeight, dif_pos hs, ← he, if_congr h rfl rfl]
  rcases ω.toFun_eq_one_or v hface with e | e <;> simp [e]

end Published2.Links.BaseWeight
