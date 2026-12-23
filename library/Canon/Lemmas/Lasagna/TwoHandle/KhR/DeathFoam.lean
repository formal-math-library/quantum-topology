/-
A foam for the death of a circle, with the map of the cap of the diamond.
-/
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamMapPoints

/-!
# The death foam of a diamond

The polygon step that takes the diamond away has a flat membrane, so its levels are no circles.
Moving its inner vertices by the bijection that flattens the birth foam, read with the height
turned over, makes it the birth foam turned over, whose levels are scaled diamonds, and keeps the
map of the cap.

## Main definitions

* `FoamCat.deathPush`: the bijection that moves the vertices.
* `FoamCat.deathBetween`: the foam from a web along the diamond to the empty web.

## Main results

* `FoamCat.foamSupport_deathBetween`: its points.
* `FoamCat.foamMap_deathBetween`: it has the map of the cap.
* `FoamCat.exists_flatMap_death_cap`: its flat map, with the cap's map.
* `FoamCat.exists_flatMap_death`: that map is surjective on homology.
-/

open GlFoam GlFoam.Triangulation Set
open FoamCat.RoundCircle (taxi coneLevel)

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Turning the height over, as an affine map. -/
def turnOverMap : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ((ℝ × ℝ) × ℝ) where
  toFun := mirrorHeight
  linear := (LinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (-LinearMap.snd ℝ (ℝ × ℝ) ℝ)
  map_vadd' p v := Prod.ext rfl (by simp [mirrorHeight]; ring)

theorem turnOverMap_injective : Function.Injective turnOverMap :=
  Function.LeftInverse.injective mirrorHeight_mirrorHeight

/-- The flattening of the birth foam taken back, read with the height turned over. -/
def deathPush : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ :=
  (Function.Involutive.toPerm mirrorHeight mirrorHeight_mirrorHeight).trans
    (flatten.symm.trans (Function.Involutive.toPerm mirrorHeight mirrorHeight_mirrorHeight))

/-- It fixes the planes and all beyond. -/
theorem deathPush_of_outside (v : (ℝ × ℝ) × ℝ) (hv : v.2 ≤ 0 ∨ 1 ≤ v.2) : deathPush v = v := by
  have h : flatten.symm (mirrorHeight v) = mirrorHeight v :=
    flatten.symm_apply_eq.2 (flatten_of_outside _ (hv.symm.imp
      (fun h => show 1 - v.2 ≤ 0 by linarith) fun h => show 1 ≤ 1 - v.2 by linarith)).symm
  show mirrorHeight (flatten.symm (mirrorHeight v)) = v
  rw [h, mirrorHeight_mirrorHeight]

theorem deathPush_eq {v w : (ℝ × ℝ) × ℝ} (h : flatten w = mirrorHeight v) :
    deathPush v = mirrorHeight w :=
  congrArg mirrorHeight (flatten.symm_apply_eq.2 h.symm)

/-- The fan over a segment taken the other way has the triangles turned. -/
theorem collarFan_swap (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) (k : Fin 3) :
    collarFan b a z z' j k = collarFan a b z z' (![0, 3, 2, 1] j) (Equiv.swap 0 1 k) := by
  fin_cases j <;> fin_cases k <;> simp [collarFan, Equiv.swap_apply_def, add_comm]

theorem mirrorHeight_collarFan (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) (k : Fin 3) :
    mirrorHeight (collarFan a b z z' j k) = collarFan a b (1 - z) (1 - z') j k := by
  fin_cases j <;> fin_cases k <;> simp [collarFan, mirrorHeight] <;> ring

/-- The wall under a side goes to the lower collar, which is a wall of the birth turned over. -/
theorem deathPush_wall (s j : Fin 4) (k : Fin 3) :
    deathPush (collarFan (diamondCorner (s + 1)) (diamondCorner s) 0 (1 / 2) j k) =
        collarFan (diamondCorner (s + 1)) (diamondCorner s) 0 (1 / 4) j k ∧
      deathPush (collarFan (diamondCorner (s + 1)) (diamondCorner s) 0 (1 / 2) j k) =
        mirrorHeight (birthVertex
          ⟨4 * s + (![0, 3, 2, 1] j : Fin 4), by omega⟩ (Equiv.swap 0 1 k)) := by
  have h : deathPush (collarFan (diamondCorner (s + 1)) (diamondCorner s) 0 (1 / 2) j k) =
      mirrorHeight (collarFan (diamondCorner s) (diamondCorner (s + 1)) 1 (1 - 1 / 4)
        (![0, 3, 2, 1] j) (Equiv.swap 0 1 k)) := deathPush_eq (by
    rw [flatten_wall, mirrorHeight_collarFan, ← collarFan_swap, show (1 : ℝ) - 0 = 1 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num])
  refine ⟨h.trans ?_, h.trans (by rw [birthVertex_wall])⟩
  rw [mirrorHeight_collarFan, ← collarFan_swap, sub_self, sub_sub_cancel]

/-- The membrane goes to the cone of the birth turned over. -/
theorem deathPush_membrane (i : Fin 4) (k : Fin 3) :
    deathPush (![(diamondCorner (i + 1), 1 / 2), (diamondCorner i, 1 / 2),
        ((0 : ℝ × ℝ), 1 / 2)] k) =
      mirrorHeight (birthVertex ⟨16 + i, by omega⟩ (Equiv.swap 0 1 k)) := by
  refine deathPush_eq ?_
  rw [flatten_cone]
  fin_cases k <;> simp [mirrorHeight, Equiv.swap_apply_def] <;> norm_num

namespace IsDiamondWeb

variable {Γ : PlaneWeb} (hΓ : IsDiamondWeb Γ)

/-- The cap's step with its inner vertices moved, without decorations. -/
def deathFoam : Foam ((ℝ × ℝ) × ℝ) :=
  (hΓ.isPolygonStep (Γ₀ := PlaneWeb.empty) Fin.isEmpty).symm.foam.mapPoints deathPush.injective

/-- Each triangle is one of the birth, turned over. -/
theorem exists_birth_triangle (t : Fin hΓ.deathFoam.numTriangles) :
    ∃ t' : Fin 20, ∀ k, hΓ.deathFoam.vertex t k =
      mirrorHeight (birthVertex t' (Equiv.swap 0 1 k)) := by
  obtain ⟨σ, hσ⟩ := hΓ.exists_sideEquiv
  rcases polygonTriangle_cases (n := 4) Γ PlaneWeb.empty t with
    ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨_, fun k => (congrArg deathPush ?_).trans (deathPush_wall (σ e) j k).2⟩
    show polygonVertex Γ PlaneWeb.empty (diamondCorner ∘ Fin.rev) 0 _ k = _
    rw [polygonVertex_lower, (hσ e).1, (hσ e).2]
  · exact e.elim0
  · refine ⟨_, fun k => (congrArg deathPush ?_).trans (deathPush_membrane (j + 1).rev k)⟩
    show polygonVertex Γ PlaneWeb.empty (diamondCorner ∘ Fin.rev) 0 _ k = _
    rw [polygonVertex_membrane, rev_add_one_add_one]
    rfl

/-- The number of the triangle of the birth. -/
def birthIndex (t : Fin hΓ.deathFoam.numTriangles) : Fin 20 :=
  (hΓ.exists_birth_triangle t).choose

theorem deathFoam_vertex (t : Fin hΓ.deathFoam.numTriangles) (k : Fin 3) :
    hΓ.deathFoam.vertex t k =
      mirrorHeight (birthVertex (hΓ.birthIndex t) (Equiv.swap 0 1 k)) :=
  (hΓ.exists_birth_triangle t).choose_spec k

theorem range_deathFoam (t : Fin hΓ.deathFoam.numTriangles) :
    range (hΓ.deathFoam.vertex t) = turnOverMap '' range (birthVertex (hΓ.birthIndex t)) := by
  rw [show hΓ.deathFoam.vertex t =
    turnOverMap ∘ birthVertex (hΓ.birthIndex t) ∘ Equiv.swap (0 : Fin 3) 1 from
      funext fun k => hΓ.deathFoam_vertex t k, range_comp,
    (Equiv.swap (0 : Fin 3) 1).surjective.range_comp]

theorem birthIndex_injective : Function.Injective hΓ.birthIndex := fun t t' h =>
  hΓ.deathFoam.triangle_injective (congrArg (Finset.univ.image ·) (funext fun k => by
    rw [hΓ.deathFoam_vertex, hΓ.deathFoam_vertex, h]))

theorem birthIndex_surjective : Function.Surjective hΓ.birthIndex := by
  obtain ⟨σ, -⟩ := hΓ.exists_sideEquiv
  have h : Fintype.card (Fin hΓ.deathFoam.numTriangles) = Fintype.card (Fin 20) := by
    have h4 : Γ.numEdges = 4 := by simpa using Fintype.card_congr σ
    rw [Fintype.card_fin, Fintype.card_fin]
    show polygonSize Γ PlaneWeb.empty 4 = 20
    simp [polygonSize, h4, PlaneWeb.empty]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨hΓ.birthIndex_injective, h⟩).2

/-- No side is a binding, as in the birth. -/
theorem not_isBinding_death (s : Fin hΓ.deathFoam.numTriangles × Fin 3) :
    ¬ IsBinding hΓ.deathFoam.vertex s := by
  intro hs
  have hsw : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 k = -k + 1 ∧
      Equiv.swap (0 : Fin 3) 1 (k + 1) = -k := by decide
  let π : Fin hΓ.deathFoam.numTriangles × Fin 3 → Fin 20 × Fin 3 :=
    fun x => (hΓ.birthIndex x.1, -x.2)
  have hedge : ∀ x, edge hΓ.deathFoam.vertex x = (edge birthVertex (π x)).map mirrorHeight :=
    fun x => by
      rw [edge, edge, Sym2.map_mk]
      simp only [tail, head, π, hΓ.deathFoam_vertex, (hsw x.2).1, (hsw x.2).2]
      exact Sym2.eq_swap
  have hle : (sidesAlong hΓ.deathFoam.vertex s).card ≤ (sidesAlong birthVertex (π s)).card := by
    refine Finset.card_le_card_of_injOn π (fun x hx => ?_) fun x _ y _ h => ?_
    · simp only [Finset.mem_coe, sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and,
        hedge] at hx ⊢
      exact Sym2.map.injective
        (Function.LeftInverse.injective mirrorHeight_mirrorHeight) hx
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (hΓ.birthIndex_injective h1) (neg_inj.1 h2)
  exact not_isBinding_birth (π s)
    (le_antisymm (birthFoam.sides_le (π s)) (le_of_eq_of_le hs.symm hle))

/-- The cap's step moved, as a foam from the diamond to the empty web. -/
def deathBetween : FoamBetween Γ PlaneWeb.empty where
  toFoam := hΓ.deathFoam
  decoration _ := 1
  embedded := by
    refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_,
      fun s hs => absurd hs.1 (hΓ.not_isBinding_death s)⟩
    · rw [Function.id_comp, show hΓ.deathFoam.vertex t =
        (turnOverMap ∘ birthVertex (hΓ.birthIndex t)) ∘ (Equiv.swap (0 : Fin 3) 1).toEmbedding from
          funext fun k => hΓ.deathFoam_vertex t k]
      exact ((affineIndependent_birth _).map' _ turnOverMap_injective).comp_embedding _
    · simp only [Function.id_comp, image_id, hΓ.range_deathFoam]
      rw [← image_inter turnOverMap_injective, ← AffineMap.image_convexHull,
        ← AffineMap.image_convexHull, ← AffineMap.image_convexHull,
        ← image_inter turnOverMap_injective]
      refine image_mono ?_
      rcases birth_separated (hΓ.birthIndex t) (hΓ.birthIndex t') with h | ⟨c, -, h | h⟩
      · rw [h, inter_self, inter_self]
      · exact inter_subset_of_separatesBy h
      · rw [inter_comm, inter_comm (range _)]
        exact inter_subset_of_separatesBy h
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    rw [hΓ.deathFoam_vertex]
    have h := convexHull_birthVertex_subset (hΓ.birthIndex t)
      (subset_convexHull ℝ _ ⟨Equiv.swap 0 1 k, rfl⟩)
    exact ⟨show 0 ≤ 1 - _ by linarith [h.2.1], show 1 - _ ≤ 1 by linarith [h.1]⟩
  lower_collar := by
    obtain ⟨σ, hσ⟩ := hΓ.exists_sideEquiv
    refine ⟨1 / 4, by norm_num, polygonLower Γ PlaneWeb.empty 4, fun e j =>
      ⟨polygonLabel_lower e j, 0, fun k => ?_⟩, fun t k h => ?_⟩
    · rw [add_zero]
      show deathPush (polygonVertex Γ PlaneWeb.empty (diamondCorner ∘ Fin.rev) 0 _ k) = _
      rw [polygonVertex_lower, (hσ e).1, (hσ e).2, (deathPush_wall (σ e) j k).1]
    · rcases polygonTriangle_cases (n := 4) Γ PlaneWeb.empty t with
        ⟨x, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨x, rfl⟩
      · exact e.elim0
      · exfalso
        change (deathPush (polygonVertex Γ PlaneWeb.empty (diamondCorner ∘ Fin.rev) 0 _ k)).2 = 0
          at h
        rw [deathPush.injective (deathPush_of_outside _ (Or.inl h.le)), polygonVertex_membrane]
          at h
        fin_cases k <;> simp at h
  upper_collar := by
    refine ⟨1 / 4, by norm_num, fun x => x.1.elim0, fun e => e.elim0, fun t k h => ?_⟩
    exfalso
    rw [hΓ.deathFoam_vertex] at h
    have := (convexHull_birthVertex_subset (hΓ.birthIndex t)
      (subset_convexHull ℝ _ ⟨Equiv.swap 0 1 k, rfl⟩)).1
    change 1 - _ = (1 : ℝ) at h
    linarith
  boundary_mem_planes s hs := by
    have hU := (FoamBetween.polygonStep
      (hΓ.isPolygonStep (Γ₀ := PlaneWeb.empty) Fin.isEmpty).symm 1).boundary_mem_planes s
      ((congrArg Finset.card (sidesAlong_comp deathPush.injective s).symm).trans hs)
    have hfix : ∀ v : (ℝ × ℝ) × ℝ, v.2 = 0 ∨ v.2 = 1 → deathPush v = v := fun v hv =>
      deathPush_of_outside v (hv.imp le_of_eq fun h => h.ge)
    rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(congrArg Prod.snd (hfix _ (Or.inl h1))).trans h1,
        (congrArg Prod.snd (hfix _ (Or.inl h2))).trans h2⟩
    · exact Or.inr ⟨(congrArg Prod.snd (hfix _ (Or.inr h1))).trans h1,
        (congrArg Prod.snd (hfix _ (Or.inr h2))).trans h2⟩

/-- **The points of the death foam.** -/
theorem foamSupport_deathBetween : foamSupport hΓ.deathBetween =
    {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)} := by
  have h : foamSupport hΓ.deathBetween = turnOverMap '' foamSupport (birthBetween hΓ) := by
    show (⋃ t, convexHull ℝ (range (hΓ.deathFoam.vertex t))) =
      turnOverMap '' ⋃ t : Fin 20, convexHull ℝ (range (birthVertex t))
    simp only [hΓ.range_deathFoam, ← AffineMap.image_convexHull, image_iUnion]
    exact hΓ.birthIndex_surjective.iUnion_comp
      fun t => turnOverMap '' convexHull ℝ (range (birthVertex t))
  rw [h, foamSupport_birthBetween hΓ]
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨show 0 ≤ 1 - q.2 by linarith, show 1 - q.2 ≤ 1 / 2 by linarith,
      show taxi q.1 = coneLevel (1 - (1 - q.2)) by rw [sub_sub_cancel, h3]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mirrorHeight p, ⟨show 1 / 2 ≤ 1 - p.2 by linarith, show 1 - p.2 ≤ 1 by linarith, h3⟩,
      mirrorHeight_mirrorHeight p⟩

/-- **The death foam of the diamond has the map of the cap.** -/
theorem foamMap_deathBetween (N : ℕ) :
    StateSpace.foamMap N ℤ hΓ.deathBetween = StateSpace.foamMap N ℤ (FoamBetween.polygonStep
      (hΓ.isPolygonStep (Γ₀ := PlaneWeb.empty) Fin.isEmpty).symm 1) := by
  set h := (hΓ.isPolygonStep (Γ₀ := PlaneWeb.empty) Fin.isEmpty).symm
  refine (foamMap_eq_of_relabelling deathPush deathPush_of_outside
    (W := FoamBetween.polygonStep h 1) (W' := hΓ.deathBetween)
    (h.foam.mapPointsRelabelling deathPush.injective) (fun _ _ => rfl) fun c => ?_).symm
  refine Eq.trans (Finset.prod_eq_one fun _ _ => map_one _)
    (Eq.symm ((h.numerator_polygonStep 1 c).trans ?_))
  rw [OneMemClass.coe_one, map_one]

theorem deathBetween_thickness (t : Fin hΓ.deathBetween.numTriangles) :
    hΓ.deathBetween.thickness (hΓ.deathBetween.toFoam.facet t) = 1 := by
  show polygonLabel Γ PlaneWeb.empty 4 1 t = 1
  rcases polygonTriangle_cases (n := 4) Γ PlaneWeb.empty t with
    ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonLabel_lower]; exact (hΓ.1 e).1
  · exact e.elim0
  · exact polygonLabel_membrane j

end IsDiamondWeb

/-- **The map of a death.**  In a disc of radius at least two round the centre the death foam is
a flat piece from the diamond to the empty diagram, with its points, and gives a chain map with
the components of the cap. -/
theorem exists_flatMap_death_cap (N : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    ∃ (T : LocalTerm N)
      (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) Witness.emptyDiagram
        (1 - (N : ℤ))),
      IsFlatMap (roundDisc 0 R) T F ∧
      T.support = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)} ∧
      ∀ s r, F.component s r = StateSpace.foamMap N ℤ (FoamBetween.polygonStep
        ((isDiamondWeb_resolution s).isPolygonStep (diamond_resolution_facts r s).1).symm
        (dotPower 0)) := by
  classical
  obtain ⟨F, hF⟩ := (exists_cup_cap_chainMaps N 0).2
  revert F
  rw [show 2 * ((0 : ℕ) : ℤ) - ((N : ℤ) - 1) = 1 - (N : ℤ) by simp]
  intro F hF
  let E := Witness.emptyDiagram
  let D := DrawnCurves.diamond true 1 one_pos
  let r₀ : E.State := fun c => c.elim0
  let s₀ : D.State := fun c => c.elim0
  have hΓ := isDiamondWeb_resolution s₀
  have hE : E.resolution r₀ = PlaneWeb.empty := Crossingless.emptyDiagram_resolution r₀
  obtain ⟨W, hW, hth, hone, hmap⟩ :
      ∃ W : FoamBetween (D.resolution s₀) (E.resolution r₀),
        foamSupport W = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)} ∧
        (∀ t, W.thickness (W.toFoam.facet t) = 1) ∧ IsUndecorated W ∧
        ∀ h0 : IsEmpty (Fin (E.resolution r₀).numEdges), StateSpace.foamMap N ℤ W =
          StateSpace.foamMap N ℤ
            (FoamBetween.polygonStep (hΓ.isPolygonStep h0).symm (dotPower 0)) := by
    rw [hE]
    exact ⟨hΓ.deathBetween, hΓ.foamSupport_deathBetween, hΓ.deathBetween_thickness, fun _ => rfl,
      fun _ => by rw [show dotPower 0 = 1 from Subtype.ext (pow_zero _),
        hΓ.foamMap_deathBetween N]⟩
  have hmem : ∀ t i, (W.vertex t i).1 ∈ interior (roundDisc 0 R) := fun t i => by
    have h : W.vertex t i ∈ foamSupport W :=
      mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    rw [hW] at h
    refine lt_mem_interior ?_
    have h1 := (RoundCircle.eucl_le_taxi (W.vertex t i).1).trans
      (h.2.2.le.trans (min_le_left _ _))
    have h2 := RoundCircle.eucl_sq (W.vertex t i).1
    have h3 : 0 ≤ RoundCircle.eucl (W.vertex t i).1 := Real.sqrt_nonneg _
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    nlinarith
  have hdiam : ∀ e, InDisc D (roundDisc 0 R) e := fun e => by
    constructor <;>
      · show _ ^ 2 + _ ^ 2 ≤ R ^ 2
        fin_cases e <;> simp [D, DrawnCurves.corner] <;> nlinarith [le_abs_self R]
  have hagree : AgreeOutside D E (roundDisc 0 R) 0 :=
    ⟨strictConvex_roundDisc 0 R, isCompact_roundDisc 0 R,
      ⟨0, lt_mem_interior (by simp only [sub_zero, Prod.fst_zero, Prod.snd_zero]; nlinarith)⟩,
      fun _ => rfl, fun e => e.elim0,
      ⟨Nat.zero_le _, fun e => .inl (hdiam e), fun c => c.elim0, fun c => c.elim0⟩,
      ⟨Nat.zero_le _, fun e => e.elim0, fun c => c.elim0, fun c => c.elim0⟩,
      Set.ext fun x => ⟨fun ⟨e, he, _⟩ => absurd (hdiam e) he, fun ⟨e, _⟩ => e.elim0⟩,
      fun c => c.elim0⟩
  have hcorner : ∀ j, diamondCorner j ∈ roundDisc 0 R := fun j => by
    refine interior_subset (lt_mem_interior ?_)
    fin_cases j <;> simp [diamondCorner] <;> nlinarith [le_abs_self R]
  have hwalls : IsWallsOutside (roundDisc 0 R) W :=
    ⟨fun t ⟨i, hi⟩ => absurd (interior_subset (hmem t i)) hi, fun ⟨y, _⟩ ⟨⟨hy, hyR⟩, _⟩ => by
      obtain ⟨e, he⟩ := mem_iUnion.1 hy
      obtain ⟨-, j, hj, hj'⟩ := hΓ.1 e
      rw [hj, hj'] at he
      exact absurd ((strictConvex_roundDisc 0 R).convex.segment_subset
        (hcorner j) (hcorner (j + 1)) he) hyR⟩
  refine ⟨(1, localPieces (roundDisc 0 R) W, []), F,
    ⟨0, hagree, rfl, rfl, rfl, rfl, ?_, fun s r => ?_⟩, ?_, hF⟩
  · rintro p ⟨t, r, -, -, hp⟩
    rw [hp]
    exact hth t
  · obtain rfl : r = r₀ := funext fun c => c.elim0
    obtain rfl : s = s₀ := funext fun c => c.elim0
    refine ⟨fun h => absurd (fun c => c.elim0) h, fun _ => ⟨W,
      isRealizedBy_of_localPieces _ rfl rfl hwalls hone, ?_⟩⟩
    rw [hF, hmap (diamond_resolution_facts r₀ s₀).1]
  · rw [← hW]
    refine Subset.antisymm (iUnion₂_subset ?_) (iUnion_subset fun t => ?_)
    · rintro p ⟨t, r, -, h1, -⟩
      refine (convexHull_mono ?_).trans (subset_iUnion
        (fun t => convexHull ℝ (range (W.vertex t))) t)
      rw [h1]
      rintro _ ⟨i, rfl⟩
      exact ⟨i + r, rfl⟩
    · intro x hx
      exact mem_iUnion₂.2 ⟨(fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)),
        ⟨t, 0, fun i => interior_subset (hmem t i), rfl, rfl⟩, by simpa using hx⟩

/-- In a disc of radius at least two round the centre the death foam is a flat piece from the
diamond to the empty diagram, and its map is surjective on homology. -/
theorem exists_flatMap_death {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 2 ≤ R) :
    ∃ (T : LocalTerm N)
      (F : GradedChainMap N (DrawnCurves.diamond true 1 one_pos) Witness.emptyDiagram
        (1 - (N : ℤ))),
      IsFlatMap (roundDisc 0 R) T F ∧
      T.support = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)} ∧
      ∀ (k : Type) [CommRing k], Function.Surjective (F.homologyMap k) := by
  obtain ⟨T, F, hT, hsupp, hF⟩ := exists_flatMap_death_cap N hR
  obtain ⟨G, hG⟩ := (exists_cup_cap_chainMaps N (N - 1)).1
  revert G
  rw [show 2 * ((N - 1 : ℕ) : ℤ) - ((N : ℤ) - 1) = (N : ℤ) - 1 by
    rw [Nat.cast_sub hN]; push_cast; ring]
  intro G hG
  refine ⟨T, F, hT, hsupp, fun k _ x => ?_⟩
  have h := homologyMap_comp_eq_neg_id k G F (sub_add_sub_cancel' _ _ _ |>.trans (sub_self _))
    (Crossingless.toFun_comp_eq_neg_id rfl rfl G F fun r s => by
      rw [hG, hF]
      exact (isDiamondWeb_resolution s).capMap_comp_cupMap (diamond_resolution_facts r s).1
        (by omega) (Witness.emptyDiagram.hasIntegralSplitting_resolution N r)
        ((DrawnCurves.diamond true 1 one_pos).hasIntegralSplitting_resolution N s))
  exact ⟨G.homologyMap k (-x), (LinearMap.congr_fun h (-x)).trans (neg_neg x)⟩

end FoamCat

end
