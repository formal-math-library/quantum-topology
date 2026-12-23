/-
Membranes between webs that are moved in the plane.
-/
import Canon.Lemmas.FloerLinks.Moved.Foam
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Drawing
import Canon.Lemmas.FoamCategories.Sl2.Webs.Translate
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepColouring
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.TranslatedLink

/-!
# Moved membranes

An affine map of the plane that keeps the orientation takes the foam of a polygon step to that of
the moved step.  So a membrane between two webs on the brick grid is moved to a membrane if the webs
are moved by a vector of bricks.

* `FloerLinks.OrientedAffine.isRenamed_polygonStep`: **moved steps.**
* `FoamCat.Sl2.brickShift`, `FoamCat.Sl2.isRenaming_moveHeight`: moved webs.
* `FoamCat.Sl2.IsMembrane.exists_moved`: **moved membranes.**
-/

open GlFoam GlFoam.Brick GlFoam.Triangulation FloerLinks FurtherProofs.LasagnaAlgebra
open Finsupp (single)

noncomputable section

namespace GlFoam

/-- The bijection of the segments of a renaming. -/
theorem PlaneWeb.IsRenaming.exists_equiv {π : ℝ × ℝ ≃ ℝ × ℝ} {Γ Δ : PlaneWeb}
    (h : PlaneWeb.IsRenaming π Γ Δ) : ∃ σ : Fin Γ.numEdges ≃ Fin Δ.numEdges,
      ∀ e, Δ.tail (σ e) = π (Γ.tail e) ∧ Δ.head (σ e) = π (Γ.head e) ∧
        Δ.thickness (σ e) = Γ.thickness e := by
  choose f hf using h.exists_image
  refine ⟨Equiv.ofBijective f ⟨fun e e' he => Γ.eq_of_ends ?_, fun e' => ?_⟩, hf⟩
  · rw [π.injective ((hf e).1.symm.trans ((congrArg Δ.tail he).trans (hf e').1)),
      π.injective ((hf e).2.1.symm.trans ((congrArg Δ.head he).trans (hf e').2.1))]
  · obtain ⟨e, ht, hh, -⟩ := h.exists_preimage e'
    exact ⟨e, Δ.eq_of_ends (by rw [(hf e).1, (hf e).2.1, ht, hh])⟩

end GlFoam

namespace FloerLinks.OrientedAffine

variable (A : OrientedAffine)

/-- Triangles that are moved by an affine map keep their cyclic orders. -/
theorem rightHandNext_eq {T T' : ℕ} {V : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    {V' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ} {l : Fin T → ℕ} (tri : Fin T ≃ Fin T')
    (hV : ∀ t, Function.Injective (V t)) (hs : ∀ s, EdgeShape V l s)
    (hv : ∀ t k, V' (tri t) k = planeMap A.perm (V t k)) (s : Fin T × Fin 3) :
    rightHandNext V' (tri s.1, s.2) = (tri (rightHandNext V s).1, (rightHandNext V s).2) := by
  let σ : Fin T × Fin 3 ≃ Fin T' × Fin 3 := Equiv.prodCongr tri (Equiv.refl _)
  have hside : ∀ s, sidesAlong V' (σ s) = (sidesAlong V s).map σ.toEmbedding :=
    sidesAlong_map_equiv tri hv
  have hrest : ¬ IsBinding V s → rightHandNext V' (σ s) = σ (rightHandNext V s) := fun hb => by
    rw [rightHandNext_of_not_binding hb, rightHandNext_of_not_binding]
    rwa [IsBinding, hside, Finset.card_map]
  rcases hs s with ⟨hc, -⟩ | ⟨s', hs', hne, -, -⟩ | ⟨a, b, c, h, hm⟩
  · exact hrest (by rw [IsBinding, hc]; omega)
  · exact hrest (by rw [IsBinding, hs', Finset.card_pair hne]; omega)
  · have h' : RightHandThree V' (l ∘ tri.symm) (σ a) (σ b) (σ c) :=
      ⟨by rw [hside, h.sides]; simp, σ.injective.ne h.ne_ab, σ.injective.ne h.ne_bc,
        σ.injective.ne h.ne_ac, (hv _ _).trans ((congrArg _ h.tail_b).trans (hv _ _).symm),
        (hv _ _).trans ((congrArg _ h.head_b).trans (hv _ _).symm),
        (hv _ _).trans ((congrArg _ h.tail_c).trans (hv _ _).symm),
        (hv _ _).trans ((congrArg _ h.head_c).trans (hv _ _).symm),
        by simpa [σ] using h.flow, by
          have := h.order
          simp only [σ, tail, head, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hv,
            Equiv.refl_apply] at this ⊢
          exact (rightHandOrder_of_scale A.scale_pos (A.det3_sub _ _ _ _ _ _)
            (A.det3_sub _ _ _ _ _ _) (A.det3_sub _ _ _ _ _ _)).2 this⟩
    have hV' : ∀ t, Function.Injective (V' t) := fun t => by
      obtain ⟨t, rfl⟩ := tri.surjective t
      rw [show V' (tri t) = planeMap A.perm ∘ V t from funext (hv t)]
      exact (planeMap A.perm).injective.comp (hV t)
    obtain ⟨e₁, e₂, e₃, -⟩ := rightHandNext_spec hV h
    obtain ⟨f₁, f₂, f₃, -⟩ := rightHandNext_spec hV' h'
    rcases hm with rfl | rfl | rfl
    · exact f₁.trans (congrArg σ e₁.symm)
    · exact f₂.trans (congrArg σ e₂.symm)
    · exact f₃.trans (congrArg σ e₃.symm)

/-- **Moved steps.**  The foam of a polygon step is moved to that of the moved step. -/
theorem isRenamed_polygonStep {n : ℕ} [NeZero n] {Γ Γ' Δ Δ' : PlaneWeb} {m : ℕ}
    {P Q : Fin n → ℝ × ℝ} {C D : ℝ × ℝ} (h : IsPolygonStep Γ Γ' m P C)
    (h' : IsPolygonStep Δ Δ' m Q D) (h₀ : PlaneWeb.IsRenaming A.perm Γ Δ)
    (h₁ : PlaneWeb.IsRenaming A.perm Γ' Δ') (hQ : ∀ j, Q j = A.map (P j)) (hD : D = A.map C) :
    IsRenamed A.perm (FoamBetween.polygonStep h 1).toDecoratedFoam
      (FoamBetween.polygonStep h' 1).toDecoratedFoam := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := h₀.exists_equiv
  obtain ⟨σ₁, hσ₁⟩ := h₁.exists_equiv
  let tri : Fin (polygonSize Γ Γ' n) ≃ Fin (polygonSize Δ Δ' n) :=
    appendEquiv (finProdFinEquiv.symm.trans ((Equiv.prodCongr σ₀ (Equiv.refl _)).trans
        finProdFinEquiv))
      (appendEquiv (finProdFinEquiv.symm.trans ((Equiv.prodCongr σ₁ (Equiv.refl _)).trans
        finProdFinEquiv)) (Equiv.refl (Fin n)))
  have t₀ : ∀ e j, tri (polygonLower Γ Γ' n (e, j)) = polygonLower Δ Δ' n (σ₀ e, j) := fun e j => by
    simp [tri, polygonLower]
  have t₁ : ∀ e j, tri (polygonUpper Γ Γ' n (e, j)) = polygonUpper Δ Δ' n (σ₁ e, j) := fun e j => by
    simp [tri, polygonUpper]
  have t₂ : ∀ j : Fin n, tri (polygonMembrane Γ Γ' j) = polygonMembrane Δ Δ' j := fun j => by
    simp [tri, polygonMembrane]
  have hv : ∀ t k, polygonVertex Δ Δ' Q D (tri t) k =
      planeMap A.perm (polygonVertex Γ Γ' P C t k) := fun t k => by
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rw [t₀, polygonVertex_lower, polygonVertex_lower,
        SlabFoam.planeMap_collarFan (A.map_half _ _), (hσ₀ e).1, (hσ₀ e).2.1]
    · rw [t₁, polygonVertex_upper, polygonVertex_upper,
        SlabFoam.planeMap_collarFan (A.map_half _ _), (hσ₁ e).1, (hσ₁ e).2.1]
    · rw [t₂, polygonVertex_membrane, polygonVertex_membrane, hQ, hQ, hD]
      fin_cases k <;> rfl
  let e : (FoamBetween.polygonStep h 1).toFoam.Relabelling (FoamBetween.polygonStep h' 1).toFoam :=
    { tri := tri, point := planeMap A.perm, shift := fun _ => 0
      injOn := (planeMap A.perm).injective.injOn
      vertex_eq := fun t k => by
        rw [add_zero]
        exact hv t k
      next_eq := fun s => by
        simp only [add_zero]
        exact A.rightHandNext_eq tri h.toFlowStep.vertex_injective h.toFlowStep.edgeShape hv s
      thickness_eq := fun t => by
        show polygonLabel Δ Δ' n m (tri t) = polygonLabel Γ Γ' n m t
        rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
        · rw [t₀, polygonLabel_lower, polygonLabel_lower, (hσ₀ e).2.2]
        · rw [t₁, polygonLabel_upper, polygonLabel_upper, (hσ₁ e).2.2]
        · rw [t₂, polygonLabel_membrane, polygonLabel_membrane] }
  refine ⟨e, rfl, fun N c => ?_⟩
  refine (h'.numerator_polygonStep 1 _).trans (Eq.trans ?_ (h.numerator_polygonStep 1 c).symm)
  rw [OneMemClass.coe_one, map_one, map_one]

end FloerLinks.OrientedAffine

namespace FoamCat.Sl2

variable (z : ℤ × ℤ) {H H' : ℤ × ℤ →₀ ℤ}

/-- The translation of the plane that moves every brick by the vector `z`. -/
abbrev brickShift (z : ℤ × ℤ) : OrientedAffine := shiftPlane (point (z.1, z.1 + 2 * z.2))

/-- The ends of a moved segment. -/
theorem source_target_add (H : ℤ × ℤ →₀ ℤ) (s : Segment) :
    point (source (moveHeight z H) (z + s.1, s.2)) = (brickShift z).map (point (source H s)) ∧
      point (target (moveHeight z H) (z + s.1, s.2)) = (brickShift z).map (point (target H s)) := by
  have h : point (start (z + s.1, s.2)) = (brickShift z).map (point (start s)) ∧
      point (finish (z + s.1, s.2)) = (brickShift z).map (point (finish s)) := by
    obtain ⟨p, k⟩ := s
    simp only [shiftPlane_apply]
    constructor <;> refine Prod.ext ?_ ?_ <;> fin_cases k <;> simp [start, finish, point] <;> ring
  unfold source target
  rw [jump_moveHeight]
  split_ifs
  exacts [h, h.symm]

/-- **Moved webs.** -/
theorem isRenaming_moveHeight (H : ℤ × ℤ →₀ ℤ) :
    PlaneWeb.IsRenaming (brickShift z).perm (web H) (web (moveHeight z H)) := by
  have key : ∀ e e', segmentOf (moveHeight z H) e' = (z + (segmentOf H e).1, (segmentOf H e).2) →
      (web (moveHeight z H)).tail e' = (brickShift z).perm ((web H).tail e) ∧
        (web (moveHeight z H)).head e' = (brickShift z).perm ((web H).head e) ∧
          (web (moveHeight z H)).thickness e' = (web H).thickness e := fun e e' h =>
    ⟨(congrArg (fun s => point (source _ s)) h).trans (source_target_add z H _).1,
      (congrArg (fun s => point (target _ s)) h).trans (source_target_add z H _).2,
      (congrArg (fun s => (jump _ s).natAbs) h).trans (congrArg Int.natAbs (jump_moveHeight z H _))⟩
  refine ⟨fun e => ?_, fun e' => ?_, fun e => (brickShift z).map_half _ _,
    fun p a b c _ _ _ => ?_⟩
  · obtain ⟨e', he'⟩ := exists_segmentOf_eq (H := moveHeight z H)
      (s := (z + (segmentOf H e).1, (segmentOf H e).2))
      (by rw [jump_moveHeight]; exact jump_segmentOf_ne H e)
    exact ⟨e', key e e' he'⟩
  · obtain ⟨s, hs⟩ : ∃ s : Segment, (z + s.1, s.2) = segmentOf (moveHeight z H) e' :=
      ⟨(-z + (segmentOf _ e').1, (segmentOf _ e').2), by simp⟩
    obtain ⟨e, rfl⟩ := exists_segmentOf_eq (H := H) (s := s)
      (by rw [← jump_moveHeight z, hs]; exact jump_segmentOf_ne _ e')
    exact ⟨e, key e e' hs.symm⟩
  · show TurnsLeft _ _ _ ↔ TurnsLeft ((brickShift z).map _ - (brickShift z).map _)
      ((brickShift z).map _ - (brickShift z).map _) ((brickShift z).map _ - (brickShift z).map _)
    simp only [TurnsLeft, (brickShift z).det2_map_diff, mul_pos_iff_of_pos_left
      (brickShift z).scale_pos]

/-- **Moved membranes.** -/
theorem IsMembrane.exists_moved {S : FoamBetween (web H) (web H')} (hS : IsMembrane S) :
    ∃ S' : FoamBetween (web (moveHeight z H)) (web (moveHeight z H')), IsMembrane S' ∧
      IsRenamed (brickShift z).perm S.toDecoratedFoam S'.toDecoratedFoam := by
  have hpt : ∀ p k, hexPoint (z + p) k = (brickShift z).map (hexPoint p k) := fun p k => by
    simp only [shiftPlane_apply]
    refine Prod.ext ?_ ?_ <;> fin_cases k <;> simp [hexPoint, hexCorner, point] <;> ring
  have hcentre : ∀ p, hexCentre (z + p) = (brickShift z).map (hexCentre p) := fun p => by
    simp only [shiftPlane_apply]
    refine Prod.ext ?_ ?_ <;> simp [hexCentre, point] <;> ring
  cases hS with
  | @raise p k hk =>
    have h' := isRenaming_moveHeight z (H + single p (k : ℤ))
    rw [moveHeight_add_single] at h' ⊢
    exact ⟨_, .raise _ (z + p) hk, (brickShift z).isRenamed_polygonStep _ _
      (isRenaming_moveHeight z H) h' (hpt p) (hcentre p)⟩
  | @lower p k hk =>
    have h' := isRenaming_moveHeight z (H + single p (-(k : ℤ)))
    rw [moveHeight_add_single] at h' ⊢
    exact ⟨_, .lower _ (z + p) hk, (brickShift z).isRenamed_polygonStep _ _
      (isRenaming_moveHeight z H) h' (fun j => hpt p j.rev) (hcentre p)⟩

end FoamCat.Sl2
