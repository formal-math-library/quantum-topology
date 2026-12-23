/-
The links of the vertices of a cycle step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepMiddle

/-!
# Links in a cycle step

A vertex of the triangulation of a cycle step is the centre of a fan, a point of one of the
bounding planes over an end of a segment, or a point of the middle plane.  The orders at the rims
of the membrane may be read at any points on the inner side, and polygon steps are the case of
the centre.

* `GlFoam.IsFlowStep.vertex_laws`: both laws at every vertex, given frames of the middle points.
* `GlFoam.IsPolygonStep.link`: every vertex has the link of a point of a foam.
* `GlFoam.IsPolygonStep.compatible`: the cyclic orders around every vertex are compatible.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

/-- The corners of the fan over a segment from `a` to `b` between two levels. -/
noncomputable def collarCorner (a b : ℝ × ℝ) (z z' : ℝ) : Fin 4 → (ℝ × ℝ) × ℝ :=
  ![(a, z), (b, z), (b, z'), (a, z')]

/-- The points of a triangle of such a fan. -/
theorem range_collarFan_corner (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) :
    Set.range (collarFan a b z z' j) = {((1 / 2 : ℝ) • (a + b), (z + z') / 2),
      collarCorner a b z z' j, collarCorner a b z z' (j + 1)} := by
  ext x
  fin_cases j <;> simp [collarFan, collarCorner] <;> tauto

/-- The corners of such a fan differ from each other and from its centre. -/
theorem collarCorner_injective {a b : ℝ × ℝ} {z z' : ℝ} (hab : a ≠ b) (hz : z ≠ z') :
    Function.Injective (collarCorner a b z z') ∧
      ∀ i, collarCorner a b z z' i ≠ ((1 / 2 : ℝ) • (a + b), (z + z') / 2) := by
  constructor
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp [collarCorner] at e <;>
      simp_all
  · intro i e
    fin_cases i <;> simp [collarCorner] at e <;> exact hz (by linarith [e.2])

/-- The two laws of a foam at a vertex of the triangulation of a cycle step, when the cyclic orders
are those of the right-hand rule for points beside the rims of the membrane to which the middle
points have frames. -/
theorem IsFlowStep.vertex_laws (h : IsFlowStep Γ Γ' m P C)
    {apex : Fin (polygonSize Γ Γ' n) × Fin 3 → (ℝ × ℝ) × ℝ}
    {next : Fin (polygonSize Γ Γ' n) × Fin 3 → Fin (polygonSize Γ Γ' n) × Fin 3}
    (hR : IsOrdered (polygonVertex Γ Γ' P C) apex next) {A : Fin n → ℝ × ℝ} {za : ℝ}
    (hframe : ∀ p, ((∃ r, Γ.Joins p r ∨ Γ'.Joins p r) ∨ ∃ j, P j = p) →
      ∃ q b, IsMiddleFrame Γ Γ' P A p q b)
    (hwall : ∀ s, (∀ k, s.1 ≠ polygonMembrane Γ Γ' k) →
      apex s = polygonVertex Γ Γ' P C s.1 (s.2 + 2))
    (hrim : ∀ k, apex (polygonMembrane Γ Γ' k, 0) = (A k, za))
    {v : (ℝ × ℝ) × ℝ} (hv : v ∈ points (polygonVertex Γ Γ' P C)) :
    (IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) v) ∨
        IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P C) v)) ∧
      IsCompatibleAt (polygonVertex Γ Γ' P C) next v := by
  obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
  have hplane : ∀ p : ℝ × ℝ, ∀ z : ℝ, z ≠ 1 / 2 → ∀ s w,
      edge (polygonVertex Γ Γ' P C) s = s((p, z), w) →
        apex s = polygonVertex Γ Γ' P C s.1 (s.2 + 2) := by
    intro p z hz s w he
    refine hwall s fun k hk => hz ?_
    obtain ⟨j, hj⟩ := (mem_range_of_edge he).1
    rw [hk, polygonVertex_membrane] at hj
    have hj2 := congrArg Prod.snd hj
    fin_cases j <;> exact hj2.symm
  have joins : ∀ (Δ : PlaneWeb) (e : Fin Δ.numEdges), Δ.Joins (Δ.tail e) (Δ.head e) ∧
      Δ.Joins (Δ.head e) (Δ.tail e) := fun Δ e =>
    ⟨Δ.joins_of_segment e rfl, Δ.joins_of_segment e Sym2.eq_swap⟩
  have middle : ∀ p, ((∃ r, Γ.Joins p r ∨ Γ'.Joins p r) ∨ ∃ j, P j = p) → v = (p, 1 / 2) →
      (IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) v) ∨
          IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P C) v)) ∧
        IsCompatibleAt (polygonVertex Γ Γ' P C) next v := by
    rintro p hp rfl
    obtain ⟨q, b, hF⟩ := hframe p hp
    exact (middle_link h hR hwall hrim hF).imp Or.inl id
  have lower : ∀ p, Nonempty (Γ.SegmentsAt p) → v = (p, 0) →
      (IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) v) ∨
          IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P C) v)) ∧
        IsCompatibleAt (polygonVertex Γ Γ' P C) next v := by
    rintro p hp rfl
    refine (plane_link_of_ordered hR Γ (polygonLower Γ Γ' n) Γ.head Γ.tail
      (fun _ => Or.inr ⟨rfl, rfl⟩) (z' := 1 / 2) (by norm_num)
      (fun e j => ⟨0, fun k => by rw [add_zero, polygonVertex_lower]⟩) (fun t k hk => ?_)
      (hplane p _ (by norm_num)) hp).imp Or.inr id
    rcases polygonTriangle_cases Γ Γ' t with ⟨x, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨x, rfl⟩
    · rw [polygonVertex_upper] at hk
      fin_cases j <;> fin_cases k <;> simp [collarFan] at hk <;> norm_num at hk
    · rw [polygonVertex_membrane] at hk
      fin_cases k <;> simp at hk
  have upper : ∀ p, Nonempty (Γ'.SegmentsAt p) → v = (p, 1) →
      (IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) v) ∨
          IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P C) v)) ∧
        IsCompatibleAt (polygonVertex Γ Γ' P C) next v := by
    rintro p hp rfl
    refine (plane_link_of_ordered hR Γ' (polygonUpper Γ Γ' n) Γ'.tail Γ'.head
      (fun _ => Or.inl ⟨rfl, rfl⟩) (z' := 1 / 2) (by norm_num)
      (fun e j => ⟨0, fun k => by rw [add_zero, polygonVertex_upper]⟩) (fun t k hk => ?_)
      (hplane p _ (by norm_num)) hp).imp Or.inr id
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨x, rfl⟩ | ⟨j, rfl⟩
    · rw [polygonVertex_lower] at hk
      fin_cases j <;> fin_cases k <;> simp [collarFan] at hk <;> norm_num at hk
    · exact ⟨x, rfl⟩
    · rw [polygonVertex_membrane] at hk
      fin_cases k <;> simp at hk
  -- the centre of a fan over a segment
  have wall : ∀ (Δ : PlaneWeb) (a b : Fin Δ.numEdges → ℝ × ℝ)
      (fan : Fin Δ.numEdges × Fin 4 → Fin (polygonSize Γ Γ' n)) (z : ℝ), z ≠ 1 / 2 →
      Function.Injective fan → (∀ e, a e ≠ b e) →
      (∀ e j, polygonVertex Γ Γ' P C (fan (e, j)) = collarFan (a e) (b e) z (1 / 2) j) →
      (∀ t k, (polygonVertex Γ Γ' P C t k).2 = (z + 1 / 2) / 2 → ∃ x, fan x = t) →
      (∀ e e', (1 / 2 : ℝ) • (a e + b e) = (1 / 2 : ℝ) • (a e' + b e') → e = e') →
      ∀ e, v = ((1 / 2 : ℝ) • (a e + b e), (z + 1 / 2) / 2) →
      (IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) v) ∨
          IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P C) v)) ∧
        IsCompatibleAt (polygonVertex Γ Γ' P C) next v := by
    intro Δ a b fan z hz hfan hab hvert hlevel hmid e hve
    subst hve
    obtain ⟨hinj, hne⟩ := collarCorner_injective (hab e) hz
    refine (fan_centre_link hR (by norm_num) hinj hne (tri := fun j => fan (e, j))
      (fun i j ij => (Prod.mk.injEq _ _ _ _ ▸ hfan ij).2) (fun i => by
        rw [hvert, range_collarFan_corner]) fun t ht => ?_).imp Or.inl id
    obtain ⟨k, hk⟩ := ht
    obtain ⟨⟨e', j⟩, rfl⟩ := hlevel t k (by rw [hk])
    refine ⟨j, ?_⟩
    have hm : ((1 / 2 : ℝ) • (a e + b e), (z + 1 / 2) / 2) ∈
        Set.range (collarFan (a e') (b e') z (1 / 2) j) := ⟨k, by rw [← hvert, hk]⟩
    rw [range_collarFan_corner] at hm
    obtain rfl : e = e' := by
      refine hmid e e' ?_
      rcases hm with hm | hm | hm
      · exact congrArg Prod.fst hm
      all_goals
        have h2 := congrArg Prod.snd hm
        fin_cases j <;> simp [collarCorner] at h2 <;> exact absurd (by linarith) hz
    rfl
  have hv' : polygonVertex Γ Γ' P C t k = v := hk
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower] at hv'
    by_cases hc : v = ((1 / 2 : ℝ) • (Γ.head e + Γ.tail e), (0 + 1 / 2) / 2)
    · refine wall Γ Γ.head Γ.tail (polygonLower Γ Γ' n) 0 (by norm_num)
        ((Fin.castAdd_injective _ _).comp finProdFinEquiv.injective)
        (fun e => (Γ.tail_ne_head e).symm) (polygonVertex_lower Γ Γ' P C)
        (fun t k hk => ?_) (fun e e' he => middle_inj Γ ?_) e hc
      · rcases polygonTriangle_cases Γ Γ' t with ⟨x, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨x, rfl⟩
        · rw [polygonVertex_upper] at hk
          fin_cases j <;> fin_cases k <;> simp [collarFan] at hk <;> norm_num at hk
        · rw [polygonVertex_membrane] at hk
          fin_cases k <;> simp at hk <;> norm_num at hk
      · rwa [add_comm (Γ.tail e), add_comm (Γ.tail e')]
    · have hm : v ∈ Set.range (collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) j) := ⟨k, hv'⟩
      rw [range_collarFan_corner] at hm
      obtain ⟨i, hi⟩ : ∃ i, v = collarCorner (Γ.head e) (Γ.tail e) 0 (1 / 2) i :=
        hm.elim (fun hh => absurd hh hc) fun hh => hh.elim (⟨_, ·⟩) (⟨_, ·⟩)
      fin_cases i <;> simp only [collarCorner, Fin.reduceFinMk, Matrix.cons_val] at hi
      · exact lower _ ⟨⟨e, Or.inr rfl⟩⟩ hi
      · exact lower _ ⟨⟨e, Or.inl rfl⟩⟩ hi
      · exact middle _ (Or.inl ⟨_, Or.inl (joins Γ e).1⟩) hi
      · exact middle _ (Or.inl ⟨_, Or.inl (joins Γ e).2⟩) hi
  · rw [polygonVertex_upper] at hv'
    by_cases hc : v = ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (1 + 1 / 2) / 2)
    · refine wall Γ' Γ'.tail Γ'.head (polygonUpper Γ Γ' n) 1 (by norm_num)
        ((Fin.natAdd_injective _ _).comp
          ((Fin.castAdd_injective _ _).comp finProdFinEquiv.injective))
        Γ'.tail_ne_head (polygonVertex_upper Γ Γ' P C)
        (fun t k hk => ?_) (fun e e' he => middle_inj Γ' he) e hc
      rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨x, rfl⟩ | ⟨j, rfl⟩
      · rw [polygonVertex_lower] at hk
        fin_cases j <;> fin_cases k <;> simp [collarFan] at hk <;> norm_num at hk
      · exact ⟨x, rfl⟩
      · rw [polygonVertex_membrane] at hk
        fin_cases k <;> simp at hk <;> norm_num at hk
    · have hm : v ∈ Set.range (collarFan (Γ'.tail e) (Γ'.head e) 1 (1 / 2) j) := ⟨k, hv'⟩
      rw [range_collarFan_corner] at hm
      obtain ⟨i, hi⟩ : ∃ i, v = collarCorner (Γ'.tail e) (Γ'.head e) 1 (1 / 2) i :=
        hm.elim (fun hh => absurd hh hc) fun hh => hh.elim (⟨_, ·⟩) (⟨_, ·⟩)
      fin_cases i <;> simp only [collarCorner, Fin.reduceFinMk, Matrix.cons_val] at hi
      · exact upper _ ⟨⟨e, Or.inl rfl⟩⟩ hi
      · exact upper _ ⟨⟨e, Or.inr rfl⟩⟩ hi
      · exact middle _ (Or.inl ⟨_, Or.inr (joins Γ' e).2⟩) hi
      · exact middle _ (Or.inl ⟨_, Or.inr (joins Γ' e).1⟩) hi
  · rw [polygonVertex_membrane] at hv'
    fin_cases k
    · exact middle _ (Or.inr ⟨j, rfl⟩) hv'.symm
    · exact middle _ (Or.inr ⟨j + 1, rfl⟩) hv'.symm
    · obtain rfl : ((C, 1 / 2) : (ℝ × ℝ) × ℝ) = v := hv'
      refine (fan_centre_link hR h.three_le (f := fun i => (P i, 1 / 2))
        (fun i i' e => h.injective (congrArg Prod.fst e))
        (fun i e => h.centre_ne_corner i (congrArg Prod.fst e).symm)
        (tri := polygonMembrane Γ Γ') ((Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _))
        (fun i => ?_) fun t ht => ?_).imp Or.inl id
      · rw [polygonVertex_membrane]
        ext x
        simp
        tauto
      · obtain ⟨k, hk⟩ := ht
        rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
        · rw [polygonVertex_lower] at hk
          fin_cases j <;> fin_cases k <;> simp [collarFan] at hk <;> first
            | exact absurd hk.symm (h.centre_ne_end (Sum.inl e)).1
            | exact absurd hk.symm (h.centre_ne_end (Sum.inl e)).2
            | norm_num at hk
        · rw [polygonVertex_upper] at hk
          fin_cases j <;> fin_cases k <;> simp [collarFan] at hk <;> first
            | exact absurd hk.symm (h.centre_ne_end (Sum.inr e)).1
            | exact absurd hk.symm (h.centre_ne_end (Sum.inr e)).2
            | norm_num at hk
        · exact ⟨j, rfl⟩

/-- The two laws of a foam at a vertex of the triangulation of a polygon step. -/
theorem IsPolygonStep.vertex_laws (h : IsPolygonStep Γ Γ' m P C)
    (hR : IsRightHanded (polygonVertex Γ Γ' P C) (rightHandNext (polygonVertex Γ Γ' P C)))
    {v : (ℝ × ℝ) × ℝ} (hv : v ∈ points (polygonVertex Γ Γ' P C)) :
    (IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) v) ∨
        IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P C) v)) ∧
      IsCompatibleAt (polygonVertex Γ Γ' P C) (rightHandNext (polygonVertex Γ Γ' P C)) v := by
  exact h.toFlowStep.vertex_laws hR (A := fun _ => C) (fun _ hp => exists_middleFrame h hp)
    (fun _ _ => rfl) (fun k => by rw [polygonVertex_membrane]; rfl) hv

/-- Every vertex of the triangulation of a polygon step has the link of a point of a foam. -/
theorem IsPolygonStep.link (h : IsPolygonStep Γ Γ' m P C)
    (hR : IsRightHanded (polygonVertex Γ Γ' P C) (rightHandNext (polygonVertex Γ Γ' P C))) :
    ∀ v ∈ points (polygonVertex Γ Γ' P C),
      IsInteriorLink (linkGraph (polygonVertex Γ Γ' P C) v) ∨
        IsBoundaryLink (linkGraph (polygonVertex Γ Γ' P C) v) :=
  fun _ hv => (h.vertex_laws hR hv).1

/-- The cyclic orders around every vertex of the triangulation of a polygon step are compatible. -/
theorem IsPolygonStep.compatible (h : IsPolygonStep Γ Γ' m P C)
    (hR : IsRightHanded (polygonVertex Γ Γ' P C) (rightHandNext (polygonVertex Γ Γ' P C))) :
    ∀ v ∈ points (polygonVertex Γ Γ' P C),
      IsCompatibleAt (polygonVertex Γ Γ' P C) (rightHandNext (polygonVertex Γ Γ' P C)) v :=
  fun _ hv => (h.vertex_laws hR hv).2

end GlFoam
