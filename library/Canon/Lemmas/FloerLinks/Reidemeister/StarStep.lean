/-
Foams of steps round star-shaped cycles.
-/
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.FoamCategories.Lasagna.PolygonSlab
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRenamed

/-!
# Steps round star-shaped cycles in space

A step round a convex polygon exists in space.  So does a step round a cycle that is seen whole from
a point inside it, with the membrane as the fan about that point: it is the slab foam of the cycle
with the centre moved there, and it has the same colour matrix.

* `FloerLinks.StarStep.rightHandOrder_scale`: orders about a horizontal axis.
* `FloerLinks.StarStep.exists_starFoam`: the foam.
* `FloerLinks.StarStep.exists_dottedStarFoam`: the foam with dots at the point.
-/

open GlFoam GlFoam.Triangulation FoamCat

namespace FloerLinks.StarStep

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
  {left : Bool}

/-- About a horizontal axis the order of walls and of one membrane depends only on the side of the
membrane: the walls stay over the axis, and the membrane may move on its side. -/
theorem rightHandOrder_scale {x : ℝ × ℝ} {M M' u v w u' v' w' : (ℝ × ℝ) × ℝ} {c : ℝ} (hc : 0 < c)
    (hM : det2 x M'.1 = c * det2 x M.1) (hu : u' = u ∧ det2 x u.1 = 0 ∨ u = M ∧ u' = M')
    (hv : v' = v ∧ det2 x v.1 = 0 ∨ v = M ∧ v' = M')
    (hw : w' = w ∧ det2 x w.1 = 0 ∨ w = M ∧ w' = M') (o : RightHandOrder (x, 0) u v w) :
    RightHandOrder (x, 0) u' v' w' := by
  have e : ∀ a b : (ℝ × ℝ) × ℝ, det3 (x, 0) a b = b.2 * det2 x a.1 - a.2 * det2 x b.1 :=
    fun a b => by simp only [det3, det2]; ring
  have pair : ∀ {a b a' b' : (ℝ × ℝ) × ℝ}, (a' = a ∧ det2 x a.1 = 0 ∨ a = M ∧ a' = M') →
      (b' = b ∧ det2 x b.1 = 0 ∨ b = M ∧ b' = M') →
      det3 (x, 0) a' b' = c * det3 (x, 0) a b := by
    rintro a b a' b' (⟨rfl, ha⟩ | ⟨rfl, rfl⟩) (⟨rfl, hb⟩ | ⟨rfl, rfl⟩)
    · rw [e, ha, hb]; ring
    · rw [e, e, ha, hM]; ring
    · rw [e, e, hb, hM]; ring
    · rw [e, e]; ring
  simp only [RightHandOrder] at o ⊢
  rw [pair hu hv, pair hv hw, pair hw hu]
  simpa only [mul_pos_iff_of_pos_left hc] using o

/-- The orders of a cycle step do not depend on the centre. -/
theorem cycleApex_centre (C' : ℝ × ℝ) :
    cycleApex Γ Γ' P C left = cycleApex Γ Γ' P C' left := by
  funext t k
  by_cases hk : k = 2
  · subst hk
    by_cases hm : ∃ i, t = polygonMembrane Γ Γ' i
    · obtain ⟨i, rfl⟩ := hm
      rw [cycleApex_membrane, cycleApex_membrane]
    · rw [cycleApex_wall fun i e => hm ⟨i, e⟩, cycleApex_wall fun i e => hm ⟨i, e⟩]
      rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
      · rw [polygonVertex_lower, polygonVertex_lower]
      · rw [polygonVertex_upper, polygonVertex_upper]
      · exact absurd ⟨j, rfl⟩ hm
  · rw [cycleApex_rim t hk, cycleApex_rim t hk]
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rw [polygonVertex_lower, polygonVertex_lower]
    · rw [polygonVertex_upper, polygonVertex_upper]
    · rw [polygonVertex_membrane, polygonVertex_membrane]
      fin_cases k <;> first | rfl | exact absurd rfl hk

/-- **With the centre on the inner sides the orders follow the right hand in space.** -/
theorem order_centre (hC : IsFlowStep Γ Γ' m P C) (hin : ∀ k, IsInner P left C k)
    (s : Fin (polygonSize Γ Γ' n) × Fin 3)
    (hs : IsThick (polygonVertex Γ Γ' P C) (cycleNext Γ Γ' P C left) s) :
    RightHandOrder (tail (polygonVertex Γ Γ' P C) s - head (polygonVertex Γ Γ' P C) s)
      (polygonVertex Γ Γ' P C s.1 (s.2 + 2) - head (polygonVertex Γ Γ' P C) s)
      (polygonVertex Γ Γ' P C (cycleNext Γ Γ' P C left s).1
        ((cycleNext Γ Γ' P C left s).2 + 2) - head (polygonVertex Γ Γ' P C) s)
      (polygonVertex Γ Γ' P C (cycleNext Γ Γ' P C left (cycleNext Γ Γ' P C left s)).1
        ((cycleNext Γ Γ' P C left (cycleNext Γ Γ' P C left s)).2 + 2) -
        head (polygonVertex Γ Γ' P C) s) := by
  have hord := (hC.cycleOrder left).1
  have o := hord.order s hs
  set V := polygonVertex Γ Γ' P C with hV
  set s₁ := cycleNext Γ Γ' P C left s
  set s₂ := cycleNext Γ Γ' P C left s₁
  have e₁ : edge V s₁ = edge V s := (hord.prev_of_binding s hs.1).1
  have b₁ : IsBinding V s₁ := by
    have := hs.1
    unfold IsBinding sidesAlong at this ⊢
    rwa [e₁]
  have e₂ : edge V s₂ = edge V s := (hord.prev_of_binding s₁ b₁).1.trans e₁
  have z : ∀ x, edge V x = edge V s → x.2 + 2 = 2 ∧ edge V (x.1, 0) = edge V s := fun x hx => by
    have hb : IsBinding V x := by
      have := hs.1
      unfold IsBinding sidesAlong at this ⊢
      rwa [hx]
    obtain ⟨t, i⟩ := x
    obtain rfl : i = 0 := hC.isFanTriangulation.rim_of_binding hb
    exact ⟨rfl, hx⟩
  simp only [(z s rfl).1, (z s₁ e₁).1, (z s₂ e₂).1] at o ⊢
  by_cases hm : ∃ k, s.1 = polygonMembrane Γ Γ' k ∨ s₁.1 = polygonMembrane Γ Γ' k ∨
      s₂.1 = polygonMembrane Γ Γ' k
  swap
  · push Not at hm
    simpa only [cycleApex_wall fun k => (hm k).1, cycleApex_wall fun k => (hm k).2.1,
      cycleApex_wall fun k => (hm k).2.2] using o
  obtain ⟨k, hk⟩ := hm
  obtain ⟨y, hy, hyk⟩ : ∃ y, edge V y = edge V s ∧ y.1 = polygonMembrane Γ Γ' k :=
    hk.elim (fun e => ⟨s, rfl, e⟩) fun hk => hk.elim (fun e => ⟨s₁, e₁, e⟩) fun e => ⟨s₂, e₂, e⟩
  have hside : edge V (s.1, 0) = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) := by
    rw [(z s rfl).2, ← (z y hy).2, hyk]
    simp [hV, edge, tail, head, polygonVertex_membrane]
  obtain ⟨p, q, σ, hp, hq, hσ⟩ : ∃ p q : ℝ × ℝ, ∃ σ : ℝ, head V s = (p, 1 / 2) ∧
      tail V s = (q, 1 / 2) ∧ ∀ X, det2 (q - p) (X - p) =
        σ * (innerSign left * det2 (P (k + 1) - P k) (X - P k)) := by
    have h0 := (z s rfl).1
    obtain ⟨t, i⟩ := s
    obtain rfl : i = 0 := add_eq_right.1 h0
    have hss : innerSign left * innerSign left = 1 := by
      simp only [innerSign]
      split_ifs <;> norm_num
    rcases Sym2.eq_iff.1 hside with ⟨a, b⟩ | ⟨a, b⟩
    · refine ⟨P (k + 1), P k, -innerSign left, b, a, fun X => ?_⟩
      rw [← mul_assoc, neg_mul, hss, neg_one_mul]
      simp only [det2, Prod.fst_sub, Prod.snd_sub]
      ring
    · refine ⟨P k, P (k + 1), innerSign left, b, a, fun X => ?_⟩
      rw [← mul_assoc, hss, one_mul]
  have hcentre := hin k
  have hpoint := isInner_innerPoint P left (hC.succ_ne k).1
  simp only [IsInner] at hcentre hpoint
  have hrel : ∀ x, edge V x = edge V s →
      V x.1 2 - head V s = cycleApex Γ Γ' P C left x.1 2 - head V s ∧
          det2 (q - p) (cycleApex Γ Γ' P C left x.1 2 - head V s).1 = 0 ∨
        cycleApex Γ Γ' P C left x.1 2 - head V s = (innerPoint P left k - p, 2 / 3 - 1 / 2) ∧
          V x.1 2 - head V s = (C - p, 0) := by
    intro x hx
    by_cases hw : ∃ i, x.1 = polygonMembrane Γ Γ' i
    · obtain ⟨i, hi⟩ := hw
      have hii : s(P i, P (i + 1)) = s(P k, P (k + 1)) := by
        have e := ((z x hx).2.trans (z s rfl).2.symm).trans hside
        rw [hi] at e
        simpa [hV, edge, tail, head, polygonVertex_membrane] using congrArg (Sym2.map Prod.fst) e
      obtain rfl : i = k := hC.side_inj hii
      refine Or.inr ⟨?_, ?_⟩
      · rw [hi, cycleApex_membrane, hp, Prod.mk_sub_mk]
      · rw [hi, hp, hV, polygonVertex_membrane]
        simp
    · have hwall : ∀ i, x.1 ≠ polygonMembrane Γ Γ' i := fun i e => hw ⟨i, e⟩
      refine Or.inl ⟨by rw [cycleApex_wall hwall], ?_⟩
      have he : edge V (x.1, 0) = s((p, (1 / 2 : ℝ)), (q, 1 / 2)) := by
        rw [(z x hx).2, edge, hp, hq, Sym2.eq_swap]
      rw [cycleApex_wall hwall, hp]
      rcases wall_apex hwall he with e | e <;> rw [← hV] at e ⊢ <;> rw [e] <;>
        simp [det2] <;> ring
  rw [hp, hq, Prod.mk_sub_mk, sub_self] at o ⊢
  have hM : det2 (q - p) (C - p) = (innerSign left * det2 (P (k + 1) - P k) (C - P k)) /
      (innerSign left * det2 (P (k + 1) - P k) (innerPoint P left k - P k)) *
      det2 (q - p) (innerPoint P left k - p) := by
    rw [hσ, hσ, div_mul_eq_mul_div, eq_div_iff hpoint.ne']
    ring
  rw [hp] at hrel
  refine rightHandOrder_scale (M := (innerPoint P left k - p, 2 / 3 - 1 / 2)) (M' := (C - p, 0))
    (div_pos hcentre hpoint) hM (hrel s rfl) (hrel s₁ e₁) (hrel s₂ e₂) ?_
  exact o

/-- The triangles of a star-shaped step meet only in what their common vertices span. -/
theorem inter (hC : IsFlowStep Γ Γ' m P C)
    (hfan : ∀ i j, convexHull ℝ (Set.range ![P i, P (i + 1), C]) ∩
        convexHull ℝ (Set.range ![P j, P (j + 1), C]) ⊆
      convexHull ℝ (Set.range ![P i, P (i + 1), C] ∩ Set.range ![P j, P (j + 1), C]))
    (hseg : ∀ x j, convexHull ℝ (Set.range ![P j, P (j + 1), C]) ∩
        segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ⊆
      convexHull ℝ (Set.range ![P j, P (j + 1), C] ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x}))
    (t t' : Fin (polygonSize Γ Γ' n)) :
    convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t)) ∩
        convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t')) ⊆
      convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t) ∩
        Set.range (polygonVertex Γ Γ' P C t')) := by
  have low : ∀ e j {q : ℝ × ℝ}, q ∈ convexHull ℝ (Set.range ![P j, P (j + 1), C]) →
      q ∈ segment ℝ (Γ.head e) (Γ.tail e) →
      q ∈ convexHull ℝ (Set.range ![P j, P (j + 1), C] ∩ {Γ.head e, Γ.tail e}) := fun e j q h₁ h₂ =>
    by
      rw [Set.pair_comm]
      exact hseg (.inl e) j ⟨h₁, segment_symm ℝ (Γ.head e) (Γ.tail e) ▸ h₂⟩
  have lowUp : ∀ e e' (i j : Fin 4),
      convexHull ℝ (Set.range (collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) i)) ∩
        convexHull ℝ (Set.range (collarFan (Γ'.tail e') (Γ'.head e') 1 (1 / 2) j)) ⊆
      convexHull ℝ (Set.range (collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) i) ∩
        Set.range (collarFan (Γ'.tail e') (Γ'.head e') 1 (1 / 2) j)) := fun e e' => by
    refine wall_opposite_inter (by norm_num) (by norm_num) ?_
    rw [Set.pair_comm (Γ.head e), segment_symm ℝ (Γ.head e)]
    exact hC.meet (Sum.inl e) (Sum.inr e')
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, i⟩, rfl⟩ | ⟨⟨e, i⟩, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases polygonTriangle_cases Γ Γ' t' with ⟨⟨e', j⟩, rfl⟩ | ⟨⟨e', j⟩, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [polygonVertex_lower, polygonVertex_upper, polygonVertex_membrane_lift,
      Set.range_comp]
  · rcases eq_or_ne e e' with rfl | hne
    · exact wall_inter (Γ.tail_ne_head e).symm (by norm_num) i j
    · refine wall_inter_of_meet (Γ.tail_ne_head e).symm (Γ.tail_ne_head e').symm ?_ i j
      rw [segment_symm ℝ (Γ.head e), segment_symm ℝ (Γ.head e'), Set.pair_comm (Γ.head e),
        Set.pair_comm (Γ.head e')]
      exact Γ.meet e e' hne
  · exact lowUp e e' i j
  · exact wall_middleLift_inter (by norm_num) (fun q => low e j) i
  · rw [Set.inter_comm, Set.inter_comm (Set.range _)]
    exact lowUp e' e j i
  · rcases eq_or_ne e e' with rfl | hne
    · exact wall_inter (Γ'.tail_ne_head e) (by norm_num) i j
    · exact wall_inter_of_meet (Γ'.tail_ne_head e) (Γ'.tail_ne_head e') (Γ'.meet e e' hne) i j
  · exact wall_middleLift_inter (by norm_num) (fun q h₁ h₂ => hseg (.inr e) j ⟨h₁, h₂⟩) i
  · rw [Set.inter_comm, Set.inter_comm (middleLift '' _)]
    exact wall_middleLift_inter (by norm_num) (fun q => low e' i) j
  · rw [Set.inter_comm, Set.inter_comm (middleLift '' _)]
    exact wall_middleLift_inter (by norm_num) (fun q h₁ h₂ => hseg (.inr e') i ⟨h₁, h₂⟩) j
  · rw [← AffineMap.image_convexHull, ← AffineMap.image_convexHull,
      ← Set.image_inter middleLift_injective, ← Set.image_inter middleLift_injective,
      ← AffineMap.image_convexHull]
    exact Set.image_mono (hfan i j)

/-- **The step round a star-shaped cycle, with dots at the centre.**  If the fan about a point on
the inner sides of all sides is embedded and meets the segments of the two webs only in common
corners, a foam shaped like it with the decoration `D` written as dots at the point has the colour
matrix of the step round the cycle with that decoration. -/
theorem exists_dottedStarFoam (h : IsCycleStep Γ Γ' m P left) (hC : IsFlowStep Γ Γ' m P C)
    (hin : ∀ k, IsInner P left C k)
    (hfan : ∀ i j, convexHull ℝ (Set.range ![P i, P (i + 1), C]) ∩
        convexHull ℝ (Set.range ![P j, P (j + 1), C]) ⊆
      convexHull ℝ (Set.range ![P i, P (i + 1), C] ∩ Set.range ![P j, P (j + 1), C]))
    (hseg : ∀ x j, convexHull ℝ (Set.range ![P j, P (j + 1), C]) ∩
        segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ⊆
      convexHull ℝ (Set.range ![P j, P (j + 1), C] ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x}))
    (ex : HasExits Γ Γ' P) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (dots : List (((ℝ × ℝ) × ℝ) × ℕ)) (hdots : ∀ k : Fin dots.length, dots[k].1 = (C, 1 / 2))
    (hD : D.1 = ∏ k : Fin dots.length, MvPolynomial.esymm (Fin m) ℤ dots[k].2) :
    ∃ W : FoamBetween Γ Γ', IsPolygonShaped W P C m ∧ HasDots W dots ∧
      ∀ N, SlabFoam.colourMatrix N W.toSlab = SlabFoam.colourMatrix N (h.slab D) := by
  classical
  set S := h.slab D
  set τ := Equiv.swap (h.centre, (1 / 2 : ℝ)) (C, 1 / 2)
  let X := S.toDecoratedFoam.mapVertices τ.injective
  have hvert : ∀ t, X.vertex t = polygonVertex Γ Γ' P C t := fun t => by
    rw [polygonVertex_swap h.flowStep hC]
    rfl
  have hnext : cycleNext Γ Γ' P h.centre left = cycleNext Γ Γ' P C left := by
    funext s
    unfold cycleNext
    rw [cycleApex_centre (C := h.centre) C]
    refine if_congr ?_ rfl rfl
    have e := S.toDecoratedFoam.sidesAlong_mapVertices τ.injective s
    rw [show (fun t k => τ (S.vertex t k)) = polygonVertex Γ Γ' P C from funext hvert] at e
    show (sidesAlong (polygonVertex Γ Γ' P h.centre) s).card = 3 ↔
      (sidesAlong (polygonVertex Γ Γ' P C) s).card = 3
    exact Iff.of_eq (congrArg (fun A : Finset _ => A.card = 3) e.symm)
  have hemb : X.toFoam.IsEmbedded id := by
    have hX : X.vertex = polygonVertex Γ Γ' P C := funext hvert
    refine ⟨Function.injective_id.injOn, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
    · rw [Function.id_comp, hvert]
      rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
      · rw [polygonVertex_lower]
        exact wall_affineIndependent (Γ.tail_ne_head e).symm (by norm_num) j
      · rw [polygonVertex_upper]
        exact wall_affineIndependent (Γ'.tail_ne_head e) (by norm_num) j
      · rw [polygonVertex_membrane_lift]
        refine (triangle_affineIndependent fun e => hC.centre_side j ?_).map' _ middleLift_injective
        simp only [det2, Prod.fst_sub, Prod.snd_sub] at e ⊢
        linarith
    · simp only [Function.id_comp, Set.image_id, hvert]
      exact inter hC hfan hseg t t'
    · have key : ∀ (vert : Fin (polygonSize Γ Γ' n) → Fin 3 → (ℝ × ℝ) × ℝ)
          (next : Fin (polygonSize Γ Γ' n) × Fin 3 → Fin (polygonSize Γ Γ' n) × Fin 3),
          vert = polygonVertex Γ Γ' P C → next = cycleNext Γ Γ' P C left → ∀ s,
          IsThick vert next s → LeftHandOrder (tail vert s - head vert s)
            (vert s.1 (s.2 + 2) - head vert s)
            (vert (next (next s)).1 ((next (next s)).2 + 2) - head vert s)
            (vert (next s).1 ((next s).2 + 2) - head vert s) := by
        rintro vert next rfl rfl s hs
        exact order_centre hC hin s hs
      exact key X.vertex X.prev hX hnext s hs
  let W : FoamBetween Γ Γ' :=
    { toDecoratedFoam := X
      embedded := hemb
      mem_slab := by
        show ∀ v ∈ points X.vertex, _
        rw [show X.vertex = polygonVertex Γ Γ' P C from funext hvert]
        exact polygon_mem_slab
      lower_collar := by
        obtain ⟨ε, hε, fan, hf, hcover⟩ := polygon_lower_collar (Γ := Γ) (Γ' := Γ') (m := m)
          (P := P) (C := C)
        refine ⟨ε, hε, fan, fun e j => ?_, fun t k hk => hcover t k ?_⟩
        · obtain ⟨h₁, r, h₂⟩ := hf e j
          exact ⟨h₁, r, fun k => (congrFun (hvert _) _).trans (h₂ k)⟩
        · exact (congrArg Prod.snd (congrFun (hvert t) k)).symm.trans hk
      upper_collar := by
        obtain ⟨ε, hε, fan, hf, hcover⟩ := polygon_upper_collar (Γ := Γ) (Γ' := Γ') (m := m)
          (P := P) (C := C)
        refine ⟨ε, hε, fan, fun e j => ?_, fun t k hk => hcover t k ?_⟩
        · obtain ⟨h₁, r, h₂⟩ := hf e j
          exact ⟨h₁, r, fun k => (congrFun (hvert _) _).trans (h₂ k)⟩
        · exact (congrArg Prod.snd (congrFun (hvert t) k)).symm.trans hk
      boundary_mem_planes := by
        show ∀ s, IsBoundary X.vertex s → _
        rw [show X.vertex = polygonVertex Γ Γ' P C from funext hvert]
        exact boundary_of_edgeShape hC.edgeShape }
  have hX : X.vertex = polygonVertex Γ Γ' P C := funext hvert
  have membrane : ∀ k : Fin n, X.toFoam.facet (polygonMembrane Γ Γ' k) =
      X.toFoam.facet (polygonMembrane Γ Γ' 0) := by
    have mid : ∀ k : Fin n, X.toFoam.facet (polygonMembrane Γ Γ' k) =
        X.toFoam.facet (polygonMembrane Γ Γ' (k + 1)) := fun k => by
      refine Quot.sound ?_
      rw [hX]
      exact regularAdj_of_spoke hC.isFanTriangulation _ _
        (by simp only [polygonVertex_membrane]; rfl) (by simp only [polygonVertex_membrane]; rfl)
    open Fin.NatCast in
    have key : ∀ a : ℕ, X.toFoam.facet (polygonMembrane Γ Γ' ((a : ℕ) : Fin n)) =
        X.toFoam.facet (polygonMembrane Γ Γ' 0) := by
      intro a
      induction a with
      | zero => rw [Nat.cast_zero]
      | succ a ih => rw [Nat.cast_succ, ← mid, ih]
    exact fun k => by simpa using key (k : ℕ)
  -- the centre is on no segment
  have off : ∀ x, C ∉ segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) := fun x hx => by
    have hmem := hseg x 0 ⟨subset_convexHull ℝ _ ⟨2, rfl⟩, hx⟩
    have hsub : Set.range ![P 0, P (0 + 1), C] ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x} ⊆
        {P 0, P (0 + 1)} := by
      rintro v ⟨⟨k, rfl⟩, hv⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hv with e | e
        · exact absurd e.symm (hC.centre_ne_end x).1.symm
        · exact absurd e.symm (hC.centre_ne_end x).2.symm
    have hC' := convexHull_mono hsub hmem
    rw [convexHull_pair, segment_eq_image'] at hC'
    obtain ⟨u, -, hu⟩ := hC'
    refine hC.centre_side 0 ?_
    subst hu
    simp [det2]
    ring
  refine ⟨W, ⟨⟨Equiv.refl _, fun t => ⟨hvert t, rfl⟩⟩⟩,
    ⟨fun _ => X.toFoam.facet (polygonMembrane Γ Γ' 0), fun k => ⟨?_, fun t ht => ?_⟩, fun f => ?_⟩,
    fun N => ?_⟩
  · rw [hdots]
    refine Set.mem_iUnion.2 ⟨polygonMembrane Γ Γ' 0, subset_convexHull ℝ _ ⟨2, ?_⟩⟩
    show X.vertex _ 2 = _
    exact (congrFun (hvert _) 2).trans (by rw [polygonVertex_membrane]; rfl)
  · rw [hdots] at ht
    change (C, (1 / 2 : ℝ)) ∈ convexHull ℝ (Set.range (X.vertex t)) at ht
    rw [hvert] at ht
    show X.toFoam.facet t = _
    rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
    · rw [polygonVertex_lower] at ht
      exact absurd (segment_symm ℝ (Γ.head e) (Γ.tail e) ▸ (wall_proj ht).1) (off (.inl e))
    · rw [polygonVertex_upper] at ht
      exact absurd (wall_proj ht).1 (off (.inr e))
    · exact membrane j
  · induction f using Quot.inductionOn with
    | h t =>
      show ((h.foam.facetDecoration h.thickness_membraneFacet D).decoration (h.foam.facet t)).1 =
        ∏ k ∈ Finset.univ.filter (fun _ : Fin dots.length =>
          X.toFoam.facet (polygonMembrane Γ Γ' 0) = X.toFoam.facet t),
          MvPolynomial.esymm (Fin (h.foam.thickness (h.foam.facet t))) ℤ _
      unfold Foam.facetDecoration
      dsimp only
      split_ifs with hf
      · have hg : X.toFoam.facet (polygonMembrane Γ Γ' 0) = X.toFoam.facet t :=
          congrArg (Quot.map id fun _ _ q =>
            (S.toDecoratedFoam.regularAdj_mapVertices τ.injective _ _).2 q) hf.symm
        rw [Finset.filter_true_of_mem fun _ _ => hg]
        have key : ∀ (a : ℕ) (e : a = m),
            (e.symm ▸ D : MvPolynomial.symmetricSubalgebra (Fin a) ℤ).1 =
              ∏ k : Fin dots.length, MvPolynomial.esymm (Fin a) ℤ dots[k].2 := by
          rintro a rfl; exact hD
        have := key (h.foam.thickness h.membraneFacet) h.thickness_membraneFacet
        revert this
        generalize hF : h.foam.facet t = F at hf ⊢
        subst hf
        exact id
      · rw [Finset.filter_false_of_mem fun _ _ (hg : X.toFoam.facet (polygonMembrane Γ Γ' 0) =
            X.toFoam.facet t) => hf
          (congrArg (S.toDecoratedFoam.unmapFacet τ.injective) hg).symm, Finset.prod_empty]
        rfl
  let e : h.foam.Relabelling X.toFoam :=
    { tri := Equiv.refl _, point := τ, shift := fun _ => 0
      injOn := τ.injective.injOn
      vertex_eq := fun t k => by rw [add_zero]; rfl
      next_eq := fun s => by simp only [add_zero]; rfl
      thickness_eq := fun _ => rfl }
  have hnum : ∀ c, W.numerator (e.colouringEquiv N c) = S.numerator c := fun c =>
    e.numerator_colouringEquiv (F := S.toDecoratedFoam) (G := X) (fun f => by
      induction f using Quot.inductionOn with
      | h t => exact (MvPolynomial.rename_id_apply (S.decoration (S.toFoam.facet t)).1).symm) c
  have same : ∀ c t, (e.colouringEquiv N c).pigments t = c.pigments t := fun c t =>
    e.pigments_colouringEquiv c t
  have hb : ∀ c, W.toSlab.bottomPigments (e.colouringEquiv N c) = S.bottomPigments c := fun c => by
    funext i
    rw [W.toSlab.bottomPigments_eq _ (s := (polygonLower Γ Γ' n (i, 0), 0)), same,
      h.bottomPigments_slab D c i]
    · show tail X.vertex _ = _
      rw [show X.vertex = polygonVertex Γ Γ' P C from funext hvert]
      simp [tail, polygonVertex_lower, collarFan]
    · show head X.vertex _ = _
      rw [show X.vertex = polygonVertex Γ Γ' P C from funext hvert]
      simp [head, polygonVertex_lower, collarFan]
  have ht : ∀ c, W.toSlab.topPigments (e.colouringEquiv N c) = S.topPigments c := fun c => by
    funext i
    rw [W.toSlab.topPigments_eq _ (s := (polygonUpper Γ Γ' n (i, 0), 0)), same,
      h.topPigments_slab D c i]
    · show tail X.vertex _ = _
      rw [show X.vertex = polygonVertex Γ Γ' P C from funext hvert]
      simp [tail, polygonVertex_upper, collarFan]
    · show head X.vertex _ = _
      rw [show X.vertex = polygonVertex Γ Γ' P C from funext hvert]
      simp [head, polygonVertex_upper, collarFan]
  have euler : ∀ A, eulerChar X.vertex A = eulerChar h.foam.vertex A := fun A =>
    eulerChar_rename _ τ.injective A
  refine (SlabFoam.colourMatrix_eq_of_arcs (S := S) (S' := W.toSlab) (e.colouringEquiv N) hb ht
    hnum (fun c i => (euler _).trans ?_) (fun c i j => (euler _).trans ?_) id id
    (fun _ _ => rfl) (fun _ _ => rfl) fun c i j => ?_).symm
  · have key : ∀ t, i ∈ (e.colouringEquiv N c).pigments t ↔ i ∈ c.pigments t := fun t =>
      Iff.of_eq (congrArg (i ∈ ·) (same c t))
    exact congrArg (eulerChar h.foam.vertex) (Finset.ext fun t => by
      simp only [Colouring.monochrome]
      refine Iff.trans ((@Finset.mem_filter _ _ (_) _ _).trans
        (and_iff_right (Finset.mem_univ _))) (Iff.trans (key t) ?_)
      exact Iff.symm ((@Finset.mem_filter _ _ (_) _ t).trans (and_iff_right (Finset.mem_univ _))))
  · have key : ∀ t,
        ¬(i ∈ (e.colouringEquiv N c).pigments t ↔ j ∈ (e.colouringEquiv N c).pigments t) ↔
          ¬(i ∈ c.pigments t ↔ j ∈ c.pigments t) := fun t =>
      Iff.of_eq (congrArg (fun A : Finset _ => ¬(i ∈ A ↔ j ∈ A)) (same c t))
    exact congrArg (eulerChar h.foam.vertex) (Finset.ext fun t => by
      simp only [Colouring.bichrome]
      refine Iff.trans ((@Finset.mem_filter _ _ (_) _ _).trans
        (and_iff_right (Finset.mem_univ _))) (Iff.trans (key t) ?_)
      exact Iff.symm ((@Finset.mem_filter _ _ (_) _ t).trans (and_iff_right (Finset.mem_univ _))))
  · have hπ : ∀ t, c.pigments t =
        polygonPigments (S.bottomPigments c) (S.topPigments c) (c.1 h.membraneFacet) n t :=
      congrFun (h.pigments_eq D c)
    refine ⟨_, _, SlabFoam.hasArcs_cycleStep (W := S) (Equiv.refl _) (fun _ => rfl)
        h.flowStep.isFanTriangulation c hπ i j,
      SlabFoam.hasArcs_cycleStep (W := W.toSlab) (Equiv.refl _) hvert
        (lab := polygonLabel Γ Γ' n m)
        ((show W.vertex = polygonVertex Γ Γ' P C from funext hvert) ▸ hC.isFanTriangulation)
        (e.colouringEquiv N c) (fun t => (same c t).trans (hπ t)) i j, ?_⟩
    exact isArcExchange_stepArc h.injective h.three_le (S.isColouring_bottomPigments c)
      (S.isColouring_topPigments c) (h.isPigmentStep D c) ex i j

/-- **The step round a star-shaped cycle.**  If the fan about a point on the inner sides of all
sides is embedded and meets the segments of the two webs only in common corners, a foam without
decorations shaped like it has the colour matrix of the step round the cycle. -/
theorem exists_starFoam (h : IsCycleStep Γ Γ' m P left) (hC : IsFlowStep Γ Γ' m P C)
    (hin : ∀ k, IsInner P left C k)
    (hfan : ∀ i j, convexHull ℝ (Set.range ![P i, P (i + 1), C]) ∩
        convexHull ℝ (Set.range ![P j, P (j + 1), C]) ⊆
      convexHull ℝ (Set.range ![P i, P (i + 1), C] ∩ Set.range ![P j, P (j + 1), C]))
    (hseg : ∀ x j, convexHull ℝ (Set.range ![P j, P (j + 1), C]) ∩
        segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ⊆
      convexHull ℝ (Set.range ![P j, P (j + 1), C] ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x}))
    (ex : HasExits Γ Γ' P) :
    ∃ W : FoamBetween Γ Γ', IsPolygonShaped W P C m ∧ IsUndecorated W ∧
      ∀ N, SlabFoam.colourMatrix N W.toSlab = SlabFoam.colourMatrix N (h.slab 1) := by
  obtain ⟨W, hW, ⟨site, -, hone⟩, hM⟩ :=
    exists_dottedStarFoam h hC hin hfan hseg ex 1 [] (fun k => k.elim0) (by simp)
  exact ⟨W, hW, fun f => Subtype.ext ((hone f).trans (by simp)), hM⟩

end FloerLinks.StarStep
