/-
The surface of a combinatorial map of genus zero is a sphere.
-/
import Canon.Lemmas.Checks.FoamSurfaces.TriangleDisc
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion
import Canon.Lemmas.CombinatorialMap.Truncation
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Cells
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Surface.PolygonSurface.Fold

/-!
# Maps of genus zero are drawn on the sphere

The surface of a combinatorial map is glued from triangles along their sides.  Their number, with
the numbers of sides and of corners, gives the Euler number of the map, and a connected surface made
of polygons with Euler number two is a sphere.

## Main results

* `FurtherTheory.MapSurface.nonempty_homeomorph_sphere`: the surface of a map of genus zero.
-/

open Checks.TriangleSurface CombinatorialMapB Equiv Equiv.Perm Metric Set Topology

namespace FurtherTheory.MapSurface

variable {Dart Vertex Edge Face : Type*} [Finite Dart] (P : CombinatorialMapB Dart Vertex Edge Face)

/-- The side of a triangle to which a side is glued. -/
def opposite (s : Dart × Fin 3) : Dart × Fin 3 :=
  ![(P.flip s.1, 0), ((P.rot⁻¹ * P.flip) s.1, 2), ((P.rot⁻¹ * P.flip)⁻¹ s.1, 1)] s.2

/-- Gluing is an involution. -/
theorem opposite_opposite (s : Dart × Fin 3) : opposite P (opposite P s) = s := by
  obtain ⟨d, k⟩ := s
  fin_cases k
  · exact Prod.ext (P.flip_flip d) rfl
  · exact Prod.ext ((P.rot⁻¹ * P.flip).symm_apply_apply d) rfl
  · exact Prod.ext ((P.rot⁻¹ * P.flip).apply_symm_apply d) rfl

/-- No side is glued to itself. -/
theorem opposite_ne (s : Dart × Fin 3) : opposite P s ≠ s := by
  obtain ⟨d, k⟩ := s
  intro h
  fin_cases k
  · exact P.flip_ne d (congrArg Prod.fst h)
  · exact absurd (congrArg Prod.snd h) (by decide : (2 : Fin 3) ≠ 1)
  · exact absurd (congrArg Prod.snd h) (by decide : (1 : Fin 3) ≠ 2)

variable {P} {d d' : Dart} {k : Fin 3} {t : ℝ} {x y : stdSimplex ℝ (Fin 3)}

/-- Sides are glued with their directions reversed. -/
theorem point_opposite (hx : ⇑x = sideCoords k t)
    (hy : ⇑y = sideCoords (opposite P (d, k)).2 (1 - t)) :
    point P d x = point P (opposite P (d, k)).1 y := by
  fin_cases k
  · exact point_flip P (by simp [hx, sideCoords]) (forall_swap_iff.2
      ⟨by simp [hx, hy, sideCoords, opposite], by simp [hx, hy, sideCoords, opposite],
        by simp [hx, hy, sideCoords, opposite]⟩)
  · exact point_next P (by simp [hx, sideCoords]) (forall_swap_iff.2
      ⟨by simp [hx, hy, sideCoords, opposite], by simp [hx, hy, sideCoords, opposite],
        by simp [hx, hy, sideCoords, opposite]⟩)
  · have h := point_next P (d := (P.rot⁻¹ * P.flip)⁻¹ d) (x := y) (y := x)
      (by simp [hy, sideCoords, opposite]) (forall_swap_iff.2
        ⟨by simp [hx, hy, sideCoords, opposite], by simp [hx, hy, sideCoords, opposite],
          by simp [hx, hy, sideCoords, opposite]⟩)
    rw [show (P.rot⁻¹ * P.flip) ((P.rot⁻¹ * P.flip)⁻¹ d) = d from
      (P.rot⁻¹ * P.flip).apply_symm_apply d] at h
    exact h.symm

/-- An inner point of a side is glued only to a point of the opposite side. -/
theorem eq_of_point_eq_side (ht : t ∈ Ioo (0 : ℝ) 1) (hx : ⇑x = sideCoords k t)
    (he : point P d' y = point P d x) : (d' = d ∧ y = x) ∨
      (d' = (opposite P (d, k)).1 ∧ ⇑y = sideCoords (opposite P (d, k)).2 (1 - t)) := by
  obtain ⟨ht0, ht1⟩ := ht
  have hlt (i : Fin 3) : x i < 1 := by
    rw [hx]
    fin_cases k <;> fin_cases i <;> simp [sideCoords] <;> linarith
  rcases point_eq_point_iff.1 he.symm with ⟨rfl, rfl⟩ | ⟨h, -⟩ | ⟨_, ⟨h, -⟩ | ⟨h, -⟩, -⟩ | ⟨hy, h⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact absurd h (hlt 2).ne
  · exact absurd h (hlt 0).ne
  · exact absurd h (hlt 1).ne
  · have h1t : 1 - t ≠ 0 := sub_ne_zero.2 ht1.ne'
    rw [forall_swap_iff, hx] at hy
    rw [hx] at h
    have hd : d' = (opposite P (d, k)).1 := by
      rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · fin_cases k
        · rfl
        all_goals simp [sideCoords, ht0.ne', h1t] at h
      · fin_cases k
        · simp [sideCoords, h1t] at h
        · rfl
        · simp [sideCoords, ht0.ne'] at h
      · rw [hy.1] at h
        fin_cases k
        · simp [sideCoords, ht0.ne'] at h
        · simp [sideCoords, h1t] at h
        · exact ((P.rot⁻¹ * P.flip).symm_apply_apply d').symm
    refine .inr ⟨hd, funext (Fin.forall_fin_succ.2 ⟨hy.1.trans ?_, Fin.forall_fin_two.2
      ⟨hy.2.1.trans ?_, hy.2.2.trans ?_⟩⟩)⟩
    all_goals fin_cases k <;> simp [sideCoords, opposite]

variable (P) in
/-- **The surface as a space made of triangles**, numbered by the darts. -/
theorem exists_presentation :
    ∃ (R : Surface.PolygonPresentation (Surface P) (Fin (Nat.card Dart)))
      (e : Fin (Nat.card Dart) ≃ Dart), (∀ i, R.sides i = 3) ∧
      (∀ i j, e j = P.flip (e i) ∨ e j = (P.rot⁻¹ * P.flip) (e i) → R.Adjacent i j) ∧
      R.vertexSet = range fun s : Dart × Fin 3 => point P s.1 (stdSimplex.vertex s.2) := by
  obtain ⟨D, hmem, hcont, hinj, hsurj, hpos, hrim⟩ := exists_triangle_disc
  set e : Fin (Nat.card Dart) ≃ Dart := (Finite.equivFin Dart).symm
  let q : ℂ → stdSimplex ℝ (Fin 3) := fun z => ⟨D z, hmem z⟩
  have hq : ContinuousOn q (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _)
  have hqi : InjOn q (closedBall 0 1) := fun z hz w hw h => hinj hz hw (congrArg Subtype.val h)
  have hqrim (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ⇑(q (Surface.rim 3 ((k : ℕ) + t))) = sideCoords k t := hrim k t ht
  have hflip {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let R : Surface.PolygonPresentation (Surface P) (Fin (Nat.card Dart)) :=
    { sides := fun _ => 3
      two_le := fun _ => by norm_num
      map := fun i z => point P (e i) (q z)
      continuousOn := fun i => (continuous_point P _).comp_continuousOn hq
      partner := fun s => ⟨e.symm (opposite P (e s.1, s.2)).1, (opposite P (e s.1, s.2)).2⟩
      partner_partner := fun ⟨i, k⟩ => by
        simp only [e.apply_symm_apply, Prod.mk.eta, opposite_opposite, e.symm_apply_apply]
      partner_ne := fun ⟨i, k⟩ h => opposite_ne P (e i, k) (by
        obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
        exact Prod.ext (e.symm_apply_eq.1 h₁) (eq_of_heq h₂))
      flipped := fun _ => true
      glue := fun ⟨i, k⟩ t ht => by
        simp only [e.apply_symm_apply]
        exact point_opposite (hqrim k ht) (hqrim _ (hflip ht))
      cover := fun b => by
        obtain ⟨d, x, rfl⟩ := exists_point_eq b
        obtain ⟨z, hz, hx⟩ := hsurj x.2
        exact ⟨e.symm d, z, hz, by rw [e.apply_symm_apply, show q z = x from Subtype.ext hx]⟩
      interior_inj := fun i z hz j w hw h => by
        have hp : ∀ k, 0 < q z k := (hpos z (ball_subset_closedBall hz)).2 (mem_ball_zero_iff.1 hz)
        have hsum := sum_coord (q z)
        rcases point_eq_point_iff.1 h.symm with ⟨h₁, h₂⟩ | ⟨h, -⟩ | ⟨_, ⟨h, -⟩ | ⟨h, -⟩, -⟩ |
          ⟨hy, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
        · exact ⟨(e.injective h₁).symm, (hqi (ball_subset_closedBall hz) hw h₂).symm⟩
        · linarith [hp 0, hp 1]
        · linarith [hp 1, hp 2]
        · linarith [hp 0, hp 2]
        · exact absurd h (hp 2).ne'
        · exact absurd h (hp 0).ne'
        · exact absurd ((forall_swap_iff.1 hy).1.symm.trans h) (hp 1).ne'
      side_inj := fun ⟨i, k⟩ t ht j w hw h => by
        rcases eq_of_point_eq_side ht (hqrim k (Ioo_subset_Icc_self ht)) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact .inl ⟨e.injective h₁, hqi hw (Surface.rim_mem_closedBall _ _) h₂⟩
        · refine .inr ⟨e.eq_symm_apply.2 h₁, hqi hw (Surface.rim_mem_closedBall _ _) ?_⟩
          exact DFunLike.coe_injective (h₂.trans (hqrim _ (hflip (Ioo_subset_Icc_self ht))).symm) }
  refine ⟨R, e, fun _ => rfl, fun i j h => ?_, ?_⟩
  · rcases h with h | h
    · exact ⟨⟨i, (0 : Fin 3)⟩, rfl, e.symm_apply_eq.2 h.symm⟩
    · exact ⟨⟨i, (1 : Fin 3)⟩, rfl, e.symm_apply_eq.2 h.symm⟩
  · have hR (i : Fin (Nat.card Dart)) (k : Fin 3) :
        R.point ⟨i, k⟩ 0 = point P (e i) (stdSimplex.vertex k) := by
      refine congrArg (point P (e i)) (DFunLike.coe_injective ?_)
      rw [hqrim k ⟨le_rfl, zero_le_one⟩]
      simp [sideCoords]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨i, k⟩, rfl⟩
      exact ⟨(e i, k), (hR i k).symm⟩
    · rintro _ ⟨⟨d, k⟩, rfl⟩
      exact ⟨⟨e.symm d, k⟩, (hR _ k).trans (by rw [e.apply_symm_apply])⟩

/-- The corners of the triangles are the vertices and the centres of the faces. -/
theorem ncard_range_corners : (range fun s : Dart × Fin 3 =>
    point P s.1 (stdSimplex.vertex s.2)).ncard = Nat.card Vertex + Nat.card Face := by
  have : Finite Vertex := .of_surjective _ P.vert_surjective
  have : Finite Face := .of_surjective _ P.face_surjective
  let c : Face → Surface P := fun F =>
    point P (Function.surjInv P.face_surjective F) (stdSimplex.vertex 2)
  have hc (d : Dart) : c (P.face d) = point P d (stdSimplex.vertex 2) :=
    point_eq_point_iff.2 (.inr (.inl ⟨by simp, by simp, Function.surjInv_eq P.face_surjective _⟩))
  have hmem (F : Face) : c F ∈ openFace P F :=
    ⟨_, _, Function.surjInv_eq P.face_surjective F, by simp, rfl⟩
  have hinj : Function.Injective (Sum.elim (vertex P) c) := by
    refine (vertex_injective P).sumElim (fun F F' h => ?_) fun v F h => ?_
    · by_contra hne
      exact Set.disjoint_left.1 (disjoint_openFace P hne) (hmem F) (h ▸ hmem F')
    · exact vertex_notMem_openFace P v F (h ▸ hmem F)
  rw [← Nat.card_sum, ← Nat.card_range_of_injective hinj, Nat.card_coe_set_eq]
  congr 1
  rw [Sum.elim_range]
  apply subset_antisymm
  · rintro _ ⟨⟨d, k⟩, rfl⟩
    fin_cases k
    · exact .inl ⟨_, vertex_vert P d⟩
    · exact .inl ⟨_, (point_eq_vertex_iff.2 (.inr ⟨by simp, rfl⟩)).symm⟩
    · exact .inr ⟨_, hc d⟩
  · rintro _ (⟨v, rfl⟩ | ⟨F, rfl⟩)
    · exact ⟨(_, 0), rfl⟩
    · exact ⟨(_, 2), rfl⟩

variable (P) in
/-- The cycles of the flip are the edges. -/
theorem numOrbits_flip : numOrbits {P.flip} = Nat.card Edge := by
  refine numOrbits_singleton_eq_card_of_classifier _ P.edge
    (fun d => (P.edge_eq_iff _ _).2 (.inr (P.flip_flip d).symm)) P.edge_surjective fun d d' h => ?_
  rcases (P.edge_eq_iff _ _).1 h with rfl | rfl
  exacts [.refl _ _, sameCycle_apply_right.2 (.refl _ _)]

variable (P) in
include P in
/-- Every edge has two darts. -/
theorem card_dart : Nat.card Dart = 2 * Nat.card Edge := by
  classical
  have := Fintype.ofFinite Dart
  rw [Nat.card_eq_fintype_card, ← numOrbits_flip P,
    two_mul_numOrbits_involution P.flip P.flip_flip P.flip_ne]

/-- **The surface of a map of genus zero is a sphere.** -/
theorem nonempty_homeomorph_sphere_of_hasGenus (hP : P.HasGenus 0) :
    Nonempty (Surface P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨R, e, hsides, hadj, hvert⟩ := exists_presentation P
  obtain ⟨⟨d₀⟩, hconn, heuler⟩ := hP
  have hflip (d : Dart) : R.Adjacent (e.symm d) (e.symm (P.flip d)) :=
    hadj _ _ (.inl (by simp only [e.apply_symm_apply]))
  have hrot (d : Dart) : R.Adjacent (e.symm (P.flip (P.rot d))) (e.symm d) :=
    hadj _ _ (.inr (by simp [P.flip_flip]))
  have hsymm : Std.Symm R.Adjacent := ⟨fun _ _ h => h.symm⟩
  have hrel (s) (hs : s ∈ Subgroup.closure {P.rot, P.flip}) :
      ∀ d, Relation.ReflTransGen R.Adjacent (e.symm d) (e.symm (s d)) := by
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      intro d
      rcases hs with rfl | rfl
      · exact .head (hrot d).symm (.single (hflip _).symm)
      · exact .single (hflip d)
    | one => exact fun d => .refl
    | mul s t _ _ hs ht => exact fun d => (ht d).trans (hs _)
    | inv s _ hs =>
      intro d
      have := hs (s⁻¹ d)
      rw [show s (s⁻¹ d) = d from s.apply_symm_apply d] at this
      exact (Relation.ReflTransGen.stdSymm (r := R.Adjacent)).symm _ _ this
  refine R.nonempty_homeomorph_sphere_of_eulerNumber_eq_two ⟨⟨e.symm d₀⟩, fun i j => ?_⟩ ?_
  · obtain ⟨s, hs, h⟩ := hconn (e i) (e j)
    simpa only [h, e.symm_apply_apply] using hrel s hs (e i)
  · have hE := card_dart P
    rw [Surface.PolygonPresentation.eulerNumber, hvert, ncard_range_corners,
      Finset.sum_congr rfl fun i _ => hsides i]
    simp
    omega

/-- A connected map whose permutations have genus zero is a cell decomposition of the sphere. -/
theorem hasGenus_zero_of_isGenusZero [Nonempty Dart] (h : IsGenusZero P.rot P.flip)
    (hc : SameCycle.setoid P.rot ⊔ SameCycle.setoid P.flip = ⊤) : P.HasGenus 0 := by
  refine ⟨‹_›, fun d d' => ?_, ?_⟩
  · have hd : (SameCycle.setoid P.rot ⊔ SameCycle.setoid P.flip) d' d := hc ▸ trivial
    rw [← orbitRel_closure_pair, MulAction.orbitRel_apply] at hd
    obtain ⟨⟨s, hs⟩, h⟩ := hd
    exact ⟨s, hs, h⟩
  · have hV : numOrbits {P.rot} = Nat.card Vertex :=
      numOrbits_singleton_eq_card_of_classifier _ P.vert
        (fun d => (P.vert_eq_iff _ _).2 (sameCycle_apply_left.2 (.refl _ _))) P.vert_surjective
        fun d d' => (P.vert_eq_iff d d').1
    have hF : numOrbits {P.rot * P.flip} = Nat.card Face := by
      have hinv : P.flip * P.rot = (P.rot⁻¹ * P.flip)⁻¹ := by
        rw [mul_inv_rev, inv_inv, show P.flip⁻¹ = P.flip from Equiv.ext fun d =>
          P.flip.symm_apply_eq.2 (P.flip_flip d).symm]
      rw [numOrbits_mul_comm, hinv, numOrbits_congr (S' := {P.rot⁻¹ * P.flip})
        (by rw [← inv_singleton, Subgroup.closure_inv])]
      exact numOrbits_singleton_eq_card_of_classifier _ P.face
        (fun d => (P.face_eq_iff _ _).2 (sameCycle_apply_left.2 (.refl _ _))) P.face_surjective
        fun d d' => (P.face_eq_iff d d').1
    have h1 : Nat.card (Quotient (⊤ : Setoid Dart)) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => by
        induction a using Quotient.ind
        induction b using Quotient.ind
        exact Quotient.sound trivial⟩, ⟨Quotient.mk _ (Classical.arbitrary Dart)⟩⟩
    rw [IsGenusZero, hV, numOrbits_flip, hF, numOrbits_pair, hc, h1, card_dart P] at h
    push_cast
    omega

/-- The surface of the medial map of a connected map of genus zero is a sphere. -/
theorem nonempty_homeomorph_sphere {IdealEdge ShadedFace IdealVertex WhiteFace : Type*}
    [Finite IdealEdge] [Nonempty IdealEdge]
    {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}
    (hQ : IsGenusZero Q.rot Q.flip) (hc : SameCycle.setoid Q.rot ⊔ SameCycle.setoid Q.flip = ⊤) :
    Nonempty (Surface (medialMap Q) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine nonempty_homeomorph_sphere_of_hasGenus (hasGenus_zero_of_isGenusZero
    (isGenusZero_medialMap Q hQ) (eq_top_iff.2 ?_))
  set R := SameCycle.setoid (medialMap Q).rot ⊔ SameCycle.setoid (medialMap Q).flip
  have hrot (x : IdealEdge × Bool) : R ((medialMap Q).rot x) x :=
    (le_sup_left : SameCycle.setoid (medialMap Q).rot ≤ R) (sameCycle_apply_left.2 (.refl _ _))
  have hflip (x : IdealEdge × Bool) : R ((medialMap Q).flip x) x :=
    (le_sup_right : SameCycle.setoid (medialMap Q).flip ≤ R) (sameCycle_apply_left.2 (.refl _ _))
  let S : Setoid IdealEdge := R.comap (·, false)
  have hS (d : IdealEdge) : S (Q.rot d) d := by
    have := hrot (Q.rot d, false)
    rw [show (medialMap Q).rot (Q.rot d, false) = (d, true) from
      Prod.ext (Q.rot.symm_apply_apply d) rfl] at this
    exact R.trans (R.symm this) (hflip (d, false))
  have htop : ⊤ ≤ S := hc ▸ sup_le (sameCycle_setoid_le_of_step _ S fun d => S.symm (hS d))
    (sameCycle_setoid_le_of_step _ S fun d => by
      obtain ⟨d, rfl⟩ := Q.rot.surjective d
      exact S.symm (R.trans (hrot (d, true)) (R.trans (hflip (d, false)) (S.symm (hS d)))))
  have hx (x : IdealEdge × Bool) : R x (x.1, false) := by
    obtain ⟨d, _ | _⟩ := x
    exacts [R.refl _, hflip (d, false)]
  exact fun x y _ => R.trans (hx x) (R.trans (htop trivial) (R.symm (hx y)))

end FurtherTheory.MapSurface
