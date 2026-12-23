/-
Spaces made of polygons in the proofs on surfaces and the official polygonal presentations.
-/
import Canon.Lemmas.Links2.PolygonPresentation.Pasting
import Canon.Lemmas.Links2.PolygonPresentation.Sphere
import Canon.Lemmas.Links2.PolygonPresentation.Surface

/-!
# Polygonal presentations

The classification of surfaces cuts a space into polygons, `Surface.PolygonPresentation X ι`, and
asks nothing at the corners: they may be glued further than the sides require.  An official
polygonal presentation `Published2.PolygonPresentation X` does not allow this, and so its space is a
closed surface.  This is the only difference: the presentations of a closed surface by finitely many
polygons are the same in both senses, with the same Euler number, and other polygons are cut out of
the surface in the proofs exactly when they arise by pasting.

## Main definition

* `Published2.Links.PolygonSurface.official`: the official presentation of a closed surface.

## Main results

* `Published2.Links.PolygonSurface.exists_official_eq`: every official presentation arises.
* `Published2.Links.PolygonSurface.isClosedManifold_iff`: a presentation in the proofs glues the
  corners only where the sides require it exactly when the space is a closed surface.
* `Published2.Links.PolygonSurface.eulerNumber_official`: the Euler number.
* `Published2.Links.PolygonSurface.isPasting_official_transfer`,
  `Published2.Links.PolygonSurface.exists_transfer_eq`: the presentations into other polygons.
-/

open Set Metric Topology unitInterval
open Surface (rim turnParam)
open Published2.PolygonPresentation (Glued sidePoint turnParam_eq_cond)

namespace Published2.Links.PolygonSurface

section Official

variable {X : Type*} [TopologicalSpace X] {ι : Type} (P : Surface.PolygonPresentation X ι)

/-- Corresponding points of glued sides have one image. -/
theorem map_partner (s : P.Side) (t : I) :
    P.map (P.partner s).1 (sidePoint (P.partner s) (cond (!P.flipped s) t (σ t))).2 =
      P.map s.1 (sidePoint s t).2 := by
  have h := P.glue s t t.2
  rw [turnParam_eq_cond] at h
  exact h.symm

/-- A Hausdorff space that is covered by finitely many discs is a quotient of them. -/
theorem isQuotientMap_of_cover [T2Space X] [Finite ι] {m : ι → ℂ → X}
    (hm : ∀ i, ContinuousOn (m i) (closedBall 0 1))
    (hc : ∀ x, ∃ i, ∃ z ∈ closedBall (0 : ℂ) 1, m i z = x) :
    IsQuotientMap fun a : Σ _ : ι, closedBall (0 : ℂ) 1 => m a.1 a.2 := by
  have hm' : Continuous fun a : Σ _ : ι, closedBall (0 : ℂ) 1 => m a.1 a.2 :=
    continuous_sigma fun i => continuousOn_iff_continuous_domRestrict.1 (hm i)
  refine hm'.isClosedMap.isQuotientMap hm' fun x => ?_
  obtain ⟨i, z, hz, rfl⟩ := hc x
  exact ⟨⟨i, z, hz⟩, rfl⟩

/-- Points of a family of discs are equal when they lie in one disc and are equal there. -/
theorem ext_disc {a b : Σ _ : ι, closedBall (0 : ℂ) 1} (h₁ : b.1 = a.1)
    (h₂ : (b.2 : ℂ) = a.2) : a = b := by
  obtain ⟨i, z⟩ := a
  obtain ⟨j, w⟩ := b
  obtain rfl : j = i := h₁
  exact congrArg _ (Subtype.ext h₂.symm)

/-- Points of the polygons with one image are equal, or correspond to each other on glued sides, or
are corners. -/
theorem eq_or_of_map_eq (a b : Σ _ : ι, closedBall (0 : ℂ) 1) (h : P.map a.1 a.2 = P.map b.1 b.2) :
    a = b ∨ Glued P.partner (fun s => !P.flipped s) a b ∨
      ∃ s s' : P.Side, a = sidePoint s 0 ∧ b = sidePoint s' 0 := by
  have hside : ∀ (s : P.Side) (t : I) (b : Σ _ : ι, closedBall (0 : ℂ) 1), ¬(t = 0 ∨ t = 1) →
      P.map b.1 b.2 = P.map s.1 (sidePoint s t).2 →
      b = sidePoint s t ∨ b = sidePoint (P.partner s) (cond (!P.flipped s) t (σ t)) := by
    intro s t b ht h
    have ht' : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.2 fun h => ht (Or.inl h),
        unitInterval.lt_one_iff_ne_one.2 fun h => ht (Or.inr h)⟩
    refine (P.side_inj s t ht' b.1 b.2 b.2.2 h).imp (fun h => (ext_disc h.1 h.2).symm)
      fun h => (ext_disc h.1 (h.2.trans ?_)).symm
    rw [turnParam_eq_cond]
    rfl
  have hn : ∀ i, P.sides i ≠ 0 := fun i => by have := P.two_le i; omega
  rcases (mem_closedBall_zero_iff.1 a.2.2).lt_or_eq with ha | ha
  · obtain ⟨h₁, h₂⟩ := P.interior_inj a.1 a.2 (mem_ball_zero_iff.2 ha) b.1 b.2 b.2.2 h.symm
    exact Or.inl (ext_disc h₁ h₂)
  rcases (mem_closedBall_zero_iff.1 b.2.2).lt_or_eq with hb | hb
  · obtain ⟨h₁, h₂⟩ := P.interior_inj b.1 b.2 (mem_ball_zero_iff.2 hb) a.1 a.2 a.2.2 h
    exact Or.inl (ext_disc h₁ h₂).symm
  obtain ⟨s, t, rfl⟩ := PolygonPresentation.exists_sidePoint_eq (hn a.1) ha
  obtain ⟨s', t', rfl⟩ := PolygonPresentation.exists_sidePoint_eq (hn b.1) hb
  by_cases ht : t = 0 ∨ t = 1
  · by_cases ht' : t' = 0 ∨ t' = 1
    · obtain ⟨q, hq⟩ := PolygonPresentation.exists_eq_corner s ht
      obtain ⟨q', hq'⟩ := PolygonPresentation.exists_eq_corner s' ht'
      exact Or.inr (Or.inr ⟨q, q', hq, hq'⟩)
    · refine (hside s' t' _ ht' h).imp id fun h => Or.inl ⟨_, _, h, ?_⟩
      rw [P.partner_partner]
      cases h : P.flipped s' <;> simp [P.flipped_partner, h]
  · exact (hside s t _ ht h.symm).imp Eq.symm fun h => Or.inl ⟨s, t, rfl, h⟩

/-- On a closed surface points of the polygons have one image exactly when the gluing of the sides
makes them one point. -/
theorem map_eq_map_iff [Finite ι] (hX : TopManifold.IsClosedManifold 2 X)
    (a b : Σ _ : ι, closedBall (0 : ℂ) 1) : P.map a.1 a.2 = P.map b.1 b.2 ↔
      Relation.EqvGen (Glued P.partner fun s => !P.flipped s) a b := by
  have := hX.t2Space
  have hq := isQuotientMap_of_cover P.continuousOn P.cover
  exact PolygonPresentation.eq_iff_eqvGen_glued (isNonseparating_of_isClosedManifold hX)
    hq.continuous hq.surjective (map_partner P) (eq_or_of_map_eq P) a b

/-- A presentation of a closed surface by finitely many polygons in the proofs, as an official
polygonal presentation. -/
noncomputable def official [Finite ι] (hX : TopManifold.IsClosedManifold 2 X) :
    Published2.PolygonPresentation X where
  Face := ι
  finite_face := inferInstance
  numSides := P.sides
  two_le_numSides := P.two_le
  pair := P.partner
  pair_pair := P.partner_partner
  pair_ne := P.partner_ne
  isParallel s := !P.flipped s
  isParallel_pair s := by rw [P.flipped_partner]
  map a := P.map a.1 a.2
  isQuotientMap_map :=
    have := hX.t2Space
    isQuotientMap_of_cover P.continuousOn P.cover
  map_eq_map_iff := map_eq_map_iff P hX

/-- The Euler number of a presentation in the proofs is the official one. -/
theorem eulerNumber_official [Fintype ι] (hX : TopManifold.IsClosedManifold 2 X) :
    (official P hX).eulerNumber = P.eulerNumber := by
  have h : Nat.card (Σ i, Fin (P.sides i)) = ∑ i, P.sides i := by simp
  change ((range fun s : P.Side => P.point s 0).ncard : ℤ) -
    (Nat.card (Σ i, Fin (P.sides i)) / 2 : ℕ) + Nat.card ι = _
  rw [h, Nat.card_eq_fintype_card, Int.natCast_div]
  rfl

/-- Every official polygonal presentation is one of the proofs. -/
theorem exists_official_eq (Q : Published2.PolygonPresentation X) :
    ∃ (ι : Type) (_ : Finite ι) (P : Surface.PolygonPresentation X ι),
      official P Q.isClosedManifold = Q := by
  refine ⟨Q.Face, Q.finite_face, Q.toSurface, ?_⟩
  have h₁ : (fun s => !!Q.isParallel s) = Q.isParallel := funext fun s => Bool.not_not _
  have h₂ : (fun a : Σ _ : Q.Face, closedBall (0 : ℂ) 1 => Q.discMap a.1 a.2) = Q.map :=
    funext Q.discMap_coe
  simp only [official, PolygonPresentation.toSurface, h₁, h₂]

/-- On a Hausdorff space made of finitely many polygons the corners are glued only where the sides
require it exactly when the space is a closed surface. -/
theorem isClosedManifold_iff [T2Space X] [Finite ι] : TopManifold.IsClosedManifold 2 X ↔
    ∀ s s' : P.Side, P.point s 0 = P.point s' 0 →
      Relation.EqvGen (Glued P.partner fun s => !P.flipped s) (sidePoint s 0) (sidePoint s' 0) := by
  refine ⟨fun hX s s' h => (map_eq_map_iff P hX (sidePoint s 0) (sidePoint s' 0)).1 h,
    fun h => ?_⟩
  refine PolygonPresentation.isClosedManifold
    { Face := ι
      finite_face := inferInstance
      numSides := P.sides
      two_le_numSides := P.two_le
      pair := P.partner
      pair_pair := P.partner_partner
      pair_ne := P.partner_ne
      isParallel := fun s => !P.flipped s
      isParallel_pair := fun s => by rw [P.flipped_partner]
      map := fun a => P.map a.1 a.2
      isQuotientMap_map := isQuotientMap_of_cover P.continuousOn P.cover
      map_eq_map_iff := fun a b => ⟨fun hab => ?_, fun hab => ?_⟩ }
  · rcases eq_or_of_map_eq P a b hab with rfl | hab' | ⟨s, s', rfl, rfl⟩
    · exact .refl a
    · exact .rel a b hab'
    · exact h s s' hab
  · exact PolygonPresentation.map_eq_of_eqvGen
      (f := fun a : Σ _ : ι, closedBall (0 : ℂ) 1 => P.map a.1 a.2) (map_partner P) hab

end Official

section Transfer

variable {X : Type*} [TopologicalSpace X] {ι κ : Type} [Finite ι] [Finite κ]
  (P : Surface.PolygonPresentation X ι) (hX : TopManifold.IsClosedManifold 2 X)
  (sides' : κ → ℕ) (two_le' : ∀ i, 2 ≤ sides' i) (map' : κ → ℂ → X)
  (continuousOn' : ∀ i, ContinuousOn (map' i) (closedBall 0 1))
  (cover' : ∀ x, ∃ i, ∃ z ∈ closedBall (0 : ℂ) 1, map' i z = x)
  (interior_inj' : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
    map' j w = map' i z → j = i ∧ w = z)
  (side : (Σ i, Fin (sides' i)) ↪ P.Side) (ε : (Σ i, Fin (sides' i)) → Bool)
  (hside : ∀ s, ∃ r, side r = P.partner (side s))
  (hpoint : ∀ s : Σ i, Fin (sides' i), ∀ t ∈ Icc (0 : ℝ) 1,
    map' s.1 (rim (sides' s.1) (s.2 + t)) = P.point (side s) (turnParam (ε s) t))

/-- The presentation into other polygons in the proofs arises from the old one by pasting. -/
theorem isPasting_official_transfer : (official P hX).IsPasting
    (official (P.transfer sides' two_le' map' continuousOn' cover' interior_inj' side ε hside
      hpoint) hX) := fun s => by
  refine ⟨side s, !ε s, fun t => ?_⟩
  have h := hpoint s t t.2
  rw [turnParam_eq_cond] at h
  exact h

omit [Finite κ] in
/-- The gluing of the sides of a presentation is determined by its polygons. -/
theorem flipped_eq_of_point {Q : Surface.PolygonPresentation X κ} (s : Q.Side) {b : Bool}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Q.point s t = Q.point (Q.partner s) (turnParam b t)) :
    b = Q.flipped s := by
  have ht : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht' := Ioo_subset_Icc_self ht
  rcases Q.point_eq_point (Surface.turnParam_mem_Ioo.2 ht) (Surface.turnParam_mem_Icc.2 ht')
    ((h _ ht').symm.trans (Q.point_partner s ht')) with ⟨-, h⟩ | ⟨h, -⟩
  · revert h
    cases b <;> cases Q.flipped s <;> norm_num [turnParam]
  · exact absurd h.symm (Q.partner_ne _)

/-- Every presentation in the proofs that arises from another one by pasting is obtained from it by
going over to other polygons. -/
theorem exists_transfer_eq (Q : Surface.PolygonPresentation X κ)
    (h : (official P hX).IsPasting (official Q hX)) :
    ∃ side ε hside hpoint, P.transfer Q.sides Q.two_le Q.map Q.continuousOn Q.cover Q.interior_inj
      side ε hside hpoint = Q := by
  obtain ⟨side, b, hinj, hp, hm⟩ := h.exists_side
  have hside (s : Q.Side) : ∃ r, side r = P.partner (side s) := ⟨Q.partner s, hp s⟩
  have hpoint (s : Q.Side) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Q.point s t = P.point (side s) (turnParam (!b s) t) := by
    lift t to I using ht
    rw [turnParam_eq_cond, Bool.not_not]
    exact hm s t
  refine ⟨⟨side, hinj⟩, fun s => !b s, hside, hpoint, ?_⟩
  have h₁ (s) : (hside s).choose = Q.partner s := hinj ((hside s).choose_spec.trans (hp s).symm)
  have h₂ (s) := flipped_eq_of_point (Q := Q) s fun t ht => ((P.transfer Q.sides Q.two_le Q.map
    Q.continuousOn Q.cover Q.interior_inj ⟨side, hinj⟩ (fun s => !b s) hside hpoint).point_partner s
      ht).trans (congrArg (Q.point · _) (h₁ s))
  obtain ⟨sd, tl, m, co, pa, pp, pn, fl, gl, cv, ii, si⟩ := Q
  simp only [Surface.PolygonPresentation.transfer, Surface.PolygonPresentation.mk.injEq, heq_eq_eq,
    true_and]
  exact ⟨funext h₁, funext h₂⟩

end Transfer

end Published2.Links.PolygonSurface
