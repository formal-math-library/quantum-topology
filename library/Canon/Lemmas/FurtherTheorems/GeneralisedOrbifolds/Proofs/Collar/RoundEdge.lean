/-
Retractions that walk round an edge of a triangulated bordism.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.RetractWalk
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.ColouredSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights.EdgeStar

/-!
# Retractions that walk round an edge

The tetrahedra at an edge of a triangulated bordism follow each other round the edge.  The walk
round the edge goes up along the lines dual to the triangles, but down along those of the triangles
whose longest edge this is.  Let the colours of the triangles at the edge be retracts of bigger
ones.  If every coupon at the edge, composed with the idempotent of the face where the walk enters,
is the small one extended by zero, then the small and the big colours give one map, as soon as the
walk has a place to begin: a free face, or a coupon that absorbs the idempotent of the face where
the walk leaves.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.leaves`: the direction of the walk round an edge.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.existsUnique_leaves`: the walk enters and leaves every
  tetrahedron at the edge by one face.
* `FurtherTheorems.GeneralisedOrbifolds.exists_rank_edge`: ranks along the walk.
* `FurtherTheorems.GeneralisedOrbifolds.isGraphMap_facesData_iff`: the small and the big colours give
  one map.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **Ranks along a connected finite path or cycle** with a place where it may begin. -/
theorem exists_rank_of_next {α : Type*} [Finite α] {next : α → α → Prop} {free P : α → Prop}
    (hprev : ∀ b, free b ∨ ∃ a, next a b)
    (hnext : ∀ a b b', next a b → next a b' → b = b')
    (hconn : ∀ s : Set α, s.Nonempty → (∀ a b, next a b → (a ∈ s ↔ b ∈ s)) → s = Set.univ)
    (hP : ∃ a, P a ∨ free a ∨ ∀ b, ¬ next a b) :
    ∃ rank : α → ℕ, ∀ b, free b ∨ ∃ a, next a b ∧ (rank a < rank b ∨ P a) := by
  let R (n : ℕ) : α → Prop := Nat.rec (motive := fun _ => α → Prop)
    (fun b => free b ∨ ∃ a, next a b ∧ P a) (fun _ R b => ∃ a, next a b ∧ R a) n
  have hR : ∀ b, ∃ n, R n b := by
    by_contra! h
    obtain ⟨b₀, hb₀⟩ := h
    let B : Set α := {b | ∀ n, ¬ R n b}
    have hB (b : B) : ∃ a : B, next a b := by
      obtain h | ⟨a, hab⟩ := hprev b
      · exact absurd (Or.inl h) (b.2 0)
      · exact ⟨⟨a, fun n hn => b.2 (n + 1) ⟨a, hab, hn⟩⟩, hab⟩
    choose f hf using hB
    have hsurj : Function.Surjective f := Finite.surjective_of_injective fun b b' h =>
      Subtype.ext (hnext _ _ _ (hf b) (h ▸ hf b'))
    have hB' : B = Set.univ := hconn B ⟨b₀, hb₀⟩ fun a b hab =>
      ⟨fun ha => by
        obtain ⟨b', hb'⟩ := hsurj ⟨a, ha⟩
        have := hf b'
        rw [hb'] at this
        exact hnext _ _ _ hab this ▸ b'.2, fun hb n hn => hb (n + 1) ⟨a, hab, hn⟩⟩
    obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb⟩ := hsurj ⟨a, hB' ▸ Set.mem_univ a⟩
    have hab := hf b
    rw [hb] at hab
    obtain ha | ha | ha := ha
    exacts [b.2 0 (Or.inr ⟨a, hab, ha⟩), (hB' ▸ Set.mem_univ a : a ∈ B) 0 (Or.inl ha), ha _ hab]
  classical
  let rank (b : α) : ℕ := Nat.find (hR b)
  refine ⟨rank, fun b => ?_⟩
  have h : R (rank b) b := Nat.find_spec (hR b)
  rcases hn : rank b with _ | n
  · rw [hn] at h
    exact h.imp_right fun ⟨a, hab, ha⟩ => ⟨a, hab, Or.inr ha⟩
  · rw [hn] at h
    obtain ⟨a, hab, ha⟩ := h
    exact Or.inr ⟨a, hab, Or.inl (Nat.lt_succ_of_le (Nat.find_min' (hR a) ha))⟩

section Edge

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ') (e : t.toTriangulation.Simplex 1)

/-- Whether the walk round the edge `e` leaves the tetrahedron `x.1` by the face `x.2`: it goes up
along the line of a triangle, but down if `e` is the longest edge of this triangle. -/
def leaves (x : Fin (orbifoldSystem t).card × Fin 4) : Bool :=
  (orbifoldSystem t).outgoing x != decide (((orbifoldTet t x.1).face x.2.rev).face 1 = e)

variable {t e}

/-- The walk leaves one of two glued faces and enters the other. -/
theorem leaves_mate {x y : Fin (orbifoldSystem t).card × Fin 4}
    (h : (orbifoldSystem t).mate x = some y) : leaves t e x = !leaves t e y := by
  rw [leaves, leaves, TetraSystem.outgoing_mate _ h, ((mate_orbifoldSystem t x y).1 h).2]
  cases (orbifoldSystem t).outgoing y <;> simp

/-- The edges of a tetrahedron. -/
theorem exists_edge_eq {s : t.toTriangulation.Simplex 3} (hs : e.1 ⊆ s.1) :
    ∃ i j, ∃ h : i < j, s.edge i j h = e := by
  obtain ⟨i, j, h, he⟩ := exists_pair_of_subset hs e.2.2
  exact ⟨i, j, h, Subtype.ext he⟩

/-- The faces of a tetrahedron at one of its edges. -/
theorem edge_subset_face_iff {s : t.toTriangulation.Simplex 3} {i j : Fin 4} (h : i < j)
    (l : Fin 4) : (s.edge i j h).1 ⊆ (s.face l).1 ↔ l ≠ i ∧ l ≠ j := by
  simp only [TriangulationB.Simplex.edge, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    TriangulationB.Simplex.face, Finset.mem_erase, ne_eq, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  exact and_congr (and_iff_left (Finset.orderEmbOfFin_mem _ _ _))
    (and_iff_left (Finset.orderEmbOfFin_mem _ _ _))

/-- The edges of the faces of a tetrahedron. -/
theorem face_face_eq_iff {s : t.toTriangulation.Simplex 3} {i j : Fin 4} (h : i < j) (l : Fin 4)
    (k : Fin 3) : (s.face l).face k = s.edge i j h ↔
      l.succAbove (k.succAbove 0) = i ∧ l.succAbove (k.succAbove 1) = j := by
  have hl : ((s.face l).face k).1 =
      {s.vertex (l.succAbove (k.succAbove 0)), s.vertex (l.succAbove (k.succAbove 1))} := by
    have hr : (((s.face l).face k).1 : Set _) = Set.range ((s.face l).face k).vertex :=
      (Finset.range_orderEmbOfFin _ _).symm
    ext x
    rw [← Finset.mem_coe, hr]
    simp [Fin.exists_fin_two, TriangulationB.Simplex.vertex_face, eq_comm]
  have hr : l.succAbove (k.succAbove 0) < l.succAbove (k.succAbove 1) :=
    Fin.strictMono_succAbove l (Fin.strictMono_succAbove k (by decide))
  rw [Subtype.ext_iff, hl, TriangulationB.Simplex.edge, ← Finset.coe_inj, Finset.coe_pair,
    Finset.coe_pair, Set.pair_eq_pair_iff]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  exact or_iff_left fun h' => absurd (h'.1 ▸ h'.2 ▸ hr) h.asymm

/-- The direction of the walk round an edge in a tetrahedron. -/
theorem leaves_edge {a : Fin (orbifoldSystem t).card} {i j : Fin 4} (h : i < j) (l : Fin 4) :
    leaves t ((orbifoldTet t a).edge i j h) (a, l) =
      (((orbifoldSystem t).positive a == DualModel.isUpper l) !=
        decide (l.rev.succAbove 0 = i ∧ l.rev.succAbove 2 = j)) := by
  simp only [leaves, face_face_eq_iff, TetraSystem.outgoing]
  rfl

/-- **The walk round an edge enters every tetrahedron at the edge by one face** and leaves it by one
face. -/
theorem existsUnique_leaves {a : Fin (orbifoldSystem t).card} (ha : e.1 ⊆ (orbifoldTet t a).1)
    (b : Bool) : ∃! i, e.1 ⊆ ((orbifoldTet t a).face i.rev).1 ∧ leaves t e (a, i) = b := by
  obtain ⟨p, q, hpq, rfl⟩ := exists_edge_eq ha
  have key : ∀ (pos b : Bool) (p q : Fin 4), p < q → ∃ i : Fin 4, ((i.rev ≠ p ∧ i.rev ≠ q) ∧
      ((pos == DualModel.isUpper i) !=
        decide (i.rev.succAbove 0 = p ∧ i.rev.succAbove 2 = q)) = b) ∧
      ∀ j : Fin 4, ((j.rev ≠ p ∧ j.rev ≠ q) ∧ ((pos == DualModel.isUpper j) !=
        decide (j.rev.succAbove 0 = p ∧ j.rev.succAbove 2 = q)) = b) → j = i := by
    decide
  simp only [leaves_edge, edge_subset_face_iff]
  exact key ((orbifoldSystem t).positive a) b p q hpq

/-- **Ranks round an edge**: the tetrahedra at an edge have ranks that increase along the walk round
the edge, but at a tetrahedron where the walk may begin. -/
theorem exists_rank_edge {P : Fin (orbifoldSystem t).card → Prop}
    (hP : (∃ a, e.1 ⊆ (orbifoldTet t a).1 ∧ P a) ∨
      ∃ x, e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1 ∧ (orbifoldSystem t).mate x = none) :
    ∃ rank : Fin (orbifoldSystem t).card → ℕ, ∀ x,
      e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1 → leaves t e x = false →
        (orbifoldSystem t).mate x = none ∨
          ∃ y, (orbifoldSystem t).mate y = some x ∧ (rank y.1 < rank x.1 ∨ P y.1) := by
  have hsub (x : Fin (orbifoldSystem t).card × Fin 4)
      (hx : e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1) : e.1 ⊆ (orbifoldTet t x.1).1 :=
    hx.trans (Finset.erase_subset _ _)
  have hmate {x y} (h : (orbifoldSystem t).mate x = some y)
      (hx : e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1) :
      e.1 ⊆ ((orbifoldTet t y.1).face y.2.rev).1 := ((mate_orbifoldSystem t x y).1 h).2 ▸ hx
  let α := {a : Fin (orbifoldSystem t).card // e.1 ⊆ (orbifoldTet t a).1}
  let next (a b : α) : Prop := ∃ x y, (orbifoldSystem t).mate x = some y ∧ x.1 = a.1 ∧ y.1 = b.1 ∧
    e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1 ∧ leaves t e x = true
  let free (b : α) : Prop := ∃ x, (orbifoldSystem t).mate x = none ∧ x.1 = b.1 ∧
    e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1 ∧ leaves t e x = false
  have huniq {x y : Fin (orbifoldSystem t).card × Fin 4} (h : x.1 = y.1)
      (hx : e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1)
      (hy : e.1 ⊆ ((orbifoldTet t y.1).face y.2.rev).1) (hl : leaves t e x = leaves t e y) :
      x = y := by
    obtain ⟨a, i⟩ := x
    obtain ⟨_, j⟩ := y
    obtain rfl := h
    exact congrArg (Prod.mk a) ((existsUnique_leaves (hsub _ hx) _).unique ⟨hx, hl⟩ ⟨hy, rfl⟩)
  have hprev (b : α) : free b ∨ ∃ a, next a b := by
    obtain ⟨i, ⟨hi, hl⟩, -⟩ := existsUnique_leaves b.2 false
    cases hm : (orbifoldSystem t).mate (b.1, i) with
    | none => exact Or.inl ⟨_, hm, rfl, hi, hl⟩
    | some y =>
      have hm' := (orbifoldSystem t).mate_symm _ _ hm
      exact Or.inr ⟨⟨y.1, hsub _ (hmate hm hi)⟩, y, _, hm', rfl, rfl, hmate hm hi,
        by rw [leaves_mate hm', hl]; rfl⟩
  have hnext (a b b' : α) (h : next a b) (h' : next a b') : b = b' := by
    obtain ⟨x, y, hm, hx, hy, he, hl⟩ := h
    obtain ⟨x', y', hm', hx', hy', he', hl'⟩ := h'
    obtain rfl := huniq (hx.trans hx'.symm) he he' (hl.trans hl'.symm)
    obtain rfl := Option.some_injective _ (hm.symm.trans hm')
    exact Subtype.ext (hy.symm.trans hy')
  have hconn (s : Set α) (hs : s.Nonempty) (h : ∀ a b, next a b → (a ∈ s ↔ b ∈ s)) :
      s = Set.univ := by
    obtain ⟨a, ha⟩ := hs
    refine Set.eq_univ_of_forall fun b => ?_
    have hab := t.toTriangulation.reflTransGen_partner_edge e.2.1 e.2.2 a.2 b.2
    suffices ∀ u, Relation.ReflTransGen _ (orbifoldTet t a.1) u →
        ∀ c : α, orbifoldTet t c.1 = u → c ∈ s from this _ hab b rfl
    intro u hu
    induction hu with
    | refl =>
      intro c hc
      exact (Subtype.ext ((orbifoldTet t).injective hc) : c = a) ▸ ha
    | @tail u u' _ hstep ih =>
      intro c hc
      obtain ⟨i, i', hp, he⟩ := hstep
      obtain ⟨hne, hf⟩ := (TetraSystem.partner_eq_some_iff _ _ _).1 hp
      have hu := (orbifoldTet t).apply_symm_apply u
      have hm : (orbifoldSystem t).mate ((orbifoldTet t).symm u, i.rev) = some (c.1, i'.rev) := by
        refine (mate_orbifoldSystem t _ _).2 ?_
        rw [hu, hc, Fin.rev_rev, Fin.rev_rev]
        exact ⟨hne, hf⟩
      have he' : e.1 ⊆ ((orbifoldTet t ((orbifoldTet t).symm u)).face i.rev.rev).1 := by
        rwa [hu, Fin.rev_rev]
      have hs := ih ⟨(orbifoldTet t).symm u, hsub (_, i.rev) he'⟩ hu
      cases hl : leaves t e ((orbifoldTet t).symm u, i.rev)
      · exact (h _ _ ⟨_, _, (orbifoldSystem t).mate_symm _ _ hm, rfl, rfl, hmate hm he',
          by rw [leaves_mate ((orbifoldSystem t).mate_symm _ _ hm), hl]; rfl⟩).2 hs
      · exact (h _ _ ⟨_, _, hm, rfl, rfl, he', hl⟩).1 hs
  obtain ⟨rank, hrank⟩ := exists_rank_of_next (P := fun a => P a.1) hprev hnext hconn (by
    rcases hP with ⟨a, ha, hPa⟩ | ⟨x, hx, hm⟩
    · exact ⟨⟨a, ha⟩, Or.inl hPa⟩
    · refine ⟨⟨x.1, hsub x hx⟩, Or.inr ?_⟩
      cases hl : leaves t e x
      · exact Or.inl ⟨x, hm, rfl, hx, hl⟩
      · refine Or.inr fun b ⟨x', y, hm', hx', _, he, hl'⟩ => ?_
        obtain rfl := huniq hx' he hx (hl'.trans hl.symm)
        simp [hm] at hm')
  classical
  refine ⟨fun a => if h : e.1 ⊆ (orbifoldTet t a).1 then rank ⟨a, h⟩ else 0, fun x hx hl => ?_⟩
  obtain ⟨y, hm, hy, hy', hl'⟩ | ⟨a, ⟨y, y', hm, hy, hy', he, hl'⟩, ha⟩ := hrank ⟨x.1, hsub x hx⟩
  · obtain rfl := huniq hy hy' hx (hl'.trans hl.symm)
    exact Or.inl hm
  · obtain rfl := huniq hy' (hmate hm he) hx (by
      rw [hl, ← Bool.not_not (leaves t e y'), ← leaves_mate hm, hl']; rfl)
    refine Or.inr ⟨y, hm, ?_⟩
    obtain ⟨a, h⟩ := a
    obtain rfl : y.1 = a := hy
    simpa only [h, hsub _ hx, dif_pos] using ha

end Edge

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M M' : t.toTriangulation.Simplex 2 → C} {c : Coupons t M}
  {c' : Coupons t M'}

open RetractPair

/-- **Retractions of the colours at one edge keep the map.** -/
theorem isGraphMap_facesData_iff (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    (e : t.toTriangulation.Simplex 1) (R : ∀ F, Retract (M F) (M' F))
    (hend : ∀ F, F.1 ∈ t.endFaces → (⟨_, _, R F⟩ : RetractPair C) = const.obj (M F))
    (hoff : ∀ a, ¬ e.1 ⊆ (orbifoldTet t a).1 → c' a =
      extension (d := facesData t M c) (d' := facesData t M' c') (fun _ => R _) a)
    (hpass : ∀ x, e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1 → leaves t e x = false →
      passed (d := facesData t M c) (d' := facesData t M' c') (fun _ => R _) x x.1 =
        extension (d := facesData t M c) (d' := facesData t M' c') (fun _ => R _) x.1)
    (hstart : ∃ F, e.1 ⊆ F.1 ∧ (R F).r ≫ (R F).i = 𝟙 _)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (facesData t M c).IsGraphMap Z.map n m ↔ (facesData t M' c').IsGraphMap Z.map n m := by
  have hsub (x : Fin (orbifoldSystem t).card × Fin 4)
      (hx : e.1 ⊆ ((orbifoldTet t x.1).face x.2.rev).1) : e.1 ⊆ (orbifoldTet t x.1).1 :=
    hx.trans (Finset.erase_subset _ _)
  let R' (x) : Retract ((facesData t M c).obj x) ((facesData t M' c').obj x) := R _
  have htriv (x) (hx : (R' x).r ≫ (R' x).i = 𝟙 _) : passed R' x x.1 = c' x.1 := by
    have hf (y) : faceIdem R' x y = 𝟙 _ := by
      unfold faceIdem
      split_ifs with h
      · exact h ▸ hx
      · rfl
    rw [passed, hf, hf, hf, hf]
    simp
    rfl
  obtain ⟨rank, hrank⟩ := exists_rank_edge (e := e) (P := fun a => ∃ i,
    e.1 ⊆ ((orbifoldTet t a).face i.rev).1 ∧ leaves t e (a, i) = true ∧
      passed R' (a, i) a = c' a) (by
    obtain ⟨F, heF, hF⟩ := hstart
    obtain ⟨σ, hσ⟩ := t.exists_tetrahedron F.2.1
    obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := σ) (t := F) hσ
    obtain ⟨x, rfl⟩ : ∃ x : Fin (orbifoldSystem t).card × Fin 4,
        (orbifoldTet t x.1).face x.2.rev = F :=
      ⟨((orbifoldTet t).symm σ, i.rev), by rw [Equiv.apply_symm_apply, Fin.rev_rev, hi]⟩
    cases hm : (orbifoldSystem t).mate x with
    | none => exact Or.inr ⟨x, heF, hm⟩
    | some y =>
      refine Or.inl ?_
      cases hl : leaves t e x
      · have hxy := ((mate_orbifoldSystem t x y).1 hm).2
        rw [← hxy] at heF hF
        exact ⟨y.1, hsub y heF, y.2, heF,
          by rw [leaves_mate ((orbifoldSystem t).mate_symm _ _ hm), hl]; rfl, htriv y hF⟩
      · exact ⟨x.1, hsub x heF, x.2, heF, hl, htriv x hF⟩)
  have hfree (x) (hx : (orbifoldSystem t).mate x = none) :
      (⟨_, _, R' x⟩ : RetractPair C) = const.obj ((facesData t M c).obj x) :=
    hend _ ((mate_orbifoldSystem_eq_none_iff t x).1 hx)
  refine isGraphMap_iff_of_rank hθ hr Z R' (fun x y h => ?_) hfree rank fun a => ?_
  · exact congrArg (fun F => (⟨_, _, R F⟩ : RetractPair C)) ((mate_orbifoldSystem t x y).1 h).2.symm
  by_cases ha : e.1 ⊆ (orbifoldTet t a).1
  · obtain ⟨i, ⟨hi, hl⟩, -⟩ := existsUnique_leaves ha false
    have hp := hpass (a, i) hi hl
    obtain hm | ⟨y, hm, hy⟩ := hrank (a, i) hi hl
    · have hid (X) (P : RetractPair C) (h : P = const.obj X) :
          P.retract.r ≫ P.retract.i = 𝟙 _ := by
        subst h
        exact Category.comp_id _
      have hf (x) : faceIdem R' (a, i) x = 𝟙 _ := by
        unfold faceIdem
        split_ifs with h
        · subst h
          exact hid _ _ (hfree _ hm)
        · rfl
      refine Or.inl (Eq.trans ?_ hp)
      change _ = passed R' (a, i) a
      rw [passed, hf, hf, hf, hf]
      simp
    · refine Or.inr ⟨y, (a, i), hm, rfl, ?_, hy.imp_right ?_, hp⟩
      · rintro rfl
        exact ((mate_orbifoldSystem t _ _).1 hm).1 rfl
      · rintro ⟨j, hj, hlj, hpj⟩
        have hy : e.1 ⊆ ((orbifoldTet t y.1).face y.2.rev).1 :=
          ((mate_orbifoldSystem t _ _).1 hm).2 ▸ hi
        obtain rfl := (existsUnique_leaves (hsub y hy) true).unique ⟨hj, hlj⟩
          ⟨hy, by rw [leaves_mate hm, hl]; rfl⟩
        exact hpj
  · exact Or.inl (hoff a ha)

end Map

end FurtherTheorems.GeneralisedOrbifolds

end
