/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarSystem
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.Lemmas.FurtherTheory.SurfaceDual.EndSigns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pattern
import Canon.Lemmas.Triangulation.SurfaceStar

/-!
# The triangles of a triangulated surface are a closed pattern

Every edge of a triangulation of a closed surface lies on two triangles, and the triangles at a
vertex are joined through edges.  On an oriented surface the signs of the triangles cancel at the
edges.

## Main results

* `FurtherTheorems.GraphHQFT.exists_partner`: the other triangle at an edge.
* `FurtherTheorems.GraphHQFT.exists_isClosedPattern`: the triangles are a closed pattern.
* `FurtherTheorems.GraphHQFT.exists_isTilePattern`: they are a pattern on the surface with no tiles.
-/

open Set Function
open Relation (EqvGen)
open FieldTheoryResults.DeltaSurface (IsClosedPattern EdgeStep)
open FieldTheoryResults.RimSystem (exists_map_vertex_eq)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {T : TriangulationB M}

/-- **The other triangle at an edge** of a triangulated surface. -/
theorem exists_partner (a : T.Simplex 2 × Fin 3) : ∃ b : T.Simplex 2 × Fin 3, b ≠ a ∧
    ∀ c : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 ↔ c = a ∨ c = b := by
  classical
  obtain ⟨v, w, hvw, he⟩ := Finset.card_eq_two.1 (a.1.face a.2).2.2
  obtain ⟨u, u', huu, h⟩ := T.exists_two_cofaces hvw (he ▸ (a.1.face a.2).2.1)
  have hins : ∀ c : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 →
      c.1.1 = {c.1.vertex c.2, v, w} ∧ c.1.vertex c.2 ∉ ({v, w} : Finset _) := fun c hc => by
    have hc' : c.1.1.erase (c.1.vertex c.2) = {v, w} := (congrArg Subtype.val hc).trans he
    have hm : c.1.vertex c.2 ∈ c.1.1 := Finset.orderEmbOfFin_mem _ _ _
    rw [← hc', Finset.insert_erase hm]
    exact ⟨rfl, Finset.notMem_erase _ _⟩
  have hinj : ∀ c c' : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 →
      c'.1.face c'.2 = a.1.face a.2 → c.1.vertex c.2 = c'.1.vertex c'.2 → c = c' := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ hc hc' e
    obtain rfl : s = s' := Subtype.ext ((hins _ hc).1.trans (e ▸ (hins _ hc').1.symm))
    exact Prod.ext rfl (s.vertex.injective e)
  have hmem : ∀ c : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 →
      c.1.vertex c.2 = u ∨ c.1.vertex c.2 = u' := fun c hc => by
    obtain ⟨h₁, h₂⟩ := hins c hc
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h₂
    exact (h _).1 ⟨h₂.1, h₂.2, h₁ ▸ c.1.2.1⟩
  have hex : ∀ z, z = u ∨ z = u' → ∃ c : T.Simplex 2 × Fin 3,
      c.1.face c.2 = a.1.face a.2 ∧ c.1.vertex c.2 = z := fun z hz => by
    obtain ⟨hv, hw, hf⟩ := (h z).2 hz
    let s : T.Simplex 2 := ⟨{z, v, w}, hf, Finset.card_eq_three.2 ⟨z, v, w, hv, hw, hvw, rfl⟩⟩
    obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := s) (t := a.1.face a.2)
      (he ▸ Finset.subset_insert _ _)
    have := (hins (s, i) hi).1
    refine ⟨(s, i), hi, ?_⟩
    have hz' : z ∈ ({s.vertex i, v, w} : Finset _) := this ▸ Finset.mem_insert_self z _
    simpa [hv, hw, eq_comm] using hz'
  have ha := hmem a rfl
  obtain ⟨b, hb, hba⟩ : ∃ b : T.Simplex 2 × Fin 3, b.1.face b.2 = a.1.face a.2 ∧
      b.1.vertex b.2 ≠ a.1.vertex a.2 := by
    rcases ha with ha | ha
    · obtain ⟨b, hb, e⟩ := hex u' (.inr rfl)
      exact ⟨b, hb, by rw [e, ha]; exact huu.symm⟩
    · obtain ⟨b, hb, e⟩ := hex u (.inl rfl)
      exact ⟨b, hb, by rw [e, ha]; exact huu⟩
  refine ⟨b, fun e => hba (e ▸ rfl), fun c => ⟨fun hc => ?_, ?_⟩⟩
  · have hb' := hmem b hb
    rcases hmem c hc with e | e <;> rcases ha with e' | e' <;> rcases hb' with e'' | e''
    all_goals first
      | exact .inl (hinj c a hc rfl (e.trans e'.symm))
      | exact .inr (hinj c b hc hb (e.trans e''.symm))
      | exact absurd (e''.trans e'.symm) hba
  · rintro (rfl | rfl)
    exacts [rfl, hb]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- A point of two triangles with a common edge lies on this edge. -/
theorem exists_map_succAbove_eq {s s' : T.Simplex 2} (hne : s ≠ s') (h2 : 2 ≤ (s.1 ∩ s'.1).card)
    {y y' : stdSimplex ℝ (Fin 3)}
    (h : (stdSimplex.map s.vertex y : stdSimplex ℝ (Fin T.numVertices)) =
      stdSimplex.map s'.vertex y') :
    ∃ (j j' : Fin 3) (q : stdSimplex ℝ (Fin 2)), s.face j = s'.face j' ∧
      y = stdSimplex.map j.succAbove q ∧ y' = stdSimplex.map j'.succAbove q := by
  classical
  have hcard : (s.1 ∩ s'.1).card = 2 := by
    refine le_antisymm (Nat.lt_succ_iff.1 (lt_of_le_of_ne
      ((Finset.card_le_card Finset.inter_subset_left).trans s.2.2.le) fun h3 => hne ?_)) h2
    have e₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s.1) (s₂ := s'.1))
      (s.2.2.trans h3.symm).le
    have e₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s.1) (s₂ := s'.1))
      (s'.2.2.trans h3.symm).le
    exact Subtype.ext (e₁.symm.trans e₂)
  let t : T.Simplex 1 := ⟨s.1 ∩ s'.1, T.down_closed _ s.2.1 _ Finset.inter_subset_left
    (Finset.card_pos.1 (hcard.symm ▸ Nat.succ_pos 1)), hcard⟩
  obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq (s := s) (t := t)
    Finset.inter_subset_left
  obtain ⟨j', hj'⟩ := TriangulationB.Simplex.exists_face_eq (s := s') (t := t)
    Finset.inter_subset_right
  set p := stdSimplex.map s.vertex y with hp
  obtain ⟨q, hq⟩ := exists_map_vertex_eq t (p := p) fun v hv => Finset.mem_inter.2
    ⟨by_contra fun hn => hv (s.map_apply_of_notMem y hn),
      by_contra fun hn => hv (by rw [h]; exact s'.map_apply_of_notMem y' hn)⟩
  have key : ∀ (r : T.Simplex 2) (l : Fin 3) (x : stdSimplex ℝ (Fin 3)), r.face l = t →
      stdSimplex.map r.vertex x = p → x = stdSimplex.map l.succAbove q := fun r l x hl hx => by
    refine stdSimplex.ext (funext fun i => ?_)
    rw [← r.map_vertex_apply, ← r.map_vertex_apply, hx, ← hq, stdSimplex.map_comp_apply]
    exact congrArg (fun g => (stdSimplex.map g q : Fin T.numVertices → ℝ) (r.vertex i))
      (funext fun n => (congrArg (fun t : T.Simplex 1 => t.vertex n) hl).symm.trans
        (r.face_vertex l n))
  exact ⟨j, j', q, hj.trans hj'.symm, key s j y hj rfl, key s' j' y' hj' h.symm⟩

/-- Two sides whose signs cancel are run through in opposite senses. -/
theorem direction_of_sum_eq_zero (j j' : Fin 3) (u u' : ℤˣ)
    (h : (-1 : ℤ) ^ (j : ℕ) * u + (-1) ^ (j' : ℕ) * u' = 0) :
    (decide (u = 1) == decide (j = 1)) = !(decide (u' = 1) == decide (j' = 1)) := by
  revert h
  obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or u' <;>
    revert j j' <;> decide

variable [IsManifold (𝓡 2) 1 M]

/-- **The triangles of a triangulated closed oriented surface are a closed pattern.** -/
theorem exists_isClosedPattern (hT : T.IsOfClass (𝓡 2) 1) (o : Manifold.Orientation (𝓡 2) M) :
    ∃ (positive : Fin (Fintype.card (T.Simplex 2)) → Bool)
      (mate : Fin (Fintype.card (T.Simplex 2)) × Fin 3 → Fin (Fintype.card (T.Simplex 2)) × Fin 3),
      IsClosedPattern (fun i => ((Fintype.equivFin (T.Simplex 2)).symm i).toSingular) positive
        mate := by
  classical
  choose p hp hpc using exists_partner (T := T)
  have hface : ∀ a, (p a).1.face (p a).2 = a.1.face a.2 := fun a => (hpc a _).2 (.inr rfl)
  have hpp : ∀ a, p (p a) = a := fun a =>
    ((hpc a _).1 ((hface _).trans (hface a))).resolve_right (hp _)
  obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle o (d := 1) finrank_euclideanSpace_fin
  have hsign : ∀ a : T.Simplex 2 × Fin 3,
      (-1 : ℤ) ^ (a.2 : ℕ) * ε a.1 + (-1) ^ ((p a).2 : ℕ) * ε (p a).1 = 0 := fun a => by
    have h := FurtherTheory.SurfaceDual.faceCoefficient_eq_zero hε (a.1.face a.2)
      (b := stdSimplex.barycenter) BoundarylessManifold.isInteriorPoint
    have hpair : (Finset.univ.filter fun c : T.Simplex 2 × Fin 3 =>
        c.1.1.erase (c.1.vertex c.2) = (a.1.face a.2).1) = {a, p a} := by
      ext c
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ c), Finset.mem_insert,
        Finset.mem_singleton, ← hpc a c]
      exact (Subtype.ext_iff (a1 := c.1.face c.2)).symm
    rwa [FurtherTheory.SurfaceDual.faceCoefficient, ← Fintype.sum_prod_type', ← Finset.sum_filter,
      hpair, Finset.sum_pair (hp a).symm] at h
  let e := (Fintype.equivFin (T.Simplex 2)).symm
  let mate : Fin (Fintype.card (T.Simplex 2)) × Fin 3 → Fin (Fintype.card (T.Simplex 2)) × Fin 3 :=
    fun a => (e.symm (p (e a.1, a.2)).1, (p (e a.1, a.2)).2)
  have hmate : ∀ a, (e (mate a).1, (mate a).2) = p (e a.1, a.2) := fun a => by simp [mate]
  have hstep : ∀ {s s' : T.Simplex 2}, s ≠ s' → 2 ≤ (s.1 ∩ s'.1).card → ∀ {y y'},
      (stdSimplex.map s.vertex y : stdSimplex ℝ (Fin T.numVertices)) =
        stdSimplex.map s'.vertex y' → EdgeStep mate (e.symm s, y) (e.symm s', y') :=
    fun {s s'} hne h2 {y y'} h => by
      obtain ⟨j, j', q, hj, rfl, rfl⟩ := exists_map_succAbove_eq hne h2 h
      have hm : p (s, j) = (s', j') := (((hpc (s, j) (s', j')).1 hj.symm).resolve_left
        fun h => hne (congrArg Prod.fst h).symm).symm
      refine ⟨j, q, rfl, ?_⟩
      simp [mate, hm]
  refine ⟨fun i => decide (ε (e i) = 1), mate, fun a => ?_, fun a h => ?_, fun a q => ?_,
    fun a => ?_, fun z z' h => ?_, fun y => ?_⟩
  · have h := (hmate (mate a)).trans ((congrArg p (hmate a)).trans (hpp _))
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (e.injective h₁) h₂
  · exact hp (e a.1, a.2) ((hmate a).symm.trans (by rw [h]))
  · refine (TriangulationB.Simplex.toSingular_map_succAbove _ _ _).trans (Eq.trans ?_
      (TriangulationB.Simplex.toSingular_map_succAbove _ _ _).symm)
    have h := (congrArg (fun b : T.Simplex 2 × Fin 3 => b.1.face b.2) (hmate a)).trans
      (hface (e a.1, a.2))
    exact congrArg (fun t : T.Simplex 1 => t.toSingular q) h.symm
  · have h := hsign (e a.1, a.2)
    rw [← hmate a] at h
    exact direction_of_sum_eq_zero _ _ _ _ h
  · obtain ⟨i, y⟩ := z
    obtain ⟨i', y'⟩ := z'
    obtain ⟨s, rfl⟩ := e.symm.surjective i
    obtain ⟨s', rfl⟩ := e.symm.surjective i'
    dsimp only at h
    rw [show (Fintype.equivFin (T.Simplex 2)).symm (e.symm s) = s from e.apply_symm_apply s,
      show (Fintype.equivFin (T.Simplex 2)).symm (e.symm s') = s' from e.apply_symm_apply s'] at h
    set q := stdSimplex.map s.vertex y with hq
    have he : q = stdSimplex.map s'.vertex y' :=
      stdSimplex.ext (TriangulationB.Simplex.map_vertex_eq_of_toSingular_eq h)
    have hinj : ∀ {r : T.Simplex 2} {x x' : stdSimplex ℝ (Fin 3)},
        (stdSimplex.map r.vertex x : stdSimplex ℝ (Fin T.numVertices)) =
          stdSimplex.map r.vertex x' → x = x' := fun {r x x'} h =>
      stdSimplex.ext (funext fun i => by rw [← r.map_vertex_apply, ← r.map_vertex_apply, h])
    by_cases hs : s = s'
    · subst hs
      exact hinj he ▸ EqvGen.refl _
    by_cases h2 : 2 ≤ (s.1 ∩ s'.1).card
    · exact EqvGen.rel _ _ (hstep hs h2 he)
    have hmem : ∀ v, (q : Fin T.numVertices → ℝ) v ≠ 0 → v ∈ s.1 ∩ s'.1 := fun v hv =>
      Finset.mem_inter.2 ⟨by_contra fun hn => hv (s.map_apply_of_notMem y hn),
        by_contra fun hn => hv (by rw [he]; exact s'.map_apply_of_notMem y' hn)⟩
    obtain ⟨w, hw⟩ : ∃ w, (q : Fin T.numVertices → ℝ) w ≠ 0 := by
      by_contra! h0
      have h1 : ∑ v, (q : Fin T.numVertices → ℝ) v = 1 := q.2.2
      simp [h0] at h1
    have hws := Finset.mem_inter.1 (hmem w hw)
    have hq' : ∀ r : T.Simplex 2, w ∈ r.1 → ∃ x, stdSimplex.map r.vertex x = q := fun r hr =>
      exists_map_vertex_eq r fun v hv => by
        rwa [Finset.card_le_one.1 (Nat.lt_succ_iff.1 (not_le.1 h2)) v (hmem v hv) w (hmem w hw)]
    choose f hf using hq'
    let F : Finset (Fin T.numVertices) → Quot (EdgeStep mate) := fun r =>
      if hr : r ∈ T.faces ∧ r.card = 3 ∧ w ∈ r then
        Quot.mk _ (e.symm ⟨r, hr.1, hr.2.1⟩, f ⟨r, hr.1, hr.2.1⟩ hr.2.2)
      else Quot.mk _ (e.symm s, y)
    have hF : ∀ r : T.Simplex 2, ∀ hr : w ∈ r.1, F r.1 = Quot.mk _ (e.symm r, f r hr) :=
      fun r hr => dif_pos ⟨r.2.1, r.2.2, hr⟩
    have key := T.eq_of_forall_edge_eq w F (fun v hv a b ha hav haw hb hbv hbw => by
      by_cases hab : a = b
      · rw [hab]
      let r : T.Simplex 2 := ⟨{a, v, w}, ha, Finset.card_eq_three.2 ⟨a, v, w, hav, haw, hv, rfl⟩⟩
      let r' : T.Simplex 2 := ⟨{b, v, w}, hb, Finset.card_eq_three.2 ⟨b, v, w, hbv, hbw, hv, rfl⟩⟩
      refine (hF r (by simp [r])).trans (Eq.trans (Quot.sound (hstep (fun h => ?_) ?_
        ((hf r _).trans (hf r' _).symm))) (hF r' (by simp [r'])).symm)
      · have : a ∈ r'.1 := h ▸ Finset.mem_insert_self a _
        simp [r', hab, hav, haw] at this
      · exact (Finset.card_pair hv).ge.trans (Finset.card_le_card (Finset.subset_inter
          (Finset.subset_insert _ _) (Finset.subset_insert _ _))))
      s.2.1 s.2.2 hws.1 s'.2.1 s'.2.2 hws.2
    rw [hF s hws.1, hF s' hws.2, hinj (hf s hws.1), hinj ((hf s' hws.2).trans he)] at key
    exact Quot.eqvGen_exact key
  · obtain ⟨ξ, rfl⟩ := T.toHomeomorph.surjective y
    obtain ⟨s, hs, hξ⟩ := mem_iUnion₂.1 ξ.2
    obtain ⟨r, hr, hrc, hsr⟩ := hT.exists_top_containing hs
    rw [finrank_euclideanSpace_fin] at hrc
    obtain ⟨x, hx⟩ := exists_map_vertex_eq (⟨r, hr, hrc⟩ : T.Simplex 2)
      (p := ⟨(ξ : Fin T.numVertices → ℝ), hξ.1⟩) fun v hv =>
        hsr (by_contra fun hn => hv (hξ.2 v hn))
    refine ⟨e.symm ⟨r, hr, hrc⟩, x, ?_⟩
    rw [show (Fintype.equivFin (T.Simplex 2)).symm (e.symm ⟨r, hr, hrc⟩) = ⟨r, hr, hrc⟩ from
      e.apply_symm_apply _]
    exact congrArg T.toHomeomorph (Subtype.ext (congrArg
      (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ)) hx))

/-- **The triangles of a triangulated closed oriented surface are a pattern without tiles.** -/
theorem exists_isTilePattern (hT : T.IsOfClass (𝓡 2) 1) (o : Manifold.Orientation (𝓡 2) M)
    {ι : Type} [IsEmpty ι] (τ : ι → ℝ × ℝ → M) (ε : ι → Bool)
    (side : ι × Bool → T.Simplex 2 × Fin 3) :
    ∃ (positive : T.Simplex 2 → Bool) (mate : T.Simplex 2 × Fin 3 → Option (T.Simplex 2 × Fin 3)),
      IsTilePattern τ ε TriangulationB.Simplex.toSingular positive mate side := by
  obtain ⟨positive, mate, h⟩ := exists_isClosedPattern hT o
  let e := (Fintype.equivFin (T.Simplex 2)).symm
  let m : T.Simplex 2 × Fin 3 → T.Simplex 2 × Fin 3 := fun a =>
    (e (mate (e.symm a.1, a.2)).1, (mate (e.symm a.1, a.2)).2)
  have hm : ∀ a, (e.symm (m a).1, (m a).2) = mate (e.symm a.1, a.2) := fun a => by simp [m]
  have hmm : ∀ a, m (m a) = a := fun a => by
    show (e (mate (e.symm (m a).1, (m a).2)).1, (mate (e.symm (m a).1, (m a).2)).2) = a
    rw [hm, h.mate_mate]
    exact Prod.ext (e.apply_symm_apply a.1) rfl
  have hs : ∀ s : T.Simplex 2, (Fintype.equivFin (T.Simplex 2)).symm (e.symm s) = s :=
    e.apply_symm_apply
  refine ⟨positive ∘ e.symm, fun a => some (m a), fun a b hab => ?_, fun a ha => ?_, fun a => ?_,
    fun b => isEmptyElim b.1, fun a b hab q => ?_, fun a b hab => ?_, fun z z' hz => ?_, ?_,
    isEmptyElim, isEmptyElim⟩
  · rw [← Option.some.inj hab, hmm]
  · refine h.mate_ne (e.symm a.1, a.2) ((hm a).symm.trans ?_)
    rw [Option.some.inj ha]
  · exact ⟨fun h => (Option.some_ne_none _ h).elim, fun ⟨b, _⟩ => isEmptyElim b.1⟩
  · obtain rfl := Option.some.inj hab
    have := h.tri_edge (e.symm a.1, a.2) q
    rw [← hm a] at this
    dsimp only at this
    rwa [hs, hs] at this
  · obtain rfl := Option.some.inj hab
    have := h.direction (e.symm a.1, a.2)
    rwa [← hm a] at this
  · have key : ∀ {a b}, EqvGen (EdgeStep mate) a b →
        EqvGen (GlueStep fun a => some (m a)) (e a.1, a.2) (e b.1, b.2) := fun hab => by
      induction hab with
      | rel a b h =>
        obtain ⟨k, q, hq, rfl⟩ := h
        refine EqvGen.rel _ _ ⟨k, (mate (a.1, k)).2, q, ?_, hq, rfl⟩
        simp [m]
      | refl => exact EqvGen.refl _
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans _ _ _ h₂
    have h' := key (h.glued (e.symm z.1, z.2) (e.symm z'.1, z'.2) (by
      dsimp only
      rwa [hs, hs]))
    simpa using h'
  · rw [iUnion_of_empty fun i => τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1, compl_empty, eq_univ_iff_forall]
    intro y
    obtain ⟨i, q, hq⟩ := h.surjective y
    exact mem_iUnion.2 ⟨_, q, hq⟩

end FurtherTheorems.GraphHQFT

end
