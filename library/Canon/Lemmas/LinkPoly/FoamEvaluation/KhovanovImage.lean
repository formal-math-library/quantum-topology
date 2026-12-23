/-
The webs and foams of Khovanov that come from webs and foams with thicknesses.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEnds
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThinFacetsSlab

/-!
# `gl₃` foams as Khovanov's foams

A web with thicknesses one and two becomes a web without thicknesses when the edges of thickness
two are turned round.  A foam between two such webs becomes one of Khovanov's foams when the facets
of thickness two are turned round and those of thickness three left out.

## Main definitions

* `GlFoam.PlaneWeb.thinWeb`: the web.
* `GlFoam.FoamBetween.thinFoam`: the foam.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

/-- A web with thicknesses one and two as a web of Khovanov: the segments of thickness two are
turned round. -/
def PlaneWeb.thinWeb (Γ : PlaneWeb) (h : Γ.IsGl 2) : KhovanovFoam.Web where
  numEdges := Γ.numEdges
  tail e := if Γ.thickness e = 2 then Γ.head e else Γ.tail e
  head e := if Γ.thickness e = 2 then Γ.tail e else Γ.head e
  tail_ne_head e := by
    split_ifs
    · exact (Γ.tail_ne_head e).symm
    · exact Γ.tail_ne_head e
  meet e e' hne := by
    have key : ∀ e, segment ℝ (if Γ.thickness e = 2 then Γ.head e else Γ.tail e)
        (if Γ.thickness e = 2 then Γ.tail e else Γ.head e) = segment ℝ (Γ.tail e) (Γ.head e) ∧
          ({if Γ.thickness e = 2 then Γ.head e else Γ.tail e,
            if Γ.thickness e = 2 then Γ.tail e else Γ.head e} : Set (ℝ × ℝ)) =
              {Γ.tail e, Γ.head e} := by
      intro e
      split_ifs
      · exact ⟨segment_symm _ _ _, Set.pair_comm _ _⟩
      · exact ⟨rfl, rfl⟩
    rw [(key e).1, (key e').1, (key e).2, (key e').2]
    exact Γ.meet e e' hne
  degree p := by
    have hth : ∀ e, Γ.thickness e = 1 ∨ Γ.thickness e = 2 := fun e => by
      have := h e
      have := Γ.thickness_pos e
      omega
    have hflow := Γ.flow p
    have hdeg := Γ.degree p
    have hsum : ∀ f : Fin Γ.numEdges → ℝ × ℝ,
        ∑ e ∈ Finset.univ.filter (fun e => f e = p), Γ.thickness e =
          (Finset.univ.filter fun e => f e = p ∧ Γ.thickness e = 1).card +
            2 * (Finset.univ.filter fun e => f e = p ∧ Γ.thickness e = 2).card := by
      intro f
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases hth e with h | h <;> by_cases h' : f e = p <;> simp [h, h']
    have hcard : ∀ f g : Fin Γ.numEdges → ℝ × ℝ,
        (Finset.univ.filter fun e => (if Γ.thickness e = 2 then f e else g e) = p).card =
          (Finset.univ.filter fun e => g e = p ∧ Γ.thickness e = 1).card +
            (Finset.univ.filter fun e => f e = p ∧ Γ.thickness e = 2).card := by
      intro f g
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases hth e with h | h <;> by_cases h' : f e = p <;> by_cases h'' : g e = p <;>
        simp [h, h', h'']
    have htot : (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card =
        (Finset.univ.filter fun e => Γ.tail e = p ∧ Γ.thickness e = 1).card +
          (Finset.univ.filter fun e => Γ.tail e = p ∧ Γ.thickness e = 2).card +
          ((Finset.univ.filter fun e => Γ.head e = p ∧ Γ.thickness e = 1).card +
            (Finset.univ.filter fun e => Γ.head e = p ∧ Γ.thickness e = 2).card) := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne := Γ.tail_ne_head e
      rcases hth e with h | h <;> by_cases h' : Γ.tail e = p <;> by_cases h'' : Γ.head e = p <;>
        simp_all
    rw [hsum, hsum] at hflow
    rw [hcard, hcard]
    have hzero : (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card ∈
        ({0, 2, 3} : Set ℕ) := by
      by_cases hp : p ∈ Set.range Γ.tail ∪ Set.range Γ.head
      · have := hdeg hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
      · refine Or.inl (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e _ he => hp ?_))
        exact he.imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩
    rw [htot] at hzero
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hzero ⊢
    omega

namespace Foam

variable {α : Type} [DecidableEq α] {F : Foam α} {T : ℕ} (e : Fin T ≃ {t // F.thinSign t ≠ 0})

/-- The vertices of a thin triangle are those of the triangle of the foam, in another order. -/
theorem exists_perm_thinVertex (t : Fin T) :
    ∃ σ : Equiv.Perm (Fin 3), F.thinVertex e t = F.vertex (e t).1 ∘ σ := by
  by_cases h : 0 < F.thinSign (e t).1
  · exact ⟨1, funext fun k => by simp [thinVertex, IsUnitCycle.orientedVertex, h]⟩
  · exact ⟨Equiv.neg (Fin 3), funext fun k => by simp [thinVertex, IsUnitCycle.orientedVertex, h]⟩

theorem range_thinVertex (t : Fin T) :
    Set.range (F.thinVertex e t) = Set.range (F.vertex (e t).1) := by
  obtain ⟨σ, h⟩ := exists_perm_thinVertex e t
  rw [h, σ.surjective.range_comp]

/-- Three thin triangles meet along the bindings of thicknesses `1`, `1`, `2`. -/
theorem exists_isThinBinding (h3 : ∀ f, F.thickness f ≤ 3) {s : Fin T × Fin 3}
    (hs : IsBinding (F.thinVertex e) s) : ∃ d, F.IsThinBinding d ∧
      tail (F.thinVertex e) s = head F.vertex d ∧ head (F.thinVertex e) s = tail F.vertex d := by
  rcases thinVertex_cases e h3 s with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨⟨d, hd, h0, he⟩, -, hall⟩
  · unfold IsBinding IsBoundary at *
    omega
  · unfold IsBinding Triangulation.IsRegular at *
    omega
  · obtain ⟨x, rfl⟩ := exists_thinSide e (s := d) (by omega)
    have hx : edge (F.thinVertex e) x = edge (F.thinVertex e) s := by
      rw [edge_thinVertex, edge_thinVertex, he]
    have ht := hall x hx
    obtain ⟨h1, h2⟩ := ends_thinVertex e x
    simp only [dirTail, dirHead, h0] at h1 h2
    refine ⟨_, ⟨hd, h0, ?_⟩, ht.symm.trans h1, Eq.trans ?_ h2⟩
    · rcases thinSign_of_thick h3 hd with h | h
      · exact h.2
      · omega
    · rcases Sym2.eq_iff.1 hx with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h.symm
      · exact ((h'.trans ht.symm).trans h).symm

/-- The directed ends of a side of thickness one or two. -/
theorem dir_thinSign {s : F.Side} {n : ℕ} (hn : n = 1 ∨ n = 2)
    (h : F.thickness (F.facet s.1) = n) :
    F.dirTail F.thinSign s = (if n = 2 then head F.vertex s else tail F.vertex s) ∧
      F.dirHead F.thinSign s = if n = 2 then tail F.vertex s else head F.vertex s := by
  unfold dirTail dirHead thinSign
  rcases hn with rfl | rfl <;> simp [h]

/-- The thin triangles around a vertex are connected. -/
theorem ThinConnectedAt.eqvGen_thinVertex {v : α} (h : F.ThinConnectedAt v) {a b : Fin T × Fin 3}
    (ha : F.thinVertex e a.1 a.2 = v) (hb : F.thinVertex e b.1 b.2 = v) :
    Relation.EqvGen (CornerAdj (F.thinVertex e)) a b := by
  choose σ hσ using exists_perm_thinVertex e
  have hv : ∀ (t : Fin T) k, F.thinVertex e t k = F.vertex (e t).1 (σ t k) := fun t k =>
    congrFun (hσ t) k
  let f : {t // F.thinSign t ≠ 0} × Fin 3 → Fin T × Fin 3 :=
    fun x => (e.symm x.1, (σ (e.symm x.1)).symm x.2)
  have hf : ∀ x : {t // F.thinSign t ≠ 0} × Fin 3, ∀ k,
      F.thinVertex e (f x).1 ((σ (f x).1).symm k) = F.vertex x.1 k := by
    intro x k
    rw [hv, (σ (f x).1).apply_symm_apply]
    exact congrArg (fun t : {t // F.thinSign t ≠ 0} => F.vertex t k) (e.apply_symm_apply x.1)
  have hmap : ∀ {x y}, Relation.EqvGen
      (CornerAdj fun t : {t // F.thinSign t ≠ 0} => F.vertex t) x y →
        Relation.EqvGen (CornerAdj (F.thinVertex e)) (f x) (f y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rw [cornerAdj_iff] at hxy
      obtain ⟨h1, i, j, hi, hj, h2⟩ := hxy
      refine .rel _ _ (cornerAdj_iff.2 ⟨(hf x x.2).trans (h1.trans (hf y y.2).symm),
        (σ (f x).1).symm i, (σ (f y).1).symm j, ?_, ?_, (hf x i).trans (h2.trans (hf y j).symm)⟩)
      · exact (σ (f x).1).symm.injective.ne hi
      · exact (σ (f y).1).symm.injective.ne hj
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm _ _
    | trans x y z _ _ h1 h2 => exact h1.trans _ _ _ h2
  have hfe : ∀ x : Fin T × Fin 3, f (e x.1, σ x.1 x.2) = x := by
    rintro ⟨t, k⟩
    simp [f]
  rw [← hfe a, ← hfe b]
  exact hmap (h _ _ ((hv _ _).symm.trans ha) ((hv _ _).symm.trans hb))

end Foam

namespace FoamBetween

variable {Γ₀ Γ₁ : PlaneWeb} {F : FoamBetween Γ₀ Γ₁} {T : ℕ}
  (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0})

/-- The thin triangles of a foam between webs that is part of a coloured closed foam make up a foam
of Khovanov. -/
theorem IsThinLocal.isComplex (h : F.IsThinLocal) (h3 : ∀ f, F.thickness f ≤ 3) :
    KhovanovFoam.IsComplex (F.toFoam.thinVertex e) where
  affineIndependent t := by
    obtain ⟨σ, hσ⟩ := Foam.exists_perm_thinVertex e t
    rw [hσ]
    exact (F.embedded.2.1 (e t).1).comp_embedding σ.toEmbedding
  triangle_injective t t' ht := by
    have key : ∀ t, Finset.univ.image (F.toFoam.thinVertex e t) =
        Finset.univ.image (F.vertex (e t).1) := fun t => by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.image_univ, Foam.range_thinVertex]
    exact e.injective (Subtype.ext (F.triangle_injective ((key t).symm.trans (ht.trans (key t')))))
  meet t t' := by
    rw [Foam.range_thinVertex, Foam.range_thinVertex]
    have := F.embedded.2.2.1 (e t).1 (e t').1
    rwa [Set.image_id] at this
  sides_le s := by
    rw [Foam.card_sidesAlong_thinVertex]
    exact (Finset.card_filter_le _ _).trans (F.sides_le _)
  regular_opposite s s' hne he hs := by
    rcases Foam.thinVertex_cases e h3 s with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · unfold Triangulation.IsRegular IsBoundary at *
      omega
    · exact h s' hne.symm he
    · unfold Triangulation.IsRegular IsBinding at *
      omega
  singular_parallel s s' he hs := by
    rcases Foam.thinVertex_cases e h3 s with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
    · unfold IsBinding IsBoundary at *
      omega
    · unfold Triangulation.IsRegular IsBinding at *
      omega
    · exact h s' he
  link_connected a b hab := by
    obtain ⟨σ, hσ⟩ := Foam.exists_perm_thinVertex e a.1
    have hv : F.toFoam.thinVertex e a.1 a.2 = F.vertex (e a.1).1 (σ a.2) := congrFun hσ a.2
    exact (h.thinConnectedAt (e a.1).1 (σ a.2)).eqvGen_thinVertex e hv (hab.symm.trans hv)
  singular_out s s' hs hs' ht := by
    obtain ⟨d, hd, h1, h2⟩ := Foam.exists_isThinBinding e h3 hs
    obtain ⟨d', hd', h1', h2'⟩ := Foam.exists_isThinBinding e h3 hs'
    obtain rfl := h.unique d d' false hd hd' (h1.symm.trans (ht.trans h1'))
    exact h2.trans h2'.symm
  singular_in s s' hs hs' ht := by
    obtain ⟨d, hd, h1, h2⟩ := Foam.exists_isThinBinding e h3 hs
    obtain ⟨d', hd', h1', h2'⟩ := Foam.exists_isThinBinding e h3 hs'
    obtain rfl := h.unique d d' true hd hd' (h2.symm.trans (ht.trans h2'))
    exact h1.trans h1'.symm

/-- A side in one of the two planes lies on the boundary. -/
theorem isBoundary_iff (F : FoamBetween Γ₀ Γ₁) (s : F.toFoam.Side) :
    IsBoundary F.vertex s ↔ ((tail F.vertex s).2 = 0 ∧ (head F.vertex s).2 = 0) ∨
      ((tail F.vertex s).2 = 1 ∧ (head F.vertex s).2 = 1) := by
  refine ⟨F.boundary_mem_planes s, fun h => ?_⟩
  suffices hs : ∀ x, edge F.vertex x = edge F.vertex s → x = s from
    Finset.card_eq_one.2 ⟨s, Finset.eq_singleton_iff_unique_mem.2
      ⟨Foam.mem_sidesAlong_self s, fun x hx => hs x (Foam.mem_sidesAlong.1 hx)⟩⟩
  intro x hx
  rcases h with h | h
  · obtain ⟨bot, hbot, hbot', -⟩ := F.exists_bottomSide
    have hx' : (tail F.vertex x).2 = 0 ∧ (head F.vertex x).2 = 0 := by
      rcases Sym2.eq_iff.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exacts [h, h.symm]
    obtain ⟨e, rfl⟩ := hbot' s h.1 h.2
    obtain ⟨e', rfl⟩ := hbot' x hx'.1 hx'.2
    simp only [edge, (hbot e).1, (hbot e).2.1, (hbot e').1, (hbot e').2.1] at hx
    exact congrArg bot (Γ₀.eq_of_ends ((Sym2.eq_swap).trans ((Sym2.map.injective
      (f := fun p : ℝ × ℝ => (p, (0 : ℝ))) (fun _ _ h => congrArg Prod.fst h)
      (by simpa using hx)).trans Sym2.eq_swap)))
  · obtain ⟨top, htop, htop', -⟩ := F.exists_topSide
    have hx' : (tail F.vertex x).2 = 1 ∧ (head F.vertex x).2 = 1 := by
      rcases Sym2.eq_iff.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exacts [h, h.symm]
    obtain ⟨e, rfl⟩ := htop' s h.1 h.2
    obtain ⟨e', rfl⟩ := htop' x hx'.1 hx'.2
    simp only [edge, (htop e).1, (htop e).2.1, (htop e').1, (htop e').2.1] at hx
    exact congrArg top (Γ₁.eq_of_ends (Sym2.map.injective (f := fun p : ℝ × ℝ => (p, (1 : ℝ)))
      (fun _ _ h => congrArg Prod.fst h) (by simpa using hx)))

/-- Every triangle has a vertex inside the slab. -/
theorem exists_inner (F : FoamBetween Γ₀ Γ₁) (t : Fin F.numTriangles) :
    ∃ k, (F.vertex t k).2 ∈ Set.Ioo (0 : ℝ) 1 := by
  by_contra! hno
  have h01 : ∀ k, (F.vertex t k).2 = 0 ∨ (F.vertex t k).2 = 1 := fun k => by
    have h := F.height_mem t k
    rcases eq_or_lt_of_le h.1 with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr (eq_of_le_of_not_lt h.2 fun h1 => hno k ⟨h0, h1⟩)
  rcases h01 0 with h | h
  · obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.lower_collar
    obtain ⟨⟨e, j⟩, rfl⟩ := hcover t 0 h
    obtain ⟨-, r, hr⟩ := hfan e j
    have h2 := congrArg Prod.snd (hr 2)
    rw [collarFan_height, if_pos rfl] at h2
    have := hε.1
    have := hε.2
    rcases h01 (2 + r) with h | h <;> linarith
  · obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.upper_collar
    obtain ⟨⟨e, j⟩, rfl⟩ := hcover t 0 h
    obtain ⟨-, r, hr⟩ := hfan e j
    have h2 := congrArg Prod.snd (hr 2)
    rw [collarFan_height, if_pos rfl] at h2
    have := hε.1
    have := hε.2
    rcases h01 (2 + r) with h | h <;> linarith

/-- The thin triangles of a foam between two webs with thicknesses one and two run between the webs
without thicknesses. -/
theorem isBetween_thin (h3 : ∀ f, F.thickness f ≤ 3) (h₀ : Γ₀.IsGl 2) (h₁ : Γ₁.IsGl 2) :
    KhovanovFoam.IsBetween (F.toFoam.thinVertex e) (Γ₀.thinWeb h₀) (Γ₁.thinWeb h₁) where
  mem_slab t k := by
    obtain ⟨σ, hσ⟩ := Foam.exists_perm_thinVertex e t
    rw [hσ]
    exact F.height_mem _ _
  exists_inner t := by
    obtain ⟨σ, hσ⟩ := Foam.exists_perm_thinVertex e t
    obtain ⟨k, hk⟩ := F.exists_inner (e t).1
    exact ⟨σ.symm k, by rw [hσ]; simpa using hk⟩
  isBoundary_iff s := by
    have h : IsBoundary (F.toFoam.thinVertex e) s ↔ IsBoundary F.vertex (Foam.thinSide e s) := by
      rcases Foam.thinVertex_cases e h3 s with ⟨h, h'⟩ | ⟨h, h', -⟩ | ⟨⟨d, hd, -, he⟩, h', -⟩
      · exact iff_of_true h' h
      · refine iff_of_false ?_ h
        unfold IsBoundary Triangulation.IsRegular at *
        omega
      · have hb := hd.1
        refine iff_of_false ?_ ?_
        · unfold IsBoundary IsBinding at *
          omega
        · unfold IsBoundary IsBinding at *
          rw [← Foam.sidesAlong_congr he]
          omega
    rw [h, F.isBoundary_iff, (Foam.ends_thinVertex e s).1, (Foam.ends_thinVertex e s).2]
    unfold Foam.dirTail Foam.dirHead
    split_ifs <;> tauto
  bottom_side v w := by
    obtain ⟨bot, hbot, hbot', -⟩ := F.exists_bottomSide
    have hth : ∀ i, Γ₀.thickness i = 1 ∨ Γ₀.thickness i = 2 := fun i => by
      have := h₀ i
      have := Γ₀.thickness_pos i
      omega
    have hdir := fun i => Foam.dir_thinSign (hth i) (hbot i).2.2
    have hends : ∀ i, F.toFoam.dirTail F.toFoam.thinSign (bot i) = ((Γ₀.thinWeb h₀).head i, 0) ∧
        F.toFoam.dirHead F.toFoam.thinSign (bot i) = ((Γ₀.thinWeb h₀).tail i, 0) := fun i => by
      rw [(hdir i).1, (hdir i).2, (hbot i).1, (hbot i).2.1]
      simp only [PlaneWeb.thinWeb]
      split_ifs <;> exact ⟨rfl, rfl⟩
    constructor
    · rintro ⟨s, hs, hs'⟩
      rw [(Foam.ends_thinVertex e s).1] at hs
      rw [(Foam.ends_thinVertex e s).2] at hs'
      obtain ⟨i, hi⟩ := hbot' (Foam.thinSide e s) (by
        have h1 := congrArg Prod.snd hs
        have h2 := congrArg Prod.snd hs'
        unfold Foam.dirTail at h1
        unfold Foam.dirHead at h2
        split_ifs at h1 h2 <;> assumption) (by
        have h1 := congrArg Prod.snd hs
        have h2 := congrArg Prod.snd hs'
        unfold Foam.dirTail at h1
        unfold Foam.dirHead at h2
        split_ifs at h1 h2 <;> assumption)
      rw [hi, (hends i).1] at hs
      rw [hi, (hends i).2] at hs'
      exact ⟨i, congrArg Prod.fst hs, congrArg Prod.fst hs'⟩
    · rintro ⟨i, rfl, rfl⟩
      obtain ⟨s, hs⟩ := Foam.exists_thinSide e (s := bot i) (by
        unfold Foam.thinSign
        rw [(hbot i).2.2]
        rcases hth i with h | h <;> simp [h])
      exact ⟨s, by rw [(Foam.ends_thinVertex e s).1, hs, (hends i).1],
        by rw [(Foam.ends_thinVertex e s).2, hs, (hends i).2]⟩
  top_side v w := by
    obtain ⟨top, htop, htop', -⟩ := F.exists_topSide
    have hth : ∀ i, Γ₁.thickness i = 1 ∨ Γ₁.thickness i = 2 := fun i => by
      have := h₁ i
      have := Γ₁.thickness_pos i
      omega
    have hdir := fun i => Foam.dir_thinSign (hth i) (htop i).2.2
    have hends : ∀ i, F.toFoam.dirTail F.toFoam.thinSign (top i) = ((Γ₁.thinWeb h₁).tail i, 1) ∧
        F.toFoam.dirHead F.toFoam.thinSign (top i) = ((Γ₁.thinWeb h₁).head i, 1) := fun i => by
      rw [(hdir i).1, (hdir i).2, (htop i).1, (htop i).2.1]
      simp only [PlaneWeb.thinWeb]
      split_ifs <;> exact ⟨rfl, rfl⟩
    constructor
    · rintro ⟨s, hs, hs'⟩
      rw [(Foam.ends_thinVertex e s).1] at hs
      rw [(Foam.ends_thinVertex e s).2] at hs'
      obtain ⟨i, hi⟩ := htop' (Foam.thinSide e s) (by
        have h1 := congrArg Prod.snd hs
        have h2 := congrArg Prod.snd hs'
        unfold Foam.dirTail at h1
        unfold Foam.dirHead at h2
        split_ifs at h1 h2 <;> assumption) (by
        have h1 := congrArg Prod.snd hs
        have h2 := congrArg Prod.snd hs'
        unfold Foam.dirTail at h1
        unfold Foam.dirHead at h2
        split_ifs at h1 h2 <;> assumption)
      rw [hi, (hends i).1] at hs
      rw [hi, (hends i).2] at hs'
      exact ⟨i, congrArg Prod.fst hs, congrArg Prod.fst hs'⟩
    · rintro ⟨i, rfl, rfl⟩
      obtain ⟨s, hs⟩ := Foam.exists_thinSide e (s := top i) (by
        unfold Foam.thinSign
        rw [(htop i).2.2]
        rcases hth i with h | h <;> simp [h])
      exact ⟨s, by rw [(Foam.ends_thinVertex e s).1, hs, (hends i).1],
        by rw [(Foam.ends_thinVertex e s).2, hs, (hends i).2]⟩
  bottom_point t k hk := by
    obtain ⟨σ, hσ⟩ := Foam.exists_perm_thinVertex e t
    rw [hσ] at hk ⊢
    obtain ⟨i, hi⟩ := (F.exists_segment_lower (e t).1).resolve_left fun h => h _ hk
    refine ⟨i, ?_⟩
    have := hi _ hk
    simp only [PlaneWeb.thinWeb]
    split_ifs
    · exact this.symm.imp Eq.symm Eq.symm
    · exact this.imp Eq.symm Eq.symm
  top_point t k hk := by
    obtain ⟨σ, hσ⟩ := Foam.exists_perm_thinVertex e t
    rw [hσ] at hk ⊢
    obtain ⟨i, hi⟩ := (F.exists_segment_upper (e t).1).resolve_left fun h => h _ hk
    refine ⟨i, ?_⟩
    have := hi _ hk
    simp only [PlaneWeb.thinWeb]
    split_ifs
    · exact this.symm.imp Eq.symm Eq.symm
    · exact this.imp Eq.symm Eq.symm
  singular_inner s s' hs hs' ht := by
    obtain ⟨d, hd, h1, h2⟩ := Foam.exists_isThinBinding e h3 hs
    obtain ⟨d', hd', h1', h2'⟩ := Foam.exists_isThinBinding e h3 hs'
    rw [h2] at ht ⊢
    have hv : (tail F.vertex d).2 ∈ Set.Icc (0 : ℝ) 1 := F.height_mem _ _
    by_contra hno
    have hz : (tail F.vertex d).2 = 0 ∨ (tail F.vertex d).2 = 1 := by
      rcases eq_or_lt_of_le hv.1 with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (eq_of_le_of_not_lt hv.2 fun h1 => hno ⟨h0, h1⟩)
    obtain ⟨w, -, hw⟩ := F.toSlab.exists_upright_of_binding (tail F.vertex d).1 hz
    have e1 := hw d hd.1.1 (Sym2.mem_mk_left _ _)
    have e2 := hw d' hd'.1.1 (by
      rw [show ((tail F.vertex d).1, (tail F.vertex d).2) = head F.vertex d' from ht.trans h1']
      exact Sym2.mem_mk_right _ _)
    obtain ⟨x, -, hx⟩ := Foam.existsUnique_thick hd.1.1
    obtain rfl : d = d' := (hx d ⟨hd.1, rfl⟩).trans (hx d' ⟨hd'.1, e2.trans e1.symm⟩).symm
    exact Foam.tail_ne_head d (ht.trans h1')

/-- The foam of Khovanov that a foam between two webs with thicknesses one and two becomes, with
`dots t` dots on the triangle `t`: the facets of thickness two are turned round, and those of
thickness three left out. -/
noncomputable def thinFoam (h : F.IsThinLocal) (h3 : ∀ f, F.thickness f ≤ 3) (h₀ : Γ₀.IsGl 2)
    (h₁ : Γ₁.IsGl 2) (dots : Fin F.numTriangles → ℕ) :
    KhovanovFoam.Foam (Γ₀.thinWeb h₀) (Γ₁.thinWeb h₁) where
  numTriangles := Fintype.card {t // F.toFoam.thinSign t ≠ 0}
  vertex := F.toFoam.thinVertex (Fintype.equivFin _).symm
  dots t := dots ((Fintype.equivFin {t // F.toFoam.thinSign t ≠ 0}).symm t).1
  isComplex := h.isComplex _ h3
  isBetween := isBetween_thin _ h3 h₀ h₁

end FoamBetween

end GlFoam
