/-
The thin facets of a foam without facets of thickness three.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEnds
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThinFacetsSlab

/-!
# Foams with thicknesses one and two

In a foam between webs with no facet thicker than two all facets are thin, so the laws of its thin
facets hold without a colouring.

## Main results

* `GlFoam.FoamBetween.isThinLocal_of_thickness_le`: the laws.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

/-- The triangles at a vertex of a foam are connected through their sides there. -/
theorem Foam.eqvGen_cornerAdj {α : Type} [DecidableEq α] (F : Foam α) {a b : F.Side}
    (h : F.vertex a.1 a.2 = F.vertex b.1 b.2) : Relation.EqvGen (CornerAdj F.vertex) a b := by
  have hconn : (linkGraph F.vertex (F.vertex a.1 a.2)).Connected :=
    (F.link _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)).elim And.left fun h => h.1.connected
  have hn : ∀ x : F.Side, F.vertex x.1 x.2 = F.vertex a.1 a.2 →
      F.vertex x.1 (x.2 + 1) ∈ neighbours F.vertex (F.vertex a.1 a.2) := fun x hx =>
    ⟨x, by rw [edge, tail, head, hx]⟩
  have key : ∀ {y z : neighbours F.vertex (F.vertex a.1 a.2)},
      (linkGraph F.vertex (F.vertex a.1 a.2)).Walk y z → ∀ x x' : F.Side,
        F.vertex x.1 x.2 = F.vertex a.1 a.2 → F.vertex x'.1 x'.2 = F.vertex a.1 a.2 →
        (∃ i, i ≠ x.2 ∧ F.vertex x.1 i = y) → (∃ i, i ≠ x'.2 ∧ F.vertex x'.1 i = z) →
        Relation.EqvGen (CornerAdj F.vertex) x x' := by
    intro y z p
    induction p with
    | nil =>
      rintro x x' hx hx' ⟨i, hi, hy⟩ ⟨i', hi', hy'⟩
      exact .rel _ _ (cornerAdj_iff.2 ⟨hx.trans hx'.symm, i, i', hi, hi', hy.trans hy'.symm⟩)
    | @cons y u z hadj p ih =>
      rintro x x' hx hx' ⟨i, hi, hy⟩ hz
      obtain ⟨hne, t, ⟨k, hk⟩, ⟨m, hm⟩, n, hn⟩ := hadj
      have hv : ∀ w : neighbours F.vertex (F.vertex a.1 a.2), (w : α) ≠ F.vertex a.1 a.2 := by
        rintro ⟨w, r, hr⟩ rfl
        exact tail_ne_head r ((Sym2.eq_iff.1 hr).elim (fun h => h.1.trans h.2.symm)
          fun h => h.1.trans h.2.symm)
      refine .trans _ (t, k) _ (.rel _ _ (cornerAdj_iff.2 ⟨hx.trans hk.symm, i, m, hi, ?_,
        hy.trans hm.symm⟩)) (ih (t, k) x' hk hx' ⟨n, ?_, hn⟩ hz)
      · rintro rfl
        exact hv y (hm.symm.trans hk)
      · rintro rfl
        exact hv u (hn.symm.trans hk)
  obtain ⟨p⟩ := hconn.preconnected ⟨_, hn a rfl⟩ ⟨_, hn b h.symm⟩
  exact key p a b rfl h.symm ⟨_, by simp, rfl⟩ ⟨_, by simp, rfl⟩

namespace FoamBetween

variable {Γ₀ Γ₁ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁)

/-- A foam between webs without facets of thickness above two has the laws of thin facets. -/
theorem isThinLocal_of_thickness_le (h : ∀ f, F.thickness f ≤ 2) : F.IsThinLocal where
  connected v _ _ := by
    have h0 : ∀ t, F.toFoam.thinSign t ≠ 0 := fun t => by
      have h1 := F.thickness_pos (F.toFoam.facet t)
      have h2 := h (F.toFoam.facet t)
      unfold Foam.thinSign
      split_ifs <;> omega
    intro a b ha hb
    have key : ∀ {x y : F.toFoam.Side}, Relation.EqvGen (CornerAdj F.vertex) x y →
        Relation.EqvGen (CornerAdj fun t : {t // F.toFoam.thinSign t ≠ 0} => F.vertex t)
          (⟨x.1, h0 x.1⟩, x.2) (⟨y.1, h0 y.1⟩, y.2) := by
      intro x y h
      induction h with
      | rel x y h => exact .rel _ _ h
      | refl x => exact .refl _
      | symm x y _ ih => exact ih.symm _ _
      | trans x y z _ _ h₁ h₂ => exact h₁.trans _ _ _ h₂
    exact key (F.toFoam.eqvGen_cornerAdj (a := (a.1, a.2)) (b := (b.1, b.2)) (ha.trans hb.symm))
  unique s s' b hs hs' e := by
    by_cases hp : (dartPoint F.vertex (s, b)).2 = 0 ∨ (dartPoint F.vertex (s, b)).2 = 1
    · obtain ⟨w, -, hw⟩ := F.toSlab.exists_upright_of_binding (dartPoint F.vertex (s, b)).1 hp
      have hm : ∀ x : F.toFoam.Side, dartPoint F.vertex (x, b) ∈ edge F.vertex x := fun x => by
        cases b
        · exact Sym2.mem_mk_right _ _
        · exact Sym2.mem_mk_left _ _
      obtain ⟨x, -, hx⟩ := Foam.existsUnique_thick hs.1.1
      exact (hx s ⟨hs.1, rfl⟩).trans (hx s' ⟨hs'.1, (hw s' hs'.1.1 (e ▸ hm s')).trans
        (hw s hs.1.1 (hm s)).symm⟩).symm
    · refine hs.eq_of_dartPoint_eq hs' (fun x hx hb => hp ?_) e
      rcases F.boundary_mem_planes x hb with h | h <;>
        rcases Sym2.mem_iff.1 hx with h' | h' <;> rw [h'] <;> tauto

end FoamBetween

end GlFoam
