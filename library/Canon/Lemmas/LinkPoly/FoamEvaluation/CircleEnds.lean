/-
The bindings of a slab foam at its two planes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleContract
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamExchange

/-!
# Bindings at the boundary planes

Over a point of a bounding plane a slab foam has at most one binding edge, the upright
edge of the collar.  So at most one circle side of two given pigments ends or starts there.

* `GlFoam.SlabFoam.exists_upright_of_binding`: the upright edge.
* `GlFoam.SlabFoam.circleSide_eq_of_plane`: two circle sides at one point of a plane agree.
-/

namespace GlFoam

open Triangulation

/-- Along an edge at the outer point of a collar star a binding runs only at the upright edge. -/
theorem IsCollarStar.eq_tip_of_binding {E : Type} {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    {v tip : (ℝ × ℝ) × ℝ} {mid far : E → (ℝ × ℝ) × ℝ} {top side : E → Fin T}
    (h : IsCollarStar vertex v tip mid far top side) (hinj : ∀ t, Function.Injective (vertex t))
    (hfar : Function.Injective far) (hmf : ∀ e e', mid e ≠ far e') {s : Fin T × Fin 3}
    (hs : IsBinding vertex s) {w : (ℝ × ℝ) × ℝ} (hw : edge vertex s = s(v, w)) : w = tip := by
  classical
  by_contra hne
  have hvw : v ≠ w := by
    intro e
    have : tail vertex s = head vertex s := by
      rcases Sym2.eq_iff.1 hw with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, e]
    simpa using hinj s.1 this
  have hcard : Nat.card {t // v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t)} = 3 :=
    (card_sidesAlong_eq hinj hw).symm.trans hs
  obtain ⟨e, hmem⟩ : ∃ e, ∀ t, v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t) →
      t = top e ∨ t = side e := by
    by_cases hm : ∃ e, w = mid e
    · obtain ⟨e, rfl⟩ := hm
      refine ⟨e, fun t ht => ?_⟩
      obtain ⟨e', rfl | rfl⟩ := h.exhaust t ht.1
      · have := ht.2
        rw [h.range_top] at this
        rcases this with a | a | a
        · exact absurd a (h.mid_ne e).1
        · exact Or.inl (congrArg top (h.mid_injective a).symm)
        · exact absurd a (hmf e e')
      · have := ht.2
        rw [h.range_side] at this
        rcases this with a | a | a
        · exact absurd a (h.mid_ne e).1
        · exact Or.inr (congrArg side (h.mid_injective a).symm)
        · exact absurd a (h.mid_ne e).2
    · push Not at hm
      have hside : ∀ e', w ∉ Set.range (vertex (side e')) := by
        intro e' hmem
        rw [h.range_side] at hmem
        rcases hmem with a | a | a
        exacts [hvw a.symm, hm e' a, hne a]
      obtain ⟨⟨t, ht⟩⟩ : Nonempty {t // v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t)} :=
        (Nat.card_pos_iff.1 (by omega)).1
      have hfr : ∀ t, v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t) →
          ∃ e', t = top e' ∧ w = far e' := by
        intro t ht
        obtain ⟨e', rfl | rfl⟩ := h.exhaust t ht.1
        · have := ht.2
          rw [h.range_top] at this
          rcases this with a | a | a
          exacts [absurd a.symm hvw, absurd a (hm e'), ⟨e', rfl, a⟩]
        · exact absurd ht.2 (hside e')
      obtain ⟨e, -, he⟩ := hfr t ht
      refine ⟨e, fun t' ht' => ?_⟩
      obtain ⟨e', rfl, he'⟩ := hfr t' ht'
      exact Or.inl (congrArg top (hfar (he'.symm.trans he)))
  have hle : Nat.card {t // v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t)} ≤ 2 := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun t => (⟨t.1, ?_⟩ : {t // t ∈ ({top e, side e} : Finset (Fin T))}))
      fun a b hab => Subtype.ext (congrArg Subtype.val hab :)) ?_
    · simpa using hmem t.1 t.2
    · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Finset.card_le_two
  omega

namespace SlabFoam

variable {Γ₀ Γ₁ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) {N : ℕ}

/-- Over a point at a height of a plane all bindings lie along one upright edge, whose other end is
at another height. -/
theorem exists_upright_of_binding (p : ℝ × ℝ) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    ∃ w : (ℝ × ℝ) × ℝ, w.2 ≠ z ∧ ∀ s, IsBinding F.vertex s → (p, z) ∈ edge F.vertex s →
      edge F.vertex s = s((p, z), w) := by
  have core : ∀ (Γ : PlaneWeb) (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles)
      (a b : Fin Γ.numEdges → ℝ × ℝ),
      (∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e)) →
      ∀ z' : ℝ, z ≠ z' →
      (∀ e j, ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k) →
      (∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) →
      ∀ s, IsBinding F.vertex s → (p, z) ∈ edge F.vertex s →
        edge F.vertex s = s((p, z), (p, z')) := by
    intro Γ fan a b hab z' hne hfan hcov s hs hp
    obtain ⟨top, side, hstar⟩ := exists_isCollarStar fan a b hab hne hfan hcov p
    obtain ⟨w, hw⟩ := hp
    rw [hw, hstar.eq_tip_of_binding F.vertex_injective
      (fun e e' h => Γ.farEnd_injective (congrArg Prod.fst h))
      (fun e e' h => hne (by have := congrArg Prod.snd h; simp only at this; linarith)) hs hw]
  rcases hz with rfl | rfl
  · obtain ⟨ε, hε, fan, hfan, hcov⟩ := F.lower_collar
    exact ⟨(p, ε), ne_of_gt hε.1, core Γ₀ fan Γ₀.head Γ₀.tail (fun e => Or.inr ⟨rfl, rfl⟩) ε
      (ne_of_lt hε.1) (fun e j => (hfan e j).2) hcov⟩
  · obtain ⟨ε, hε, fan, hfan, hcov⟩ := F.upper_collar
    exact ⟨(p, 1 - ε), by simp [hε.1.ne'], core Γ₁ fan Γ₁.tail Γ₁.head
      (fun e => Or.inl ⟨rfl, rfl⟩) (1 - ε) (by linarith [hε.1]) (fun e j => (hfan e j).2) hcov⟩

variable {F} {c : Colouring N F.toFoam} {i j : Fin N}

/-- Two circle sides of two pigments at one point of a plane agree. -/
theorem circleSide_eq_of_plane {s s' : F.toFoam.Side} (hs : c.IsCircleSide i j s)
    (hs' : c.IsCircleSide i j s') {v : (ℝ × ℝ) × ℝ} (hv : v.2 = 0 ∨ v.2 = 1)
    (h : v ∈ edge F.vertex s) (h' : v ∈ edge F.vertex s') : s = s' := by
  obtain ⟨w, -, hw⟩ := F.exists_upright_of_binding v.1 hv
  exact (c.circleSide_eq_of_edge_eq hs hs' ((hw _ hs'.1.1 h').trans (hw _ hs.1.1 h).symm)).symm

end SlabFoam

end GlFoam
