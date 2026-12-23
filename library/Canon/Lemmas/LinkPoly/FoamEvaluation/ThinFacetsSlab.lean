/-
The thin facets of a foam between webs that is part of a coloured closed foam.
-/
import Canon.LinkPoly.FoamEvaluation.StateSpace
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThinFacetsLocal

/-!
# Thin facets of a foam between webs

A foam between webs of which some closure has a colouring by three pigments inherits the laws of
its thin facets at the vertices inside the slab; at the vertices in the two planes they follow from
the product structure there.

## Main definitions and results

* `GlFoam.FoamBetween.IsThinLocal`: the laws.
* `GlFoam.FoamBetween.IsThinLocal.thinConnectedAt`: what they say at every vertex.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The sign of a triangle of the lower foam in a stack. -/
theorem thinSign_stack_castAdd (t : Fin F.numTriangles) :
    (F.stack G).toFoam.thinSign (Fin.castAdd G.numTriangles t) = F.toFoam.thinSign t := by
  have h : (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.castAdd G.numTriangles t)) =
      F.thickness (F.toFoam.facet t) := F.stackLabel_lowerSide G (t, 0)
  unfold Foam.thinSign
  rw [h]

/-- The sign of a triangle of the upper foam in a stack. -/
theorem thinSign_stack_natAdd (t : Fin G.numTriangles) :
    (F.stack G).toFoam.thinSign (Fin.natAdd F.numTriangles t) = G.toFoam.thinSign t := by
  have h : (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.natAdd F.numTriangles t)) =
      G.thickness (G.toFoam.facet t) := F.stackLabel_upperSide G (t, 0)
  unfold Foam.thinSign
  rw [h]

/-- The laws of the thin facets at the vertices: inside the slab the triangles at a vertex are
connected, and at most one binding of thicknesses `1`, `1`, `2` starts at a vertex and at most one
ends. -/
structure IsThinLocal (F : FoamBetween Γ₀ Γ₁) : Prop where
  connected : ∀ v : (ℝ × ℝ) × ℝ, 0 < v.2 → v.2 < 1 → F.toFoam.ThinConnectedAt v
  unique : ∀ (s s' : F.toFoam.Side) (b : Bool), F.toFoam.IsThinBinding s →
    F.toFoam.IsThinBinding s' → dartPoint F.vertex (s, b) = dartPoint F.vertex (s', b) → s = s'

/-- The laws hold in a closed foam with a colouring by three pigments. -/
theorem isThinLocal_of_empty (F : FoamBetween PlaneWeb.empty PlaneWeb.empty)
    (c : Colouring 3 F.toFoam) : F.IsThinLocal where
  connected v _ _ := Foam.thinConnectedAt_of_isClosed F.isClosed_of_empty c v
  unique _ _ _ hs hs' h := hs.eq_of_dartPoint_eq hs' (fun x _ => F.isClosed_of_empty x) h

variable {F G}

/-- The laws pass to the lower part of a stack. -/
theorem IsThinLocal.lower (h : (F.stack G).IsThinLocal) : F.IsThinLocal where
  connected v h0 h1 := by
    refine Foam.ThinConnectedAt.of_transport (H := (F.stack G).toFoam) (F.isTransport_lower G)
      (F.thinSign_stack_castAdd G) (F.isFull_lower G h0.le h1) (h.connected _ ?_ ?_) <;>
      simp only [lowerHalf] <;> linarith
  unique s s' b hs hs' e := by
    have key : ∀ x, F.toFoam.IsThinBinding x →
        (F.stack G).toFoam.IsThinBinding (F.lowerSide G x) := by
      rintro x ⟨hx, h0, h1, h2⟩
      refine ⟨(F.isThick_lowerSide G x).2 hx, (F.thinSign_stack_castAdd G _).trans h0, ?_, ?_⟩
      · rw [show (F.stack G).prev (F.lowerSide G x) = _ from F.stackNext_lowerSide G x]
        exact (F.thinSign_stack_castAdd G _).trans h1
      · rw [show (F.stack G).prev (F.lowerSide G x) = _ from F.stackNext_lowerSide G x,
          show (F.stack G).prev (F.lowerSide G (F.prev x)) = _ from F.stackNext_lowerSide G _]
        exact (F.thinSign_stack_castAdd G _).trans h2
    refine F.lowerSide_injective G (h.unique _ _ b (key s hs) (key s' hs') ?_)
    exact ((F.isTransport_lower G).dartPoint_map (s, b)).trans
      ((congrArg lowerHalf e).trans ((F.isTransport_lower G).dartPoint_map (s', b)).symm)

/-- The laws pass to the upper part of a stack. -/
theorem IsThinLocal.upper (h : (F.stack G).IsThinLocal) : G.IsThinLocal where
  connected v h0 h1 := by
    refine Foam.ThinConnectedAt.of_transport (H := (F.stack G).toFoam) (F.isTransport_upper G)
      (F.thinSign_stack_natAdd G) (F.isFull_upper G h0 h1.le) (h.connected _ ?_ ?_) <;>
      simp only [upperHalf] <;> linarith
  unique s s' b hs hs' e := by
    have key : ∀ x, G.toFoam.IsThinBinding x →
        (F.stack G).toFoam.IsThinBinding (F.upperSide G x) := by
      rintro x ⟨hx, h0, h1, h2⟩
      refine ⟨(F.isThick_upperSide G x).2 hx, (F.thinSign_stack_natAdd G _).trans h0, ?_, ?_⟩
      · rw [show (F.stack G).prev (F.upperSide G x) = _ from F.stackNext_upperSide G x]
        exact (F.thinSign_stack_natAdd G _).trans h1
      · rw [show (F.stack G).prev (F.upperSide G x) = _ from F.stackNext_upperSide G x,
          show (F.stack G).prev (F.upperSide G (G.prev x)) = _ from F.stackNext_upperSide G _]
        exact (F.thinSign_stack_natAdd G _).trans h2
    refine F.upperSide_injective G (h.unique _ _ b (key s hs) (key s' hs') ?_)
    exact ((F.isTransport_upper G).dartPoint_map (s, b)).trans
      ((congrArg upperHalf e).trans ((F.isTransport_upper G).dartPoint_map (s', b)).symm)

/-- At a point of a plane near which the foam is a product the thin triangles are connected:
through the centres of the fans and the upright edge. -/
theorem thinConnectedAt_of_fan {F : Foam ((ℝ × ℝ) × ℝ)} {E : Type} {a b : E → ℝ × ℝ} {z z' : ℝ}
    (hz : z ≠ z') {fan : E × Fin 4 → Fin F.numTriangles}
    (hth : ∀ e i j, F.thinSign (fan (e, i)) = F.thinSign (fan (e, j)))
    (hfan : ∀ e j, ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) (p : ℝ × ℝ) :
    F.ThinConnectedAt (p, z) := by
  choose r hr using hfan
  have hmid : (z + z') / 2 ≠ z := fun h => hz (by linarith)
  have key : ∀ x : {t // F.thinSign t ≠ 0} × Fin 3, F.vertex x.1 x.2 = (p, z) →
      ∃ y : {t // F.thinSign t ≠ 0} × Fin 3,
        CornerAdj (fun t : {t // F.thinSign t ≠ 0} => F.vertex t) x y ∧
          ∃ i, i ≠ y.2 ∧ F.vertex y.1 i = (p, z') := by
    rintro ⟨⟨t, ht⟩, k⟩ hx
    obtain ⟨⟨e, j⟩, rfl⟩ := hcover t k (congrArg Prod.snd hx)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + r e j := ⟨k - r e j, by simp⟩
    have hx' : collarFan (a e) (b e) z z' j m = (p, z) := (hr e j m).symm.trans hx
    have hm : m ≠ 2 := by
      rintro rfl
      have := congrArg Prod.snd hx'
      fin_cases j <;> exact hmid this
    have hcentre : F.vertex (fan (e, j)) (2 + r e j) =
        ((1 / 2 : ℝ) • (a e + b e), (z + z') / 2) := by
      rw [hr]
      fin_cases j <;> rfl
    have hp : p = a e ∨ p = b e := by
      fin_cases j <;> fin_cases m <;> simp_all [collarFan]
    have adj : ∀ j' m' i, m' ≠ 2 → i ≠ m' → collarFan (a e) (b e) z z' j' m' = (p, z) →
        collarFan (a e) (b e) z z' j' i = (p, z') →
        collarFan (a e) (b e) z z' j' 2 = ((1 / 2 : ℝ) • (a e + b e), (z + z') / 2) →
        ∃ y : {t // F.thinSign t ≠ 0} × Fin 3, CornerAdj (fun t : {t // F.thinSign t ≠ 0} =>
          F.vertex t) (⟨fan (e, j), ht⟩, m + r e j) y ∧
            ∃ i, i ≠ y.2 ∧ F.vertex y.1 i = (p, z') := by
      intro j' m' i hm' hi h1 h2 h3
      refine ⟨(⟨fan (e, j'), hth e j j' ▸ ht⟩, m' + r e j'), cornerAdj_iff.2 ⟨?_, 2 + r e j,
        2 + r e j', by simpa using hm.symm, by simpa using hm'.symm, ?_⟩, i + r e j',
        by simpa using hi, (hr e j' i).trans h2⟩
      · exact hx.trans ((hr e j' m').trans h1).symm
      · exact hcentre.trans ((hr e j' 2).trans h3).symm
    rcases hp with rfl | rfl
    · exact adj 3 1 0 (by decide) (by decide) rfl rfl rfl
    · exact adj 1 0 1 (by decide) (by decide) rfl rfl rfl
  intro x y hx hy
  obtain ⟨x', hxx, i, hi, hx'⟩ := key x hx
  obtain ⟨y', hyy, j, hj, hy'⟩ := key y hy
  refine (Relation.EqvGen.rel _ _ hxx).trans _ _ _ (.trans _ _ _ (.rel _ _
    (cornerAdj_iff.2 ⟨?_, i, j, hi, hj, hx'.trans hy'.symm⟩)) ((Relation.EqvGen.rel _ _ hyy).symm))
  exact hxx.1.symm.trans (hx.trans (hy.symm.trans hyy.1))

/-- The thin triangles at every vertex are connected. -/
theorem IsThinLocal.thinConnectedAt (h : F.IsThinLocal) (t : Fin F.numTriangles) (k : Fin 3) :
    F.toFoam.ThinConnectedAt (F.vertex t k) := by
  have hv := F.height_mem t k
  by_cases h1 : (F.vertex t k).2 = 1
  · obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.upper_collar
    rw [show F.vertex t k = ((F.vertex t k).1, 1) from Prod.ext rfl h1]
    refine thinConnectedAt_of_fan (z' := 1 - ε) (by linarith [hε.1]) (fun e i j => ?_)
      (fun e j => (hfan e j).2) hcover _
    unfold Foam.thinSign
    rw [(hfan e i).1, (hfan e j).1]
  by_cases h0 : (F.vertex t k).2 = 0
  · obtain ⟨ε, hε, fan, hfan, hcover⟩ := F.lower_collar
    rw [show F.vertex t k = ((F.vertex t k).1, 0) from Prod.ext rfl h0]
    refine thinConnectedAt_of_fan (z' := ε) (by linarith [hε.1]) (fun e i j => ?_)
      (fun e j => (hfan e j).2) hcover _
    unfold Foam.thinSign
    rw [(hfan e i).1, (hfan e j).1]
  · exact h.connected _ (lt_of_le_of_ne hv.1 (Ne.symm h0)) (lt_of_le_of_ne hv.2 h1)

end FoamBetween

end GlFoam
