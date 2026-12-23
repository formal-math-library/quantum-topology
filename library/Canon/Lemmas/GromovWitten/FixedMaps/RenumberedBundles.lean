/-
The bundles over the fixed stable maps with a graph that is numbered anew.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CarriedBundle
import Canon.Lemmas.GromovWitten.FixedMaps.Renumbering
import Canon.Lemmas.GromovWitten.FixedMaps.VirtualNormal
import Canon.Lemmas.GromovWitten.Hodge.Relabel

/-!
# Renumberings keep the Euler classes

A renumbering of the graph of a fixed map permutes the moduli spaces of the curves at the vertices
and the numbers of their marked points.  It carries the torus bundles over their product that make
up the virtual normal bundle to each other.

## Main definitions

* `GromovWitten.FixedMaps.IsRenumbering.Carries`: it carries one torus bundle to another.

## Main results

* `GromovWitten.FixedMaps.IsRenumbering.carries_conifoldSections`, `carries_conifoldObstructions`,
  `carries_defBundle`, `carries_autBundle`, `carries_markBundle`.
* `GromovWitten.FixedMaps.IsRenumbering.pullback_virtualClass`, `pullback_normalClass`.
-/

open Finset FurtherTheory Function GromovWitten.TorusKnotBrane FurtherNotions
open StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

section Relabel

variable {g g' n n' : ℕ} (hg : g = g') (σ : Fin n ≃ Fin n') (h : 2 < 2 * g + n)

include h

/-- The cotangent line classes follow the marked points. -/
theorem evenPullback_relabelModuli_cotangentClass (i : Fin n) :
    evenPullback (relabelModuli hg σ : C(Moduli g n, Moduli g' n')) (cotangentClass (σ i)) =
      cotangentClass i := by
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  have h1 := (psiGluingFacts_of_isDeligneMumford DeligneMumford.isDeligneMumford_data).relabel g n h
    σ (σ i)
  rw [DeligneMumford.psiClass_data, DeligneMumford.psiClass_data, σ.symm_apply_apply] at h1
  refine Subtype.ext (Eq.trans ?_ h1)
  exact congrArg (ComplexCohomology.pullback · _) (DeligneMumford.relabel_eq σ).symm

/-- The Euler class of the dual of the Hodge bundle does not depend on the labels. -/
theorem evenPullback_relabelModuli_dualHodgeClass (w : ℂ) :
    evenPullback (relabelModuli hg σ : C(Moduli g n, Moduli g' n')) (dualHodgeClass g' n' w) =
      dualHodgeClass g n w := by
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  have h1 : (existsUnique_hodgeClasses g n).choose = hodgeClass g n :=
    (existsUnique_hodgeClasses g n).unique (existsUnique_hodgeClasses g n).choose_spec.1
      (isHodgeClasses_hodgeClass g n)
  rw [dualHodgeClass, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, h1]
  exact congrArg _ (evenPullback_relabelMap_hodgeClass σ h j)

end Relabel

/-- The tensor products of carried bundles with a line of the torus. -/
theorem TorusBundle.Carries.twist {V V' : Type} {g n : V → ℕ} {g' n' : V' → ℕ}
    {hg : ∀ v, 2 < 2 * g v + n v} {hg' : ∀ v, 2 < 2 * g' v + n' v}
    {φ : evenRing (∀ v, Moduli (g' v) (n' v)) →ₐ[ℂ] evenRing (∀ v, Moduli (g v) (n v))}
    {B : TorusBundle g n} {B' : TorusBundle g' n'} (h : Carries hg hg' φ B B') (z : ℂ) :
    Carries hg hg' φ (B.twist z) (B'.twist z) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => ⟨congrArg (· + z) (he i).1, (he i).2⟩⟩

variable {g d h n a b e : ℕ} {Γ Γ' : FixedGraph g d h a b e} {m m' : Fin n → Fin a ⊕ Fin b}
  {ρ : Renumbering a b e}

namespace IsRenumbering

variable (hρ : IsRenumbering ρ Γ m Γ' m')

/-- The pull back of classes along the map of the moduli spaces. -/
abbrev pullback : evenRing (∀ v, Moduli (Γ'.genus v) (numPoints Γ' m' v)) →ₐ[ℂ]
    evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  evenPullback (hρ.homeomorph : C(_, _))

/-- A class of the curve at one vertex. -/
theorem pullback_atVertex (v : Fin a ⊕ Fin b)
    (c : evenRing (Moduli (Γ'.genus (ρ.vertex v)) (numPoints Γ' m' (ρ.vertex v)))) :
    hρ.pullback (atVertex Γ' m' (ρ.vertex v) c) = atVertex Γ m v (evenPullback
      (relabelModuli (congrArg Fin.val (hρ.genus v).symm) (hρ.label v) : C(_, _)) c) := by
  refine Subtype.ext ((AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ c.1).trans
    (Eq.trans ?_ (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ c.1).symm))
  exact congrArg (ComplexCohomology.pullback · c.1)
    (ContinuousMap.ext fun x => hρ.homeomorph_apply x v)

/-- The dual of the Hodge bundle. -/
theorem pullback_dualHodgeClass (v : Fin a ⊕ Fin b) (w : ℂ) :
    hρ.pullback (atVertex Γ' m' (ρ.vertex v) (dualHodgeClass _ _ w)) =
      atVertex Γ m v (dualHodgeClass _ _ w) := by
  rw [pullback_atVertex, evenPullback_relabelModuli_dualHodgeClass _ _ (two_lt_numPoints Γ m v)]

/-- The place of an end of a cover or a marked point. -/
theorem place_slot {x : Fin e × Bool ⊕ Fin (h + n)}
    (hx : ¬ IsPoint Γ m (FixedMaps.slotVertex Γ m x)) :
    place Γ' m' (ρ.slot x) = hρ.label _ ⟨place Γ m x, place_lt Γ m hx⟩ :=
  place_eq Γ' m' ((hρ.getElem?_slots_label hx _ _).2 (getElem?_place Γ m x))

/-- The tangent line at an end of a cover or a marked point. -/
theorem pullback_tangentBundle {x : Fin e × Bool ⊕ Fin (h + n)}
    (hx : ¬ IsPoint Γ m (FixedMaps.slotVertex Γ m x))
    (hx' : ¬ IsPoint Γ' m' (FixedMaps.slotVertex Γ' m' (ρ.slot x))) (w : ℂ) :
    hρ.pullback (atVertex Γ' m' _ ((tangentBundle ⟨place Γ' m' (ρ.slot x),
        place_lt Γ' m' hx'⟩).eulerAt (two_lt_numPoints Γ' m' _) w)) =
      atVertex Γ m _ ((tangentBundle ⟨place Γ m x, place_lt Γ m hx⟩).eulerAt
        (two_lt_numPoints Γ m _) w) := by
  have key {v' : Fin a ⊕ Fin b} (hv' : v' = ρ.vertex (FixedMaps.slotVertex Γ m x))
      (y' : Fin (numPoints Γ' m' v')) (hy' : (y' : ℕ) = hρ.label _ ⟨place Γ m x, place_lt Γ m hx⟩) :
      hρ.pullback (atVertex Γ' m' v' (cotangentClass y')) =
        atVertex Γ m _ (cotangentClass ⟨place Γ m x, place_lt Γ m hx⟩) := by
    subst hv'
    rw [pullback_atVertex, Fin.ext hy',
      evenPullback_relabelModuli_cotangentClass _ _ (two_lt_numPoints Γ m _)]
  rw [eulerAt_tangentBundle, eulerAt_tangentBundle, map_sub, map_sub, map_sub,
    key (hρ.slotVertex x) _ (hρ.place_slot hx), AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]

/-- A renumbering **carries one torus bundle to another** if their summands correspond. -/
abbrev Carries (B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m))
    (B' : TorusBundle (fun v => (Γ'.genus v : ℕ)) (numPoints Γ' m')) : Prop :=
  TorusBundle.Carries (two_lt_numPoints Γ m) (two_lt_numPoints Γ' m') hρ.pullback B B'

/-! ### The bundles of the virtual normal bundle -/

/-- The new number of the end of a cover. -/
abbrev coverEnd (ρ : Renumbering a b e) : Equiv.Perm (Fin e × Bool) :=
  ρ.2.2.prodCongr (Equiv.refl _)

include hρ in
theorem slotVertex_coverEnd (s : Fin e × Bool) :
    FixedMaps.slotVertex Γ' m' (.inl (coverEnd ρ s)) =
      ρ.vertex (FixedMaps.slotVertex Γ m (.inl s)) :=
  hρ.slotVertex (.inl s)

include hρ in
theorem mem_coverEnds {v : Fin a ⊕ Fin b} {s : Fin e × Bool} :
    coverEnd ρ s ∈ coverEnds Γ' m' (ρ.vertex v) ↔ s ∈ coverEnds Γ m v := by
  rw [coverEnds, coverEnds, mem_filter_univ, mem_filter_univ, hρ.slotVertex_coverEnd,
    ρ.vertex.apply_eq_iff_eq]

include hρ in
theorem card_coverEnds (v : Fin a ⊕ Fin b) :
    (coverEnds Γ' m' (ρ.vertex v)).card = (coverEnds Γ m v).card :=
  (card_equiv (coverEnd ρ) fun _ => hρ.mem_coverEnds.symm).symm

include hρ in
theorem endWeight_coverEnd (t : ℂ) (s : Fin e × Bool) :
    endWeight Γ' t (coverEnd ρ s) = endWeight Γ t s :=
  congrArg (fun d : Fin _ => _ / ((d : ℕ) : ℂ)) (hρ.degree s.1)

include hρ in
theorem sum_endWeight (t : ℂ) (v : Fin a ⊕ Fin b) :
    ∑ s ∈ coverEnds Γ' m' (ρ.vertex v), endWeight Γ' t s = ∑ s ∈ coverEnds Γ m v, endWeight Γ t s :=
  (sum_equiv (coverEnd ρ) (fun _ => hρ.mem_coverEnds.symm)
    fun s _ => (hρ.endWeight_coverEnd t s).symm).symm

/-- The vertices that are curves. -/
def curveVertex : CurveVertex Γ m ≃ CurveVertex Γ' m' :=
  ρ.vertex.subtypeEquiv fun _ => not_congr hρ.isPoint_iff.symm

/-- The points at which two covers meet. -/
def doublePoint : DoublePoint Γ m ≃ DoublePoint Γ' m' :=
  ρ.vertex.subtypeEquiv fun v => and_congr hρ.isPoint_iff.symm (by rw [hρ.card_coverEnds])

/-- The inner coefficients on the covers. -/
theorem carries_cover (l : ℤ) {f f' : Fin e → ℤ → ℂ} (hf : ∀ k r, f' (ρ.2.2 k) r = f k r)
    {v v' : Fin e → Fin a ⊕ Fin b} : hρ.Carries
      (.pi fun k => .pi fun r : Ioo (0 : ℤ) (l * Γ.degree k) => .line (v k) (f k r))
      (.pi fun k => .pi fun r : Ioo (0 : ℤ) (l * Γ'.degree k) => .line (v' k) (f' k r)) :=
  .pi ρ.2.2 fun k => .pi (Equiv.subtypeEquivRight fun r => by rw [hρ.degree]) fun r =>
    .line (hf k r)

theorem carries_sectionBundle (t w : ℂ) (l : ℤ) :
    hρ.Carries (sectionBundle Γ m t w l) (sectionBundle Γ' m' t w l) := by
  refine .sum (.pi ρ.vertex fun v => .line ?_) (hρ.carries_cover l
    (f := fun k r => w - r * (t / (Γ.degree k : ℕ)))
    (f' := fun k r => w - r * (t / (Γ'.degree k : ℕ))) fun k r => ?_)
  · rw [ρ.isRight_vertex]
  · rw [hρ.degree]

/-- The dual of the Hodge bundle at a curve. -/
theorem pullback_hodgeBundle (v : Fin a ⊕ Fin b) (w : ℂ) :
    hρ.pullback (atVertex Γ' m' (ρ.vertex v) ((hodgeBundle _ _).dual.eulerAt
      (two_lt_numPoints Γ' m' _) w)) =
        atVertex Γ m v ((hodgeBundle _ _).dual.eulerAt (two_lt_numPoints Γ m _) w) := by
  rw [eulerAt_dual_hodgeBundle, eulerAt_dual_hodgeBundle, hρ.pullback_dualHodgeClass]

theorem carries_tangentObstruction (t : ℂ) :
    hρ.Carries (tangentObstruction Γ m t) (tangentObstruction Γ' m' t) := by
  refine .pi hρ.curveVertex fun v => ?_
  have hw : frameWeight t t 2 (hρ.curveVertex v).1.isRight = frameWeight t t 2 v.1.isRight :=
    congrArg _ (ρ.isRight_vertex v.1)
  exact .single hw (hρ.pullback_hodgeBundle v.1)

/-- The dual of the differentials with poles at the covers. -/
theorem pullback_poleBundle {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) (w : ℂ) :
    hρ.pullback (atVertex Γ' m' (ρ.vertex v)
      ((poleBundle _ (endMarks Γ' m' (ρ.vertex v) _)).dual.eulerAt (two_lt_numPoints Γ' m' _) w)) =
        atVertex Γ m v
          ((poleBundle _ (endMarks Γ m v _)).dual.eulerAt (two_lt_numPoints Γ m _) w) := by
  rw [eulerAt_dual_poleBundle, eulerAt_dual_poleBundle, card_endMarks Γ m hv,
    card_endMarks Γ' m' (mt hρ.isPoint_iff.1 hv), hρ.card_coverEnds, map_mul, map_mul, map_mul,
    AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, hρ.pullback_dualHodgeClass]

theorem carries_obstructionBundle (t w : ℂ) (l : ℤ) :
    hρ.Carries (obstructionBundle Γ m t w l) (obstructionBundle Γ' m' t w l) := by
  have hw (v : Fin a ⊕ Fin b) : frameWeight t w l (ρ.vertex v).isRight =
      frameWeight t w l v.isRight := congrArg _ (ρ.isRight_vertex v)
  refine .sum (.pi hρ.curveVertex fun v => .single (hw v.1) (hρ.pullback_poleBundle v.2)) (.sum
    (.pi hρ.doublePoint fun v => .line (hw v.1)) (hρ.carries_cover (-l)
      (f := fun k r => w + r * (t / (Γ.degree k : ℕ)))
      (f' := fun k r => w + r * (t / (Γ'.degree k : ℕ))) fun k r => ?_))
  rw [hρ.degree]

/-- The tangent lines at the covers that end on a curve. -/
theorem pullback_endMark (s : CurveEnd Γ m)
    (hs : ¬ IsPoint Γ' m' (FixedMaps.slotVertex Γ' m' (.inl (coverEnd ρ s.1)))) (w : ℂ) :
    hρ.pullback (atVertex Γ' m' _ ((tangentBundle (endMark (Γ := Γ') (m := m') ⟨_, hs⟩)).eulerAt
      (two_lt_numPoints Γ' m' _) w)) =
        atVertex Γ m _ ((tangentBundle (endMark s)).eulerAt (two_lt_numPoints Γ m _) w) :=
  hρ.pullback_tangentBundle (x := .inl s.1) s.2 hs w

theorem carries_defBundle (t : ℂ) : hρ.Carries (defBundle Γ m t) (defBundle Γ' m' t) := by
  refine .sum (.pi ((coverEnd ρ).subtypeEquiv fun s => ?_) fun s => ?_)
    (.pi hρ.doublePoint fun v => .line (hρ.sum_endWeight t v.1))
  · rw [hρ.slotVertex_coverEnd, hρ.isPoint_iff]
  · exact .single (hρ.endWeight_coverEnd t s.1) (hρ.pullback_endMark s _)

theorem carries_autBundle (t : ℂ) : hρ.Carries (autBundle Γ m t) (autBundle Γ' m' t) := by
  refine .pi ((coverEnd ρ).subtypeEquiv fun s => ?_) fun s => .line (hρ.endWeight_coverEnd t s.1)
  rw [hρ.slotVertex_coverEnd, hρ.isPoint_iff, hρ.length_slots]

theorem carries_markBundle (t : ℂ) (y : Fin (h + n)) :
    hρ.Carries (markBundle Γ m t y) (markBundle Γ' m' t y) := by
  have h1 : FixedMaps.slotVertex Γ' m' (.inr y) = ρ.vertex (FixedMaps.slotVertex Γ m (.inr y)) :=
    hρ.slotVertex (.inr y)
  have h2 : IsPoint Γ' m' (FixedMaps.slotVertex Γ' m' (.inr y)) ↔
      IsPoint Γ m (FixedMaps.slotVertex Γ m (.inr y)) := by rw [h1, hρ.isPoint_iff]
  by_cases hy : IsPoint Γ m (FixedMaps.slotVertex Γ m (.inr y))
  · rw [markBundle, markBundle, dif_pos hy, dif_pos (h2.2 hy)]
    refine .line ?_
    rw [h1, hρ.sum_endWeight]
  · rw [markBundle, markBundle, dif_neg hy, dif_neg (mt h2.1 hy)]
    exact .single rfl (hρ.pullback_tangentBundle (x := .inr y) hy (mt h2.1 hy))

theorem carries_conifoldSections (t : ℂ) (α : Fin 3 → ℂ) :
    hρ.Carries (conifoldSections Γ m t α) (conifoldSections Γ' m' t α) :=
  .pi (Equiv.refl _) fun i => hρ.carries_sectionBundle t (α i) (lineDegree i)

theorem carries_conifoldObstructions (t : ℂ) (α : Fin 3 → ℂ) :
    hρ.Carries (conifoldObstructions Γ m t α) (conifoldObstructions Γ' m' t α) :=
  .sum (hρ.carries_tangentObstruction t) (.sum (hρ.carries_obstructionBundle t (α 1) (-1))
    (hρ.carries_obstructionBundle t (α 2) (-1)))

theorem carries_nodeBundle (x : Fin h → ℂ) (t : ℂ) :
    hρ.Carries (nodeBundle Γ m x t) (nodeBundle Γ' m' x t) :=
  .pi (Equiv.refl _) fun i => (hρ.carries_markBundle t (i.castAdd n)).twist (x i)

theorem carries_nodeTangent (α : Fin 3 → ℂ) :
    hρ.Carries (nodeTangent Γ m α) (nodeTangent Γ' m' α) :=
  .pi (Equiv.refl _) fun _ => .pi (Equiv.refl _) fun _ => .line rfl

/-- **Renumberings keep the virtual class.** -/
theorem pullback_virtualClass (t : ℂ) (α : Fin 3 → ℂ) :
    hρ.pullback (virtualClass Γ' m' t α) = virtualClass Γ m t α :=
  ((hρ.carries_conifoldObstructions t α).restrict (· = 0)).eulerClass

/-- **Renumberings keep the Euler class of the virtual normal bundle.** -/
theorem pullback_normalClass (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) :
    hρ.pullback (normalClass Γ' m' x t α) = normalClass Γ m x t α :=
  TorusBundle.Carries.eulerClass_mul_inverse
    ((hρ.carries_conifoldSections t α).sum ((hρ.carries_defBundle t).sum
      (hρ.carries_nodeBundle x t)))
    ((hρ.carries_conifoldObstructions t α).sum ((hρ.carries_autBundle t).sum
      (hρ.carries_nodeTangent α)))

end IsRenumbering

end GromovWitten.FixedMaps
