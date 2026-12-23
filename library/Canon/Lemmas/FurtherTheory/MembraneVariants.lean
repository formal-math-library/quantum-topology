/-
Variants of membrane foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEmbedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepSymm
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRename

/-!
# Variants of membrane foams

Webs with all segments reversed, foams with the cyclic orders reversed, and membrane
triangulations turned over or with the middle plane lowered to a quarter.

* `FurtherTheory.Membrane.reversed`: a web with all its segments reversed.
* `FurtherTheory.Membrane.turned`: a foam with all cyclic orders reversed.
* `FurtherTheory.Membrane.turnedOver`: a foam reflected in the middle plane, its orders reversed.
* `FurtherTheory.Membrane.quarter`: the heights, with one half sent to a quarter.
-/

namespace FurtherTheory.Membrane

open GlFoam GlFoam.Triangulation

/-- A web with all its segments reversed. -/
def reversed (Γ : PlaneWeb) : PlaneWeb where
  numEdges := Γ.numEdges
  tail := Γ.head
  head := Γ.tail
  thickness := Γ.thickness
  thickness_pos := Γ.thickness_pos
  tail_ne_head e := (Γ.tail_ne_head e).symm
  meet e e' h := by
    rw [segment_symm ℝ (Γ.head e), segment_symm ℝ (Γ.head e'), Set.pair_comm (Γ.head e),
      Set.pair_comm (Γ.head e')]
    exact Γ.meet e e' h
  degree p hp := by
    rw [Set.union_comm] at hp
    simpa only [or_comm] using Γ.degree p hp
  flow p := (Γ.flow p).symm

section Turned

variable {α : Type} [DecidableEq α] (F : Foam α)

/-- Two steps back from a side of a binding stay at the binding. -/
theorem binding_prev {s : Fin F.numTriangles × Fin 3} (hs : IsBinding F.vertex s) :
    IsBinding F.vertex (F.prev s) := by
  rwa [IsBinding, sidesAlong, (F.prev_of_binding s hs).1]

/-- With the cyclic orders reversed the thick sides are the same. -/
theorem isThick_turned (s : Fin F.numTriangles × Fin 3) :
    IsThick F.vertex (fun x => F.prev (F.prev x)) s ↔ IsThick F.vertex F.prev s := by
  refine and_congr_right fun hs => ?_
  simp only [(F.prev_of_binding s hs).2.2]
  exact and_comm

/-- At a binding two sides that follow each other start at one point when both or neither is
thick. -/
theorem tail_eq_iff_thick {next : Fin F.numTriangles × Fin 3 → Fin F.numTriangles × Fin 3}
    {s : Fin F.numTriangles × Fin 3} (hs : IsBinding F.vertex s)
    (he : edge F.vertex (next s) = edge F.vertex s)
    (he' : edge F.vertex (next (next s)) = edge F.vertex s)
    (h3 : next (next (next s)) = s)
    (hthick : IsThick F.vertex next s ∨ IsThick F.vertex next (next s) ∨
      IsThick F.vertex next (next (next s))) :
    tail F.vertex (next s) = tail F.vertex s ↔
      (IsThick F.vertex next s ↔ IsThick F.vertex next (next s)) := by
  have hb : IsBinding F.vertex (next s) := by rwa [IsBinding, sidesAlong, he]
  have hb' : IsBinding F.vertex (next (next s)) := by rwa [IsBinding, sidesAlong, he']
  have two : ∀ x, edge F.vertex x = edge F.vertex s →
      tail F.vertex x = tail F.vertex s ∨ tail F.vertex x = head F.vertex s := fun x hx => by
    rcases Sym2.eq_iff.1 hx with ⟨e, -⟩ | ⟨e, -⟩
    exacts [Or.inl e, Or.inr e]
  have t0 : tail F.vertex s ≠ head F.vertex s := fun e =>
    absurd (F.vertex_injective _ e) (by simp)
  simp only [IsThick, hs, hb, hb', h3, true_and] at hthick ⊢
  rcases two _ he with e₁ | e₁ <;> rcases two _ he' with e₂ | e₂ <;>
    simp_all [t0.symm]

/-- A cyclic order at the bindings: three steps run round, and one side is thick. -/
def IsOrder (next : Fin F.numTriangles × Fin 3 → Fin F.numTriangles × Fin 3) : Prop :=
  ∀ s, IsBinding F.vertex s → edge F.vertex (next s) = edge F.vertex s ∧
    next (next (next s)) = s ∧ (IsThick F.vertex next s ∨ IsThick F.vertex next (next s) ∨
      IsThick F.vertex next (next (next s)))

/-- Two flags that agree when two propositions do, the first being the negation of the first
proposition: so is the second. -/
theorem flip_thick {b b' : Bool} {T T' : Prop} (h : b' = b ↔ (T ↔ T')) (hi : b = true ↔ ¬T) :
    b' = true ↔ ¬T' := by
  cases b <;> cases b' <;> simp_all

/-- With the cyclic orders reversed the turns run backwards. -/
theorem turnsTo_turned {next : Fin F.numTriangles × Fin 3 → Fin F.numTriangles × Fin 3}
    (hn : IsOrder F next) {d d' : (Fin F.numTriangles × Fin 3) × Bool}
    (h : TurnsTo F.vertex next d d') :
    TurnsTo F.vertex (fun x => next (next x)) d' d := by
  obtain ⟨hp, he, hb, hnb⟩ := h
  have hse : sidesAlong F.vertex d'.1 = sidesAlong F.vertex d.1 := by
    simp only [sidesAlong, he]
  refine ⟨hp.symm, he.symm, fun hd => ?_, fun hd => ?_⟩
  · have hd₁ : IsBinding F.vertex d.1 := by rwa [IsBinding, ← hse]
    obtain ⟨e₁, h3, t₁⟩ := hn _ hd₁
    have hd₂ : IsBinding F.vertex (next d.1) := by rwa [IsBinding, sidesAlong, e₁]
    obtain ⟨e₂, h3', -⟩ := hn _ hd₂
    have hd₃ : IsBinding F.vertex (next (next d.1)) := by
      rwa [IsBinding, sidesAlong, e₂.trans e₁]
    obtain ⟨e₃, h3'', t₃⟩ := hn _ hd₃
    obtain ⟨-, h3d, -⟩ := hn _ hd
    have hth : ∀ x, IsBinding F.vertex x →
        (IsThick F.vertex (fun y => next (next y)) x ↔ IsThick F.vertex next x) := fun x hx => by
      simp only [IsThick, (hn x hx).2.1]
      exact and_congr_right fun _ => and_comm
    rw [hth _ hd]
    have htd : tail F.vertex d.1 ≠ head F.vertex d.1 := fun e =>
      absurd (F.vertex_injective _ e) (by simp)
    have htd' := htd.symm
    -- the two ends of the edge at which the turn is made
    have ends : tail F.vertex d'.1 = tail F.vertex d.1 ↔ d'.2 = d.2 := by
      rcases d with ⟨s, b⟩
      rcases d' with ⟨s', b'⟩
      rcases Sym2.eq_iff.1 he with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
        cases b <;> cases b' <;> simp_all [dartPoint]
    rcases hb hd₁ with ⟨e, hi⟩ | ⟨e, hi⟩
    · left
      refine ⟨show d.1 = next (next d'.1) by rw [e, h3], ?_⟩
      rw [e] at ends ⊢
      exact flip_thick (ends.symm.trans (tail_eq_iff_thick F hd₁ e₁ (e₂.trans e₁) h3 t₁)) hi
    · right
      refine ⟨show d.1 = next (next (next (next d'.1))) by rw [h3d, e, h3], ?_⟩
      rw [e] at ends ⊢
      have key := tail_eq_iff_thick F hd₃ e₃ (by rw [h3]; exact e₁.trans (e₂.trans e₁).symm)
        h3'' t₃
      rw [h3, eq_comm, Iff.comm (a := IsThick F.vertex next (next (next d.1)))] at key
      exact (flip_thick (T := ¬ IsThick F.vertex next d.1)
        (T' := ¬ IsThick F.vertex next (next (next d.1)))
        ((ends.symm.trans key).trans not_iff_not.symm)
        (hi.trans not_not.symm)).trans not_not
  · have hd₁ : ¬ IsBinding F.vertex d.1 := by rwa [IsBinding, ← hse]
    rcases hnb hd₁ with e | e
    · exact Or.inl (Ne.symm e)
    · exact Or.inr (by rwa [IsBoundary, hse])

/-- Crossing a triangle twice at a corner comes back. -/
theorem otherCorner_otherCorner (d : (Fin F.numTriangles × Fin 3) × Bool) :
    otherCorner (otherCorner d) = d := by
  obtain ⟨⟨t, k⟩, b⟩ := d
  cases b <;> simp [otherCorner]

/-- The other side at a corner has the same point. -/
theorem dartPoint_otherCorner (d : (Fin F.numTriangles × Fin 3) × Bool) :
    dartPoint F.vertex (otherCorner d) = dartPoint F.vertex d := by
  obtain ⟨⟨t, k⟩, b⟩ := d
  cases b <;> simp [otherCorner, dartPoint, tail, head]

/-- Two steps back of the reversed order are one step back. -/
theorem turned_turned (s : Fin F.numTriangles × Fin 3) :
    F.prev (F.prev (F.prev (F.prev s))) = F.prev s := by
  by_cases hs : IsBinding F.vertex s
  · exact (F.prev_of_binding _ (binding_prev F hs)).2.2
  · simp only [F.prev_of_not_binding s hs]

/-- A foam with all cyclic orders reversed. -/
noncomputable def turned : Foam α where
  numTriangles := F.numTriangles
  vertex := F.vertex
  prev s := F.prev (F.prev s)
  vertex_injective := F.vertex_injective
  triangle_injective := F.triangle_injective
  sides_le := F.sides_le
  regular_opposite := F.regular_opposite
  prev_of_not_binding s hs := by simp only [F.prev_of_not_binding s hs]
  prev_of_binding s hs := by
    obtain ⟨e, hne, h3⟩ := F.prev_of_binding s hs
    refine ⟨((F.prev_of_binding _ (binding_prev F hs)).1).trans e,
      fun e' => hne ((congrArg F.prev e').symm.trans h3), ?_⟩
    rw [turned_turned F, h3]
  exists_thick s hs := by
    simp only [isThick_turned, turned_turned F]
    rcases F.exists_thick s hs with t | t | t
    exacts [Or.inl t, Or.inr (Or.inr t), Or.inr (Or.inl t)]
  thickness := F.thickness
  thickness_pos := F.thickness_pos
  flow s hs := by
    rw [turned_turned F, F.flow s ((isThick_turned F s).1 hs)]
    exact add_comm _ _
  link := F.link
  compatible v hv := by
    have h₁ : IsOrder F F.prev := fun x hx =>
      ⟨(F.prev_of_binding x hx).1, (F.prev_of_binding x hx).2.2, F.exists_thick x hx⟩
    have h₂ : IsOrder F fun x => F.prev (F.prev x) := fun x hx => by
      obtain ⟨e, -, h3⟩ := F.prev_of_binding x hx
      refine ⟨((F.prev_of_binding _ (binding_prev F hx)).1).trans e,
        by simp only [h3], ?_⟩
      simp only [isThick_turned, turned_turned F]
      rcases F.exists_thick x hx with t | t | t
      exacts [Or.inl t, Or.inr (Or.inr t), Or.inr (Or.inl t)]
    have hback : ∀ {d d' : (Fin F.numTriangles × Fin 3) × Bool},
        TurnsTo F.vertex (fun x => F.prev (F.prev x)) d d' → TurnsTo F.vertex F.prev d' d := by
      intro d d' h
      have := turnsTo_turned F h₂ h
      simpa only [turned_turned F] using this
    let σ : {d : (Fin F.numTriangles × Fin 3) × Bool // dartPoint F.vertex d = v} →
        {d : (Fin F.numTriangles × Fin 3) × Bool // dartPoint F.vertex d = v} := fun d =>
      ⟨otherCorner d.1, (dartPoint_otherCorner F _).trans d.2⟩
    have hσ : ∀ d, σ (σ d) = d := fun d => Subtype.ext (otherCorner_otherCorner F _)
    have e : LinkFace F.vertex (fun x => F.prev (F.prev x)) v ≃ LinkFace F.vertex F.prev v :=
      { toFun := Quot.lift (fun d => Quot.mk _ (σ d)) fun a b h => by
          refine (Quot.sound ?_).symm
          show TurnsTo F.vertex F.prev (otherCorner (σ b).1) (σ a).1
          simp only [σ, otherCorner_otherCorner]
          exact hback h
        invFun := Quot.lift (fun d => Quot.mk _ (σ d)) fun a b h => by
          refine (Quot.sound ?_).symm
          show TurnsTo F.vertex (fun x => F.prev (F.prev x)) (otherCorner (σ b).1) (σ a).1
          simp only [σ, otherCorner_otherCorner]
          exact turnsTo_turned F h₁ h
        left_inv := fun q => Quot.inductionOn q fun d => congrArg (Quot.mk _) (hσ d)
        right_inv := fun q => Quot.inductionOn q fun d => congrArg (Quot.mk _) (hσ d) }
    rw [IsCompatibleAt, Nat.card_congr e]
    exact F.compatible v hv

end Turned

/-- Reflection of the slab in its middle plane. -/
noncomputable def turnOver (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (v.1, 1 - v.2)

/-- Reflection of the slab in its middle plane is injective. -/
theorem turnOver_injective : Function.Injective turnOver := fun v w e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  exact Prod.ext e₁ (sub_right_injective e₂)

/-- A foam in the slab reflected in the middle plane, with its cyclic orders reversed. -/
noncomputable def turnedOver (F : Foam ((ℝ × ℝ) × ℝ)) : Foam ((ℝ × ℝ) × ℝ) :=
  (({ toFoam := turned F, decoration := fun _ => 1 } :
      DecoratedFoam ((ℝ × ℝ) × ℝ)).mapVertices turnOver_injective).toFoam

/-- The reflection as an affine map. -/
noncomputable def mirrorAffine : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
  ((LinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (-LinearMap.snd ℝ (ℝ × ℝ) ℝ)).toAffineMap +
    AffineMap.const ℝ _ ((0, 1) : (ℝ × ℝ) × ℝ)

/-- The affine map is the reflection. -/
theorem mirrorAffine_eq : ⇑mirrorAffine = turnOver := by
  funext p
  simp [mirrorAffine, turnOver, Prod.ext_iff]
  ring

/-- Reflection in a level plane changes the sign of determinants. -/
theorem det3_mirror (o a b c : (ℝ × ℝ) × ℝ) (o' : (ℝ × ℝ) × ℝ) :
    det3 (turnOver a - turnOver o) (turnOver b - turnOver o')
        (turnOver c - turnOver o') = -det3 (a - o) (b - o') (c - o') := by
  simp only [det3, turnOver, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The determinant changes sign with its last two arguments exchanged. -/
theorem det3_swap (d u v : (ℝ × ℝ) × ℝ) : det3 d v u = -det3 d u v := by
  simp only [det3]
  ring

/-- A foam in space that is turned over, with its orders reversed, lies in space again. -/
theorem turnedOver_isEmbedded {F : Foam ((ℝ × ℝ) × ℝ)} (hF : F.IsEmbedded id) :
    (turnedOver F).IsEmbedded id := by
  obtain ⟨-, hA, hI, hO⟩ := hF
  have hi : ∀ S T : Set ((ℝ × ℝ) × ℝ), turnOver '' S ∩ turnOver '' T =
      turnOver '' (S ∩ T) := fun S T => (Set.image_inter turnOver_injective).symm
  refine ⟨Set.injOn_id _, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
  · have := (hA t).map' mirrorAffine (by rw [mirrorAffine_eq]; exact turnOver_injective)
    rwa [mirrorAffine_eq] at this
  · have h₁ := hI t t'
    simp only [Function.id_comp, Set.image_id] at h₁
    simp only [Function.id_comp, Set.image_id]
    show convexHull ℝ (Set.range (turnOver ∘ F.vertex t)) ∩
        convexHull ℝ (Set.range (turnOver ∘ F.vertex t')) ⊆
      convexHull ℝ (Set.range (turnOver ∘ F.vertex t) ∩ Set.range (turnOver ∘ F.vertex t'))
    rw [Set.range_comp turnOver, Set.range_comp turnOver, hi, ← mirrorAffine_eq,
      ← AffineMap.image_convexHull, ← AffineMap.image_convexHull, ← AffineMap.image_convexHull,
      mirrorAffine_eq, hi]
    exact Set.image_mono h₁
  · have hs' : IsThick F.vertex F.prev s := (isThick_turned F s).1
      ((DecoratedFoam.isThick_mapVertices
        ({ toFoam := turned F, decoration := fun _ => 1 } : DecoratedFoam ((ℝ × ℝ) × ℝ))
        turnOver_injective s).1 hs)
    have h₀ := hO s hs'
    have h4 := turned_turned F s
    simp only [LeftHandOrder, RightHandOrder, id] at h₀
    show LeftHandOrder (turnOver (tail F.vertex s) - turnOver (head F.vertex s))
      (turnOver (F.vertex s.1 (s.2 + 2)) - turnOver (head F.vertex s))
      (turnOver (F.vertex (F.prev (F.prev (F.prev (F.prev s)))).1
        ((F.prev (F.prev (F.prev (F.prev s)))).2 + 2)) - turnOver (head F.vertex s))
      (turnOver (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2)) -
        turnOver (head F.vertex s))
    rw [h4]
    simp only [LeftHandOrder, RightHandOrder, det3_mirror]
    have sw := det3_swap (tail F.vertex s - head F.vertex s)
    simp only [← sw]
    tauto

/-- Turning over carries a product near the upper plane to one near the lower plane. -/
theorem turnedOver_lowerCollar {F : Foam ((ℝ × ℝ) × ℝ)} {Δ : PlaneWeb} {ε : ℝ}
    (h : F.HasUpperCollar Δ ε) : (turnedOver F).HasLowerCollar (reversed Δ) ε := by
  obtain ⟨fan, h₁, h₂⟩ := h
  refine ⟨fan, fun e j => ⟨(h₁ e j).1, ?_⟩, fun t k hk => h₂ t k ?_⟩
  · obtain ⟨r, hr⟩ := (h₁ e j).2
    refine ⟨r, fun k => ?_⟩
    show turnOver (F.vertex (fan (e, j)) (k + r)) = _
    rw [hr k]
    fin_cases j <;> fin_cases k <;> simp [collarFan, turnOver, reversed] <;> ring
  · change 1 - (F.vertex t k).2 = 0 at hk
    linarith

/-- Turning over carries a product near the lower plane to one near the upper plane. -/
theorem turnedOver_upperCollar {F : Foam ((ℝ × ℝ) × ℝ)} {Δ : PlaneWeb} {ε : ℝ}
    (h : F.HasLowerCollar Δ ε) : (turnedOver F).HasUpperCollar (reversed Δ) ε := by
  obtain ⟨fan, h₁, h₂⟩ := h
  refine ⟨fan, fun e j => ⟨(h₁ e j).1, ?_⟩, fun t k hk => h₂ t k ?_⟩
  · obtain ⟨r, hr⟩ := (h₁ e j).2
    refine ⟨r, fun k => ?_⟩
    show turnOver (F.vertex (fan (e, j)) (k + r)) = _
    rw [hr k]
    fin_cases j <;> fin_cases k <;> simp [collarFan, turnOver, reversed] <;> ring
  · change 1 - (F.vertex t k).2 = 1 at hk
    linarith

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- A step of two webs is one of the reversed webs round the quadrilateral taken backwards. -/
theorem step_reversed (h : IsSquareStep Γ Γ' P) :
    IsSquareStep (reversed Γ) (reversed Γ') (P ∘ Fin.rev) := by
  classical
  have hT : ∀ x, unionTail (reversed Γ) (reversed Γ') x = unionHead Γ Γ' x := by
    rintro (i | i) <;> rfl
  have hH : ∀ x, unionHead (reversed Γ) (reversed Γ') x = unionTail Γ Γ' x := by
    rintro (i | i) <;> rfl
  have hflow : ∀ (Δ : PlaneWeb) p q, (reversed Δ).netFlow p q = Δ.netFlow q p := by
    intro Δ p q
    simp only [PlaneWeb.netFlow, reversed, and_comm]
    rfl
  have hs := h.symm
  refine ⟨hs.convex, fun p q => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, fun p => ?_⟩
  · rw [hflow, hflow]
    have e : ∀ a b, (Finset.univ.filter fun j =>
        (P ∘ Fin.rev) j = a ∧ (P ∘ Fin.rev) (j + 1) = b).card =
          (Finset.univ.filter fun j => P j = b ∧ P (j + 1) = a).card := by
      intro a b
      refine Finset.card_equiv ((Equiv.addRight (1 : Fin 4)).trans Fin.revPerm) fun j => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.trans_apply, Equiv.coe_addRight, Fin.revPerm_apply, rev_add_one_add_one j]
      exact and_comm
    rw [e p q, e q p]
    exact h.step q p
  · simp only [hT, hH]
    rw [segment_symm ℝ (unionHead Γ Γ' x), segment_symm ℝ (unionHead Γ Γ' y),
      Set.pair_comm (unionHead Γ Γ' x), Set.pair_comm (unionHead Γ Γ' y)]
    exact (h.meet x y).imp_left And.symm
  · rw [hT, hT, hH, hH]
    exact fun e => h.not_against x y ⟨e.2, e.1⟩
  · rw [hT, hH, Set.pair_comm (unionHead Γ Γ' x), segment_symm ℝ (unionHead Γ Γ' x)]
    have hr : Set.range (P ∘ Fin.rev) = Set.range P := Fin.rev_surjective.range_comp P
    rw [hr]
    refine (h.quad x).imp_left fun ⟨j, hj⟩ => ⟨(j + 1).rev, ?_⟩
    rw [hj, Function.comp_apply, Function.comp_apply, rev_add_one_add_one, Fin.rev_rev,
      Fin.rev_rev, Set.pair_comm]
  · refine le_trans (le_of_eq (congrArg Set.ncard ?_)) (h.valence p)
    ext q
    simp only [Set.mem_ofPred_eq, hT, hH]
    exact exists_congr fun x => by tauto

/-- The triangulation of a square step, with the cyclic orders of the right-hand rule, as a
foam. -/
noncomputable def baseFoam (h : IsSquareStep Γ Γ' P) : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := membraneSize Γ Γ'
  vertex := membraneVertex Γ Γ' P
  prev := rightHandNext (membraneVertex Γ Γ' P)
  vertex_injective := membraneVertex_injective h
  triangle_injective := membraneTriangle_injective h
  sides_le := membrane_sides_le h
  regular_opposite := membrane_regular_opposite h
  prev_of_not_binding := membrane_next_of_not_binding
  prev_of_binding := membrane_next_of_binding h
  exists_thick := membrane_exists_thick h
  thickness := Quot.lift (membraneLabel Γ Γ') (membraneLabel_eq_of_regularAdj h)
  thickness_pos f := by
    induction f using Quot.ind with
    | _ t => exact membraneLabel_pos t
  flow := membrane_flow h
  link := membrane_link h
  compatible := membrane_compatible h

/-- The triangulation of a square step lies in space as drawn. -/
theorem baseFoam_isEmbedded (h : IsSquareStep Γ Γ' P) : (baseFoam h).IsEmbedded id :=
  ⟨membrane_injOn (Γ := Γ) (Γ' := Γ') (P := P), h.membrane_affineIndependent, h.membrane_inter,
    membrane_rightHandOrder h⟩

/-- The base triangulation turned over, with explicit vertices and cyclic orders. -/
noncomputable def turnedBase (h : IsSquareStep Γ Γ' P) : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := membraneSize Γ Γ'
  vertex t k := turnOver (membraneVertex Γ Γ' P t k)
  prev s := rightHandNext (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P) s)
  thickness := (turnedOver (baseFoam h)).thickness
  vertex_injective := by
    have e := (turnedOver (baseFoam h)).vertex_injective
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  triangle_injective := by
    have e := (turnedOver (baseFoam h)).triangle_injective
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  sides_le := by
    have e := (turnedOver (baseFoam h)).sides_le
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  regular_opposite := by
    have e := (turnedOver (baseFoam h)).regular_opposite
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  prev_of_not_binding := by
    have e := (turnedOver (baseFoam h)).prev_of_not_binding
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  prev_of_binding := by
    have e := (turnedOver (baseFoam h)).prev_of_binding
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  exists_thick := by
    have e := (turnedOver (baseFoam h)).exists_thick
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  thickness_pos := by
    have e := (turnedOver (baseFoam h)).thickness_pos
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  flow := by
    have e := (turnedOver (baseFoam h)).flow
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  link := by
    have e := (turnedOver (baseFoam h)).link
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e
  compatible := by
    have e := (turnedOver (baseFoam h)).compatible
    simp only [turnedOver, turned, baseFoam, DecoratedFoam.mapVertices] at e ⊢
    exact e

/-- The heights with one half sent to a quarter, the two halves stretched evenly. -/
noncomputable def quarter (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (p.1, if p.2 ≤ 1 / 2 then p.2 / 2 else (3 * p.2 - 1) / 2)

/-- The stretch is injective. -/
theorem quarter_injective : Function.Injective quarter := by
  rintro ⟨x, z⟩ ⟨y, w⟩ e
  simp only [quarter, Prod.mk.injEq] at e ⊢
  obtain ⟨e₁, e₂⟩ := e
  refine ⟨e₁, ?_⟩
  split_ifs at e₂ <;> linarith

/-- The stretch of a half as an affine map. -/
noncomputable def halfAffine (c b : ℝ) : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
  ((LinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (c • LinearMap.snd ℝ (ℝ × ℝ) ℝ)).toAffineMap +
    AffineMap.const ℝ _ ((0, b) : (ℝ × ℝ) × ℝ)

/-- The value of the affine stretch. -/
theorem halfAffine_apply (c b : ℝ) (p : (ℝ × ℝ) × ℝ) : halfAffine c b p = (p.1, c * p.2 + b) := by
  simp [halfAffine]

/-- Every triangle of a membrane triangulation lies in one closed half of the slab, and there the
stretch is affine. -/
theorem exists_halfAffine (t : Fin (membraneSize Γ Γ')) : ∃ c b : ℝ, 0 < c ∧ c / 2 + b = 1 / 4 ∧
    ∀ p ∈ convexHull ℝ (Set.range (membraneVertex Γ Γ' P t)), quarter p = halfAffine c b p ∧
      (p.2 ≠ 1 / 2 → c = if p.2 < 1 / 2 then 1 / 2 else 3 / 2) := by
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  have hconv : ∀ S : Set ℝ, Convex ℝ S →
      (∀ k, (membraneVertex Γ Γ' P (membraneFan Γ Γ' i j) k).2 ∈ S) →
      ∀ p ∈ convexHull ℝ (Set.range (membraneVertex Γ Γ' P (membraneFan Γ Γ' i j))), p.2 ∈ S :=
    fun S hS h p hp => convexHull_min (t := (LinearMap.snd ℝ (ℝ × ℝ) ℝ) ⁻¹' S)
      (Set.range_subset_iff.2 h) (hS.linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hp
  rcases i with e | e | u
  · refine ⟨1 / 2, 0, by norm_num, by norm_num, fun p hp => ?_⟩
    have hle : p.2 ≤ 1 / 2 := hconv (Set.Iic (1 / 2)) (convex_Iic _) (fun k => by
      rw [membraneVertex_membraneFan]
      fin_cases j <;> fin_cases k <;> simp [fanCorner, fanCentre]) p hp
    refine ⟨?_, fun hne => (if_pos (lt_of_le_of_ne hle hne)).symm⟩
    rw [quarter, halfAffine_apply, if_pos hle]
    exact Prod.ext rfl (by ring)
  · refine ⟨3 / 2, -1 / 2, by norm_num, by norm_num, fun p hp => ?_⟩
    have hle : 1 / 2 ≤ p.2 := hconv (Set.Ici (1 / 2)) (convex_Ici _) (fun k => by
      rw [membraneVertex_membraneFan]
      fin_cases j <;> fin_cases k <;> simp [fanCorner, fanCentre] <;> norm_num) p hp
    refine ⟨?_, fun _ => (if_neg (not_lt.2 hle)).symm⟩
    rw [quarter, halfAffine_apply]
    refine Prod.ext rfl ?_
    show (if p.2 ≤ 1 / 2 then p.2 / 2 else (3 * p.2 - 1) / 2) = _
    split_ifs <;> linarith
  · refine ⟨1 / 2, 0, by norm_num, by norm_num, fun p hp => ?_⟩
    have hle : p.2 ≤ 1 / 2 := hconv (Set.Iic (1 / 2)) (convex_Iic _) (fun k => by
      rw [membraneVertex_membraneFan]
      fin_cases k <;> simp [fanCorner, fanCentre]) p hp
    refine ⟨?_, fun hne => (if_pos (lt_of_le_of_ne hle hne)).symm⟩
    rw [quarter, halfAffine_apply, if_pos hle]
    exact Prod.ext rfl (by ring)

/-- A side in the middle plane has the third corner of its triangle in the middle plane or above
or below the line of the side. -/
theorem middle_third (s : Fin (membraneSize Γ Γ') × Fin 3)
    (ht : (tail (membraneVertex Γ Γ' P) s).2 = 1 / 2)
    (hh : (head (membraneVertex Γ Γ' P) s).2 = 1 / 2) :
    (membraneVertex Γ Γ' P s.1 (s.2 + 2)).2 = 1 / 2 ∨
      det2 ((tail (membraneVertex Γ Γ' P) s).1 - (head (membraneVertex Γ Γ' P) s).1)
        ((membraneVertex Γ Γ' P s.1 (s.2 + 2)).1 - (head (membraneVertex Γ Γ' P) s).1) = 0 := by
  obtain ⟨t, k⟩ := s
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  rcases i with e | e | u <;> fin_cases j <;> fin_cases k <;>
    simp [tail, head, membraneVertex_membraneFan, fanCorner, fanCentre, det2] at ht hh ⊢ <;>
    first
      | done
      | (norm_num at hh; done)
      | (right; ring)

/-- The foam of a square step with its middle plane lowered to a quarter. -/
noncomputable def quartered (h : IsSquareStep Γ Γ' P) : Foam ((ℝ × ℝ) × ℝ) :=
  (({ toFoam := baseFoam h, decoration := fun _ => 1 } :
      DecoratedFoam ((ℝ × ℝ) × ℝ)).mapVertices quarter_injective).toFoam

/-- The stretched membrane triangulation lies in space. -/
theorem quarter_isEmbedded (h : IsSquareStep Γ Γ' P) : (quartered h).IsEmbedded id := by
  set D : DecoratedFoam ((ℝ × ℝ) × ℝ) :=
    { toFoam := baseFoam h, decoration := fun _ => 1 }
  set V := membraneVertex Γ Γ' P
  have mem : ∀ t k, V t k ∈ convexHull ℝ (Set.range (V t)) :=
    fun t k => subset_convexHull ℝ _ ⟨k, rfl⟩
  have img : ∀ t, quarter '' convexHull ℝ (Set.range (V t)) =
      convexHull ℝ (quarter '' Set.range (V t)) := by
    intro t
    obtain ⟨c, b, -, -, hq⟩ := exists_halfAffine (Γ := Γ) (Γ' := Γ') (P := P) t
    rw [Set.image_congr fun p hp => (hq p hp).1, AffineMap.image_convexHull,
      Set.image_congr fun p hp => (hq p (subset_convexHull ℝ _ hp)).1]
  refine ⟨Set.injOn_id _, fun t => ?_, fun t t' => ?_, fun s hs => ?_⟩
  · obtain ⟨c, b, hc, -, hq⟩ := exists_halfAffine (Γ := Γ) (Γ' := Γ') (P := P) t
    have e : id ∘ (quartered h).vertex t = halfAffine c b ∘ V t :=
      funext fun k => (hq _ (mem t k)).1
    rw [e]
    refine (h.membrane_affineIndependent t).map' _ fun p q hpq => ?_
    rw [halfAffine_apply, halfAffine_apply, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (mul_left_cancel₀ hc.ne' (by linarith [hpq.2]))
  · have h₁ := h.membrane_inter t t'
    simp only [Function.id_comp, Set.image_id] at h₁
    simp only [Function.id_comp, Set.image_id]
    revert t t'
    intro (t : Fin (membraneSize Γ Γ')) (t' : Fin (membraneSize Γ Γ')) h₁
    show convexHull ℝ (Set.range (quarter ∘ V t)) ∩ convexHull ℝ (Set.range (quarter ∘ V t')) ⊆
      convexHull ℝ (Set.range (quarter ∘ V t) ∩ Set.range (quarter ∘ V t'))
    rw [Set.range_comp quarter, Set.range_comp quarter, ← img, ← img,
      ← Set.image_inter quarter_injective, ← Set.image_inter quarter_injective]
    obtain ⟨c, b, -, -, hq⟩ := exists_halfAffine (Γ := Γ) (Γ' := Γ') (P := P) t
    refine (Set.image_mono h₁).trans ?_
    rw [Set.image_congr fun p hp => (hq p (convexHull_mono Set.inter_subset_left hp)).1,
      AffineMap.image_convexHull,
      Set.image_congr fun p hp => (hq p (subset_convexHull ℝ _ hp.1)).1]
  · have hs' : IsThick V (rightHandNext V) s := (D.isThick_mapVertices quarter_injective s).1 hs
    have h₀ := membrane_rightHandOrder h s hs'
    show LeftHandOrder (quarter (tail V s) - quarter (head V s))
      (quarter (V s.1 (s.2 + 2)) - quarter (head V s))
      (quarter (V (rightHandNext V (rightHandNext V s)).1
        ((rightHandNext V (rightHandNext V s)).2 + 2)) - quarter (head V s))
      (quarter (V (rightHandNext V s).1 ((rightHandNext V s).2 + 2)) - quarter (head V s))
    set s' := rightHandNext V s
    set s'' := rightHandNext V s'
    obtain ⟨e', -, -⟩ := membrane_next_of_binding h s hs'.1
    have hb' : IsBinding V s' := by
      rw [IsBinding, sidesAlong, e']
      exact hs'.1
    have e'' : edge V s'' = edge V s := (membrane_next_of_binding h s' hb').1.trans e'
    have corners : ∀ x, edge V x = edge V s → tail V s ∈ convexHull ℝ (Set.range (V x.1)) ∧
        head V s ∈ convexHull ℝ (Set.range (V x.1)) := by
      intro x hx
      rcases Sym2.eq_iff.1 hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← a, ← b]
      exacts [⟨mem _ _, mem _ _⟩, ⟨mem _ _, mem _ _⟩]
    rw [LeftHandOrder]
    unfold RightHandOrder at h₀ ⊢
    -- the positive turns stay positive
    have key : ∀ x y, edge V x = edge V s → edge V y = edge V s →
        (0 < det3 (tail V s - head V s) (V x.1 (x.2 + 2) - head V s)
            (V y.1 (y.2 + 2) - head V s) →
          0 < det3 (quarter (tail V s) - quarter (head V s))
            (quarter (V x.1 (x.2 + 2)) - quarter (head V s))
            (quarter (V y.1 (y.2 + 2)) - quarter (head V s))) := by
      intro x y hx hy hpos
      obtain ⟨c, b, hc, hb, hq⟩ := exists_halfAffine (Γ := Γ) (Γ' := Γ') (P := P) x.1
      obtain ⟨c', b', hc', hb'', hq'⟩ := exists_halfAffine (Γ := Γ) (Γ' := Γ') (P := P) y.1
      obtain rfl : b = 1 / 4 - c / 2 := by linarith
      obtain rfl : b' = 1 / 4 - c' / 2 := by linarith
      rw [(hq _ (corners x hx).1).1, (hq _ (corners x hx).2).1, (hq _ (mem x.1 _)).1,
        (hq' _ (mem y.1 _)).1]
      simp only [halfAffine_apply]
      by_cases hm : (tail V s).2 = 1 / 2 ∧ (head V s).2 = 1 / 2
      · have third : ∀ z, edge V z = edge V s → (V z.1 (z.2 + 2)).2 = 1 / 2 ∨
            det2 ((tail V s).1 - (head V s).1) ((V z.1 (z.2 + 2)).1 - (head V s).1) = 0 := by
          intro z hz
          rcases Sym2.eq_iff.1 hz with ⟨a, b⟩ | ⟨a, b⟩
          · have := middle_third z (by rw [a]; exact hm.1) (by rw [b]; exact hm.2)
            rwa [a, b] at this
          · have := middle_third z (by rw [a]; exact hm.2) (by rw [b]; exact hm.1)
            rw [a, b] at this
            refine this.imp_right fun e => ?_
            simp only [det2, Prod.fst_sub, Prod.snd_sub] at e ⊢
            linear_combination -e
        -- a level direction sees only the heights and the turns from the line
        have level : ∀ (z w : ℝ) (A B : ℝ × ℝ),
            det3 ((tail V s).1 - (head V s).1, 0) (A, z) (B, w) =
              w * det2 ((tail V s).1 - (head V s).1) A -
                z * det2 ((tail V s).1 - (head V s).1) B := fun z w A B => by
          simp only [det3, det2]
          ring
        simp only [Prod.mk_sub_mk, hm.1, hm.2, sub_self, level]
        have hpos' : 0 < ((V y.1 (y.2 + 2)).2 - 1 / 2) *
              det2 ((tail V s).1 - (head V s).1) ((V x.1 (x.2 + 2)).1 - (head V s).1) -
            ((V x.1 (x.2 + 2)).2 - 1 / 2) *
              det2 ((tail V s).1 - (head V s).1) ((V y.1 (y.2 + 2)).1 - (head V s).1) := by
          refine hpos.trans_le (le_of_eq ?_)
          simp only [det3, det2, Prod.fst_sub, Prod.snd_sub, hm.1, hm.2, sub_self]
          ring
        rcases third x hx with hX | hX <;> rcases third y hy with hY | hY <;>
          simp only [hX, hY, sub_self, zero_mul, mul_zero] at hpos' ⊢
        all_goals first
          | exact absurd hpos' (lt_irrefl _)
          | (ring_nf at hpos' ⊢; nlinarith [mul_pos hc hpos', mul_pos hc' hpos'])
      · obtain rfl : c = c' := by
          rcases not_and_or.1 hm with hne | hne
          · exact ((hq _ (corners x hx).1).2 hne).trans ((hq' _ (corners y hy).1).2 hne).symm
          · exact ((hq _ (corners x hx).2).2 hne).trans ((hq' _ (corners y hy).2).2 hne).symm
        refine (mul_pos hc hpos).trans_le (le_of_eq ?_)
        simp only [det3, Prod.fst_sub, Prod.snd_sub]
        ring
    have hs'' := e''
    rcases h₀ with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨key s s' rfl e' p, key s' s'' e' hs'' q⟩
    · exact Or.inr (Or.inl ⟨key s' s'' e' hs'' p, key s'' s hs'' rfl q⟩)
    · exact Or.inr (Or.inr ⟨key s'' s hs'' rfl p, key s s' rfl e' q⟩)

/-- Turning over keeps a foam of the slab in the slab. -/
theorem turnedOver_mem_slab {F : Foam ((ℝ × ℝ) × ℝ)}
    (h : ∀ v ∈ points F.vertex, v.2 ∈ Set.Icc (0 : ℝ) 1) :
    ∀ v ∈ points (turnedOver F).vertex, v.2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨h₀, h₁⟩ := h _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)
  show 1 - (F.vertex t k).2 ∈ Set.Icc (0 : ℝ) 1
  exact ⟨by linarith, by linarith⟩

/-- Turning over keeps the boundary in the two planes. -/
theorem turnedOver_boundary {F : Foam ((ℝ × ℝ) × ℝ)}
    (h : ∀ s, IsBoundary F.vertex s →
      ((tail F.vertex s).2 = 0 ∧ (head F.vertex s).2 = 0) ∨
        ((tail F.vertex s).2 = 1 ∧ (head F.vertex s).2 = 1))
    (s : Fin (turnedOver F).numTriangles × Fin 3) (hs : IsBoundary (turnedOver F).vertex s) :
    ((tail (turnedOver F).vertex s).2 = 0 ∧ (head (turnedOver F).vertex s).2 = 0) ∨
      ((tail (turnedOver F).vertex s).2 = 1 ∧ (head (turnedOver F).vertex s).2 = 1) := by
  have hs' : IsBoundary F.vertex s :=
    (congrArg Finset.card (DecoratedFoam.sidesAlong_mapVertices
      ({ toFoam := turned F, decoration := fun _ => 1 } : DecoratedFoam ((ℝ × ℝ) × ℝ))
      turnOver_injective s)).symm.trans hs
  show (1 - (tail F.vertex s).2 = 0 ∧ 1 - (head F.vertex s).2 = 0) ∨
    (1 - (tail F.vertex s).2 = 1 ∧ 1 - (head F.vertex s).2 = 1)
  rcases h s hs' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num

/-- The lowered foam lies in the slab. -/
theorem quarter_mem_slab (h : IsSquareStep Γ Γ' P) :
    ∀ v ∈ points (quartered h).vertex, v.2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨h₀, h₁⟩ := membrane_mem_slab (Γ := Γ) (Γ' := Γ') (P := P) (membraneVertex Γ Γ' P t k)
    (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)
  show (if (membraneVertex Γ Γ' P t k).2 ≤ 1 / 2 then (membraneVertex Γ Γ' P t k).2 / 2
    else (3 * (membraneVertex Γ Γ' P t k).2 - 1) / 2) ∈ Set.Icc (0 : ℝ) 1
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- The lowered foam keeps its boundary in the two planes. -/
theorem quarter_boundary (h : IsSquareStep Γ Γ' P)
    (s : Fin (quartered h).numTriangles × Fin 3) (hs : IsBoundary (quartered h).vertex s) :
    ((tail (quartered h).vertex s).2 = 0 ∧ (head (quartered h).vertex s).2 = 0) ∨
      ((tail (quartered h).vertex s).2 = 1 ∧ (head (quartered h).vertex s).2 = 1) := by
  have hs' : IsBoundary (membraneVertex Γ Γ' P) s :=
    (congrArg Finset.card (DecoratedFoam.sidesAlong_mapVertices
      ({ toFoam := baseFoam h, decoration := fun _ => 1 } :
        DecoratedFoam ((ℝ × ℝ) × ℝ)) quarter_injective s)).symm.trans hs
  show ((quarter (tail (membraneVertex Γ Γ' P) s)).2 = 0 ∧
      (quarter (head (membraneVertex Γ Γ' P) s)).2 = 0) ∨
    ((quarter (tail (membraneVertex Γ Γ' P) s)).2 = 1 ∧
      (quarter (head (membraneVertex Γ Γ' P) s)).2 = 1)
  rcases membrane_boundary_mem_planes h s hs' with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp only [quarter, a, b] <;> norm_num

/-- The lowered foam is a product up to a quarter. -/
theorem quarter_lowerCollar (h : IsSquareStep Γ Γ' P) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, (quartered h).HasLowerCollar Γ ε := by
  refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun ej => membraneFan Γ Γ' (Sum.inl ej.1) ej.2,
    fun e j => ⟨membraneLabel_membraneFan _ _, 0, fun k => ?_⟩, fun t k hk => ?_⟩
  · show quarter (membraneVertex Γ Γ' P _ (k + 0)) = _
    rw [add_zero, membraneVertex_membraneFan]
    fin_cases j <;> fin_cases k <;> simp [quarter, fanCorner, fanCentre, collarFan] <;> norm_num
  · obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
    change (quarter (membraneVertex Γ Γ' P _ k)).2 = 0 at hk
    rcases i with e | e | u
    · exact ⟨(e, j), rfl⟩
    all_goals
      rw [membraneVertex_membraneFan] at hk
      fin_cases j <;> fin_cases k <;> simp [quarter, fanCorner, fanCentre] at hk <;>
        norm_num at hk

/-- The lowered foam is a product from a quarter on. -/
theorem quarter_upperCollar (h : IsSquareStep Γ Γ' P) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, (quartered h).HasUpperCollar Γ' ε := by
  refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩,
    fun ej => membraneFan Γ Γ' (Sum.inr (Sum.inl ej.1)) ej.2,
    fun e j => ⟨membraneLabel_membraneFan _ _, 0, fun k => ?_⟩, fun t k hk => ?_⟩
  · show quarter (membraneVertex Γ Γ' P _ (k + 0)) = _
    rw [add_zero, membraneVertex_membraneFan]
    fin_cases j <;> fin_cases k <;> simp [quarter, fanCorner, fanCentre, collarFan] <;> norm_num
  · obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
    change (quarter (membraneVertex Γ Γ' P _ k)).2 = 1 at hk
    rcases i with e | e | u
    rotate_left
    · exact ⟨(e, j), rfl⟩
    all_goals
      rw [membraneVertex_membraneFan] at hk
      fin_cases j <;> fin_cases k <;> simp [quarter, fanCorner, fanCentre] at hk <;>
        norm_num at hk

/-- The turned base triangulation lies in space. -/
theorem turnedBase_isEmbedded (h : IsSquareStep Γ Γ' P) : (turnedBase h).IsEmbedded id := by
  have e := turnedOver_isEmbedded (baseFoam_isEmbedded h)
  simp only [Foam.IsEmbedded, turnedOver, turned, baseFoam, turnedBase,
    DecoratedFoam.mapVertices] at e ⊢
  exact e


/-- The turned base triangulation lies in the slab. -/
theorem turnedBase_mem_slab (h : IsSquareStep Γ Γ' P) :
    ∀ v ∈ points (turnedBase h).vertex, v.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have e := turnedOver_mem_slab (F := baseFoam h) membrane_mem_slab
  simp only [turnedOver, turned, baseFoam, turnedBase, DecoratedFoam.mapVertices] at e ⊢
  exact e

/-- The turned base triangulation is a product near the lower plane. -/
theorem turnedBase_lowerCollar (h : IsSquareStep Γ Γ' P) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, (turnedBase h).HasLowerCollar (reversed Γ') ε := by
  obtain ⟨ε, hε, hc⟩ := membrane_upper_collar (Γ := Γ) (Γ' := Γ') (P := P)
  refine ⟨ε, hε, ?_⟩
  have e := turnedOver_lowerCollar (F := baseFoam h) (Δ := Γ') hc
  simp only [Foam.HasLowerCollar, Foam.facet, facetOf, turnedOver, turned, baseFoam, turnedBase,
    DecoratedFoam.mapVertices] at e ⊢
  exact e

/-- The turned base triangulation is a product near the upper plane. -/
theorem turnedBase_upperCollar (h : IsSquareStep Γ Γ' P) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, (turnedBase h).HasUpperCollar (reversed Γ) ε := by
  obtain ⟨ε, hε, hc⟩ := membrane_lower_collar (Γ := Γ) (Γ' := Γ') (P := P)
  refine ⟨ε, hε, ?_⟩
  have e := turnedOver_upperCollar (F := baseFoam h) (Δ := Γ) hc
  simp only [Foam.HasUpperCollar, Foam.facet, facetOf, turnedOver, turned, baseFoam, turnedBase,
    DecoratedFoam.mapVertices] at e ⊢
  exact e

/-- The turned base triangulation has its boundary in the two planes. -/
theorem turnedBase_boundary (h : IsSquareStep Γ Γ' P) :
    ∀ s, IsBoundary (turnedBase h).vertex s →
      ((tail (turnedBase h).vertex s).2 = 0 ∧ (head (turnedBase h).vertex s).2 = 0) ∨
        ((tail (turnedBase h).vertex s).2 = 1 ∧ (head (turnedBase h).vertex s).2 = 1) := by
  have e := turnedOver_boundary (F := baseFoam h) (membrane_boundary_mem_planes h)
  simp only [turnedOver, turned, baseFoam, turnedBase, DecoratedFoam.mapVertices] at e ⊢
  exact e

end FurtherTheory.Membrane
