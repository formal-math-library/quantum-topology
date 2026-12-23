/-
Isomorphisms and vanishing of foams in given degrees.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.FoamCategories.Sl2.UpwardFoams

/-!
# Ladders up to isomorphisms of degree zero

Two ladders are isomorphic when foams of degree zero between them are mutually inverse, and a
degree is absent between two ladders when every foam of that degree between them vanishes.

## Main definitions and results

* `FoamCat.Sl2.LadderIso`, `FoamCat.Sl2.Vanishes`, `FoamCat.Sl2.EndScalar`: the notions.
* `FoamCat.Sl2.SplitsTwo`: a ladder is the sum of two shifts of another one.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The combinations of diagrams of foams of degree `d` between two ladders. -/
abbrev cellsDeg (x : Option (Labels m)) (u v : List (Rung m)) (d : ℤ) : Submodule ℤ (Cell m) :=
  foamCells x u v ⊓ degreePart d

variable {x : Option (Labels m)} {u v w u' v' : List (Rung m)} {c e : Cell m} {d d' : ℤ}

/-- Composites add degrees. -/
theorem mul_mem_cellsDeg (hc : c ∈ cellsDeg x u v d) (he : e ∈ cellsDeg x v w d') :
    c * e ∈ cellsDeg x u w (d + d') :=
  ⟨mul_mem_cells hc.1 he.1, mul_mem_homogeneousPart hc.2 he.2⟩

/-- The degree of a combination may be rewritten. -/
theorem cellsDeg_of_eq (hc : c ∈ cellsDeg x u v d) (h : d = d') : c ∈ cellsDeg x u v d' :=
  h ▸ hc

/-- The identity has degree zero. -/
theorem one_mem_cellsDeg (x : Option (Labels m)) (u : List (Rung m)) :
    (1 : Cell m) ∈ cellsDeg x u u 0 :=
  ⟨one_mem_cells _ _, one_mem_homogeneousPart⟩

/-- Rungs around a foam keep its degree. -/
theorem whisk_mem_cellsDeg (p q : List (Rung m)) (hc : c ∈ cellsDeg (wordAct Rung.act q x) u v d) :
    PresentedBicategory.whisk ℤ p q c ∈ cellsDeg x (p ++ u ++ q) (p ++ v ++ q) d :=
  ⟨whisk_mem_cells p q hc.1, whisk_mem_homogeneousPart p q hc.2⟩

/-- A placed elementary foam has the degree of its piece. -/
theorem foamCell_mem_cellsDeg {s t p q : List (Rung m)} {lo hi : List (Rung m)} {π : Piece m lo hi}
    (hs : p ++ π.dom ++ q = s) (ht : p ++ π.cod ++ q = t)
    (hd : ∀ ℓ, wordAct Rung.act q x = some ℓ → π.degree ℓ = d) :
    foamCell x p π q ∈ cellsDeg x s t d :=
  ⟨foamCell_mem_of_eq hs ht, foamCell_mem hd⟩

variable [FoamRelations m]

/-- Every foam of degree `d` from `u` to `v` vanishes. -/
def Vanishes (x : Option (Labels m)) (u v : List (Rung m)) (d : ℤ) : Prop :=
  cellsDeg x u v d ≤ foamIdeal x u v

/-- Every endomorphism of degree zero of `u` is a multiple of the identity. -/
def EndScalar (x : Option (Labels m)) (u : List (Rung m)) : Prop :=
  ∀ c ∈ cellsDeg x u u 0, ∃ n : ℤ, c - n • 1 ∈ foamIdeal x u u

/-- Two ladders are isomorphic by foams of degree zero. -/
def LadderIso (x : Option (Labels m)) (u v : List (Rung m)) : Prop :=
  ∃ α ∈ cellsDeg x u v 0, ∃ β ∈ cellsDeg x v u 0,
    α * β - 1 ∈ foamIdeal x u u ∧ β * α - 1 ∈ foamIdeal x v v

/-- The ladder `u` is the sum of the shifts by `1` and `-1` of the ladder `v`. -/
def SplitsTwo (x : Option (Labels m)) (u v : List (Rung m)) : Prop :=
  ∃ p ∈ cellsDeg x u v 1, ∃ q ∈ cellsDeg x v u (-1), ∃ p' ∈ cellsDeg x u v (-1),
    ∃ q' ∈ cellsDeg x v u 1, q * p - 1 ∈ foamIdeal x v v ∧ q' * p' - 1 ∈ foamIdeal x v v ∧
      q * p' ∈ foamIdeal x v v ∧ q' * p ∈ foamIdeal x v v ∧
      p * q + p' * q' - 1 ∈ foamIdeal x u u

/-- The component of one degree of a congruence is a congruence. -/
theorem proj_sub_mem (hc : c ∈ degreePart d) (h : c - e ∈ foamIdeal x u v) :
    c - proj ℤ Gen.degree d e ∈ foamIdeal x u v := by
  have h' := proj_mem_ideal Gen.degree (fun a x y ρ hρ _ => relations_homogeneous a x y ρ
    (FoamRelations.subset_relations a x y hρ)) h d
  rwa [map_sub, proj_of_mem hc, if_pos rfl] at h'

/-- What vanishes composed with anything vanishes. -/
theorem Vanishes.mul_mul (h : Vanishes x u v d) {α β : Cell m} (hα : α ∈ foamCells x u' u)
    (hc : c ∈ cellsDeg x u v d) (hβ : β ∈ foamCells x v v') :
    α * c * β ∈ foamIdeal x u' v' :=
  mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα (h hc)) hβ

/-- A ladder is isomorphic to itself. -/
theorem LadderIso.refl (x : Option (Labels m)) (u : List (Rung m)) : LadderIso x u u :=
  ⟨1, one_mem_cellsDeg x u, 1, one_mem_cellsDeg x u, by simp, by simp⟩

/-- Isomorphisms are symmetric. -/
theorem LadderIso.symm (h : LadderIso x u v) : LadderIso x v u := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h
  exact ⟨β, hβ, α, hα, h2, h1⟩

/-- Isomorphisms compose. -/
theorem LadderIso.trans (h : LadderIso x u v) (h' : LadderIso x v w) : LadderIso x u w := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h
  obtain ⟨α', hα', β', hβ', h1', h2'⟩ := h'
  have key : ∀ a b c d : Cell m, a * b * (c * d) - 1 = a * (b * c - 1) * d + (a * d - 1) :=
    fun a b c d => by noncomm_ring
  refine ⟨α * α', cellsDeg_of_eq (mul_mem_cellsDeg hα hα') (add_zero 0), β' * β,
    cellsDeg_of_eq (mul_mem_cellsDeg hβ' hβ) (add_zero 0), ?_, ?_⟩
  · rw [key]
    exact add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα.1 h1') hβ.1) h1
  · rw [key]
    exact add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hβ'.1 h2) hα'.1) h2'

/-- Isomorphisms survive writing rungs around. -/
theorem LadderIso.whisk (p q : List (Rung m)) (h : LadderIso (wordAct Rung.act q x) u v) :
    LadderIso x (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := h
  refine ⟨_, whisk_mem_cellsDeg p q hα, _, whisk_mem_cellsDeg p q hβ, ?_, ?_⟩
  · have h' := whisk_mem_ideal (R := FoamRelations.rel) p q h1
    simp only [map_sub, map_mul, map_one] at h'
    exact h'
  · have h' := whisk_mem_ideal (R := FoamRelations.rel) p q h2
    simp only [map_sub, map_mul, map_one] at h'
    exact h'

/-- Vanishing transported along isomorphisms. -/
theorem Vanishes.of_iso (h : Vanishes x u' v' d) (hu : LadderIso x u u') (hv : LadderIso x v v') :
    Vanishes x u v d := by
  intro c hc
  obtain ⟨α, hα, β, hβ, h1, -⟩ := hu
  obtain ⟨α', hα', β', hβ', h1', -⟩ := hv
  have hm : β * c * α' ∈ cellsDeg x u' v' d :=
    cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg hβ hc) hα') (by ring)
  have e : c = α * (β * c * α') * β' -
      ((α * β - 1) * c * (α' * β') + c * (α' * β' - 1)) := by noncomm_ring
  rw [e]
  exact sub_mem (h.mul_mul hα.1 hm hβ'.1) (add_mem
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells h1 hc.1) (mul_mem_cells hα'.1 hβ'.1))
    (mul_mem_ideal_of_mem_cells' hc.1 h1'))

/-- A pair that splits stays split when isomorphic ladders are put for both. -/
theorem SplitsTwo.of_iso (h : SplitsTwo x u' v') (hu : LadderIso x u u')
    (hv : LadderIso x v v') : SplitsTwo x u v := by
  obtain ⟨α, hα, β, hβ, h1, h2⟩ := hu
  obtain ⟨α', hα', β', hβ', h1', h2'⟩ := hv
  obtain ⟨p, hp, q, hq, p', hp', q', hq', e1, e2, e3, e4, e5⟩ := h
  have deg : ∀ {a : Cell m} {k : ℤ}, a ∈ cellsDeg x u' v' k →
      α * a * β' ∈ cellsDeg x u v k := fun {a k} ha =>
    cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg hα ha) hβ') (by ring)
  have deg' : ∀ {a : Cell m} {k : ℤ}, a ∈ cellsDeg x v' u' k →
      α' * a * β ∈ cellsDeg x v u k := fun {a k} ha =>
    cellsDeg_of_eq (mul_mem_cellsDeg (mul_mem_cellsDeg hα' ha) hβ) (by ring)
  have key : ∀ {a b : Cell m} {k l n : ℤ}, a ∈ cellsDeg x v' u' k → b ∈ cellsDeg x u' v' l →
      a * b - n • 1 ∈ foamIdeal x v' v' →
      α' * a * β * (α * b * β') - n • 1 ∈ foamIdeal x v v := by
    intro a b k l n ha hb he
    have e : α' * a * β * (α * b * β') - n • 1 =
        α' * a * (β * α - 1) * (b * β') + α' * (a * b - n • 1) * β' + n • (α' * β' - 1) := by
      simp only [mul_sub, sub_mul, smul_sub, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    rw [e]
    exact add_mem (add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells'
      (mul_mem_cells hα'.1 ha.1) h2) (mul_mem_cells hb.1 hβ'.1))
      (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα'.1 he) hβ'.1))
      (Submodule.smul_mem _ _ h1')
  refine ⟨_, deg hp, _, deg' hq, _, deg hp', _, deg' hq', ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key (n := 1) hq hp (by simpa using e1)
  · simpa using key (n := 1) hq' hp' (by simpa using e2)
  · simpa using key (n := 0) hq hp' (by simpa using e3)
  · simpa using key (n := 0) hq' hp (by simpa using e4)
  have e : α * p * β' * (α' * q * β) + α * p' * β' * (α' * q' * β) - 1 =
      α * p * (β' * α' - 1) * (q * β) + α * p' * (β' * α' - 1) * (q' * β) +
        α * (p * q + p' * q' - 1) * β + (α * β - 1) := by noncomm_ring
  rw [e]
  exact add_mem (add_mem (add_mem
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (mul_mem_cells hα.1 hp.1) h2')
      (mul_mem_cells hq.1 hβ.1))
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (mul_mem_cells hα.1 hp'.1) h2')
      (mul_mem_cells hq'.1 hβ.1)))
    (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hα.1 e5) hβ.1)) h1

/-- Splittings survive writing rungs around. -/
theorem SplitsTwo.whisk (p q : List (Rung m)) (h : SplitsTwo (wordAct Rung.act q x) u v) :
    SplitsTwo x (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨a, ha, b, hb, a', ha', b', hb', e1, e2, e3, e4, e5⟩ := h
  refine ⟨_, whisk_mem_cellsDeg p q ha, _, whisk_mem_cellsDeg p q hb, _,
    whisk_mem_cellsDeg p q ha', _, whisk_mem_cellsDeg p q hb', ?_, ?_, ?_, ?_, ?_⟩
  · have h' := whisk_mem_ideal (R := FoamRelations.rel) p q e1
    simp only [map_sub, map_mul, map_one] at h'
    exact h'
  · have h' := whisk_mem_ideal (R := FoamRelations.rel) p q e2
    simp only [map_sub, map_mul, map_one] at h'
    exact h'
  · have h' := whisk_mem_ideal (R := FoamRelations.rel) p q e3
    simp only [map_mul] at h'
    exact h'
  · have h' := whisk_mem_ideal (R := FoamRelations.rel) p q e4
    simp only [map_mul] at h'
    exact h'
  · have h' := whisk_mem_ideal (R := FoamRelations.rel) p q e5
    simp only [map_sub, map_add, map_mul, map_one] at h'
    exact h'

/-- Foams into a split ladder vanish when those into both summands do. -/
theorem SplitsTwo.vanishes_to (h : SplitsTwo x v w) (h1 : Vanishes x u w (d + 1))
    (h2 : Vanishes x u w (d - 1)) : Vanishes x u v d := by
  obtain ⟨p, hp, q, hq, p', hp', q', hq', -, -, -, -, e5⟩ := h
  intro c hc
  have e : c = c * p * q + c * p' * q' - c * (p * q + p' * q' - 1) := by noncomm_ring
  rw [e]
  exact sub_mem (add_mem (mul_mem_ideal_of_mem_cells (h1 (mul_mem_cellsDeg hc hp)) hq.1)
    (mul_mem_ideal_of_mem_cells (h2 (cellsDeg_of_eq (mul_mem_cellsDeg hc hp') (by ring))) hq'.1))
    (mul_mem_ideal_of_mem_cells' hc.1 e5)

/-- Rungs on top of isomorphic ladders. -/
theorem LadderIso.whisk_left (p : List (Rung m)) (h : LadderIso x u v) :
    LadderIso x (p ++ u) (p ++ v) := by
  have h' : LadderIso x (p ++ u ++ []) (p ++ v ++ []) := h.whisk p []
  rwa [List.append_nil, List.append_nil] at h'

/-- Rungs below isomorphic ladders. -/
theorem LadderIso.whisk_right {y : Option (Labels m)} (q : List (Rung m))
    (hq : wordAct Rung.act q x = y) (h : LadderIso y u v) : LadderIso x (u ++ q) (v ++ q) := by
  subst hq
  exact h.whisk [] q

/-- Rungs on top of a splitting. -/
theorem SplitsTwo.whisk_left (p : List (Rung m)) (h : SplitsTwo x u v) :
    SplitsTwo x (p ++ u) (p ++ v) := by
  have h' : SplitsTwo x (p ++ u ++ []) (p ++ v ++ []) := h.whisk p []
  rwa [List.append_nil, List.append_nil] at h'

/-- Rungs below a splitting. -/
theorem SplitsTwo.whisk_right {y : Option (Labels m)} (q : List (Rung m))
    (hq : wordAct Rung.act q x = y) (h : SplitsTwo y u v) : SplitsTwo x (u ++ q) (v ++ q) := by
  subst hq
  exact h.whisk [] q

end FoamCat.Sl2
