/-
The automorphisms of a numbered graph act on the curves at its vertices.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FixedSpace

/-!
# The automorphisms of a numbered graph

A renumbering that does not change a numbered graph is an automorphism of it.  The automorphisms
permute the curves at the vertices, and two families of curves are glued to the same fixed map
exactly when an automorphism carries one to the other.

## Main definitions

* `GromovWitten.FixedMaps.NumberedGraph.automorphisms`

## Main results

* `GromovWitten.FixedMaps.NumberedGraph.glue_eq_iff`
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

theorem relabelModuli_trans {g g' g'' n n' n'' : ℕ} (hg : g = g') (hg' : g' = g'')
    (σ : Fin n ≃ Fin n') (σ' : Fin n' ≃ Fin n'') (x : Moduli g n) :
    relabelModuli hg' σ' (relabelModuli hg σ x) = relabelModuli (hg.trans hg') (σ.trans σ') x := by
  subst hg hg'
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ'⟩
  exact (relabelMap_mul σ' σ x).symm

variable {g d h n a b e : ℕ} {Γ Γ' Γ'' : FixedGraph g d h a b e} {m m' m'' : Fin n → Fin a ⊕ Fin b}
  {ρ σ : Renumbering a b e}

theorem Renumbering.vertex_mul (v : Fin a ⊕ Fin b) :
    (ρ * σ).vertex v = ρ.vertex (σ.vertex v) := by
  cases v <;> rfl

theorem Renumbering.slot_mul (x : Fin e × Bool ⊕ Fin n) : (ρ * σ).slot x = ρ.slot (σ.slot x) := by
  cases x <;> rfl

namespace IsRenumbering

protected theorem one : IsRenumbering 1 Γ m Γ m where
  genus v := by cases v <;> rfl
  degree _ := rfl
  slotVertex x := by
    rw [show (1 : Renumbering a b e).slot x = x by cases x <;> rfl]
    cases FixedMaps.slotVertex Γ m x <;> rfl

protected theorem mul (hρ : IsRenumbering ρ Γ' m' Γ'' m'') (hσ : IsRenumbering σ Γ m Γ' m') :
    IsRenumbering (ρ * σ) Γ m Γ'' m'' where
  genus v := by rw [Renumbering.vertex_mul, hρ.genus, hσ.genus]
  degree k := (hρ.degree _).trans (hσ.degree k)
  slotVertex x := by
    rw [Renumbering.slot_mul, hρ.slotVertex, hσ.slotVertex, Renumbering.vertex_mul]

/-- The new numbers of the marked points of a curve are determined by their places. -/
theorem label_eq (hρ : IsRenumbering ρ Γ m Γ' m') {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    {τ : Fin (numPoints Γ m v) ≃ Fin (numPoints Γ' m' (ρ.vertex v))}
    (hτ : ∀ (x : Fin (numPoints Γ m v)) s, (slots Γ m v)[(x : ℕ)]? = some s →
      (slots Γ' m' (ρ.vertex v))[(τ x : ℕ)]? = some (ρ.slot s)) : hρ.label v = τ := by
  ext x
  have hN : numPoints Γ m v = (slots Γ m v).length := if_neg hv
  have hN' : numPoints Γ' m' (ρ.vertex v) = (slots Γ' m' (ρ.vertex v)).length :=
    if_neg (mt hρ.isPoint_iff.1 hv)
  have hs := List.getElem?_eq_getElem (hN ▸ x.2 : (x : ℕ) < (slots Γ m v).length)
  exact (List.getElem?_inj (hN' ▸ (hρ.label v x).2) nodup_slots).1
    (((hρ.getElem?_slots_label hv x _).2 hs).trans (hτ x _ hs).symm)

/-- The curve at a vertex that is a point has no moduli. -/
theorem subsingleton_moduli (hpt : ∀ v, IsPoint Γ m v → ∃ s, FixedMaps.slotVertex Γ m (.inl s) = v)
    {v : Fin a ⊕ Fin b} (hv : IsPoint Γ m v) :
    Subsingleton (Moduli (Γ.genus v) (numPoints Γ m v)) := by
  obtain ⟨s, hs⟩ := hpt v hv
  have := List.length_pos_of_mem (mem_slots.2 hs)
  have hg : (Γ.genus v : ℕ) = 0 := by
    rw [IsPoint] at hv
    omega
  rw [hg, numPoints, if_pos hv]
  exact subsingleton_moduli_zero_three

/-- The renumberings act on the curves at the vertices. -/
theorem homeomorph_mul (hpt : ∀ v, IsPoint Γ m v → ∃ s, FixedMaps.slotVertex Γ m (.inl s) = v)
    (hρ : IsRenumbering ρ Γ' m' Γ'' m'') (hσ : IsRenumbering σ Γ m Γ' m')
    (x : ∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :
    (hρ.mul hσ).homeomorph x = hρ.homeomorph (hσ.homeomorph x) := by
  have key (v) (τ : Fin (numPoints Γ m v) ≃ Fin (numPoints Γ'' m'' ((ρ * σ).vertex v)))
      (hτ : ¬ IsPoint Γ m v → ∀ (x : Fin (numPoints Γ m v)) s, (slots Γ m v)[(x : ℕ)]? = some s →
        (slots Γ'' m'' ((ρ * σ).vertex v))[(τ x : ℕ)]? = some ((ρ * σ).slot s)) :
      (hρ.mul hσ).homeomorph x ((ρ * σ).vertex v) =
        relabelModuli (congrArg Fin.val ((hρ.mul hσ).genus v).symm) τ (x v) := by
    rw [homeomorph_apply]
    by_cases hv : IsPoint Γ m v
    · have := subsingleton_moduli hpt hv
      exact (relabelModuli (congrArg Fin.val ((hρ.mul hσ).genus v).symm)
        τ).symm.injective.subsingleton.elim _ _
    · rw [label_eq _ hv (hτ hv)]
  ext1 w
  obtain ⟨w, rfl⟩ := ρ.vertex.surjective w
  obtain ⟨v, rfl⟩ := σ.vertex.surjective w
  rw [homeomorph_apply, homeomorph_apply, relabelModuli_trans]
  have hτ (hv : ¬ IsPoint Γ m v) (x : Fin (numPoints Γ m v)) s
      (hs : (slots Γ m v)[(x : ℕ)]? = some s) :
      (slots Γ'' m'' (ρ.vertex (σ.vertex v)))[(((hσ.label v).trans (hρ.label _)) x : ℕ)]? =
        some ((ρ * σ).slot s) := by
    rw [Renumbering.slot_mul]
    exact (hρ.getElem?_slots_label (mt hσ.isPoint_iff.1 hv) _ _).2
      ((hσ.getElem?_slots_label hv x s).2 hs)
  rcases v with v | v
  · exact key (.inl v) ((hσ.label (.inl v)).trans (hρ.label (σ.vertex (.inl v)))) hτ
  · exact key (.inr v) ((hσ.label (.inr v)).trans (hρ.label (σ.vertex (.inr v)))) hτ

end IsRenumbering

namespace NumberedGraph

variable (Γ : NumberedGraph g h n d)

/-- The **automorphisms of a numbered graph**: the renumberings that do not change it. -/
def automorphisms : Subgroup (Renumbering Γ.a Γ.b Γ.e) where
  carrier := {ρ | IsRenumbering ρ Γ.graph Γ.mark Γ.graph Γ.mark}
  mul_mem' hρ hσ := hρ.mul hσ
  one_mem' := .one
  inv_mem' hρ := hρ.symm

variable {Γ}

/-- The automorphisms permute the curves at the vertices. -/
instance : MulAction Γ.automorphisms Γ.Space where
  smul ρ := ρ.2.homeomorph
  mul_smul ρ σ := IsRenumbering.homeomorph_mul Γ.exists_slot ρ.2 σ.2
  one_smul x := by
    have h := IsRenumbering.homeomorph_mul Γ.exists_slot (1 : Γ.automorphisms).2
      (1 : Γ.automorphisms).2 x
    exact (1 : Γ.automorphisms).2.homeomorph.injective h.symm

instance : ContinuousConstSMul Γ.automorphisms Γ.Space :=
  ⟨fun ρ => ρ.2.homeomorph.continuous⟩

theorem smul_eq (ρ : Γ.automorphisms) (x : Γ.Space) : ρ • x = ρ.2.homeomorph x :=
  rfl

/-- **Two families of curves are glued to the same map** exactly when an automorphism of the graph
carries one to the other. -/
theorem glue_eq_iff {x x' : Γ.Space} : Γ.glue x = Γ.glue x' ↔ ∃ ρ : Γ.automorphisms, ρ • x = x' :=
  Subtype.ext_iff.trans ((glueMap_eq_iff Γ.exists_slot Γ.exists_slot).trans
    ⟨fun ⟨ρ, hρ, h⟩ => ⟨⟨ρ, hρ⟩, h⟩, fun ⟨ρ, h⟩ => ⟨ρ.1, ρ.2, h⟩⟩)

end NumberedGraph

end GromovWitten.FixedMaps
