/-
The footprints of the marks of a group in a group that maps to it.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds

/-!
# Footprints of marks

Let a group `P` map to a group `Γ`, as the fundamental group of a part of a manifold maps to that of
the manifold.  The footprint of a mark of `Γ` in `P` consists of the elements of `P` that belong to
the mark, those that keep it, and its colour.  Marks of different manifolds with a common part can
be compared by their footprints in the group of this part.

## Main definitions

* `UniversalPairing.Footprint`: a set of elements and a subgroup, with a colour.
* `UniversalPairing.Footprint.IsVisible`: footprints that are large enough to determine a mark.
* `UniversalPairing.Mark.footprint`: the footprint of a mark.

## Main results

* `UniversalPairing.Mark.footprint_map_conj`: footprints are equivariant.
-/

open Function MulAction

namespace UniversalPairing

/-- A set of elements and a subgroup of a group, with a colour. -/
@[ext]
structure Footprint (P : Type*) [Group P] where
  /-- The colour. -/
  colour : Fin 3
  /-- The elements that belong to the mark. -/
  members : Set P
  /-- The elements that keep the mark. -/
  keeper : Subgroup P

namespace Footprint

variable {P P' P'' : Type*} [Group P] [Group P'] [Group P'']

/-- The preimage under a homomorphism. -/
def comap (f : P →* P') (t : Footprint P') : Footprint P :=
  ⟨t.colour, f ⁻¹' t.members, t.keeper.comap f⟩

theorem comap_comap (f : P →* P') (g : P' →* P'') (t : Footprint P'') :
    (t.comap g).comap f = t.comap (g.comp f) :=
  rfl

/-- The action by conjugation. -/
instance : MulAction P (Footprint P) where
  smul x t := t.comap (MulAut.conj x⁻¹).toMonoidHom
  one_smul t := by
    change t.comap _ = t
    rw [inv_one, map_one]
    rfl
  mul_smul x y t := by
    change t.comap _ = (t.comap _).comap _
    rw [comap_comap, mul_inv_rev, map_mul]
    rfl

theorem smul_def (x : P) (t : Footprint P) : x • t = t.comap (MulAut.conj x⁻¹).toMonoidHom :=
  rfl

@[simp]
theorem colour_smul (x : P) (t : Footprint P) : (x • t).colour = t.colour :=
  rfl

/-- Preimages are equivariant. -/
theorem comap_smul (f : P →* P') (x : P) (t : Footprint P') :
    (f x • t).comap f = x • t.comap f := by
  rw [smul_def, smul_def, comap_comap, comap_comap]
  congr 1
  ext y
  simp

/-- A footprint is visible when it is large enough to determine the mark. -/
def IsVisible (t : Footprint P) : Prop :=
  match t.colour with
  | 0 => t.members.Nonempty ∨ IsLarge t.keeper
  | 1 => ∃ g ∈ t.keeper, ∃ k ∈ t.keeper, ¬ Commute g k
  | 2 => t.keeper ≠ ⊥

/-- A footprint with a visible preimage is visible. -/
theorem IsVisible.of_comap {f : P →* P'} (hf : Injective f) {t : Footprint P'}
    (h : (t.comap f).IsVisible) : t.IsVisible := by
  obtain ⟨c, M, K⟩ := t
  fin_cases c
  · refine h.imp (fun ⟨x, hx⟩ => ⟨f x, hx⟩) fun h => ?_
    exact ((isLarge_map_iff hf).2 h).mono (Subgroup.map_comap_le f K)
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨f x, hx, f y, hy, fun h => hxy (h.of_map hf)⟩
  · rintro (rfl : K = ⊥)
    refine h ((Subgroup.eq_bot_iff_forall _).2 fun x hx => hf ?_)
    exact (Subgroup.mem_bot.1 hx).trans (map_one f).symm

/-- The action keeps visible footprints. -/
theorem IsVisible.smul {t : Footprint P} (h : t.IsVisible) (x : P) : (x • t).IsVisible :=
  .of_comap (f := (MulAut.conj x).toMonoidHom) (MulAut.conj x).injective (by
    have e : (x • t).comap (MulAut.conj x).toMonoidHom = t := by
      rw [smul_def, comap_comap]
      have e : (MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj x).toMonoidHom = .id P := by
        ext y
        simp [mul_assoc]
      rw [e]
      rfl
    rwa [e])

end Footprint

namespace Mark

variable {P Q Γ Γ' : Type} [Group P] [Group Q] [Group Γ] [Group Γ']

/-- The elements of a group that belong to a mark, and those that keep it. -/
def toFootprint : Mark Γ → Footprint Γ
  | fibre c _ => ⟨0, {g | .mk g = c}, stabilizer Γ c⟩
  | rigid K _ => ⟨1, K, K⟩
  | torus T _ => ⟨2, T, T⟩

@[simp]
theorem colour_toFootprint (w : Mark Γ) : w.toFootprint.colour = w.colour := by
  cases w <;> rfl

/-- Isomorphisms respect the elements that belong to a mark. -/
theorem comap_toFootprint_map (e : Γ ≃* Γ') (w : Mark Γ) :
    (w.map e).toFootprint.comap e.toMonoidHom = w.toFootprint := by
  cases w with
  | fibre c hc =>
    refine Footprint.ext rfl (Set.ext fun g => ?_) (Subgroup.ext fun g => ?_)
    · exact (PowerClass.map_injective (f := e.toMonoidHom) e.injective).eq_iff (a := .mk g)
    · change e.toMonoidHom g • c.map e.toMonoidHom = c.map e.toMonoidHom ↔ g • c = c
      rw [← PowerClass.map_smul]
      exact (PowerClass.map_injective (f := e.toMonoidHom) e.injective).eq_iff
  | rigid K hK =>
    exact Footprint.ext rfl (Set.preimage_image_eq _ e.injective)
      (Subgroup.comap_map_eq_self_of_injective e.injective K)
  | torus T hT =>
    exact Footprint.ext rfl (Set.preimage_image_eq _ e.injective)
      (Subgroup.comap_map_eq_self_of_injective e.injective T)

/-- **The footprint of a mark** in a group that maps to its group. -/
def footprint (f : P →* Γ) (w : Mark Γ) : Footprint P :=
  w.toFootprint.comap f

theorem footprint_comp (f : P →* Γ) (φ : Q →* P) (w : Mark Γ) :
    w.footprint (f.comp φ) = (w.footprint f).comap φ :=
  rfl

/-- Isomorphisms keep footprints. -/
theorem footprint_map (e : Γ ≃* Γ') (f : P →* Γ) (w : Mark Γ) :
    (w.map e).footprint (e.toMonoidHom.comp f) = w.footprint f := by
  rw [footprint, ← Footprint.comap_comap, comap_toFootprint_map]
  rfl

/-- **Footprints are equivariant.** -/
theorem footprint_map_conj (f : P →* Γ) (x : P) (w : Mark Γ) :
    (w.map (MulAut.conj (f x))).footprint f = x • w.footprint f := by
  have h : f = (MulAut.conj (f x)).toMonoidHom.comp (f.comp (MulAut.conj x⁻¹).toMonoidHom) := by
    ext y
    simp [mul_assoc]
  exact (congrArg (fun g => (w.map (MulAut.conj (f x))).footprint g) h).trans
    (footprint_map (MulAut.conj (f x)) (f.comp (MulAut.conj x⁻¹).toMonoidHom) w)

end Mark

end UniversalPairing
