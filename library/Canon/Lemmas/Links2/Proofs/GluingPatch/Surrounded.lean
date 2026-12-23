import Canon.Lemmas.Topology.TetrahedralGluing.Patch

/-!
# Patches in their surroundings

An isomorphism of patches fixes the ports.  It is the same as an isomorphism, in the official sense,
of the gluings assembled from the two patches, that is the identity on the surroundings, whatever
these are.  In the same way a 2–3 move inside a patch is an official 2–3 move of the assembled
gluings that keeps the surroundings.

## Main results

* `Published2.Links.GluingPatch.isIso_iff_assemble`: isomorphisms of patches.
* `Published2.Links.GluingPatch.isMove23_iff_assemble`: 2–3 moves inside patches.
-/

universe u v w

open Equiv TetrahedralGluing

namespace Published2.Links.GluingPatch

/-- The bijection `e` of the tetrahedra and the relabellings `π` of their vertices form an
isomorphism of gluings. -/
def IsIsoVia {σ : Type u} {σ' : Type v} (K : TetrahedralGluing σ) (L : TetrahedralGluing σ')
    (e : σ ≃ σ') (π : σ → Perm (Fin 4)) : Prop :=
  ∀ f : σ × Fin 4,
    L.partner (e f.1, π f.1 f.2) = (e (K.partner f).1, π (K.partner f).1 (K.partner f).2) ∧
      L.vertexMap (e f.1, π f.1 f.2) = π (K.partner f).1 * K.vertexMap f * (π f.1)⁻¹

/-- Gluings are isomorphic, in the official sense, when there is such an isomorphism. -/
theorem isIso_iff_exists {σ : Type u} {σ' : Type v} {K : TetrahedralGluing σ}
    {L : TetrahedralGluing σ'} : K.IsIso L ↔ ∃ e π, IsIsoVia K L e π := Iff.rfl

variable {α α' : Type u} {B : Type v}

/-- Surroundings that exist for all ports: a row of tetrahedra at each port. -/
def collar (B : Type v) : Context (B × ℕ) B where
  partner
    | .inr b => .inl ((b, 0), 3)
    | .inl ((b, n), 0) => .inl ((b, n), 1)
    | .inl ((b, n), 1) => .inl ((b, n), 0)
    | .inl ((b, n), 2) => .inl ((b, n + 1), 3)
    | .inl ((b, 0), 3) => .inr b
    | .inl ((b, n + 1), 3) => .inl ((b, n), 2)
  map
    | .inr _ => 1
    | .inl (_, 0) => swap 0 1
    | .inl (_, 1) => swap 0 1
    | .inl (_, 2) => swap 2 3
    | .inl ((_, 0), 3) => 1
    | .inl ((_, _ + 1), 3) => swap 2 3
  partner_partner := by
    rintro (⟨⟨b, _ | n⟩, a⟩ | b)
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
    · rfl
  partner_ne := by
    rintro (⟨⟨b, _ | n⟩, a⟩ | b)
    · fin_cases a <;> simp
    · fin_cases a <;> simp
    · simp
  map_self := by
    rintro (⟨⟨b, _ | n⟩, a⟩ | b)
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
    · rfl
  map_partner := by
    rintro (⟨⟨b, _ | n⟩, a⟩ | b)
    · fin_cases a <;> simp
    · fin_cases a <;> simp
    · simp

/-- The face of the assembled gluing to which a face paired with `x` in the patch is glued. -/
def seen : α × Fin 4 ⊕ B → (B × ℕ ⊕ α) × Fin 4 :=
  Sum.elim (fun g => (.inr g.1, g.2)) fun b => (.inl (b, 0), 3)

/-- Different faces and ports are seen differently. -/
theorem seen_injective : Function.Injective (seen : α × Fin 4 ⊕ B → _) := by
  rintro (⟨i, a⟩ | b) (⟨j, c⟩ | b') h <;> simp_all [seen]

/-- The pairing of a patch can be read off the gluing assembled with the rows of tetrahedra. -/
theorem assemble_collar (P : Patch α B) (i : α) (a : Fin 4) :
    (P.assemble (collar B)).partner (.inr i, a) = seen (P.partner (.inl (i, a))) ∧
      (P.assemble (collar B)).vertexMap (.inr i, a) = P.map (.inl (i, a)) := by
  cases hp : P.partner (.inl (i, a)) with
  | inl g => exact P.assemble_inner _ hp
  | inr b =>
    have hb : P.partner (.inr b) = .inl (i, a) := by rw [← hp, P.partner_partner]
    have hf : P.portFace b = (i, a) := Sum.inl_injective ((P.inl_portFace b).trans hb)
    obtain ⟨h₁, h₂⟩ := P.assemble_embed (collar B) (.inr b)
    simp only [Patch.embed, hf, collar, one_mul] at h₁ h₂
    exact ⟨h₁, h₂.trans (by rw [← P.map_partner, hb])⟩

/-- Two patches are isomorphic exactly when, for one bijection of their tetrahedra and one family of
relabellings, the identity of the surroundings extends to an isomorphism of the assembled gluings,
whatever the surroundings are. -/
theorem isIso_iff_assemble (P : Patch α B) (Q : Patch α' B) :
    P.IsIso Q ↔ ∃ (e : α ≃ α') (π : α → Perm (Fin 4)), ∀ (τ : Type v) (C : Context τ B),
      IsIsoVia (P.assemble C) (Q.assemble C) ((Equiv.refl τ).sumCongr e)
        (Sum.elim (fun _ => 1) π) := by
  refine exists_congr fun e => exists_congr fun π => ⟨fun h τ C => Patch.iso_assemble h C,
    fun h f => ?_⟩
  obtain ⟨h₁, h₂⟩ := h _ (collar B) (.inr f.1, f.2)
  simp only [assemble_collar, sumCongr_apply, Sum.map_inr, Sum.elim_inr] at h₁ h₂
  refine ⟨seen_injective (h₁.trans ?_), h₂.trans ?_⟩
  · rcases P.partner (.inl f) with g | b <;> simp [seen]
  · rcases P.partner (.inl f) with g | b <;> simp [seen]

/-- The patch `Q` arises from the patch `P` by a 2–3 move inside it exactly when, in all
surroundings, the gluing assembled from `Q` arises by this move from the gluing assembled from
`P`. -/
theorem isMove23_iff_assemble (P : Patch (α ⊕ Fin 2) B) (Q : Patch (α ⊕ Fin 3) B) :
    P.IsMove23 Q ↔ ∀ (τ : Type v) (C : Context τ B),
      IsMove23 ((P.assemble C).reindex (sumAssoc τ α (Fin 2)).symm)
        ((Q.assemble C).reindex (sumAssoc τ α (Fin 3)).symm) := by
  refine ⟨fun h τ C => h.assemble C, fun h => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h _ (collar B)
  let up : ∀ n, (α ⊕ Fin n) × Fin 4 ⊕ B → ((B × ℕ ⊕ α) ⊕ Fin n) × Fin 4 :=
    fun n x => ((sumAssoc _ α (Fin n)).symm (seen x).1, (seen x).2)
  have hup : ∀ {n : ℕ} {x y}, up n x = up n y → x = y := fun {n x y} h => by
    obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
    exact seen_injective (Prod.ext ((sumAssoc _ α (Fin n)).symm.injective h) h')
  have hR : ∀ {n : ℕ} (R : Patch (α ⊕ Fin n) B) (f : (α ⊕ Fin n) × Fin 4),
      ((R.assemble (collar B)).reindex (sumAssoc _ α (Fin n)).symm).partner (up n (.inl f)) =
          up n (R.partner (.inl f)) ∧
        ((R.assemble (collar B)).reindex (sumAssoc _ α (Fin n)).symm).vertexMap (up n (.inl f)) =
          R.map (.inl f) := fun {n} R f => by
    simp [reindex, up, seen, assemble_collar]
  have hmove : ∀ x : (α ⊕ Fin 2) × Fin 4 ⊕ B,
      move23Face (up 2 x) = (up 3 (Patch.moveFace x).1, (Patch.moveFace x).2) := by
    rintro (⟨i | i, a⟩ | b)
    · rfl
    · simp only [up, seen, Patch.moveFace, move23Face, Sum.elim_inl, sumAssoc_symm_apply_inr_inr]
      split_ifs <;> rfl
    · rfl
  refine ⟨hup ((hR P _).1.symm.trans h₁), (hR P _).2.symm.trans h₂, fun k l hkl => ?_,
    fun f hf => ?_⟩
  · obtain ⟨k₁, k₂⟩ := h₃ k l hkl
    exact ⟨hup ((hR Q _).1.symm.trans k₁), (hR Q _).2.symm.trans k₂⟩
  · have hf' : (up 2 (.inl f)).1.isRight → (up 2 (.inl f)).2 ≠ 3 := by
      obtain ⟨i | i, a⟩ := f
      · simp [up, seen]
      · simpa [up, seen] using hf
    obtain ⟨k₁, k₂⟩ := h₄ _ hf'
    rw [(hR P f).1, hmove, hmove] at k₁ k₂
    rw [(hR P f).2] at k₂
    exact ⟨hup ((hR Q _).1.symm.trans k₁), (hR Q _).2.symm.trans k₂⟩

end Published2.Links.GluingPatch
