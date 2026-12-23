/-
Gluing spheres to a stable curve at marked points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# Spheres at marked points

At some of the marked points of a stable curve a sphere is glued, with three marked points of which
the first is glued and the second takes the place of the marked point of the curve.

## Main results

* `GromovWitten.exists_isGluingPattern_spheres`
-/

open Function Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {n : ℕ} {K : Type}

/-- The genera of the parts: the curve, and a sphere for every `k` in `K`. -/
abbrev joinGenus (g : ℕ) (v : Option K) : ℕ :=
  v.elim g fun _ => 0

/-- The numbers of marked points of the parts. -/
abbrev joinPoints (n : ℕ) (v : Option K) : ℕ :=
  v.elim n fun _ => 3

/-- A marked point of the curve. -/
def curveSeat (K : Type) (k : Fin n) : Σ v : Option K, Fin (joinPoints n v) :=
  ⟨none, k⟩

/-- A marked point of a sphere. -/
def sphereSeat (n : ℕ) (k : K) (l : Fin 3) : Σ v : Option K, Fin (joinPoints n v) :=
  ⟨some k, l⟩

theorem curveSeat_injective : Injective (curveSeat K : Fin n → _) := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

theorem sphereSeat_inj {k k' : K} {l l' : Fin 3} :
    sphereSeat n k l = sphereSeat n k' l' ↔ k = k' ∧ l = l' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  obtain rfl := Option.some_injective _ (congrArg Sigma.fst h)
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩

theorem curveSeat_ne_sphereSeat {k : Fin n} {k' : K} {l : Fin 3} :
    curveSeat K k ≠ sphereSeat n k' l := fun h => by
  cases congrArg Sigma.fst h

/-- **Spheres at marked points** form a gluing pattern.  The first marked points of the result are
those of the curve at which no sphere is glued and the second ones of the spheres. -/
theorem exists_isGluingPattern_spheres [Fintype K] (g : ℕ) {m : K → Fin n} (hm : Injective m) :
    ∃ (r : ℕ) (leg : Fin (n + r) → Σ v : Option K, Fin (joinPoints n v)),
      IsGluingPattern (joinGenus g) (joinPoints n) g (n + r)
        (range fun k => s(curveSeat K (m k), sphereSeat n k 0)) leg ∧
      (∀ k, k ∉ range m → leg (k.castAdd r) = curveSeat K k) ∧
      (∀ k, leg ((m k).castAdd r) = sphereSeat n k 1) ∧
        ∀ l : Fin r, ∃ k, leg (l.natAdd n) = sphereSeat n k 2 := by
  classical
  let en := Fintype.equivFin K
  let a : Fin n → Σ v : Option K, Fin (joinPoints n v) := fun k =>
    if h : ∃ k', m k' = k then sphereSeat n h.choose 1 else curveSeat K k
  have ha₁ (k) (hk : k ∉ range m) : a k = curveSeat K k := dif_neg hk
  have ha₂ (k) : a (m k) = sphereSeat n k 1 := by
    have h : ∃ k', m k' = m k := ⟨k, rfl⟩
    rw [show a (m k) = _ from dif_pos h, hm h.choose_spec]
  let b : Fin (Fintype.card K) → Σ v : Option K, Fin (joinPoints n v) := fun l =>
    sphereSeat n (en.symm l) 2
  have hab : Injective (Fin.append a b) := by
    refine Fin.append_injective_iff.2 ⟨fun k k' h => ?_, fun l l' h => ?_, fun k l h => ?_⟩
    · by_cases hk : k ∈ range m <;> by_cases hk' : k' ∈ range m
      · obtain ⟨k, rfl⟩ := hk
        obtain ⟨k', rfl⟩ := hk'
        rw [ha₂, ha₂, sphereSeat_inj] at h
        rw [h.1]
      · obtain ⟨k, rfl⟩ := hk
        rw [ha₂, ha₁ _ hk'] at h
        exact absurd h.symm curveSeat_ne_sphereSeat
      · obtain ⟨k', rfl⟩ := hk'
        rw [ha₂, ha₁ _ hk] at h
        exact absurd h curveSeat_ne_sphereSeat
      · rw [ha₁ _ hk, ha₁ _ hk'] at h
        exact curveSeat_injective h
    · exact en.symm.injective (sphereSeat_inj.1 h).1
    · by_cases hk : k ∈ range m
      · obtain ⟨k, rfl⟩ := hk
        rw [ha₂] at h
        exact absurd (sphereSeat_inj.1 h).2 (by decide)
      · rw [ha₁ _ hk] at h
        exact curveSeat_ne_sphereSeat h
  have hleg (j) : (∃ k, k ∉ range m ∧ Fin.append a b j = curveSeat K k) ∨
      ∃ k l, l ≠ 0 ∧ Fin.append a b j = sphereSeat n k l := by
    induction j using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      by_cases hk : k ∈ range m
      · obtain ⟨k, rfl⟩ := hk
        exact .inr ⟨k, 1, by decide, ha₂ k⟩
      · exact .inl ⟨k, hk, ha₁ k hk⟩
    | right l =>
      rw [Fin.append_right]
      exact .inr ⟨_, 2, by decide, rfl⟩
  refine ⟨Fintype.card K, Fin.append a b, ⟨⟨none⟩, hab, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun k hk => ?_,
    fun k => ?_, fun l => ⟨en.symm l, Fin.append_right a b l⟩⟩
  · rintro _ ⟨k, rfl⟩ h
    exact curveSeat_ne_sphereSeat (Sym2.mk_isDiag_iff.1 h)
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ p hp hp'
    suffices k = k' by rw [this]
    rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hp' with h | h
    · exact hm (curveSeat_injective h)
    · exact absurd h curveSeat_ne_sphereSeat
    · exact absurd h.symm curveSeat_ne_sphereSeat
    · exact (sphereSeat_inj.1 h).1
  · rintro j _ ⟨k, rfl⟩ h
    rcases hleg j with ⟨k', hk', hj⟩ | ⟨k', l, hl, hj⟩ <;> rw [hj] at h <;>
      rcases Sym2.mem_iff.1 h with h | h
    · exact hk' ⟨k, (curveSeat_injective h).symm⟩
    · exact curveSeat_ne_sphereSeat h
    · exact curveSeat_ne_sphereSeat h.symm
    · exact hl (sphereSeat_inj.1 h).2
  · rintro ⟨_ | k, l⟩
    · change curveSeat K l ∈ _ ∨ ∃ z ∈ _, curveSeat K l ∈ z
      by_cases hl : l ∈ range m
      · obtain ⟨k, rfl⟩ := hl
        exact .inr ⟨_, ⟨k, rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact .inl ⟨l.castAdd _, (Fin.append_left a b l).trans (ha₁ l hl)⟩
    · change sphereSeat n k l ∈ _ ∨ ∃ z ∈ _, sphereSeat n k l ∈ z
      obtain rfl | rfl | rfl : l = (0 : Fin 3) ∨ l = (1 : Fin 3) ∨ l = (2 : Fin 3) := by
        change Fin 3 at l
        fin_cases l <;> simp
      · exact .inr ⟨_, ⟨k, rfl⟩, Sym2.mem_mk_right _ _⟩
      · exact .inl ⟨(m k).castAdd _, (Fin.append_left a b _).trans (ha₂ k)⟩
      · refine .inl ⟨(en k).natAdd n, (Fin.append_right a b _).trans ?_⟩
        rw [show b (en k) = sphereSeat n (en.symm (en k)) 2 from rfl, en.symm_apply_apply]
  · have h0 (k : K) : Relation.EqvGen (fun a b => ∃ z ∈ range fun k =>
        s(curveSeat K (m k), sphereSeat n k 0), ∃ p ∈ z, ∃ q ∈ z, p.1 = a ∧ q.1 = b)
          none (some k) :=
      .rel _ _ ⟨_, ⟨k, rfl⟩, _, Sym2.mem_mk_left _ _, _, Sym2.mem_mk_right _ _, rfl, rfl⟩
    rintro (_ | k) (_ | k')
    exacts [.refl _, h0 k', (h0 k).symm, (h0 k).symm.trans _ _ _ (h0 k')]
  · rw [ncard_range_of_injective fun k k' h => ?_, Fintype.sum_option, Fintype.card_option]
    · simp [add_assoc]
    · rcases Sym2.eq_iff.1 h with h | h
      exacts [hm (curveSeat_injective h.1), absurd h.1 curveSeat_ne_sphereSeat]
  · exact (Fin.append_left a b k).trans (ha₁ k hk)
  · exact (Fin.append_left a b _).trans (ha₂ k)

end GromovWitten
