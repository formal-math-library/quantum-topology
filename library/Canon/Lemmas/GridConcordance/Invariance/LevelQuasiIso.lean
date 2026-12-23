/-
Chain maps that are bijective on the homology of every level and degree.
-/
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

/-!
# Homogeneous filtered quasi-isomorphisms

The complexes here are abelian groups with pieces and levels indexed by the integers.  A chain map
is a level quasi-isomorphism when it preserves both and is bijective on the homology of every level
in every degree.  Where the levels are sums of their homogeneous parts it is enough that the map is
bijective on the homology of the levels, forgetting the degrees.

## Main results

* `GridConcordance.IsLevelQuasiIso.comp`
* `GridConcordance.IsLevelQuasiIso.of_inhomogeneous`
* `GridConcordance.bijective_cone_of_bijective`: the cones of commuting endomorphisms.
-/

namespace GridConcordance

section Others

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The sum of the pieces of all degrees but one. -/
def otherDegrees (g : ℤ → AddSubgroup M) (e : ℤ) : AddSubgroup M := ⨆ (e') (_ : e' ≠ e), g e'

/-- A map shifting the degrees carries the other degrees into the other degrees. -/
theorem map_mem_otherDegrees {g : ℤ → AddSubgroup M} {g' : ℤ → AddSubgroup N} (f : M →+ N)
    (k : ℤ) (hf : ∀ e x, x ∈ g e → f x ∈ g' (e + k)) {e : ℤ} {x : M}
    (hx : x ∈ otherDegrees g e) : f x ∈ otherDegrees g' (e + k) := by
  have h : otherDegrees g e ≤ (otherDegrees g' (e + k)).comap f :=
    iSup₂_le fun e' he' y hy => AddSubgroup.mem_comap.2
      (AddSubgroup.mem_iSup_of_mem (e' + k)
        (AddSubgroup.mem_iSup_of_mem (by omega) (hf e' y hy)))
  exact h hx

/-- An element of a sum of homogeneous parts is one of degree `e` plus other degrees. -/
theorem exists_mem_sub_mem_otherDegrees {g : ℤ → AddSubgroup M} {L : AddSubgroup M}
    (hL : L ≤ ⨆ e, L ⊓ g e) (e : ℤ) {x : M} (hx : x ∈ L) :
    ∃ y ∈ L, y ∈ g e ∧ x - y ∈ otherDegrees g e := by
  refine AddSubgroup.iSup_induction (C := fun x => ∃ y ∈ L, y ∈ g e ∧ x - y ∈ otherDegrees g e)
    _ (hL hx) (fun e' z hz => ?_) ⟨0, zero_mem _, zero_mem _, by simp⟩ ?_
  · by_cases he : e' = e
    · subst he
      exact ⟨z, hz.1, hz.2, by simp⟩
    · refine ⟨0, zero_mem _, zero_mem _, ?_⟩
      rw [sub_zero]
      exact AddSubgroup.mem_iSup_of_mem e' (AddSubgroup.mem_iSup_of_mem he hz.2)
  · rintro x x' ⟨y, hy, hye, hxy⟩ ⟨y', hy', hye', hxy'⟩
    refine ⟨y + y', add_mem hy hy', add_mem hye hye', ?_⟩
    rw [add_sub_add_comm]
    exact add_mem hxy hxy'

/-- An element of degree `e` lying in the other degrees is zero. -/
theorem eq_zero_of_mem_otherDegrees {g : ℤ → AddSubgroup M} (hg : iSupIndep g) {e : ℤ} {x : M}
    (hx : x ∈ g e) (hx' : x ∈ otherDegrees g e) : x = 0 :=
  (hg e).le_bot ⟨hx, hx'⟩

end Others

/-- A chain map preserving degrees and levels that is bijective on the homology of every level in
every degree.  It is the notion of `Grid.Diagram.IsLevelQuasiIso`, which is about the grid
complexes with their total levels and asks for compatibility with variables as well, for abelian
groups with any pieces and levels. -/
structure IsLevelQuasiIso {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (gA LA : ℤ → AddSubgroup A) (dA : A →+ A) (gB LB : ℤ → AddSubgroup B) (dB : B →+ B)
    (φ : A →+ B) : Prop where
  /-- The map preserves the degree. -/
  map_grade : ∀ e, ∀ a ∈ gA e, φ a ∈ gB e
  /-- The map preserves every level. -/
  map_level : ∀ s, ∀ a ∈ LA s, φ a ∈ LB s
  /-- The map commutes with the differentials. -/
  map_d : ∀ a, φ (dA a) = dB (φ a)
  /-- A cycle whose image bounds in its level bounds in its level. -/
  injective : ∀ s e, ∀ a ∈ LA s, a ∈ gA e → dA a = 0 →
    (∃ b ∈ LB s, b ∈ gB (e + 1) ∧ dB b = φ a) → ∃ a' ∈ LA s, a' ∈ gA (e + 1) ∧ dA a' = a
  /-- Every cycle of a level is an image up to a boundary of that level. -/
  surjective : ∀ s e, ∀ b ∈ LB s, b ∈ gB e → dB b = 0 →
    ∃ a ∈ LA s, a ∈ gA e ∧ dA a = 0 ∧ ∃ b' ∈ LB s, b' ∈ gB (e + 1) ∧ dB b' = φ a - b

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {gA LA : ℤ → AddSubgroup A} {dA : A →+ A} {gB LB : ℤ → AddSubgroup B} {dB : B →+ B}
  {gC LC : ℤ → AddSubgroup C} {dC : C →+ C}

/-- Level quasi-isomorphisms compose. -/
theorem IsLevelQuasiIso.comp {φ : A →+ B} {ψ : B →+ C}
    (hψ : IsLevelQuasiIso gB LB dB gC LC dC ψ) (hφ : IsLevelQuasiIso gA LA dA gB LB dB φ) :
    IsLevelQuasiIso gA LA dA gC LC dC (ψ.comp φ) where
  map_grade e a ha := hψ.map_grade e _ (hφ.map_grade e a ha)
  map_level s a ha := hψ.map_level s _ (hφ.map_level s a ha)
  map_d a := by rw [AddMonoidHom.comp_apply, hφ.map_d, hψ.map_d, AddMonoidHom.comp_apply]
  injective s e a ha hae hda hc :=
    hφ.injective s e a ha hae hda
      (hψ.injective s e _ (hφ.map_level s a ha) (hφ.map_grade e a hae)
        (by rw [← hφ.map_d, hda, map_zero]) hc)
  surjective s e c hc hce hdc := by
    obtain ⟨b, hb, hbe, hdb, c', hc', hce', hdc'⟩ := hψ.surjective s e c hc hce hdc
    obtain ⟨a, ha, hae, hda, b', hb', hbe', hdb'⟩ := hφ.surjective s e b hb hbe hdb
    refine ⟨a, ha, hae, hda, ψ b' + c', add_mem (hψ.map_level s b' hb') hc',
      add_mem (hψ.map_grade _ b' hbe') hce', ?_⟩
    rw [map_add, ← hψ.map_d, hdb', map_sub, hdc', AddMonoidHom.comp_apply]
    abel

/-- A degree preserving filtered chain map that is bijective on the homology of every level is
so in every degree, when the levels are sums of their homogeneous parts. -/
theorem IsLevelQuasiIso.of_inhomogeneous {φ : A →+ B} (hgA : iSupIndep gA) (hgB : iSupIndep gB)
    (hLA : ∀ s, LA s ≤ ⨆ e, LA s ⊓ gA e) (hLB : ∀ s, LB s ≤ ⨆ e, LB s ⊓ gB e)
    (hdA : ∀ e, ∀ a ∈ gA e, dA a ∈ gA (e - 1)) (hdB : ∀ e, ∀ b ∈ gB e, dB b ∈ gB (e - 1))
    (hg : ∀ e, ∀ a ∈ gA e, φ a ∈ gB e) (hl : ∀ s, ∀ a ∈ LA s, φ a ∈ LB s)
    (hd : ∀ a, φ (dA a) = dB (φ a))
    (hinj : ∀ s, ∀ a ∈ LA s, dA a = 0 → (∃ b ∈ LB s, dB b = φ a) → ∃ a' ∈ LA s, dA a' = a)
    (hsurj : ∀ s, ∀ b ∈ LB s, dB b = 0 →
      ∃ a ∈ LA s, dA a = 0 ∧ ∃ b' ∈ LB s, dB b' = φ a - b) :
    IsLevelQuasiIso gA LA dA gB LB dB φ := by
  have hdA' : ∀ e, ∀ a ∈ gA (e + 1), dA a ∈ gA e := fun e a ha => by
    have h := hdA _ a ha
    rwa [add_sub_cancel_right] at h
  have hdB' : ∀ e, ∀ b ∈ gB (e + 1), dB b ∈ gB e := fun e b hb => by
    have h := hdB _ b hb
    rwa [add_sub_cancel_right] at h
  refine ⟨hg, hl, hd, fun s e a ha hae hda ⟨b, hb, _, hdb⟩ => ?_, fun s e b hb hbe hdb => ?_⟩
  · obtain ⟨a', ha', hda'⟩ := hinj s a ha hda ⟨b, hb, hdb⟩
    obtain ⟨y, hy, hye, hay⟩ := exists_mem_sub_mem_otherDegrees (hLA s) (e + 1) ha'
    refine ⟨y, hy, hye, (sub_eq_zero.1 (eq_zero_of_mem_otherDegrees hgA
      (sub_mem hae (hdA' e y hye)) ?_)).symm⟩
    have h := map_mem_otherDegrees dA (-1) hdA hay
    rwa [map_sub, hda', add_neg_cancel_right] at h
  · obtain ⟨a, ha, hda, b', hb', hdb'⟩ := hsurj s b hb hdb
    obtain ⟨a₀, ha₀, hae, ha'⟩ := exists_mem_sub_mem_otherDegrees (hLA s) e ha
    obtain ⟨b₀, hb₀, hbe₀, hb''⟩ := exists_mem_sub_mem_otherDegrees (hLB s) (e + 1) hb'
    have hda₀ : dA a₀ = 0 := by
      refine eq_zero_of_mem_otherDegrees hgA (hdA e a₀ hae) ?_
      have h := neg_mem (map_mem_otherDegrees dA (-1) hdA ha')
      rwa [map_sub, hda, zero_sub, neg_neg, ← sub_eq_add_neg] at h
    refine ⟨a₀, ha₀, hae, hda₀, b₀, hb₀, hbe₀, sub_eq_zero.1 (eq_zero_of_mem_otherDegrees hgB
      (sub_mem (hdB' e b₀ hbe₀) (sub_mem (hg e a₀ hae) hbe)) ?_)⟩
    have h₁ := map_mem_otherDegrees φ 0 (fun e' x hx => (add_zero e').symm ▸ hg e' x hx) ha'
    have h₂ := map_mem_otherDegrees dB (-1) hdB hb''
    rw [add_zero] at h₁
    rw [add_neg_cancel_right] at h₂
    have h := sub_mem h₁ h₂
    rw [map_sub, map_sub, hdb'] at h
    convert h using 1
    abel

/-- **The cones of commuting endomorphisms.**  A chain map that commutes with endomorphisms `u`,
`v` and is bijective on the homology of two subgroups and of their targets is bijective on the
homology of the cone `(a, b) ↦ (d a, u a - d b)` on those subgroups. -/
theorem bijective_cone_of_bijective {u : A →+ A} {v : B →+ B} {φ : A →+ B}
    {L₁ L₀ : AddSubgroup A} {M₁ M₀ : AddSubgroup B}
    (hd : ∀ a, φ (dA a) = dB (φ a)) (hu : ∀ a, φ (u a) = v (φ a))
    (huA : ∀ a, dA (u a) = u (dA a)) (hvB : ∀ b, dB (v b) = v (dB b))
    (hL : ∀ a ∈ L₁, u a ∈ L₀) (hM : ∀ b ∈ M₁, v b ∈ M₀)
    (hl₁ : ∀ a ∈ L₁, φ a ∈ M₁) (hl₀ : ∀ a ∈ L₀, φ a ∈ M₀)
    (hi₁ : ∀ a ∈ L₁, dA a = 0 → (∃ b ∈ M₁, dB b = φ a) → ∃ a' ∈ L₁, dA a' = a)
    (hi₀ : ∀ a ∈ L₀, dA a = 0 → (∃ b ∈ M₀, dB b = φ a) → ∃ a' ∈ L₀, dA a' = a)
    (hs₁ : ∀ b ∈ M₁, dB b = 0 → ∃ a ∈ L₁, dA a = 0 ∧ ∃ b' ∈ M₁, dB b' = φ a - b)
    (hs₀ : ∀ b ∈ M₀, dB b = 0 → ∃ a ∈ L₀, dA a = 0 ∧ ∃ b' ∈ M₀, dB b' = φ a - b) :
    (∀ a ∈ L₁, ∀ b ∈ L₀, dA a = 0 → u a - dA b = 0 →
      (∃ p ∈ M₁, ∃ q ∈ M₀, dB p = φ a ∧ v p - dB q = φ b) →
      ∃ a' ∈ L₁, ∃ b' ∈ L₀, dA a' = a ∧ u a' - dA b' = b) ∧
    ∀ p ∈ M₁, ∀ q ∈ M₀, dB p = 0 → v p - dB q = 0 →
      ∃ a ∈ L₁, ∃ b ∈ L₀, dA a = 0 ∧ u a - dA b = 0 ∧
        ∃ p' ∈ M₁, ∃ q' ∈ M₀, dB p' = φ a - p ∧ v p' - dB q' = φ b - q := by
  refine ⟨fun a ha b hb hda hab ⟨p, hp, q, hq, hdp, hpq⟩ => ?_, fun p hp q hq hdp hpq => ?_⟩
  · obtain ⟨a₁, ha₁, hda₁⟩ := hi₁ a ha hda ⟨p, hp, hdp⟩
    obtain ⟨z, hz, hdz, g, hg, hdg⟩ := hs₁ (p - φ a₁) (sub_mem hp (hl₁ a₁ ha₁))
      (by rw [map_sub, hdp, ← hd, hda₁, sub_self])
    obtain ⟨b₁, hb₁, hdb₁⟩ := hi₀ (b - u a₁ - u z) (sub_mem (sub_mem hb (hL a₁ ha₁)) (hL z hz))
      (by rw [map_sub, map_sub, huA, huA, hda₁, hdz, map_zero, sub_zero, ← neg_eq_zero, neg_sub,
        hab])
      ⟨-(v g) - q, sub_mem (neg_mem (hM g hg)) hq, by
        rw [map_sub, map_neg, hvB, hdg, map_sub φ, map_sub φ, hu, hu, ← hpq, map_sub v, map_sub v]
        abel⟩
    refine ⟨a₁ + z, add_mem ha₁ hz, -b₁, neg_mem hb₁, by rw [map_add, hdz, add_zero, hda₁], ?_⟩
    rw [map_add, map_neg, hdb₁]
    abel
  · obtain ⟨z, hz, hdz, g, hg, hdg⟩ := hs₁ p hp hdp
    obtain ⟨b₀, hb₀, hdb₀⟩ := hi₀ (u z) (hL z hz) (by rw [huA, hdz, map_zero])
      ⟨q + v g, add_mem hq (hM g hg), by
        rw [map_add, hvB, hdg, hu, map_sub, ← sub_eq_zero.1 hpq]
        abel⟩
    obtain ⟨z₀, hz₀, hdz₀, h, hh, hdh⟩ := hs₀ (q + v g - φ b₀)
      (sub_mem (add_mem hq (hM g hg)) (hl₀ b₀ hb₀))
      (by rw [map_sub, map_add, hvB, hdg, ← hd, hdb₀, hu, map_sub, ← sub_eq_zero.1 hpq]; abel)
    refine ⟨z, hz, b₀ + z₀, add_mem hb₀ hz₀, hdz, ?_, g, hg, -h, neg_mem hh, hdg, ?_⟩
    · rw [map_add, hdb₀, hdz₀, add_zero, sub_self]
    · rw [map_neg, hdh, map_add]
      abel

end GridConcordance
