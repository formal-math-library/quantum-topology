/-
Lemmas only: homology of a differential on free modules over sets of basis elements.
-/
import Canon.Grid.Homology
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Homology on supported vectors

For a differential `D` on `α →₀ k` and sets `s`, `t` of basis elements, thought of as those of two
neighbouring degrees, `Finsupp.supportedHomology D s t` is the cycles on `s` modulo the boundaries
of vectors on `t`.  It does not change when a relatively exact quotient is dropped
(`Finsupp.nonempty_supportedHomology_union_equiv_left`) or an exact subcomplex is dropped, with
the induced differential on what is left (`Finsupp.nonempty_supportedHomology_union_equiv_right`),
and it turns an orthogonal union into a product (`Finsupp.nonempty_supportedHomology_equiv_prod`).
-/

namespace Finsupp

variable {α k : Type*} [CommRing k]

/-- The cycles supported in `s` modulo the boundaries of vectors supported in `t`. -/
abbrev supportedHomology (D : (α →₀ k) →ₗ[k] (α →₀ k)) (s t : Set α) : Type _ :=
  Grid.cyclesModBoundaries D (supported k k s) (supported k k t)

/-- The class of a cycle vanishes exactly when it is a boundary. -/
theorem supportedHomology_mk_eq_zero {D : (α →₀ k) →ₗ[k] (α →₀ k)} {s t : Set α}
    (z : ↥(LinearMap.ker D ⊓ supported k k s)) :
    (Submodule.Quotient.mk z : supportedHomology D s t) = 0 ↔
      ∃ w ∈ supported k k t, D w = z := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
  rfl

open Classical in
/-- The projection to the vectors supported in `s`. -/
noncomputable def supportedPart (s : Set α) : (α →₀ k) →ₗ[k] (α →₀ k) :=
  (supported k k s).subtype.comp (restrictDom k k s)

open Classical in
/-- The projection is the restriction. -/
theorem supportedPart_apply (s : Set α) (v : α →₀ k) :
    supportedPart s v = v.filter (· ∈ s) :=
  restrictDom_apply s v

/-- The projection lands in the supported vectors. -/
theorem supportedPart_mem (s : Set α) (v : α →₀ k) : supportedPart s v ∈ supported k k s := by
  classical
  exact (restrictDom k k s v).2

/-- The projection fixes the supported vectors. -/
theorem supportedPart_eq_self {s : Set α} {v : α →₀ k} (h : v ∈ supported k k s) :
    supportedPart s v = v := by
  classical
  rw [supportedPart_apply, filter_eq_self_iff]
  exact fun x hx => h (mem_support_iff.2 hx)

/-- The projection kills the vectors supported away from the set. -/
theorem supportedPart_eq_zero {s t : Set α} (hst : Disjoint s t) {v : α →₀ k}
    (h : v ∈ supported k k t) : supportedPart s v = 0 := by
  classical
  rw [supportedPart_apply, filter_eq_zero_iff]
  exact fun x hx => by_contra fun hne => Set.disjoint_left.1 hst hx (h (mem_support_iff.2 hne))

/-- A vector on a union minus its part on one of the sets is on the other. -/
theorem sub_supportedPart_mem {s t : Set α} {v : α →₀ k} (h : v ∈ supported k k (s ∪ t)) :
    v - supportedPart s v ∈ supported k k t := by
  classical
  intro x hx
  rw [Finset.mem_coe, mem_support_iff, Finsupp.sub_apply, supportedPart_apply] at hx
  by_cases hs : x ∈ s
  · rw [filter_apply_pos _ _ hs, sub_self] at hx
    exact absurd rfl hx
  · rw [filter_apply_neg _ _ hs, sub_zero] at hx
    exact (h (mem_support_iff.2 hx)).resolve_left hs

/-- A vector on two disjoint sets is zero. -/
theorem eq_zero_of_mem_supported_disjoint {s t : Set α} (hst : Disjoint s t) {v : α →₀ k}
    (hs : v ∈ supported k k s) (ht : v ∈ supported k k t) : v = 0 :=
  Submodule.disjoint_def.1 (disjoint_supported_supported hst) v hs ht

variable {D D' : (α →₀ k) →ₗ[k] (α →₀ k)} {B N : ℤ → Set α}

/-- **A relatively exact quotient does not change the homology.**  If `N` spans a subcomplex and
the quotient on `B` is exact, the homology of `B ∪ N` is that of `N`. -/
theorem nonempty_supportedHomology_union_equiv_left
    (hN : ∀ e, ∀ z ∈ supported k k (N e), D z ∈ supported k k (N (e - 1)))
    (hsq : ∀ z, D (D z) = 0)
    (hB : ∀ e, ∀ z ∈ supported k k (B e), D z ∈ supported k k (N (e - 1)) →
      ∃ w ∈ supported k k (B (e + 1)), D w - z ∈ supported k k (N e))
    (d : ℤ) :
    Nonempty (supportedHomology D (N d) (N (d + 1)) ≃ₗ[k]
      supportedHomology D (B d ∪ N d) (B (d + 1) ∪ N (d + 1))) := by
  have hmono : ∀ e, supported k k (N e) ≤ supported k k (B e ∪ N e) := fun e =>
    supported_mono Set.subset_union_right
  have hN' : ∀ e, ∀ z ∈ supported k k (N (e + 1)), D z ∈ supported k k (N e) := fun e z hz => by
    simpa using hN (e + 1) z hz
  let f : supportedHomology D (N d) (N (d + 1)) →ₗ[k]
      supportedHomology D (B d ∪ N d) (B (d + 1) ∪ N (d + 1)) := Submodule.mapQ _ _
    (Submodule.inclusion (inf_le_inf_left (LinearMap.ker D) (hmono d)))
    (by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map]
      exact ⟨w, hmono _ hw, hwz⟩)
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, supportedHomology_mk_eq_zero] at hq
    obtain ⟨w, hw, hwz⟩ := hq
    change D w = (z : α →₀ k) at hwz
    set b := supportedPart (B (d + 1)) w with hbdef
    have hb : b ∈ supported k k (B (d + 1)) := supportedPart_mem _ _
    have hn : w - b ∈ supported k k (N (d + 1)) := sub_supportedPart_mem hw
    obtain ⟨w', -, hw'⟩ := hB (d + 1) b hb (by
      have e : D b = (z : α →₀ k) - D (w - b) := by
        rw [map_sub, hwz]; abel
      rw [add_sub_cancel_right, e]
      exact Submodule.sub_mem _ z.2.2 (hN' d _ hn))
    rw [Submodule.mem_bot, supportedHomology_mk_eq_zero]
    refine ⟨(w - b) - (D w' - b), Submodule.sub_mem _ hn hw', ?_⟩
    rw [map_sub, map_sub, map_sub, hsq, hwz]
    abel
  · intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨hyD, hys⟩ := Submodule.mem_inf.1 hy
    rw [LinearMap.mem_ker] at hyD
    set b := supportedPart (B d) y with hbdef
    have hb : b ∈ supported k k (B d) := supportedPart_mem _ _
    have hn : y - b ∈ supported k k (N d) := sub_supportedPart_mem hys
    obtain ⟨w, hw, hw'⟩ := hB d b hb (by
      have e : D b = -D (y - b) := by rw [map_sub, hyD]; abel
      rw [e]
      exact Submodule.neg_mem _ (hN d _ hn))
    have hz : y - D w ∈ LinearMap.ker D ⊓ supported k k (N d) := by
      refine ⟨by simp [hsq, hyD], ?_⟩
      have e : y - D w = (y - b) - (D w - b) := by abel
      rw [e]
      exact Submodule.sub_mem _ hn hw'
    refine ⟨Submodule.Quotient.mk ⟨y - D w, hz⟩, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨-w, supported_mono Set.subset_union_left (Submodule.neg_mem _ hw), ?_⟩
    show D (-w) = (y - D w) - y
    rw [map_neg]
    abel

/-- **An exact subcomplex does not change the homology.**  If `N` spans an exact subcomplex and
`D'` is the differential that `D` induces on `B`, the homology of `B ∪ N` is that of `B`. -/
theorem nonempty_supportedHomology_union_equiv_right
    (hdisj : ∀ e, Disjoint (B e) (N e))
    (hN : ∀ e, ∀ z ∈ supported k k (N e), D z ∈ supported k k (N (e - 1)))
    (hB : ∀ e, ∀ z ∈ supported k k (B e), D' z ∈ supported k k (B (e - 1)) ∧
      D z - D' z ∈ supported k k (N (e - 1)))
    (hsq : ∀ z, D (D z) = 0)
    (hex : ∀ e, ∀ z ∈ supported k k (N e), D z = 0 →
      ∃ w ∈ supported k k (N (e + 1)), D w = z)
    (d : ℤ) :
    Nonempty (supportedHomology D (B d ∪ N d) (B (d + 1) ∪ N (d + 1)) ≃ₗ[k]
      supportedHomology D' (B d) (B (d + 1))) := by
  -- the part on `B` of a boundary
  have hpart : ∀ e, ∀ w ∈ supported k k (B e ∪ N e),
      supportedPart (B (e - 1)) (D w) = D' (supportedPart (B e) w) := by
    intro e w hw
    set b := supportedPart (B e) w with hbdef
    have hb : b ∈ supported k k (B e) := supportedPart_mem _ _
    have hn := hN e _ (sub_supportedPart_mem hw)
    obtain ⟨h1, h2⟩ := hB e b hb
    have e1 : D w = D' b + ((D b - D' b) + D (w - b)) := by
      rw [map_sub]; abel
    rw [e1, map_add, supportedPart_eq_self h1,
      supportedPart_eq_zero (hdisj _) (Submodule.add_mem _ h2 hn), add_zero]
  have hpart' : ∀ w ∈ supported k k (B (d + 1) ∪ N (d + 1)),
      supportedPart (B d) (D w) = D' (supportedPart (B (d + 1)) w) := fun w hw => by
    simpa using hpart (d + 1) w hw
  let g : ↥(LinearMap.ker D ⊓ supported k k (B d ∪ N d)) →ₗ[k]
      ↥(LinearMap.ker D' ⊓ supported k k (B d)) :=
    LinearMap.codRestrict _ ((supportedPart (B d)).comp (Submodule.subtype _)) fun z => by
      refine ⟨?_, supportedPart_mem _ _⟩
      have h := hpart d _ z.2.2
      rw [show D (z : α →₀ k) = 0 from LinearMap.mem_ker.1 z.2.1, map_zero] at h
      exact LinearMap.mem_ker.2 h.symm
  let f : supportedHomology D (B d ∪ N d) (B (d + 1) ∪ N (d + 1)) →ₗ[k]
      supportedHomology D' (B d) (B (d + 1)) := Submodule.mapQ _ _ g (by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map]
      refine ⟨supportedPart (B (d + 1)) w, supportedPart_mem _ _, ?_⟩
      change D' _ = supportedPart (B d) (z : α →₀ k)
      rw [← hpart' w hw]
      exact congrArg _ hwz)
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, supportedHomology_mk_eq_zero] at hq
    obtain ⟨c, hc, hcz⟩ := hq
    change D' c = supportedPart (B d) (z : α →₀ k) at hcz
    obtain ⟨-, h2⟩ := hB (d + 1) c hc
    rw [add_sub_cancel_right] at h2
    obtain ⟨n, hn, hnz⟩ := hex d ((z : α →₀ k) - D c) (by
      have e : (z : α →₀ k) - D c =
          ((z : α →₀ k) - supportedPart (B d) (z : α →₀ k)) - (D c - D' c) := by
        rw [hcz]; abel
      rw [e]
      exact Submodule.sub_mem _ (sub_supportedPart_mem z.2.2) h2)
      (by rw [map_sub, hsq, sub_zero]; exact z.2.1)
    rw [Submodule.mem_bot, supportedHomology_mk_eq_zero]
    refine ⟨c + n, Submodule.add_mem _ (supported_mono Set.subset_union_left hc)
      (supported_mono Set.subset_union_right hn), ?_⟩
    rw [map_add, hnz]
    abel
  · intro q
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨hbD, hbs⟩ := Submodule.mem_inf.1 hb
    rw [LinearMap.mem_ker] at hbD
    obtain ⟨-, h2⟩ := hB d b hbs
    rw [hbD, sub_zero] at h2
    obtain ⟨n, hn, hnb⟩ := hex (d - 1) (D b) h2 (hsq b)
    rw [sub_add_cancel] at hn
    refine ⟨Submodule.Quotient.mk ⟨b - n, by simp [hnb], Submodule.sub_mem _
        (supported_mono Set.subset_union_left hbs) (supported_mono Set.subset_union_right hn)⟩, ?_⟩
    rw [Submodule.mapQ_apply]
    refine congrArg _ (Subtype.ext ?_)
    show supportedPart (B d) (b - n) = b
    rw [map_sub, supportedPart_eq_self hbs, supportedPart_eq_zero (hdisj d) hn, sub_zero]

/-- **An orthogonal union gives a product.** -/
theorem nonempty_supportedHomology_equiv_prod (hdisj : ∀ e, Disjoint (B e) (N e))
    (hB : ∀ e, ∀ z ∈ supported k k (B e), D z ∈ supported k k (B (e - 1)))
    (hN : ∀ e, ∀ z ∈ supported k k (N e), D z ∈ supported k k (N (e - 1)))
    (d : ℤ) :
    Nonempty ((supportedHomology D (B d) (B (d + 1)) × supportedHomology D (N d) (N (d + 1)))
      ≃ₗ[k] supportedHomology D (B d ∪ N d) (B (d + 1) ∪ N (d + 1))) := by
  let iB : supportedHomology D (B d) (B (d + 1)) →ₗ[k]
      supportedHomology D (B d ∪ N d) (B (d + 1) ∪ N (d + 1)) := Submodule.mapQ _ _
    (Submodule.inclusion (inf_le_inf_left _ (supported_mono Set.subset_union_left))) (by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map]
      exact ⟨w, supported_mono Set.subset_union_left hw, hwz⟩)
  let iN : supportedHomology D (N d) (N (d + 1)) →ₗ[k]
      supportedHomology D (B d ∪ N d) (B (d + 1) ∪ N (d + 1)) := Submodule.mapQ _ _
    (Submodule.inclusion (inf_le_inf_left _ (supported_mono Set.subset_union_right))) (by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map]
      exact ⟨w, supported_mono Set.subset_union_right hw, hwz⟩)
  have hD : ∀ e, ∀ w ∈ supported k k (B e ∪ N e),
      D (supportedPart (B e) w) ∈ supported k k (B (e - 1)) ∧
        D w - D (supportedPart (B e) w) ∈ supported k k (N (e - 1)) := fun e w hw =>
    ⟨hB e _ (supportedPart_mem _ _), by
      rw [← map_sub]; exact hN e _ (sub_supportedPart_mem hw)⟩
  refine ⟨LinearEquiv.ofBijective (iB.coprod iN) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨p, q⟩ h
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_add, supportedHomology_mk_eq_zero] at h
    obtain ⟨w, hw, hwz⟩ := h
    change D w = (b : α →₀ k) + (c : α →₀ k) at hwz
    obtain ⟨h1, h2⟩ := hD (d + 1) w hw
    rw [add_sub_cancel_right] at h1 h2
    have e : D (supportedPart (B (d + 1)) w) = (b : α →₀ k) := sub_eq_zero.1
      (eq_zero_of_mem_supported_disjoint (hdisj d) (Submodule.sub_mem _ h1 b.2.2) (by
        have e' : D (supportedPart (B (d + 1)) w) - (b : α →₀ k) =
            (c : α →₀ k) - (D w - D (supportedPart (B (d + 1)) w)) := by rw [hwz]; abel
        rw [e']
        exact Submodule.sub_mem _ c.2.2 h2))
    rw [Submodule.mem_bot, Prod.mk_eq_zero, supportedHomology_mk_eq_zero,
      supportedHomology_mk_eq_zero]
    refine ⟨⟨_, supportedPart_mem _ _, e⟩, _, sub_supportedPart_mem hw, ?_⟩
    rw [map_sub, e, hwz, add_sub_cancel_left]
  · intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨hyD, hys⟩ := Submodule.mem_inf.1 hy
    rw [LinearMap.mem_ker] at hyD
    set b := supportedPart (B d) y with hbdef
    obtain ⟨h1, h2⟩ := hD d y hys
    have hb0 : D b = 0 := eq_zero_of_mem_supported_disjoint (hdisj (d - 1)) h1 (by
      rw [hyD, zero_sub] at h2
      simpa using Submodule.neg_mem _ h2)
    refine ⟨(Submodule.Quotient.mk ⟨b, hb0, supportedPart_mem _ _⟩,
      Submodule.Quotient.mk ⟨y - b, by simp [hyD, hb0], sub_supportedPart_mem hys⟩), ?_⟩
    rw [LinearMap.coprod_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_add]
    refine congrArg _ (Subtype.ext ?_)
    show b + (y - b) = y
    abel

end Finsupp
