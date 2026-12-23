/-
The action of a group on an order, near a fixed point.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.FiniteMinimalSets

/-!
# Germs at a fixed point

Let a group act on the order of a simply connected one-manifold, and let `K` be an invariant set.
The elements that fix a point, up to those that fix the points of `K` nearby, form a group.  It has
no elements of order two, because the order is kept.

## Main results

* `exists_germ_hom`: the group.
* `exists_ne_of_attracting`: an element that attracts is not trivial in this group.
-/

open Set FurtherProofs.GraphManifold

namespace FurtherProofs.TautFoliation

universe u

/-- The elements of a group that fix a point `b` of an order, up to those that fix the points of `K`
close to `b`, form a group without elements of order two. -/
theorem exists_germ_hom {L : Type*} {Γ : Type u} [PartialOrder L] [IsLeafOrder L] [Group Γ]
    (ρ : Γ →* (L ≃o L)) {K : Set L} (hK : ∀ g, ∀ k ∈ K, ρ g k ∈ K) {b u v : L} (hu : u < b)
    (hv : b < v) : ∃ (H : Subgroup Γ) (G : Type u) (_ : Group G) (f : H →* G),
      (∀ g, g ∈ H ↔ ρ g b = b) ∧ (∀ g : G, g * g = 1 → g = 1) ∧
        ∀ g : H, f g = 1 ↔ ∃ u v, u < b ∧ b < v ∧ ∀ t ∈ K, u < t → t < v → ρ g t = t := by
  let H := (MulAction.stabilizer (L ≃o L) b).comap ρ
  let N : Subgroup H :=
    { carrier := {g | ∃ u v, u < b ∧ b < v ∧ ∀ t ∈ K, u < t → t < v → ρ g t = t}
      one_mem' := ⟨u, v, hu, hv, by simp⟩
      mul_mem' := by
        rintro g h ⟨u, v, hu, hv, hg⟩ ⟨u', v', hu', hv', hh⟩
        obtain ⟨p, hp, hup, hup'⟩ := IsLeafOrder.exists_ge_ge hu hu'
        obtain ⟨r, hr, hrv, hrv'⟩ := IsLeafOrder.exists_le_le hv hv'
        refine ⟨p, r, hp, hr, fun t ht h1 h2 => ?_⟩
        rw [Subgroup.coe_mul, map_mul, RelIso.mul_apply, hh t ht (hup'.trans_lt h1)
          (h2.trans_le hrv'), hg t ht (hup.trans_lt h1) (h2.trans_le hrv)]
      inv_mem' := by
        rintro g ⟨u, v, hu, hv, hg⟩
        refine ⟨u, v, hu, hv, fun t ht h1 h2 => ?_⟩
        rw [Subgroup.coe_inv, map_inv]
        exact (ρ g).symm_apply_eq.2 (hg t ht h1 h2).symm }
  have hb (g : H) {t : L} : (ρ g).symm t < b ↔ t < b := by
    rw [(ρ g).symm_apply_lt, show ρ g b = b from g.2]
  have hb' (g : H) {t : L} : b < (ρ g).symm t ↔ b < t := by
    rw [(ρ g).lt_symm_apply, show ρ g b = b from g.2]
  have hN : N.Normal := ⟨fun n ⟨u, v, hu, hv, hn⟩ g => by
    refine ⟨ρ g u, ρ g v, (hb g).1 (by simpa), (hb' g).1 (by simpa), fun t ht h1 h2 => ?_⟩
    have h3 := hK (g⁻¹ : H) t ht
    rw [Subgroup.coe_inv, map_inv] at h3
    have h4 := hn _ h3 ((ρ g).lt_symm_apply.2 h1) ((ρ g).symm_apply_lt.2 h2)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
      RelIso.mul_apply, RelIso.mul_apply, h4]
    exact (ρ g).apply_symm_apply t⟩
  refine ⟨H, H ⧸ N, inferInstance, QuotientGroup.mk' N, fun g => Iff.rfl, fun g => ?_,
    fun g => QuotientGroup.eq_one_iff g⟩
  induction g using QuotientGroup.induction_on with | H g =>
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
  rintro ⟨u, v, hu, hv, hg⟩
  obtain ⟨p, hp, hup, hup'⟩ := IsLeafOrder.exists_ge_ge hu ((hb g).2 hu)
  obtain ⟨r, hr, hrv, hrv'⟩ := IsLeafOrder.exists_le_le hv ((hb' g).2 hv)
  refine ⟨p, r, hp, hr, fun t ht h1 h2 => ?_⟩
  have h3 := hg t ht (hup.trans_lt h1) (h2.trans_le hrv)
  rw [Subgroup.coe_mul, map_mul, RelIso.mul_apply] at h3
  have h4 : ρ g t ∈ Icc u v :=
    ⟨(ρ g).symm_apply_le.1 (hup'.trans h1.le), (ρ g).le_symm_apply.1 (h2.le.trans hrv')⟩
  obtain h5 | h5 := LeafOrder.cmp_of_mem_Icc ⟨hup.trans h1.le, h2.le.trans hrv⟩ h4
  · exact le_antisymm (((ρ g).monotone h5).trans_eq h3) h5
  · exact le_antisymm h5 (h3.symm.trans_le ((ρ g).monotone h5))

/-- Close to an attracting fixed point some points of `K` are moved. -/
theorem exists_ne_of_attracting {L Γ : Type*} [PartialOrder L] [IsLeafOrder L] [Group Γ]
    {ρ : Γ →* (L ≃o L)} {K : Set L} (hK : ∀ g, ∀ k ∈ K, ρ g k ∈ K) {g : Γ} {b k u v : L}
    (hk : k ∈ K) (hb : ρ g b = b) (hg : k < b ∧ (∀ t, k ≤ t → t < b → t < ρ g t) ∨
      b < k ∧ ∀ t, b < t → t ≤ k → ρ g t < t) (hu : u < b) (hv : b < v) :
    ∃ t ∈ K, u < t ∧ t < v ∧ ρ g t ≠ t := by
  obtain ⟨hkb, h⟩ | ⟨hbk, h⟩ := hg
  · obtain ⟨p, hp, hup, hkp⟩ := IsLeafOrder.exists_ge_ge hu hkb
    obtain ⟨n, h1, h2⟩ := exists_lt_pow hb hkb h hp
    refine ⟨(ρ g ^ n) k, map_pow ρ g n ▸ hK _ k hk, hup.trans_lt h1, h2.trans hv,
      (h _ (hkp.trans h1.le) h2).ne'⟩
  · obtain ⟨p, hp, hpv, hpk⟩ := IsLeafOrder.exists_le_le hv hbk
    obtain ⟨n, h1, h2⟩ := exists_lt_pow (L := Lᵒᵈ) (f := dualAction ρ g) hb hbk
      (fun s h1 h2 => h s h2 h1) hp
    rw [← map_pow] at h1 h2
    exact ⟨ρ (g ^ n) k, hK _ k hk, lt_trans (α := L) hu h2, lt_of_lt_of_le (α := L) h1 hpv,
      (h _ h2 (le_trans (α := L) (le_of_lt (α := L) h1) hpk)).ne⟩

end FurtherProofs.TautFoliation
