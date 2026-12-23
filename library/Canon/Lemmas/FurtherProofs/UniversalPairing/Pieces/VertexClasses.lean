/-
Fibre classes of the groups of pieces of three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexLattice
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexSeifert

/-!
# Fibre classes of pieces

A torsion-free discrete group of isometries of hyperbolic 3-space has no fibre class, nor has a
group in which all squares commute.  The group of a bordered Seifert fibration over a large base has
exactly one, that of the fibre, and its stabiliser is the whole group.

## Main results

* `UniversalPairing.isEmpty_fibreClass_of_discrete`
* `UniversalPairing.isFibreClass_iff_of_bordered`
-/

open MulAction LowDimensionalTopology.SeifertBordered Hyperbolic

namespace UniversalPairing

/-- A group in which all squares commute has no fibre class. -/
theorem isEmpty_fibreClass_of_commute_sq {G : Type*} [Group G]
    (h : ∀ a b : G, Commute (a * a) (b * b)) : IsEmpty (FibreClass G) :=
  ⟨fun c => by
    obtain ⟨a, -, b, -, hab⟩ := c.2.isLarge.exists_not_commute
    exact hab (h a b)⟩

/-- **Torsion-free discrete groups in hyperbolic 3-space have no fibre class.** -/
theorem isEmpty_fibreClass_of_discrete {Γ : Subgroup (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hfree : ∀ γ ∈ Γ, ∀ p, γ p = p → γ = 1)
    (hfin : ∀ p r, {γ | γ ∈ Γ ∧ dist (γ p) p ≤ r}.Finite) :
    IsEmpty (FibreClass Γ) := by
  refine ⟨fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
  obtain ⟨a, ha, b, hb, hab⟩ := hc.isLarge.exists_not_commute
  obtain ⟨m, n, hm, hn, e⟩ := PowerClass.mem_stabilizer_mk.1 ha
  obtain ⟨k, l, hk, hl, e'⟩ := PowerClass.mem_stabilizer_mk.1 hb
  have hh : (h : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) ≠ 1 := fun h1 => hc.ne_one (by
    rw [show h = 1 from Subtype.ext h1])
  refine hab (Subtype.ext ?_)
  exact commute_sq_of_conj_zpow hfree hfin h.2 hh a.2 b.2 hm hn hk hl
    (by simpa using congrArg Subtype.val e) (by simpa using congrArg Subtype.val e')

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The whole group fixes the class of the fibre. -/
theorem stabilizer_mk_fibre :
    stabilizer (BorderedGroup ε g n α β) (PowerClass.mk (fibre : BorderedGroup ε g n α β)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => PowerClass.mem_stabilizer_mk.2 ⟨1, (sign x : ℤ), one_ne_zero,
    Units.ne_zero _, ?_⟩
  rw [zpow_one, conj_fibre_bordered]

/-- A fibre class of a bordered Seifert group is that of the fibre. -/
theorem IsFibreClass.eq_mk_of_bordered (hn : 0 < n) {c : PowerClass (BorderedGroup ε g n α β)}
    (hc : IsFibreClass c) : c = .mk fibre := by
  obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
  by_contra hne
  obtain ⟨a, ha, b, hb, c, hc', d, hd, hnot⟩ := hc.isLarge
  refine hnot ?_
  simp only [pow_two]
  refine commute_commutator_of_conj_zpow_bordered hn (h := h) (fun m k hm e => ?_)
    (S := stabilizer (BorderedGroup ε g n α β) (PowerClass.mk h)) (fun x hx => ?_) ha hb hc' hd
  · rcases eq_or_ne k 0 with rfl | hk
    · exact hc.ne_one (PowerClass.mk_eq_mk_one.2 ⟨m, hm, by rw [e, zpow_zero]⟩)
    · exact hne (PowerClass.mk_eq_mk.2 ⟨m, k, hm, hk, e⟩)
  · obtain ⟨m, k, hm, -, e⟩ := PowerClass.mem_stabilizer_mk.1 hx
    exact ⟨m, k, hm, e⟩

/-- **The fibre class of a bordered Seifert group** over a large base is that of the fibre. -/
theorem isFibreClass_iff_of_bordered (hL : LowDimensionalTopology.SeifertBordered.IsLarge ε g n α)
    {c : PowerClass (BorderedGroup ε g n α β)} : IsFibreClass c ↔ c = .mk fibre := by
  refine ⟨fun hc => hc.eq_mk_of_bordered hL.bordered, ?_⟩
  rintro rfl
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨m, hm, e⟩ := PowerClass.mk_eq_mk_one.1 h
    exact hm (hL.fibre_zpow_eq_one e)
  · obtain ⟨a, b, c, d, h⟩ := exists_not_commute_commutator_bordered (β := β) hL
    rw [stabilizer_mk_fibre]
    exact ⟨a, trivial, b, trivial, c, trivial, d, trivial, by simpa only [pow_two] using h⟩

end UniversalPairing
