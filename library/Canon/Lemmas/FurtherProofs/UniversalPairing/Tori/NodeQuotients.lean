/-
Quotients of the stabiliser of a node that see the edges modulo powers.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.PowerGluing

/-!
# Quotients of the stabiliser of a node

Let the stabiliser of a node of a graph be the image of a group `H`, which acts on a set that
corresponds to the edges at the node.  Finite quotients of `H` whose kernels meet the stabilisers of
these elements in powers give such quotients of the stabiliser of the node.  They pass from `H` to
its retracts.

## Main results

* `UniversalPairing.eventually_isPowerSubgroup`
* `UniversalPairing.hasPairPowerQuotients_of_retract`
-/

open Function MulAction

namespace UniversalPairing

variable {G α H P : Type*} [Group G] [MulAction G α] [Group H] [MulAction H P]

/-- **Quotients of the stabiliser of a node** from quotients of a group `H` that acts on the edges
at the node. -/
theorem eventually_isPowerSubgroup {T : SimpleGraph α} {a : α} {ψ : H →* G} (hψ : Injective ψ)
    (hr : ψ.range = stabilizer G a) {f : P → α} (hf : Injective f)
    (hsurj : ∀ b, T.Adj a b → ∃ w, f w = b) (hsmul : ∀ h w, f (h • w) = ψ h • f w)
    (hP : Group.HasPairPowerQuotients fun w : P => stabilizer H w) :
    ∀ᶠ n in Nat.primePairs, ∃ K : Subgroup G, IsPowerSubgroup T ⊤ n a K := by
  refine (hP ∅ ∅ (by simp) (by simp)).mono ?_
  rintro n ⟨K, hK, hK', hKn, -, -⟩
  have hst : ∀ h w, ψ h ∈ stabilizer G (f w) ↔ h ∈ stabilizer H w := fun h w => by
    rw [mem_stabilizer_iff, ← hsmul, hf.eq_iff, mem_stabilizer_iff]
  refine ⟨K.map ψ, ?_, ?_, ?_, fun b hb x hx => ?_⟩
  · rw [← hr]
    exact Subgroup.map_le_range _ _
  · rw [← hr, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ hψ,
      Subgroup.relIndex_top_right]
    exact hK'.index_ne_zero
  · rw [← hr]
    rintro _ ⟨h, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨h * x * h⁻¹, hK.conj_mem x hx h, by simp⟩
  · obtain ⟨w, rfl⟩ := hsurj b hb
    obtain ⟨hxa, hxw⟩ := hx
    rw [← hr] at hxa
    obtain ⟨x, rfl⟩ := hxa
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨z, hz, rfl⟩ := (hKn w y ((hst y w).1 (hyx ▸ hxw))).1 hy
      exact ⟨ψ z, ⟨hr ▸ ⟨z, rfl⟩, (hst z w).2 hz⟩, trivial, by rw [← map_pow, hyx]⟩
    · rintro ⟨_, ⟨hya, hyw⟩, -, hyx⟩
      rw [← hr] at hya
      obtain ⟨y, rfl⟩ := hya
      rw [← map_pow] at hyx
      obtain rfl := hψ hyx
      exact ⟨_, (hKn w _ ((hst _ w).1 hxw)).2 ⟨y, (hst y w).1 hyw, rfl⟩, rfl⟩

/-- Retracts have the quotients of a group, if the retraction respects the elements on which the
groups act. -/
theorem hasPairPowerQuotients_of_retract {H' P' : Type*} [Group H'] [MulAction H' P']
    (hP : Group.HasPairPowerQuotients fun w : P' => stabilizer H' w) {i : H →* H'} {r : H' →* H}
    (hri : ∀ h, r (i h) = h) {f : P → P'}
    (hi : ∀ w, ∀ h ∈ stabilizer H w, i h ∈ stabilizer H' (f w))
    (hr : ∀ w, ∀ h ∈ stabilizer H' (f w), r h ∈ stabilizer H w) :
    Group.HasPairPowerQuotients fun w : P => stabilizer H w := by
  classical
  intro S T hS hT
  refine (hP (S.image i) (T.image fun q => (f q.1, i q.2)) (fun h => ?_) ?_).mono ?_
  · obtain ⟨s, hs, hs1⟩ := Finset.mem_image.1 h
    rw [← hri s, hs1, map_one] at hs
    exact hS hs
  · rintro q hq h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact hT t ht (hri t.2 ▸ hr _ _ h)
  · rintro n ⟨K, hK, hK', hKn, hKS, hKT⟩
    refine ⟨K.comap i, inferInstance, ⟨?_⟩, fun w x hx => ?_, fun s hs h =>
      hKS _ (Finset.mem_image_of_mem _ hs) h, fun q hq h =>
        hKT _ (Finset.mem_image_of_mem _ hq) ?_⟩
    · rw [Subgroup.index_comap]
      exact Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero
    · refine (hKn (f w) (i x) (hi w x hx)).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy, hyx⟩
        exact ⟨r y, hr w y hy, by rw [← map_pow, hyx, hri]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨i y, hi w y hy, (map_pow _ _ _).symm⟩
    · have h' := Subgroup.mem_map_of_mem i h
      rw [Subgroup.map_sup] at h'
      refine (sup_le_sup (Subgroup.map_comap_le _ _) ?_ : _ ≤ K ⊔ stabilizer H' (f q.1)) h'
      rintro _ ⟨x, hx, rfl⟩
      exact hi _ x hx

end UniversalPairing
