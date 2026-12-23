/-
Homotopy colimits over finite sets of levels.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.RelativeHocolim
import Canon.Lemmas.FurtherProofs.BlobGluing.SetChains
import Mathlib.Order.Filter.Finite

/-!
# Homotopy colimits over finite sets of levels

Let a complex consist of chains on finite sets `B` with coefficients in combinations of fields, and
let a diagram on the nonempty finite sets of levels consist of the subcomplexes of chains that split
along these levels.  If relative cycles can be moved to the sets `B` of a family for which almost
all levels, with respect to a filter, can be added to each splitting, then the map from the homotopy
colimit is a quasi-isomorphism.

## Main results

* `FurtherProofs.BlobGluing.quasiIso_hocolimDesc_of_levels`
-/

open CategoryTheory Limits ChainFactorization Filter FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

open ListChains

variable {T : Type} [Nonempty T] [DecidableEq T] {K : Type w} [Field K] {γ F : Type*}
  [LinearOrder γ] {D : {x : Finset T // x.Nonempty}ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
  (c : Cocone D)

/-- **Levels.** -/
theorem quasiIso_hocolimDesc_of_levels (hinj : ∀ x q, Function.Injective ((c.ι.app x).f q))
    {φ : ∀ q, c.pt.X q →ₗ[K] (Finset γ →₀ (F →₀ K))} (hφ : ∀ q, Function.Injective (φ q))
    (hd : ∀ q z, φ q (c.pt.d (q + 1) q z) = setDiff K _ (φ (q + 1) z))
    (hpart : ∀ q z B, Finsupp.single B (φ q z B) ∈ LinearMap.range (φ q))
    (split : Finset T → Finset γ → F → Prop) (hsplit : ∀ q z B f, φ q z B f ≠ 0 → split ∅ B f)
    (hleg : ∀ x q z, z ∈ legRange c q x ↔ ∀ B f, φ q z B f ≠ 0 → split x.ofDual.1 B f)
    (Q : Set (Finset γ)) (hQ : ∀ B ∈ Q, ∀ b ∈ B, B.erase b ∈ Q)
    (hgen : ∀ B ∈ Q, ∃ l : Filter T, l.NeBot ∧ ∀ (x : Finset T) f, split x B f →
      ∀ᶠ t in l, split (insert t x) B f)
    (hC : ∀ q (b : c.pt.X q), (∀ B ∉ Q, φ (q - 1) (c.pt.d q (q - 1) b) B = 0) →
      ∃ w, ∀ B ∉ Q, φ q (b - c.pt.d (q + 1) q w) B = 0)
    (hF : ∀ x q, ∀ b ∈ legRange c q x, (∀ B ∉ Q, φ (q - 1) (c.pt.d q (q - 1) b) B = 0) →
      ∃ w ∈ legRange c (q + 1) x, ∀ B ∉ Q, φ q (b - c.pt.d (q + 1) q w) B = 0) :
    QuasiIso (hocolimDesc c) := by
  classical
  let G : ∀ q, Submodule K (c.pt.X q) := fun q =>
    ⨅ B, ⨅ _ : B ∉ Q, LinearMap.ker (Finsupp.lapply B ∘ₗ φ q)
  have hG : ∀ q z, z ∈ G q ↔ ∀ B ∉ Q, φ q z B = 0 := fun q z => by
    simp [G, Submodule.mem_iInf]
  refine quasiIso_hocolimDesc_of_parts c hinj G (fun q b hb => (hG _ _).2 fun B hB => ?_)
    (fun q b hb => (hC q b ((hG _ _).1 hb)).imp fun w hw => (hG _ _).2 hw)
    (fun x q b hb hdb => (hF x q b hb ((hG _ _).1 hdb)).imp fun w hw => ⟨hw.1, (hG _ _).2 hw.2⟩)
    fun q n z hz hzG hdz => ?_
  · rw [hd]
    by_contra h
    obtain ⟨B', b', hb', hB', rfl⟩ := exists_erase_of_setDiff_ne_zero h
    exact hB (hQ B' (by_contra fun h' => hB' ((hG _ _).1 hb B' h')) b' hb')
  -- the part of a chain on the set `B`
  let ψ := LinearEquiv.ofInjective (φ q) (hφ q)
  let π : Finset γ → c.pt.X q →ₗ[K] c.pt.X q := fun B =>
    ψ.symm.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.range (φ q))
      (Finsupp.lsingle B ∘ₗ Finsupp.lapply B ∘ₗ φ q) fun z => hpart q z B
  have hπ : ∀ B z, φ q (π B z) = Finsupp.single B (φ q z B) := fun B z =>
    congrArg Subtype.val (ψ.apply_symm_apply ⟨Finsupp.single B (φ q z B), hpart q z B⟩)
  have hπ0 : ∀ {B z}, φ q z B = 0 → π B z = 0 := fun {B z} h => hφ q (by
    rw [hπ, h, Finsupp.single_zero, map_zero])
  -- levels that can be added to all terms
  have hlevel : ∀ B, ∃ t : T, B ∈ Q → ∀ l ∈ z.support, ∀ f ∈ (φ q (z l) B).support,
      split {t} B f ∧ ∀ a ∈ l.head?, split a.ofDual.1 B f → split (insert t a.ofDual.1) B f := by
    intro B
    by_cases hB : B ∈ Q
    · obtain ⟨F, _, hF⟩ := hgen B hB
      refine (((eventually_all_finset z.support).2 fun l _ =>
        (eventually_all_finset (φ q (z l) B).support).2 fun f hf => (hF ∅ f (hsplit q (z l) B f
          (Finsupp.mem_support_iff.1 hf))).and ?_).mono fun t ht _ => ht).exists
      rcases l with _ | ⟨a, l⟩
      · simp
      · by_cases ha : split a.ofDual.1 B f
        · simpa [ha] using hF _ f ha
        · simp [ha]
    · exact ⟨Classical.arbitrary T, fun h => absurd h hB⟩
  choose t ht using hlevel
  let s : Finset γ → {x : Finset T // x.Nonempty}ᵒᵈ := fun B => OrderDual.toDual ⟨{t B}, by simp⟩
  let g : Finset γ → {x : Finset T // x.Nonempty}ᵒᵈ → {x : Finset T // x.Nonempty}ᵒᵈ := fun B x =>
    OrderDual.toDual ⟨insert (t B) x.ofDual.1, by simp⟩
  have key : ∀ B l x, (φ q (z l) B ≠ 0 → B ∈ Q → l ∈ z.support → ∀ f ∈ (φ q (z l) B).support,
      split x.ofDual.1 B f) → π B (z l) ∈ legRange c q x ⊓ G q := fun B l x h => by
    by_cases h0 : φ q (z l) B = 0
    · rw [hπ0 h0]
      exact zero_mem _
    have hB : B ∈ Q := by_contra fun h' => h0 ((hG _ _).1 (hzG l) B h')
    have hl : l ∈ z.support := Finsupp.mem_support_iff.2 fun h' => h0 (by simp [h'])
    refine ⟨(hleg x q _).2 fun B' f hf => ?_, (hG _ _).2 fun B' hB' => ?_⟩
    · rw [hπ] at hf
      rcases eq_or_ne B B' with rfl | hne
      · rw [Finsupp.single_eq_same] at hf
        exact h h0 hB hl f (Finsupp.mem_support_iff.2 hf)
      · rw [Finsupp.single_eq_of_ne hne.symm] at hf
        exact absurd rfl hf
    · rw [hπ, Finsupp.single_eq_of_ne (by rintro rfl; exact hB' hB)]
  refine exists_listDiff_eq_of_parts _ π s g
    (fun B x y h => Finset.insert_subset_insert (t B) h) (fun B x => Finset.subset_insert _ _)
    (fun B x => Finset.singleton_subset_iff.2 (Finset.mem_insert_self (t B) _)) hz hdz
    (fun l => ⟨(φ q (z l)).support, fun B hB => hπ0 (by simpa using hB), ?_⟩)
    (fun B l => key B l _ fun _ hB hl f hf => (ht B hB l hl f hf).1)
    fun B l a ha => key B l _ fun _ hB hl f hf => (ht B hB l hl f hf).2 a ha ?_
  · refine hφ q ?_
    rw [map_sum]
    simp only [hπ]
    exact (φ q (z l)).sum_single
  · have h := (mem_admissible _).1 hz l
    unfold allowed at h
    split_ifs at h
    · match l, ha, h with
      | _ :: _, rfl, h => exact (hleg _ q _).1 h.1 B f (Finsupp.mem_support_iff.1 hf)
    · rw [(Submodule.mem_bot K).1 h, map_zero] at hf
      simp at hf

end FurtherProofs.BlobGluing

end
