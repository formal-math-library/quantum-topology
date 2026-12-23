import Canon.Lemmas.Jacobi.Wheeling.Contract
import Canon.Lemmas.Jacobi.Wheeling.ContractLink
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel

/-!
# The contraction of two colours and the link relators at these colours

The contraction of two plain colours `s` and `t` joins every leg of colour `s` to a leg of
colour `t` by an edge. A leg `ℓ` of a diagram attached next to the end of such an edge at `s`,
or next to its end at `t`, gives the same diagram up to the side on which `ℓ` is attached, that
is, up to sign; more precisely, after the contraction the diagrams in which `ℓ` is merged into
the legs of colour `s` and into the legs of colour `t` are the diagrams in which `ℓ` is merged
into the glued legs, and these add up to zero by two Kirchhoff laws.

## Main statements

* `Jacobi.TangleSpace.contract_linkRelator_add`: the contractions of the link relators of a leg
  at the two colours are opposite.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

/-- An injective family of `n` members of a list of length `n` without repetitions reaches every
member of the list. -/
theorem _root_.List.exists_apply_eq_of_injective_of_length_eq {α : Type*} {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) {L : List α} (hL : L.Nodup) (hlen : L.length = n)
    (hmem : ∀ i, f i ∈ L) {a : α} (ha : a ∈ L) : ∃ i, f i = a := by
  classical
  have hsub : Finset.univ.image f ⊆ L.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hmem i)
  have hcard : L.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
      List.toFinset_card_of_nodup hL, hlen]
  have ha' : a ∈ L.toFinset := List.mem_toFinset.mpr ha
  rw [← Finset.eq_of_subset_of_card_le hsub hcard] at ha'
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha'
  exact ⟨i, hi⟩

variable {k : Type*} [Field k] [CharZero k] {S : Type} (κ : S → SiteKind) (s t : S)
  (hs : κ s = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)

/-- **The contraction is antisymmetric on the link relators of its two colours.** For a leg `ℓ`
of a diagram `G`, the contraction of the colours `s` and `t` carries the link relator of `ℓ` at
`s` and the link relator of `ℓ` at `t` to opposite elements: their sum is the sum, over the ways
of joining the legs of colour `s` to the legs of colour `t`, of the diagrams with `ℓ` merged
into a joined leg, which vanishes. -/
theorem contract_linkRelator_add (hst : s ≠ t) (G : TangleDiagram S) (ℓ : G.L) :
    contract (k := k) κ s t hs ht (linkRelator κ s G ℓ)
      + contract κ s t hs ht (linkRelator κ t G ℓ) = 0 := by
  classical
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  -- the numbers of legs after a merging of `ℓ` do not depend on the leg it is merged into
  set N : S → ℕ := fun c => ((G.legs c).filterMap fun l =>
    if h : l ≠ ℓ then some (⟨l, h⟩ : {l : G.L // l ≠ ℓ}) else none).length
  have hnum : ∀ (v : {v : G.L // v ≠ ℓ}) (c : S), (G.fuse v.1 ℓ v.2).numLegs c = N c :=
    fun _ _ => rfl
  have hterm : ∀ v : {v : G.L // v ≠ ℓ},
      contract κ s t hs ht (if v.1 ∈ G.legs s then of k κ (G.fuse v.1 ℓ v.2) else 0)
        + contract κ s t hs ht (if v.1 ∈ G.legs t then of k κ (G.fuse v.1 ℓ v.2) else 0)
      = if N s = N t then ((N s).factorial : k)⁻¹ •
          (if v.1 ∈ G.legs s ∨ v.1 ∈ G.legs t then
            strutSum k κ s t (N s) (G.fuse v.1 ℓ v.2) else 0)
        else 0 := by
    intro v
    have hof : contract κ s t hs ht (of k κ (G.fuse v.1 ℓ v.2))
        = if N s = N t then ((N s).factorial : k)⁻¹ •
            strutSum k κ s t (N s) (G.fuse v.1 ℓ v.2) else 0 := by
      rw [contract_of, hnum, hnum]
    by_cases h1 : v.1 ∈ G.legs s
    · have h2 : v.1 ∉ G.legs t := fun h2 => G.legs_disjoint s t hst h1 h2
      rw [if_pos h1, if_neg h2, map_zero, add_zero, if_pos (Or.inl h1), hof]
    · by_cases h2 : v.1 ∈ G.legs t
      · rw [if_neg h1, if_pos h2, map_zero, zero_add, if_pos (Or.inr h2), hof]
      · rw [if_neg h1, if_neg h2, map_zero, add_zero, if_neg (not_or.mpr ⟨h1, h2⟩), smul_zero,
          ite_self]
  unfold linkRelator
  rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => hterm v]
  by_cases hn : N s = N t
  · rw [Finset.sum_congr rfl fun v _ => if_pos hn, ← Finset.smul_sum]
    refine (congrArg (((N s).factorial : k)⁻¹ • ·) ?_).trans (smul_zero _)
    -- the sum over the legs at `s` and `t` is the sum over the legs to which a strut is glued
    have hiff : ∀ v : {v : G.L // v ≠ ℓ}, (v.1 ∈ G.legs s ∨ v.1 ∈ G.legs t) ↔
        ∃ l : (openStruts (N s)).L,
          v.1 ∈ G.legs (Sum.elim (fun _ : Fin (N s) => s) (fun _ : Fin (N s) => t) l) := by
      intro v
      constructor
      · rintro (h | h)
        · have h1 : v ∈ (G.fuse v.1 ℓ v.2).legs s := (mem_fuse_legs G v.2 s v).mpr h
          exact ⟨Sum.inl ⟨0, List.length_pos_of_mem h1⟩, h⟩
        · have h1 : v ∈ (G.fuse v.1 ℓ v.2).legs t := (mem_fuse_legs G v.2 t v).mpr h
          exact ⟨Sum.inr ⟨0, hn ▸ List.length_pos_of_mem h1⟩, h⟩
      · rintro ⟨l | l, h⟩
        · exact Or.inl h
        · exact Or.inr h
    refine Eq.trans (Finset.sum_congr rfl fun v _ => if_congr (hiff v)
      (glueSum_fuse_eq (openStruts (N s)) G k κ _ v.1 ℓ v.2) rfl)
      (sum_sum_of_glueInto_fuse_eq_zero (openStruts (N s)) κ G ℓ _ ?_)
    -- every way of joining uses all legs at `s` and `t` other than `ℓ`
    rintro φ hφ v ⟨l | l, hv⟩
    · obtain ⟨i, hi⟩ := List.exists_apply_eq_of_injective_of_length_eq
        (f := fun i : Fin (N s) => φ (Sum.inl i))
        (fun a b hab => Sum.inl_injective (φ.injective hab))
        ((G.fuse v.1 ℓ v.2).legs_nodup s) rfl
        (fun i => (mem_fuse_legs G v.2 s _).mpr (hφ (Sum.inl i)))
        ((mem_fuse_legs G v.2 s v).mpr hv)
      exact ⟨Sum.inl i, congrArg Subtype.val hi⟩
    · obtain ⟨i, hi⟩ := List.exists_apply_eq_of_injective_of_length_eq
        (f := fun i : Fin (N s) => φ (Sum.inr i))
        (fun a b hab => Sum.inr_injective (φ.injective hab))
        ((G.fuse v.1 ℓ v.2).legs_nodup t) hn.symm
        (fun i => (mem_fuse_legs G v.2 t _).mpr (hφ (Sum.inr i)))
        ((mem_fuse_legs G v.2 t v).mpr hv)
      exact ⟨Sum.inr i, congrArg Subtype.val hi⟩
  · exact Finset.sum_eq_zero fun v _ => if_neg hn

end TangleSpace

end Jacobi

end
