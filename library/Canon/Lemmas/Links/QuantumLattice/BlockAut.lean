/-
Automorphisms of a quasi-local algebra made of unitaries on disjoint volumes.
-/
import Canon.Lemmas.Links.QuantumLattice.Uniqueness
import Canon.Lemmas.Quantum.Lattice.DressedEmbedding
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut

/-!
# Unitaries on disjoint volumes

Let `B k` be countably many disjoint finite volumes, with a unitary operator `w k` on each. Their
product is not an element of the quasi-local algebra, if there are infinitely many volumes, but
conjugation by it is an automorphism of the quasi-local algebra.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_blockAut`
-/

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- **Unitaries on disjoint volumes define an automorphism.** It is supported in the union of the
volumes, and on each of them it is conjugation by the unitary of the volume. -/
theorem exists_blockAut (hι : IsQuasiLocalAlgebra d ι) {K : Type*} [Countable K] {B : K → Finset V}
    (hB : Pairwise fun j k => Disjoint (B j) (B k)) (w : ∀ k, unitary (VolumeOp d (B k))) :
    ∃ α ∈ hι.supportedAut (⋃ k, B k),
      ∀ k a, α (ι (B k) a) = ι (B k) (w k * a * star (w k : VolumeOp d (B k))) := by
  classical
  obtain ⟨_⟩ := nonempty_encodable K
  -- number the volumes from one on, and give the other sites the number zero
  let idx : V → ℕ := fun s => if h : ∃ k, s ∈ B k then Encodable.encode h.choose + 1 else 0
  have hidx : ∀ k, ∀ s ∈ B k, idx s = Encodable.encode k + 1 := fun k s hs => by
    have h : ∃ k, s ∈ B k := ⟨k, hs⟩
    rw [show idx s = Encodable.encode h.choose + 1 from dif_pos h]
    by_contra hne
    exact Finset.disjoint_left.1 (hB fun he => hne (congrArg (Encodable.encode · + 1) he))
      h.choose_spec hs
  let C : ℕ → Finset V
    | 0 => ∅
    | n + 1 => (Encodable.decode₂ K n).elim ∅ B
  let u : ℕ → unitary A
    | 0 => 1
    | n + 1 => (Encodable.decode₂ K n).elim 1 fun k =>
      ⟨ι (B k) (w k), Unitary.map_mem (ι (B k)) (w k).2⟩
  have hC : ∀ n, ∀ s ∈ C n, idx s = n := by
    rintro (_ | n) s hs
    · exact absurd hs (Finset.notMem_empty s)
    · obtain hn | ⟨k, hn⟩ := (Encodable.decode₂ K n).eq_none_or_eq_some
      · simp [C, hn] at hs
      · simp only [C, hn, Option.elim_some] at hs
        rw [hidx k s hs, Encodable.mem_decode₂.1 hn]
  have hu : ∀ n, (u n : A) ∈ localRange ι (C n) := by
    rintro (_ | n)
    · exact one_mem _
    · obtain hn | ⟨k, hn⟩ := (Encodable.decode₂ K n).eq_none_or_eq_some
      · simp only [C, u, hn, Option.elim_none]
        exact one_mem _
      · simp only [C, u, hn, Option.elim_some]
        exact apply_mem_localRange _ _
  have hCB : ∀ n, (C n : Set V) ⊆ ⋃ k, B k := by
    rintro (_ | n)
    · simp [C]
    · obtain hn | ⟨k, hn⟩ := (Encodable.decode₂ K n).eq_none_or_eq_some
      · simp [C, hn]
      · simp only [C, hn, Option.elim_some]
        exact Set.subset_iUnion (fun k => (B k : Set V)) k
  obtain ⟨α, hα, -⟩ := hι.existsUnique_starAlgEquiv (isQuasiLocalAlgebra_dressEmbed hι hC hu)
  set Γ : Set V := ⋃ k, (B k : Set V)
  have hW : ∀ n, ((Finset.range n).biUnion C : Set V) ⊆ Γ := fun n x hx => by
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 hx
    exact hCB m hm
  have hmem : ∀ {X : Finset V}, (X : Set V) ⊆ Γ → ∀ x ∈ localRange ι X, x ∈ hι.regionAlgebra Γ :=
    fun hX x ⟨a, ha⟩ => ha ▸ hι.apply_mem_regionAlgebra hX a
  have hα' : ∀ (X : Finset V) (a : VolumeOp d X), (X : Set V) ⊆ Γ →
      α (ι X a) ∈ hι.regionAlgebra Γ ∧ α.symm (ι X a) ∈ hι.regionAlgebra Γ := fun X a hX => by
    set n := X.sup idx + 1
    have hn : ∀ s ∈ X ∪ (Finset.range n).biUnion C, idx s < n := fun s hs => by
      rcases Finset.mem_union.1 hs with hs | hs
      · exact Nat.lt_succ_of_le (Finset.le_sup hs)
      · obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.1 hs
        exact (hC k s hs).trans_lt (Finset.mem_range.1 hk)
    have hWn := blockProd_mem hι hu n
    refine ⟨?_, ?_⟩
    · rw [hα]
      exact mul_mem (mul_mem (hmem (hW n) _ hWn) (hι.apply_mem_regionAlgebra hX a))
        (star_mem (hmem (hW n) _ hWn))
    · have hWn' := hι.monotone_localRange
        (show _ ⊆ X ∪ (Finset.range n).biUnion C from Finset.subset_union_right) hWn
      obtain ⟨b, hb⟩ : star (blockProd u n : A) * ι X a * (blockProd u n : A) ∈
          localRange ι (X ∪ (Finset.range n).biUnion C) := mul_mem (mul_mem (star_mem hWn')
        (hι.monotone_localRange Finset.subset_union_left (apply_mem_localRange X a))) hWn'
      have he : α (ι _ b) = ι X a := by
        change ι _ b = _ at hb
        rw [hα, dressEmbed_apply hι hC hu b hn, hb]
        simp only [← mul_assoc, Unitary.mul_star_self_of_mem (blockProd u n).2, one_mul]
        rw [mul_assoc, Unitary.mul_star_self_of_mem (blockProd u n).2, mul_one]
      rw [← he, StarAlgEquiv.symm_apply_apply]
      exact hι.apply_mem_regionAlgebra (by simpa using ⟨hX, fun k _ => hCB k⟩) b
  refine ⟨α, ⟨fun a ha => ?_, fun a ha => ⟨?_, ?_⟩⟩, fun k a => ?_⟩
  · refine hι.regionAlgebra_le (C := StarAlgHom.equalizer (α : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A))
      (isClosed_eq (AddMonoidHomClass.isometry_of_norm α (StarAlgEquiv.norm_map α)).continuous
        continuous_id) (fun X hX a => ?_) ha
    have h0 : ∀ s ∈ X, idx s = 0 := fun s hs =>
      dif_neg fun ⟨k, hk⟩ => hX hs (Set.mem_iUnion.2 ⟨k, hk⟩)
    exact (hα X a).trans ((dressEmbed_eq hι hC hu a h0).trans (by simp [u]))
  · exact hι.map_mem_regionAlgebra (α : A →⋆ₐ[ℂ] A) (fun X hX a => (hα' X a hX).1) ha
  · exact hι.map_mem_regionAlgebra (α.symm : A →⋆ₐ[ℂ] A) (fun X hX a => (hα' X a hX).2) ha
  · rw [hα, dressEmbed_eq hι hC hu a (hidx k)]
    simp [u, map_mul, map_star]

end Quantum.Lattice.IsQuasiLocalAlgebra
