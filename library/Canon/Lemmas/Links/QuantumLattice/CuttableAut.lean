/-
Automorphisms that are cut along cones belong to the class of Ogata's index.
-/
import Canon.Lemmas.Links.QuantumLattice.AutOn
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone
import Canon.Lemmas.Quantum.Lattice.TwoDim.PreparedState
import Canon.Published.QuantumLattice.PlanarAut

/-!
# Automorphisms cut along cones

A cuttable automorphism is, for every cone, an inner automorphism after automorphisms of the strips
around the boundaries of two cones, after automorphisms of the pieces into which the boundaries cut
the plane. The strips and the pieces of the inner cone lie in the left or in the right half plane,
so the automorphism belongs to the class `QAut`.

## Main results

* `Quantum.Lattice.IsCuttable.isQAut`
-/

open Published.QuantumLattice

namespace Quantum.Lattice

section Block

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {κ : Type*}
  {P : κ → Set V} {f : A ≃⋆ₐ[ℂ] A}

/-- On the algebra of a finite union of disjoint blocks, a block-diagonal automorphism agrees with
one supported in the union. -/
theorem IsQuasiLocalAlgebra.IsBlockDiagonal.exists_part_biUnion (hf : hι.IsBlockDiagonal P f)
    (hP : Pairwise fun i j => Disjoint (P i) (P j)) (s : Finset κ) :
    ∃ g ∈ hι.supportedAut (⋃ i ∈ s, P i), ∀ a ∈ hι.regionAlgebra (⋃ i ∈ s, P i), f a = g a := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨1, one_mem _, fun a ha =>
      hι.apply_eq_biUnion (f : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A) ∅ (by simp) ha⟩
  | insert i s hi ih =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨h, hh, he'⟩ := hf.exists_part i
    have hd : Disjoint (P i) (⋃ j ∈ s, P j) :=
      Set.disjoint_iUnion₂_right.2 fun j hj => hP fun h => hi (h ▸ hj)
    rw [Finset.set_biUnion_insert]
    refine ⟨h * g, mul_mem (hι.supportedAut_mono Set.subset_union_left hh)
      (hι.supportedAut_mono Set.subset_union_right hg), fun a ha => hι.apply_eq_union
        (f : A →⋆ₐ[ℂ] A) ((h * g : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A) (fun b hb => ?_) (fun b hb => ?_) ha⟩
    · show f b = h (g b)
      rw [hι.apply_eq_self_of_disjoint hg hd.symm hb, he' b hb]
    · show f b = h (g b)
      rw [he b hb, hι.apply_eq_self_of_disjoint hh hd (hg.2 b hb).1]

end Block

variable {s : ℝ}

/-- The strips around two cuts, and the set of the other sites, are disjoint. -/
theorem disjoint_coneStrip (hs : 0 < s) :
    Pairwise fun i j => Disjoint (coneStrip s i) (coneStrip s j) := by
  have hq : ∀ {i j : Fin 4} {p}, p ∈ quadrant i → p ∈ quadrant j → i = j := fun {i j p} hp hp' => by
    fin_cases i <;> fin_cases j <;>
      simp only [quadrant, upperHalf, lowerHalf, leftHalf, rightHalf] at hp hp' <;>
      first | rfl | (obtain ⟨h1, h2⟩ := hp; obtain ⟨h3, h4⟩ := hp'; simp at h1 h2 h3 h4; omega)
  have hm : ∀ {p}, p ∈ slopeCone (3 * s / 4) → p ∈ slopeCone (7 * s / 8) := fun h =>
    slopeCone_mono (by linarith) h
  refine fun i j hij => Set.disjoint_left.2 fun p hp hp' => hij ?_
  rcases i with i | i | i <;> rcases j with j | j | j
  · exact congrArg _ (hq hp.2 hp'.2)
  · exact absurd (hm hp.1.1) hp'.1.2
  · exact absurd (Or.inl hp.1) hp'
  · exact absurd (hm hp'.1.1) hp.1.2
  · exact congrArg (Sum.inr ∘ Sum.inl) (hq hp.2 hp'.2)
  · exact absurd (Or.inr hp.1) hp'
  · exact absurd (Or.inl hp'.1) hp
  · exact absurd (Or.inr hp'.1) hp
  · rfl

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}

/-- The automorphism of the strips is a product of automorphisms of the two half planes. -/
theorem IsConePair.exists_strips_eq_mul {σ τ : A ≃⋆ₐ[ℂ] A} (h : IsConePair hι s σ τ) :
    ∃ σL ∈ hι.supportedAut leftHalf, ∃ σR ∈ hι.supportedAut rightHalf, σ = σL * σR := by
  have hd := disjoint_coneStrip h.pos
  let L : Finset (Fin 4 ⊕ Fin 4 ⊕ Unit) := {.inl 0, .inl 2, .inr (.inl 0), .inr (.inl 2)}
  let R : Finset (Fin 4 ⊕ Fin 4 ⊕ Unit) := {.inl 1, .inl 3, .inr (.inl 1), .inr (.inl 3)}
  have hL : ⋃ i ∈ L, coneStrip s i ⊆ leftHalf := Set.iUnion₂_subset fun i hi => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact fun p hp => hp.2.2
  have hR : ⋃ i ∈ R, coneStrip s i ⊆ rightHalf := Set.iUnion₂_subset fun i hi => by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact fun p hp => hp.2.2
  have hLR : ∀ i, i ∈ R → i ∉ L := by decide
  have hout : ∀ i, i ∉ R → i ∉ L → i = .inr (.inr ()) := by decide
  obtain ⟨σL, hσL, heL⟩ := h.strips.exists_part_biUnion hd L
  obtain ⟨σR, hσR, heR⟩ := h.strips.exists_part_biUnion hd R
  refine ⟨σL, hι.supportedAut_mono hL hσL, σR, hι.supportedAut_mono hR hσR,
    hι.eq_of_eqOn_parts (iUnion_coneStrip (s := s)) fun i a ha => ?_⟩
  have hdu : ∀ t : Finset (Fin 4 ⊕ Fin 4 ⊕ Unit), i ∉ t →
      Disjoint (⋃ j ∈ t, coneStrip s j) (coneStrip s i) := fun t ht =>
    Set.disjoint_iUnion₂_left.2 fun j hj => hd fun h => ht (h ▸ hj)
  have hmem : ∀ t : Finset (Fin 4 ⊕ Fin 4 ⊕ Unit), i ∈ t →
      a ∈ hι.regionAlgebra (⋃ j ∈ t, coneStrip s j) := fun t ht =>
    hι.regionAlgebra_mono (Set.subset_biUnion_of_mem (u := fun j => coneStrip s j) ht) ha
  have hσ := (h.strips.mem_blockPreserving_part i a ha).1
  show σ a = σL (σR a)
  by_cases hiR : i ∈ R
  · rw [← heR a (hmem R hiR), hι.apply_eq_self_of_disjoint hσL (hdu L (hLR i hiR)) hσ]
  rw [hι.apply_eq_self_of_disjoint hσR (hdu R hiR) ha]
  by_cases hiL : i ∈ L
  · exact heL a (hmem L hiL)
  · obtain rfl := hout i hiR hiL
    rw [hι.apply_eq_self_of_disjoint hσL (hdu L hiL) ha, h.outside a ha]

/-- **A cuttable automorphism belongs to the class `QAut`.** -/
theorem IsCuttable.isQAut {α : A ≃⋆ₐ[ℂ] A} (h : IsCuttable hι α) : IsQAut hι α := by
  intro θ hθ
  obtain ⟨u, σ, τ, hp, rfl⟩ := h (2 * Real.tan θ)
    (mul_pos two_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2))
  obtain ⟨Θ, τL, τR, hτL, hτR, hΘ, rfl, -⟩ := hp.exists_outer_factor
  obtain ⟨σL, hσL, σR, hσR, rfl⟩ := hp.exists_strips_eq_mul
  have hc : slopeCone (2 * Real.tan θ / 2) = planarCone θ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact (Set.ext fun p => mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2).symm
  rw [hc] at hτL hτR hΘ
  have hlr : Disjoint leftHalf rightHalf :=
    Set.disjoint_left.2 fun p hp hp' => (mem_halves p).1.1 hp' hp
  have hl : halfPlane 0 false = leftHalf := Set.ext fun p => by simp [halfPlane, leftHalf]
  have hr : halfPlane 0 true = rightHalf := Set.ext fun p => by simp [halfPlane, rightHalf]
  have hτL' := hι.supportedAut_mono Set.inter_subset_right hτL
  have hτR' := hι.supportedAut_mono Set.inter_subset_right hτR
  refine ⟨σL * τL, σR * τR, Θ, isAutOn_iff_mem_supportedAut.2 (hl ▸ mul_mem hσL hτL'),
    isAutOn_iff_mem_supportedAut.2 (hr ▸ mul_mem hσR hτR'), isAutOn_iff_mem_supportedAut.2 hΘ,
    u, ?_⟩
  have h1 : Commute Θ (τL * τR) :=
    hι.commute_of_supportedAut hΘ (mul_mem (hι.supportedAut_mono Set.inter_subset_left hτL)
      (hι.supportedAut_mono Set.inter_subset_left hτR)) disjoint_compl_left
  have h2 : Commute σR τL := hι.commute_of_supportedAut hσR hτL' hlr.symm
  rw [h1.eq, mul_assoc σL τL, ← mul_assoc τL σR, ← h2.eq]
  simp only [mul_assoc]

end Quantum.Lattice
