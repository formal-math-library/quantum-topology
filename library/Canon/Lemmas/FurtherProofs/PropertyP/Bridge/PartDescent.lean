/-
Maps from a piece which is the union of parts of two other ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Maps on unions of parts

Parts of two pieces are mapped to a third piece.  Maps of the parts which fit on the common part
give a map of the union.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPartOn.exists_descent`: smooth maps to a manifold.
* `FurtherProofs.PropertyP.Piece.IsPartOn.exists_isPartOn`: embeddings in a piece.
* `FurtherProofs.PropertyP.Piece.mfderiv_eq_of_comp`: the derivative.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X X' Y W : Piece G q} {l : X → W} {k : X' → W}
  {U : Set X} {V : Set X'}

/-- **Maps on two parts** of a piece. -/
theorem IsPartOn.exists_descent [Nonempty X] [Nonempty X'] (hl : IsPartOn l U) (hk : IsPartOn k V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : X → M} {g : X' → M} (hf : ContMDiffOn (𝓡 4) J ∞ f U) (hg : ContMDiffOn (𝓡 4) J ∞ g V)
    (h : ∀ x ∈ U, ∀ y ∈ V, l x = k y → f x = g y) :
    ∃ u : W → M, ContMDiffOn (𝓡 4) J ∞ u (l '' U ∪ k '' V) ∧ (∀ x ∈ U, u (l x) = f x) ∧
      ∀ y ∈ V, u (k y) = g y := by
  classical
  obtain ⟨l', hl', hll⟩ := hl.exists_inverse
  obtain ⟨k', hk', hkk⟩ := hk.exists_inverse
  let u (z : W) : M := if z ∈ l '' U then f (l' z) else g (k' z)
  have h1 : ∀ x ∈ U, u (l x) = f x := fun x hx => (if_pos ⟨x, hx, rfl⟩).trans
    (congrArg f (hll x hx))
  have h2 : ∀ y ∈ V, u (k y) = g y := fun y hy => by
    by_cases hz : k y ∈ l '' U
    · obtain ⟨x, hx, hxy⟩ := hz
      rw [← hxy, h1 x hx, h x hx y hy hxy]
    · exact (if_neg hz).trans (congrArg g (hkk y hy))
  have h3 : ContMDiffOn (𝓡 4) J ∞ u (l '' U) := (hf.comp hl'.contMDiffOn (by
    rintro _ ⟨x, hx, rfl⟩
    rwa [mem_preimage, hll x hx])).congr (by
    rintro _ ⟨x, hx, rfl⟩
    exact (h1 x hx).trans (congrArg f (hll x hx)).symm)
  have h4 : ContMDiffOn (𝓡 4) J ∞ u (k '' V) := (hg.comp hk'.contMDiffOn (by
    rintro _ ⟨x, hx, rfl⟩
    rwa [mem_preimage, hkk x hx])).congr (by
    rintro _ ⟨x, hx, rfl⟩
    exact (h2 x hx).trans (congrArg g (hkk x hx)).symm)
  exact ⟨u, h3.union_of_isOpen h4 hl'.isOpen hk'.isOpen, h1, h2⟩

/-- **Embeddings of two parts** of a piece. -/
theorem IsPartOn.exists_isPartOn [Nonempty X] [Nonempty X'] (hl : IsPartOn l U) (hk : IsPartOn k V)
    {f : X → Y} {g : X' → Y} (hf : IsPartOn f U) (hg : IsPartOn g V)
    (h : ∀ x ∈ U, ∀ y ∈ V, l x = k y ↔ f x = g y) :
    ∃ u : W → Y, IsPartOn u (l '' U ∪ k '' V) ∧ (∀ x ∈ U, u (l x) = f x) ∧
      ∀ y ∈ V, u (k y) = g y := by
  obtain ⟨l', hl', hll⟩ := hl.exists_inverse
  obtain ⟨k', hk', hkk⟩ := hk.exists_inverse
  obtain ⟨u, -, h1, h2⟩ := hl.exists_descent hk hf.contMDiffOn hg.contMDiffOn
    fun x hx y hy hxy => (h x hx y hy).1 hxy
  refine ⟨u, IsPartOn.union ((hf.comp hl' ?_).congr ?_) ((hg.comp hk' ?_).congr ?_) ?_, h1, h2⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hll x hx]
  · rintro _ ⟨x, hx, rfl⟩
    exact (h1 x hx).trans (congrArg f (hll x hx)).symm
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hkk x hx]
  · rintro _ ⟨x, hx, rfl⟩
    exact (h2 x hx).trans (congrArg g (hkk x hx)).symm
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) hxy
    · rw [h1 x hx, h1 y hy] at hxy
      rw [hf.injOn hx hy hxy]
    · rw [h1 x hx, h2 y hy] at hxy
      exact (h x hx y hy).2 hxy
    · rw [h2 x hx, h1 y hy] at hxy
      exact ((h y hy x hx).2 hxy.symm).symm
    · rw [h2 x hx, h2 y hy] at hxy
      rw [hg.injOn hx hy hxy]

/-- The derivative of a map on a part in the frames, from that of its composition with the part. -/
theorem mfderiv_eq_of_comp {u : W → Y} {x : X} (hl : MDifferentiableAt (𝓡 4) (𝓡 4) l x)
    (hu : MDifferentiableAt (𝓡 4) (𝓡 4) u (l x)) {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsUnit A.det) (hlA : ∀ i, mfderiv (𝓡 4) (𝓡 4) l x (X.frame i x) =
      ∑ j, A i j • W.frame j (l x)) {f : X → Y} (hf : u ∘ l =ᶠ[𝓝 x] f)
    (hB : ∀ i, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, (A * B) i j • Y.frame j (f x))
    (i : Fin 4) : mfderiv (𝓡 4) (𝓡 4) u (l x) (W.frame i (l x)) =
      ∑ j, B i j • Y.frame j (u (l x)) := by
  have h1 : W.frame i (l x) = ∑ j, A⁻¹ i j • mfderiv (𝓡 4) (𝓡 4) l x (X.frame j x) := by
    simp only [hlA]
    rw [sum_smul_sum_smul, Matrix.nonsing_inv_mul _ hA]
    simp [Matrix.one_apply]
  have h2 (j : Fin 4) : mfderiv (𝓡 4) (𝓡 4) u (l x) (mfderiv (𝓡 4) (𝓡 4) l x (X.frame j x)) =
      ∑ k, (A * B) j k • Y.frame k (u (l x)) := by
    rw [← mfderiv_comp_apply x hu hl, hf.mfderiv_eq]
    have h3 : f x = u (l x) := hf.self_of_nhds.symm
    exact (hB j).trans (Finset.sum_congr rfl fun k _ => by rw [h3])
  rw [h1, map_sum]
  simp only [_root_.map_smul, h2]
  rw [sum_smul_sum_smul, ← mul_assoc, Matrix.nonsing_inv_mul _ hA, one_mul]

end FurtherProofs.PropertyP.Piece
