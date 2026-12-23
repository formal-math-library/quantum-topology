/-
Nodes on the two sides of a birth of a family of functions on a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedNode

/-!
# Crossing a birth

Granted that the nodes of one Morse function are joined, so are those of two functions joined by
a path of Morse functions. The two sides of a birth of a family are joined by such paths to two
functions which differ by an inserted birth, so their nodes are joined as soon as, for each
inserted birth, each node of the function without it is joined to some node of a function joined
by a path of Morse functions to the function with it.

## Main definitions

* `HandleCalculus.Cerf.HasBirthMoves M`: each inserted birth on `M` is made by moves of
  nodes.

## Main results

* `HandleCalculus.exists_rel_of_isBirthPoint`: a relation which holds along paths of Morse
  functions and across inserted births holds across a birth of a family;
* `HandleCalculus.Cerf.areNodesJoined_of_areMorseHomotopic`: the ends of a path are joined;
* `HandleCalculus.Cerf.areNodesJoined_of_isBirthPoint`: the two sides of a birth are joined;
* `HandleCalculus.Cerf.areNodesJoined_of_refl`: any two Morse functions are joined.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- A relation, symmetric and transitive on Morse functions, which holds along paths of Morse
functions and between the two functions of an inserted birth holds between two members of a family
on opposite sides of a birth. -/
theorem exists_rel_of_isBirthPoint {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
    [CompactSpace M] {R : (M → ℝ) → (M → ℝ) → Prop} (hsymm : ∀ f g, R f g → R g f)
    (htrans : ∀ f g k, IsMorseFunction (𝓡 (n + 1)) g → R f g → R g k → R f k)
    (hhom : ∀ f g, AreMorseHomotopic (n + 1) f g → R f g)
    (hins : ∀ (G G' : M → ℝ) (j : ℕ) (a c : ℝ) (ψ : OpenPartialHomeomorph M (BirthModel.Space n)),
      IsBirth G G' j a c ψ → IsMorseFunction (𝓡 (n + 1)) G → IsMorseFunction (𝓡 (n + 1)) G' →
      R G G')
    {F : ℝ → M → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {c : ℝ} {z : M} (hz : IsBirthPoint (n + 1) F c z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 (n + 1)) (F c) x →
      IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F c) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε), R (F s) (F t) := by
  obtain ⟨j, a, b, ψ, G, G', t₁, t₂, h₁, h₂, hlt, hψ, hG, hG', p₁, K, p₂, p₃⟩ :=
    exists_isBirth_of_isBirthPoint hF hz hnd hε
  obtain ⟨H, -, hm, rfl, -⟩ := id p₃
  have hR : R (F t₁) (F t₂) :=
    htrans _ _ _ hG' (htrans _ _ _ hG (hhom _ _ p₁) (hins G G' j a b ψ hψ hG hG'))
      (htrans _ _ _ (hm 0 (left_mem_Icc.2 zero_le_one)) (hsymm _ _ (hhom _ _ p₃))
        (hsymm _ _ (hhom _ _ p₂)))
  rw [abs_sub_lt_iff] at h₁ h₂
  rcases mul_neg_iff.1 hlt with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
  · exact ⟨t₂, ⟨by linarith, by linarith⟩, t₁, ⟨by linarith, by linarith⟩, hsymm _ _ hR⟩
  · exact ⟨t₁, ⟨by linarith, by linarith⟩, t₂, ⟨by linarith, by linarith⟩, hR⟩

namespace Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable (M) in
/-- For every birth inserted in a Morse function `G` every node of `G` is joined by moves to some
node of a function which is joined by a path of Morse functions to the function with the birth. -/
def HasBirthMoves : Prop :=
  ∀ (G G' : M → ℝ) (j : ℕ) (a c : ℝ) (ψ : OpenPartialHomeomorph M (BirthModel.Space 3)),
    IsBirth G G' j a c ψ → IsMorseFunction (𝓡 4) G → IsMorseFunction (𝓡 4) G' →
    ∀ N : Node M, IsNodeOf G N → ∃ (G'' : M → ℝ) (N' : Node M), AreMorseHomotopic 4 G' G'' ∧
      IsNodeOf G'' N' ∧ Relation.EqvGen Node.IsMove N N'

variable [T2Space M] [CompactSpace M]
  (hfix : ∀ g : M → ℝ, IsMorseFunction (𝓡 4) g → AreNodesJoined g g)
include hfix

/-- If the nodes of one Morse function are joined, then those of the ends of a path of Morse
functions are joined. -/
theorem areNodesJoined_of_areMorseHomotopic {f g : M → ℝ} (h : AreMorseHomotopic 4 f g) :
    AreNodesJoined f g := by
  obtain ⟨H, hH, hm, rfl, rfl⟩ := h
  exact .of_path isPreconnected_Icc (fun t ht => exists_isNodeOf (hm t ht))
    (fun t ht => eventually_areNodesJoined_of_refl hfix hH (hm t ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- The two functions of an inserted birth are joined. -/
theorem areNodesJoined_of_isBirth (hins : HasBirthMoves M) {G G' : M → ℝ} {j : ℕ} {a c : ℝ}
    {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)} (h : IsBirth G G' j a c ψ)
    (hG : IsMorseFunction (𝓡 4) G) (hG' : IsMorseFunction (𝓡 4) G') : AreNodesJoined G G' := by
  intro N N' hN hN'
  obtain ⟨G'', N₀', hp, hN₀', hmv⟩ := hins G G' j a c ψ h hG hG' N hN
  exact .trans _ _ _ hmv
    ((areNodesJoined_of_areMorseHomotopic hfix hp).symm N₀' N' hN₀' hN')

/-- The two sides of a birth of a family are joined. -/
theorem areNodesJoined_of_isBirthPoint (hins : HasBirthMoves M) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {c : ℝ} {z : M}
    (hz : IsBirthPoint 4 F c z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 4) (F c) x →
      IsNondegenerateCriticalPoint (𝓡 4) (F c) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε), AreNodesJoined (F s) (F t) := by
  exact exists_rel_of_isBirthPoint (n := 3) (R := AreNodesJoined) (fun _ _ h => h.symm)
    (fun _ _ _ hg h h' => h.trans (exists_isNodeOf hg) h')
    (fun _ _ => areNodesJoined_of_areMorseHomotopic hfix)
    (fun _ _ _ _ _ _ => areNodesJoined_of_isBirth hfix hins) hF hz hnd hε

/-- If the nodes of one Morse function are joined and inserted births are made by moves, then
any two nodes of any two Morse functions are joined. -/
theorem areNodesJoined_of_refl (hins : HasBirthMoves M) {f g : M → ℝ}
    (hf : IsMorseFunction (𝓡 4) f) (hg : IsMorseFunction (𝓡 4) g) : AreNodesJoined f g :=
  areChainJoined_of_local (fun _ h => exists_isNodeOf h)
    (fun _ hF _ h => eventually_areNodesJoined_of_refl hfix hF h)
    (fun _ hF _ _ hz hnd _ hε => areNodesJoined_of_isBirthPoint hfix hins hF hz hnd hε) hf hg

end Cerf

end HandleCalculus

end
