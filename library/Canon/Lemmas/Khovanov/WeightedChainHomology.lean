/-
Chains of weighted moves keep the annular homology.
-/
import Canon.Lemmas.Khovanov.WeightedGauge

/-!
# Chains of weighted moves

Along a chain of weighted moves between codes whose circles have weights `-1`, `0`, `1`, the
annular homology is kept as soon as every single move keeps it.

## Main definitions and results

* `Reidemeister.BoundedChain`: chains of moves between codes with bounded weights.
* `Reidemeister.WeightedCode.homologyEquiv_of_boundedChain`,
  `Reidemeister.WeightedCode.planarEquiv_of_homologyEquiv`.
* `Reidemeister.WeightedCode.move_gauge`, `Reidemeister.WeightedCode.move_map`: the moves that
  rename.
-/

namespace Reidemeister

/-- Weighted codes joined by weighted moves between codes whose circles have weights `-1`, `0`
or `1`. -/
def BoundedChain : WeightedCode ℤ → WeightedCode ℤ → Prop :=
  Relation.EqvGen fun G₀ G => WeightedMove G₀ G ∧ G₀.IsBounded ∧ G.IsBounded

namespace WeightedCode

variable {R : Type*} [CommRing R]

/-- **A chain keeps bounded weights and the homology**, when every single move keeps the
homology. -/
theorem homologyEquiv_of_boundedChain
    (hmove : ∀ G₀ G : WeightedCode ℤ, WeightedMove G₀ G → G₀.IsBounded → G.IsBounded →
      HomologyEquiv R G G₀)
    {a b : WeightedCode ℤ} (h : BoundedChain a b) :
    (a.IsBounded ↔ b.IsBounded) ∧ (a.IsBounded → HomologyEquiv R a b) := by
  induction h with
  | rel G₀ G h =>
    exact ⟨iff_of_true h.2.1 h.2.2, fun _ => (hmove G₀ G h.1 h.2.1 h.2.2).symm h.2.2 h.2.1⟩
  | refl a => exact ⟨Iff.rfl, fun ha => HomologyEquiv.refl ha⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm (ih.1.2 hb) hb⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha => (ih.2 ha).trans (ih'.2 (ih.1.1 ha))⟩

/-- Equivalent weighted codes give equivalent cubes to diagrams whose cubes are equivalent to
those of the codes. -/
theorem planarEquiv_of_homologyEquiv {W W' : WeightedCode ℤ} {D D' : Diagram.PD}
    {v : D.Edge → ℤ} {v' : D'.Edge → ℤ} {a b a' b' : ℤ} (h : HomologyEquiv R W W')
    (hv' : ∀ s C, |KhovanovB.CircleWeight.circleWeight (D'.circleOf s) v' C| ≤ 1)
    (hW' : W'.IsBounded)
    (hD : ∀ w, W.IsEdgeWeight w → KhovanovB.WeightedCube.PlanarEquiv R D v a b W.code.toPD w
      (-W.negCount) (W.posCount - 2 * W.negCount))
    (hD' : ∀ w, W'.IsEdgeWeight w → KhovanovB.WeightedCube.PlanarEquiv R D' v' a' b' W'.code.toPD
      w (-W'.negCount) (W'.posCount - 2 * W'.negCount)) :
    KhovanovB.WeightedCube.PlanarEquiv R D v a b D' v' a' b' := by
  obtain ⟨w, hw⟩ := exists_isEdgeWeight W
  obtain ⟨w', hw'⟩ := exists_isEdgeWeight W'
  exact ((hD w hw).trans (h w w' hw hw')).trans ((hD' w' hw').symm
    (KhovanovB.WeightedCube.respectsHomology_weightOps R (KhovanovB.isLeeCube_planar D' v' hv'))
    (KhovanovB.WeightedCube.respectsHomology_weightOps R (hW'.isLeeCube hw')))

variable {n : ℕ} (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → ℤ) (L : Multiset ℤ)
  (hL : L.card = G.loops)

/-- A change of gauge keeps bounded weights and the homology. -/
theorem move_gauge (φ : Fin n → ℤ) (s : Fin n × Bool → Bool) (hnxt : ∀ q, s (G.nxt q) = !s q)
    (hflip : ∀ c b, s (c, !b) = !s (c, b)) :
    let W : WeightedCode ℤ := ⟨n, G, hG, fun q => ω q +
      if s q then φ (G.nxt q).1 - φ q.1 else φ q.1 - φ (G.nxt q).1, L, hL⟩
    (IsBounded ⟨n, G, hG, ω, L, hL⟩ ↔ W.IsBounded) ∧
      (W.IsBounded → HomologyEquiv R W ⟨n, G, hG, ω, L, hL⟩) :=
  have h := isRenaming_gauge G hG ω L hL φ s hnxt hflip
  ⟨h.isBounded_iff.symm, fun hW => h.homologyEquiv hW (h.isBounded_iff.1 hW)⟩

/-- A renaming of the crossings keeps bounded weights and the homology. -/
theorem move_map {n' : ℕ} (e : Fin n ≃ Fin n') (hG' : (G.map e).Planar)
    (hL' : L.card = (G.map e).loops) :
    let W : WeightedCode ℤ := ⟨n', G.map e, hG', fun q => ω (e.symm q.1, q.2), L, hL'⟩
    (IsBounded ⟨n, G, hG, ω, L, hL⟩ ↔ W.IsBounded) ∧
      (W.IsBounded → HomologyEquiv R W ⟨n, G, hG, ω, L, hL⟩) :=
  have h := isRenaming_map G hG ω L hL e hG' hL'
  ⟨h.isBounded_iff.symm, fun hW => h.homologyEquiv hW (h.isBounded_iff.1 hW)⟩

end WeightedCode

end Reidemeister
