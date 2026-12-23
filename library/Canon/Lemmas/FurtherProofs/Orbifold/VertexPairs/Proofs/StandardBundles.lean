/-
Bundles over standard cobordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StandardCobordism

/-!
# Bundles over standard cobordisms

A standard cobordism consists of the line times the closed orbifold, cut along the middles of the
collars, and of the part which is glued in.  A bundle over it is known up to isomorphism if it is
known over both parts.

## Main result

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_isCovered_of_parts`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' : Type}
  [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄]
  {I₄ : ModelWithCorners ℝ E₄ H₄} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I₄ M] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}
  {TM T₄ : MetricFrame I₄ M (n + 2)}
  {G : QuaternionBundle TS} {F F₁ : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F₄ : QuaternionBundle TM} {F₂ : QuaternionBundle T₄}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) M}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) M} {a : OpenPartialHomeomorph (ℝ × Y) M}
  {d : OpenPartialHomeomorph (ℝ × Y') M} {r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Bundles over a standard cobordism** with the same parts up to isomorphisms are isomorphic. -/
theorem IsStandardCobordism.exists_isCovered_of_parts
    (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
    (hr : ∀ y p q, r y (p * q) = r y p * r y q) (hF : F₁.IsCovered F.toMetricBundle (.refl Y) r)
    (hm : ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (fun p => r (u b p)) (m b) {p | p.1 ≠ 0})
    (hj : F₁.cylinder.AgreesAlong F₂.toMetricBundle j)
    (hk : G.cylinder.cylinder.AgreesAlong F₂.toMetricBundle k) :
    ∃ V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F₄.IsCovered F₂.toMetricBundle (.refl M) V ∧ ∀ q ∈ j.source, V (j q) = (r q.2).symm := by
  classical
  obtain ⟨l, hl, hlc, hlm⟩ := h.exists_isCovered_glued
  have hN := h.isCobordism
  have hks (p : ℝ × ℝ × S) : p ∈ k.source := hN.source_right ▸ mem_univ p
  have hs {W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : ∀ p q, W (p * q) = W p * W q) (p q : ℍ[ℝ]) :
      W.symm (p * q) = W.symm p * W.symm q := W.injective (by simp [hW])
  let V (z : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if z ∈ j.target then (r (j.symm z).2).symm else (l (k.symm z)).symm
  -- the isomorphisms over both parts
  have h1 : F₄.IsCovered F₂.toMetricBundle (j.symm.trans j) fun z => (r (j.symm z).2).symm := by
    have h2 := (h.agreesAlong.isCovered.symm.trans
      (hF.symm.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id)).trans hj.isCovered
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_prod_refl,
      OpenPartialHomeomorph.trans_refl] at h2
    exact h2
  have h2 : F₄.IsCovered F₂.toMetricBundle (k.symm.trans k) fun z => (l (k.symm z)).symm :=
    hlc.symm.trans hk.isCovered
  refine ⟨V, fun x => ?_, .of_regular fun z _ => ?_, fun q hq => ?_⟩
  · simp only [V]
    split_ifs
    exacts [hs (hr _), hs (hl _)]
  · by_cases hz : z ∈ j.target
    · refine ⟨_, _, h1, ⟨hz, j.map_target hz⟩, ?_, (if_pos hz).symm, ?_⟩
      · filter_upwards [j.open_target.mem_nhds hz] with x hx using j.right_inv hx
      · filter_upwards [j.open_target.mem_nhds hz] with x hx _ using (if_pos hx).symm
    obtain ⟨p, hp, rfl⟩ := hN.compl_target.le hz
    have hkt := k.open_target.mem_nhds (k.map_source (hks p))
    refine ⟨_, _, h2, ⟨k.map_source (hks p), k.map_target (k.map_source (hks p))⟩, ?_,
      (if_neg hz).symm, ?_⟩
    · filter_upwards [hkt] with x hx using k.right_inv hx
    filter_upwards [hkt] with x hx hxr
    by_cases hxj : x ∈ j.target
    · refine Eq.trans ?_ (if_pos hxj).symm
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ k.source, k p = x := ⟨_, k.map_target hx, k.right_inv hx⟩
      have h0 : (square (toPlane p)).re ≠ 0 := fun h0 => hN.compl_target.ge ⟨p, h0, rfl⟩ hxj
      have h3 := h.isPositive_glued.lift_mem_regular_iff hp |>.1 hxr
      rw [k.left_inv hp, hlm.apply h0 h3, hN.apply_right p h0, j.left_inv]
      · exact congrArg _ ((hm _).apply (x := ((square (toPlane p)).re, p.2.2)) h0
          ⟨mem_univ _, h3.2.2⟩).symm
      · exact hN.source_left.ge fun b s h4 =>
          h0 (congrArg Prod.fst (h.isPair.apply_eq_iff.1 h4).2).symm
    · exact (if_neg hxj).symm
  · exact (if_pos (j.map_source hq)).trans (by rw [j.left_inv hq])

end FurtherProofs.Orbifold.Join
