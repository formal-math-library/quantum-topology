/-
The numbers of solutions on the join which is cut at time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.MiddleCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.MiddleSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerBordisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitProducts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SerialCounts

/-!
# Numbers of solutions on the halves of a join

The join of the cylinder over `Y` is cut at time zero.  The numbers of solutions on it are sums of
products of those on its halves.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.sum_mul_sub_mem_range_boundary`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {S Y Y' Z : Type}
  [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [T2Space Y] [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Y'] [T2Space Y'] [OrbifoldSpace (𝓡 3) Y']
  [TopologicalSpace Z] [T2Space Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z]
  {T : MetricFrame (𝓡 3) Y 3} {T' : MetricFrame (𝓡 3) Y' 3} {TS : MetricFrame J S 2}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₀ : QuaternionBundle T₀} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {c : OpenPartialHomeomorph (ℝ × Y') Z}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {SN : ∀ j, (N j).Symmetry} {SN' : ∀ j, (N' j).Symmetry}
  {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {y' : ∀ j, (N' j).Space → Y'}
  {m' : ∀ j, (N' j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ}
  {α₀ : Z → Matrix (Fin 4) (Fin 4) ℝ} {ξ : S → ℍ[ℝ]} {b : ℝ} {ρ : ι → ℕ} {ρ' : κ → ℕ}

/-- **The join is cut at time zero**: the numbers of solutions on the join are sums of products of
those on its halves, up to a boundary. -/
theorem IsJoin.sum_mul_sub_mem_range_boundary (h : IsJoin u i r t) (hΨ : IsCrossing G F F' u v Ψ)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hu : IsCollared G F u SN y m α)
    (hy' : IsDivision N' F' y' m')
    (hS' : ∀ k, (SN' k).group = (N' k).bundle.innerOver {x | ∀ o s, v o (0, s) ≠ y' k x})
    (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hct : c.target = {z | |t z| < 1}) (hca : F'.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hcp : ∀ q ∈ c.source, t (c q) = q.1)
    (hc : ∀ s x, |s| < 1 → (∀ o z, u o (0, z) ≠ x) → c (s, Ψ x) = i (s, x))
    (hα : T₀.IsOrientingForm α₀) (hb : 1 ≤ b) {L : Bordism N N'} {R : Bordism N' N}
    {X : Bordism N N} {a₁ a₂ a V₁ V₂ V}
    (hL : L.IsPart F₀ {z | t z < 0} (fun j p => i (p.1 - b, y j p.2))
      (fun k p => c (-(1 + p.1)⁻¹, y' k p.2)) (fun j p => m j p.2) (fun k p => m' k p.2) a₁ V₁)
    (hR : R.IsPart F₀ {z | 0 < t z} (fun k p => c ((1 - p.1)⁻¹, y' k p.2))
      (fun j p => i (p.1 + b, y j p.2)) (fun k p => m' k p.2) (fun j p => m j p.2) a₂ V₂)
    (hX : X.IsPart F₀ univ (fun j p => i (p.1 - b, y j p.2)) (fun j p => i (p.1 + b, y j p.2))
      (fun j p => m j p.2) (fun j p => m j p.2) a V)
    {w₁ : L.OrientingForm SN SN'} {w₂ : R.OrientingForm SN' SN} {w : X.OrientingForm SN SN}
    (hw₁ : w₁.IsFrom T₀ a₁ α₀) (hw₂ : w₂.IsFrom T₀ a₂ α₀) (hw : w.IsFrom T₀ a α₀) {c₁ c₂ c₀}
    (h2 : L.IsOrbitCount ρ ρ' w₁ c₁) (h3 : R.IsOrbitCount ρ' ρ w₂ c₂)
    (h4 : X.IsOrbitCount ρ ρ w c₀) :
    (fun s t => ∑ x, c₁ s x * c₂ x t) - c₀ ∈ (OrbitEntries.boundary ρ ρ).range := by
  have (j : ι) : Nonempty (SliceType.datum (N j)).Slice := inferInstanceAs (Nonempty (N j).Space)
  have (k : κ) : Nonempty (SliceType.datum (N' k)).Slice := inferInstanceAs (Nonempty (N' k).Space)
  obtain ⟨X', L', R', e, e', a', a₁', a₂', W, hX', hXp, hLp, hRp⟩ :=
    h.exists_middleCut hu.isPair hu.agreesAlong hi hr hu.isDivision.hasIndexStep hu.isDivision hy'
      hcs hct hca hcp hb
  -- two-forms on the parts
  obtain ⟨w₁', hw₁'⟩ := hLp.exists_orientingForm (S := Sum.rec SN noSymmetry)
    (S' := Sum.rec noSymmetry SN') hα
    (Sum.rec (fun j => hw₁.isFormNear_incoming hL j) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun k => hw₁.isFormNear_outgoing hL k)
  obtain ⟨w₂', hw₂'⟩ := hRp.exists_orientingForm (S := Sum.rec noSymmetry SN')
    (S' := Sum.rec SN noSymmetry) hα
    (Sum.rec (fun k => k.elim) fun k => hw₂.isFormNear_incoming hR k)
    (Sum.rec (fun j => hw₂.isFormNear_outgoing hR j) fun k => k.elim)
  obtain ⟨w', hw'⟩ := hXp.exists_orientingForm (S := Sum.rec SN noSymmetry)
    (S' := Sum.rec noSymmetry SN) hα
    (Sum.rec (fun j => hw.isFormNear_incoming hX j) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun k => hw.isFormNear_outgoing hX k)
  -- the numbers on the halves
  obtain ⟨n, hn, h5, hnL⟩ := hLp.exists_isOrbitCount (e := (Equiv.sumEmpty ι Empty).symm)
    (e' := (Equiv.emptySum Empty κ).symm) (r := Sum.elim ρ isEmptyElim)
    (r' := Sum.elim isEmptyElim ρ') hL hα hw₁' hw₁ h2
  obtain ⟨n', -, h6, hnR⟩ := hRp.exists_isOrbitCount (e := (Equiv.emptySum Empty κ).symm)
    (e' := (Equiv.sumEmpty ι Empty).symm) (r := Sum.elim isEmptyElim ρ')
    (r' := Sum.elim ρ isEmptyElim) hR hα hw₂' hw₂ h3
  -- the automorphisms of the join keep the lines which avoid the copies of `S`
  have hO : IsOpen {x | ∀ o s, u o (0, s) ≠ x} := by
    have h7 (o : Bool) : IsClosed (range fun s => u o (0, s)) :=
      (isCompact_range ((continuousOn_univ.1 (hΨ.isPair.source_eq o ▸ (u o).continuousOn)).comp
        (.prodMk_right 0))).isClosed
    convert (isClosed_iUnion_of_finite h7).isOpen_compl using 1
    ext x
    simp
  have h7 (U) (hU : U ∈ X'.symmetries (Sum.rec SN noSymmetry) (Sum.rec noSymmetry SN)) (k : κ)
      (t : ℝ) (ht : |t| < 1) : (fun y => U (e k (t, y))) ∈ (SN' k).group := by
    refine (hS' k).ge (Bordism.IsPart.slice_mem_innerOver hi hu.isDivision hO (fun q hq =>
      h.source_left.ge fun ⟨_, o, z, h2⟩ => hq.2 o z h2) hXp (fun j => (hu.group_eq j).le) hU
        (hX'.isNeck k).source_eq (hX'.isNeck k).agreesAlong (s := -(1 / 4))
        (by norm_num [abs_div]) (fun x hx => ?_) ht)
    obtain ⟨z, hz⟩ := Ψ.surjective (y' k x)
    have h8 (o s) : u o (0, s) ≠ z := fun h8 =>
      hx o s ((hΨ.apply_of_nonpos o 0 s le_rfl).symm.trans ((congrArg Ψ h8).trans hz))
    refine ⟨(-(1 / 4), z), ⟨trivial, h8⟩, .symm
      ((congrArg a' ((hX'.isNeck k).apply_neg (1 / 4) x (by norm_num) (by norm_num))).trans
        ((a'.right_inv (hXp.target_eq.ge trivial)).trans
          ((hLp.outgoing (.inr k) (1 / (1 / 4) - 1, x) (by norm_num)).trans ?_)))⟩
    exact (congrArg c (Prod.ext (by norm_num) hz.symm)).trans (hc _ z (by norm_num [abs_div]) h8)
  -- the numbers on the join
  obtain ⟨⟨j, x₀⟩, -⟩ := hu.isDivision.bijective.2 (u true (0, Classical.arbitrary S))
  have : Nonempty L'.Space := ⟨L'.incoming (.inl j) (0, x₀)⟩
  have : Nonempty R'.Space := ⟨R'.outgoing (.inl j) (0, x₀)⟩
  have h8 := hX'.isOrbitCount_serial
    (hw₁'.isPullback hw' hα hX'.agreesAlong_left.isPositive hXp.isPositive fun x hx =>
      ⟨hx.1, hXp.source_eq.ge trivial, a'.right_inv hx.2⟩)
    (hw₂'.isPullback hw' hα hX'.agreesAlong_right.isPositive hXp.isPositive fun x hx =>
      ⟨hx.1, hXp.source_eq.ge trivial, a'.right_inv hx.2⟩) (fun U hU k => ⟨1, one_pos, h7 U hU k⟩)
    (fun g hg => h.exists_symmetry hΨ hr hy' hξ h1 hc hLp hu.group_eq hS' hg) hnL hnR
  have h9 := add_mem (OrbitEntries.sum_mul_sub_mem_range_boundary h5 h6 hn h3.differentialRight_eq)
    (hXp.comp_sub_mem_range_boundary (e := (Equiv.sumEmpty ι Empty).symm)
      (e' := (Equiv.emptySum Empty ι).symm) (r := Sum.elim ρ isEmptyElim)
      (r' := Sum.elim isEmptyElim ρ) hX hα hw' hw h4 h8 (p := fun s => Sum.rec s isEmptyElim)
      (fun _ _ => rfl) (q := fun t => Sum.rec isEmptyElim t) fun _ _ => rfl)
  exact (congrArg (· ∈ _) (sub_add_sub_cancel _ _ _)).mp h9

end FurtherProofs.Orbifold.Join
