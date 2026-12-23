/-
The numbers of solutions on a four-orbifold which is cut at time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MiddleCut
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerBordisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitProducts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SerialCounts

/-!
# Numbers of solutions on four-orbifolds cut at time zero

A four-orbifold with a proper time is the cylinder over `Y` far out and the cylinder over `Y'` near
time zero.  There it is cut.  The numbers of solutions on it are sums of products of those on its
halves.

## Main result

* `FurtherProofs.Orbifold.IsTimed.sum_mul_sub_mem_range_boundary`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open Join (noSymmetry)

variable {Y Y' Z : Type} [TopologicalSpace Y] [Nonempty Y] [OrbifoldSpace (𝓡 3) Y]
  [TopologicalSpace Y'] [OrbifoldSpace (𝓡 3) Y'] [TopologicalSpace Z] [T2Space Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {T : MetricFrame (𝓡 3) Y 3} {T' : MetricFrame (𝓡 3) Y' 3}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F₀ : QuaternionBundle T₀} {i : OpenPartialHomeomorph (ℝ × Y) Z} {t : Z → ℝ}
  {c : OpenPartialHomeomorph (ℝ × Y') Z} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice} {SN : ∀ j, (N j).Symmetry}
  {SN' : ∀ j, (N' j).Symmetry} {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {y' : ∀ j, (N' j).Space → Y'} {m' : ∀ j, (N' j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {α₀ : Z → Matrix (Fin 4) (Fin 4) ℝ} {b : ℝ} {O : Set Y} {O' : Set Y'} {ρ : ι → ℕ} {ρ' : κ → ℕ}

/-- **A four-orbifold with a proper time is cut at time zero**: the numbers of solutions on it are
sums of products of those on its halves, up to a boundary. -/
theorem IsTimed.sum_mul_sub_mem_range_boundary (h : IsTimed F F₀ i t b) (hb : 1 ≤ b)
    (hZ : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) Z)
    (hy : IsDivision N F y m) (hy' : IsDivision N' F' y' m') (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hct : c.target = {z | |t z| < 1}) (hca : F'.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hcp : ∀ q ∈ c.source, t (c q) = q.1) (hO : IsOpen O) (hOi : univ ×ˢ O ⊆ i.source)
    (hS : ∀ j, (SN j).group ≤ (N j).bundle.innerOver {x | y j x ∈ O})
    (hO' : ∀ s x, |s| < 1 → x ∈ O' → c (s, x) ∈ i '' (univ ×ˢ O))
    (hS' : ∀ k, (N' k).bundle.innerOver {x | y' k x ∈ O'} ≤ (SN' k).group)
    (hG : ∀ (L : Bordism (Sum.elim N noSlice) (Sum.elim noSlice N')) (a V),
      L.IsPart F₀ {z | t z < 0} (Sum.rec (fun j p => i (p.1 - b, y j p.2)) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun k p => c (-(1 + p.1)⁻¹, y' k p.2))
        (Sum.rec (fun j p => m j p.2) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun k p => m' k p.2) a V →
      ∀ g : ∀ k, (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, g k ∈ (SN' k).group) →
        ∃ U ∈ L.symmetries (Sum.rec SN noSymmetry) (Sum.rec noSymmetry SN'), ∀ k, ∃ q, ∀ t > q,
          (fun x : (N' k).Space => U (L.outgoing (.inr k) (t, x))) * (g k)⁻¹ ∈
            (N' k).bundle.innerAutomorphisms)
    (hα : T₀.IsOrientingForm α₀) {L : Bordism N N'} {R : Bordism N' N} {X : Bordism N N}
    {a₁ a₂ a V₁ V₂ V} (hL : L.IsPart F₀ {z | t z < 0} (fun j p => i (p.1 - b, y j p.2))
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
    h.exists_middleCut hb hZ hy hy' hcs hct hca hcp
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
  -- the automorphisms are gauge transformations over the lines in `O`
  have h7 (U) (hU : U ∈ X'.symmetries (Sum.rec SN noSymmetry) (Sum.rec noSymmetry SN)) (k : κ)
      (t : ℝ) (ht : |t| < 1) : (fun y => U (e k (t, y))) ∈ (SN' k).group := by
    refine hS' k (Bordism.IsPart.slice_mem_innerOver h.agreesAlong hy hO hOi hXp hS hU
      (hX'.isNeck k).source_eq (hX'.isNeck k).agreesAlong (s := -(1 / 4)) (by norm_num [abs_div])
        (fun x hx => ?_) ht)
    refine (congrArg (· ∈ _) ((congrArg a' ((hX'.isNeck k).apply_neg (1 / 4) x (by norm_num)
      (by norm_num))).trans ((a'.right_inv (hXp.target_eq.ge trivial)).trans
        (hLp.outgoing (.inr k) (1 / (1 / 4) - 1, x) (by norm_num))))).mpr ?_
    exact hO' _ _ (by norm_num [abs_div]) hx
  -- the numbers on the whole
  obtain ⟨⟨j, x₀⟩, -⟩ := hy.bijective.2 (Classical.arbitrary Y)
  have : Nonempty L'.Space := ⟨L'.incoming (.inl j) (0, x₀)⟩
  have : Nonempty R'.Space := ⟨R'.outgoing (.inl j) (0, x₀)⟩
  have h8 := hX'.isOrbitCount_serial
    (hw₁'.isPullback hw' hα hX'.agreesAlong_left.isPositive hXp.isPositive fun x hx =>
      ⟨hx.1, hXp.source_eq.ge trivial, a'.right_inv hx.2⟩)
    (hw₂'.isPullback hw' hα hX'.agreesAlong_right.isPositive hXp.isPositive fun x hx =>
      ⟨hx.1, hXp.source_eq.ge trivial, a'.right_inv hx.2⟩) (fun U hU k => ⟨1, one_pos, h7 U hU k⟩)
    (fun g hg => hG _ _ _ hLp g hg) hnL hnR
  have h9 := add_mem (OrbitEntries.sum_mul_sub_mem_range_boundary h5 h6 hn h3.differentialRight_eq)
    (hXp.comp_sub_mem_range_boundary (e := (Equiv.sumEmpty ι Empty).symm)
      (e' := (Equiv.emptySum Empty ι).symm) (r := Sum.elim ρ isEmptyElim)
      (r' := Sum.elim isEmptyElim ρ) hX hα hw' hw h4 h8 (p := fun s => Sum.rec s isEmptyElim)
      (fun _ _ => rfl) (q := fun t => Sum.rec isEmptyElim t) fun _ _ => rfl)
  exact (congrArg (· ∈ _) (sub_add_sub_cancel _ _ _)).mp h9

end FurtherProofs.Orbifold
