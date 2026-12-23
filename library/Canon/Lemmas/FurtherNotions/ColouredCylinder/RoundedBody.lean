/-
The thickened open surface as the interior of the rounded piece.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherNotions.ColouredCylinder.RoundMap

/-!
# The inside of the rounded piece

A surface `N` placed onto the part `0 < u` of a closed surface has its thickening placed onto the
interior of the rounded piece over `0 ≤ u`.

## Main results

* `FurtherNotions.ColouredCylinder.exists_thickening_round`: the thickened surface in the bordism.
* `FurtherNotions.ColouredCylinder.connectedSpace_round`: the rounded piece and its boundary are
  connected.
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Skein

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {S : ClosedOrientedManifold 2} {u : S.carrier → ℝ} {T : ClosedOrientedManifold 2}
  {H : BordismB (ClosedOrientedManifold.empty 2) T} {j : H.carrier → (cylinder S).carrier}

/-- **The thickened surface is the interior of the rounded piece.** -/
theorem exists_thickening_round (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) (h1 : ∀ x, u x ≤ 1)
    (h : IsOutgoingRegion (cylinder S).orientation {z | 0 ≤ roundHeight S u z} H j)
    (hint : ∀ w, 0 < roundHeight S u (j w) ↔ w ∈ (𝓡∂ (2 + 1)).interior H.carrier)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N] {o : Manifold.Orientation (𝓡 2) N} {r : N → S.carrier}
    (hr : ContMDiff (𝓡 2) (𝓡 2) ∞ r) (hri : Function.Injective r)
    (hro : o.Preserves S.orientation r) (hrr : range r = {x | 0 < u x}) :
    ∃ ι : N × ℝ → H.carrier, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧
      Function.Injective ι ∧ (thickenedOrientation o).Preserves H.orientation ι ∧
      range ι = (𝓡∂ (2 + 1)).interior H.carrier ∧ ∀ q, j (ι q) = roundMap S u (r q.1, q.2) := by
  have hpos : ∀ x, 0 < u (r x) := fun x => hrr.le (mem_range_self x)
  have hmem : ∀ q : N × ℝ, roundMap S u (r q.1, q.2) ∈ range j := fun q => by
    rw [h.range_eq]
    exact (roundHeight_roundMap_pos h1 (hpos q.1)).le
  choose ι hι using hmem
  have hpr : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map r id : N × ℝ → S.carrier × ℝ) := hr.prodMap contMDiff_id
  have hsm : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι := fun q => by
    refine h.contMDiffAt_of_comp ?_
    rw [show j ∘ ι = roundMap S u ∘ Prod.map r id from funext hι]
    exact (preservesAt_roundMap hu h1 (q := Prod.map r id q) (hpos q.1)).1.comp q (hpr q)
  have hin : ∀ q, ι q ∈ (𝓡∂ (2 + 1)).interior H.carrier := fun q => (hint _).1 (by
    rw [hι]
    exact roundHeight_roundMap_pos h1 (hpos q.1))
  have hout : ∀ w ∈ (𝓡∂ (2 + 1)).interior H.carrier, w ∉ H.outCollar '' {p | p.1.1 0 = 0} :=
    fun w hw hb => Set.disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hw
      ((IsOutgoingRegion.mem_outEnd_iff_isBoundaryPoint H w).1 hb)
  have ho : (thickenedOrientation o).Preserves H.orientation ι := fun q => by
    have h2 := preservesAt_roundMap hu h1 (q := Prod.map r id q) (hpos q.1)
    have h3 := Manifold.Orientation.PreservesAt.comp (f := Prod.map r id) h2.2
      ((hro q.1).prodMap (Manifold.Orientation.preservesAt_id Manifold3.realLine q.2)
        ((hr _).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      (h2.1.mdifferentiableAt (by simp)) ((hpr q).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.of_comp_left (h.preservesAt _ (hout _ (hin q))) ?_
      ((h.contMDiff _).mdifferentiableAt (by simp)) ((hsm q).mdifferentiableAt (by simp))
    rwa [show j ∘ ι = roundMap S u ∘ Prod.map r id from funext hι]
  refine ⟨ι, ho.isLocalDiffeomorph hsm, fun p q e => ?_, ho, ?_, hι⟩
  · have h2 := injOn_roundMap h1 (hpos p.1 : ((r p.1, p.2) : S.carrier × ℝ) ∈ {q | 0 < u q.1})
      (hpos q.1 : ((r q.1, q.2) : S.carrier × ℝ) ∈ {q | 0 < u q.1})
      ((hι p).symm.trans ((congrArg j e).trans (hι q)))
    exact Prod.ext (hri (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
  · refine Subset.antisymm (range_subset_iff.2 hin) fun w hw => ?_
    obtain ⟨⟨x, t⟩, hx, e⟩ := exists_roundMap_eq ((hint w).2 hw)
    obtain ⟨y, rfl⟩ : x ∈ range r := hrr.ge hx
    exact ⟨(y, t), h.injective ((hι (y, t)).trans e)⟩

variable (S u) in
/-- The points of the rounded piece, by the point of the surface and the relative height. -/
def roundSweep (q : S.carrier × ℝ) : (cylinder S).carrier :=
  CGP.cylinderPoint S ((2 + √(u q.1) * q.2) / 4) q.1

/-- The sweep is continuous. -/
theorem continuous_roundSweep (hu : Continuous u) : Continuous (roundSweep S u) := by
  refine (cylinderDiffeomorph S).symm.continuous.comp
    ((continuous_projIcc.comp ?_).prodMk continuous_fst)
  exact ((continuous_const.add ((hu.comp continuous_fst).sqrt.mul continuous_snd)).div_const 4)

/-- The height function on the sweep. -/
theorem roundHeight_roundSweep (h1 : ∀ x, u x ≤ 1) {q : S.carrier × ℝ} (h0 : 0 ≤ u q.1)
    (hq : |q.2| ≤ 1) : roundHeight S u (roundSweep S u q) = u q.1 * (1 - q.2 ^ 2) := by
  have h2 : √(u q.1) ≤ 1 := Real.sqrt_le_one.2 (h1 q.1)
  have h3 := Real.sqrt_nonneg (u q.1)
  rw [abs_le] at hq
  have h4 : (2 + √(u q.1) * q.2) / 4 ∈ Icc (0 : ℝ) 1 := by constructor <;> nlinarith
  rw [roundSweep, roundHeight_cylinderPoint h4]
  linear_combination -q.2 ^ 2 * Real.sq_sqrt h0

/-- The sweep fills the rounded piece. -/
theorem exists_roundSweep_eq {z : (cylinder S).carrier} (hz : 0 ≤ roundHeight S u z) :
    ∃ q : S.carrier × ℝ, 0 ≤ u q.1 ∧ |q.2| ≤ 1 ∧
      (roundHeight S u z = 0 → q.2 = 1 ∨ q.2 = -1) ∧ roundSweep S u q = z := by
  obtain ⟨t, ht, e⟩ := CGP.exists_eq_cylinderPoint S z
  set x := CGP.cylinderProj S z
  have hz' := hz
  rw [e, roundHeight_cylinderPoint ht] at hz'
  have hx : 0 ≤ u x := by nlinarith [sq_nonneg (4 * t - 2)]
  rcases hx.eq_or_lt with hx0 | hx0
  · have ht2 : 4 * t - 2 = 0 := by
      rw [← hx0] at hz'
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    refine ⟨(x, 1), hx, by simp, fun _ => Or.inl rfl, ?_⟩
    rw [e, roundSweep, ← hx0]
    congr 1
    simp only [Real.sqrt_zero]
    linarith
  · have h2 := Real.sqrt_pos.2 hx0
    have h3 : |4 * t - 2| ≤ √(u x) := Real.abs_le_sqrt (by linarith)
    refine ⟨(x, (4 * t - 2) / √(u x)), hx, ?_, fun h0 => ?_, ?_⟩
    · rw [abs_div, abs_of_pos h2, div_le_one h2]
      exact h3
    · rw [e, roundHeight_cylinderPoint ht] at h0
      rw [← mul_self_eq_one_iff, ← sq, div_pow, Real.sq_sqrt hx, div_eq_one_iff_eq hx0.ne']
      linarith
    · rw [e, roundSweep]
      congr 1
      field_simp
      ring

/-- **The rounded piece and its boundary are connected** when the surface `0 ≤ u` is connected and
has a boundary. -/
theorem connectedSpace_round (hu : Continuous u) (h1 : ∀ x, u x ≤ 1)
    (h : IsOutgoingRegion (cylinder S).orientation {z | 0 ≤ roundHeight S u z} H j)
    (hint : ∀ w, 0 < roundHeight S u (j w) ↔ w ∈ (𝓡∂ (2 + 1)).interior H.carrier)
    (hc : IsPreconnected {x | 0 ≤ u x}) (h0 : ∃ x, u x = 0) :
    ConnectedSpace H.carrier ∧ ConnectedSpace T.carrier := by
  obtain ⟨x₀, hx₀⟩ := h0
  have hsw := continuous_roundSweep hu
  have hj := h.isClosedEmbedding
  have hjpos : ∀ w, 0 ≤ roundHeight S u (j w) := fun w => h.range_eq.le (mem_range_self w)
  -- the boundary in the cylinder
  let b : T.carrier → (cylinder S).carrier := fun y => j (H.outCollar (halfLineMk 0, y))
  have hb : Continuous b := hj.continuous.comp (H.continuous_outCollar.comp
    (continuous_const.prodMk continuous_id))
  have hbi : Function.Injective b := fun y y' e =>
    (Prod.mk.inj (H.injective_outCollar (h.injective e))).2
  have hbe : Topology.IsClosedEmbedding b := hb.isClosedEmbedding hbi
  have hbr : range b = {z | roundHeight S u z = 0} := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      refine le_antisymm (not_lt.1 fun hp => ?_) (hjpos _)
      refine Set.disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary ((hint _).1 hp) ?_
      exact (IsOutgoingRegion.mem_outEnd_iff_isBoundaryPoint H _).1
        ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · intro hz
      obtain ⟨w, rfl⟩ : z ∈ range j := by
        rw [h.range_eq]
        exact hz.ge
      have hw : w ∈ H.outCollar '' {p | p.1.1 0 = 0} := by
        rw [IsOutgoingRegion.mem_outEnd_iff_isBoundaryPoint, ← ModelWithCorners.compl_interior]
        exact fun hi => ((hint w).2 hi).ne' hz
      obtain ⟨y, rfl⟩ := IsOutgoingRegion.exists_eq_outCollar_zero hw
      exact ⟨y, rfl⟩
  have hsheet : ∀ v : ℝ, IsPreconnected (roundSweep S u '' ({x | 0 ≤ u x} ×ˢ {v})) := fun v =>
    (hc.prod isPreconnected_singleton).image _ hsw.continuousOn
  have hzero : {z | roundHeight S u z = 0} = roundSweep S u '' ({x | 0 ≤ u x} ×ˢ {1}) ∪
      roundSweep S u '' ({x | 0 ≤ u x} ×ˢ {-1}) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, v⟩, hx, -, hv, rfl⟩ := exists_roundSweep_eq (u := u) (z := z) (Eq.ge hz)
      rcases hv hz with rfl | rfl
      · exact Or.inl ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩
      · exact Or.inr ⟨(x, -1), ⟨hx, rfl⟩, rfl⟩
    · rintro (⟨⟨x, v⟩, ⟨hx, rfl⟩, rfl⟩ | ⟨⟨x, v⟩, ⟨hx, rfl⟩, rfl⟩)
      · exact (roundHeight_roundSweep h1 hx (by simp)).trans (by simp)
      · exact (roundHeight_roundSweep h1 hx (by simp)).trans (by simp)
  have hT : IsPreconnected {z | roundHeight S u z = 0} := by
    rw [hzero]
    refine IsPreconnected.union (roundSweep S u (x₀, 1)) ⟨(x₀, 1), ⟨hx₀.ge, rfl⟩, rfl⟩
      ⟨(x₀, -1), ⟨hx₀.ge, rfl⟩, ?_⟩ (hsheet 1) (hsheet (-1))
    simp [roundSweep, hx₀]
  have hH : IsPreconnected {z | 0 ≤ roundHeight S u z} := by
    have h2 : {z | 0 ≤ roundHeight S u z} =
        roundSweep S u '' ({x | 0 ≤ u x} ×ˢ Icc (-1 : ℝ) 1) := by
      ext z
      constructor
      · intro hz
        obtain ⟨q, hx, hv, -, rfl⟩ := exists_roundSweep_eq hz
        exact ⟨q, ⟨hx, abs_le.1 hv⟩, rfl⟩
      · rintro ⟨q, ⟨hx, hv⟩, rfl⟩
        refine (mul_nonneg hx ?_).trans_eq (roundHeight_roundSweep h1 hx (abs_le.2 hv)).symm
        nlinarith [hv.1, hv.2]
    rw [h2]
    exact (hc.prod isPreconnected_Icc).image _ hsw.continuousOn
  have hne : {z : (cylinder S).carrier | roundHeight S u z = 0}.Nonempty :=
    ⟨roundSweep S u (x₀, 1), (roundHeight_roundSweep h1 hx₀.ge (by simp)).trans (by simp)⟩
  have hTn : Nonempty T.carrier := by
    obtain ⟨z, hz⟩ := hne
    rw [← hbr] at hz
    exact ⟨hz.choose⟩
  constructor
  · have : PreconnectedSpace H.carrier := ⟨by
      rw [← hj.isInducing.isPreconnected_image, image_univ, h.range_eq]
      exact hH⟩
    exact { toNonempty := hTn.map fun y => H.outCollar (halfLineMk 0, y) }
  · have : PreconnectedSpace T.carrier := ⟨by
      rw [← hbe.isInducing.isPreconnected_image, image_univ, hbr]
      exact hT⟩
    exact { toNonempty := hTn }

end FurtherNotions.ColouredCylinder
