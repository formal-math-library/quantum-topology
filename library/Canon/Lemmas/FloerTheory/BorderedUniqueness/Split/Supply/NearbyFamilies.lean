/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming

/-!
# Families near a given family over the triangle

Let a family over the triangle have the paths `P₀` at the vertices.  Adding to its deviation from
`i` the differences of the deviations of nearby paths and of the `P₀`, with weights that are one
at their vertices, gives families of the same corner size with the nearby paths at the vertices.
They tend to the given family, are tamed when the paths are near enough, and so families with
generic properties tend to it as well.

## Main results

* `FloerTheory.BorderedUniqueness.exists_seq_isTriangleFamily_tendsto`: families with given paths at
  the vertices tending to a given family.
* `FloerTheory.BorderedUniqueness.exists_seq_tendsto_triangleFamily`: such families in any dense
  sets.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.Scaling

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The deviation of a family, moved by the weighted differences of the deviations of two triples
of paths, read at the coordinates `σ`. -/
def movedDeviation (w σ : Fin 3 → ℂ → ℝ)
    (F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (P Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (z : ℂ) (x : SymmetricProductSpace S d) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  deviation (modelMap (F₀ z x)) + ∑ k, w k z •
    (deviation (modelMap (Q k (σ k z) x)) - deviation (modelMap (P k (σ k z) x)))

/-- The family with the moved deviation. -/
def movedFamily (w σ : Fin 3 → ℂ → ℝ)
    (F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (P Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
  fun z x => ofDeviation (E := Fin d → ℂ) (movedDeviation w σ F₀ P Q z x)

/-- The moved deviation in the chart at a point, in terms of the coefficients. -/
def movedChartDeviation (w σ : Fin 3 → ℂ → ℝ)
    (F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (P Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x₀ : SymmetricProductSpace S d) (q : ℂ × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  deviation (coefficients (fun _ => F₀ q.1) x₀ (0, q.2)) + ∑ k, w k q.1 •
    (deviation (coefficients (Q k) x₀ (σ k q.1, q.2)) -
      deviation (coefficients (P k) x₀ (σ k q.1, q.2)))

section Chart

variable {w σ : Fin 3 → ℂ → ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {P Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  (hσ01 : ∀ k, MapsTo (σ k) puncturedTriangle (Icc 0 1))
  (hF : ∀ z ∈ puncturedTriangle,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F₀ z)
  (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k))
  (hQ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Q k))

include hV hg in
/-- In a chart a nearly symmetric structure keeps `J + i` invertible. -/
theorem isUnit_coefficients_add_mulI
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {r : ℝ}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J r)
    (x₀ : SymmetricProductSpace S d) {y : Fin d → ℂ}
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    IsUnit (coefficients J x₀ (r, y) + mulI (Fin d → ℂ)) := by
  obtain ⟨u, hcomm, hcoef⟩ := exists_chartUnit x₀ hy
  rw [hcoef J r, ← conj_mulI u hcomm, ← add_mul, ← mul_add]
  exact (u.isUnit.mul (isUnit_add_mulI_of_nearlySymmetric hV hg hJ _).2).mul u⁻¹.isUnit

include hV hg hσ01 hF hP hQ in
/-- The moved deviation in a chart is conjugate to the moved deviation. -/
theorem exists_conj_movedChartDeviation (x₀ : SymmetricProductSpace S d) {q : ℂ × (Fin d → ℂ)}
    (hq : q ∈ FamilySpace.familyDomain (Fin d → ℂ) x₀) :
    ∃ u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ,
      movedChartDeviation w σ F₀ P Q x₀ q = (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) *
        movedDeviation w σ F₀ P Q q.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2) *
          (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∧
      (IsUnit (1 + movedChartDeviation w σ F₀ P Q x₀ q) ↔
        IsUnit (1 + movedDeviation w σ F₀ P Q q.1
          ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2))) ∧
      (IsUnit (1 + movedDeviation w σ F₀ P Q q.1
          ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2)) →
        FamilySpace.familyCoefficients (movedFamily w σ F₀ P Q) x₀ q =
          ofDeviation (movedChartDeviation w σ F₀ P Q x₀ q)) := by
  obtain ⟨z, y⟩ := q
  obtain ⟨hz, hy⟩ := hq
  obtain ⟨u, hcomm, hcoef⟩ := exists_chartUnit x₀ hy
  set x := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y
  have hdev : ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (r : ℝ),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (fun _ => J r) →
      deviation (coefficients J x₀ (r, y)) = (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) *
        deviation (modelMap (J r x)) * (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := fun J r hJ => by
    rw [hcoef J r]
    exact deviation_conj u hcomm (isUnit_add_mulI_of_nearlySymmetric hV hg hJ x).2
  have heq : movedChartDeviation w σ F₀ P Q x₀ (z, y) =
      (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * movedDeviation w σ F₀ P Q z x *
        (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
    simp only [movedChartDeviation, movedDeviation, mul_add, add_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine congr_arg₂ (· + ·) (hdev (fun _ => F₀ z) 0 (hF z hz))
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [hdev _ _ (isNearlySymmetricPathFor_const (hQ k) (hσ01 k hz)),
      hdev _ _ (isNearlySymmetricPathFor_const (hP k) (hσ01 k hz)),
      mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  have hone : 1 + (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * movedDeviation w σ F₀ P Q z x *
      (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) *
        (1 + movedDeviation w σ F₀ P Q z x) * (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
    rw [mul_add, add_mul, mul_one, u.mul_inv]
  refine ⟨u, heq, by rw [heq, hone, Units.isUnit_mul_units, Units.isUnit_units_mul],
    fun hu => ?_⟩
  rw [heq, ofDeviation_conj u hcomm hu]
  exact hcoef (fun _ => movedFamily w σ F₀ P Q z) 0

include hV hg hσ01 in
/-- The moved deviation in a chart is smooth. -/
theorem contDiffOn_movedChartDeviation (hws : ∀ k, ContDiffOn ℝ ∞ (w k) puncturedTriangle)
    (hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) puncturedTriangle)
    (hF : ∀ z ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F₀ z)
    (hF₀s : ∀ x, ContDiffOn ℝ ∞ (FamilySpace.familyCoefficients F₀ x)
      (FamilySpace.familyDomain (Fin d → ℂ) x))
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k))
    (hQ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Q k))
    (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞ (movedChartDeviation w σ F₀ P Q x₀)
      (FamilySpace.familyDomain (Fin d → ℂ) x₀) := by
  have hpath : ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J → ∀ k,
      ContDiffOn ℝ ∞ (fun q : ℂ × (Fin d → ℂ) =>
        deviation (coefficients J x₀ (σ k q.1, q.2)))
        (FamilySpace.familyDomain (Fin d → ℂ) x₀) := fun J hJ k q hq => by
    have hφ : ContDiffOn ℝ ∞ (fun r : ℂ × (Fin d → ℂ) => (σ k r.1, r.2))
        (FamilySpace.familyDomain (Fin d → ℂ) x₀) :=
      ((hσ k).comp contDiff_fst.contDiffOn fun r hr => hr.1).prodMk contDiff_snd.contDiffOn
    exact (contDiffAt_deviation (isUnit_coefficients_add_mulI hV hg
      (isNearlySymmetricPathFor_const hJ (hσ01 k hq.1)) x₀ hq.2)).comp_contDiffWithinAt
      (f := fun r : ℂ × (Fin d → ℂ) => coefficients J x₀ (σ k r.1, r.2)) q
      (((contDiffOn_coefficients hJ.1.2 x₀).comp hφ fun r hr => ⟨hσ01 k hr.1, hr.2⟩) q hq)
  refine ContDiffOn.add (fun q hq => ?_) (ContDiffOn.sum fun k _ =>
    ((hws k).comp contDiff_fst.contDiffOn fun r hr => hr.1).smul
      ((hpath _ (hQ k) k).sub (hpath _ (hP k) k)))
  exact (contDiffAt_deviation (isUnit_coefficients_add_mulI (J := fun _ => F₀ q.1) hV hg
    (hF q.1 hq.1) x₀ hq.2)).comp_contDiffWithinAt q (hF₀s x₀ q hq)

include hV hg hF in
/-- Moved by nothing, the family is the given one. -/
theorem movedDeviation_self (z : ℂ) (hz : z ∈ puncturedTriangle)
    (x : SymmetricProductSpace S d) :
    IsUnit (1 + movedDeviation w σ F₀ P P z x) ∧
      movedFamily w σ F₀ P P z x = F₀ z x := by
  obtain ⟨hsq, hu⟩ := isUnit_add_mulI_of_nearlySymmetric hV hg (hF z hz) x
  have h : movedDeviation w σ F₀ P P z x = deviation (modelMap (F₀ z x)) := by
    simp [movedDeviation]
  refine ⟨h ▸ isUnit_one_add_deviation hu, ?_⟩
  show ofDeviation (movedDeviation w σ F₀ P P z x) = _
  rw [h, ofDeviation_deviation hsq hu]

include hV hg hQ hσ01 in
/-- Where one weight is one and the given family is that path, the moved family is the new
path. -/
theorem movedDeviation_vertex {z : ℂ} (hz : z ∈ puncturedTriangle) {k : Fin 3}
    (h1 : w k z = 1) (h0 : ∀ j, j ≠ k → w j z = 0) (hF₀ : F₀ z = P k (σ k z))
    (x : SymmetricProductSpace S d) :
    IsUnit (1 + movedDeviation w σ F₀ P Q z x) ∧
      movedFamily w σ F₀ P Q z x = Q k (σ k z) x := by
  obtain ⟨hsq, hu⟩ := isUnit_add_mulI_of_nearlySymmetric hV hg
    (isNearlySymmetricPathFor_const (hQ k) (hσ01 k hz)) x
  have h : movedDeviation w σ F₀ P Q z x = deviation (modelMap (Q k (σ k z) x)) := by
    rw [movedDeviation, Finset.sum_eq_single k (fun j _ hj => by rw [h0 j hj, zero_smul])
      (fun h => absurd (Finset.mem_univ k) h), h1, one_smul, hF₀, add_sub_cancel]
  refine ⟨h ▸ isUnit_one_add_deviation hu, ?_⟩
  show ofDeviation (movedDeviation w σ F₀ P Q z x) = _
  rw [h, ofDeviation_deviation hsq hu]

include hσ01 hF hP hQ in
/-- On `V` the moved family is `i`. -/
theorem movedFamily_of_mem {z : ℂ} (hz : z ∈ puncturedTriangle)
    {x : SymmetricProductSpace S d} (hx : x ∈ V) :
    movedFamily w σ F₀ P Q z x = mulI (Fin d → ℂ) := by
  have hzero : ∀ (J : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ v, J x v = Complex.I • v) → deviation (J x) = 0 := fun J h => by
    rw [show J x = mulI (Fin d → ℂ) from ContinuousLinearMap.ext h, deviation_mulI]
  show ofDeviation (movedDeviation w σ F₀ P Q z x) = _
  have h0 : deviation (modelMap (F₀ z x)) = 0 :=
    hzero (fun x => modelMap (F₀ z x)) ((hF z hz).2.1 0 (left_mem_Icc.2 zero_le_one) x hx)
  have hk : ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (k : Fin 3),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J →
      deviation (modelMap (J (σ k z) x)) = 0 := fun J k hJ =>
    hzero (fun x => modelMap (J (σ k z) x)) (hJ.2.1 _ (hσ01 k hz) x hx)
  simp [movedDeviation, h0, hk _ _ (hP _), hk _ _ (hQ _), ofDeviation_zero]

end Chart

/-- Taming on a compact part of the punctured triangle is open among smooth families of almost
complex structures. -/
theorem eventually_tamed [CompactSpace S] (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {C : Set ℂ} (hC : IsCompact C) (hCs : C ⊆ puncturedTriangle)
    {F₀ : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)}
    (hn : ∀ z ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F₀ z)
    (hF₀ : F₀ ∈ FamilySpace.smoothFamilies (Fin d → ℂ) fun _ => structureValues V 0) :
    ∀ᶠ J : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) in
      𝓝[FamilySpace.smoothFamilies (Fin d → ℂ) fun _ => structureValues V 0] F₀,
      ∀ z ∈ C, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J z := by
  set A := FamilySpace.smoothFamilies (Fin d → ℂ) fun _ : ℂ =>
    structureValues (S := S) (d := d) V 0 with hA
  rw [nhdsWithin_eq_map_subtype_coe hF₀]
  have hCc : IsCompact (Subtype.val ⁻¹' C : Set puncturedTriangle) :=
    Topology.IsEmbedding.subtypeVal.isCompact_preimage' hC (by rw [Subtype.range_coe]; exact hCs)
  have hK := hCc.prod
    (hVo.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact
  have hc := FamilySpace.continuous_action (Q := A) fun J hJ => hJ.1
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := (⟨F₀, hF₀⟩ : A))
    (P := fun (J : A) (e : puncturedTriangle × (Fin d → S)) => ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk e.2 w =
        J.1 e.1 (SymmetricProductSpace.mk e.2)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk e.2 v) →
      0 < ∑ k, g.inner (e.2 k) (Complex.I * v k) (w k)) fun e he => by
    obtain ⟨D, hD, hev⟩ := exists_eventually_sum_sq_le_taming g
      (J := fun l : A × puncturedTriangle => l.1.1 l.2) hc (l₀ := (⟨F₀, hF₀⟩, e.1))
      (not_not.1 fun h => he.2 (hV ⟨e.2, h, rfl⟩))
      fun v w hv hw => (hn e.1 e.1.2).2.2 0 (left_mem_Icc.2 zero_le_one) e.2 he.2 v w hv hw
    have hcont : Continuous fun l : A × (puncturedTriangle × (Fin d → S)) =>
        ((l.1, l.2.1), l.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    filter_upwards [(hcont.continuousAt (x := ((⟨F₀, hF₀⟩ : A), e))).eventually hev]
      with l hl v w hv hw
    have hsum : 0 < ∑ k, (g.inner (l.2.2 k) (v k) (v k) + g.inner (l.2.2 k) (w k) (w k)) := by
      rw [Finset.sum_add_distrib]
      refine add_pos_of_pos_of_nonneg (sum_inner_self_pos g l.2.2 hv) ?_
      rcases eq_or_ne w 0 with rfl | hw0
      · exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (l.2.2 k) (0 : ℂ))).ge
      · exact (sum_inner_self_pos g l.2.2 hw0).le
    exact pos_of_mul_pos_right (hsum.trans_le (hl v w hw)) hD.le
  refine eventually_map.2 (hev.mono fun J hJ z hz => ?_)
  have hz' := hCs hz
  exact ⟨⟨fun _ _ x v => ((J.2.2 z hz' x) v).1,
      (Scaling.contMDiffOn_of_coefficients_param J.2.1).comp
        (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hz', mem_univ _⟩⟩,
    fun _ _ x hx v => ((J.2.2 z hz' x) v).2 hx,
    fun _ _ p hp v w hv hw => hJ (⟨z, hz'⟩, p) ⟨hz, hp⟩ v w hv hw⟩

variable [CompactSpace S]

/-- **Families with given paths near a given family.**  For paths that tend to the paths at the
vertices of a family over the triangle there are families of its corner size with those paths
that tend to it. -/
theorem exists_seq_isTriangleFamily_tendsto
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    (hT : 1 ≤ T) {F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P₀ k))
    (hF₀ : IsTriangleFamily a b c B V g (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (P₀ k))) :
    ∃ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ n, ∀ x, ContDiffOn ℝ ∞ (FamilySpace.familyCoefficients (L n) x)
        (FamilySpace.familyDomain (Fin d → ℂ) x)) ∧
      (∀ᶠ n in atTop, IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) T (L n)) ∧
      Tendsto L atTop (𝓝 F₀) := by
  classical
  have hV := hdab.2.2.2.1
  have hg := hdab.2.2.2.2.2.2
  obtain ⟨w, σ, hws, -, -, hσ, hσ01, hend⟩ := exists_vertex_weights
  obtain ⟨⟨hF₀s, hF₀v⟩, hF⟩ := (isTriangleFamily_iff hdab hdbc).1 hF₀
  set D : Set ℂ := puncturedTriangle
  set C : Set ℂ := Metric.closedBall (0 : ℂ) 1 \
    (incomingEnd T ∪ (Complex.I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T) with hC
  let μ := fun n => movedDeviation w σ F₀ P₀ (J n)
  let μc := fun n => movedChartDeviation w σ F₀ P₀ (J n)
  -- on each end the moved families are the given paths
  have hends : ∀ n, ∀ z ∈ D, ∀ x,
      (z ∈ incomingEnd T → IsUnit (1 + μ n z x) ∧
        movedFamily w σ F₀ P₀ (J n) z x = J n 0 (stripCoordinate z) x) ∧
      (Complex.I * z ∈ incomingEnd T → IsUnit (1 + μ n z x) ∧
        movedFamily w σ F₀ P₀ (J n) z x = J n 1 (stripCoordinate (Complex.I * z)) x) ∧
      (z ∈ outgoingEnd T → IsUnit (1 + μ n z x) ∧
        movedFamily w σ F₀ P₀ (J n) z x = J n 2 (stripCoordinate z) x) := by
    refine fun n z hz x => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).1 h
      rw [← e]
      exact movedDeviation_vertex hV hg hσ01 (hJ n) hz h1 h0
        ((hF₀.2.2.1 z hz h).trans (congrArg _ e.symm)) x
    · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).2.1 h
      rw [← e]
      exact movedDeviation_vertex hV hg hσ01 (hJ n) hz h1 h0
        ((hF₀.2.2.2.1 z hz h).trans (congrArg _ e.symm)) x
    · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).2.2 h
      rw [← e]
      exact movedDeviation_vertex hV hg hσ01 (hJ n) hz h1 h0
        ((hF₀.2.2.2.2 z hz h).trans (congrArg _ e.symm)) x
  have hsplit : ∀ z ∈ D, z ∈ C ∨ z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨
      z ∈ outgoingEnd T := fun z hz => by
    by_contra h
    push Not at h
    exact h.1 ⟨hz.1, by simp [h.2.1, h.2.2.1, h.2.2.2]⟩
  -- the moved deviations tend to the deviation of the given family with all derivatives
  have hlimμ : ∀ x₀, ∀ q ∈ FamilySpace.familyDomain (Fin d → ℂ) x₀, ∀ i : ℕ,
      Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) => iteratedFDerivWithin ℝ i (μc p.1 x₀)
          (FamilySpace.familyDomain (Fin d → ℂ) x₀) p.2)
        (atTop ×ˢ 𝓝[FamilySpace.familyDomain (Fin d → ℂ) x₀] q)
        (𝓝 (iteratedFDerivWithin ℝ i (movedChartDeviation w σ F₀ P₀ P₀ x₀)
          (FamilySpace.familyDomain (Fin d → ℂ) x₀) q)) := by
    intro x₀ q hq i
    set s := FamilySpace.familyDomain (Fin d → ℂ) x₀
    set t := PathSpace.chartDomain (Fin d → ℂ) x₀
    have hy : IsOpen (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := isOpen_extChartAt_target x₀
    have hsu : UniqueDiffOn ℝ s :=
      FamilySpace.uniqueDiffOn_puncturedTriangle.prod hy.uniqueDiffOn
    have htu : UniqueDiffOn ℝ t := (uniqueDiffOn_Icc zero_lt_one).prod hy.uniqueDiffOn
    set U : Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := {M | IsUnit (M + mulI (Fin d → ℂ))}
    have hU : UniqueDiffOn ℝ U :=
      (Units.isOpen.preimage (continuous_id.add continuous_const)).uniqueDiffOn
    have hdev : ContDiffOn ℝ ∞ (deviation (E := Fin d → ℂ)) U := fun M hM =>
      (contDiffAt_deviation hM).contDiffWithinAt
    have hlin : ContDiffOn ℝ ∞
        (fun r : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
          r.1 • (r.2.1 - r.2.2)) univ :=
      (contDiff_fst.smul (contDiff_snd.fst.sub contDiff_snd.snd)).contDiffOn
    have hadd : ContDiffOn ℝ ∞
        (fun r : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
          r.1 + r.2) univ := (contDiff_fst.add contDiff_snd).contDiffOn
    let φ : Fin 3 → ℂ × (Fin d → ℂ) → ℝ × (Fin d → ℂ) := fun k r => (σ k r.1, r.2)
    have hφ : ∀ k, ContDiffOn ℝ ∞ (φ k) s := fun k =>
      ((hσ k).comp contDiff_fst.contDiffOn fun r hr => hr.1).prodMk contDiff_snd.contDiffOn
    have hφm : ∀ k, MapsTo (φ k) s t := fun k r hr => ⟨hσ01 k hr.1, hr.2⟩
    have hwt : ∀ k, ContDiffOn ℝ ∞ (fun r : ℂ × (Fin d → ℂ) => w k r.1) s := fun k =>
      (hws k).comp contDiff_fst.contDiffOn fun r hr => hr.1
    have hpath : ∀ P, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P →
        ContDiffOn ℝ ∞ (coefficients P x₀) t := fun P hP => contDiffOn_coefficients hP.1.2 x₀
    have hmem : ∀ P, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P → ∀ k,
        MapsTo (coefficients P x₀ ∘ φ k) s U := fun P hP k r hr =>
      isUnit_coefficients_add_mulI hV hg
        (isNearlySymmetricPathFor_const hP (hσ01 k hr.1)) x₀ hr.2
    have hcoef : ∀ P, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P → ∀ k,
        ContDiffOn ℝ ∞ (coefficients P x₀ ∘ φ k) s := fun P hP k =>
      (hpath P hP).comp (hφ k) (hφm k)
    have hd : ∀ P, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P → ∀ k,
        ContDiffOn ℝ ∞ (fun r => deviation (coefficients P x₀ (φ k r))) s := fun P hP k =>
      hdev.comp (hcoef P hP k) (hmem P hP k)
    have hfix : ContDiffOn ℝ ∞ (fun r => deviation (FamilySpace.familyCoefficients F₀ x₀ r)) s :=
      hdev.comp (hF₀s x₀) fun r hr =>
        isUnit_coefficients_add_mulI (J := fun _ => F₀ r.1) hV hg (hF r.1 hr.1) x₀ hr.2
    have h1 : ∀ k j, Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) => iteratedFDerivWithin ℝ j
        (coefficients (J p.1 k) x₀ ∘ φ k) s p.2) (atTop ×ˢ 𝓝[s] q)
        (𝓝 (iteratedFDerivWithin ℝ j (coefficients (P₀ k) x₀ ∘ φ k) s q)) := by
      intro k j
      refine tendsto_iteratedFDerivWithin_comp hsu htu (fun _ => hφ k) (hφ k)
        (fun n => hpath _ (hJ n k)) (hpath _ (hP₀ k)) (fun _ => hφm k) (hφm k) hq
        (tendsto_iteratedFDerivWithin_self hsu (hφ k) hq) (fun m => ?_) j
      obtain ⟨ρ, hρ, hρT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hy.mem_nhds hq.2)
      have hnb : Icc (0 : ℝ) 1 ×ˢ Metric.closedBall q.2 ρ ∈ 𝓝[t] φ k q := by
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds q.2 hρ))
      exact tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hnb
        ((hpath _ (hP₀ k)).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) htu _
          (hφm k hq))
        (PathSpace.tendsto_nhds_iff.1 (hlim k) x₀ m _
          (isCompact_Icc.prod (isCompact_closedBall _ _)) (prod_mono Subset.rfl hρT))
    have h2 : ∀ k j, Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) => iteratedFDerivWithin ℝ j
        (fun r => deviation (coefficients (J p.1 k) x₀ (φ k r))) s p.2) (atTop ×ˢ 𝓝[s] q)
        (𝓝 (iteratedFDerivWithin ℝ j
          (fun r => deviation (coefficients (P₀ k) x₀ (φ k r))) s q)) := fun k =>
      tendsto_iteratedFDerivWithin_comp hsu hU (fun n => hcoef _ (hJ n k) k)
        (hcoef _ (hP₀ k) k) (fun _ => hdev) hdev (fun n => hmem _ (hJ n k) k)
        (hmem _ (hP₀ k) k) hq (h1 k)
        (tendsto_iteratedFDerivWithin_self hU hdev (hmem _ (hP₀ k) k hq))
    have h3 : ∀ k j, Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) => iteratedFDerivWithin ℝ j
        (fun r => w k r.1 • (deviation (coefficients (J p.1 k) x₀ (φ k r)) -
          deviation (coefficients (P₀ k) x₀ (φ k r)))) s p.2) (atTop ×ˢ 𝓝[s] q)
        (𝓝 (iteratedFDerivWithin ℝ j
          (fun r => w k r.1 • (deviation (coefficients (P₀ k) x₀ (φ k r)) -
            deviation (coefficients (P₀ k) x₀ (φ k r)))) s q)) := fun k =>
      tendsto_iteratedFDerivWithin_comp (t := univ)
        (g := fun _ => fun r : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
          ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => r.1 • (r.2.1 - r.2.2)) hsu uniqueDiffOn_univ
        (fun n => (hwt k).prodMk ((hd _ (hJ n k) k).prodMk (hd _ (hP₀ k) k)))
        ((hwt k).prodMk ((hd _ (hP₀ k) k).prodMk (hd _ (hP₀ k) k))) (fun _ => hlin) hlin
        (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _) hq
        (fun m => tendsto_iteratedFDerivWithin_prodMk hsu (fun _ => hwt k) (hwt k)
          (fun n => (hd _ (hJ n k) k).prodMk (hd _ (hP₀ k) k))
          ((hd _ (hP₀ k) k).prodMk (hd _ (hP₀ k) k)) hq
          (tendsto_iteratedFDerivWithin_self hsu (hwt k) hq m)
          (tendsto_iteratedFDerivWithin_prodMk hsu (fun n => hd _ (hJ n k) k)
            (hd _ (hP₀ k) k) (fun _ => hd _ (hP₀ k) k) (hd _ (hP₀ k) k) hq (h2 k m)
            (tendsto_iteratedFDerivWithin_self hsu (hd _ (hP₀ k) k) hq m)))
        (tendsto_iteratedFDerivWithin_self uniqueDiffOn_univ hlin (mem_univ _))
    have hterm : ∀ P, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P → ∀ k,
        ContDiffOn ℝ ∞ (fun r => w k r.1 • (deviation (coefficients P x₀ (φ k r)) -
          deviation (coefficients (P₀ k) x₀ (φ k r)))) s := fun P hP k =>
      (hwt k).smul ((hd P hP k).sub (hd _ (hP₀ k) k))
    have hsum := fun n => ContDiffOn.sum (s := Finset.univ) fun k _ => hterm _ (hJ n k) k
    have hsum₀ := ContDiffOn.sum (s := Finset.univ) fun k _ => hterm _ (hP₀ k) k
    exact tendsto_iteratedFDerivWithin_comp (t := univ)
      (g := fun _ => fun r : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => r.1 + r.2) hsu uniqueDiffOn_univ
      (fun n => hfix.prodMk (hsum n)) (hfix.prodMk hsum₀) (fun _ => hadd) hadd
      (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _) hq
      (fun m => tendsto_iteratedFDerivWithin_prodMk hsu (fun _ => hfix) hfix hsum hsum₀ hq
        (tendsto_iteratedFDerivWithin_self hsu hfix hq m)
        (tendsto_iteratedFDerivWithin_sum hsu Finset.univ
          (f := fun k n r => w k r.1 • (deviation (coefficients (J n k) x₀ (φ k r)) -
            deviation (coefficients (P₀ k) x₀ (φ k r))))
          (fun k n => hterm _ (hJ n k) k) (fun k => hterm _ (hP₀ k) k) hq
          fun k _ => h3 k m))
      (tendsto_iteratedFDerivWithin_self uniqueDiffOn_univ hadd (mem_univ _)) i
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  -- eventually the moved deviations leave `1 + μ` invertible everywhere
  have hunit : ∀ᶠ n in atTop, ∀ z ∈ D, ∀ x, IsUnit (1 + μ n z x) := by
    have hcore : ∀ᶠ n in atTop, ∀ e ∈ C ×ˢ (univ : Set (SymmetricProductSpace S d)),
        IsUnit (1 + μ n e.1 e.2) := by
      refine ((isCompact_sdiff_ends T).prod isCompact_univ).induction_on
        (p := fun t => ∀ᶠ n in atTop, ∀ e ∈ t, IsUnit (1 + μ n e.1 e.2)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun n e he => absurd he (notMem_empty e)
      · exact fun t t' htt h => h.mono fun n hn e he => hn e (htt he)
      · exact fun t t' h h' => (h.and h').mono fun n hn e he => he.elim (hn.1 e) (hn.2 e)
      rintro ⟨z₀, x₀⟩ ⟨hz₀C, -⟩
      have hz₀ : z₀ ∈ D := sdiff_ends_subset T hz₀C
      set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀
      have hq₀ : (z₀, φ x₀) ∈ FamilySpace.familyDomain (Fin d → ℂ) x₀ :=
        ⟨hz₀, mem_extChartAt_target x₀⟩
      have hval : Tendsto (fun p : ℕ × (ℂ × (Fin d → ℂ)) => μc p.1 x₀ p.2)
          (atTop ×ˢ 𝓝[FamilySpace.familyDomain (Fin d → ℂ) x₀] (z₀, φ x₀))
          (𝓝 (movedChartDeviation w σ F₀ P₀ P₀ x₀ (z₀, φ x₀))) := by
        have h := ((continuous_eval_const (F := ContinuousMultilinearMap ℝ
          (fun _ : Fin 0 => ℂ × (Fin d → ℂ)) ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) 0).tendsto _).comp
          (hlimμ x₀ (z₀, φ x₀) hq₀ 0)
        simpa [comp_def] using h
      obtain ⟨-, -, hiff₀, -⟩ :=
        exists_conj_movedChartDeviation (w := w) hV hg hσ01 hF hP₀ hP₀ x₀ hq₀
      have hev := hval.eventually ((Units.isOpen.preimage
        (continuous_const.add continuous_id)).mem_nhds
        (hiff₀.2 (movedDeviation_self hV hg hF z₀ hz₀ _).1))
      obtain ⟨A, hA, N, hN, hAN⟩ := eventually_prod_iff.1 hev
      refine ⟨{e | e.1 ∈ D ∧ e.2 ∈ φ.source ∧ N (e.1, φ e.2)}, ?_, hA.mono fun n hn e he => ?_⟩
      · have hcont : Tendsto (fun e : ℂ × SymmetricProductSpace S d => (e.1, φ e.2))
            (𝓝[C ×ˢ univ ∩ {e | e.2 ∈ φ.source}] (z₀, x₀))
            (𝓝[FamilySpace.familyDomain (Fin d → ℂ) x₀] (z₀, φ x₀)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((continuousAt_fst.prodMk
            ((continuousAt_extChartAt x₀).comp_of_eq continuousAt_snd rfl)).tendsto).mono_left
              nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with e he
          exact ⟨sdiff_ends_subset T he.1.1, φ.map_source he.2⟩
        have hsrc : {e : ℂ × SymmetricProductSpace S d | e.2 ∈ φ.source} ∈ 𝓝 (z₀, x₀) :=
          ((isOpen_extChartAt_source x₀).preimage continuous_snd).mem_nhds
            (mem_extChartAt_source x₀)
        rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hsrc)] at hcont
        filter_upwards [hcont.eventually hN, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds hsrc] with e he heC hes
        exact ⟨sdiff_ends_subset T heC.1, hes, he⟩
      · obtain ⟨hed, hes, heN⟩ := he
        obtain ⟨-, -, hiff, -⟩ := exists_conj_movedChartDeviation (w := w) hV hg hσ01 hF hP₀
          (hJ n) x₀ (q := (e.1, φ e.2)) ⟨hed, φ.map_source hes⟩
        have h := hiff.1 (hAN hn heN)
        rw [show (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm (e.1, φ e.2).2 = e.2 from
          φ.left_inv hes] at h
        exact h
    filter_upwards [hcore] with n hn z hz x
    rcases hsplit z hz with h | h | h | h
    · exact hn (z, x) ⟨h, mem_univ x⟩
    · exact ((hends n z hz x).1 h).1
    · exact ((hends n z hz x).2.1 h).1
    · exact ((hends n z hz x).2.2 h).1
  let good : ℕ → Prop := fun n => ∀ z ∈ D, ∀ x, IsUnit (1 + μ n z x)
  let Q : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun n => if good n then J n else P₀
  have hQ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Q n k) := fun n k => by
    by_cases h : good n <;> simp [Q, h, hJ n k, hP₀ k]
  have hQu : ∀ n, ∀ z ∈ D, ∀ x, IsUnit (1 + movedDeviation w σ F₀ P₀ (Q n) z x) := by
    intro n z hz x
    by_cases h : good n
    · simpa [Q, h] using h z hz x
    · simpa [Q, h] using (movedDeviation_self hV hg hF z hz x).1
  let L := fun n => movedFamily w σ F₀ P₀ (Q n)
  have hQev : ∀ᶠ n in atTop, Q n = J n := hunit.mono fun n hn => if_pos hn
  have hform : ∀ n x₀, ∀ q ∈ FamilySpace.familyDomain (Fin d → ℂ) x₀,
      IsUnit (1 + movedChartDeviation w σ F₀ P₀ (Q n) x₀ q) ∧
      FamilySpace.familyCoefficients (L n) x₀ q =
        ofDeviation (movedChartDeviation w σ F₀ P₀ (Q n) x₀ q) := fun n x₀ q hq => by
    obtain ⟨-, -, hiff, heq⟩ :=
      exists_conj_movedChartDeviation (w := w) hV hg hσ01 hF hP₀ (hQ n) x₀ hq
    exact ⟨hiff.2 (hQu n _ hq.1 _), heq (hQu n _ hq.1 _)⟩
  have hLs : ∀ n x₀, ContDiffOn ℝ ∞ (FamilySpace.familyCoefficients (L n) x₀)
      (FamilySpace.familyDomain (Fin d → ℂ) x₀) := fun n x₀ q hq =>
    ((contDiffAt_ofDeviation (hform n x₀ q hq).1).comp_contDiffWithinAt q
      (contDiffOn_movedChartDeviation hV hg hσ01 hws hσ hF hF₀s hP₀ (hQ n) x₀ q hq)).congr
      (fun r hr => (hform n x₀ r hr).2) (hform n x₀ q hq).2
  have hLlim : Tendsto L atTop (𝓝 F₀) := by
    refine FamilySpace.tendsto_nhds_iff.2 fun x₀ j K hK hKs => ?_
    set s := FamilySpace.familyDomain (Fin d → ℂ) x₀
    have hy : IsOpen (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := isOpen_extChartAt_target x₀
    have hsu : UniqueDiffOn ℝ s :=
      FamilySpace.uniqueDiffOn_puncturedTriangle.prod hy.uniqueDiffOn
    set U₁ : Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := {M | IsUnit (1 + M)}
    have hU₁ : UniqueDiffOn ℝ U₁ :=
      (Units.isOpen.preimage (continuous_const.add continuous_id)).uniqueDiffOn
    have hofd : ContDiffOn ℝ ∞ (ofDeviation (E := Fin d → ℂ)) U₁ := fun M hM =>
      (contDiffAt_ofDeviation hM).contDiffWithinAt
    have hform₀ : ∀ r ∈ s, movedChartDeviation w σ F₀ P₀ P₀ x₀ r ∈ U₁ ∧
        FamilySpace.familyCoefficients F₀ x₀ r =
          ofDeviation (movedChartDeviation w σ F₀ P₀ P₀ x₀ r) := fun r hr => by
      obtain ⟨-, -, hiff, heq⟩ :=
        exists_conj_movedChartDeviation (w := w) hV hg hσ01 hF hP₀ hP₀ x₀ hr
      obtain ⟨hu, -⟩ := movedDeviation_self (w := w) (σ := σ) (P := P₀) hV hg hF r.1 hr.1
        ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm r.2)
      refine ⟨hiff.2 hu, (heq hu) ▸ ?_⟩
      have hz : movedFamily w σ F₀ P₀ P₀ r.1 = F₀ r.1 :=
        funext fun x => (movedDeviation_self hV hg hF r.1 hr.1 x).2
      show coefficients (fun _ => F₀ r.1) x₀ (0, r.2) =
        coefficients (fun _ => movedFamily w σ F₀ P₀ P₀ r.1) x₀ (0, r.2)
      rw [hz]
    refine tendstoUniformlyOn_of_tendsto_prod_nhdsWithin hK hKs
      ((hF₀s x₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hsu)
      fun q hq => ?_
    have h3 := tendsto_iteratedFDerivWithin_comp (g := fun _ => ofDeviation (E := Fin d → ℂ))
      hsu hU₁ (fun n => contDiffOn_movedChartDeviation hV hg hσ01 hws hσ hF hF₀s hP₀ (hQ n) x₀)
      (contDiffOn_movedChartDeviation hV hg hσ01 hws hσ hF hF₀s hP₀ hP₀ x₀)
      (fun _ => hofd) hofd (fun n r hr => (hform n x₀ r hr).1) (fun r hr => (hform₀ r hr).1)
      (hKs hq) (fun m => (hlimμ x₀ q (hKs hq) m).congr' ?_)
      (tendsto_iteratedFDerivWithin_self hU₁ hofd (hform₀ q (hKs hq)).1) j
    · rw [iteratedFDerivWithin_congr (fun r hr => (hform₀ r hr).2) (hKs hq) j]
      refine h3.congr' ?_
      filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp
      exact (iteratedFDerivWithin_congr (fun r hr => (hform p.1 x₀ r hr).2) hp _).symm
    · filter_upwards [tendsto_fst.eventually hQev] with p hp
      simp only [μc, hp, s]
  refine ⟨L, hLs, ?_, hLlim⟩
  have hvals : ∀ n, L n ∈ FamilySpace.smoothFamilies (Fin d → ℂ) fun _ => structureValues V 0 :=
    fun n => ⟨hLs n, fun z hz x v => ⟨ContinuousLinearMap.ext_iff.1
      (ofDeviation_mul_self (hQu n z hz x)) v, fun hx =>
        ContinuousLinearMap.ext_iff.1 (movedFamily_of_mem hσ01 hF hP₀ (hQ n) hz hx) v⟩⟩
  have htame := eventually_tamed (F₀ := F₀) (g := g) hdab.2.2.1 hV (isCompact_sdiff_ends T)
    (sdiff_ends_subset T) hF ⟨hF₀s, fun z hz x => (hF₀v z hz x).1⟩
  have hT' : ∀ᶠ n in atTop, ∀ z ∈ C,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => L n z :=
    (tendsto_nhdsWithin_iff.2 ⟨hLlim, Eventually.of_forall hvals⟩).eventually htame
  filter_upwards [hQev, hT'] with n hn htn
  have hL : ∀ z x, L n z x = movedFamily w σ F₀ P₀ (J n) z x := fun z x => by simp only [L, hn]
  refine (isTriangleFamily_iff hdab hdbc).2 ⟨⟨hLs n, fun z hz x => ⟨(hvals n).2 z hz x, ?_⟩⟩, ?_⟩
  · exact ⟨fun h => (hL z x).trans ((hends n z hz x).1 h).2,
      fun h => (hL z x).trans ((hends n z hz x).2.1 h).2,
      fun h => (hL z x).trans ((hends n z hz x).2.2 h).2⟩
  intro z hz
  have hend' : ∀ k : Fin 3, ∀ r ∈ Icc (0 : ℝ) 1, (∀ x, L n z x = J n k r x) →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => L n z :=
    fun k r hr h => by
      rw [show L n z = J n k r from funext h]
      exact isNearlySymmetricPathFor_const (hJ n k) hr
  rcases hsplit z hz with h | h | h | h
  · exact htn z h
  · refine hend' 0 (stripCoordinate z) ?_ fun x => (hL z x).trans ((hends n z hz x).1 h).2
    exact ((hend T hT z hz).1 h).2.2 ▸ hσ01 0 hz
  · refine hend' 1 (stripCoordinate (Complex.I * z)) ?_ fun x =>
      (hL z x).trans ((hends n z hz x).2.1 h).2
    exact ((hend T hT z hz).2.1 h).2.2 ▸ hσ01 1 hz
  · refine hend' 2 (stripCoordinate z) ?_ fun x => (hL z x).trans ((hends n z hz x).2.2 h).2
    exact ((hend T hT z hz).2.2 h).2.2 ▸ hσ01 2 hz

/-- **Generic families near a given family.**  For paths that tend to the paths at the vertices
of a family over the triangle, families with generic properties and of its corner size tend
to it. -/
theorem exists_seq_tendsto_triangleFamily
    (hdab : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (hdbc : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g)
    {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    (hT : 1 ≤ T) {F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P₀ k))
    (hF₀ : IsTriangleFamily a b c B V g (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (P₀ k)))
    {P : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}
    (hP : ∀ n, HoldsForGenericTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) (P n)) :
    ∃ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ᶠ n in atTop, IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) T (K n) ∧ P n (K n)) ∧
      Tendsto (β := EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) K atTop
        (𝓝 F₀) := by
  obtain ⟨L, hLs, hLf, hLlim⟩ :=
    exists_seq_isTriangleFamily_tendsto hdab hdbc hT hP₀ hF₀ hJ hlim
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  obtain ⟨t, r, hr, hcov⟩ := PathSpace.exists_finite_cover (E := Fin d → ℂ)
    (X := SymmetricProductSpace S d)
  let L₀ : SymmetricProductSpace S d → ℕ → Set (ℂ × (Fin d → ℂ)) := fun x i =>
    FamilySpace.triangleCore i ×ˢ
      Metric.closedBall (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) (r x)
  have hLc : ∀ x i, IsCompact (L₀ x i) := fun x i =>
    (FamilySpace.isCompact_triangleCore i).prod (isCompact_closedBall _ _)
  have hLm : ∀ x ∈ t, ∀ i, L₀ x i ⊆ FamilySpace.familyDomain (Fin d → ℂ) x := fun x hx i =>
    prod_mono (FamilySpace.triangleCore_subset i) (hr x hx)
  have hchoose : ∀ n, ∃ F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ x, ContDiffOn ℝ ∞ (FamilySpace.familyCoefficients F x)
        (FamilySpace.familyDomain (Fin d → ℂ) x)) ∧
      (IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) T (L n) →
        IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) T F ∧ P n F) ∧
      ∀ x ∈ t, ∀ i ≤ n, ∀ j ≤ n, ∀ p ∈ L₀ x i,
        dist (FamilySpace.familyDeriv (L n) x j p) (FamilySpace.familyDeriv F x j p) <
          1 / ((n : ℝ) + 1) := by
    intro n
    by_cases hL : IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) T (L n)
    swap
    · exact ⟨L n, hLs n, fun h => absurd h hL, fun x _ i _ j _ p _ => by
        rw [dist_self]; exact Nat.one_div_pos_of_nat⟩
    obtain ⟨-, G, -, hG, hPG⟩ := hP n T hT
    have hid : Tendsto (fun F : {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace S d) //
          IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) T F} => F.1)
        (𝓝 ⟨L n, hL⟩) (𝓝 (L n)) := continuous_subtype_val.continuousAt
    have hev : ∀ᶠ F : {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
          IsTriangleFamily a b c B V g (J n 0) (J n 1) (J n 2) T F} in 𝓝 ⟨L n, hL⟩,
        ∀ x ∈ t, ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), ∀ p ∈ L₀ x i,
          dist (FamilySpace.familyDeriv (L n) x j p) (FamilySpace.familyDeriv F.1 x j p) <
            1 / ((n : ℝ) + 1) :=
      t.eventually_all.2 fun x hx => (Finset.range (n + 1)).eventually_all.2 fun i _ =>
        (Finset.range (n + 1)).eventually_all.2 fun j _ =>
          FamilySpace.tendstoUniformlyOn_familyDeriv_iff.1
            (FamilySpace.tendsto_nhds_iff.1 hid x j _ (hLc x i) (hLm x hx i)) _
            Nat.one_div_pos_of_nat
    obtain ⟨F, hF, hFG⟩ := mem_closure_iff_nhds.1 (hG _) _ hev
    exact ⟨F.1, ((isTriangleFamily_iff hdab hdbc).1 F.2).1.1, fun _ => ⟨F.2, hPG F hFG⟩,
      fun x hx i hi j hj =>
        hF x hx i (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2 (by omega))⟩
  choose K hKs hK hKd using hchoose
  refine ⟨K, hLf.mono fun n hn => hK n hn, FamilySpace.tendsto_nhds_of_cover hcov hKs
    ((isTriangleFamily_iff hdab hdbc).1 hF₀).1.1
    fun x hx i j => FamilySpace.tendstoUniformlyOn_familyDeriv_iff.2 fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j,
    FamilySpace.tendstoUniformlyOn_familyDeriv_iff.1
      (FamilySpace.tendsto_nhds_iff.1 hLlim x j _ (hLc x i) (hLm x hx i)) (ε / 2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)]
    with n hi hj h1 h2 p hp
  calc dist (FamilySpace.familyDeriv F₀ x j p) (FamilySpace.familyDeriv (K n) x j p)
      ≤ dist (FamilySpace.familyDeriv F₀ x j p) (FamilySpace.familyDeriv (L n) x j p) +
          dist (FamilySpace.familyDeriv (L n) x j p) (FamilySpace.familyDeriv (K n) x j p) :=
        dist_triangle _ _ _
    _ < ε := by linarith [h1 p hp, hKd n x hx i hi j hj p hp]

end FloerTheory.BorderedUniqueness

end
