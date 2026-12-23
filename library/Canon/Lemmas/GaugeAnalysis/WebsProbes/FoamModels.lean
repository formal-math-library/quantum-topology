/-
Tetrahedral points are a third kind of point of a foam, and crossings of facets are none.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.GaugeAnalysis.WebsProbes.CreaseModel
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere
import Canon.Lemmas.InstantonFloer.Webs.Tetrahedron

/-!
# The three models of a foam are different, and there are no others

The derivative of a change of model is an invertible linear map between the two cones.  So a set
which spans three dimensions is no surface, one which spans four is no tetrahedral point, and one
with four directions of which no sum of two lies in it is no seam.

* `GaugeAnalysis.WebsProbes.hasFoamModel_tetrahedralCone`: the cone on the regular tetrahedron is
  neither a surface nor a seam at its apex, and is a point of a foam.
* `GaugeAnalysis.WebsProbes.not_hasFoamModel_doublePoint`: two facets crossing at a point.
* `GaugeAnalysis.WebsProbes.not_hasFoamModel_fourSheets`: four half-planes along a line.
-/

noncomputable section

namespace GaugeAnalysis.WebsProbes

open Set InstantonWeb
open InstantonWeb.FoamSphere (vec vec_zero vec_one vec_two)
open InstantonWeb.Tetrahedron
open scoped ContDiff

/-- Independent vectors of a cone are no more than the vectors spanning a cone on which it is
modelled at its apex: the derivative of the chart is injective. -/
theorem card_le_of_hasLocalModel {n m : ℕ} {X S : Set SpaceTime} (hX : IsClosed X)
    (hXc : ∀ r : ℝ, 0 < r → ∀ v ∈ X, r • v ∈ X) (hSc : ∀ r : ℝ, 0 < r → ∀ v ∈ S, r • v ∈ S)
    (h : HasLocalModel X 0 S) (x : Fin n → SpaceTime) (hx : ∀ i, x i ∈ X)
    (hli : LinearIndependent ℝ x) (y : Fin m → SpaceTime)
    (hS : S ⊆ Submodule.span ℝ (range y)) : n ≤ m := by
  obtain ⟨L, L', hL, -, h'⟩ := exists_linear_of_models (hasLocalModel_self X) h hX hXc hSc
  have hinj : Function.Injective L'.toLinearMap := LinearMap.injective_iff_surjective.2
    fun v => ⟨L v, hL v⟩
  have hmaps := h' _ (Submodule.span ℝ (range y)).closed_of_finiteDimensional
    (fun r _ v hv => Submodule.smul_mem _ r hv) hS
  have hsub : Submodule.span ℝ (range (L'.toLinearMap ∘ x)) ≤ Submodule.span ℝ (range y) :=
    Submodule.span_le.2 (range_subset_iff.2 fun i => hmaps (hx i))
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (range (L'.toLinearMap ∘ x))) :=
      (finrank_span_eq_card (hli.map' L'.toLinearMap (LinearMap.ker_eq_bot.2 hinj))).symm
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (range y)) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Fin m) := finrank_range_le_card y
    _ = m := Fintype.card_fin m

/-- A cone with three independent vectors in it is no surface at its apex. -/
theorem not_hasLocalModel_facet {X : Set SpaceTime} (hX : IsClosed X)
    (hXc : ∀ r : ℝ, 0 < r → ∀ v ∈ X, r • v ∈ X) {x : Fin 3 → SpaceTime} (hx : ∀ i, x i ∈ X)
    (hli : LinearIndependent ℝ x) : ¬ HasLocalModel X 0 facetModel := fun h => by
  refine absurd (card_le_of_hasLocalModel (S := facetModel) hX hXc
    (fun r _ v hv => ⟨by simp [hv.1], by simp [hv.2]⟩) h x hx hli
    ![((1 : ℝ), (0 : Space)), ((0 : ℝ), vec 1 0 0)] fun q hq => ?_) (by norm_num)
  have e : q = q.1 • ((1 : ℝ), (0 : Space)) + q.2 0 • ((0 : ℝ), vec 1 0 0) := by
    refine Prod.ext (by simp) ?_
    ext k
    fin_cases k <;> simp [hq.1, hq.2]
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- A cone with four independent vectors in it is no tetrahedral point at its apex, as that lies
in one space slice. -/
theorem not_hasLocalModel_tetrahedral {X : Set SpaceTime} (hX : IsClosed X)
    (hXc : ∀ r : ℝ, 0 < r → ∀ v ∈ X, r • v ∈ X) {x : Fin 4 → SpaceTime} (hx : ∀ i, x i ∈ X)
    (hli : LinearIndependent ℝ x) (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) :
    ¬ HasLocalModel X 0 (tetrahedralModel v mid) := fun h => by
  refine absurd (card_le_of_hasLocalModel (S := tetrahedralModel v mid) hX hXc ?_ h x hx hli
    ![((0 : ℝ), vec 1 0 0), ((0 : ℝ), vec 0 1 0), ((0 : ℝ), vec 0 0 1)] fun q hq => ?_)
    (by norm_num)
  · rintro r hr q ⟨h1, j, k, hjk, s, t, u, hs, ht, hu, e⟩
    exact ⟨by simp [h1], j, k, hjk, r * s, r * t, r * u, by positivity, by positivity,
      by positivity, by simp [e, smul_smul]⟩
  · have e : q = q.2 0 • ((0 : ℝ), vec 1 0 0) + q.2 1 • ((0 : ℝ), vec 0 1 0) +
        q.2 2 • ((0 : ℝ), vec 0 0 1) := by
      refine Prod.ext (by simp [hq.1]) ?_
      ext k
      fin_cases k <;> simp
    rw [e]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- Finitely many closed rays form a closed set. -/
theorem isClosed_finite_rays {n : ℕ} (d : Fin n → Space) (hd : ∀ i, d i ≠ 0) :
    IsClosed {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ q.2 = t • d i} := by
  have e : {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ q.2 = t • d i} =
      Prod.snd ⁻¹' ⋃ i, (fun t : ℝ => t • d i) '' Ici 0 := by
    ext q
    simp [eq_comm]
  rw [e]
  exact (isClosed_iUnion_of_finite fun i =>
    (isClosedEmbedding_smul_left (hd i)).isClosedMap _ isClosed_Ici).preimage continuous_snd

/-- Four directions in a closed cone of which no sum of two is in it, except two opposite ones,
do not fit on three half-planes with a common line. -/
theorem not_hasLocalModel_seam {X : Set SpaceTime} (hX : IsClosed X)
    (hXc : ∀ r : ℝ, 0 < r → ∀ v ∈ X, r • v ∈ X) {x : Fin 4 → SpaceTime} (hx : ∀ i, x i ∈ X)
    (hsum : ∀ i j, i ≠ j → x i + x j ∉ X ∨ (x j = -x i ∧ ∃ k, x i + x k ∉ X))
    {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0) : ¬ HasLocalModel X 0 (seamModel d) := fun h => by
  have hSc : ∀ r : ℝ, 0 < r → ∀ v ∈ seamModel d, r • v ∈ seamModel d :=
    fun r hr q ⟨i, t, ht, e⟩ => ⟨i, r * t, mul_nonneg hr.le ht, by simp [e, smul_smul]⟩
  obtain ⟨L, L', hL, hmap, h'⟩ := exists_linear_of_models (hasLocalModel_self X) h hX hXc hSc
  have hmaps := h' _ (isClosed_finite_rays d hd) hSc subset_rfl
  have hinj : Function.Injective L'.toLinearMap := LinearMap.injective_iff_surjective.2
    fun v => ⟨L v, hL v⟩
  have hR : ∀ v, L (L' v) = v := fun v => hinj (hL (L' v))
  have hback : ∀ v w, L' v + L' w ∈ seamModel d → v + w ∈ X := fun v w hvw => by
    simpa [hR] using hmap hvw
  choose i t ht hi using fun a => hmaps (hx a)
  obtain ⟨a, b, hab, hib⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  rcases hsum a b hab with hn | ⟨hneg, k, hk⟩
  · exact hn (hback _ _ ⟨i a, t a + t b, add_nonneg (ht a) (ht b), by
      simp [hi a, hi b, hib, add_smul]⟩)
  · have e : (t a + t b) • d (i a) = 0 := by
      have h1 : (L' (x a)).2 + (L' (x b)).2 = 0 := by simp [hneg]
      rwa [add_smul, ← hi a, hib, ← hi b]
    have h0 : t a = 0 := by
      have := (smul_eq_zero.1 e).resolve_right (hd _)
      linarith [ht a, ht b]
    exact hk (hback _ _ ⟨i k, t k, ht k, by simp [hi a, hi k, h0]⟩)

/-- Two planes of space-time meeting only in a point. -/
def doublePoint : Set SpaceTime := facetModel ∪ {q | q.1 = 0 ∧ q.2 0 = 0}

/-- Facets do not cross: two planes meeting in a point are no point of a foam. -/
theorem not_hasFoamModel_doublePoint : ¬ HasFoamModel doublePoint (0 : SpaceTime) := by
  have hc : ∀ k : Fin 3, Continuous fun q : SpaceTime => q.2 k :=
    fun k => (PiLp.continuous_apply 2 _ k).comp continuous_snd
  have hX : IsClosed doublePoint :=
    ((isClosed_eq (hc 1) continuous_const).inter (isClosed_eq (hc 2) continuous_const)).union
      ((isClosed_eq continuous_fst continuous_const).inter (isClosed_eq (hc 0) continuous_const))
  have hXc : ∀ r : ℝ, 0 < r → ∀ v ∈ doublePoint, r • v ∈ doublePoint := fun r _ v hv =>
    hv.imp (fun h => ⟨by simp [h.1], by simp [h.2]⟩) fun h => ⟨by simp [h.1], by simp [h.2]⟩
  rintro (h | ⟨d, hd, -, h⟩ | ⟨v, mid, -, h⟩)
  · refine not_hasLocalModel_facet hX hXc
      (x := ![((1 : ℝ), (0 : Space)), ((0 : ℝ), vec 1 0 0), ((0 : ℝ), vec 0 1 0)]) ?_ ?_ h
    · intro i
      fin_cases i <;> simp [doublePoint, facetModel]
    · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
      have e0 := congrArg Prod.fst hg
      have e1 := congrArg (fun q : SpaceTime => q.2 0) hg
      have e2 := congrArg (fun q : SpaceTime => q.2 1) hg
      simp [Fin.sum_univ_three] at e0 e1 e2
      fin_cases i <;> assumption
  · refine not_hasLocalModel_seam hX hXc
      (x := ![((1 : ℝ), (0 : Space)), (-1, 0), (0, vec 0 1 0), (0, vec 0 (-1) 0)]) ?_ ?_ hd h
    · intro i
      fin_cases i <;> simp [doublePoint, facetModel]
    · intro i j hij
      by_cases hp : i.1 / 2 = j.1 / 2
      · refine Or.inr ⟨?_, if i.1 / 2 = 0 then 2 else 0, ?_⟩ <;>
          fin_cases i <;> fin_cases j <;> simp [doublePoint, facetModel] at hij hp ⊢ <;>
          (ext k; fin_cases k <;> simp)
      · left
        fin_cases i <;> fin_cases j <;> simp [doublePoint, facetModel] at hij hp ⊢
  · refine not_hasLocalModel_tetrahedral hX hXc
      (x := ![((1 : ℝ), (0 : Space)), ((0 : ℝ), vec 1 0 0), ((0 : ℝ), vec 0 1 0),
        ((0 : ℝ), vec 0 0 1)]) ?_ ?_ v mid h
    · intro i
      fin_cases i <;> simp [doublePoint, facetModel]
    · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
      have e0 := congrArg Prod.fst hg
      have e1 := congrArg (fun q : SpaceTime => q.2 0) hg
      have e2 := congrArg (fun q : SpaceTime => q.2 1) hg
      have e3 := congrArg (fun q : SpaceTime => q.2 2) hg
      simp [Fin.sum_univ_four] at e0 e1 e2 e3
      fin_cases i <;> assumption

/-- Four directions in space of which every three are independent. -/
def sheet : Fin 4 → Space := ![vec 1 0 0, vec 0 1 0, vec 0 0 1, vec (-1) (-1) (-1)]

/-- Four half-planes along one line are no point of a foam. -/
theorem not_hasFoamModel_fourSheets :
    ¬ HasFoamModel {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ q.2 = t • sheet i} (0 : SpaceTime) := by
  have hne : ∀ i, sheet i ≠ 0 := fun i e => by
    have e0 := congrArg (fun y : Space => y 0 + 2 * y 1 + 4 * y 2) e
    fin_cases i <;> norm_num [sheet] at e0
  have hX := isClosed_finite_rays sheet hne
  have hXc : ∀ r : ℝ, 0 < r → ∀ v ∈ {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ q.2 = t • sheet i},
      r • v ∈ {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ q.2 = t • sheet i} :=
    fun r hr q ⟨i, t, ht, e⟩ => ⟨i, r * t, mul_nonneg hr.le ht, by simp [e, smul_smul]⟩
  have hmem : ∀ i, ((0 : ℝ), sheet i) ∈
      {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ q.2 = t • sheet i} :=
    fun i => ⟨i, 1, zero_le_one, (one_smul ℝ _).symm⟩
  have hT : ((1 : ℝ), (0 : Space)) ∈
      {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ q.2 = t • sheet i} :=
    ⟨0, 0, le_rfl, (zero_smul ℝ _).symm⟩
  have hli : LinearIndependent ℝ ![((1 : ℝ), (0 : Space)), ((0 : ℝ), sheet 0), ((0 : ℝ), sheet 1),
      ((0 : ℝ), sheet 2)] := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have e0 := congrArg Prod.fst hg
    have e1 := congrArg (fun q : SpaceTime => q.2 0) hg
    have e2 := congrArg (fun q : SpaceTime => q.2 1) hg
    have e3 := congrArg (fun q : SpaceTime => q.2 2) hg
    simp [Fin.sum_univ_four, sheet] at e0 e1 e2 e3
    fin_cases i <;> assumption
  rintro (h | ⟨d, hd, -, h⟩ | ⟨v, mid, -, h⟩)
  · refine not_hasLocalModel_facet hX hXc (x := ![((1 : ℝ), (0 : Space)), ((0 : ℝ), sheet 0),
      ((0 : ℝ), sheet 1)]) (fun i => ?_) ?_ h
    · fin_cases i
      exacts [hT, hmem 0, hmem 1]
    · convert hli.comp Fin.castSucc (Fin.castSucc_injective 3) using 1
      ext i <;> fin_cases i <;> simp
  · refine not_hasLocalModel_seam hX hXc (x := fun i => ((0 : ℝ), sheet i)) hmem
      (fun i j hij => Or.inl ?_) hd h
    rintro ⟨l, t, ht, e⟩
    have e0 := congrArg (fun y : Space => y 0) e
    have e1 := congrArg (fun y : Space => y 1) e
    have e2 := congrArg (fun y : Space => y 2) e
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [sheet] at e0 e1 e2 hij <;> linarith
  · refine not_hasLocalModel_tetrahedral hX hXc (fun i => ?_) hli v mid h
    fin_cases i
    exacts [hT, hmem 0, hmem 1, hmem 2]

/-- The cone on the regular tetrahedron is a point of a foam which lies neither on a facet nor on
a seam: tetrahedral points are a kind of their own. -/
theorem hasFoamModel_tetrahedralCone (hT : IsTetrahedralData corner middleArc) :
    HasFoamModel (tetrahedralModel corner middleArc) (0 : SpaceTime) ∧
      ¬ HasLocalModel (tetrahedralModel corner middleArc) 0 facetModel ∧
      ∀ d : Fin 3 → Space, (∀ i, d i ≠ 0) →
        ¬ HasLocalModel (tetrahedralModel corner middleArc) 0 (seamModel d) := by
  set X := tetrahedralModel corner middleArc with hXdef
  have hr : 0 < Real.sqrt 3 / 2 := by positivity
  -- a sector is spanned by its two ends
  have hmem : ∀ q : SpaceTime, q ∈ X ↔ q.1 = 0 ∧ ∃ j k : Fin 4, j < k ∧ ∃ s t : ℝ,
      0 ≤ s ∧ 0 ≤ t ∧ q.2 = s • corner j + t • corner k := by
    intro q
    refine and_congr_right fun _ => exists_congr fun j => exists_congr fun k =>
      and_congr_right fun hjk => ⟨?_, fun ⟨s, t, hs, ht, e⟩ =>
        ⟨s, t, 0, hs, ht, le_rfl, by simp [e]⟩⟩
    rintro ⟨s, t, u, hs, ht, hu, e⟩
    refine ⟨s + u * (Real.sqrt 3 / 2), t + u * (Real.sqrt 3 / 2), by positivity, by positivity, ?_⟩
    rw [e, middleArc, if_pos hjk]
    module
  have hX : IsClosed X := by
    have e : X = Prod.fst ⁻¹' {0} ∩ Prod.snd ⁻¹' ⋃ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
        (fun c : Fin 2 → ℝ => ∑ l, c l • ![corner p.1.1, corner p.1.2] l) '' {c | ∀ l, 0 ≤ c l} := by
      ext q
      rw [hmem]
      refine and_congr_right fun _ => ?_
      simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, Prod.exists, exists_prop]
      constructor
      · rintro ⟨j, k, hjk, s, t, hs, ht, e⟩
        exact ⟨j, k, hjk, ![s, t], fun l => by fin_cases l <;> simpa,
          by simp [Fin.sum_univ_two, e]⟩
      · rintro ⟨j, k, hjk, c, hc, e⟩
        exact ⟨j, k, hjk, c 0, c 1, hc 0, hc 1, by simp [← e, Fin.sum_univ_two]⟩
    rw [e]
    refine (isClosed_singleton.preimage continuous_fst).inter
      ((isClosed_iUnion_of_finite fun p => ?_).preimage continuous_snd)
    have hli : LinearIndependent ℝ ![corner p.1.1, corner p.1.2] := by
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have h1 := congrArg (fun y : Space => inner ℝ y (corner p.1.1)) hab
      have h2 := congrArg (fun y : Space => inner ℝ y (corner p.1.2)) hab
      simp only [inner_add_left, real_inner_smul_left, inner_corner, if_true, inner_zero_left,
        if_neg p.2.ne, if_neg p.2.ne'] at h1 h2
      constructor <;> linarith
    let f : (Fin 2 → ℝ) →ₗ[ℝ] Space := Fintype.linearCombination ℝ ![corner p.1.1, corner p.1.2]
    have hf : (fun c : Fin 2 → ℝ => ∑ l, c l • ![corner p.1.1, corner p.1.2] l) = f :=
      funext fun c => (Fintype.linearCombination_apply ℝ _ c).symm
    rw [hf]
    have hinj : Function.Injective f := fun a b e =>
      funext (Fintype.linearIndependent_iffₛ.1 hli a b
        (by simpa only [f, Fintype.linearCombination_apply] using e))
    refine (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)).isClosedMap _ ?_
    have : {c : Fin 2 → ℝ | ∀ l, 0 ≤ c l} = ⋂ l, {c | 0 ≤ c l} := by
      ext c
      simp
    rw [this]
    exact isClosed_iInter fun l => isClosed_le continuous_const (continuous_apply l)
  have hXc : ∀ r : ℝ, 0 < r → ∀ v ∈ X, r • v ∈ X := by
    intro r hr' v hv
    obtain ⟨h1, j, k, hjk, s, t, hs, ht, e⟩ := (hmem v).1 hv
    exact (hmem _).2 ⟨by simp [h1], j, k, hjk, r * s, r * t, by positivity, by positivity,
      by simp [e, smul_smul]⟩
  have axis : ∀ (j k : Fin 4) (w : Space), j < k →
      w = (Real.sqrt 3 / 2) • corner j + (Real.sqrt 3 / 2) • corner k → ((0 : ℝ), w) ∈ X :=
    fun j k w hjk e => (hmem _).2 ⟨rfl, j, k, hjk, _, _, hr.le, hr.le, e⟩
  have hx : ∀ i : Fin 4,
      ((0 : ℝ), ![vec 1 0 0, vec (-1) 0 0, vec 0 1 0, vec 0 (-1) 0] i) ∈ X := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    intro i
    refine axis (![0, 2, 0, 1] i) (![1, 3, 2, 3] i) _ (by fin_cases i <;> decide) ?_
    fin_cases i <;>
    · ext k
      fin_cases k <;> simp [corner, vec] <;> (field_simp; norm_num)
  have hz : ((0 : ℝ), vec 0 0 1) ∈ X := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    refine axis 0 3 _ (by decide) ?_
    ext k
    fin_cases k <;> simp [corner, vec] <;> (field_simp; norm_num)
  refine ⟨Or.inr (Or.inr ⟨corner, middleArc, hT, hasLocalModel_self X⟩),
    not_hasLocalModel_facet hX hXc (x := ![((0 : ℝ), vec 1 0 0), ((0 : ℝ), vec 0 1 0),
      ((0 : ℝ), vec 0 0 1)]) ?_ ?_, fun d hd => not_hasLocalModel_seam hX hXc
    (x := fun i => ((0 : ℝ), ![vec 1 0 0, vec (-1) 0 0, vec 0 1 0, vec 0 (-1) 0] i)) hx ?_ hd⟩
  · intro i
    fin_cases i
    exacts [hx 0, hx 2, hz]
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have e1 := congrArg (fun q : SpaceTime => q.2 0) hg
    have e2 := congrArg (fun q : SpaceTime => q.2 1) hg
    have e3 := congrArg (fun q : SpaceTime => q.2 2) hg
    simp [Fin.sum_univ_three] at e1 e2 e3
    fin_cases i <;> assumption
  · have hout : ∀ a b : ℝ, a * a = 1 → b * b = 1 → ((0 : ℝ), vec a b 0) ∉ X := by
      intro a b ha hb h
      obtain ⟨-, j, k, hjk, s, t, hs, ht, e⟩ := (hmem _).1 h
      have h3 : 0 < (Real.sqrt 3)⁻¹ := by positivity
      have e0 := congrArg (fun v : Space => v 0) e
      have e1 := congrArg (fun v : Space => v 1) e
      have e2 := congrArg (fun v : Space => v 2) e
      fin_cases j <;> fin_cases k <;> simp [corner, vec] at e0 e1 e2 hjk <;>
        nlinarith [mul_nonneg hs h3.le, mul_nonneg ht h3.le]
    have hv : ∀ a b c a' b' c' : ℝ, vec a b c + vec a' b' c' = vec (a + a') (b + b') (c + c') :=
      fun _ _ _ _ _ _ => by ext k; fin_cases k <;> simp
    intro i j hij
    by_cases hp : i.1 / 2 = j.1 / 2
    · refine Or.inr ⟨?_, if i.1 / 2 = 0 then 2 else 0, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at hij hp ⊢ <;> (ext k; fin_cases k <;> simp)
      · rw [Prod.mk_add_mk, add_zero]
        fin_cases i <;> simp [hv] <;> exact hout _ _ (by norm_num) (by norm_num)
    · left
      rw [Prod.mk_add_mk, add_zero]
      fin_cases i <;> fin_cases j <;> simp [hv] at hij hp ⊢ <;>
        exact hout _ _ (by norm_num) (by norm_num)

/-- The three half-planes at a seam need not be spread in one space plane: those in the three
coordinate directions are a point of a foam. -/
theorem hasFoamModel_spreadSeam :
    HasFoamModel {q : SpaceTime | ∃ i, ∃ t : ℝ, 0 ≤ t ∧
      q.2 = t • ![vec 1 0 0, vec 0 1 0, vec 0 0 1] i} (0 : SpaceTime) := by
  refine Or.inr (Or.inl ⟨_, fun i e => ?_, fun i j hij h => ?_, hasLocalModel_self _⟩)
  · have := congrArg (fun v : Space => v i) e
    fin_cases i <;> simp at this
  · obtain h | h | ⟨a, b, ha, hb, e⟩ := h
    · have := congrArg (fun v : Space => v i) h
      fin_cases i <;> simp at this
    · have := congrArg (fun v : Space => v j) h
      fin_cases j <;> simp at this
    · have := congrArg (fun v : Space => v i) e
      fin_cases i <;> fin_cases j <;> simp at this hij <;> linarith

end GaugeAnalysis.WebsProbes

end
