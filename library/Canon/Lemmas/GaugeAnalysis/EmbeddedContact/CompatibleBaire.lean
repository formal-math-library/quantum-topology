/-
The almost complex structures compatible with a contact form make a Baire space.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Compatible structures form a Baire space

A compatible structure is a smooth field whose value at every point kills the Reeb vector, lands
in the contact plane, squares to minus one there and makes `dα(v, J v)` positive.  Once there is
one, positivity may be weakened to `dα(v, J v) ≥ 0`, so the values fill closed sets.  The fields
are then the constant paths with values in these sets, and the space of smooth paths with values
in closed sets is complete for the derivatives on countably many coordinate balls.  So on a
Lindelöf three-manifold, in particular on a compact one, they are a Baire space, with no
hypothesis on the form.

## Main results

* `GaugeAnalysis.CompatibleStructure.pos_of_nonneg`: positivity from non-negativity.
* `GaugeAnalysis.CompatibleStructure.baireSpace`: the Baire property.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Metric EmbeddedContact HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.PathSpace

noncomputable section

namespace GaugeAnalysis.CompatibleStructure

/-- The model space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A linear map of a plane in three-space with square minus one forces the plane to be proper,
so a two-form that is positive on `(v, J v)` for one such map is non-zero on `(v, L v)` for
another. -/
theorem apply_ne_zero_of_sq_eq_neg {l : E3 →ₗ[ℝ] ℝ} {J L : E3 →L[ℝ] E3}
    {β : E3 [⋀^Fin 2]→L[ℝ] ℝ} (hJl : ∀ v, l (J v) = 0) (hJ : ∀ v, l v = 0 → J (J v) = -v)
    (hpos : ∀ v, l v = 0 → v ≠ 0 → 0 < β ![v, J v]) (hLl : ∀ v, l (L v) = 0)
    (hL : ∀ v, l v = 0 → L (L v) = -v) {v : E3} (hv : l v = 0) (hv0 : v ≠ 0) :
    β ![v, L v] ≠ 0 := by
  have hl : l ≠ 0 := by
    rintro rfl
    have hsq : (J : E3 →ₗ[ℝ] E3).comp (J : E3 →ₗ[ℝ] E3) = (-1 : ℝ) • LinearMap.id := by
      ext1 w
      simpa using hJ w rfl
    have h := congrArg LinearMap.det hsq
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin] at h
    nlinarith [mul_self_nonneg (LinearMap.det (J : E3 →ₗ[ℝ] E3))]
  intro hzero
  have hli : LinearIndependent ℝ ![v, L v] := by
    refine (LinearIndependent.pair_iff' hv0).2 fun c hc => ?_
    have h := hL v hv
    rw [← hc, map_smul, ← hc, smul_smul] at h
    have h' : (c * c + 1) • v = 0 := by rw [add_smul, one_smul, h, neg_add_cancel]
    rcases smul_eq_zero.1 h' with h'' | h''
    · nlinarith [mul_self_nonneg c]
    · exact hv0 h''
  have hker : Module.finrank ℝ (LinearMap.ker l) = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hl), finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h1
    omega
  have hspan : Submodule.span ℝ (Set.range ![v, L v]) = LinearMap.ker l := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro w ⟨i, rfl⟩
      fin_cases i
      · exact hv
      · exact hLl v
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hker]
  have hw : ∀ w, l w = 0 → ∃ a b : ℝ, a • v + b • L v = w := by
    intro w hw
    have hm : w ∈ Submodule.span ℝ (Set.range ![v, L v]) := hspan ▸ hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hm
    exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc⟩
  obtain ⟨a, b, hab⟩ := hw (J v) (hJl v)
  have h2 := hpos v hv hv0
  have e : β ![v, J v] = a * β ![v, v] + b * β ![v, L v] := by
    have e1 : ∀ w, β ![v, w] = β (Function.update ![v, v] 1 w) := fun w => by
      congr 1
      funext i
      fin_cases i <;> simp
    rw [e1, ← hab, β.map_update_add, β.map_update_smul, β.map_update_smul, ← e1, ← e1]
    simp
  rw [e, hzero, β.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)] at h2
  simp at h2

variable (α) in
/-- The admitted values at a point, with positivity weakened to non-negativity. -/
def values (x : M) : Set (E3 →L[ℝ] E3) :=
  {L | (∀ v : E3, Manifold3.IsReebVector α x v → L v = 0) ∧
    (∀ v : E3, α x (fun _ => L v) = 0) ∧
    ∀ v : E3, α x (fun _ => v) = 0 →
      L (L v) = -v ∧ 0 ≤ Manifold.extDeriv (𝓡 3) α x ![v, L v]}

/-- The admitted values form closed sets. -/
theorem isClosed_values (x : M) : IsClosed (values α x) := by
  have hev : ∀ v : E3, Continuous fun L : E3 →L[ℝ] E3 => L v := fun v =>
    (ContinuousLinearMap.apply ℝ E3 v).continuous
  have hev2 : ∀ v : E3, Continuous fun L : E3 →L[ℝ] E3 => L (L v) := fun v =>
    continuous_id.clm_apply (hev v)
  have hα : Continuous fun w : E3 => α x (fun _ => w) :=
    (show E3 [⋀^Fin 1]→L[ℝ] ℝ from α x).cont.comp (continuous_pi fun _ => continuous_id)
  have hω : ∀ v : E3, Continuous fun w : E3 => Manifold.extDeriv (𝓡 3) α x ![v, w] := fun v =>
    (show E3 [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α x).cont.comp
      (continuous_const.matrixVecCons (continuous_id.matrixVecCons continuous_const))
  simp only [values, ← and_assoc, Set.ofPred_and, Set.ofPred_forall]
  refine ((isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (hev v) continuous_const).inter (isClosed_iInter fun v =>
      isClosed_eq (hα.comp (hev v)) continuous_const)).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ => ?_)
  exact (isClosed_eq (hev2 v) continuous_const).inter
    (isClosed_le continuous_const ((hω v).comp (hev v)))

/-- The values of a compatible structure are admitted. -/
theorem mem_values {J : EndomorphismField (𝓡 3) M} (h : IsCompatibleStructure α J) (x : M) :
    (J x : E3 →L[ℝ] E3) ∈ values α x :=
  ⟨h.2.1 x, h.2.2.1 x, fun v hv => ⟨(h.2.2.2 x v hv).1, by
    rcases eq_or_ne v 0 with rfl | hne
    · exact le_of_eq (((show E3 [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α x)).map_coord_zero 0
        (by simp)).symm
    · exact ((h.2.2.2 x v hv).2 hne).le⟩⟩

/-- Where a compatible structure exists, an admitted value is positive. -/
theorem pos_of_nonneg {J : EndomorphismField (𝓡 3) M} (hJ : IsCompatibleStructure α J) {x : M}
    {L : E3 →L[ℝ] E3} (hL : L ∈ values α x) {v : E3} (hv : α x (fun _ => v) = 0) (hv0 : v ≠ 0) :
    0 < Manifold.extDeriv (𝓡 3) α x ![v, L v] := by
  let l : E3 →ₗ[ℝ] ℝ :=
    (show E3 [⋀^Fin 1]→L[ℝ] ℝ from α x).toAlternatingMap.toMultilinearMap.toLinearMap 0 0
  have hl : ∀ w : E3, l w = α x (fun _ => w) := fun w => by
    show (show E3 [⋀^Fin 1]→L[ℝ] ℝ from α x) (Function.update 0 0 w) = _
    congr 1
    funext i
    fin_cases i
    simp
  refine lt_of_le_of_ne (hL.2.2 v hv).2 (Ne.symm ?_)
  exact apply_ne_zero_of_sq_eq_neg (l := l) (J := (J x : E3 →L[ℝ] E3)) (L := L)
    (fun w => (hl _).trans (hJ.2.2.1 x w))
    (fun w hw => (hJ.2.2.2 x w ((hl w).symm.trans hw)).1)
    (fun w hw => (hJ.2.2.2 x w ((hl w).symm.trans hw)).2)
    (fun w => (hl _).trans (hL.2.1 w)) (fun w hw => (hL.2.2 w ((hl w).symm.trans hw)).1)
    ((hl v).trans hv) hv0

/-- The coefficients of a constant path are those by which compatibility asks smoothness. -/
theorem coefficients_const (J : EndomorphismField (𝓡 3) M) (x₀ : M) {p : ℝ × E3}
    (hp : p.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    coefficients (fun _ => J) x₀ p =
      (tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm p.2) x₀
          ((extChartAt (𝓡 3) x₀).symm p.2)).comp
        ((show E3 →L[ℝ] E3 from J ((extChartAt (𝓡 3) x₀).symm p.2)).comp
          (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm p.2)
            ((extChartAt (𝓡 3) x₀).symm p.2))) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hx : (extChartAt (𝓡 3) x₀).symm p.2 ∈ (chartAt E3 x₀).source := by
    simpa [extChartAt_source] using (extChartAt (𝓡 3) x₀).map_target hp
  have h1 : (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀) ((extChartAt (𝓡 3) x₀).symm p.2) :
      E3 →L[ℝ] E3) = tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm p.2) x₀
        ((extChartAt (𝓡 3) x₀).symm p.2) := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  have h2 : (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm p.2 : E3 →L[ℝ] E3) =
      tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm p.2)
        ((extChartAt (𝓡 3) x₀).symm p.2) := by
    have h := TangentBundle.symmL_trivializationAt (I := 𝓡 3) hx
    rw [TangentBundle.symmL_trivializationAt_eq_core hx, (extChartAt (𝓡 3) x₀).right_inv hp,
      modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
    exact h.symm
  exact congrArg₂ (fun A B : E3 →L[ℝ] E3 =>
    A.comp ((show E3 →L[ℝ] E3 from J ((extChartAt (𝓡 3) x₀).symm p.2)).comp B)) h1 h2

/-- A compatible structure, as a constant path with admitted values. -/
def constPath (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) :
    smoothPaths E3 (X := M) fun _ => values α :=
  ⟨fun _ => J.1, fun x₀ => (((J.2.1 x₀).comp contDiffOn_snd fun _ hp => hp.2)).congr
    fun _ hp => coefficients_const J.1 x₀ hp.2, fun _ _ x => mem_values J.2 x⟩

/-- The compatible structures have the topology of their constant paths. -/
theorem isInducing_constPath : Topology.IsInducing (constPath (α := α)) := by
  refine (Topology.IsInducing.subtypeVal.of_comp_iff (f := constPath (α := α))).1 ?_
  have h : @Topology.IsInducing (EndomorphismField (𝓡 3) M) (EndomorphismPath (𝓡 3) M)
      (smoothFieldTopology (𝓡 3)) (smoothPathTopology (𝓡 3)) fun J _ => J := ⟨rfl⟩
  exact h.comp Topology.IsInducing.subtypeVal

/-- A countable cover by coordinate balls makes the compatible structures a Baire space. -/
theorem baireSpace_of_cover {t : Set M} (ht : t.Countable) {r : M → ℝ}
    (hr : ∀ x ∈ t, closedBall (extChartAt (𝓡 3) x x) (r x) ⊆ (extChartAt (𝓡 3) x).target)
    (hcov : ∀ z : M, ∃ x ∈ t, z ∈ (extChartAt (𝓡 3) x).source ∧
      extChartAt (𝓡 3) x z ∈ ball (extChartAt (𝓡 3) x x) (r x)) :
    BaireSpace {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} := by
  by_cases hne : Nonempty {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}
  swap
  · exact ⟨fun f _ _ => fun J => absurd ⟨J⟩ hne⟩
  obtain ⟨J₀, hJ₀⟩ := hne
  have := ht.to_subtype
  set B : M → Set (ℝ × E3) :=
    fun x => Icc (0 : ℝ) 1 ×ˢ closedBall (extChartAt (𝓡 3) x x) (r x) with hB
  have hBc : ∀ x, IsCompact (B x) := fun x => isCompact_Icc.prod (isCompact_closedBall _ _)
  have : ∀ i : t × ℕ, CompactSpace (B i.1) :=
    fun i => isCompact_iff_compactSpace.1 (hBc i.1)
  have hcompl : ∀ i : t × ℕ, CompleteSpace
      (ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E3) (E3 →L[ℝ] E3)) := fun i =>
    have : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.complete ℝ _
    inferInstance
  let Φ : smoothPaths E3 (X := M) (fun _ => values α) → ∀ i : t × ℕ,
      C(B i.1, ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E3) (E3 →L[ℝ] E3)) := fun J i =>
    ⟨_, continuousOn_iff_continuous_domRestrict.1
      (continuousOn_coeffDeriv J (hr i.1 i.1.2) i.2)⟩
  refine baireSpace_of_isInducing_pi (B := fun i : t × ℕ => B i.1)
    (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E3) (E3 →L[ℝ] E3))
    (Φ ∘ constPath) ((isInducing_coeffDeriv hr hcov).comp isInducing_constPath) fun F G hG => ?_
  obtain ⟨J, hJs, hJ, hJp⟩ := exists_limit_of_cauchy hcov (F := fun n => (constPath (F n)).1)
    (fun n => (constPath (F n)).2.1) fun x hx j u hu => by
      have h1 := (tendsto_pi_iff_tendstoUniformly.1 hG (⟨x, hx⟩, j)).tendstoUniformlyOn
        (s := univ) |>.uniformCauchySeqOn u hu
      exact h1.mono fun m hm p hp => hm ⟨p, hp⟩ (mem_univ _)
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (J s x : E3 →L[ℝ] E3) = J 0 x := fun s hs x =>
    tendsto_nhds_unique (X := E3 →L[ℝ] E3) (hJp s hs x) (hJp 0 (left_mem_Icc.2 zero_le_one) x)
  have hcoef : ∀ x₀, EqOn (coefficients (fun _ => J 0) x₀) (coefficients J x₀)
      (chartDomain E3 x₀) := fun x₀ p hp => by
    simp only [coefficients]
    exact congrArg₂ _ rfl (congrArg₂ _ (hconst p.1 hp.1 _).symm rfl)
  have hval : ∀ x, (J 0 x : E3 →L[ℝ] E3) ∈ values α x := fun x =>
    (isClosed_values x).mem_of_tendsto (hJp 0 (left_mem_Icc.2 zero_le_one) x)
      (Eventually.of_forall fun n => mem_values (F n).2 x)
  have hsm : ∀ x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => J 0) x₀) (chartDomain E3 x₀) :=
    fun x₀ => (hJs x₀).congr (hcoef x₀)
  have hK : IsCompatibleStructure α (J 0) := by
    refine ⟨fun x₀ => ?_, fun x v => (hval x).1 v, fun x v => (hval x).2.1 v,
      fun x v hv => ⟨((hval x).2.2 v hv).1, pos_of_nonneg hJ₀ (hval x) hv⟩⟩
    refine ((hsm x₀).comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz =>
      ⟨left_mem_Icc.2 zero_le_one, hz⟩).congr fun z hz => ?_
    exact (coefficients_const (J 0) x₀ (p := ((0 : ℝ), z)) hz).symm
  refine ⟨⟨J 0, hK⟩, tendsto_nhds_unique ?_ hG⟩
  refine (tendsto_pi_iff_tendstoUniformly (B := fun i : t × ℕ => B i.1)
    (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => ℝ × E3)
      (E3 →L[ℝ] E3))).2 fun i => tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 ?_
  refine (tendsto_nhds_iff.1 hJ (i.1 : M) i.2 _ (hBc _)
    (prod_mono Subset.rfl (hr i.1 i.1.2))).congr_right fun p hp => ?_
  exact (iteratedFDerivWithin_congr (hcoef _) (prod_mono Subset.rfl (hr i.1 i.1.2) hp) _).symm

/-- **On a Lindelöf three-manifold, in particular a compact one, the compatible structures form a
Baire space.** -/
theorem baireSpace [LindelofSpace M] :
    BaireSpace {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} := by
  have h : ∀ x : M, ∃ r > 0,
      closedBall (extChartAt (𝓡 3) x x) r ⊆ (extChartAt (𝓡 3) x).target := fun x =>
    nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  choose r hr0 hr using h
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M => (extChartAt (𝓡 3) x).source ∩
      extChartAt (𝓡 3) x ⁻¹' ball (extChartAt (𝓡 3) x x) (r x))
    fun x => (isOpen_extChartAt_preimage' x isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x, mem_ball_self (hr0 x)⟩
  refine baireSpace_of_cover ht (fun x _ => hr x) fun z => ?_
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ z)
  exact ⟨x, hx, hz.1, hz.2⟩

end GaugeAnalysis.CompatibleStructure

end
