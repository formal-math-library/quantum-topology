/-
A generic path of nearly symmetric structures is not the complex structure at points of the tori.
-/
import Canon.Lemmas.FloerTheory.SuturedPath.Neighbourhood
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Generic paths leave the complex structure

Conjugation by the shears `1 + t Y`, for a nilpotent field `Y` supported near one point, moves
the complex structure at that point by an amount as small as wanted in the `C^∞` topology.  So
every neighbourhood of `Sym(j)` contains structures of the data that differ from it at any given
point off the closure of the open set, and to start at `Sym(j)` there is not a generic property of
paths.

## Main results

* `FarFloer.Sutured.exists_shearedStructures`: the conjugates of the complex structure.
* `FarFloer.Sutured.not_holdsForGenericPath_apply_eq`: at a point off the closure of the open set.
* `FarFloer.Sutured.not_holdsForGenericPath_eq_complexStructure`: diagrams with circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis

noncomputable section

namespace FarFloer.Sutured

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X]

/-- Near a point of a complex manifold there is a continuous curve of almost complex structures
that starts at the complex structure, moves it at the point and changes it nowhere else but in a
given neighbourhood. -/
theorem exists_shearedStructures (hd : 0 < d) {x₀ : X} {W : Set X} (hW : IsOpen W)
    (hx₀ : x₀ ∈ W) :
    ∃ F : ℝ → EndomorphismField 𝓘(ℝ, Fin d → ℂ) X, Continuous F ∧ F 0 = complexStructure X ∧
      (∀ t, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ => F t) ∧
      (∀ t, ∀ x ∉ W, F t x = complexStructure X x) ∧
      ∀ t ≠ 0, F t x₀ ≠ complexStructure X x₀ := by
  set k : Fin d := ⟨0, hd⟩
  set e : Fin d → ℂ := Pi.single k 1 with he
  set φ : (Fin d → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k) with hφ
  set L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := φ.smulRight (Complex.I • e) with hL
  have hLapply : ∀ v, L v = (v k).re • (Complex.I • e) := fun v => rfl
  have hLL : ∀ v, L (L v) = 0 := fun v => by simp [hLapply, he]
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hc
  set y₀ := c x₀ with hy₀
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hW
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_univ.prod hopen).mem_nhds (show ((0 : ℝ), y₀) ∈ univ ×ˢ (c.target ∩ c.symm ⁻¹' W) from
      ⟨mem_univ _, mem_extChartAt_target x₀, by
        rw [mem_preimage, hy₀, c.left_inv (mem_extChartAt_source x₀)]; exact hx₀⟩))
  let χ : ContDiffBump ((0 : ℝ), y₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hsup : ∀ p, χ p ≠ 0 → p.2 ∈ c.target ∩ c.symm ⁻¹' W := fun p hp =>
    (hball (Metric.ball_subset_closedBall (χ.support_eq ▸ Function.mem_support.2 hp))).2
  set Y₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := chartEndomorphism x₀ (⇑χ) L with hY₀
  set Y : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun _ x => Y₀ 0 x with hY
  set K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun _ => complexStructure X with hK
  have hYsm : ∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target) := fun x₁ =>
    (contDiffOn_coefficients_chartEndomorphism χ.contDiff χ.hasCompactSupport
      (fun p hp => ⟨mem_univ _, ((hball (χ.tsupport_eq ▸ hp)).2).1⟩) L x₁).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨left_mem_Icc.2 zero_le_one, hp.2⟩
  have hKsm : ∀ x₁, ContDiffOn ℝ ∞ (coefficients K x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target) := fun x₁ =>
    contDiffOn_coefficients (ComplexStructurePath.isAlmostComplexPath_smul_I
      (E := Fin d → ℂ)).2 x₁
  have hYoff : ∀ s, ∀ x ∉ W, Y s x = 0 := fun s x hx => chartEndomorphism_eq_zero fun hxs => by
    by_contra hne
    refine hx ?_
    have := (hsup _ hne).2
    rwa [mem_preimage, c.left_inv (by rwa [hc, extChartAt_source])] at this
  have hYY : ∀ s x (v : Fin d → ℂ), Y s x (Y s x v) = (0 : Fin d → ℂ) := fun s x v => by
    by_cases hx : x ∈ (chartAt (Fin d → ℂ) x₀).source
    · have key : ∀ (D' D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a : ℝ),
          D.comp D' = ContinuousLinearMap.id ℝ _ →
            (D'.comp ((a • L).comp D)) ((D'.comp ((a • L).comp D)) v) = 0 := fun D' D a h => by
        have h' : ∀ w, D (D' w) = w := fun w => ContinuousLinearMap.ext_iff.1 h w
        simp [h', hLL]
      simp only [hY, hY₀, chartEndomorphism_of_mem _ L 0 hx]
      exact key _ _ _ (mfderiv_extChartAt_comp_symm hx)
    · have h0 : Y s x = 0 := chartEndomorphism_eq_zero fun h => absurd h hx
      rw [h0]; rfl
  have hY0 : (Y 0 x₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = L := by
    have h1 := coefficients_chartEndomorphism_self (χ := ⇑χ) (L := L) (x₀ := x₀)
      (p := ((0 : ℝ), y₀)) (mem_extChartAt_target x₀)
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le), one_smul] at h1
    exact (coefficients_self Y₀ 0 x₀).symm.trans h1
  set Z : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
    fun s x => (Y s x).comp (K s x) + (-1 : ℝ) • (K s x).comp (Y s x) with hZ
  set Q : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
    fun s x => (Y s x).comp ((K s x).comp (Y s x)) with hQ
  set Jt : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
    fun t s x => (K s x + t • Z s x) + (-(t ^ 2)) • Q s x with hJt
  let A : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => complexStructure X x
  let B : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => Y 0 x
  have hAA : ∀ x v, A x (A x v) = -v := fun x v => by
    show Complex.I • (Complex.I • v) = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hval : ∀ (t s : ℝ) (x : X) (v : Fin d → ℂ),
      (Jt t s x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v =
        A x (v - t • B x v) + t • B x (A x (v - t • B x v)) := fun t s x v => by
    show ((A x + t • ((B x).comp (A x) + (-1 : ℝ) • (A x).comp (B x))) +
      (-(t ^ 2)) • (B x).comp ((A x).comp (B x))) v = _
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, map_sub, map_smul]
    module
  have hsq : ∀ (t s : ℝ) (x : X) (v : Fin d → ℂ),
      (Jt t s x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        ((Jt t s x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v) = -v := fun t s x v => by
    have hB : ∀ w, B x (B x w) = 0 := hYY 0 x
    rw [hval t s x v]
    set w := A x (v - t • B x v)
    have hw : (w + t • B x w) - t • B x (w + t • B x w) = w := by
      rw [map_add, map_smul, hB, smul_zero, add_zero, add_sub_cancel_right]
    rw [hval t s, hw, hAA, map_neg, map_sub, map_smul, hB]
    have key : ∀ a b : Fin d → ℂ, -(a - t • b) + t • -(b - t • (0 : Fin d → ℂ)) = -a :=
      fun a b => by module
    exact key _ _
  have hcoef : ∀ x₁, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (Jt b.1) x₁ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target)) := fun x₁ => by
    set T := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target
    have hf : ∀ {G : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        ContDiffOn ℝ ∞ G T → ContDiffOn ℝ ∞
          (fun b : ℝ × (ℝ × (Fin d → ℂ)) => G b.2) (univ ×ˢ T) :=
      fun h => h.comp contDiff_snd.contDiffOn fun b hb => hb.2
    have hy := hf (hYsm x₁)
    have hk := hf (hKsm x₁)
    refine ((hk.add (contDiff_fst.contDiffOn.smul
      ((hy.clm_comp hk).add ((hk.clm_comp hy).const_smul (-1 : ℝ))))).add
        ((contDiff_fst.pow 2).neg.contDiffOn.smul (hy.clm_comp (hk.clm_comp hy)))).congr ?_
    rintro ⟨t, p⟩ ⟨-, hp⟩
    show coefficients (Jt t) x₁ p = _
    rw [hJt]
    rw [coefficients_add_smul (fun s x => K s x + t • Z s x) Q, coefficients_add_smul K Z, hZ,
      coefficients_add_smul (fun s x => (Y s x).comp (K s x)) (fun s x => (K s x).comp (Y s x)),
      hQ]
    have hp' : p.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target := hp.2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply']
    rw [coefficients_comp Y K x₁ hp', coefficients_comp Y (fun s x => (K s x).comp (Y s x)) x₁ hp',
      coefficients_comp K Y x₁ hp']
  have hcont : Continuous Jt :=
    continuousOn_univ.1 (continuousOn_smoothFamily isOpen_univ hcoef)
  refine ⟨fun t => Jt t 0, continuous_induced_rng.2 hcont, ?_,
    fun t => ⟨fun s _ x v => hsq t 0 x v, ?_⟩,
    fun t x hx => ?_, fun t ht h => ?_⟩
  · funext x
    refine ContinuousLinearMap.ext fun v => (hval 0 0 x v).trans ?_
    have hu : ∀ u w : Fin d → ℂ, A x (u - (0 : ℝ) • w) + (0 : ℝ) • B x (A x (u - (0 : ℝ) • w)) =
        A x u := fun u w => by simp
    exact hu v (B x v)
  · exact ((contMDiffOn_of_coefficients hcoef).comp
      ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn
      fun a ha => ⟨mem_univ _, ha⟩)
  · refine ContinuousLinearMap.ext fun v => (hval t 0 x v).trans ?_
    have h0 : ∀ w, B x w = 0 := fun w => by
      show (Y 0 x : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) w = 0
      rw [hYoff 0 x hx]; rfl
    have hu : ∀ u : Fin d → ℂ, A x (u - t • B x u) + t • B x (A x (u - t • B x u)) = A x u :=
      fun u => by simp [h0]
    exact hu v
  · have hA : ∀ w, A x₀ w = Complex.I • w := fun w => rfl
    have h1 : A x₀ (e - t • B x₀ e) + t • B x₀ (A x₀ (e - t • B x₀ e)) = Complex.I • e :=
      (hval t 0 x₀ e).symm.trans (DFunLike.congr_fun h e)
    rw [show B x₀ = L from hY0] at h1
    have h2 := congrArg Complex.re (congrFun h1 k)
    simp [hA, hLapply, he] at h2
    exact ht h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {D : Sutured.BalancedDiagram γ} [Nonempty D.Surface]
  (T : Sutured.SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))

/-- To start at the complex structure at a given point off the closure of the open set is not a
generic property of paths. -/
theorem not_holdsForGenericPath_apply_eq (hd : 0 < D.size) {x₀ : D.SymProduct}
    (hx₀ : x₀ ∉ closure T.nearDiagonal) :
    ¬ T.HoldsForGenericPath fun J => J.1 0 x₀ = complexStructure D.SymProduct x₀ := by
  rintro ⟨U, hUo, hU, G, -, hG, hP⟩
  obtain ⟨F, hFc, hF0, hFa, hFV, hFx⟩ :=
    exists_shearedStructures hd isClosed_closure.isOpen_compl hx₀
  have hA : Tendsto F (𝓝 0)
      (𝓝[{F | IsAlmostComplexPath 𝓘(ℝ, Fin D.size → ℂ) (fun _ => F) ∧
        ∀ x ∈ T.nearDiagonal, ∀ v : Fin D.size → ℂ, F x v = Complex.I • v}]
          complexStructure D.SymProduct) :=
    tendsto_nhdsWithin_iff.2 ⟨hF0 ▸ hFc.tendsto 0, Eventually.of_forall fun t => ⟨hFa t,
      fun x hx v => by rw [hFV t x fun h => h (subset_closure hx)]; rfl⟩⟩
  obtain ⟨t, ⟨hts, htU⟩, ht⟩ :=
    ((((hA.eventually (FloerTheory.SuturedPath.structures_mem_nhdsWithin T
        (FloerTheory.SuturedPath.complexStructure_mem_structures T))).and
      ((hF0 ▸ hFc.tendsto 0).eventually (hUo.mem_nhds hU))).filter_mono
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
  let Q := nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
    (T.structures ∩ U)
  have hev : Continuous fun J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct =>
      (J 0 x₀ : (Fin D.size → ℂ) →L[ℝ] (Fin D.size → ℂ)) := by
    set S := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.size → ℂ) x₀).target
    set p : ℝ × (Fin D.size → ℂ) := (0, extChartAt 𝓘(ℝ, Fin D.size → ℂ) x₀ x₀)
    have hp : p ∈ S := ⟨left_mem_Icc.2 zero_le_one, mem_extChartAt_target x₀⟩
    have h1 := (UniformOnFun.uniformContinuous_eval_of_mem (β := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => ℝ × (Fin D.size → ℂ)) ((Fin D.size → ℂ) →L[ℝ] (Fin D.size → ℂ)))
      (𝔖 := {K | IsCompact K ∧ K ⊆ S}) (mem_singleton p)
      ⟨isCompact_singleton, singleton_subset_iff.2 hp⟩).continuous.comp
        (continuous_iInf_dom (i := x₀) (continuous_iInf_dom (i := 0) continuous_induced_dom) :
          Continuous fun J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct =>
            UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ S}
              (iteratedFDerivWithin ℝ 0 (pathInChart 𝓘(ℝ, Fin D.size → ℂ) J x₀) S))
    refine ((continuous_eval_const 0).comp h1).congr fun J => ?_
    exact ((iteratedFDerivWithin_zero_apply (F := (Fin D.size → ℂ) →L[ℝ] (Fin D.size → ℂ))
        (s := S) 0).trans
      (congrFun (pathInChart_eq_coefficients J x₀) p)).trans (coefficients_self J 0 x₀)
  let c₀ : (Fin D.size → ℂ) →L[ℝ] (Fin D.size → ℂ) := complexStructure D.SymProduct x₀
  obtain ⟨J, hJG, hJ⟩ := hG.exists_mem_open
    ((isOpen_compl_singleton (x := c₀)).preimage (hev.comp continuous_subtype_val))
    (⟨⟨fun _ => F t, hts.2, fun _ _ => ⟨hts, htU⟩⟩, hFx t ht⟩ :
      ((fun J : Q => (J.1 0 x₀ : (Fin D.size → ℂ) →L[ℝ] (Fin D.size → ℂ))) ⁻¹' {c₀}ᶜ).Nonempty)
  obtain ⟨p, hp, hpx⟩ := hP J hJG
  rw [hp (left_mem_Icc.2 zero_le_one)] at hpx
  exact hJ hpx

/-- On a diagram with circles, to start at the complex structure is not a generic property of
paths, whatever the data. -/
theorem not_holdsForGenericPath_eq_complexStructure (hd : 0 < D.size) :
    ¬ T.HoldsForGenericPath fun J => J.1 0 = complexStructure D.SymProduct := by
  intro h
  set x₀ : D.SymProduct := SymmetricProductSpace.mk fun k => D.lower k 1
  refine not_holdsForGenericPath_apply_eq T hd (x₀ := x₀) (fun hx => ?_) ?_
  · exact disjoint_left.1 T.disjoint_closure hx
      (Or.inl ⟨_, fun k => mem_range_self 1, rfl⟩)
  · obtain ⟨U, hUo, hU, G, hG, hGd, hP⟩ := h
    exact ⟨U, hUo, hU, G, hG, hGd, fun J hJ => (hP J hJ).imp fun p hp =>
      ⟨hp.1, congrFun hp.2 x₀⟩⟩

end FarFloer.Sutured
