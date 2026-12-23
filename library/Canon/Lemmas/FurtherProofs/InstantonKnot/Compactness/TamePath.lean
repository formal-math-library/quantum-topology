/-
Paths of equations on a closed four-manifold along which all solutions are regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.TameFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.GenericPath

/-!
# Regular paths through small coefficients

Let the equations of a family on a closed four-manifold be tame along a path, and let the solutions
at both ends be regular.  If further perturbations detect the obstructions at all solutions along
the path, then a path through small coefficients of finitely many of them has the same ends, and all
solutions along it are regular.

All connections on a closed manifold have the same dimension, whatever the metrics and perturbations
are, so the dimension is known at one solution.

## Main results

* `FurtherProofs.InstantonKnot.Family.hasDimension_of_hasDimension`: the dimension.
* `FurtherProofs.InstantonKnot.Family.exists_regular_path_withCoefficients`: the path.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ}
  [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ]

/-- **All connections on a closed manifold** have the same dimension, for all metrics and
perturbations. -/
theorem hasDimension_of_hasDimension {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] {P' : Family F Λ'} {l' : Λ'} {A A' : M → FormSpace} {d : ℤ}
    (h : (P.problem fun _ _ => ()).HasDimension (l, A) (d + finrank ℝ Λ))
    (hl : ∀ x, ((P.metric l).toFun x).PosDef) (hA : F.IsConnection A)
    (hl' : ∀ x, ((P'.metric l').toFun x).PosDef) (hA' : F.IsConnection A') :
    (P'.problem fun _ _ => ()).HasDimension (l', A') (d + finrank ℝ Λ') := by
  have h0 : ∃ K, ∀ x, ‖(0 : M → FormSpace) x‖ ≤ K := ⟨0, by simp⟩
  obtain ⟨L, hL, -, h1⟩ := h
  obtain ⟨L', hL', -, h2⟩ := P.hasDimension_index hl hA QuaternionBundle.isConnection_zero h0
  have h3 := P'.hasDimension_index hl' hA' QuaternionBundle.isConnection_zero h0
  rwa [add_right_cancel (h2.symm.trans ((congrArg (fun L => L.toLinearMap.index)
    (hL'.eq hL)).trans h1))] at h3

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] in
/-- Solutions of tame equations have a gap. -/
theorem IsTameAt.exists_hasGap_of_isSolution (h : P.IsTameAt l) {A : M → FormSpace}
    (hA : (P.problem fun _ _ => ()).IsSolution (l, A)) : ∃ C, F.HasGap A C := by
  obtain ⟨C, b, hb, hC⟩ := h.exists_hasGap
  exact ⟨C, hC.self_of_nhds A hA.isField.1 fun x =>
    (norm_eq_zero.2 (congrFun hA.equation_eq_zero x)).trans_le hb.le⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The kernel of a linearised equation which is onto. -/
private theorem finrank_ker_eq {z : Λ × (M → FormSpace)} {d : ℤ}
    (h : (P.problem fun _ _ => ()).HasDimension z d)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) (hs : Surjective L) :
    (finrank ℝ L.ker : ℤ) = d := by
  obtain ⟨L', hL', -, rfl⟩ := h
  rw [hL'.eq hL]
  exact (LinearMap.index_of_surjective hs).symm

/-- The step from perturbations which make all solutions regular to the path. -/
private theorem exists_regular_path_of_eventually (hs : P.fixedTerm.IsSmoothTerm)
    (hs' : ∀ m, (P.localTerm m).IsSmoothTerm)
    (hpos : ∀ l x, ((P.metric l).toFun x).PosDef) {c₀ : ℝ → Λ} (hc₀ : ContDiff ℝ ∞ c₀)
    (hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ A, (P.problem fun _ _ => ()).IsSolution (c₀ t, A) →
      ∀ L, (P.problem fun _ _ => ()).IsLinearization (c₀ t, A) L → Surjective fun J => L (0, J))
    {k : ℕ} (hk0 : k ≠ 0) {A : M → FormSpace} (hA : F.IsConnection A)
    (hk : (P.problem fun _ _ => ()).HasDimension (l, A) (k + finrank ℝ Λ)) {n : ℕ}
    {R : Fin n → Perturbation F} (hRs : ∀ i, (R i).IsSmoothTerm)
    {hR : ∀ i, P.IsSeparatedFrom (R i)}
    (h : ∀ᶠ m in 𝓝ˢ ((c₀ '' Icc 0 1) ×ˢ {0}), (P.withCoefficients hR).IsTameAt m ∧
      ∀ A, ((P.withCoefficients hR).problem fun _ _ => ()).IsSolution (m, A) →
        ∀ L, ((P.withCoefficients hR).problem fun _ _ => ()).IsLinearization (m, A) L →
          Surjective L) :
    ∃ (c : ℝ → Λ × (Fin n → ℝ)) (hc : ContDiff ℝ ∞ c), (∀ t < 1 / 4, c t = (c₀ 0, 0)) ∧
      (∀ t > 3 / 4, c t = (c₀ 1, 0)) ∧ (∀ t, (P.withCoefficients hR).IsTameAt (c t)) ∧
      ∀ t A, (((P.withCoefficients hR).comp hc).problem fun _ _ => ()).IsSolution (t, A) →
        (∃ C, F.HasGap A C) ∧
          ∀ L, (((P.withCoefficients hR).comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
            Surjective L ∧ finrank ℝ L.ker = k + 1 := by
  obtain ⟨U, hU, hSU, hU'⟩ := eventually_nhdsSet_iff_exists.1 h
  obtain ⟨c, hc, h0, h1, h2, h3⟩ := exists_regular_path (P := P.withCoefficients hR) hU
    (c₀ := fun t => (c₀ t, 0)) (hc₀.prodMk contDiff_const)
    (fun t ht => hSU (mk_mem_prod (mem_image_of_mem c₀ ht) rfl))
    (fun t ht B hB L hL => by
      have h1 := hL.comp (f := fun l => (l, 0)) (π := .inl ℝ Λ (Fin n → ℝ)) fun m =>
        Prod.ext rfl (add_zero _).symm
      rw [withCoefficients_comp] at h1
      exact hend t ht B ((isSolution_withCoefficients_iff hR).1 hB) _ h1)
    hs (Sum.rec hs' hRs) hk0 fun m hm B hB => ⟨(hU' m hm).1.exists_hasGap_of_isSolution hB,
      fun L hL => ⟨(hU' m hm).2 B hB L hL, by
        have h1 := finrank_ker_eq (hasDimension_of_hasDimension (P' := P.withCoefficients hR)
          (l' := m) hk (hpos l) hA (hpos m.1) hB.isField.1) hL ((hU' m hm).2 B hB L hL)
        exact_mod_cast h1⟩⟩
  exact ⟨c, hc, h0, h1, fun t => (hU' _ (h2 t)).1, h3⟩

variable [PreconnectedSpace M] [Nonempty M]

/-- **A regular path** through small coefficients of further perturbations: let a family be tame
along a path, let the perturbations in `𝓠` detect the obstructions at all solutions there, and let
the solutions at both ends be regular for fixed parameters. -/
theorem exists_regular_path_withCoefficients (hs : P.fixedTerm.IsSmoothTerm)
    (hs' : ∀ m, (P.localTerm m).IsSmoothTerm) {𝓠 : Set (Perturbation F)}
    (h𝓠s : ∀ Q ∈ 𝓠, Q.IsSmoothTerm) (h𝓠 : ∀ Q ∈ 𝓠, P.IsSeparatedFrom Q)
    (hT : ∀ k, T.source k ≠ univ)
    (hpos : ∀ l x, ((P.metric l).toFun x).PosDef) {c₀ : ℝ → Λ} (hc₀ : ContDiff ℝ ∞ c₀)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, P.IsTameAt (c₀ t))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ A, (P.problem fun _ _ => ()).IsSolution (c₀ t, A) →
      P.IsDetectedAt 𝓠 (c₀ t) A)
    (hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ A, (P.problem fun _ _ => ()).IsSolution (c₀ t, A) →
      ∀ L, (P.problem fun _ _ => ()).IsLinearization (c₀ t, A) L → Surjective fun J => L (0, J))
    {k : ℕ} (hk0 : k ≠ 0) {l : Λ} {A : M → FormSpace} (hA : F.IsConnection A)
    (hk : (P.problem fun _ _ => ()).HasDimension (l, A) (k + finrank ℝ Λ)) :
    ∃ (n : ℕ) (R : Fin n → 𝓠) (c : ℝ → Λ × (Fin n → ℝ)) (hc : ContDiff ℝ ∞ c),
      (∀ t < 1 / 4, c t = (c₀ 0, 0)) ∧ (∀ t > 3 / 4, c t = (c₀ 1, 0)) ∧
      (∀ t, (P.withCoefficients fun i => h𝓠 _ (R i).2).IsTameAt (c t)) ∧
      ∀ t A, (((P.withCoefficients fun i => h𝓠 _ (R i).2).comp hc).problem
        fun _ _ => ()).IsSolution (t, A) → (∃ C, F.HasGap A C) ∧
          ∀ L, (((P.withCoefficients fun i => h𝓠 _ (R i).2).comp hc).problem
            fun _ _ => ()).IsLinearization (t, A) L → Surjective L ∧ finrank ℝ L.ker = k + 1 := by
  obtain ⟨n, R, hR⟩ := exists_isTameAt_and_surjective (isCompact_Icc.image hc₀.continuous) h𝓠 hT
    (forall_mem_image.2 hP) (forall_mem_image.2 h)
  exact ⟨n, R, exists_regular_path_of_eventually hs hs' hpos hc₀ hend hk0 hA hk
    (fun i => h𝓠s _ (R i).2) hR⟩

end FurtherProofs.InstantonKnot.Family
