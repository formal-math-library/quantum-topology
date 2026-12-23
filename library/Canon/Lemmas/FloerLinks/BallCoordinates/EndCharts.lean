/-
The charts of the two boundary spheres given by product coordinates.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartStandard
import Canon.Lemmas.FloerLinks.BallCoordinates.BottomBoundary
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Charts at the two ends

A positive map of the sphere onto the boundary of a linked ball turns a chart of the sphere minus
a point off the link into a chart of the boundary.  So product coordinates and a chart of the
sphere give link charts of the inner and of the outer ball.

## Main results

* `FloerLinks.Ball.isChart_comp_sphereChart`: the chart.
* `FloerLinks.Ball.exists_endCharts`: the two link charts.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ E')
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)), c.orientation = o'.toFun (f x) ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

/-- A positive map of the sphere onto the boundary carries a chart of the sphere to a chart of
the boundary. -/
theorem isChart_comp_sphereChart {X : BallLink} {j : S₃ → X.space}
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hb : (sphereOrientation 3).IsBoundary j X.orientation)
    {q : S₃} {τ : EuclideanSpace ℝ (Fin 3) → S₃} (hτ : IsSphereChart q τ)
    (hq : j q ∉ X.link.carrier) : X.IsChart (j q) (j ∘ τ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨-, hemb, hrange, hinj, h, hor⟩ := hb
  obtain ⟨hτs, hτi, hτr, hτo⟩ := hτ
  have hd : ∀ x, mfderiv (𝓡 3) (𝓡∂ 4) (j ∘ τ) x =
      (mfderiv (𝓡 3) (𝓡∂ 4) j (τ x)).comp (mfderiv (𝓡 3) (𝓡 3) τ x) := fun x =>
    mfderiv_comp x ((hj _).mdifferentiableAt (by simp)) ((hτs x).mdifferentiableAt (by simp))
  refine ⟨hrange ▸ mem_range_self q, hq, hj.comp hτs, hemb.injective.comp hτi,
    fun x v w e => ?_, ?_, fun x ν hν => ?_⟩
  · rw [hd] at e
    obtain ⟨A, hA, -⟩ := hτo x
    refine A.injective ?_
    rw [hA, hA]
    exact hinj _ e
  · rw [range_comp, hτr, image_compl_eq_range_sdiff_image hemb.injective, image_singleton, hrange]
  · let std := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    obtain ⟨b, hbo, hb⟩ := exists_basis_of_preservesAt (hτo x) rfl
      (b := (std : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡 3) x))) (by
        show std.orientation = _
        rw [Basis.orientation_reindex]
        rfl)
    let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) → TangentSpace (𝓡∂ 4) (j (τ x)) :=
      Fin.cons ν fun i => mfderiv (𝓡 3) (𝓡∂ 4) j (τ x) (b i)
    have hli : LinearIndependent ℝ v := by
      refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' _
        (LinearMap.ker_eq_bot.2 (hinj (τ x))), fun hmem => ?_⟩
      refine IsOutwardPointing.notMem_range_mfderiv BoundarylessManifold.isInteriorPoint
        ((hj (τ x)).mdifferentiableAt (by simp)) hν ?_
      have hle : Submodule.span ℝ (range fun i => mfderiv (𝓡 3) (𝓡∂ 4) j (τ x) (b i)) ≤
          LinearMap.range (mfderiv (𝓡 3) (𝓡∂ 4) j (τ x)).toLinearMap :=
        Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨b i, rfl⟩)
      exact hle hmem
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨Fin.cast h 0⟩
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
        (TangentSpace (𝓡∂ 4) (j (τ x))) :=
      basisOfLinearIndependentOfCardEqFinrank
        (hli.comp (Fin.cast h.symm) (Fin.cast_injective _)) (Fintype.card_fin _)
    have hc : ∀ k, c k = v (Fin.cast h.symm k) := fun k =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k
    have hc0 : c (Fin.cast h 0) = ν := by rw [hc]; rfl
    have hco := (hor (τ x) b c (hc0 ▸ hν) fun i => by rw [hc]; rfl).1 hbo
    refine ⟨c, fun i => ?_, hco⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [hc]
      rfl
    · rw [hd, hc]
      obtain ⟨l, rfl⟩ :=
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))).surjective k
      show mfderiv (𝓡 3) (𝓡∂ 4) j (τ x) (b l) = mfderiv (𝓡 3) (𝓡∂ 4) j (τ x) _
      congr 1
      refine (Eq.trans ?_ (hb l).symm).trans ?_
      · simp
      · refine congrArg (mfderiv (𝓡 3) (𝓡 3) τ x) ?_
        show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) l = _
        rw [Basis.reindex_apply]
        exact (congrFun (EuclideanSpace.basisFun (Fin 3) ℝ).coe_toBasis _).trans
          (EuclideanSpace.basisFun_apply _ _ _)

/-- **The charts at the two ends.** -/
theorem exists_endCharts {X Y : BallLink} {f : BallCobordism X Y} {Θ : S₃ × ℝ → Y.space}
    (hΘ : f.IsAnnulusChart Θ) {q : S₃} {τ : EuclideanSpace ℝ (Fin 3) → S₃}
    (hτ : IsSphereChart q τ) (hq : ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier) :
    ∃ (c : LinkChart X) (c' : LinkChart Y), f.embedding c.point = Θ (q, 0) ∧
      (∀ x, f.embedding (c.toFun x) = Θ (τ x, 0)) ∧ c'.point = Θ (q, 1) ∧
      ∀ x, c'.toFun x = Θ (τ x, 1) := by
  have hsub : f.surface.boundary ⊆ f.surface.carrier := by
    obtain ⟨S, _, _, _, _, _, _, ι, -, -, -, hc, hb, -⟩ := f.surface.exists_parametrization'
    rw [hc, hb]
    exact image_subset_range _ _
  obtain ⟨j, hjs, hj, hjb⟩ := exists_isBoundary_bottom hΘ
  obtain ⟨hs, -, -, -, htop, -, -⟩ := hΘ
  have hs1 : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p : S₃ => Θ (p, 1) :=
    hs.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun p =>
      ⟨mem_univ _, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨c, hc, hc'⟩ := exists_linkChart X (j q) _ (isChart_comp_sphereChart hjs hjb hτ
    fun h => hq 0 (left_mem_Icc.2 zero_le_one) (hsub (by
      rw [f.boundary_eq', ← hj q]
      exact Or.inr (mem_image_of_mem _ h))))
  obtain ⟨d, hd, hd'⟩ := exists_linkChart Y (Θ (q, 1)) _ (isChart_comp_sphereChart hs1 htop hτ
    fun h => hq 1 (right_mem_Icc.2 zero_le_one) (hsub (f.boundary_eq' ▸ Or.inl h)))
  exact ⟨c, d, by rw [hc, hj], fun x => by rw [hc']; exact hj _, hd, fun x => congrFun hd' x⟩

end FloerLinks.Ball

end
