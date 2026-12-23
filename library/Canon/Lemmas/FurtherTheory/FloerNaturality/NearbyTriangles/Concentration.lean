/-
Triangles for nearby surfaces meet the regions of the basepoints where they concentrate.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.BubbledCore
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.DivisorCount
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Divisors
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Meets
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Taming
import Canon.Lemmas.FloerAnalysis.CONT.UniformSmallEnergy

/-!
# Concentration of triangles for nearby surfaces

Triangles of families for nearby surfaces, followed by the comparison maps, are triangles of the
same classes that meet divisors as holomorphic triangles do.  When the families have a limit, they
are tamed with one constant, so that these maps meet the region of a basepoint where the Dirichlet
integral of the triangles concentrates.

## Main results

* `isTamedAt_comp`: taming, read on the nearby surface.
* `exists_isPositiveTriangle_comparison`: the triangles read on the fixed surface.
* `IsTriangleFamilyLimit.exists_taming_cornerForm`: one constant for the families and all charts.
* `IsTriangleFamilyLimit.meetsAtConcentration`: the meeting.
-/

open Complex Filter Set Function Metric HeegaardFloer FloerAnalysis
open HeegaardFloer.ModuliTransport SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

section Taming

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {V W : Set (SymmetricProductSpace S d)}

/-- **Taming on the nearby surface.**  A map of the plane solves at a point the equation of a
structure that is on `V` the complex structure carried back by `Φ a` and off `V` tamed with a
constant.  Followed by `Φ a` it is tamed there, with a constant that depends besides on how the map
of the surfaces changes lengths. -/
theorem isTamedAt_comp (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (ha : a ∈ U) (hWV : W ⊆ V)
    {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (hg : ∀ (x : S) (v : ℂ), (g' a).inner (h a x) (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v)
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v) ≤ C * g.inner x v v)
    {J : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ x ∈ V, J x = pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d))
      0 x)
    (htame : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ,
      mkDeriv p w = J (SymmetricProductSpace.mk p) (mkDeriv p v) →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C' * ∑ k, g.inner (p k) (I * v k) (w k))
    {v : ℝ × ℝ → SymmetricProductSpace S d} {z : ℝ × ℝ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z)
    (heq : planeVel v z (0, 1) = J (v z) (planeVel v z (1, 0))) :
    IsTamedAt (g' a) (C * C' + 2) (fun w => Φ a (v w)) z := by
  set dh : S → ℂ → ℂ := fun p v => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) p v with hdh
  have hvel : ∀ ξ, planeVel (fun w => Φ a (v w)) z ξ = (show Fin d → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) (v z) (planeVel v z ξ)) := fun ξ =>
    ContinuousLinearMap.ext_iff.1 (mfderiv_comp z ((Φ a).mdifferentiable (by simp) _) hv) ξ
  intro q ξ ζ hq hqinj hξ hζ
  obtain ⟨p, rfl⟩ : ∃ p : Fin d → S, (fun k => h a (p k)) = q :=
    ⟨fun k => (h a).symm (q k), funext fun k => (h a).apply_symm_apply (q k)⟩
  have hvec : ∀ ξ : Fin d → ℂ, ∃ χ : Fin d → ℂ, (fun k => dh (p k) (χ k)) = ξ := fun ξ => by
    choose χ hχ using fun k => mfderiv_surjective (h a) (p k) (ξ k)
    exact ⟨χ, funext hχ⟩
  obtain ⟨χ, rfl⟩ := hvec ξ
  obtain ⟨χ', rfl⟩ := hvec ζ
  set N : Fin d → ℂ → ℝ := fun k w => metricAt (g' a) (h a (p k)) (dh (p k) w) (dh (p k) w)
  have hA : ∀ k, metricAt (g' a) (h a (p k)) (I * dh (p k) (χ k)) (dh (p k) (χ' k)) =
      g.inner (p k) (I * χ k) (χ' k) := fun k => hF.area_eq a ha _ _ _
  simp only [hA]
  have hnn : 0 ≤ ∑ k, (N k (χ k) + N k (χ' k)) := Finset.sum_nonneg fun k _ =>
    add_nonneg (inner_surface_self_nonneg _ _ _) (inner_surface_self_nonneg _ _ _)
  have hpu : tupleMap h Φ a p = v z := (congrArg (Φ a).symm hq).trans ((Φ a).symm_apply_apply _)
  by_cases hzV : v z ∈ V
  · have hI : (fun k => dh (p k) (χ' k)) = I • fun k => dh (p k) (χ k) :=
      (bijective_mkDeriv hqinj).1 (by
        rw [hζ, mkDeriv_smul_I, hξ, hvel, hvel, heq, hJ _ hzV]
        exact intertwines_pullbackPath (Φ a) _ 0 (v z) _)
    have hsum : ∑ k, (N k (χ k) + N k (χ' k)) = 2 * ∑ k, g.inner (p k) (I * χ k) (χ' k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : dh (p k) (χ' k) = I * dh (p k) (χ k) := congrFun hI k
      have hinv : ∀ Y : ℂ, metricAt (g' a) (h a (p k)) (I * Y) (I * Y) =
          metricAt (g' a) (h a (p k)) Y Y := fun Y => hF.invariant a ha _ _ _
      simp only [N, ← hA k, hk, hinv]
      ring
    refine hsum.trans_le (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact le_add_of_nonneg_left (mul_pos hC hC').le
  · have hp : SymmetricProductSpace.mk p = v z := by
      rw [← comparisonMap_tupleMap (h := h) (Φ := Φ) a p, hpu]
      exact hF.comparisonMap_of_notMem ha fun h' => hzV (hWV h')
    have hpW : SymmetricProductSpace.mk p ∉ W := fun h' => hzV (hp ▸ hWV h')
    have hθ : ∀ (ξ' : Fin d → ℂ) (c : ℝ × ℝ), mkDeriv (fun k => h a (p k))
        (fun k => dh (p k) (ξ' k)) = planeVel (fun w => Φ a (v w)) z c →
        mkDeriv p ξ' = planeVel v z c := fun ξ' c hc => by
      rw [← hF.mfderiv_tupleMap_of_notMem ha hpW]
      refine mfderiv_injective (Φ a) _ ?_
      rw [mfderiv_apply_tupleMap, hpu]
      exact hc.trans (hvel c)
    have hle := htame p (hp ▸ hzV) χ χ' (by rw [hθ χ' _ hζ, hθ χ _ hξ, hp]; exact heq)
    have hY : 0 ≤ ∑ k, g.inner (p k) (I * χ k) (χ' k) :=
      nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun k _ => add_nonneg
        (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)).trans hle) hC'
    refine (Finset.sum_le_sum fun k _ => add_le_add (hg (p k) (χ k)) (hg (p k) (χ' k))).trans ?_
    simp only [← mul_add, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hle hC.le).trans ?_
    linarith

end Taming

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)

include hF hWV

/-- **The triangle read on the fixed surface.**  A triangle of a family that is nearly symmetric
through `Φ a`, followed by the comparison map, is a triangle of its class that meets divisors as
holomorphic triangles do. -/
theorem exists_isPositiveTriangle_comparison {a : P} {r : ℝ} (hr : ball a₀ r ⊆ U)
    (ha : a ∈ ball a₀ r) {i j l : Fin N} {x y v : SymmetricProductSpace D.Surface D.d}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K)
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    ∃ f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ z, f z = comparisonMap h Φ a (u z)) ∧ IsPositiveTriangle Δ ψ f := by
  have : CompactSpace (T a) := (h a).toHomeomorph.compactSpace
  have haU := hr ha
  obtain ⟨f, hf, huf⟩ := exists_homotopicWith_comparisonMap hF hWV hr ha hu.choose
  have hfW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v f := by simpa using huf.some.prop 1
  have hext : ∀ z, diskExtension f z = comparisonMap h Φ a (diskExtension u z) := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hf _
  have hoff := fun {q : D.Surface} (hq : q ∈ divisorPoints Δ) =>
    (⟨image_notMem_familySet hF haU hq.1, hF.mk_mem_image_of_divisor haU hWV hq.2⟩ :
      h a q ∈ divisorPoints (dataAt hF haU hWV))
  obtain ⟨ψ', hu', -⟩ := exists_class_comp hF hWV hr ha hu
  have hpos := isPositiveTriangle_of_mem_triangleModuli
    (isTriangleFamily_pullbackFamily_symm hF haU hWV i j l hK) hu'
  have hiff : ∀ (q : D.Surface) (z : ℂ), q ∈ points (diskExtension f z) ↔ h a q ∈ points
      (diskExtension (((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u) z) :=
    fun q z => by
      rw [hext, IsTrivialisedFamily.mem_points_comparisonMap, MaslovTransport.diskExtension_comp]
      rfl
  refine ⟨f, hf, ⟨hfW, (Quot.sound huf.symm).trans hu.choose_spec.1⟩, fun q hq m hm => ?_,
    fun q hq z hz hqz O hO => ?_⟩
  · simp only [hext]
    exact finite_and_ncard_comparison_le hF hWV hr ha hK hu hq.1 hq.2 hm
  · simp only [hiff] at hqz ⊢
    exact (h a).continuous.continuousAt.eventually (hpos.persist _ (hoff hq) z hz hqz O hO)

variable {R : ℝ} {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil

/-- **One constant for all charts.**  When families have a limit, their triangles, followed by the
diffeomorphisms to the nearby surfaces, are eventually tamed with one constant in every turned and
translated chart, and meet the diagonal at isolated points of the open strip. -/
theorem IsTriangleFamilyLimit.exists_taming_cornerForm
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀) :
    ∃ C > 0, ∀ᶠ o in 𝔩, ∀ {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ → ∀ {r : ℂ}, ‖r‖ = 1 → ∀ t : ℝ,
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        IsTamedAt (g' (τ o)) C
          (fun w => Φ (τ o) (Bubble.shiftTime (cornerForm r (diskExtension u)) t w)) z ∧
        ∀ᶠ w in 𝓝[≠] z, (points
          (Φ (τ o) (Bubble.shiftTime (cornerForm r (diskExtension u)) t w))).Nodup := by
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C', hC', htame⟩ := hlim.exists_eventually_sum_sq_le hVo hdiag
  obtain ⟨C, hC, hlen⟩ : ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝 a₀, ∀ (x : D.Surface) (v : ℂ),
      Nonempty (Fin D.d) → (g' t).inner (h t x) (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v) ≤ C * Δ.metric.inner x v v := by
    rcases isEmpty_or_nonempty (Fin D.d) with hd | hd
    · exact ⟨1, one_pos, Eventually.of_forall fun _ _ _ h => (hd.false h.some).elim⟩
    · have : NeZero D.d := ⟨(Fin.pos_iff_nonempty.2 hd).ne'⟩
      obtain ⟨C, hC, hev⟩ := hF.exists_eventually_inner_le hg
      exact ⟨C, hC, hev.mono fun t ht x v _ => (ht x v).2⟩
  refine ⟨C * C' + 2, by positivity, ?_⟩
  filter_upwards [htame, hlim.tendsto_param.eventually hlen, hlim.tendsto_param.eventually
    (hF.isOpen_params.mem_nhds hF.base_mem), hlim.path, hlim.family]
    with o htame hlen ha hJ hK x y v ψ u hu r hr t z hz
  constructor
  · rcases isEmpty_or_nonempty (Fin D.d) with hd | hd
    · exact fun p b c _ _ _ _ => by simp
    have hsol := (isStripSolution_interior hK hu hr).translate_preimage t
    have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension u) (p + (0, t))) =
        Bubble.shiftTime (cornerForm r (diskExtension u)) t := funext fun p =>
      congrArg (cornerForm r (diskExtension u)) (Prod.ext (by simp) rfl)
    rw [hfun] at hsol
    have hmem := mem_puncturedTriangle_of_mem_ball
      (z := discChart r (((z + (0, t)).1 : ℂ) + (z + (0, t)).2 * I))
      (mem_ball_zero_iff.2 (norm_discChart_lt hr (by simpa using hz.1)))
    have hpt := hK.isNearlySymmetricThrough _ hmem
    have hzD : z ∈ (fun z : ℝ × ℝ => z + (0, t)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ) :=
      ⟨by simpa using hz.1, mem_univ _⟩
    exact isTamedAt_comp hF ha hWV hC hC' (fun x v => hlen x v hd)
      (hpt.eq_pullback 0 (left_mem_Icc.2 zero_le_one)) (htame _ hmem)
      ((hsol.contMDiffOn.contMDiffAt (inter_mem (hsol.isOpen.mem_nhds hzD)
        (Icc_prod_univ_mem_nhds hz))).mdifferentiableAt (by simp))
      (eq_apply_of_add_apply_eq_zero _ (hpt.isAlmostComplexPath.1 0 (left_mem_Icc.2 zero_le_one) _)
        (hsol.equation z ⟨hzD, hz⟩))
  · obtain ⟨ψ', hu'⟩ := comp_mem_triangleModuli hF ha hWV hu
    have hpath := fun k => (isNearlySymmetricThrough_iff hF ha hWV
      (intertwines_pullbackPath (Φ (τ o)).symm (J o k)).symm).1 (hJ k)
    have hgen := fun {b c : Fin N} (q : D.Generator b c) =>
      (⟨mapsTo_torus hF ha hWV b q.2.1, mapsTo_torus hF ha hWV c q.2.2⟩ : Φ (τ o) q.1 ∈
        torus (range ∘ (diagramAt hF ha).curve b) ∩ torus (range ∘ (diagramAt hF ha).curve c))
    obtain ⟨_, -, hnd⟩ := (dataAt hF ha hWV).exists_taming_cornerForm hij hjl hil (hpath 0)
      (hpath 1) (hpath 2) (isTriangleFamily_pullbackFamily_symm hF ha hWV i j l hK)
    refine (hnd (x := ⟨_, hgen x⟩) (y := ⟨_, hgen y⟩) (v := ⟨_, hgen v⟩) hu' hr t z
      hz).2.mono fun w hw => ?_
    simp only [Bubble.shiftTime, cornerForm, MaslovTransport.diskExtension_comp] at hw
    exact hw

/-- **The meeting.**  When families have a limit, their triangles, followed by the comparison maps,
meet the region of a basepoint where the Dirichlet integral of the triangles concentrates. -/
theorem IsTriangleFamilyLimit.meetsAtConcentration {τ : ℕ → P}
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R atTop τ J K a₀ J₀ K₀)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : ℕ → D.TriClass x y v}
    {u f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) (ψ n))
    (hf : ∀ n z, f n z = comparisonMap h Φ (τ n) (u n z)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {e : SymmetricProductSpace D.Surface D.d → E}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, E) ∞ e) : MeetsAtConcentration Δ e u f := by
  obtain ⟨C, hC, hev⟩ := hlim.exists_taming_cornerForm hF hWV hij hjl hil
  intro r hr a b hab χ t F O hχ hsol z hz δ hδ hwin q hq hconc
  obtain ⟨θ, hθ, m, hm⟩ := exists_subseq_meetsNear_comparison hF hWV hab he
    (hlim.tendsto_param.comp hχ.tendsto_atTop) hsol hC
    ((hχ.tendsto_atTop.eventually hev).mono fun n hn => hn (hu (χ n)) hr (t n)) hz hδ hwin hq hconc
  refine ⟨θ, hθ, m, ?_⟩
  convert hm using 3
  simp only [Bubble.shiftTime, cornerForm, diskExtension]
  split_ifs <;> exact hf _ _

end FurtherTheory.FloerNaturality
