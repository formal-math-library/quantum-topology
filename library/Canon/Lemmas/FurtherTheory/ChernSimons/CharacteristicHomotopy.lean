/-
The class of characteristic differential cocycles and independence of the classifying map.
-/
import Canon.Lemmas.ChernSimons.Universal.Classifying
import Canon.Lemmas.ChernSimons.Universal.LevelCochain
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicCocycle
import Canon.Lemmas.Geometry.Manifold.CylinderCochain

/-!
# The class and homotopies of the classifying map

The integral cocycle `f^*c` has the class `γ(P)` of the bundle. A smooth homotopy of the classifying
map changes a characteristic cocycle by a coboundary, and over a manifold of dimension less than the
degree so does every change of the classifying map.

## Main results

* `FurtherTheory.CharacteristicCocycle.cocycle_sub_pulledCochain_mem`: the class of the cocycle.
* `FurtherTheory.CharacteristicCocycle.exists_eq_add_coboundary`: the coboundary of a homotopy.
* `FurtherTheory.CharacteristicCocycle.exists_eq_add_coboundary_of_finrank_le`: independence of the
  classifying map.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

section Chain

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N] {k : ℕ}

/-- A form that is pulled back from `N` integrates to zero over `[0, 1] × z`. -/
theorem chainIntegral_crossOne_pullback_snd (Ω : (x : N) → TangentSpace J x [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (z : SmoothSimplex J N k →₀ ℤ) :
    chainIntegral (𝓘(ℝ, ℝ).prod J) (pullback (𝓘(ℝ, ℝ).prod J) J (fun z : ℝ × N => z.2) Ω)
      (crossOne k (Finsupp.single SmoothSimplex.unitPath 1) z) = 0 := by
  rw [← chainIntegral_pushChain contMDiff_snd]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, add_zero]
  | single σ a =>
    rw [← Finsupp.smul_single_one σ a]
    simp only [map_smul]
    obtain ⟨f, hf, rfl⟩ := σ.exists_eq_map_standard
    rw [← pushChain_single hf, pushChain_crossOne_pushChain,
      pushChain_congr _ (hf.comp contMDiff_snd) (fun _ => rfl),
      ← pushChain_pushChain contMDiff_snd hf, chainIntegral_pushChain_eq_zero hf (by simp),
      smul_zero]

variable [IsManifold J ∞ N]

/-- A coboundary of singular cochains is a coboundary on smooth chains. -/
theorem linearCombination_mem_smoothCoboundaries
    {φ : AlgebraicTopology.singularCochain N ℤ (k + 1)}
    (hφ : φ ∈ AlgebraicTopology.singularCoboundariesB ℤ N ℤ (k + 1)) :
    Finsupp.linearCombination ℤ (fun σ : SmoothSimplex J N (k + 1) => φ σ.toSingular) ∈
      smoothCoboundaries J N k := by
  obtain ⟨b, rfl⟩ := hφ
  exact ⟨Finsupp.linearCombination ℤ b ∘ₗ toSingularChain k,
    LinearMap.ext fun z => (linearCombination_coboundary_eq_chainBoundary b z).symm⟩

end Chain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : ChernSimons.UniversalData I G ξ lam}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {hA : P.IsConnection I IP hP A}

namespace CharacteristicCocycle

/-- The class of the integral cocycle is the class `γ` under every classifying map. -/
theorem cocycle_sub_pulledCochain_mem [NormalSpace X] [ParacompactSpace X] {n : ℕ}
    {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)} {u : UniversalCocycle D γ}
    (x : CharacteristicCocycle D hA u) {g : C(X, BG)}
    (hg : letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ P.proj g)
    {α : AlgebraicTopology.singularCocyclesB ℤ BG ℤ (n + 1)}
    (hα : (Submodule.Quotient.mk α : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)) = γ) :
    x.cocycle.1 - pulledCochain IX g α.1 ∈ smoothCoboundaries IX X n := by
  obtain ⟨g₀, hg₀, α₀, hα₀, b, hb⟩ := u.cocycle_class
  let f : C(X, D.B) := ⟨x.base, x.contMDiff_base.continuous⟩
  have h : (g₀.comp f).Homotopic g := by
    let _ : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
    let _ : MulAction G D.bundle.E := MulAction.compHom D.bundle.E (MulEquiv.inv' G).toMonoidHom
    exact (hg₀.comp P.isPrincipalBundle_inv ⟨x.map, x.contMDiff_map.continuous⟩
      (fun g q => x.map_smul g⁻¹ q) f fun q => (x.base_proj q).symm).homotopic hg
  have h₁ : x.cocycle.1 - pulledCochain IX (g₀.comp f) α₀.1 ∈ smoothCoboundaries IX X n := by
    refine ⟨b ∘ₗ pushChain x.contMDiff_base n, LinearMap.ext fun C => ?_⟩
    have hC := LinearMap.congr_fun hb (pushChain x.contMDiff_base (n + 1) C)
    rw [LinearMap.sub_apply, x.cocycle_eq, ← pulledCochain_pushChain x.contMDiff_base]
    refine Eq.trans ?_ hC
    simp only [LinearMap.lcomp_apply, LinearMap.comp_apply, chainBoundary_pushChain]
  have h₂ : pulledCochain IX (g₀.comp f) α₀.1 - pulledCochain IX g α.1 ∈
      smoothCoboundaries IX X n := by
    obtain ⟨H⟩ := h
    have h₃ := linearCombination_mem_smoothCoboundaries (J := IX)
      (AlgebraicTopology.singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ (n + 1) H α₀)
    obtain ⟨β, hβ⟩ : α₀.1 - α.1 ∈ AlgebraicTopology.singularCoboundariesB ℤ BG ℤ (n + 1) :=
      (Submodule.Quotient.eq ((AlgebraicTopology.singularCoboundariesB ℤ BG ℤ (n + 1)).submoduleOf
        (AlgebraicTopology.singularCocyclesB ℤ BG ℤ (n + 1)))).1 (hα₀.trans hα.symm)
    have h₄ := linearCombination_mem_smoothCoboundaries (J := IX)
      (φ := AlgebraicTopology.singularCochainMap ℤ ℤ (n + 1) g (α₀.1 - α.1))
      ⟨AlgebraicTopology.singularCochainMap ℤ ℤ n g β, by
        rw [← AlgebraicTopology.singularCochainMap_singularCoboundary, hβ]⟩
    convert add_mem h₃ h₄ using 1
    refine LinearMap.ext fun z => ?_
    simp [Finsupp.linearCombination_apply, mul_sub, Finsupp.sum_sub, map_sub]
  simpa using add_mem h₁ h₂

variable {m : ℕ} {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (m + 2)}
  {u : UniversalCocycle D (n := m + 1) γ} (x y : CharacteristicCocycle D hA u)

/-- Along a homotopy of the classifying map the cocycle changes by a coboundary. -/
theorem exists_eq_add_coboundary {K : ℝ × P.E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K)
    (hKg : ∀ (g : G) t p, K (t, op g • p) = op g • K (t, p)) (h₀ : ∀ p, K (0, p) = x.map p)
    (h₁ : ∀ p, K (1, p) = y.map p) :
    ∃ (e : (SmoothSimplex IX X (m + 1) →₀ ℤ) →ₗ[ℤ] ℤ) (k : (SmoothSimplex IX X m →₀ ℤ) →+ ℝ),
      y.curvature = x.curvature ∧
      (∀ C, y.cocycle.1 C = x.cocycle.1 C + e (chainBoundary (m + 1) C)) ∧
      ∀ C, y.cochain C = x.cochain C - e C - k (chainBoundary m C) := by
  let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
  have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
  have hR := hA.prod 𝓘(ℝ, ℝ) ℝ
  obtain ⟨Z, hZ⟩ := exists_of_map hR u (F := K) hK fun g p => hKg g p.1 p.2
  have hs (t : ℝ) : ContMDiff IX (𝓘(ℝ, ℝ).prod IX) ∞ fun m : X => (t, m) :=
    contMDiff_const.prodMk contMDiff_id
  have hφ (t : ℝ) : (fun p : P.E => ((t, p) : ℝ × P.E)) ∈ PrincipalBundle.connectionMaps
      (P := P.prod ℝ (Homeomorph.refl (ℝ × X))) (IP := 𝓘(ℝ, ℝ).prod IP)
      (fun p : (P.prod ℝ (Homeomorph.refl (ℝ × X))).E => A (show ℝ × P.E from p).2 ∘L
        mfderiv (𝓘(ℝ, ℝ).prod IP) IP
          (fun q : (P.prod ℝ (Homeomorph.refl (ℝ × X))).E => (show ℝ × P.E from q).2) p) A := by
    refine ⟨contMDiff_const.prodMk contMDiff_id, fun g p => rfl, fun p => ?_⟩
    refine ContinuousLinearMap.ext fun v => congrArg (A p) ?_
    exact congrArg (fun L : EP →L[ℝ] EP => L v) ((mfderiv_comp p
      (g := fun q : ℝ × P.E => q.2) (f := fun p : P.E => (t, p))
      (contMDiff_snd (n := ∞).mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞)
        (by simp))).symm.trans mfderiv_id)
  have c₀ := Z.eq_pushChain x (hφ 0) (hs 0) (fun _ => rfl) fun q => by rw [hZ, h₀]
  have c₁ := Z.eq_pushChain y (hφ 1) (hs 1) (fun _ => rfl) fun q => by rw [hZ, h₁]
  let prism (j : ℕ) : (SmoothSimplex IX X j →₀ ℤ) →ₗ[ℤ]
      (SmoothSimplex (𝓘(ℝ, ℝ).prod IX) (ℝ × X) (j + 1) →₀ ℤ) :=
    crossOne j (Finsupp.single SmoothSimplex.unitPath 1)
  have hprism (j : ℕ) (C : SmoothSimplex IX X (j + 1) →₀ ℤ) :
      pushChain (hs 1) (j + 1) C = pushChain (hs 0) (j + 1) C +
        (chainBoundary (j + 1) (prism (j + 1) C) + prism j (chainBoundary j C)) := by
    have h := chainBoundary_crossOne j SmoothSimplex.unitPath C
    rw [pushChain_congr (f := fun m : X => (SmoothSimplex.unitPath.1 (stdSimplex.vertex 1), m)) _
        (hs 1) fun m => by rw [SmoothSimplex.unitPath_vertex_one],
      pushChain_congr (f := fun m : X => (SmoothSimplex.unitPath.1 (stdSimplex.vertex 0), m)) _
        (hs 0) fun m => by rw [SmoothSimplex.unitPath_vertex_zero]] at h
    rw [h, add_sub_cancel]
  have hc : y.curvature = x.curvature :=
    ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP
      (y.pullback_curvature.trans x.pullback_curvature.symm)
  have hZc : Z.curvature = pullback (𝓘(ℝ, ℝ).prod IX) IX (fun z : ℝ × X => z.2) x.curvature := by
    obtain ⟨Z', hZ'⟩ := exists_of_map hR u (F := fun q : ℝ × P.E => x.map q.2)
      (x.contMDiff_map.comp contMDiff_snd) fun g p => x.map_smul g p.2
    exact (ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) (hP.prod 𝓘(ℝ, ℝ) ℝ)
      (Z.pullback_curvature.trans Z'.pullback_curvature.symm)).trans
        (x.eq_pushChain Z' (φ := fun q : ℝ × P.E => q.2)
          ⟨contMDiff_snd, fun _ _ => rfl, fun _ => rfl⟩ contMDiff_snd (fun _ => rfl)
          fun q => by rw [hZ']).1
  refine ⟨Z.cocycle.1 ∘ₗ prism (m + 1), -Z.cochain.comp (prism m).toAddMonoidHom, hc, fun C => ?_,
    fun C => ?_⟩
  · have h : Z.cocycle.1 (chainBoundary (m + 2) (prism (m + 2) C)) = 0 :=
      LinearMap.congr_fun Z.cocycle.2 _
    rw [c₁.2.1, c₀.2.1, hprism, map_add, map_add, h, zero_add]
    rfl
  · rw [c₁.2.2, c₀.2.2, hprism, map_add, map_add, Z.cochain_boundary, hZc,
      chainIntegral_crossOne_pullback_snd]
    show _ = _ - (Z.cocycle.1 (prism (m + 1) C) : ℝ) - -Z.cochain (prism m (chainBoundary m C))
    ring

/-- **Independence of the classifying map.** Over a manifold of dimension less than the degree two
classifying maps give cocycles that differ by a coboundary. -/
theorem exists_eq_add_coboundary_of_finrank_le [FiniteDimensional ℝ EX] [T2Space X]
    [SecondCountableTopology X] (hdim : Module.finrank ℝ EX ≤ m + 1) :
    ∃ (e : (SmoothSimplex IX X (m + 1) →₀ ℤ) →ₗ[ℤ] ℤ) (k : (SmoothSimplex IX X m →₀ ℤ) →+ ℝ),
      y.curvature = x.curvature ∧
      (∀ C, y.cocycle.1 C = x.cocycle.1 C + e (chainBoundary (m + 1) C)) ∧
      ∀ C, y.cochain C = x.cochain C - e C - k (chainBoundary m C) := by
  have h₀ := PrincipalBundle.isConnection_comp_mfderiv hP x.contMDiff_map x.map_smul D.isConnection
  have h₁ := PrincipalBundle.isConnection_comp_mfderiv hP y.contMDiff_map y.map_smul D.isConnection
  obtain ⟨K, hK, hKg, hKA⟩ : ∃ K : ℝ × P.E → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K ∧
      (∀ (g : G) t p, K (t, op g • p) = op g • K (t, p)) ∧
      ∀ q, D.connection (K q) ∘L mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q =
        Transgression.segment _ _ q := by
    let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    obtain ⟨K, hK⟩ := (u.classifies (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod IP)
      (P.prod ℝ (Homeomorph.refl (ℝ × X))) (hP.prod 𝓘(ℝ, ℝ) ℝ) _
      (PrincipalBundle.isConnection_universalConnectionSegment h₀ h₁)).1
      (show Module.finrank ℝ (ℝ × EX) ≤ _ by rw [Module.finrank_prod, Module.finrank_self]; omega)
    exact ⟨K, hK.1, fun g t p => hK.2.1 g (t, p), hK.2.2⟩
  have hend (t : ℝ) {B : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} :=
    D.slice_mem_connectionMaps hK hKg (fun q v => DFunLike.congr_fun (hKA q) v) t (B := B)
  have hK₀ := hend 0 (B := _) fun p v => by rw [sub_zero, one_smul, zero_smul, add_zero]
  have hK₁ := hend 1 (B := _) fun p v => by rw [sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨a, ha⟩ := exists_of_map hA u hK₀.1 hK₀.2.1
  obtain ⟨b, hb⟩ := exists_of_map hA u hK₁.1 hK₁.2.1
  obtain ⟨L, hL, hL₀, hL₁⟩ := (u.classifies IX IP P hP _ h₀).2 hdim _
    ⟨x.contMDiff_map, x.map_smul, fun _ => rfl⟩ _ hK₀
  obtain ⟨M, hM, hM₀, hM₁⟩ := (u.classifies IX IP P hP _ h₁).2 hdim _ hK₁ _
    ⟨y.contMDiff_map, y.map_smul, fun _ => rfl⟩
  obtain ⟨e₁, k₁, h₁, c₁, d₁⟩ :=
    x.exists_eq_add_coboundary a hL.1 hL.2.1 hL₀ fun p => by rw [hL₁, ha]
  obtain ⟨e₂, k₂, h₂, c₂, d₂⟩ :=
    a.exists_eq_add_coboundary b hK hKg (fun p => by rw [ha]) fun p => by rw [hb]
  obtain ⟨e₃, k₃, h₃, c₃, d₃⟩ :=
    b.exists_eq_add_coboundary y hM.1 hM.2.1 (fun p => by rw [hM₀, hb]) hM₁
  refine ⟨e₁ + e₂ + e₃, k₁ + k₂ + k₃, h₃.trans (h₂.trans h₁), fun C => ?_, fun C => ?_⟩
  · simp only [c₃, c₂, c₁, LinearMap.add_apply, add_assoc]
  · simp only [d₃, d₂, d₁, LinearMap.add_apply, AddMonoidHom.add_apply, Int.cast_add]
    ring

end CharacteristicCocycle

end FurtherTheory

end
