/-
Neighbourhoods of the complex structure without spheres, for all surfaces of a family.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.TransitionPath
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbySpheres.NotAccumulating
import Canon.Lemmas.FloerTheory.GenericPaths.ContractibleNeighbourhood

/-!
# Uniform neighbourhoods without spheres

Let the surface vary in a trivialised family.  Near the base every nearly symmetric path that is
close to the complex structure of the base, where closeness does not depend on the parameter, lies
in a contractible neighbourhood of the complex structure of its surface without spheres of the
positive class through generators.  The neighbourhood consists of the structures all of whose
scalings are free of such spheres: scaling is a blend with the complex structure of the surface, so
it does not lead away from the complex structure of the base, near which there are no such spheres.

## Main results

* `FurtherTheory.FloerNaturality.tendsto_pullbackPath_scale`: scaled values stay near the complex
  structure.
* `FurtherTheory.FloerNaturality.exists_nhds_forall_isUnitSphere`: no spheres near a parameter.
* `FurtherTheory.FloerNaturality.exists_nhds_forall_isNeighbourhood`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric SymmetricProductSpace FloerAnalysis FloerAnalysis.Scaling
  HeegaardFloer.NearlySymmetricContractible FloerTheory.GenericPaths

namespace FurtherTheory.FloerNaturality

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The structure `J` scaled towards `i` is `N J N⁻¹` with `N = (1 - t) (i - J) + 2 J`. -/
theorem scaleToI_eq_blendStructure {t : ℝ} {J : E →L[ℝ] E} (hJ : J * J = -1)
    (hu : IsUnit (J + mulI E)) (ht : IsUnit (1 + t • deviation J)) (K : E →L[ℝ] E) :
    scaleToI t J = blendStructure (1 - t) K K (mulI E) J J := by
  have hI : mulI E * mulI E = -1 := mulI_mul_mulI
  have hc : (J + mulI E) * J = mulI E * (J + mulI E) := by rw [add_mul, mul_add, hJ, hI, add_comm]
  have hd : deviation J * (J + mulI E) = J - mulI E := by
    refine hu.mul_left_cancel ?_
    rw [deviation, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
    simp only [sub_mul, mul_add, add_mul, mul_sub, hJ, hI]
    abel
  have hN : blendDiff (1 - t) K K (mulI E) J - 0 + (J + J) =
      (1 + t • deviation J) * (J + mulI E) := by
    rw [add_mul, one_mul, smul_mul_assoc, hd, blendDiff]
    module
  rw [blendStructure, deformStructure, hN, Ring.inverse_mul (Or.inl ht), mul_assoc _ _ J, hc,
    scaleToI, ofDeviation]
  simp only [mul_assoc]
  rw [Ring.mul_inverse_cancel_left _ _ hu]

end Algebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}

/-- A scaled structure, pulled back to another surface, is a blended path. -/
theorem pullbackPath_scale
    (Φ : SymmetricProductSpace S' d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S d)
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) (hg : IsInvariantI g)
    {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hF : F ∈ structures V g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    pullbackPath Φ (fun _ => scale t F) =
      blendPath (1 - t) K K (pullbackPath Φ (complexStructurePath (SymmetricProductSpace S d)))
        (pullbackPath Φ fun _ => F) (pullbackPath Φ fun _ => F) := by
  refine (eq_pullbackPath fun s x v => ?_).symm
  set u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ :=
    ContinuousLinearEquiv.toUnit (Φ.mfderivToContinuousLinearEquiv (by simp) x)
  have hconj : ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      endAt J s (Φ x) = ↑u * endAt (pullbackPath Φ J) s x * ↑u⁻¹ := fun J => by
    rw [Units.eq_mul_inv_iff_mul_eq]
    exact ContinuousLinearMap.ext fun v => (intertwines_pullbackPath Φ J s x v).symm
  obtain ⟨h1, h2⟩ := isUnit_scaling hV hg hF (Φ x) ht
  have key := scaleToI_eq_blendStructure (E := Fin d → ℂ) (J := modelMap (F (Φ x)))
    (ContinuousLinearMap.ext fun v => hF.1.1 0 (left_mem_Icc.2 zero_le_one) (Φ x) v) h1 h2
    (↑u * endAt K s x * ↑u⁻¹)
  have h := hconj fun _ => F
  have h' := hconj (complexStructurePath (SymmetricProductSpace S d))
  have key' : scaleToI t (modelMap (F (Φ x))) * ↑u = ↑u * endAt (blendPath (1 - t) K K
      (pullbackPath Φ (complexStructurePath (SymmetricProductSpace S d)))
      (pullbackPath Φ fun _ => F) (pullbackPath Φ fun _ => F)) s x := by
    rw [← Units.eq_mul_inv_iff_mul_eq]
    refine key.trans (Eq.trans ?_ (blendStructure_conj u))
    rw [← h, ← h']
    rfl
  exact (ContinuousLinearMap.ext_iff.1 key' v).symm

/-- The values of a nearly symmetric path are nearly symmetric. -/
theorem eval_mem_structures {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : J s ∈ structures V g :=
  ⟨⟨fun _ _ => hJ.1.1 s hs, hJ.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
    fun _ _ => ⟨hs, mem_univ _⟩⟩, fun _ _ => hJ.2.1 s hs, fun _ _ => hJ.2.2 s hs⟩

/-- The structures all of whose scalings lie in an open set about the complex structure form a
contractible open neighbourhood of it. -/
theorem isOpen_contractibleSpace_scale
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) (hg : IsInvariantI g)
    (hne : (structures V g).Nonempty)
    {W : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} (hW : IsOpen W)
    (hW0 : complexStructure (SymmetricProductSpace S d) ∈ W) :
    (∃ W', IsOpen W' ∧ {F ∈ structures V g | ∀ t ∈ Icc (0 : ℝ) 1, scale t F ∈ W} =
        structures V g ∩ W') ∧
      complexStructure (SymmetricProductSpace S d) ∈
        {F ∈ structures V g | ∀ t ∈ Icc (0 : ℝ) 1, scale t F ∈ W} ∧
      ContractibleSpace {F ∈ structures V g | ∀ t ∈ Icc (0 : ℝ) 1, scale t F ∈ W} := by
  set U := {F ∈ structures V g | ∀ t ∈ Icc (0 : ℝ) 1, scale t F ∈ W}
  have hcU : complexStructure (SymmetricProductSpace S d) ∈ U := by
    obtain ⟨F, hF⟩ := hne
    refine ⟨scale_zero F ▸ scale_mem hV hg hF (left_mem_Icc.2 zero_le_one), fun t _ => ?_⟩
    rwa [scale_complexStructure]
  have ho : IsOpen {F : structures V g | ∀ t ∈ (univ : Set (Icc (0 : ℝ) 1)), scale t F.1 ∈ W} :=
    isOpen_iff_eventually.2 fun F hF => isCompact_univ.eventually_forall_of_forall_eventually
      fun t ht => ((continuous_scale hV hg).comp continuous_swap).continuousAt.eventually
        (hW.mem_nhds (hF t ht))
  obtain ⟨W', hW', hWW'⟩ := isOpen_induced_iff.1 ho
  refine ⟨⟨W', hW', Set.ext fun F => and_congr_right fun hF => ?_⟩, hcU, ?_⟩
  · exact Iff.trans ⟨fun h (t : Icc (0 : ℝ) 1) _ => h t t.2, fun h t ht => h ⟨t, ht⟩ trivial⟩
      (Set.ext_iff.1 hWW' ⟨F, hF⟩).symm
  have hscale : ∀ F ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, scale t F ∈ U := fun F hF t ht =>
    ⟨scale_mem hV hg hF.1 ht, fun s hs => by
      rw [scale_scale hV hg hF.1 ht]
      exact hF.2 _ ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, hcU⟩, ⟨⟨⟨fun p => ⟨scale (unitInterval.symm p.1).1 p.2.1,
    hscale _ p.2.2 _ (unitInterval.symm p.1).2⟩, ?_⟩, fun F => ?_, fun F => ?_⟩⟩⟩
  · exact ((continuous_scale hV hg).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk fun p => p.2.2.1))).subtype_mk _
  · refine Subtype.ext ?_
    show scale (unitInterval.symm 0).1 F.1 = F.1
    rw [unitInterval.symm_zero]
    exact scale_one hV hg F.2.1
  · refine Subtype.ext ?_
    show scale (unitInterval.symm 1).1 F.1 = _
    rw [unitInterval.symm_one]
    exact scale_zero _

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {ι : Type*} {l : Filter ι}

/-- The values of smooth paths that tend to a constant path tend to that value, at whatever times
they are taken. -/
theorem tendsto_constPath_eval {A : ι → EndomorphismPath 𝓘(ℝ, E) X}
    {A₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (hA : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (A i) x₀) (PathSpace.chartDomain E x₀))
    (hA₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients A₀ x₀) (PathSpace.chartDomain E x₀))
    (hconst : ∀ s, A₀ s = A₀ 0) (h : Tendsto A l (𝓝 A₀)) {s : ι → ℝ}
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    Tendsto (β := EndomorphismPath 𝓘(ℝ, E) X) (fun i _ => A i (s i)) l (𝓝 A₀) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun k hk => ?_
  obtain ⟨s₀, hs₀, hsk⟩ := isCompact_Icc.ultrafilter_le_nhds (k.map s)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hs)))
  refine tendsto_path_of_isSmoothLimit (E := E) (X := X) fun x₀ => ?_
  have hu := uniqueDiffOn_chartDomain (E := E) x₀
  have hc : IsSmoothLimit (k : Filter ι) (PathSpace.chartDomain E x₀)
      (fun i (_ : ℝ × E) => s i) fun _ => s₀ := by
    refine ⟨fun _ => contDiffOn_const, contDiffOn_const, fun q _ j => ?_⟩
    rcases j with _ | j
    · simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ (ℝ × E) ℝ).symm.continuous.tendsto s₀).comp
        ((show Tendsto s k (𝓝 s₀) from hsk).comp tendsto_fst)
    · simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply]
      exact tendsto_const_nhds
  have key := (isSmoothLimit_path hA hA₀ (h.mono_left hk) x₀).comp hu hu
    (hc.prodMk hu (.const hu contDiff_snd.contDiffOn)) (fun i q hq => ⟨hs i, hq.2⟩)
    fun q hq => ⟨hs₀, hq.2⟩
  refine key.congr (fun _ _ _ => rfl) fun q _ => ?_
  simp only [comp_apply, PathCoefficients.coefficients, (hconst q.1).trans (hconst s₀).symm]
  rfl

end Evaluation

section Family

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}

omit [CompactSpace S] in
/-- The diagonal of a surface of the family lies in the image of an open set about that of the
base. -/
theorem diagonal_subset_image (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hWV : W ⊆ V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) {a : E} (ha : a ∈ U) :
    SymmetricProductSpace.mk '' {p : Fin d → T a | ¬ Injective p} ⊆ Φ a '' V := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 := hF.mk_comp_mem_image ha hWV (hdiag ⟨fun k => (h a).symm (p k), fun hi =>
    hp (Injective.of_comp (f := (h a).symm) hi), rfl⟩)
  simpa only [Diffeomorph.apply_symm_apply] using h1

/-- **Scaled values stay near the complex structure.**  If nearly symmetric paths of nearby surfaces
tend, pulled back, to the complex structure, so do their values, scaled by any factors. -/
theorem tendsto_pullbackPath_scale (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hWV : W ⊆ V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (h₀ : referencePath Φ a₀ = complexStructurePath (SymmetricProductSpace S d)) {ι : Type*}
    {l : Filter ι} {τ : ι → E} (hτU : ∀ i, τ i ∈ U) (hτ : Tendsto τ l (𝓝 a₀))
    {J : ∀ i, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T (τ i)) d)}
    (hJ : ∀ i, IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ (τ i) '' V) (g' (τ i)) (J i))
    (hlim : Tendsto (fun i => pullbackPath (Φ (τ i)) (J i)) l
      (𝓝 (complexStructurePath (SymmetricProductSpace S d)))) {s r : ι → ℝ}
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => pullbackPath (Φ (τ i)) fun _ => scale (r i) (J i (s i))) l
      (𝓝 (complexStructurePath (SymmetricProductSpace S d))) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hmem : ∀ i, J i (s i) ∈ structures (Φ (τ i) '' V) (g' (τ i)) := fun i =>
    eval_mem_structures (hJ i) (hs i)
  have hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (pullbackPath (Φ (τ i)) (J i)) := fun i =>
    isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Φ (τ i)) (J i)).symm (hJ i).1
  have hac' : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (pullbackPath (Φ (τ i)) fun _ => J i (s i)) := fun i =>
    isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Φ (τ i)) _).symm (hmem i).1
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (SymmetricProductSpace S d)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hval : Tendsto (fun i => pullbackPath (Φ (τ i)) fun _ => J i (s i)) l
      (𝓝 (complexStructurePath (SymmetricProductSpace S d))) :=
    tendsto_constPath_eval (fun i => contDiffOn_coefficients (hac i).2)
      (contDiffOn_coefficients hI.2) (fun _ => rfl) hlim hs
  have key := tendsto_blendPath (b := fun i => 1 - r i)
    (B := fun i => referencePath Φ (τ i)) (I₁ := fun i => pullbackPath (Φ (τ i)) fun _ => J i (s i))
    (I := fun i => pullbackPath (Φ (τ i)) fun _ => J i (s i))
    (fun i => ⟨sub_nonneg.2 (hr i).2, sub_le_self _ (hr i).1⟩)
    (contDiffOn_coefficients hI.2) (contDiffOn_coefficients hI.2)
    (fun i => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ _).2)
    (fun i => contDiffOn_coefficients (hac' i).2) (fun i => contDiffOn_coefficients (hac' i).2)
    (h₀ ▸ tendsto_referencePath hF hτ) hval hval
    (fun s hs x => isUnit_add_self (ContinuousLinearMap.ext (hI.1 s hs x)))
    (fun s hs x => ContinuousLinearMap.ext (hI.1 s hs x))
    fun s hs x => ContinuousLinearMap.ext (hI.1 s hs x)
  refine key.congr fun i => (pullbackPath_scale (Φ (τ i))
    (diagonal_subset_image hF hWV hdiag (hτU i)) (hF.invariant _ (hτU i)) (hmem i) (hr i) _).symm

variable [ConnectedSpace S]

/-- **No spheres near a parameter.**  For all parameters near the base, no sphere of the positive
class that is holomorphic for a structure near the complex one passes through finitely many tuples
through which the complex structure has only constant spheres. -/
theorem exists_nhds_forall_isUnitSphere (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hWV : W ⊆ V)
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : IsInvariantI g) {A : Set (SymmetricProductSpace S d)} (hA : A.Finite) (hAV : Disjoint A V)
    (hconst : ∀ x₀ ∈ A, ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) → u 0 = x₀ → ∀ z, u z = x₀) (z : S) :
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∀ᶠ a in 𝓝 a₀,
      ∀ F ∈ structures (Φ a '' V) (g' a), pullbackPath (Φ a) (fun _ => F) ∈ N → ∀ u v,
        FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk (h a z) F u v →
        u 0 ∉ Φ a '' A := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set Q := {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K}
  have hQ : (𝓝[Q] complexStructurePath (SymmetricProductSpace S d)).IsCountablyGenerated := by
    have hP : Q = PathSpace.smoothPaths (Fin d → ℂ)
        (structureValues (∅ : Set (SymmetricProductSpace S d))) := by
      ext K
      simp [Q, mem_smoothPaths_iff]
      rfl
    have := PathSpace.firstCountableTopology_smoothPaths (E := Fin d → ℂ)
      (X := SymmetricProductSpace S d) (A := structureValues (∅ : Set (SymmetricProductSpace S d)))
    rw [hP, nhdsWithin_eq_map_subtype_coe (hP ▸ ComplexStructurePath.isAlmostComplexPath_smul_I)]
    infer_instance
  by_contra hcon
  have hfreq : ∃ᶠ q : E × EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) in
      𝓝 a₀ ×ˢ 𝓝[Q] complexStructurePath (SymmetricProductSpace S d),
      ∃ F ∈ structures (Φ q.1 '' V) (g' q.1), pullbackPath (Φ q.1) (fun _ => F) = q.2 ∧ ∃ u v,
        FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk (h q.1 z) F u v ∧
        u 0 ∈ Φ q.1 '' A := fun hev => hcon <| by
    obtain ⟨B, hB, N', hN', hsub⟩ := mem_prod_iff.1 hev
    obtain ⟨N, hN, hNQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN'
    refine ⟨N, hN, ?_⟩
    filter_upwards [hB] with a ha F hF hFN u v huv hu
    exact @hsub (a, pullbackPath (Φ a) fun _ => F) ⟨ha, hNQ ⟨hFN,
      isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Φ a) _).symm hF.1⟩⟩
      ⟨F, hF, rfl, u, v, huv, hu⟩
  obtain ⟨q, hq, hqF⟩ := exists_seq_forall_of_frequently hfreq
  choose F hFs hFq u v huv x hxA hxu using hqF
  obtain ⟨x₀, hx₀, hx₀f⟩ : ∃ x₀ ∈ A, ∃ᶠ n in atTop, x n = x₀ := by
    by_contra! hne
    obtain ⟨n, hn⟩ := ((eventually_all_finite hA).2 hne).exists
    exact hn _ (hxA n) rfl
  obtain ⟨φ, hφ, hφx⟩ := extraction_of_frequently_atTop hx₀f
  refine not_forall_exists_isUnitSphere_family hF hWV hV hdiag hg (x₀ := x₀)
    (disjoint_left.1 hAV hx₀) (hconst x₀ hx₀) (τ := fun n => (q (φ n)).1)
    ((tendsto_fst.comp hq).comp hφ.tendsto_atTop) (F := fun n => F (φ n)) (fun n => hFs (φ n)) ?_
    (z := z) fun n => ⟨u (φ n), v (φ n), huv (φ n), ?_⟩
  · simp only [hFq]
    exact ((tendsto_snd.comp hq).mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  · rw [← hxu, hφx]

omit [CompactSpace S] [ConnectedSpace S] in
/-- The points of both tori of a surface of the family come from those of the base. -/
theorem torus_inter_torus_subset_image (hF : IsTrivialisedFamily h Φ g g' U a₀ W) {c : E}
    (hc : c ∈ U) {a b : Fin d → Set S} (hW : Disjoint (torus a ∩ torus b) W) :
    torus (fun i => h c '' a i) ∩ torus (fun i => h c '' b i) ⊆ Φ c '' (torus a ∩ torus b) := by
  rintro _ ⟨⟨p, hp, rfl⟩, q, hq, hqp⟩
  have key : ∀ {e : Fin d → Set S} {r : Fin d → T c}, (∀ i, r i ∈ h c '' e i) →
      SymmetricProductSpace.map (h c).symm (SymmetricProductSpace.mk r) ∈ torus e := by
    intro e r hr
    rw [SymmetricProductSpace.map_mk]
    refine ⟨_, fun i => ?_, rfl⟩
    obtain ⟨x, hx, hxr⟩ := hr i
    rw [comp_apply, ← hxr, Diffeomorph.symm_apply_apply]
    exact hx
  have hmem : SymmetricProductSpace.map (h c).symm (SymmetricProductSpace.mk p) ∈
      torus a ∩ torus b := ⟨key hp, hqp ▸ key hq⟩
  refine ⟨_, hmem, ?_⟩
  have hnW := disjoint_left.1 hW hmem
  rw [SymmetricProductSpace.map_mk] at hnW ⊢
  rw [hF.apply_of_notMem c hc _ hnW]
  simp only [comp_apply, Diffeomorph.apply_symm_apply]

/-- **Uniform neighbourhoods.**  For all parameters near the base, every nearly symmetric path near
the complex structure lies in a contractible neighbourhood of the complex structure of its surface
in which no sphere of the positive class passes through a generator. -/
theorem exists_nhds_forall_isNeighbourhood (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hWV : W ⊆ V)
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : IsInvariantI g)
    (h₀ : referencePath Φ a₀ = complexStructurePath (SymmetricProductSpace S d))
    {a b : Fin d → Set S} (hfin : (torus a ∩ torus b).Finite)
    (hdisj : Disjoint (torus a ∩ torus b) V)
    (hconst : ∀ x₀ ∈ torus a ∩ torus b, ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) → u 0 = x₀ → ∀ z, u z = x₀) (z : S) :
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∀ᶠ t in 𝓝 a₀,
      ∀ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ t '' V) (g' t) J →
        pullbackPath (Φ t) J ∈ N → ∃ O, FloerAnalysis.GenericPaths.IsNeighbourhood
          SymmetricProductSpace.mk (fun i => h t '' a i) (fun i => h t '' b i) (h t z)
          (structures (Φ t '' V) (g' t)) O ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ O := by
  obtain ⟨N, hN, hfree⟩ :=
    exists_nhds_forall_isUnitSphere hF hWV hV hdiag hg hfin hdisj hconst z
  obtain ⟨N', hN'N, hN'o, hN'⟩ := mem_nhds_iff.1 hN
  -- the scaled values of paths near the complex structure
  let ι := {q : Σ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T t) d) × ℝ × ℝ //
    q.1 ∈ U ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ q.1 '' V) (g' q.1) q.2.1 ∧
      q.2.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2.2 ∈ Icc (0 : ℝ) 1}
  have hscale := tendsto_pullbackPath_scale hF hWV hdiag h₀ (ι := ι)
    (l := comap (fun q : ι => (q.1.1, pullbackPath (Φ q.1.1) q.1.2.1))
      (𝓝 a₀ ×ˢ 𝓝 (complexStructurePath (SymmetricProductSpace S d))))
    (τ := fun q => q.1.1) (fun q => q.2.1) (tendsto_fst.comp tendsto_comap)
    (J := fun q => q.1.2.1) (fun q => q.2.2.1) (tendsto_snd.comp tendsto_comap)
    (s := fun q => q.1.2.2.1) (r := fun q => q.1.2.2.2) (fun q => q.2.2.2.1) fun q => q.2.2.2.2
  obtain ⟨B, hB, hBN⟩ := mem_comap.1 (hscale (hN'o.mem_nhds hN'))
  obtain ⟨P, hP, M, hM, hPM⟩ := mem_prod_iff.1 hB
  refine ⟨M, hM, ?_⟩
  filter_upwards [hfree, hP, hF.isOpen_params.mem_nhds hF.base_mem] with t ht htP htU J hJ hJM
  have hV' := diagonal_subset_image hF hWV hdiag htU
  have hg' := hF.invariant t htU
  set R := {F ∈ structures (Φ t '' V) (g' t) | ∃ u v,
    FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk (h t z) F u v ∧
      u 0 ∈ torus (fun i => h t '' a i) ∩ torus (fun i => h t '' b i)}
  have hJs : ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ structures (Φ t '' V) (g' t) := fun s hs =>
    eval_mem_structures hJ hs
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, scale r (J s) ∈ (closure R)ᶜ := by
    intro s hs r hr hcl
    have h1 : pullbackPath (Φ t) (fun _ => scale r (J s)) ∈ N' :=
      @hBN ⟨⟨t, J, s, r⟩, htU, hJ, hs, hr⟩ (hPM ⟨htP, hJM⟩)
    have h2 := ((tendsto_pullbackPath (Φ t) (scale_mem hV' hg' (hJs s hs) hr).1).comp
      ((continuous_constPath.continuousWithinAt (x := scale r (J s))).tendsto_nhdsWithin
        fun F (hF : F ∈ structures (Φ t '' V) (g' t)) => hF.1)).eventually (hN'o.mem_nhds h1)
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨F, hFN, hFs, u, v, huv, hu⟩ := ((h2.filter_mono (nhdsWithin_mono _
      fun F (hF : F ∈ R) => hF.1)).and self_mem_nhdsWithin).exists
    exact ht F hFs (hN'N hFN) u v huv
      (torus_inter_torus_subset_image hF htU (hdisj.mono_right hWV) hu)
  have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
  obtain ⟨hO, hcO, hcon⟩ := isOpen_contractibleSpace_scale hV' hg' ⟨_, hJs 0 h0⟩
    isClosed_closure.isOpen_compl (scale_zero (J 0) ▸ hR 0 h0 0 h0)
  refine ⟨_, ⟨hO, hcO, hcon, ?_⟩, fun s hs => ⟨hJs s hs, hR s hs⟩⟩
  rintro F ⟨hFs, hFR⟩ u v huv hu
  have h1 := hFR 1 (right_mem_Icc.2 zero_le_one)
  rw [scale_one hV' hg' hFs] at h1
  exact h1 (subset_closure ⟨hFs, u, v, huv, hu⟩)

end Family

end FurtherTheory.FloerNaturality
