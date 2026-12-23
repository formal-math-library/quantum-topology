/-
Closed forms with prescribed periods on smooth retracts.
-/
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Straight
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology

/-!
# Closed forms with prescribed periods

Let `c` be a real cochain on the smooth simplices of `N` that vanishes on boundaries, let `j` map
`M` to `N`, and let `M` be a smooth retract of an open set of a normed space `V` from which the
retraction extends to a map to `N`.  A partition of unity on `M` with points of `V` that are good
for the straight simplices gives a closed form on `M` whose integral over every smooth cycle is
the value of `c` on its image: the cycle is subdivided and moved to straight simplices, where the
two cocycles differ by a coboundary.

## Main results

* `Manifold.PeriodRealisation.chainIntegral_cochainForm_tupleCochain`: the periods of the form
  of the cochain.
* `Manifold.PeriodRealisation.exists_closedForm_of_partition`: the closed form.
-/

open Set CechDeRham SingularSubdivision Finsupp
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Manifold.PeriodRealisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The image of a straight simplex is a straight simplex. -/
theorem map_tupleSimplex {U₀ U : Set V} {r₀ : V → M} {r : V → N} {j : M → N}
    (hj : ContMDiff I J ∞ j) (hU₀ : IsOpen U₀) (hr₀ : ContMDiffOn 𝓘(ℝ, V) I ∞ r₀ U₀)
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) J ∞ r U) (hjr : ∀ w ∈ U₀, r w = j (r₀ w))
    (v : Fin (n + 1) → V) (h₀ : convexHull ℝ (range v) ⊆ U₀) (h : convexHull ℝ (range v) ⊆ U) :
    (tupleSimplex hU₀ hr₀ v h₀).map hj = tupleSimplex hU hr v h :=
  Subtype.ext (funext fun x => (hjr _ (h₀ (sum_smul_mem_convexHull v x))).symm)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The points of the vertices of a face are the face of the points of the vertices. -/
theorem vertex_comap (ι : M → V) (σ : SmoothSimplex I M (n + 1)) (i : Fin (n + 2)) :
    (fun l => ι ((σ.comap i.succAbove).1 (stdSimplex.vertex l))) =
      i.removeNth fun l => ι (σ.1 (stdSimplex.vertex l)) := by
  funext l
  refine congrArg (fun x => ι (σ.1 x)) (Subtype.ext ?_)
  show FunOnFinite.linearMap ℝ ℝ i.succAbove (Pi.single l 1) = Pi.single (i.succAbove l) 1
  classical
  funext m
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Pi.single_apply, eq_comm]

variable [IsManifold I ∞ M] [IsManifold J ∞ N] {A : Type*} [Fintype A] {ρ : A → M → ℝ}
  {p : A → V}

/-- **The form of a cochain read on straight simplices is closed and has the periods of the
cochain.** -/
theorem chainIntegral_cochainForm_tupleCochain {ι : M → V} {U₀ U : Set V} {r₀ : V → M} {r : V → N}
    {j : M → N} (hj : ContMDiff I J ∞ j) (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU₀ : IsOpen U₀)
    (hr₀ : ContMDiffOn 𝓘(ℝ, V) I ∞ r₀ U₀) (hrι : ∀ x, r₀ (ι x) = x)
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) J ∞ r U) (hjr : ∀ w ∈ U₀, r w = j (r₀ w))
    (hρ : IsPartition I ρ)
    (hgood : ∀ x, ∃ B S : Set V, B ∈ 𝓝 (ι x) ∧ Convex ℝ B ∧ B ⊆ U₀ ∧ B ⊆ S ∧ Convex ℝ S ∧
      S ⊆ U ∧ ∀ w ∈ B, ∀ a, r₀ w ∈ tsupport (ρ a) → p a ∈ S)
    (c : (SmoothSimplex J N (n + 1) →₀ ℤ) →+ ℝ)
    (hc : ∀ B, c (chainBoundary (n + 1) B) = 0) :
    IsSmoothForm I (cochainForm I ρ (n + 1) fun a => tupleCochain hU hr c (p ∘ a)) ∧
      extDeriv I (cochainForm I ρ (n + 1) fun a => tupleCochain hU hr c (p ∘ a)) = 0 ∧
        ∀ z : SmoothSimplex I M (n + 1) →₀ ℤ, chainBoundary n z = 0 →
          chainIntegral I (cochainForm I ρ (n + 1) fun a => tupleCochain hU hr c (p ∘ a)) z =
            c (pushChain hj (n + 1) z) := by
  classical
  set κ := tupleCochain hU hr c with hκ
  have hκd : ∀ {S : Set V}, Convex ℝ S → S ⊆ U → ∀ w : Fin (n + 3) → V, (∀ i, w i ∈ S) →
      coboundary κ w = 0 := fun hS hSU w hw =>
    coboundary_tupleCochain_eq_zero hU hr hc
      ((convexHull_min (range_subset_iff.2 hw) hS).trans hSU)
  set η := cochainForm I ρ (n + 1) fun a => κ (p ∘ a) with hη
  have hηs : IsSmoothForm I η := hρ.isSmoothForm_cochainForm _
  have hηd : extDeriv I η = 0 := hρ.extDeriv_cochainForm_eq_zero fun x a ha => by
    obtain ⟨B, S, hB, -, -, -, hS, hSU, hpt⟩ := hgood x
    rw [coboundary_comp]
    exact hκd hS hSU _ fun i => hpt _ (mem_of_mem_nhds hB) _ (by rw [hrι]; exact ha i)
  refine ⟨hηs, hηd, fun z hz => ?_⟩
  -- the difference of the two functions vanishes on boundaries
  set F : (SmoothSimplex I M (n + 1) →₀ ℤ) →+ ℝ :=
    (chainIntegral I η).toAddMonoidHom - c.comp (pushChain hj (n + 1)).toAddMonoidHom with hF
  have hF_apply : ∀ y, F y = chainIntegral I η y - c (pushChain hj (n + 1) y) := fun _ => rfl
  have hFb : ∀ B, F (chainBoundary (n + 1) B) = 0 := fun B => by
    rw [hF_apply, chainIntegral_chainBoundary_eq_zero_of_closed hηs hηd,
      ← chainBoundary_pushChain, hc, sub_zero]
  suffices hz0 : F z = 0 by rwa [hF_apply, sub_eq_zero] at hz0
  -- subdivision
  set 𝒰 : Set (Set M) := {T | ∃ B S : Set V, Convex ℝ B ∧ B ⊆ U₀ ∧ B ⊆ S ∧ Convex ℝ S ∧ S ⊆ U ∧
    (∀ w ∈ B, ∀ a, r₀ w ∈ tsupport (ρ a) → p a ∈ S) ∧ ι '' T ⊆ B}
  have h𝒰 : ⋃ T ∈ 𝒰, interior T = univ := eq_univ_of_forall fun x => by
    obtain ⟨B, S, hB, hBc, hB0, hBS, hS, hSU, hpt⟩ := hgood x
    refine mem_biUnion (x := ι ⁻¹' B) ⟨B, S, hBc, hB0, hBS, hS, hSU, hpt,
      image_preimage_subset _ _⟩ ?_
    exact mem_interior_iff_mem_nhds.2 (hι.continuous.continuousAt hB)
  obtain ⟨d, hd⟩ := exists_toSChain_eq (hop_mem_supported 𝒰 (toSChain_mem (I := I) z))
  set z₁ := z - chainBoundary (n + 1) d with hz₁
  have hz₁b : chainBoundary n z₁ = 0 := by
    rw [hz₁, map_sub, hz, chainBoundary_chainBoundary, sub_zero]
  have hsmall : SmallSupp 𝒰 (toSChain (n + 1) z₁) := by
    have h := smallSupp_sub_hop h𝒰 (toSChain (n + 1) z)
    rwa [sbdry_toSChain, hz, map_zero, map_zero, sub_zero, ← hd, sbdry_toSChain, ← map_sub,
      ← hz₁] at h
  have hF1 : F z = F z₁ := by rw [hz₁, map_sub, hFb, sub_zero]
  -- the straight homotopy
  set K := straight hι.continuous r₀ hr₀.continuousOn with hK
  have hhull : SmallSupp {T : Set M | convexHull ℝ (ι '' T) ⊆ U₀} (toSChain (n + 1) z₁) :=
    fun τ hτ => by
      obtain ⟨T, ⟨B, S, hBc, hB0, -, -, -, -, hTB⟩, hτT⟩ := hsmall τ hτ
      exact ⟨T, (convexHull_min hTB hBc).trans hB0, hτT⟩
  have he := sbdry_prismChain_straight (hι := hι.continuous) (hr := hr₀.continuousOn) hrι hhull
  rw [sbdry_toSChain, hz₁b, map_zero, map_zero, add_zero] at he
  obtain ⟨e, hee⟩ := exists_toSChain_eq (I := I)
    (c := prismChain K (n + 1) (toSChain (n + 1) z₁)) (by
    refine map_mem_supported _ (fun σ hσ => ?_) (toSChain_mem z₁)
    simp only [prismChain, Finsupp.linearCombination_single, one_smul]
    exact real_mem_supported (straight_mem hι hU₀ hr₀ hσ) _)
  -- the straightened cycle
  set vtx : SmoothSimplex I M (n + 1) → Fin (n + 2) → V := fun σ l =>
    ι (σ.1 (stdSimplex.vertex l)) with hvtx
  set T : SmoothSimplex I M (n + 1) → (SmoothSimplex I M (n + 1) →₀ ℤ) := fun σ =>
    if h : convexHull ℝ (range (vtx σ)) ⊆ U₀ then Finsupp.single (tupleSimplex hU₀ hr₀ _ h) 1
    else 0 with hT
  have hcar : ∀ σ ∈ z₁.support, ∃ S, Convex ℝ S ∧ S ⊆ U ∧
      Carried U₀ r₀ ρ p S (vtx σ) ∧ ∀ x, straightValue ι ⟨σ.1, σ.continuous⟩ x ∈ U₀ := by
    intro σ hσ
    have hinj : Function.Injective fun τ : SmoothSimplex I M (n + 1) =>
        (⟨τ.1, τ.continuous⟩ : C(Splx (n + 1), M)) := fun a b h =>
      Subtype.ext (congrArg (fun f : C(Splx (n + 1), M) => (f : Splx (n + 1) → M)) h)
    have hmemσ : (⟨σ.1, σ.continuous⟩ : C(Splx (n + 1), M)) ∈ (toSChain (n + 1) z₁).support := by
      rw [toSChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_support_of_injective hinj]
      exact Finset.mem_image.2 ⟨σ, hσ, rfl⟩
    obtain ⟨T', ⟨B, S, hBc, hB0, hBS, hS, hSU, hpt, hTB⟩, hσT⟩ := hsmall _ hmemσ
    have hvB : ∀ l, vtx σ l ∈ B := fun l => hTB ⟨_, hσT ⟨_, rfl⟩, rfl⟩
    have hhB : convexHull ℝ (range (vtx σ)) ⊆ B := convexHull_min (range_subset_iff.2 hvB) hBc
    exact ⟨S, hS, hSU, ⟨fun l => hBS (hvB l), hhB.trans hB0, fun w hw => hpt w (hhB hw)⟩,
      straightValue_mem ((convexHull_min hTB hBc).trans hB0) hσT⟩
  set w := Finsupp.linearCombination ℤ T z₁ with hw
  have hwe : toSChain (n + 1) w = moveChain K (n + 1) (toSChain (n + 1) z₁) := by
    rw [hw, Finsupp.linearCombination_apply, map_finsuppSum, moveChain,
      toSChain, Finsupp.lmapDomain_apply,
      Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun σ hσ => ?_
    obtain ⟨S, -, -, hv, hst⟩ := hcar σ hσ
    rw [map_smul, hT]
    simp only [dif_pos hv.hull]
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine congrArg (fun f => z₁ σ • Finsupp.single f (1 : ℤ)) (ContinuousMap.ext fun t => ?_)
    simp only [K, straight, dif_pos hst, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    exact congrArg r₀ (straightValue_inr (ι := ι) ⟨σ.1, σ.continuous⟩ t).symm
  have hwz : w = z₁ + chainBoundary (n + 1) e := toSChain_injective (by
    rw [map_add, ← sbdry_toSChain, hee, hwe, he]
    abel)
  have hF2 : F z₁ = F w := by rw [hwz, map_add, hFb, add_zero]
  -- the values on straight simplices
  set ψ : SmoothSimplex I M n → ℝ := fun τ =>
    homotopy hU₀ hr₀ ρ p n κ fun l => ι (τ.1 (stdSimplex.vertex l)) with hψ
  have hval : ∀ σ ∈ z₁.support, F (T σ) =
      Finsupp.linearCombination ℤ ψ (chainBoundary n (Finsupp.single σ 1)) := by
    intro σ hσ
    obtain ⟨S, hS, hSU, hv, -⟩ := hcar σ hσ
    have hvU : convexHull ℝ (range (vtx σ)) ⊆ U :=
      (convexHull_min (range_subset_iff.2 hv.mem) hS).trans hSU
    have h := pull_sub_self_eq_coboundary hU₀ hr₀ p hρ (hκd hS hSU) hv
    rw [pull_apply hU₀ hr₀ ρ p κ hv.hull, hκ, tupleCochain, dif_pos hvU, ← hκ,
      ← map_tupleSimplex hj hU₀ hr₀ hU hr hjr _ hv.hull hvU, ← pushChain_single hj] at h
    rw [hT]
    simp only [dif_pos hv.hull]
    rw [hF_apply, h, chainBoundary_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul, hψ]
    simp only [vertex_comap, hvtx]
    simp
  rw [hF1, hF2, hw, Finsupp.linearCombination_apply, map_finsuppSum]
  calc (z₁.sum fun σ m => F (m • T σ))
      = Finsupp.linearCombination ℤ ψ (chainBoundary n z₁) := by
        conv_rhs => rw [← z₁.sum_single, map_finsuppSum, map_finsuppSum]
        refine Finsupp.sum_congr fun σ hσ => ?_
        rw [map_zsmul, hval σ hσ, ← Finsupp.smul_single_one σ (z₁ σ), map_smul, map_smul]
    _ = 0 := by rw [hz₁b, map_zero]

/-- **A closed form with the periods of a cochain.** -/
theorem exists_closedForm_of_partition {ι : M → V} {U₀ U : Set V} {r₀ : V → M} {r : V → N}
    {j : M → N} (hj : ContMDiff I J ∞ j) (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU₀ : IsOpen U₀)
    (hr₀ : ContMDiffOn 𝓘(ℝ, V) I ∞ r₀ U₀) (hrι : ∀ x, r₀ (ι x) = x)
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) J ∞ r U) (hjr : ∀ w ∈ U₀, r w = j (r₀ w))
    (hρ : IsPartition I ρ)
    (hgood : ∀ x, ∃ B S : Set V, B ∈ 𝓝 (ι x) ∧ Convex ℝ B ∧ B ⊆ U₀ ∧ B ⊆ S ∧ Convex ℝ S ∧
      S ⊆ U ∧ ∀ w ∈ B, ∀ a, r₀ w ∈ tsupport (ρ a) → p a ∈ S)
    (c : (SmoothSimplex J N (n + 1) →₀ ℤ) →+ ℝ)
    (hc : ∀ B, c (chainBoundary (n + 1) B) = 0) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] ℝ, IsSmoothForm I η ∧
      extDeriv I η = 0 ∧ ∀ z : SmoothSimplex I M (n + 1) →₀ ℤ, chainBoundary n z = 0 →
        chainIntegral I η z = c (pushChain hj (n + 1) z) := by
  obtain ⟨h₁, h₂, h₃⟩ :=
    chainIntegral_cochainForm_tupleCochain hj hι hU₀ hr₀ hrι hU hr hjr hρ hgood c hc
  exact ⟨_, h₁, h₂, h₃⟩

end Manifold.PeriodRealisation
