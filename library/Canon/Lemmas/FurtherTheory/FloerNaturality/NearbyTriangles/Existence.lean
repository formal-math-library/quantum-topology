/-
Families over the triangle for nearby complex structures exist near a given one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.FollowPaths
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Taming
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilies

/-!
# Families near a given one

Let `K₀` be a family over the triangle for the base parameter of a trivialised family of surfaces.
For parameters and paths at the vertices that tend to those of `K₀` there are families over the
triangle with these paths that tend to `K₀`.

## Main results

* `exists_isTriangleFamilyLimit`: the families.
-/

open scoped Manifold ContDiff Topology
open Complex Metric Set Function Filter FloerAnalysis HeegaardFloer SymmetricProductSpace
open HeegaardFloer.PathCoefficients
open FloerAnalysis.FamilySpace (familyCoefficients familyDomain)

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {V : Set (SymmetricProductSpace S d)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*} [∀ a, TopologicalSpace (T a)]
  [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace S d)} {R : ℝ}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Families near a given one.**  For parameters and paths that tend to those of a family over
the triangle there are families with these paths that tend to it. -/
theorem exists_isTriangleFamilyLimit (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) (hR : 1 ≤ R)
    (hJ₀ : ∀ k, IsNearlySymmetricThrough (Φ a₀) V g (J₀ k))
    (hK₀ : IsTriangleFamilyThrough (Φ a₀) V g (J₀ 0) (J₀ 1) (J₀ 2) R K₀) {ι : Type*} {l : Filter ι}
    {τ : ι → P} (hτU : ∀ i, τ i ∈ U) (hτ : Tendsto τ l (𝓝 a₀))
    {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ i k, IsNearlySymmetricThrough (Φ (τ i)) V g (J i k))
    (hJlim : ∀ k, Tendsto (fun i => J i k) l (𝓝 (J₀ k))) :
    ∃ K, IsTriangleFamilyLimit Φ V g R l τ J K a₀ J₀ K₀ := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨w, σ, hw, -, -, hσ, hσ01, hend⟩ := exists_vertex_weights
  -- the complex structures of the surfaces as further paths
  let Z : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun a =>
    pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d))
  have hZc : ContinuousOn Z U :=
    continuousOn_smoothFamily (J := Z) hF.isOpen_params hF.contDiffOn_pullback
  have hZ : Tendsto (fun i => Z (τ i)) l (𝓝 (Z a₀)) :=
    (hZc.continuousAt (hF.isOpen_params.mem_nhds hF.base_mem)).tendsto.comp hτ
  have hZs : ∀ a ∈ U, ∀ x₀, ContDiffOn ℝ ∞ (coefficients (Z a) x₀)
      (PathSpace.chartDomain (Fin d → ℂ) x₀) := fun a ha x₀ =>
    ContDiffOn.comp (g := fun b : P × (ℝ × (Fin d → ℂ)) => coefficients (Z b.1) x₀ b.2)
      (f := fun q : ℝ × (Fin d → ℂ) => (a, q)) (hF.contDiffOn_pullback x₀)
      (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨ha, hq⟩
  let w' : Option (Fin 3) → ℂ → ℝ := fun m => m.elim (fun z => 1 - ∑ k, w k z) w
  let σ' : Option (Fin 3) → ℂ → ℝ := fun m => m.elim (σ 0) σ
  let A₀ : Option (Fin 3) → PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun m => m.elim (Z a₀) J₀
  let A : ι → Option (Fin 3) → PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun i m => m.elim (Z (τ i)) (J i)
  have hws : ∀ m, ContDiffOn ℝ ∞ (w' m) puncturedTriangle := by
    rintro (_ | k)
    exacts [contDiffOn_const.sub (ContDiffOn.sum fun k _ => hw k), hw k]
  have hσs : ∀ m, ContDiffOn ℝ ∞ (σ' m) puncturedTriangle := by
    rintro (_ | k) <;> exact hσ _
  have hσm : ∀ m, MapsTo (σ' m) puncturedTriangle (Icc 0 1) := by
    rintro (_ | k) <;> exact hσ01 _
  have hAs : ∀ i m x₀, ContDiffOn ℝ ∞ (coefficients (A i m) x₀)
      (PathSpace.chartDomain (Fin d → ℂ) x₀) := by
    rintro i (_ | k) x₀
    exacts [hZs _ (hτU i) x₀, contDiffOn_coefficients (hJ i k).isAlmostComplexPath.2 x₀]
  have hA₀s : ∀ m x₀, ContDiffOn ℝ ∞ (coefficients (A₀ m) x₀)
      (PathSpace.chartDomain (Fin d → ℂ) x₀) := by
    rintro (_ | k) x₀
    exacts [hZs _ hF.base_mem x₀, contDiffOn_coefficients (hJ₀ k).isAlmostComplexPath.2 x₀]
  have hAlim : ∀ m, Tendsto (fun i => A i m) l (𝓝 (A₀ m)) := by
    rintro (_ | k)
    exacts [hZ, hJlim k]
  have hK₀s := contDiffOn_coefficients_family hK₀.contMDiffOn
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (x : SymmetricProductSpace S d)
      (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), K₀ z x (K₀ z x v) = -v := fun z hz =>
    (hK₀.isNearlySymmetricThrough z hz).isAlmostComplexPath.1 0 (left_mem_Icc.2 zero_le_one)
  -- the ends of the triangle
  have hsome : ∀ {z k}, w k z = 1 → (∀ j, j ≠ k → w j z = 0) → ∀ m, m ≠ some k → w' m z = 0 := by
    rintro z k h1 h0 (_ | j) hj
    · show 1 - ∑ j, w j z = 0
      rw [Finset.sum_eq_single k (fun j _ hj => h0 j hj) fun h => absurd (Finset.mem_univ k) h, h1,
        sub_self]
    · exact h0 j fun h => hj (congrArg some h)
  have hends : ∀ z ∈ puncturedTriangle, z ∉ closedBall (0 : ℂ) 1 \
      (incomingEnd R ∪ (I * ·) ⁻¹' incomingEnd R ∪ outgoingEnd R) →
      ∃ k, w k z = 1 ∧ (∀ j, j ≠ k → w j z = 0) ∧ K₀ z = J₀ k (σ k z) := by
    intro z hz hze
    rcases not_not.1 fun h => hze ⟨hz.1, h⟩ with (h | h) | h
    · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).1 h
      exact ⟨0, h1, h0, e ▸ hK₀.incoming z hz h⟩
    · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.1 h
      exact ⟨1, h1, h0, e ▸ hK₀.corner z hz h⟩
    · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.2 h
      exact ⟨2, h1, h0, e ▸ hK₀.outgoing z hz h⟩
  have haddend : ∀ A' : Option (Fin 3) → PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d),
      ∀ {z k}, w k z = 1 → (∀ j, j ≠ k → w j z = 0) → K₀ z = J₀ k (σ k z) → ∀ x,
      endAt (fun _ => addPaths w' σ' K₀ A₀ A' z) 0 x = endAt (A' (some k)) (σ k z) x :=
    fun A' z k h1 h0 e x => addPaths_of_weight (m := some k) h1 (hsome h1 h0) (congrFun e x)
  -- invertibility
  obtain ⟨n, hn⟩ := exists_subset_triangleCore (isCompact_sdiff_ends R) (sdiff_ends_subset R)
  have hunit : ∀ᶠ i in l, ∀ z ∈ puncturedTriangle, ∀ x : SymmetricProductSpace S d,
      IsUnit (endAt (fun _ => addPaths w' σ' K₀ A₀ (A i) z) 0 x + endAt (fun _ => K₀ z) 0 x) := by
    have hcore := eventually_isUnit_add (l := l) (FamilySpace.isCompact_triangleCore n)
      (FamilySpace.triangleCore_subset n) (F := fun i z => addPaths w' σ' K₀ A₀ (A i) z)
      (F₀ := fun z => K₀ z)
      (fun x₀ q hq => (isSmoothLimit_addPaths hws hσs hσm hK₀s hAs hA₀s hAlim x₀).tendsto hq)
      (fun x₀ => (hK₀s x₀).continuousOn) hsq
    have hpath : ∀ k, ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
        IsUnit (endAt (J i k) s x + endAt (J₀ k) s x) := fun k =>
      eventually_isUnit_add (l := l) isCompact_Icc Subset.rfl (F := fun i s => J i k s)
        (F₀ := fun s => J₀ k s)
        (fun x₀ q hq => (isSmoothLimit_path (fun i => hAs i (some k)) (hA₀s (some k)) (hJlim k)
          x₀).tendsto hq)
        (fun x₀ => (hA₀s (some k) x₀).continuousOn) (hJ₀ k).isAlmostComplexPath.1
    filter_upwards [hcore, eventually_all.2 hpath] with i hi hpi z hz x
    by_cases hze : z ∈ closedBall (0 : ℂ) 1 \
      (incomingEnd R ∪ (I * ·) ⁻¹' incomingEnd R ∪ outgoingEnd R)
    · exact hi z (hn hze) x
    · obtain ⟨k, h1, h0, e⟩ := hends z hz hze
      rw [haddend _ h1 h0 e x, show endAt (fun _ => K₀ z) 0 x = endAt (J₀ k) (σ k z) x from
        congrFun e x]
      exact hpi k _ (hσ01 k hz) x
  -- the families
  classical
  let A' : ι → Option (Fin 3) → PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) := fun i =>
    if ∀ z ∈ puncturedTriangle, ∀ x : SymmetricProductSpace S d,
      IsUnit (endAt (fun _ => addPaths w' σ' K₀ A₀ (A i) z) 0 x + endAt (fun _ => K₀ z) 0 x)
    then A i else A₀
  have hA'ev : ∀ᶠ i in l, A' i = A i := hunit.mono fun i hi => if_pos hi
  have hA'u : ∀ i, ∀ z ∈ puncturedTriangle, ∀ x : SymmetricProductSpace S d,
      IsUnit (endAt (fun _ => addPaths w' σ' K₀ A₀ (A' i) z) 0 x + endAt (fun _ => K₀ z) 0 x) := by
    intro i z hz x
    by_cases hi : ∀ z ∈ puncturedTriangle, ∀ x : SymmetricProductSpace S d,
      IsUnit (endAt (fun _ => addPaths w' σ' K₀ A₀ (A i) z) 0 x + endAt (fun _ => K₀ z) 0 x)
    · rw [show A' i = A i from if_pos hi]
      exact hi z hz x
    · rw [show A' i = A₀ from if_neg hi]
      have h0 : endAt (fun _ => addPaths w' σ' K₀ A₀ A₀ z) 0 x = endAt (fun _ => K₀ z) 0 x := by
        show endAt (fun _ => K₀ z) 0 x + ∑ m, w' m z • (endAt (A₀ m) (σ' m z) x -
          endAt (A₀ m) (σ' m z) x) = _
        simp only [sub_self, smul_zero, Finset.sum_const_zero, add_zero]
      rw [h0]
      exact isUnit_add_self (ContinuousLinearMap.ext (hsq z hz x))
  have hA's : ∀ i m x₀, ContDiffOn ℝ ∞ (coefficients (A' i m) x₀)
      (PathSpace.chartDomain (Fin d → ℂ) x₀) := fun i m x₀ => by
    by_cases hi : ∀ z ∈ puncturedTriangle, ∀ x : SymmetricProductSpace S d,
      IsUnit (endAt (fun _ => addPaths w' σ' K₀ A₀ (A i) z) 0 x + endAt (fun _ => K₀ z) 0 x)
    · rw [show A' i = A i from if_pos hi]
      exact hAs i m x₀
    · rw [show A' i = A₀ from if_neg hi]
      exact hA₀s m x₀
  have hsm := isSmoothLimit_followPaths (l := l) hws hσs hσm hK₀s hsq hA's hA₀s
    (fun m => (hAlim m).congr' (hA'ev.mono fun i hi => congrFun hi.symm m)) hA'u
  set K := fun i => followPaths w' σ' K₀ A₀ (A' i) with hK
  have hKlim : Tendsto K l (𝓝 K₀) := tendsto_of_isSmoothLimit hsm
  refine ⟨K, hJ₀, hK₀, Eventually.of_forall hJ, ?_, hτ, hJlim, hKlim⟩
  obtain ⟨C, hC, hev⟩ := exists_eventually_forall_sum_sq_le (g := g) hV hdiag
    (Q := {A : FamilySpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
      ∀ x, ContDiffOn ℝ ∞ (familyCoefficients A x) (familyDomain (Fin d → ℂ) x)})
    (J := fun A (z : puncturedTriangle) => A z) (FamilySpace.continuous_action fun A hA => hA)
    (Topology.IsEmbedding.subtypeVal.isCompact_preimage' (FamilySpace.isCompact_triangleCore n)
      (by rw [Subtype.range_coe]; exact FamilySpace.triangleCore_subset n)) hK₀s
    fun z _ => (hK₀.isNearlySymmetricThrough z z.2).tames 0 (left_mem_Icc.2 zero_le_one)
  filter_upwards [hKlim.eventually (eventually_nhdsWithin_iff.1 hev), hA'ev] with i htame hi
  have hKs : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients (K i) x₀) (familyDomain (Fin d → ℂ) x₀) :=
    fun x₀ => (hsm x₀).contDiffOn i
  have hKsm := Scaling.contMDiffOn_of_coefficients_param (J := K i) hKs
  have hKend : ∀ {z}, z ∈ puncturedTriangle → ∀ {k}, w k z = 1 → (∀ j, j ≠ k → w j z = 0) →
      K₀ z = J₀ k (σ k z) → K i z = J i k (σ k z) := by
    intro z hz k h1 h0 e
    funext x
    exact followPaths_eq (ContinuousLinearMap.ext
      ((hJ i k).isAlmostComplexPath.1 _ (hσ01 k hz) x)) (hsq z hz x) (hA'u i z hz x)
      ((haddend _ h1 h0 e x).trans (by rw [hi]; rfl))
  have hKV : ∀ z ∈ puncturedTriangle, ∀ x ∈ V,
      endAt (fun _ => K i z) 0 x = endAt (Z (τ i)) 0 x := by
    intro z hz x hx
    have hsum : ∑ m, w' m z = 1 := by
      rw [Fintype.sum_option]
      exact sub_add_cancel 1 _
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hZsq : endAt (Z (τ i)) 0 x * endAt (Z (τ i)) 0 x = -1 := by
      rw [show endAt (Z (τ i)) 0 x = endAt (J i 0) 0 x from ((hJ i 0).eq_pullback 0 h0 x hx).symm]
      exact ContinuousLinearMap.ext ((hJ i 0).isAlmostComplexPath.1 0 h0 x)
    refine followPaths_eq hZsq (hsq z hz x) (hA'u i z hz x) (addPaths_of_sum hsum (fun m => ?_)
      fun m => ?_)
    · refine Eq.trans ?_ ((hK₀.isNearlySymmetricThrough z hz).eq_pullback 0 h0 x hx).symm
      rcases m with _ | k
      exacts [rfl, (hJ₀ k).eq_pullback _ (hσ01 k hz) x hx]
    · rw [hi]
      rcases m with _ | k
      exacts [rfl, (hJ i k).eq_pullback _ (hσ01 k hz) x hx]
  refine ⟨hKsm, fun z hz => ⟨⟨fun s _ x v => followPaths_sq (hsq z hz x) (hA'u i z hz x) v,
    hKsm.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun q _ => ⟨hz, mem_univ _⟩⟩,
    fun s _ x hx => hKV z hz x hx, fun s _ p hp v b hv hvb => ?_⟩, fun z hz h => ?_,
    fun z hz h => ?_, fun z hz h => ?_⟩
  · by_cases hze : z ∈ closedBall (0 : ℂ) 1 \
      (incomingEnd R ∪ (I * ·) ⁻¹' incomingEnd R ∪ outgoingEnd R)
    · refine pos_of_mul_pos_right (lt_of_lt_of_le ?_
        (htame hKs ⟨z, hz⟩ (hn hze) p hp v b hvb)) hC.le
      rw [Finset.sum_add_distrib]
      exact add_pos_of_pos_of_nonneg (sum_inner_self_pos g p hv)
        (Finset.sum_nonneg fun k _ => inner_surface_self_nonneg g _ _)
    · obtain ⟨k, h1, h0, e⟩ := hends z hz hze
      exact (hJ i k).tames _ (hσ01 k hz) p hp v b hv (by rw [← hKend hz h1 h0 e]; exact hvb)
  · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).1 h
    exact (hKend hz h1 h0 (e ▸ hK₀.incoming z hz h)).trans (congrArg _ e)
  · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.1 h
    exact (hKend hz h1 h0 (e ▸ hK₀.corner z hz h)).trans (congrArg _ e)
  · obtain ⟨h1, h0, e⟩ := (hend R hR z hz).2.2 h
    exact (hKend hz h1 h0 (e ▸ hK₀.outgoing z hz h)).trans (congrArg _ e)

end FurtherTheory.FloerNaturality
