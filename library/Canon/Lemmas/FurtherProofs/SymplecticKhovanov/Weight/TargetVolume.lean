/-
The volume forms of the target of strips with poles.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Components
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.VolumeForm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CarriedVolume
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCoordinate
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleVolume
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Target

/-!
# Volume forms of the target

The volume forms of the fibre and the planes have a simple pole along the hypersurface of the
target: near it they are continuous forms without zeros, divided by the function `f`.

## Main results

* `SymplecticKhovanov.IsPoleTarget.fibreVolume_eq`: the volume forms of the fibre near the poles.
* `SymplecticKhovanov.IsPoleTarget.exists_planeVolume`: the forms without poles.
-/

open EmbeddedKahler Function Set SeidelSmith HeegaardFloer
open SeidelSmith.StripIndex (IsContinuousVolumeAt)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {N X B : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace B]
  [ChartedSpace (Fin n → ℂ) B] {i : N → X}

/-- The product of a local diffeomorphism with a manifold is one. -/
theorem isLocalDiffeomorph_prodMap
    (hi : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ i) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) ∞
      (Prod.map i (id : B → B)) := fun p => by
  obtain ⟨Φ, hz, hΦ⟩ := hi p.1
  refine ⟨⟨Φ.toPartialEquiv.prod (PartialEquiv.refl B), Φ.open_source.prod isOpen_univ,
    Φ.open_target.prod isOpen_univ, ?_, ?_⟩, ⟨hz, mem_univ _⟩, fun q hq => Prod.ext (hΦ hq.1) rfl⟩
  · exact contMDiff_toJoined.comp_contMDiffOn ((Φ.contMDiffOn_toFun.prodMap contMDiffOn_id).comp
      contMDiff_ofJoined.contMDiffOn fun q hq => hq)
  · exact contMDiff_toJoined.comp_contMDiffOn ((Φ.contMDiffOn_invFun.prodMap contMDiffOn_id).comp
      contMDiff_ofJoined.contMDiffOn fun q hq => hq)

/-- The derivative of the product of a map with a manifold. -/
theorem mfderiv_prodMap_join {p : N × B}
    (hi : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i p.1)
    (v : (Fin d → ℂ) × (Fin n → ℂ)) :
    mfderiv 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) (Prod.map i (id : B → B)) p
      (joinEquiv d n v) =
        joinEquiv d n ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i p.1 v.1 : Fin d → ℂ), v.2) := by
  have h1 := (hasMFDerivAt_toJoined (i p.1, p.2)).comp p
    ((hi.hasMFDerivAt.comp p (hasMFDerivAt_joinFst (n := n) p)).prodMk
      (hasMFDerivAt_joinSnd (d := d) p))
  have h2 : (joinEquiv d n).symm (joinEquiv d n v) = v := (joinEquiv d n).symm_apply_apply v
  exact (congrArg (fun L : (Fin (d + n) → ℂ) →L[ℝ] (Fin (d + n) → ℂ) => L (joinEquiv d n v))
    h1.mfderiv).trans (congrArg (fun w : (Fin d → ℂ) × (Fin n → ℂ) => joinEquiv d n
      ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i p.1 w.1 : Fin d → ℂ), w.2)) h2)

/-- Suspended volume forms are carried along with the given ones. -/
theorem suspendedVolume_carried {ν : N → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ}
    {ν' : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {p : N × PlanePair}
    (hi : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i p.1)
    (h : ∀ w : Fin d → Fin d → ℂ,
      ν' (i p.1) (fun k => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i p.1 (w k)) = ν p.1 w)
    (w : Fin (d + (1 + 1)) → Fin (d + (1 + 1)) → ℂ) :
    suspendedVolume (ν' (i p.1)) (fun k => mfderiv 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (Prod.map i (id : PlanePair → _)) p (w k)) =
        suspendedVolume (ν p.1) w := by
  choose v hv using fun k => (joinEquiv d (1 + 1)).surjective (w k)
  obtain rfl := funext hv
  refine (congrArg _ (funext fun k => mfderiv_prodMap_join hi (v k))).trans ?_
  refine (suspendedVolume_apply _ _ _).trans (Eq.trans ?_ (suspendedVolume_apply _ _ _).symm)
  simp only [h]

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Linear

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] {d N : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {η' : E' → E' [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- Proportional volume forms have proportional products with the planes. -/
theorem planeVolume_eq_mul {p : PlaneSpace E N} {p' : PlaneSpace E' N} {a : Fin (d + N) → E}
    {a' : Fin (d + N) → E'} {c : ℂ} (h : ∀ σ : Fin d → Fin (d + N),
      η p.fst (fun i => a (σ i)) = c * η' p'.fst fun i => a' (σ i)) (b : Fin (d + N) → Fin N → ℂ) :
    planeVolume N η p (fun k => planePoint (a k) (b k)) =
      c * planeVolume N η' p' fun k => planePoint (a' k) (b k) := by
  rw [planeVolume_apply, planeVolume_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, ← mul_assoc]
  exact congrArg (_ • · ) (congrArg (· * _) (h fun i => finSumFinEquiv (σ.out (.inl i))))

end Linear

/-- The volume forms of a product with the planes in its coordinates. -/
theorem pullbackVolume_planesEmbedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι) {s : ℝ}
    (hs : 0 < s) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (p : M × (Fin N → ℂ))
    (c : Fin (d + N) → (Fin d → ℂ) × (Fin N → ℂ)) :
    pullbackVolume (isKahlerEmbedding_planesEmbedding hs hι) (planeVolume N η) p
      (fun k => joinEquiv d N (c k)) = planeVolume N η (planesEmbedding s N ι p)
        fun k => planePoint (differentialAt (d := d) ι p.1 (c k).1) (s • (c k).2) :=
  congrArg (planeVolume N η (planesEmbedding s N ι p))
    (funext fun k => differentialAt_planesEmbedding hs.ne' hι.1.contMDiff p (c k))

variable {n : ℕ} {M Z X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X}

/-- The change between the coordinates of the fibre and those near the poles. -/
theorem IsPoleTarget.differentialAt_mfderiv (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) {x : M} {z : Z}
    (hxz : j x = i z) (v : Fin (2 * n) → ℂ) : differentialAt (d := 2 * n) ι x
      (mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) i z v) =
        fderiv ℂ poleMap (κ z) (differentialAt (d := 2 * n) κ z v) := by
  have : Nonempty M := ⟨x⟩
  have hj := h.isChartExtension
  let r := (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm
  have hr : ∀ y, r (j y) = y := fun y => hj.isOpenEmbedding.toOpenPartialHomeomorph_left_inv j
  have hjr : ∀ᶠ z' in 𝓝 z, j (r (i z')) = i z' := by
    filter_upwards [(h.isLocalDiffeomorph.contMDiff.continuous.continuousAt).preimage_mem_nhds
      (hj.isOpenEmbedding.isOpen_range.mem_nhds ⟨x, hxz⟩)] with z' hz'
    obtain ⟨y, hy⟩ := hz'
    rw [← hy, hr]
  have hrx : r (i z) = x := by rw [← hxz, hr]
  have hi := h.isLocalDiffeomorph.contMDiff.mdifferentiableAt (x := z) (by simp)
  have hτ : MDifferentiableAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) (r ∘ i) z :=
    MDifferentiableAt.comp z (((hj.contMDiffOn_symm ∞).contMDiffAt
      (hj.isOpenEmbedding.isOpen_range.mem_nhds ⟨x, hxz⟩)).mdifferentiableAt (by simp)) hi
  have h1 := differentialAt_comp_mfderiv hn hι hκ (τ := r ∘ i) ((h.apply_eq_iff x z).1 hxz).1 hτ
    (hjr.mono fun z' hz' => ((h.apply_eq_iff _ _).1 hz').2) v
  have h2 := mfderiv_comp z ((hj.contMDiff (I := 𝓘(ℝ, Fin (2 * n) → ℂ)) ∞).mdifferentiableAt
    (x := (r ∘ i) z) (by simp)) hτ
  have h3 : (mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) i z : (Fin (2 * n) → ℂ) →L[ℝ] _) =
      mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) (r ∘ i) z :=
    (Filter.EventuallyEq.mfderiv_eq (f₁ := j ∘ r ∘ i) (f := i) hjr).symm.trans
      (h2.trans (by rw [hj.mfderiv_eq]; rfl))
  have h4 : (r ∘ i) z = x := hrx
  rw [h4] at h1
  exact (congrArg (fun L : (Fin (2 * n) → ℂ) →L[ℝ] (Fin (2 * n) → ℂ) =>
    differentialAt (d := 2 * n) ι x (L v)) h3).trans h1

/-- The volume forms of the fibre near the poles. -/
theorem IsPoleTarget.fibreVolume_eq (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) (hZ : range κ = poleSet n (fibrePolynomial μ))
    {x : M} {z : Z} (hxz : j x = i z) (hz : poleFunction n (κ z) ≠ 0)
    (v : Fin (2 * n) → Fin (2 * n) → ℂ) :
    fibreVolume n (ι x) (fun k => differentialAt (d := 2 * n) ι x
      (mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) i z (v k))) =
        (poleFunction n (κ z))⁻¹ * levelVolume (poleEquation n (fibrePolynomial μ)) (κ z)
          fun k => differentialAt (d := 2 * n) κ z (v k) := by
  have hz' : κ z ∈ poleSet n (fibrePolynomial μ) := hZ ▸ mem_range_self z
  rw [funext fun k => h.differentialAt_mfderiv hn hι hκ hxz (v k), ((h.apply_eq_iff x z).1 hxz).2]
  exact fibreVolume_poleMap hn hz ((isRegularFibre_poleSet hn hμ).surjective _ hz') fun k =>
    ((isRegularFibre_poleSet hn hμ).mem_tangent_iff hz').1
      (hZ ▸ (mem_tangent_range_iff hκ).2 ⟨v k, rfl⟩)

/-- **The volume forms of the target** and the planes are near the poles those without poles divided
by the function `f`. -/
theorem IsPoleTarget.exists_planeVolume (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∃ ν' : X × (Fin N → ℂ) → (Fin (2 * n + N) → ℂ) [⋀^Fin (2 * n + N)]→ₗ[ℂ] ℂ,
      ∀ p : X × (Fin N → ℂ), p.1 ∈ range i → IsContinuousVolumeAt ν' p ∧ ν' p ≠ 0 ∧
        (∀ ζ : PlanePair, IsContinuousVolumeAt (fun q : (X × (Fin N → ℂ)) × PlanePair =>
          suspendedVolume (ν' q.1)) (p, ζ)) ∧
        (extend i (fun z => poleFunction n (κ z)) 0 p.1 ≠ 0 →
          extend (Prod.map j id) (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
            (planeVolume N (fibreVolume n))) 0 p =
              (extend i (fun z => poleFunction n (κ z)) 0 p.1)⁻¹ • ν' p) := by
  have hκ' := isKahlerEmbedding_planesEmbedding (N := N) hs hκ
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hη : IsVolumeFormOn (range (planesEmbedding s N κ))
      (planeVolume N (levelVolume (poleEquation n (fibrePolynomial μ)))) := by
    rw [range_planesEmbedding hs.ne', hZ]
    exact isVolumeFormOn_planeVolume (isVolumeFormOn_poleSet hn hμ)
  let D (z : Z) : (Fin (2 * n) → ℂ) →L[ℝ] (Fin (2 * n) → ℂ) :=
    mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) i z
  let D' (p : Z × (Fin N → ℂ)) : (Fin (2 * n + N) → ℂ) →L[ℝ] (Fin (2 * n + N) → ℂ) :=
    mfderiv 𝓘(ℝ, Fin (2 * n + N) → ℂ) 𝓘(ℝ, Fin (2 * n + N) → ℂ) (Prod.map i id) p
  have hD (p : Z × (Fin N → ℂ)) (v : (Fin (2 * n) → ℂ) × (Fin N → ℂ)) :
      D' p (joinEquiv (2 * n) N v) = joinEquiv (2 * n) N (D p.1 v.1, v.2) :=
    mfderiv_prodMap_join (h.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) p.1) v
  have hDI (z : Z) (v : Fin (2 * n) → ℂ) : D z (Complex.I • v) = Complex.I • D z v :=
    h.intertwinesPaths 0 (left_mem_Icc.2 zero_le_one) z v
  have h1 : IntertwinesPaths (Prod.map i (id : (Fin N → ℂ) → _))
      (complexStructurePath (d := 2 * n + N) (Z × (Fin N → ℂ)))
      (complexStructurePath (d := 2 * n + N) (X × (Fin N → ℂ))) := by
    intro t ht p v
    obtain ⟨v, rfl⟩ := (joinEquiv (2 * n) N).surjective v
    change D' p (Complex.I • joinEquiv (2 * n) N v) = Complex.I • D' p (joinEquiv (2 * n) N v)
    rw [← joinEquiv_smul, hD, hD, ← joinEquiv_smul]
    exact congrArg (joinEquiv (2 * n) N) (Prod.ext (hDI p.1 v.1) rfl)
  have h2 := (isPhasedPair_pullbackVolume hκ' hη (L₀ := ∅) (L₁ := ∅) (θ₀ := 0) (θ₁ := 0)
    ⟨continuousOn_empty _, fun _ h => h.elim⟩ ⟨continuousOn_empty _, fun _ h => h.elim⟩)
  obtain ⟨ν', hν'⟩ := StripIndex.exists_carriedVolume (isLocalDiffeomorph_prodMap (B := Fin N → ℂ)
    h.isLocalDiffeomorph) (h.injective.prodMap injective_id) h1
    (fun z => h2.isPhasedPairOff.continuousAt z (notMem_empty z)) h2.ne_zero
  refine ⟨ν', ?_⟩
  rintro ⟨_, ζ⟩ ⟨z, rfl⟩
  obtain ⟨h3, h4, h5⟩ := hν' (z, ζ)
  refine ⟨h3, h4, fun a => IsContinuousVolumeAt.carried (i := Prod.map (Prod.map i id) id)
    (z := ((z, ζ), a)) (ν := fun q => suspendedVolume (pullbackVolume hκ' _ q.1)) ?_
    (isLocalDiffeomorph_prodMap (isLocalDiffeomorph_prodMap h.isLocalDiffeomorph) _)
    (Filter.Eventually.of_forall fun q => suspendedVolume_carried ?_ (hν' q.1).2.2), fun hz => ?_⟩
  · exact fun v => (continuousOn_volumeInChart_suspendedVolume h2.continuousOn _).continuousAt
      (((isOpen_extChartAt_target _).prod isOpen_univ).mem_nhds
        ⟨mem_extChartAt_target _, mem_univ _⟩)
  · exact (isLocalDiffeomorph_prodMap h.isLocalDiffeomorph).contMDiff.mdifferentiable (by simp) _
  simp only [h.injective.extend_apply] at hz ⊢
  obtain ⟨x, hx⟩ : i z ∈ range j := not_not.1 fun h' =>
    hz ((h.poleFunction_eq_zero_iff hn hY hZ z).2 h')
  have hxz := ((h.apply_eq_iff x z).1 hx).2
  have hj' : Injective (Prod.map j (id : (Fin N → ℂ) → _)) :=
    h.isChartExtension.isOpenEmbedding.injective.prodMap injective_id
  have hxζ : (i z, ζ) = Prod.map j id (x, ζ) := Prod.ext hx.symm rfl
  refine ((congrArg _ hxζ).trans (hj'.extend_apply _ _ (x, ζ))).trans ?_
  have hsurj : Surjective (D' (z, ζ)) := by
    have h6 := isLocalDiffeomorph_prodMap (n := N) (B := Fin N → ℂ)
      h.isLocalDiffeomorph (z, ζ)
    have h7 := (h6.mfderivToContinuousLinearEquiv (by simp)).surjective
    rwa [← ContinuousLinearEquiv.coe_coe, h6.mfderivToContinuousLinearEquiv_coe] at h7
  refine AlternatingMap.ext fun w => ?_
  choose v hv using fun k => hsurj (w k)
  choose c hc using fun k => (joinEquiv (2 * n) N).surjective (v k)
  obtain rfl : (fun k => joinEquiv (2 * n) N (D z (c k).1, (c k).2)) = w :=
    funext fun k => by rw [← hD (z, ζ), hc, hv]
  rw [AlternatingMap.smul_apply, smul_eq_mul]
  refine (pullbackVolume_planesEmbedding hι hs _ (x, ζ) _).trans ?_
  refine (planeVolume_eq_mul (η' := levelVolume (poleEquation n (fibrePolynomial μ)))
    (p' := planesEmbedding s N κ (z, ζ)) (a' := fun k => differentialAt (d := 2 * n) κ z (c k).1)
    (fun σ => h.fibreVolume_eq hn hι hκ hμ hZ hx hz fun k => (c (σ k)).1)
      fun k => s • (c k).2).trans (congrArg _ ?_)
  exact (pullbackVolume_planesEmbedding hκ hs _ (z, ζ) c).symm.trans ((h5 _).symm.trans
    (congrArg (ν' (i z, ζ)) (funext fun k => hD (z, ζ) (c k))))

end SymplecticKhovanov
