/-
The primitive of a closed twisted form with a value on the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.ContractionPrimitive
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Diagonal
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Square
import Canon.Lemmas.Gauge.AxelrodSinger.Family.TwistedContraction

/-!
# Primitives with zero contraction on the diagonal

Around an acyclic flat connection a closed twisted two-form on pairs of distinct points, with a
value of zero contraction on the diagonal, is the derivative of a twisted one-form with a value of
zero contraction there: near the diagonal by the contraction along the segments, what is left
extends to all pairs, where closed twisted two-forms are exact.

## Main results

* `Gauge.AxelrodSinger.IsTwistedOn.exists_primitive`.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A form of the first point restricted to the diagonal is the form. -/
theorem pullback_fst_diagonal [IsManifold (𝓡 3) ∞ M] {k : ℕ}
    (θ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) (y : M) :
    Manifold.pullback (𝓡 3) I₂ (fun y => (y, y)) (Manifold.pullback I₂ (𝓡 3) Prod.fst θ) y = θ y :=
  (pullback_pullback_at (g := fun y : M => (y, y)) (h := Prod.fst) mdifferentiableAt_fst
    (mdifferentiableAt_id.prodMk mdifferentiableAt_id) θ).trans (pullback_id_at θ y)

/-- **A diagonal form of degree zero transported and cut off**: its derivative is a closed twisted
form on all pairs with the derivative as restriction to the diagonal. -/
theorem Collar.exists_exactExtension [CompactSpace M] (C : Collar τ)
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    {γ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {δ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hγ : IsDiagonalForm Θ γ) (hδ : IsDiagonalForm Θ δ) (hγd : IsDiagonalDeriv Θ γ δ) :
    ∃ D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ univ D ∧ IsTwistedDerivOn Θ univ D 0 ∧ diagonalRestriction D = δ := by
  obtain ⟨T, hT, hTv, -⟩ := C.exists_transported (Θ := Θ) (fun p => γ p ![])
    (fun a p ξ ζ => hγ.equivariant a p ![] ξ ζ)
    (fun U s hs ξ ζ y hy => (hγ.smooth U s hs ξ ζ).contMDiffAt_apply hs.1 hy)
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_diagonalCutoff M (isOpen_transportDomain (C := C) (Θ := Θ))
    (mem_transportDomain_self hsec)
  have hTχ : IsTwistedOn Θ univ (scaledPair χ T) :=
    (hT.mono inter_subset_right).scaled isOpen_univ hχ hχs
  obtain ⟨D, hD, hDd⟩ := exists_twistedDeriv hsec isOpen_univ hTχ
  refine ⟨D, hD, hDd.deriv_zero isOpen_univ hTχ, funext fun p => ?_⟩
  obtain ⟨U, s, hs, hy⟩ := hsec (P.proj p)
  set y := P.proj p
  have hev : ∀ ξ ζ, ∀ᶠ z in 𝓝 (y, y), pairComponent (scaledPair χ T) s s ξ ζ z =
      Manifold.pullback I₂ (𝓡 3) Prod.fst (diagComponent γ s ξ ζ) z := fun ξ ζ => by
    filter_upwards [(hχ1 y), (isOpen_segmentSet (C := C) hs.1).mem_nhds (mem_segmentSet_self hy)]
      with z hz hzU
    rw [pairComponent_scaledPair χ (hs.2.2 _ (fst_mem_of_mem_segmentSet hzU)).1
      (hs.2.2 _ (snd_mem_of_mem_segmentSet hzU)).1, hz, one_smul]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply]
    exact (hTv U s hs z hzU ξ ζ v).trans (congrArg (fun w => γ (s z.1) w ξ ζ)
      (Subsingleton.elim _ _))
  have hcomp : ∀ ξ ζ, diagComponent (diagonalRestriction D) s ξ ζ y = diagComponent δ s ξ ζ y := by
    intro ξ ζ
    rw [diagComponent_diagonalRestriction, ← hγd U s hs ξ ζ y hy]
    have h1 : pairComponent D s s ξ ζ (y, y) =
        Manifold.pullback I₂ (𝓡 3) Prod.fst (Manifold.extDeriv (𝓡 3) (diagComponent γ s ξ ζ))
          (y, y) := by
      rw [← hDd U U s s hs hs ξ ζ (y, y) ⟨⟨hy, hy⟩, mem_univ _⟩,
        extDeriv_congr_of_eventuallyEq (hev ξ ζ)]
      exact (hγ.smooth U s hs ξ ζ).extDeriv_pullback (hs.1.prod hs.1) (f := Prod.fst)
        (fun z _ => contMDiffAt_fst) (fun z hz => hz.1) ⟨hy, hy⟩
    rw [pullback_apply_congr (f := fun y : M => (y, y)) (η' := Manifold.pullback I₂ (𝓡 3) Prod.fst
        (Manifold.extDeriv (𝓡 3) (diagComponent γ s ξ ζ))) h1]
    exact pullback_fst_diagonal _ y
  obtain ⟨a, ha⟩ := P.exists_smul_eq ((hs.2.2 y hy).1.trans rfl : P.proj (s y) = P.proj p)
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  rw [← ha, hD.isDiagonalForm.equivariant, hδ.equivariant]
  exact congrArg (fun A : E₃ [⋀^Fin 1]→L[ℝ] ℝ => A v) (hcomp _ _)

omit [FiniteDimensional ℝ E] in
/-- **The part far from the diagonal extends.**  A closed form on pairs of distinct points equal
to the transported form near the diagonal is a closed form on all pairs. -/
theorem Collar.exists_extension [CompactSpace M] (C : Collar τ)
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    {D S : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ (distinctPairs M) D) (hd : IsTwistedDerivOn Θ (distinctPairs M) D 0)
    (hS : IsTwistedOn Θ (C.transportDomain Θ) S)
    (hSd : IsTwistedDerivOn Θ (C.transportDomain Θ) S 0)
    {V : Set (M × M)} (hV : IsOpen V) (hVdiag : ∀ y, (y, y) ∈ V)
    (hVN : V ⊆ C.transportDomain Θ)
    (he : ∀ p q, P.proj p ≠ P.proj q → (P.proj p, P.proj q) ∈ V → D p q = S p q) :
    ∃ D' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ univ D' ∧ IsTwistedDerivOn Θ univ D' 0 ∧
        (∀ p q, P.proj p ≠ P.proj q → D' p q = D p q) ∧ ∀ p, D' p p = S p p := by
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_diagonalCutoff M hV hVdiag
  have h1 : tsupport (fun z => 1 - χ z) ⊆ distinctPairs M := by
    intro z hz
    by_contra h
    have h' : z = (z.1, z.1) := Prod.ext rfl (not_not.1 h).symm
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
    rw [h']
    exact (hχ1 z.1).mono fun w hw => by simp [hw]
  set D' := scaledPair (fun z => 1 - χ z) D + scaledPair χ S
  have hD' : IsTwistedOn Θ univ D' :=
    ((hD.mono inter_subset_right).scaled isOpen_univ (contMDiff_const.sub hχ) h1).add
      ((hS.mono inter_subset_right).scaled isOpen_univ hχ (hχs.trans hVN))
  have hval : ∀ p q, D' p q = (1 - χ (P.proj p, P.proj q)) • D p q +
      χ (P.proj p, P.proj q) • S p q := fun _ _ => rfl
  have hoff : ∀ p q, P.proj p ≠ P.proj q → D' p q = D p q := fun p q h => by
    rw [hval]
    by_cases hz : (P.proj p, P.proj q) ∈ V
    · rw [← he p q h hz]
      module
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hχs h')]
      module
  refine ⟨D', hD', hD'.equivariant.derivOn_of_local isEquivariantPair_zero fun z _ => ?_, hoff,
    fun p => ?_⟩
  · obtain ⟨U, s, hs, h1⟩ := hsec z.1
    obtain ⟨W, t, ht, h2⟩ := hsec z.2
    refine ⟨U, W, s, t, hs, ht, h1, h2, fun ξ ζ => ?_⟩
    by_cases hz : z ∈ distinctPairs M
    · have hV' : IsOpen ((U ×ˢ W) ∩ distinctPairs M) :=
        (hs.1.prod ht.1).inter isOpen_distinctPairs
      rw [extDeriv_congr_of_eqOn (η' := pairComponent D s t ξ ζ) hV' (fun w hw => by
        refine ContinuousAlternatingMap.ext fun v => ?_
        show D' (s w.1) (t w.2) v ξ ζ = D (s w.1) (t w.2) v ξ ζ
        rw [hoff]
        rw [(hs.2.2 _ hw.1.1).1, (ht.2.2 _ hw.1.2).1]
        exact hw.2) ⟨⟨h1, h2⟩, hz⟩]
      exact hd U W s t hs ht ξ ζ z ⟨⟨h1, h2⟩, hz⟩
    · have h' : z = (z.1, z.1) := Prod.ext rfl (not_not.1 hz).symm
      have hχz : ∀ᶠ w in 𝓝 z, χ w = 1 := by rw [h']; exact hχ1 z.1
      have hzN : z ∈ C.transportDomain Θ := by rw [h']; exact mem_transportDomain_self hsec _
      rw [extDeriv_congr_of_eventuallyEq (η' := pairComponent S s t ξ ζ)
        ((hχz.and ((hs.1.prod ht.1).eventually_mem (show z ∈ U ×ˢ W from ⟨h1, h2⟩))).mono
          fun w hw => by
            refine ContinuousAlternatingMap.ext fun v => ?_
            show D' (s w.1) (t w.2) v ξ ζ = S (s w.1) (t w.2) v ξ ζ
            rw [hval, (hs.2.2 _ hw.2.1).1, (ht.2.2 _ hw.2.2).1, hw.1]
            simp)]
      exact hSd U W s t hs ht ξ ζ z ⟨⟨h1, h2⟩, hzN⟩
  · rw [hval, (hχ1 (P.proj p)).self_of_nhds]
    module

/-- **Primitives.**  A closed twisted two-form on pairs of distinct points with a value of zero
contraction on the diagonal has a primitive with a value of zero contraction there. -/
theorem Collar.exists_primitive [CompactSpace M] (C : Collar τ)
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ (distinctPairs M) D) (hd : IsTwistedDerivOn Θ (distinctPairs M) D 0)
    (hσe : ∀ (a : G) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      σ (op a • p) v ξ ζ = σ p v (adjointMap I a ξ) (adjointMap I a ζ))
    (hv : HasDiagonalValue Θ D σ) (hz : HasZeroContraction I G B σ) :
    ∃ (μ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ))
      (β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
      IsTwistedOn Θ (distinctPairs M) μ ∧ IsTwistedDerivOn Θ (distinctPairs M) μ D ∧
        HasDiagonalValue Θ μ β ∧ IsDiagonalForm Θ β ∧ IsDiagonalDeriv Θ β σ ∧
        ∀ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
          ∀ (p : P.E) (v : Fin 1 → EuclideanSpace ℝ (Fin 3)) (a : Fin (Module.finrank ℝ E)),
            ∑ c, ∑ d, Gauge.structureConstant I (G := G) B b a c d * β p v (b c) (b d) = 0 := by
  obtain ⟨hσ, hσd⟩ := hv.isDiagonalForm hD hd hσe
  obtain ⟨S, hS, hSv, hSd⟩ := C.exists_transportedForm hσ
  obtain ⟨K, hK, hKd, hKv⟩ := C.exists_twistedContraction hD hd hσ hv hS hSv
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_diagonalCutoff M (isOpen_transportDomain (C := C) (Θ := Θ))
    (mem_transportDomain_self hsec)
  have hKχ : IsTwistedOn Θ (distinctPairs M) (scaledPair χ K) :=
    hK.scaled isOpen_distinctPairs hχ hχs
  obtain ⟨D', hD', hDd'⟩ := exists_twistedDeriv hsec isOpen_distinctPairs hKχ
  have hd2 : IsTwistedDerivOn Θ (distinctPairs M) (D - D') 0 := by
    have h := IsTwistedDerivOn.sub hD hD' hd (hDd'.deriv_zero isOpen_distinctPairs hKχ)
    rwa [sub_zero] at h
  set V := interior {z | χ z = 1} ∩ C.transportDomain Θ
  have hVdiag : ∀ y, (y, y) ∈ V := fun y =>
    ⟨mem_interior_iff_mem_nhds.2 (hχ1 y), mem_transportDomain_self hsec y⟩
  have heV : ∀ p q, P.proj p ≠ P.proj q → (P.proj p, P.proj q) ∈ V →
      (D - D') p q = S p q := by
    intro p q hne hV
    obtain ⟨U, s, hs, h1⟩ := hsec (P.proj p)
    obtain ⟨W, t, ht, h2⟩ := hsec (P.proj q)
    refine (hD.sub hD').equivariant.eq_of_pairComponent hS.equivariant (s := s) (t := t)
      (z := (P.proj p, P.proj q)) (hs.2.2 _ h1).1 (ht.2.2 _ h2).1 (fun ξ ζ => ?_) rfl rfl
    have hev : ∀ᶠ w in 𝓝 (P.proj p, P.proj q),
        pairComponent (scaledPair χ K) s t ξ ζ w = pairComponent K s t ξ ζ w := by
      filter_upwards [isOpen_interior.mem_nhds hV.1,
        (hs.1.prod ht.1).mem_nhds (show (P.proj p, P.proj q) ∈ U ×ˢ W from ⟨h1, h2⟩)]
        with w hw hw'
      have hw1 : w ∈ {z | χ z = 1} := interior_subset hw
      rw [pairComponent_scaledPair χ (hs.2.2 _ hw'.1).1 (ht.2.2 _ hw'.2).1, show χ w = 1 from hw1,
        one_smul]
    have h := (hDd' U W s t hs ht ξ ζ _ ⟨⟨h1, h2⟩, hne⟩).symm.trans
      ((extDeriv_congr_of_eventuallyEq hev).trans
        (hKd U W s t hs ht ξ ζ _ ⟨⟨h1, h2⟩, hne, hV.2⟩))
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h' := congrArg (fun A : (E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ => A v) h
    show D (s (P.proj p)) (t (P.proj q)) v ξ ζ - D' (s (P.proj p)) (t (P.proj q)) v ξ ζ = _
    rw [show D' (s (P.proj p)) (t (P.proj q)) v ξ ζ =
      D (s (P.proj p)) (t (P.proj q)) v ξ ζ - S (s (P.proj p)) (t (P.proj q)) v ξ ζ from h',
      sub_sub_cancel]
    rfl
  obtain ⟨D₃, hD₃, hD₃d, hD₃off, hD₃diag⟩ := C.exists_extension hsec (hD.sub hD') hd2 hS
    (hSd hσd) (isOpen_interior.inter (isOpen_transportDomain (C := C) (Θ := Θ))) hVdiag
    inter_subset_right heV
  obtain ⟨M₂, hM₂, hM₂d⟩ := exists_twisted_primitive hsec hΘ hB hD₃ hD₃d
  have hβd : IsDiagonalDeriv Θ (diagonalRestriction M₂) σ := by
    intro U s hs ξ ζ y hy
    rw [hM₂d.isDiagonalDeriv hM₂ U s hs ξ ζ y hy]
    have h1 : pairComponent D₃ s s ξ ζ (y, y) =
        Manifold.pullback I₂ (𝓡 3) Prod.fst (diagComponent σ s ξ ζ) (y, y) := by
      rw [← hSv U s hs (y, y) (mem_segmentSet_self hy)]
      refine ContinuousAlternatingMap.ext fun v => ?_
      show D₃ (s y) (s y) v ξ ζ = S (s y) (s y) v ξ ζ
      rw [hD₃diag]
    rw [diagComponent_diagonalRestriction,
      pullback_apply_congr (f := fun y : M => (y, y)) (η' := Manifold.pullback I₂ (𝓡 3) Prod.fst
        (diagComponent σ s ξ ζ)) h1]
    exact pullback_fst_diagonal _ y
  obtain ⟨γ, δ, hγ, hδ, hγd, hzero⟩ :=
    exists_contraction_primitive (B := B) hΘ ⟨⟨fun x y => hB.1.eq x y⟩, hB.2⟩ hM₂.isDiagonalForm
      hβd hz
  obtain ⟨D₄, hD₄, hD₄d, hD₄r⟩ := C.exists_exactExtension hsec hγ hδ hγd
  have hrest : diagonalRestriction (M₂ - D₄) = diagonalRestriction M₂ - δ := by
    rw [← hD₄r]
    rfl
  refine ⟨scaledPair χ K + (M₂ - D₄), diagonalRestriction M₂ - δ,
    hKχ.add ((hM₂.sub hD₄).mono (subset_univ _)), ?_, ?_, ?_, ?_, hzero⟩
  · have h := IsTwistedDerivOn.add hKχ ((hM₂.sub hD₄).mono (subset_univ _)) hDd'
      ((IsTwistedDerivOn.sub hM₂ hD₄ hM₂d hD₄d).mono (subset_univ _))
    intro U W s t hs ht ξ ζ z hz
    rw [h U W s t hs ht ξ ζ z hz]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show D' (s z.1) (t z.2) v ξ ζ + (D₃ (s z.1) (t z.2) v ξ ζ - 0) = D (s z.1) (t z.2) v ξ ζ
    rw [hD₃off _ _ (by rw [(hs.2.2 _ hz.1.1).1, (ht.2.2 _ hz.1.2).1]; exact hz.2)]
    show D' (s z.1) (t z.2) v ξ ζ +
      (D (s z.1) (t z.2) v ξ ζ - D' (s z.1) (t z.2) v ξ ζ - 0) = _
    ring
  · intro x₀ U s hs ξ ζ
    have h2 := (hM₂.sub hD₄).hasDiagonalValue
    rw [hrest] at h2
    refine ((hKv χ hχ hχs x₀ U s hs ξ ζ).add (h2 x₀ U s hs ξ ζ)).congr_value fun q _ _ => ?_
    ext w
    show pointValue x₀ (diagComponent 0 s ξ ζ) q (fun i => polarFace (w i)) + _ = _
    rw [show pointValue x₀ (diagComponent 0 s ξ ζ) q (fun i => polarFace (w i)) = 0 from rfl,
      zero_add]
    rfl
  · rw [← hrest]
    exact (hM₂.sub hD₄).isDiagonalForm
  · intro U s hs ξ ζ y hy
    have hsub : diagComponent (diagonalRestriction M₂ - δ) s ξ ζ =
        diagComponent (diagonalRestriction M₂) s ξ ζ - diagComponent δ s ξ ζ :=
      funext fun y => ContinuousAlternatingMap.ext fun v => rfl
    rw [hsub, (hM₂.isDiagonalForm.smooth U s hs ξ ζ).extDeriv_sub (hδ.smooth U s hs ξ ζ) hy,
      hβd U s hs ξ ζ y hy, extDeriv_congr_of_eqOn hs.1
        (η' := Manifold.extDeriv (𝓡 3) (diagComponent γ s ξ ζ))
        (fun w hw => (hγd U s hs ξ ζ w hw).symm) hy,
      extDeriv_extDeriv_apply hs.1 (hγ.smooth U s hs ξ ζ) hy, sub_zero]

end Gauge.AxelrodSinger

end
