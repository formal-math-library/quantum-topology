/-
Closed twisted two-forms on the square of a manifold are exact.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Components
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Diagonal
import Canon.Lemmas.Gauge.AxelrodSinger.Family.TwistedContraction
import Canon.Lemmas.Manifold.Propagator.Cech
import Canon.Lemmas.Manifold.Propagator.ConvexCover
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Twisted cohomology of the square

For an acyclic flat connection on a compact three-manifold every closed twisted two-form on pairs
of points is the derivative of a twisted one-form.  Over a contractible set of second points a
closed form is the sum of a derivative and of its slice at one point, which is exact by acyclicity;
over any open set closed forms of degree zero vanish, hence closed forms of degree one are exact,
and the primitives over the members of a finite cover are corrected to agree by a partition of
unity in the second point.

## Main results

* `Gauge.AxelrodSinger.eq_zero_of_closed`: closed forms of degree zero vanish.
* `Gauge.AxelrodSinger.exists_primitive_of_contracts`: exactness over a contractible set.
* `Gauge.AxelrodSinger.exists_twisted_primitive`: exactness on the square in degree two.
-/

open MulOpposite Set Filter Module Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {k : ℕ} {O : Set (M × M)}
  {B : LinearMap.BilinForm ℝ E}

/-- Through every point passes a parallel section, when every point of the base has one. -/
theorem exists_section_eq
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U) (p : P.E) :
    ∃ (U : Set M) (s : M → P.E),
      IsParallelSection Θ U s ∧ P.proj p ∈ U ∧ s (P.proj p) = p := by
  obtain ⟨U, s, hs, hx⟩ := hsec (P.proj p)
  obtain ⟨a, ha⟩ := P.exists_smul_eq (hs.2.2 _ hx).1
  exact ⟨U, fun y => op a • s y, hs.smul a, hx, ha⟩

/-- Forms with values in a finite-dimensional space are smooth where their coordinates are. -/
theorem contDiffWithinAt_formInChartB_of_forall [FiniteDimensional ℝ E]
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E} {x : M}
    (h : ∀ ψ : E →L[ℝ] ℝ, ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (𝓡 3) x fun y => ψ.compContinuousAlternatingMap (β y))
      (range (𝓡 3)) (extChartAt (𝓡 3) x x)) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) x β) (range (𝓡 3))
      (extChartAt (𝓡 3) x x) := by
  set b := finBasis ℝ E
  have key : ∀ z, Manifold.formInChartB (𝓡 3) x β z = ∑ c,
      (ContinuousLinearMap.toSpanSingleton ℝ (b c)).compContinuousAlternatingMap
        (Manifold.formInChartB (𝓡 3) x (fun y =>
          (LinearMap.toContinuousLinearMap (b.coord c)).compContinuousAlternatingMap (β y)) z) :=
    fun z => ContinuousAlternatingMap.ext fun v => by
      simp only [ContinuousAlternatingMap.sum_apply, Manifold.formInChartB_comp_continuousLinearMap]
      exact (b.sum_repr _).symm
  rw [funext key]
  exact ContDiffWithinAt.sum fun c _ =>
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E₃ ℝ E (Fin k)
      (ContinuousLinearMap.toSpanSingleton ℝ (b c))).contDiff.comp_contDiffWithinAt (h _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slice at the second point, as vectors. -/
theorem pullback_mk_right_apply (θ : (z : M × M) → TangentSpace I₂ z [⋀^Fin k]→L[ℝ] ℝ) (x y : M)
    (v : Fin k → E₃) :
    Manifold.pullback (𝓡 3) I₂ (fun u => (u, y)) θ x v = θ (x, y) fun i => (v i, 0) := by
  have hd : HasMFDerivAt (𝓡 3) I₂ (fun u : M => (u, y)) x
      ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x)).prod
        (0 : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) y)) :=
    (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const y x)
  show θ (x, y) (fun i => mfderiv (𝓡 3) I₂ (fun u : M => (u, y)) x (v i)) = _
  rw [hd.mfderiv]
  rfl

/-- The invariant inner product moves the action to the other argument. -/
theorem bilin_adjointMap_inv (hB : IsInvariantUnderAdjointAction I G B) (a : G) (x ξ : E) :
    B (LieGroup.adjoint I G a⁻¹ x) ξ = B x (adjointMap I a ξ) := by
  refine (hB a (LieGroup.adjoint I G a⁻¹ x) ξ).symm.trans ?_
  show B (adjointMap I a (adjointMap I a⁻¹ x)) (adjointMap I a ξ) = _
  rw [← adjointMap_mul, mul_inv_cancel, adjointMap_one_apply]

/-- **The slice of a closed twisted form** at a point of the bundle is, by the inner product, a
closed form with values in the adjoint bundle. -/
theorem exists_adjointSlice [FiniteDimensional ℝ E]
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ O D) (hd : IsTwistedDerivOn Θ O D 0) {q : P.E}
    (hq : ∀ x, (x, P.proj q) ∈ O) (ζ : E) :
    ∃ η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E,
      IsAdjointForm Θ η ∧ IsTwistedDeriv Θ η 0 ∧
        ∀ p v ξ, B (η p v) ξ = D p q (fun i => (v i, 0)) ξ ζ := by
  obtain ⟨hsym, hpos, hinv⟩ := hB
  have hn : B.Nondegenerate :=
    ⟨fun x hx => by_contra fun h => (hpos x h).ne' (hx x),
      fun x hx => by_contra fun h => (hpos x h).ne' (hx x)⟩
  have hext : ∀ x x' : E, (∀ ξ, B x ξ = B x' ξ) → x = x' := fun x x' h =>
    sub_eq_zero.1 (hn.1 _ fun ξ => by rw [map_sub, LinearMap.sub_apply, h ξ, sub_self])
  set R : (E →L[ℝ] ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((B.toDual hn).symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  have hR : ∀ (φ : E →L[ℝ] ℝ) ξ, B (R φ) ξ = φ ξ := fun φ ξ =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hn) _ _
  set η : P.E → E₃ [⋀^Fin k]→L[ℝ] E := fun p =>
    (R.comp ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ζ).comp
      exchangeArguments)).compContinuousAlternatingMap
        ((D p q).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E₃ E₃))
  have hval : ∀ p v ξ, B (η p v) ξ = D p q (fun i => (v i, 0)) ξ ζ := fun p v ξ => hR _ ξ
  obtain ⟨V, t, ht, hy, hty⟩ := exists_section_eq hsec q
  -- the compositions with functionals are slices of components
  have hslice : ∀ (s : M → P.E) (ξ : E) (ψ : E →L[ℝ] ℝ), (∀ x, ψ x = B x ξ) →
      (fun y => ψ.compContinuousAlternatingMap (sectionForm η s y)) =
        Manifold.pullback (𝓡 3) I₂ (fun u => (u, P.proj q)) (pairComponent D s t ξ ζ) := by
    intro s ξ ψ hψ
    funext y
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (hψ _).trans ((hval (s y) v ξ).trans ?_)
    refine Eq.trans ?_ (pullback_mk_right_apply _ y _ v).symm
    show _ = D (s y) (t (P.proj q)) (fun i => (v i, 0)) ξ ζ
    rw [hty]
  have hmk : ∀ u : M, ContMDiffAt (𝓡 3) I₂ ∞ (fun u : M => (u, P.proj q)) u := fun u =>
    contMDiffAt_id.prodMk contMDiffAt_const
  have hsm : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ,
      Manifold.IsSmoothFormOn (𝓡 3) U
        (Manifold.pullback (𝓡 3) I₂ (fun u => (u, P.proj q)) (pairComponent D s t ξ ζ)) :=
    fun U s hs ξ => (hD.smooth U V s t hs ht ξ ζ).pullback hs.1
      (fun u _ => hmk u) fun u hu => ⟨⟨hu, hy⟩, hq u⟩
  have hcd : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x ∈ U,
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) x (sectionForm η s)) (range (𝓡 3))
        (extChartAt (𝓡 3) x x) := fun U s hs x hx =>
    contDiffWithinAt_formInChartB_of_forall fun ψ => by
      rw [hslice s ((B.toDual hn).symm ψ.toLinearMap) ψ fun y =>
        ((hsym.eq y _).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hn) _ _)).symm]
      exact hsm U s hs _ x hx
  refine ⟨η, isAdjointForm_of_cover (fun a p v => hext _ _ fun ξ => ?_)
    (fun W s hs x hx => ⟨W, s, hs, hx, hcd W s hs x hx⟩), fun U s hs x hx => ?_, hval⟩
  · rw [hval, bilin_adjointMap_inv hinv, hval]
    have h := hD.equivariant a 1 p q (fun i => (v i, 0)) ξ ζ
    rwa [op_one, one_smul, adjointMap_one_apply] at h
  · refine ContinuousAlternatingMap.ext fun v => hext _ _ fun ξ => ?_
    show B 0 ξ = _
    rw [map_zero, LinearMap.zero_apply]
    have hψ : ∀ y, LinearMap.toContinuousLinearMap (B.flip ξ) y = B y ξ := fun y => rfl
    have h := Manifold.extDeriv_comp_apply (LinearMap.toContinuousLinearMap (B.flip ξ))
      ((hcd U s hs x hx).differentiableWithinAt (by simp))
    rw [hslice s ξ _ hψ, (hD.smooth U V s t hs ht ξ ζ).extDeriv_pullback hs.1
      (fun u _ => hmk u) (fun u hu => ⟨⟨hu, hy⟩, hq u⟩) hx] at h
    have h0 : Manifold.pullback (𝓡 3) I₂ (fun u : M => (u, P.proj q))
        (Manifold.extDeriv I₂ (pairComponent D s t ξ ζ)) x = 0 := by
      refine (pullback_apply_congr (f := fun u : M => (u, P.proj q)) (η' := 0)
        ((hd U V s t hs ht ξ ζ _ ⟨⟨hx, hy⟩, hq x⟩).trans rfl)).trans ?_
      rw [Manifold.pullback_zero]
      rfl
    exact congrArg (fun A : E₃ [⋀^Fin (k + 1)]→L[ℝ] ℝ => A v) (h0.symm.trans h)

/-- **Closed forms of degree zero vanish** over every set of second points. -/
theorem eq_zero_of_closed [FiniteDimensional ℝ E]
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) {W : Set M}
    {f : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hf : IsTwistedOn Θ (univ ×ˢ W) f) (hd : IsTwistedDerivOn Θ (univ ×ˢ W) f 0) (p : P.E)
    {q : P.E} (hq : P.proj q ∈ W) : f p q = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  obtain ⟨η, hη, hηd, hval⟩ :=
    exists_adjointSlice hsec hB hf hd (fun x => ⟨mem_univ x, hq⟩) ζ
  have h := hval p (fun i => (v i).1) ξ
  rw [hΘ.1 η hη hηd, show (fun i => ((v i).1, (0 : E₃))) = v from funext fun i => i.elim0] at h
  exact h.symm.trans (LinearMap.map_zero₂ B ξ)

/-- A family with the values of another over an open set has its derivative. -/
theorem IsTwistedDerivOn.congr_values
    {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (h : IsTwistedDerivOn Θ O L D) (hO : IsOpen O)
    (he : ∀ p q, (P.proj p, P.proj q) ∈ O → L' p q = L p q) :
    IsTwistedDerivOn Θ O L' D := fun U W s t hs ht ξ ζ z hz => by
  refine (extDeriv_congr_of_eqOn ((hs.1.prod ht.1).inter hO) (fun w hw => ?_) hz).trans
    (h U W s t hs ht ξ ζ z hz)
  refine ContinuousAlternatingMap.ext fun v => ?_
  show L' (s w.1) (t w.2) v ξ ζ = L (s w.1) (t w.2) v ξ ζ
  rw [he _ _ (by rw [(hs.2.2 _ hw.1.1).1, (ht.2.2 _ hw.1.2).1]; exact hw.2)]

/-- The values of the derivative over the set are determined. -/
theorem IsTwistedDerivOn.eq_values
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {D D' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin (k + 1)]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (h : IsTwistedDerivOn Θ O L D) (h' : IsTwistedDerivOn Θ O L D') {p q : P.E}
    (hpq : (P.proj p, P.proj q) ∈ O) : D p q = D' p q := by
  obtain ⟨U, s, hs, hx, hsp⟩ := exists_section_eq hsec p
  obtain ⟨W, t, ht, hy, htq⟩ := exists_section_eq hsec q
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  have e : pairComponent D s t ξ ζ (P.proj p, P.proj q) v =
      pairComponent D' s t ξ ζ (P.proj p, P.proj q) v := by
    rw [← h U W s t hs ht ξ ζ _ ⟨⟨hx, hy⟩, hpq⟩, h' U W s t hs ht ξ ζ _ ⟨⟨hx, hy⟩, hpq⟩]
  change D (s (P.proj p)) (t (P.proj q)) v ξ ζ = D' (s (P.proj p)) (t (P.proj q)) v ξ ζ at e
  rwa [hsp, htq] at e

/-- The zero form. -/
theorem isTwistedOn_zero : IsTwistedOn Θ O
    (0 : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) :=
  ⟨isEquivariantPair_zero, fun _ _ _ _ _ _ _ _ => isSmoothFormOn_zero⟩

/-- Finite sums. -/
theorem isTwistedOn_sum {ι : Type*} (u : Finset ι)
    {F : ι → P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)} (h : ∀ i ∈ u, IsTwistedOn Θ O (F i)) :
    IsTwistedOn Θ O (∑ i ∈ u, F i) :=
  Finset.sum_induction F (IsTwistedOn Θ O) (fun _ _ ha hb => ha.add hb) isTwistedOn_zero h

/-- **Families over the members of a cover that agree glue**, with a common derivative. -/
theorem exists_twisted_glue {ι : Type*} {W : ι → Set M} (hW : ∀ i, IsOpen (W i))
    {F : ι → P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hF : ∀ i, IsTwistedOn Θ (univ ×ˢ W i) (F i))
    (hd : ∀ i, IsTwistedDerivOn Θ (univ ×ˢ W i) (F i) D)
    (hag : ∀ i j p q, P.proj q ∈ W i → P.proj q ∈ W j → F i p q = F j p q) :
    ∃ L, IsTwistedOn Θ (univ ×ˢ ⋃ i, W i) L ∧
      IsTwistedDerivOn Θ (univ ×ˢ ⋃ i, W i) L D := by
  classical
  let L : P.E → P.E → (E₃ × E₃) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := fun p q =>
    if h : ∃ i, P.proj q ∈ W i then F h.choose p q else 0
  have hLv : ∀ i p q, P.proj q ∈ W i → L p q = F i p q := fun i p q hq => by
    have h : ∃ i, P.proj q ∈ W i := ⟨i, hq⟩
    simp only [L, dif_pos h]
    exact hag _ _ p q h.choose_spec hq
  have hLe : IsEquivariantPair I L := fun a b p q v ξ ζ => by
    by_cases h : ∃ i, P.proj q ∈ W i
    · obtain ⟨i, hi⟩ := h
      rw [hLv i _ _ (by rwa [P.proj_smul]), hLv i _ _ hi]
      exact (hF i).equivariant a b p q v ξ ζ
    · simp only [L, dif_neg h, dif_neg (show ¬ ∃ i, P.proj (op b • q) ∈ W i by rwa [P.proj_smul])]
      rfl
  refine ⟨L, ⟨hLe, fun U V s t hs ht ξ ζ z hz => ?_⟩, fun U V s t hs ht ξ ζ z hz => ?_⟩
  all_goals obtain ⟨i, hi⟩ := mem_iUnion.1 hz.2.2
  · exact (((hF i).smooth U V s t hs ht ξ ζ).congr
      ((hs.1.prod ht.1).inter (isOpen_univ.prod (hW i))) fun w hw => by
        refine ContinuousAlternatingMap.ext fun v => ?_
        show L (s w.1) (t w.2) v ξ ζ = F i (s w.1) (t w.2) v ξ ζ
        rw [hLv i _ _ (by rw [(ht.2.2 _ hw.1.2).1]; exact hw.2.2)]) z ⟨hz.1, mem_univ _, hi⟩
  · exact ((hd i).congr_values (isOpen_univ.prod (hW i)) fun p q h => hLv i p q h.2)
      U V s t hs ht ξ ζ z ⟨hz.1, mem_univ _, hi⟩

/-- **Primitives of the slices**, bilinear in the two vectors. -/
theorem exists_slicePrimitive [FiniteDimensional ℝ E]
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ O D) (hd : IsTwistedDerivOn Θ O D 0) {q : P.E}
    (hq : ∀ x, (x, P.proj q) ∈ O) :
    ∃ ν : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ),
      (∀ (a : G) (p : P.E) v ξ ζ, ν (op a • p) v ξ ζ = ν p v (adjointMap I a ξ) ζ) ∧
      ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ,
        Manifold.IsSmoothFormOn (𝓡 3) U (diagComponent ν s ξ ζ) ∧
        ∀ x ∈ U, ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3),
          Manifold.extDeriv (𝓡 3) (diagComponent ν s ξ ζ) x v =
            D (s x) q (fun i => (v i, 0)) ξ ζ := by
  choose η hη hηd hηv using exists_adjointSlice hsec hB hD hd hq
  set b := finBasis ℝ E
  choose lam hlam hlamd using fun c => hΘ.2 k (η (b c)) (hη _) (hηd _)
  set ψ : E → E →L[ℝ] ℝ := fun ξ => LinearMap.toContinuousLinearMap (B.flip ξ)
  have hψ : ∀ ξ w, ψ ξ w = B w ξ := fun ξ w => rfl
  set g : P.E → E → E → E₃ [⋀^Fin k]→L[ℝ] ℝ := fun p ξ ζ =>
    ∑ c, b.coord c ζ • (ψ ξ).compContinuousAlternatingMap (lam c p)
  have hgv : ∀ p ξ ζ v, g p ξ ζ v = ∑ c, b.coord c ζ * B (lam c p v) ξ := fun p ξ ζ v => by
    simp [g, hψ]
  choose ν hν using fun p => exists_bilinearValued (g p) fun c ξ ξ' ζ => by
    constructor <;> refine ContinuousAlternatingMap.ext fun v => ?_ <;>
      simp [hgv, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add, add_mul, mul_left_comm,
        mul_assoc]
  refine ⟨ν, fun a p v ξ ζ => ?_, fun U s hs ξ ζ => ?_⟩
  · simp only [hν, hgv]
    refine Finset.sum_congr rfl fun c _ => congrArg (b.coord c ζ * ·) ?_
    rw [(hlam c).1 a p v, bilin_adjointMap_inv hB.2.2]
  set f : Fin (finrank ℝ E) → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ :=
    fun c x => (ψ ξ).compContinuousAlternatingMap (sectionForm (lam c) s x) with hfdef
  have hfs : ∀ c, Manifold.IsSmoothFormOn (𝓡 3) U (f c) := fun c x hx => by
    rw [hfdef, Manifold.formInChartB_comp_continuousLinearMap]
    exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E₃ E ℝ (Fin k)
      (ψ ξ)).contDiff.comp_contDiffWithinAt (isSmoothFormOn_sectionForm (hlam c) hs x hx)
  have he : diagComponent ν s ξ ζ = ∑ c, b.coord c ζ • f c := by
    funext x
    refine Eq.trans (ContinuousAlternatingMap.ext fun v => hν (s x) v ξ ζ)
      (Finset.sum_apply x Finset.univ fun c => b.coord c ζ • f c).symm
  rw [he]
  refine ⟨isSmoothFormOn_sum _ fun c _ => (hfs c).smul _, fun x hx v => ?_⟩
  have hdc : ∀ c, Manifold.extDeriv (𝓡 3) (b.coord c ζ • f c) x =
      (show E₃ [⋀^Fin (k + 1)]→L[ℝ] ℝ from
        b.coord c ζ • (ψ ξ).compContinuousAlternatingMap (η (b c) (s x))) := fun c => by
    rw [Manifold.extDeriv_smul, Pi.smul_apply, hfdef, Manifold.extDeriv_comp_apply _
      ((isSmoothFormOn_sectionForm (hlam c) hs x hx).differentiableWithinAt (by simp)),
      hlamd c U s hs x hx]
    rfl
  rw [extDeriv_sum_apply _ (fun c _ => (hfs c).smul (b.coord c ζ)) hx,
    Finset.sum_congr rfl fun c _ => hdc c]
  refine (map_sum (ContinuousAlternatingMap.apply ℝ E₃ ℝ v)
    (fun c => b.coord c ζ • (ψ ξ).compContinuousAlternatingMap (η (b c) (s x))) _).trans ?_
  conv_rhs => rw [← b.sum_repr ζ, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul (D (s x) q (fun i => (v i, 0)) ξ)]
  exact congrArg (b.coord c ζ * ·) (hηv (b c) (s x) v ξ)

/-- **Closed forms are exact over a contractible set** of second points inside the domain of a
parallel section. -/
theorem exists_primitive_of_contracts [FiniteDimensional ℝ E]
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {W : Set M} {t : M → P.E} (ht : IsParallelSection Θ W t)
    (hc : Manifold.ContractsToPoints (𝓡 3) W)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ (univ ×ˢ W) D) (hd : IsTwistedDerivOn Θ (univ ×ˢ W) D 0) :
    ∃ L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ (univ ×ˢ W) L ∧ IsTwistedDerivOn Θ (univ ×ˢ W) L D := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, isTwistedOn_zero, fun U V s t _ _ ξ ζ z hz => hz.2.2.elim⟩
  obtain ⟨G₀, hG, hG1, hG0⟩ := hc y₀ hy₀
  obtain ⟨ν, hνe, hν⟩ := exists_slicePrimitive hsec hΘ hB hD hd (q := t y₀) fun x => by
    rw [(ht.2.2 y₀ hy₀).1]
    exact ⟨mem_univ x, hy₀⟩
  choose U s hs hxU using hsec
  -- the contraction
  set Φ : (M × M) × ℝ → M × M := fun p => (p.1.1, G₀ (p.1.2, p.2))
  have hO : ∀ i, IsOpen (U i ×ˢ W) := fun i => (hs i).1.prod ht.1
  have hΦ : ∀ i, ∀ p ∈ (U i ×ˢ W) ×ˢ (univ : Set ℝ),
      ContMDiffAt (I₂.prod 𝓘(ℝ)) I₂ ∞ Φ p ∧ Φ p ∈ (U i ×ˢ W) ∩ univ ×ˢ W := fun i p hp =>
    ⟨(contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk
      (ContMDiffAt.comp (g := G₀) p (hG _ hp.1.2 p.2).2
        ((contMDiffAt_snd.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)),
      ⟨hp.1.1, (hG _ hp.1.2 p.2).1⟩, mem_univ _, (hG _ hp.1.2 p.2).1⟩
  set σ : M → E → E → (p : (M × M) × ℝ) → TangentSpace (I₂.prod 𝓘(ℝ)) p [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    fun i ξ ζ => Manifold.pullback (I₂.prod 𝓘(ℝ)) I₂ Φ (pairComponent D (s i) t ξ ζ) with hσdef
  have hσ : ∀ i ξ ζ, Manifold.IsSmoothFormOn (I₂.prod 𝓘(ℝ)) ((U i ×ˢ W) ×ˢ univ) (σ i ξ ζ) ∧
      ∀ p ∈ (U i ×ˢ W) ×ˢ (univ : Set ℝ), Manifold.extDeriv (I₂.prod 𝓘(ℝ)) (σ i ξ ζ) p = 0 := by
    refine fun i ξ ζ => ⟨(hD.smooth _ _ _ _ (hs i) ht ξ ζ).pullback ((hO i).prod isOpen_univ)
      (fun p hp => (hΦ i p hp).1) (fun p hp => (hΦ i p hp).2), fun p hp => ?_⟩
    rw [(hD.smooth _ _ _ _ (hs i) ht ξ ζ).extDeriv_pullback ((hO i).prod isOpen_univ)
      (fun p hp => (hΦ i p hp).1) (fun p hp => (hΦ i p hp).2) hp,
      pullback_apply_congr (η' := 0) ((hd _ _ _ _ (hs i) ht ξ ζ _ (hΦ i p hp).2).trans rfl),
      Manifold.pullback_zero]
    rfl
  set μ : M → E → E → (z : M × M) → TangentSpace I₂ z [⋀^Fin k]→L[ℝ] ℝ := fun i ξ ζ =>
    Manifold.pullback I₂ (𝓡 3) Prod.fst (diagComponent ν (s i) ξ ζ) with hμdef
  have hμ : ∀ i ξ ζ, Manifold.IsSmoothFormOn I₂ (U i ×ˢ W) (μ i ξ ζ) := fun i ξ ζ =>
    (hν _ _ (hs i) ξ ζ).1.pullback (hO i) (fun z _ => contMDiffAt_fst) fun z hz => hz.1
  have hlinσ : ∀ i (c : ℝ) (ξ ξ' ζ : E),
      σ i (c • ξ + ξ') ζ = c • σ i ξ ζ + σ i ξ' ζ ∧
        σ i ζ (c • ξ + ξ') = c • σ i ζ ξ + σ i ζ ξ' := fun i c ξ ξ' ζ => by
    simp only [hσdef]
    rw [(pairComponent_linear _ _ c ξ ξ' ζ).1, (pairComponent_linear _ _ c ξ ξ' ζ).2]
    exact ⟨rfl, rfl⟩
  have hlinμ : ∀ i (c : ℝ) (ξ ξ' ζ : E) (z : M × M),
      μ i (c • ξ + ξ') ζ z = c • μ i ξ ζ z + μ i ξ' ζ z ∧
        μ i ζ (c • ξ + ξ') z = c • μ i ζ ξ z + μ i ζ ξ' z := fun i c ξ ξ' ζ z => by
    constructor <;> refine ContinuousAlternatingMap.ext fun v => ?_
    · show ν _ _ (c • ξ + ξ') ζ = c * ν _ _ ξ ζ + ν _ _ ξ' ζ
      simp
    · show ν _ _ ζ (c • ξ + ξ') = c * ν _ _ ζ ξ + ν _ _ ζ ξ'
      simp
  set g : M → E → E → (z : M × M) → TangentSpace I₂ z [⋀^Fin k]→L[ℝ] ℝ := fun i ξ ζ =>
    timeIntegral (σ i ξ ζ) 0 1 + μ i ξ ζ with hgdef
  obtain ⟨L, hL, hLc⟩ := exists_twisted_of_components (Θ := Θ)
    (isOpen_univ.prod ht.1 : IsOpen ((univ : Set M) ×ˢ W)) (fun i => U i ×ˢ W) hO
    (fun z hz => mem_iUnion.2 ⟨z.1, hxU z.1, hz.2⟩) hs (fun _ => ht) (fun _ => subset_rfl) g
    (fun i z _ hi c ξ ξ' ζ => by
      constructor
      · simp only [hgdef, (hlinσ i c ξ ξ' ζ).1, Pi.add_apply, (hlinμ i c ξ ξ' ζ z).1,
          timeIntegral_smul_add (hσ i ξ ζ).1 (hσ i ξ' ζ).1 c hi 0 1, smul_add]
        abel
      · simp only [hgdef, (hlinσ i c ξ ξ' ζ).2, Pi.add_apply, (hlinμ i c ξ ξ' ζ z).2,
          timeIntegral_smul_add (hσ i ζ ξ).1 (hσ i ζ ξ').1 c hi 0 1, smul_add]
        abel)
    (fun i j z _ hi hj a b ha hb ξ ζ => by
      obtain rfl : b = 1 := P.eq_one_of_smul_eq hb.symm
      simp only [hgdef, Pi.add_apply, hσdef, hμdef]
      refine congrArg₂ (· + ·) (timeIntegral_congr fun r _ => ?_) ?_
      · exact pullback_apply_congr (hD.equivariant.pairComponent_eq (t := t) (t' := t)
          (z := Φ (z, r)) ha (by rw [op_one, one_smul]) ξ ζ)
      refine pullback_apply_congr (ContinuousAlternatingMap.ext fun v => ?_)
      show ν (s j z.1) v ξ ζ = ν (s i z.1) v (adjointMap I a ξ) (adjointMap I 1 ζ)
      rw [adjointMap_one_apply, ha]
      exact hνe a _ v ξ ζ)
    (fun i ξ ζ => (((hσ i ξ ζ).1.timeIntegral (hO i) 0 1).add (hμ i ξ ζ)).mono inter_subset_left)
  refine ⟨L, hL, hL.equivariant.derivOn_of_local hD.equivariant fun z hz =>
    ⟨U z.1, W, s z.1, t, hs z.1, ht, hxU z.1, hz.2, fun ξ ζ => ?_⟩⟩
  have hzi : z ∈ U z.1 ×ˢ W := ⟨hxU z.1, hz.2⟩
  have hi : ∀ r : ℝ, MDifferentiableAt I₂ (I₂.prod 𝓘(ℝ)) (fun w : M × M => (w, r)) z :=
    fun r => mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hΦd : ∀ r : ℝ, MDifferentiableAt (I₂.prod 𝓘(ℝ)) I₂ Φ (z, r) := fun r =>
    (hΦ z.1 (z, r) ⟨hzi, mem_univ r⟩).1.mdifferentiableAt (by simp)
  have e1 : Manifold.pullback I₂ (I₂.prod 𝓘(ℝ)) (fun w : M × M => (w, (1 : ℝ))) (σ z.1 ξ ζ) z =
      pairComponent D (s z.1) t ξ ζ z := by
    simp only [hσdef]
    exact (pullback_pullback_at (g := fun w : M × M => (w, (1 : ℝ))) (x := z) (hΦd 1) (hi 1)
      _).trans ((pullback_eq_of_eventuallyEq _ (f := fun w : M × M => Φ (w, (1 : ℝ)))
        (g := fun w => w) (eventually_of_mem ((hO z.1).mem_nhds hzi) fun w hw =>
          Prod.ext rfl (hG1 _ hw.2))).trans (pullback_id_at _ _))
  have e0 : Manifold.pullback I₂ (I₂.prod 𝓘(ℝ)) (fun w : M × M => (w, (0 : ℝ))) (σ z.1 ξ ζ) z =
      Manifold.pullback I₂ (𝓡 3) Prod.fst (Manifold.pullback (𝓡 3) I₂ (fun u => (u, y₀))
        (pairComponent D (s z.1) t ξ ζ)) z := by
    simp only [hσdef]
    exact ((pullback_pullback_at (g := fun w : M × M => (w, (0 : ℝ))) (x := z) (hΦd 0) (hi 0)
      _).trans (pullback_eq_of_eventuallyEq _ (f := fun w : M × M => Φ (w, (0 : ℝ)))
        (g := fun w : M × M => (w.1, y₀)) (eventually_of_mem ((hO z.1).mem_nhds hzi) fun w hw =>
          Prod.ext rfl (hG0 _ hw.2)))).trans
      (pullback_pullback_at (I := I₂) (J := 𝓡 3) (J' := I₂) (g := Prod.fst) (x := z)
        (h := fun u : M => (u, y₀)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
        mdifferentiableAt_fst _).symm
  have e2 : Manifold.extDeriv I₂ (μ z.1 ξ ζ) z =
      Manifold.pullback I₂ (𝓡 3) Prod.fst (Manifold.pullback (𝓡 3) I₂ (fun u => (u, y₀))
        (pairComponent D (s z.1) t ξ ζ)) z := by
    refine ((hν _ _ (hs z.1) ξ ζ).1.extDeriv_pullback (hO z.1) (fun w _ => contMDiffAt_fst)
      (fun w hw => hw.1) hzi).trans
        (pullback_apply_congr (ContinuousAlternatingMap.ext fun v => ?_))
    exact ((hν _ _ (hs z.1) ξ ζ).2 z.1 (hxU z.1) v).trans
      (pullback_mk_right_apply (pairComponent D (s z.1) t ξ ζ) z.1 y₀ v).symm
  rw [extDeriv_congr_of_eqOn (hO z.1) (fun w hw => hLc z.1 w ⟨mem_univ _, hw.2⟩ hw ξ ζ) hzi]
  simp only [hgdef]
  rw [((hσ z.1 ξ ζ).1.timeIntegral (hO z.1) 0 1).extDeriv_add (hμ z.1 ξ ζ) hzi,
    extDeriv_timeIntegral (hO z.1) (hσ z.1 ξ ζ).1 (hσ z.1 ξ ζ).2 hzi, e1, e0, e2, sub_add_cancel]

/-- A point of an open set has a contractible neighbourhood in it with a parallel section. -/
theorem exists_contracts_section
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W) :
    ∃ (V : Set M) (t : M → P.E), IsParallelSection Θ V t ∧ x ∈ V ∧ V ⊆ W ∧
      Manifold.ContractsToPoints (𝓡 3) V := by
  obtain ⟨U, s, hs, hxU⟩ := hsec x
  set φ := extChartAt (𝓡 3) x
  obtain ⟨r, hr, hball⟩ : ∃ r > 0,
      Metric.ball (φ x) r ⊆ φ.target ∩ φ.symm ⁻¹' (U ∩ W) := by
    refine Metric.isOpen_iff.1 ((continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) (hs.1.inter hW)) _ ⟨mem_extChartAt_target x, ?_⟩
    show φ.symm (φ x) ∈ U ∩ W
    rw [extChartAt_to_inv]
    exact ⟨hxU, hx⟩
  set V := φ.source ∩ φ ⁻¹' Metric.ball (φ x) r
  have hVsub : V ⊆ U ∩ W := fun y hy => by
    have h := (hball hy.2).2
    rwa [mem_preimage, φ.left_inv hy.1] at h
  refine ⟨V, s, hs.mono ((continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball) fun y hy => (hVsub hy).1,
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, fun y hy => (hVsub hy).2,
    contractsToPoints_of_convex inter_subset_left ?_⟩
  rw [show φ '' V = Metric.ball (φ x) r from Subset.antisymm
    (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) fun u hu => ⟨φ.symm u,
      ⟨φ.map_target (hball hu).1, by rwa [mem_preimage, φ.right_inv (hball hu).1]⟩,
      φ.right_inv (hball hu).1⟩]
  exact convex_ball _ _

/-- **Closed forms of degree one are exact** over every open set of second points. -/
theorem exists_primitive_of_degree_one [FiniteDimensional ℝ E]
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {W : Set M} (hW : IsOpen W)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ (univ ×ˢ W) D) (hd : IsTwistedDerivOn Θ (univ ×ˢ W) D 0) :
    ∃ f : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 0]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ (univ ×ˢ W) f ∧ IsTwistedDerivOn Θ (univ ×ˢ W) f D := by
  choose V t ht hxV hVW hVc using fun i : W => exists_contracts_section hsec hW i.2
  have hsub : ∀ i, (univ : Set M) ×ˢ V i ⊆ univ ×ˢ W := fun i => prod_mono_right (hVW i)
  choose F hF hFd using fun i => exists_primitive_of_contracts hsec hΘ hB (ht i) (hVc i)
    (hD.mono (hsub i)) (hd.mono (hsub i))
  obtain ⟨f, hf, hfd⟩ := exists_twisted_glue (fun i => (ht i).1) hF hFd fun i j p q hi hj => by
    have h1 : (univ : Set M) ×ˢ (V i ∩ V j) ⊆ univ ×ˢ V i := prod_mono_right inter_subset_left
    have h2 : (univ : Set M) ×ˢ (V i ∩ V j) ⊆ univ ×ˢ V j := prod_mono_right inter_subset_right
    have hdd := ((hFd i).mono h1).sub ((hF i).mono h1) ((hF j).mono h2) ((hFd j).mono h2)
    rw [sub_self] at hdd
    exact sub_eq_zero.1 (eq_zero_of_closed hsec hΘ hB (((hF i).mono h1).sub ((hF j).mono h2))
      hdd p ⟨hi, hj⟩)
  have hun : ⋃ i, V i = W := Subset.antisymm (iUnion_subset hVW) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  rw [hun] at hf hfd
  exact ⟨f, hf, hfd⟩

/-- **Closed twisted two-forms on the square are exact** for an acyclic connection. -/
theorem exists_twisted_primitive [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hD : IsTwistedOn Θ univ D) (hd : IsTwistedDerivOn Θ univ D 0) :
    ∃ L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ univ L ∧ IsTwistedDerivOn Θ univ L D := by
  classical
  choose V t ht hxV _ hVc using fun x : M => exists_contracts_section hsec isOpen_univ (mem_univ x)
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subcover V (fun x => (ht x).1)
    fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  set W : u → Set M := fun i => V i with hWdef
  have hWo : ∀ i, IsOpen (W i) := fun i => (ht i).1
  have hcov : ∀ x, ∃ i, x ∈ W i := fun x => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hu (mem_univ x))
    exact ⟨⟨i, hi⟩, hxi⟩
  choose L hL hLd using fun i : u => exists_primitive_of_contracts hsec hΘ hB (ht i) (hVc i)
    (hD.mono (subset_univ _)) (hd.mono (subset_univ _))
  have m1 : ∀ i j, (univ : Set M) ×ˢ (W i ∩ W j) ⊆ univ ×ˢ W i := fun i j =>
    prod_mono_right inter_subset_left
  have m2 : ∀ i j, (univ : Set M) ×ˢ (W i ∩ W j) ⊆ univ ×ˢ W j := fun i j =>
    prod_mono_right inter_subset_right
  -- primitives of the differences
  have hdiff : ∀ k i, IsTwistedOn Θ (univ ×ˢ (W k ∩ W i)) (L i - L k) ∧
      IsTwistedDerivOn Θ (univ ×ˢ (W k ∩ W i)) (L i - L k) 0 := fun k i => by
    refine ⟨((hL i).mono (m2 k i)).sub ((hL k).mono (m1 k i)), ?_⟩
    have h := ((hLd i).mono (m2 k i)).sub ((hL i).mono (m2 k i)) ((hL k).mono (m1 k i))
      ((hLd k).mono (m1 k i))
    rwa [sub_self] at h
  choose f hf hfd using fun k i => exists_primitive_of_degree_one hsec hΘ hB
    ((hWo k).inter (hWo i)) (hdiff k i).1 (hdiff k i).2
  have htri : ∀ k i j p q, P.proj q ∈ W k → P.proj q ∈ W i → P.proj q ∈ W j →
      f k j p q - f k i p q = f i j p q := by
    intro k i j p q hk hi hj
    have a : (univ : Set M) ×ˢ (W k ∩ W i ∩ W j) ⊆ univ ×ˢ (W k ∩ W j) :=
      prod_mono_right fun y hy => ⟨hy.1.1, hy.2⟩
    have b : (univ : Set M) ×ˢ (W k ∩ W i ∩ W j) ⊆ univ ×ˢ (W k ∩ W i) :=
      prod_mono_right fun y hy => hy.1
    have c : (univ : Set M) ×ˢ (W k ∩ W i ∩ W j) ⊆ univ ×ˢ (W i ∩ W j) :=
      prod_mono_right fun y hy => ⟨hy.1.2, hy.2⟩
    have hs := ((hf k j).mono a).sub ((hf k i).mono b)
    have h := (((hfd k j).mono a).sub ((hf k j).mono a) ((hf k i).mono b)
      ((hfd k i).mono b)).sub hs ((hf i j).mono c) ((hfd i j).mono c)
    rw [show L j - L k - (L i - L k) - (L j - L i) = 0 by abel] at h
    exact sub_eq_zero.1 (eq_zero_of_closed hsec hΘ hB (hs.sub ((hf i j).mono c)) h p
      (show P.proj q ∈ W k ∩ W i ∩ W j from ⟨⟨hk, hi⟩, hj⟩))
  -- the correction
  obtain ⟨χ, hχ, hχs, hχ1, hχW⟩ := Manifold.exists_weights (𝓡 3) hWo hcov
  set g := fun i => ∑ k, scaledPair (fun z : M × M => χ k z.2) (f k i) with hgdef
  have hg : ∀ i, IsTwistedOn Θ (univ ×ˢ W i) (g i) := fun i =>
    isTwistedOn_sum _ fun k _ => IsTwistedOn.scaled (O := univ ×ˢ W k)
      ((hf k i).mono fun z hz => ⟨mem_univ _, hz.2.2, hz.1.2⟩) (isOpen_univ.prod (hWo i))
      ((hχ k).comp contMDiff_snd) fun z hz =>
        ⟨mem_univ _, hχs k (tsupport_comp_subset_preimage (χ k) continuous_snd hz)⟩
  have hgf : ∀ i j p q, P.proj q ∈ W i ∩ W j → g j p q - g i p q = f i j p q := by
    intro i j p q hq
    simp only [hgdef, Finset.sum_apply, ← Finset.sum_sub_distrib, scaledPair]
    refine Eq.trans ?_ (((Finset.sum_smul (f := fun k => χ k (P.proj q)) (s := Finset.univ)
      (x := f i j p q)).symm.trans (by rw [hχ1])).trans (one_smul ℝ (f i j p q)))
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : χ k (P.proj q) = 0
    · rw [hk]
      exact ((congrArg₂ (· - ·) (zero_smul ℝ (f k j p q)) (zero_smul ℝ (f k i p q))).trans
        (sub_self 0)).trans (zero_smul ℝ (f i j p q)).symm
    · rw [← htri k i j p q (hχW k _ hk) hq.1 hq.2, smul_sub]
  choose Dg hDg hDgd using fun i =>
    exists_twistedDeriv hsec (isOpen_univ.prod (hWo i)) (hg i)
  obtain ⟨Lg, hLg, hLgd⟩ := exists_twisted_glue hWo
    (F := fun i => L i - Dg i) (fun i => (hL i).sub (hDg i)) (D := D)
    (fun i => by
      have h := (hLd i).sub (hL i) (hDg i)
        ((hDgd i).deriv_zero (isOpen_univ.prod (hWo i)) (hg i))
      rwa [sub_zero] at h)
    fun i j p q hi hj => by
      have hO : IsOpen ((univ : Set M) ×ˢ (W i ∩ W j)) :=
        isOpen_univ.prod ((hWo i).inter (hWo j))
      have h := (((hDgd j).mono (m2 i j)).sub ((hg j).mono (m2 i j)) ((hg i).mono (m1 i j))
        ((hDgd i).mono (m1 i j))).congr_values hO fun p q h => (hgf i j p q h.2).symm
      have e := h.eq_values hsec (hfd i j)
        (show (P.proj p, P.proj q) ∈ univ ×ˢ (W i ∩ W j) from ⟨mem_univ _, hi, hj⟩)
      simp only [Pi.sub_apply] at e ⊢
      linear_combination (norm := abel) e
  have hun : ⋃ i, W i = univ := eq_univ_of_forall fun x => mem_iUnion.2 (hcov x)
  rw [hun, univ_prod_univ] at hLg hLgd
  exact ⟨Lg, hLg, hLgd⟩

end Gauge.AxelrodSinger

end
