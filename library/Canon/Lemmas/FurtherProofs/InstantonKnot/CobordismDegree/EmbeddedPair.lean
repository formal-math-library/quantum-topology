/-
The intersection form on forms with compact support in an embedded compact part.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Correction
import Canon.Lemmas.Manifold.DifferentialForm.InteriorExtension
import Canon.Lemmas.Manifold.Integral.TransferSupport
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.IntersectionPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.DetectForms

/-!
# The intersection form and a compact part

Let a compact manifold `W` with boundary be embedded in a manifold `M` such that `M` can be pushed
into the interior of `W`, and the boundary of `W` can be pushed off each compact set.  Then the
intersection form of `M` is that of `W`.

## Main definition

* `FurtherProofs.InstantonKnot.extendedForms J I f P`: forms extended by zero.

## Main result

* `FurtherProofs.InstantonKnot.exists_isIntersectionPair_of_push`
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J ∞ W]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : W → M} {q : ℕ}

variable (J I f) in
/-- The forms on `M` which vanish off the range of `f` and whose pull-backs to `W` belong to `P`. -/
def extendedForms (P : Submodule ℝ ((x : W) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ)) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | pullback J I f η ∈ P ∧ ∀ x ∉ range f, η x = 0}
  add_mem' {η θ} h h' := ⟨by rw [pullback_add]; exact P.add_mem h.1 h'.1, fun x hx => by
    rw [Pi.add_apply, h.2 x hx, h'.2 x hx, add_zero]⟩
  zero_mem' := ⟨by rw [pullback_zero]; exact P.zero_mem, fun _ _ => rfl⟩
  smul_mem' c η h := ⟨by rw [pullback_smul]; exact P.smul_mem c h.1, fun x hx => by
    rw [Pi.smul_apply, h.2 x hx, smul_zero]⟩

omit [IsManifold J ∞ W] [IsManifold I ∞ M] in
/-- Larger spaces have larger extensions. -/
theorem extendedForms_mono {P Q : Submodule ℝ ((x : W) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ)}
    (h : P ≤ Q) : extendedForms J I f P ≤ extendedForms J I f Q := fun _ hη => ⟨h hη.1, hη.2⟩

variable [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] [CompactSpace W] [T2Space M]
  (hf : ContMDiff J I ∞ f) (hinj : Injective f) (hd : ∀ x, Bijective (mfderiv J I f x))
  {P : Submodule ℝ ((x : W) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ)}
  (hP : ∀ ζ ∈ P, IsSmoothForm J ζ ∧ Manifold.extDeriv J ζ = 0 ∧ ∀ᶠ x in 𝓝ˢ (J.boundary W), ζ x = 0)

include hP in
omit [FiniteDimensional ℝ E'] in
/-- A form which vanishes near the boundary has compact support in the interior. -/
private theorem exists_isCompact_of_mem {ζ : (x : W) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ}
    (hζ : ζ ∈ P) : ∃ K, IsCompact K ∧ K ⊆ J.interior W ∧ ∀ x ∉ K, ζ x = 0 := by
  obtain ⟨U, hU, hUb, h0⟩ := mem_nhdsSet_iff_exists.1 (hP ζ hζ).2.2
  refine ⟨Uᶜ, hU.isClosed_compl.isCompact, fun x hx => ?_, fun x hx => h0 (not_not.1 hx)⟩
  rw [← J.compl_boundary]
  exact fun h => hx (hUb h)

include hf hinj hd hP

/-- **Each form which vanishes near the boundary has an extension**, and it is smooth. -/
theorem exists_mem_extendedForms {ζ : (x : W) → TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ} (hζ : ζ ∈ P) :
    ∃ η ∈ extendedForms J I f P, IsSmoothForm I η ∧ pullback J I f η = ζ := by
  obtain ⟨K, hK, hKi, h0⟩ := exists_isCompact_of_mem hP hζ
  obtain ⟨η, hη, hη0, h⟩ :=
    exists_isSmoothForm_pullback_eq_of_isCompact hf hinj hd hK hKi (hP ζ hζ).1 h0
  exact ⟨η, ⟨h ▸ hζ, fun x hx => hη0 x fun h => hx (image_subset_range f K h)⟩, hη, h⟩

/-- Extended forms are smooth. -/
theorem isSmoothForm_of_mem_extendedForms {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ extendedForms J I f P) : IsSmoothForm I η := by
  obtain ⟨η', h, hs, he⟩ := exists_mem_extendedForms hf hinj hd hP hη.1
  rwa [eq_of_pullback_eq_of_eq_zero (fun x => (hd x).2) hη.2 h.2 he.symm]

/-- Extended closed forms are closed. -/
theorem extDeriv_eq_zero_of_mem_extendedForms {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ extendedForms J I f P) : Manifold.extDeriv I η = 0 := by
  refine eq_of_pullback_eq_of_eq_zero (fun x => (hd x).2) (fun y hy => ?_) (fun _ _ => rfl) ?_
  · have h1 : ∀ᶠ z in 𝓝 y, η z = (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) z := by
      filter_upwards [(isCompact_range hf.continuous).isClosed.isOpen_compl.mem_nhds hy] with z hz
        using hη.2 z hz
    rw [extDeriv_congr_of_eventuallyEq h1]
    exact congrFun (LinearMap.map_zero (extDerivLinear I M q)) y
  · rw [← extDeriv_pullback (isSmoothForm_of_mem_extendedForms hf hinj hd hP hη) hf,
      (hP _ hη.1).2.1, pullback_zero]

/-- The forms and their extensions make up isomorphic spaces. -/
def extendedFormsEquiv : extendedForms J I f P ≃ₗ[ℝ] P :=
  .ofBijective
    { toFun η := ⟨pullback J I f η.1, η.2.1⟩
      map_add' η θ := Subtype.ext (pullback_add f η.1 θ.1)
      map_smul' c η := Subtype.ext (pullback_smul f c η.1) }
    ⟨fun η θ h => Subtype.ext (eq_of_pullback_eq_of_eq_zero (fun x => (hd x).2) η.2.2 θ.2.2
      (congrArg Subtype.val h)), fun ζ => by
        obtain ⟨η, hη, -, h⟩ := exists_mem_extendedForms hf hinj hd hP ζ.2
        exact ⟨⟨η, hη⟩, Subtype.ext h⟩⟩

omit [CompactSpace W] [T2Space M] hf hinj hd hP in
/-- A manifold which can be pushed into the interior of an embedded manifold with boundary has its
closed forms detected there. -/
theorem detectsForms_of_push [I.Boundaryless] (hf : ContMDiff J I ∞ f) (hinj : Injective f)
    (hd : ∀ x, Bijective (mfderiv J I f x)) {h : M × ℝ → M}
    (hh : ContMDiff (I.prod 𝓘(ℝ)) I ∞ h) (h1 : ∀ x, h (x, 1) = x)
    (h0 : ∀ x, h (x, 0) ∈ f '' J.interior W) : DetectsForms J I f q := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · intro θ _ _ _
    rw [show θ = 0 from funext fun x => isEmptyElim x]
    exact zero_mem _
  have : Nonempty W := let ⟨w, _⟩ := h0 x₀; ⟨w⟩
  have hfr (x : M) : f (invFun f (h (x, 0))) = h (x, 0) :=
    invFun_eq (image_subset_range _ _ (h0 x))
  refine detectsForms_of_homotopy (r := fun x => invFun f (h (x, 0))) (fun x => ?_) hf hh h1
    fun x => (hfr x).symm
  obtain ⟨w, hw, hwx⟩ := h0 x
  exact (hwx ▸ (contMDiffAt_invFun_of_bijective hf hinj hd hw).1).comp x
    ((hh.comp (contMDiff_id.prodMk contMDiff_const)) x)

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace E] [BorelSpace E] [T2Space W]
  [SigmaCompactSpace M] {oW : Manifold.Orientation J W} {o : Manifold.Orientation I M}

/-- The square of an extended form has the same integral. -/
theorem integral_wedgeForms_extended (ho : oW.Preserves o f)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ extendedForms J I f P) :
    integral I o (wedgeForms η η) =
      integral J oW (wedgeForms (pullback J I f η) (pullback J I f η)) := by
  obtain ⟨K, hK, hKi, h0⟩ := exists_isCompact_of_mem hP hη.1
  have hs := isSmoothForm_of_mem_extendedForms hf hinj hd hP hη
  refine (integral_eq_integral_of_injOn_of_isCompact oW o (J.isOpen_interior (n := ∞) (by simp)) hK
    hKi (fun _ h => h) hf.contMDiffOn hinj.injOn (fun x _ => ho x)
    (WedgeAlgebra.isSmoothForm_wedgeForms hs hs)
    (fun x _ => (congrFun (WedgeAlgebra.pullback_wedgeForms f η η) x).symm)
    (fun x hx => BoundaryKernel.wedgeForms_eq_zero_left (α := pullback J I f η)
      (β := pullback J I f η) (h0 x hx))
    fun y hy => BoundaryKernel.wedgeForms_eq_zero_left (α := η) (β := η) ?_).symm
  by_cases hy' : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy'
    have h1 := h0 x fun hx => hy (mem_image_of_mem f hx)
    ext v
    choose w hw using fun i => (hd x).2 (v i)
    rw [show v = fun i => mfderiv J I f x (w i) from funext fun i => (hw i).symm]
    exact congrArg (fun L => L w) h1
  · exact hη.2 y hy'

omit hf hinj hd hP P in
/-- **The intersection form of a manifold** is that of an embedded compact manifold with boundary,
if the manifold can be pushed into its interior and its boundary can be pushed off each compact
set. -/
theorem exists_isIntersectionPair_of_push [I.Boundaryless] (hf : ContMDiff J I ∞ f)
    (hinj : Injective f) (ho : oW.Preserves o f)
    (hin : ∃ h : M × ℝ → M, ContMDiff (I.prod 𝓘(ℝ)) I ∞ h ∧ (∀ x, h (x, 1) = x) ∧
      ∀ x, h (x, 0) ∈ f '' J.interior W)
    (hout : ∀ K, IsCompact K → ∃ h : M × ℝ → M, ContMDiff (I.prod 𝓘(ℝ)) I ∞ h ∧
      (∀ x, h (x, 1) = x) ∧ ∀ᶠ y in 𝓝ˢ (J.boundary W), h (f y, 0) ∉ K)
    {P N : Submodule ℝ ((x : W) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)} [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ N] (hPN : ∀ ζ ∈ P ⊔ N, IsSmoothForm J ζ ∧ Manifold.extDeriv J ζ = 0 ∧
      ∀ᶠ x in 𝓝ˢ (J.boundary W), ζ x = 0)
    (hP : ∀ ζ ∈ P, ζ ≠ 0 → 0 < integral J oW (wedgeForms ζ ζ))
    (hN : ∀ ζ ∈ N, ζ ≠ 0 → integral J oW (wedgeForms ζ ζ) < 0)
    (hspan : ∀ θ β, IsSmoothForm J θ → Manifold.extDeriv J θ = 0 → IsSmoothForm J β →
      (∀ᶠ x in 𝓝ˢ (J.boundary W), θ x = Manifold.extDeriv J β x) →
        ∃ a ∈ P, ∃ b ∈ N, ∃ γ, IsSmoothForm J γ ∧ θ = a + b + Manifold.extDeriv J γ) :
    ∃ P' N', IsIntersectionPair o P' N' ∧ finrank ℝ P' = finrank ℝ P ∧
      finrank ℝ N' = finrank ℝ N := by
  have hd (x : W) : Bijective (mfderiv J I f x) := by
    obtain ⟨A, hA, -⟩ := ho x
    rw [show ⇑(mfderiv J I f x) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  have hP' : ∀ ζ ∈ P, _ := fun ζ hζ => hPN ζ (le_sup_left (a := P) (b := N) hζ)
  have hN' : ∀ ζ ∈ N, _ := fun ζ hζ => hPN ζ (le_sup_right (a := P) (b := N) hζ)
  let eP := extendedFormsEquiv hf hinj hd hP'
  let eN := extendedFormsEquiv hf hinj hd hN'
  have hsup : extendedForms J I f P ⊔ extendedForms J I f N ≤ extendedForms J I f (P ⊔ N) :=
    sup_le (extendedForms_mono le_sup_left) (extendedForms_mono le_sup_right)
  have hne {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
      (hη : η ∈ extendedForms J I f (P ⊔ N)) (h0 : η ≠ 0) : pullback J I f η ≠ 0 := fun h =>
    h0 (eq_of_pullback_eq_of_eq_zero (fun x => (hd x).2) hη.2 (fun _ _ => rfl)
      (h.trans (pullback_zero f).symm))
  refine ⟨extendedForms J I f P, extendedForms J I f N,
    ⟨eP.symm.finiteDimensional, eN.symm.finiteDimensional,
    fun η hη => isSmoothForm_of_mem_extendedForms hf hinj hd hPN (hsup hη),
    fun η hη => extDeriv_eq_zero_of_mem_extendedForms hf hinj hd hPN (hsup hη),
    fun η hη => ⟨range f, isCompact_range hf.continuous, (hsup hη).2⟩, fun η hη h0 => ?_,
    fun η hη h0 => ?_, ?_⟩, eP.finrank_eq, eN.finrank_eq⟩
  · rw [integral_wedgeForms_extended hf hinj hd hP' ho hη]
    exact hP _ hη.1 (hne (hsup (le_sup_left (a := extendedForms J I f P) hη)) h0)
  · rw [integral_wedgeForms_extended hf hinj hd hN' ho hη]
    exact hN _ hη.1 (hne (hsup (le_sup_right (b := extendedForms J I f N) hη)) h0)
  rintro θ hθ hdθ ⟨K, hK, γ, hγ, hθγ⟩
  -- the form is exact near the boundary
  obtain ⟨h, hh, h1, hhK⟩ := hout K hK
  set φ : M → M := fun x => h (x, 0)
  have hφ : ContMDiff I I ∞ φ := hh.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨σ, hσ⟩ : pullback I I id θ - pullback I I φ θ ∈ exactForms I M 2 :=
    pullback_sub_mem_exactForms_of_homotopy hh h1 (fun _ => rfl) hθ hdθ
  rw [pullback_id] at hσ
  have hσγ : IsSmoothForm I (σ.1 + pullback I I φ γ) := σ.2.add (hγ.pullback hφ)
  obtain ⟨a, ha, b, hb, ζ, hζ, he⟩ := hspan (pullback J I f θ)
    (pullback J I f (σ.1 + pullback I I φ γ)) (hθ.pullback hf)
    (by rw [extDeriv_pullback hθ hf, hdθ, pullback_zero]) (hσγ.pullback hf) (by
      filter_upwards [hhK] with y hy
      rw [extDeriv_pullback hσγ hf, extDeriv_add σ.2 (hγ.pullback hφ), extDeriv_pullback hγ hφ]
      have h2 : θ (f y) = Manifold.extDeriv I σ.1 (f y) +
          pullback I I φ (Manifold.extDeriv I γ) (f y) := by
        have h3 := congrFun hσ (f y)
        have h4 : pullback I I φ (Manifold.extDeriv I γ) (f y) = pullback I I φ θ (f y) := by
          ext v
          rw [pullback_apply, pullback_apply, hθγ _ hy]
        rw [h4]
        exact sub_eq_iff_eq_add.1 h3.symm
      ext v
      exact congrArg (fun L => L fun i => mfderiv J I f y (v i)) h2)
  -- the difference from the extended forms is exact
  obtain ⟨α, hα, hαs, rfl⟩ := exists_mem_extendedForms hf hinj hd hP' ha
  obtain ⟨β, hβ, hβs, rfl⟩ := exists_mem_extendedForms hf hinj hd hN' hb
  refine ⟨α, hα, β, hβ, ?_⟩
  obtain ⟨h', hh', h1', h0'⟩ := hin
  let t : smoothForms I M 2 := ⟨θ, hθ⟩ - ⟨α, hαs⟩ - ⟨β, hβs⟩
  have ht : Manifold.extDeriv I t.1 = 0 := by
    have h2 : extDerivLinear I M 2 t = extDerivLinear I M 2 ⟨θ, hθ⟩ -
        extDerivLinear I M 2 ⟨α, hαs⟩ - extDerivLinear I M 2 ⟨β, hβs⟩ := by rw [map_sub, map_sub]
    refine (show Manifold.extDeriv I t.1 = _ from h2).trans ?_
    show Manifold.extDeriv I θ - Manifold.extDeriv I α - Manifold.extDeriv I β = 0
    rw [hdθ, extDeriv_eq_zero_of_mem_extendedForms hf hinj hd hP' hα,
      extDeriv_eq_zero_of_mem_extendedForms hf hinj hd hN' hβ, sub_zero, sub_zero]
  refine detectsForms_of_push hf hinj hd hh' h1' h0' t.2 ht ?_
  have h3 : pullback J I f t.1 = Manifold.extDeriv J ζ := by
    have h4 : θ = t.1 + α + β := by
      show θ = θ - α - β + α + β
      abel
    have h5 := he
    rw [h4, pullback_add, pullback_add] at h5
    have h6 : pullback J I f t.1 + (pullback J I f α + pullback J I f β) =
        Manifold.extDeriv J ζ + (pullback J I f α + pullback J I f β) := by
      rw [← add_assoc, h5]
      exact add_comm _ _
    exact add_right_cancel h6
  exact h3 ▸ ⟨⟨ζ, hζ⟩, rfl⟩

end FurtherProofs.InstantonKnot
