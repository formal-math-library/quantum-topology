/-
Framings of linear maps which are realised by operators between Banach spaces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingExistence
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Framings by given vectors and forms

Let a Fredholm operator between Banach spaces realise a linear map on a space of good sections.  The
kernel and the cokernel of the map then lie in those of the operator, and have finite dimension.  So
vectors which are dense span the cokernel, and forms which separate the good sections give
coordinates on the kernel: finitely many of them frame the map.

## Main definitions

* `FloerAnalysis.Orientation.Realisation.Realises.toLinearMap`: the map of good sections.

## Main results

* `FloerAnalysis.Orientation.Realisation.Realises.exists_isFraming_of_dense`: framings by given
  vectors and forms.
* `FloerAnalysis.Orientation.Realisation.isFraming_of_ker_eq_span`: framings by one form.
-/

open Set SingularInstanton Module FarTopology.InstantonClosed.Cylinder
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
  {D : U → T} {L : W →L[ℝ] E}

/-- The map of good sections. -/
def Realises.toLinearMap (hD : R.Realises D L) : U0 →ₗ[ℝ] T0 :=
  (hD.isLinearMap.mk' _).codRestrict T0 hD.mapsTo

/-- The operator realises the map of good sections. -/
theorem Realises.tgt_toLinearMap (hD : R.Realises D L) (u : U0) :
    R.tgt (hD.toLinearMap u) = L (R.emb u) := (hD.comm u).symm

/-- The cokernel of the map of good sections lies in that of the operator. -/
theorem Realises.tgt_mem_range_iff (hD : R.Realises D L) {f : T0} :
    R.tgt f ∈ L.range ↔ f ∈ LinearMap.range hD.toLinearMap := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := hD.regular w f hw
    exact ⟨u, R.tgt_injective ((hD.tgt_toLinearMap u).trans hw)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨R.emb u, (hD.tgt_toLinearMap u).symm⟩

variable (R) in
include R in
/-- The admitted forms are linear on good sections. -/
theorem isLinearMap_form {q : U → ℝ} (hq : q ∈ Q0) : IsLinearMap ℝ fun u : U0 => q u := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_form q hq
  simp only [hℓ]
  exact (ℓ.toLinearMap ∘ₗ R.emb).isLinear

/-- The kernel of the map of good sections has finite dimension. -/
theorem Realises.finiteDimensional_ker (hD : R.Realises D L) (hL : IsFredholm L) :
    FiniteDimensional ℝ (LinearMap.ker hD.toLinearMap) := by
  have := hL.finite_ker
  refine FiniteDimensional.of_injective (V₂ := L.ker) ((R.emb ∘ₗ
    (LinearMap.ker hD.toLinearMap).subtype).codRestrict _ fun u => ?_) fun u v h =>
      Subtype.ext (R.emb_injective (congrArg Subtype.val h))
  refine LinearMap.mem_ker.2 ((hD.tgt_toLinearMap u).symm.trans ?_)
  rw [LinearMap.mem_ker.1 u.2, map_zero]

/-- Vectors which are dense span the cokernel of the map of good sections. -/
theorem Realises.span_image_mkQ (hD : R.Realises D L) (hL : IsFredholm L) {Ψ : Set T0}
    (hΨ : Dense (R.tgt '' Ψ)) :
    FiniteDimensional ℝ (T0 ⧸ LinearMap.range hD.toLinearMap) ∧
      Submodule.span ℝ ((LinearMap.range hD.toLinearMap).mkQ '' Ψ) = ⊤ := by
  have hfin : FiniteDimensional ℝ (E ⧸ L.range) := hL.finite_coker
  have : IsClosed (L.range : Set E) := hL.isClosed_range
  let m := (LinearMap.range hD.toLinearMap).mapQ L.range R.tgt fun f hf =>
    hD.tgt_mem_range_iff.2 hf
  have hm : Function.Injective m := (injective_iff_map_eq_zero m).2 fun x hx => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (hD.tgt_mem_range_iff.1 hx)
  have h1 : Submodule.map m (Submodule.span ℝ ((LinearMap.range hD.toLinearMap).mkQ '' Ψ)) = ⊤ := by
    have hd : Dense (m '' ((LinearMap.range hD.toLinearMap).mkQ '' Ψ)) := by
      have h2 := (Submodule.Quotient.mk_surjective L.range).denseRange.dense_image
        (continuous_quot_mk : Continuous L.range.mkQ) hΨ
      rw [image_image] at h2 ⊢
      exact h2
    rw [Submodule.map_span, eq_top_iff]
    intro z _
    exact ((Submodule.span ℝ _).closed_of_finiteDimensional.closure_subset_iff.2
      Submodule.subset_span) (hd z)
  refine ⟨FiniteDimensional.of_injective m hm, Submodule.map_injective_of_injective hm ?_⟩
  exact h1.trans (top_le_iff.1 (h1 ▸ Submodule.map_mono le_top)).symm

/-- **Framings by given vectors and forms**: the vectors of a dense set and linear forms which
separate the unknowns are enough.  If the operator is onto, no vectors are needed. -/
theorem Realises.exists_isFraming_of_dense (hD : R.Realises D L) (hL : IsFredholm L) {Ψ : Set T}
    (hΨ : Dense {w | ∃ f : T0, (f : T) ∈ Ψ ∧ R.tgt f = w}) {Q₁ : Set (U → ℝ)}
    (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U0 => q u) (hs : ∀ u : U0, (∀ q ∈ Q₁, q u = 0) → u = 0) :
    ∃ b : Border U T, b.IsFraming D U0 T0 Q₁ ∧ (∀ j, b.ψ j ∈ Ψ) ∧
      (Function.Surjective L → b.m = 0) := by
  have := hD.finiteDimensional_ker hL
  obtain ⟨n, φ, hφS, hφ⟩ := exists_bijective_pi
    {φ : Dual ℝ (LinearMap.ker hD.toLinearMap) | ∃ q ∈ Q₁, ∀ k, φ k = q ((k : U0) : U)} fun k hk =>
      Subtype.ext (hs k fun q hq => hk ((hQ₁ q hq).mk' _ ∘ₗ
        (LinearMap.ker hD.toLinearMap).subtype) ⟨q, hq, fun _ => rfl⟩)
  choose q hq hφq using hφS
  obtain ⟨hfin, hspan⟩ := hD.span_image_mkQ hL (Ψ := {f | (f : T) ∈ Ψ}) hΨ
  let β := Basis.ofSpan hspan.ge
  have : Fintype _ := FiniteDimensional.fintypeBasisIndex β
  let γ := β.reindex (Fintype.equivFin _)
  have hγ : ∀ j, ∃ f : T0, (f : T) ∈ Ψ ∧ (LinearMap.range hD.toLinearMap).mkQ f = γ j := fun j => by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hspan.ge ⟨_, rfl⟩
  choose ψ hψ hψγ using hγ
  refine ⟨⟨_, n, fun j => (ψ j : T), fun u i => q i u, 0⟩, isFraming_of_bijective
    (D0 := hD.toLinearMap) (fun _ => rfl) hQ₁ ψ q hq ?_ ?_, hψ, fun h => ?_⟩
  · convert γ.equivFun.symm.bijective using 1
    funext p
    simp [hψγ, Basis.equivFun_symm_apply]
  · convert hφ using 1
    funext k i
    exact (hφq i k).symm
  · have : Subsingleton (T0 ⧸ LinearMap.range hD.toLinearMap) :=
      Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun f _ => hD.tgt_mem_range_iff.1 (h _))
    exact (finrank_eq_card_basis β).symm.trans finrank_zero_of_subsingleton

/-- Vectors of a dense set and admitted forms which separate the unknowns are enough. -/
theorem exists_isFraming_of_dense (hD : R.Realises D L) (hL : IsFredholm L) {Ψ : Set T}
    (hΨ : Dense {w | ∃ f : T0, (f : T) ∈ Ψ ∧ R.tgt f = w}) {Q₁ : Set (U → ℝ)} (hQ₁ : Q₁ ⊆ Q0)
    (hs : ∀ u : U0, (∀ q ∈ Q₁, q u = 0) → u = 0) :
    ∃ b : Border U T, b.IsFraming D U0 T0 Q0 ∧ (∀ j, b.ψ j ∈ Ψ) ∧ ∀ i, (fun u => b.Q u i) ∈ Q₁ := by
  obtain ⟨b, hb, hψ, -⟩ := hD.exists_isFraming_of_dense hL hΨ
    (fun q hq => isLinearMap_form R (hQ₁ hq)) hs
  exact ⟨b, ⟨hb.1, fun i => hQ₁ (hb.2.1 i), hb.2.2⟩, hψ, hb.2.1⟩

/-- **Framings by one form**: if the operator is onto and its kernel is spanned by `u`, a form that
is positive on `u` is a framing. -/
theorem isFraming_of_ker_eq_span (hD : R.Realises D L) (hL : Function.Surjective L) {u : U0}
    (hu : L.ker = ℝ ∙ R.emb u) {q : U → ℝ} (hq : q ∈ Q0) (hqu : 0 < q u) :
    Border.IsFraming (⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ : Border U T) D U0 T0 Q0 := by
  have hlin := isLinearMap_form R hq
  have h1 : Subsingleton (T0 ⧸ LinearMap.range hD.toLinearMap) :=
    Submodule.Quotient.subsingleton_iff.2 <| eq_top_iff.2 fun f _ =>
      hD.tgt_mem_range_iff.1 (hL _)
  have h2 : ∀ k : LinearMap.ker hD.toLinearMap, ∃ c : ℝ, c • u = (k : U0) := fun k => by
    have h3 : R.emb k ∈ L.ker := LinearMap.mem_ker.2
      ((hD.tgt_toLinearMap k).symm.trans (by rw [LinearMap.mem_ker.1 k.2, map_zero]))
    rw [hu, Submodule.mem_span_singleton] at h3
    obtain ⟨c, hc⟩ := h3
    exact ⟨c, R.emb_injective ((map_smul _ _ _).trans hc)⟩
  have hu' : u ∈ LinearMap.ker hD.toLinearMap := LinearMap.mem_ker.2 <| R.tgt_injective <| by
    have h3 : R.emb u ∈ L.ker := hu ▸ Submodule.mem_span_singleton_self _
    rw [hD.tgt_toLinearMap, map_zero]
    exact h3
  have h4 : ∀ c : ℝ, q (c • u : U0) = c * q u := fun c => hlin.map_smul c u
  rw [show (Fin.elim0 : Fin 0 → T) = fun j => ((j.elim0 : T0) : T) from funext fun j => j.elim0]
  refine isFraming_of_bijective (D0 := hD.toLinearMap) (fun _ => rfl)
    (fun q hq => isLinearMap_form R hq) (fun j : Fin 0 => j.elim0) (fun _ : Fin 1 => q)
    (fun _ => hq) ?_ ?_
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · refine ⟨fun k k' h => Subtype.ext ?_, fun y => ⟨⟨(y 0 / q u) • u, Submodule.smul_mem _ _ hu'⟩,
      funext fun i => ?_⟩⟩
    · obtain ⟨c, hc⟩ := h2 k
      obtain ⟨c', hc'⟩ := h2 k'
      have h5 := congrFun h 0
      simp only [← hc, ← hc', h4] at h5
      rw [← hc, ← hc', mul_right_cancel₀ hqu.ne' h5]
    · rw [Subsingleton.elim i 0]
      exact (h4 _).trans (div_mul_cancel₀ _ hqu.ne')

end FloerAnalysis.Orientation.Realisation
