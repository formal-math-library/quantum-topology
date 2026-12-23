/-
The monopole Floer group of the product of a surface and the circle in the top degree.
-/
import Canon.Lemmas.MonopoleFloer.HomologySum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FloerData
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ProductDatum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Groups

/-!
# The product of a surface and the circle in the top degree

For one metric and one exact perturbation the spin-c structures of top degree on the product of a
surface and the circle have one class of critical points together.  So the sum of their groups is
`ℤ`.

## Main results

* `FurtherProofs.MonopoleKnot.Values.nonempty_equiv_int_of_product`
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open PropertyP (IsCircleMap)

/-- A direct sum with one group that is not trivial. -/
theorem nonempty_directSum_addEquiv {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] {i : ι}
    (h : ∀ j ≠ i, Subsingleton (A j)) : Nonempty ((⨁ j, A j) ≃+ A i) := by
  classical
  refine ⟨.ofBijective (DFinsupp.evalAddMonoidHom i) ⟨fun x y hxy => DFinsupp.ext fun j => ?_,
    fun a => ⟨DirectSum.of A i a, DirectSum.of_eq_same i a⟩⟩⟩
  by_cases hj : j = i
  · exact hj ▸ hxy
  · exact (h j hj).elim _ _

/-- The homology of data with one class of critical points is `ℤ`. -/
theorem Values.nonempty_homology_equiv_int (V : Values) {K : FramedSlice} {N : K.FloerData}
    {s : N.CriticalClass} (h : ∀ a, a = s) :
    Nonempty (Homology (boundary fun _ : Fin 1 => N) ≃ₗ[ℤ] ℤ) := by
  have h0 := (count_eq_zero_of_forall_eq h (V.boundary_comp_boundary _)).2
  let _ : Unique (Fin 1 → N.CriticalClass) := ⟨⟨fun _ => s⟩, fun z => funext fun i => h _⟩
  have h1 : (LinearMap.range (boundary fun _ : Fin 1 => N)).submoduleOf
      (LinearMap.ker (boundary fun _ : Fin 1 => N)) = ⊥ := by
    rw [h0, LinearMap.range_zero, Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ h1).trans ((LinearEquiv.ofTop _ (by
    rw [h0, LinearMap.ker_zero])).trans (Finsupp.uniqueLinearEquiv ℤ ℤ fun _ => s))⟩

/-- **The product of a surface and the circle in the top degree.** -/
theorem Values.nonempty_equiv_int_of_product (V : Values) (hU : CutLaw)
    {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {η : Y → ℂ} {f : S × ℝ → Y} (hη : IsCircleMap η)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hper : ∀ p t, f (p, t + 1) = f (p, t)) (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) {A : ModuleCat.{0} ℤ}
    (hA : IsHomologySum o {s | HasChernValue o s η (2 * g - 2)} A) :
    Nonempty (A ≃ₗ[ℤ] ℤ) := by
  have := hS.connectedSpace
  have : ConnectedSpace Y := Function.Surjective.connectedSpace
    (fun y => (hbij.surjOn (mem_univ y)).imp fun _ h => h.2) hf.contMDiff.continuous
  have hg0 : (2 * g - 2 : ℤ) ≠ 0 := by omega
  obtain ⟨B, hB, ⟨φ⟩⟩ := hA
  borelize Y
  obtain ⟨e, he, ξ, v, hv, ho, hξ, hvs, hvη, -, hne, hall⟩ :=
    exists_exactPerturbation_of_product hS (o := o) hη hf hper hbij hηf hg
  let K : FramedSlice := ⟨Y, e, he⟩
  have hdeg {u : (x : Y) → TangentSpace (𝓡 3) x}
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
      (h : HasChernValue o (Manifold.VectorFieldClass.mk u hu) η (2 * g - 2)) :
      SeibergWitten.IsTuraevClass.degree o he η u ≠ 0 := fun h0 => hg0 <| by
    have h1 := hasChernValue_eq_degree h he ho hu rfl hus
    rw [h0, mul_zero] at h1
    exact_mod_cast h1
  -- the data of each structure for this metric
  have hdata {u : (x : Y) → TangentSpace (𝓡 3) x}
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
      (h : HasChernValue o (Manifold.VectorFieldClass.mk u hu) η (2 * g - 2)) :
      ∃ N : K.FloerData, N.toSliceDatum.IsOver o (.mk u hu) (.refl (𝓡 3) Y ∞) ∧
        Nonempty (N.CriticalClass ≃ CriticalClass he u (exactPerturbation he ξ)) := by
    obtain ⟨N, rfl, hN⟩ := exists_floerData_of_exact (K := K) ho hus hu.2.1 hη.contMDiff
      hη.norm_eq_one (hdeg hu hus h) hξ fun p hp =>
        ⟨((hall u hu hus h).2 p hp).1, ((hall u hu hus h).2 p hp).2.1⟩
    exact ⟨N, N.toSliceDatum.isOver_refl ho hu, hN⟩
  have h1 (i : {s | HasChernValue o s η (2 * g - 2)}) (hi : i ≠ ⟨.mk v hv, hvη⟩) :
      Subsingleton (B i) := by
    obtain ⟨i, hik⟩ := i
    obtain ⟨e', he', N', -, -, ⟨hu, rfl⟩, -, -⟩ := exists_floerData hg0 hik (hB ⟨i, hik⟩)
    obtain ⟨N, hN, ⟨ψ⟩⟩ := hdata hu N'.contMDiff_field hik
    have : IsEmpty N.CriticalClass := ⟨fun a => (ψ a).exists_rep.elim fun p _ =>
      hi (Subtype.ext ((hall _ hu N'.contMDiff_field hik).2 p.1 p.2).2.2)⟩
    exact V.subsingleton_of_isOver hg0 hik (hB ⟨_, hik⟩) hN inferInstance
  obtain ⟨ψ₁⟩ := nonempty_directSum_addEquiv h1
  obtain ⟨N, hN, ⟨ψ⟩⟩ := hdata hv hvs hvη
  obtain ⟨ψ₂⟩ := V.nonempty_addEquiv hg0 hvη (hB ⟨_, hvη⟩) hN hU
  have := (hall v hv hvs hvη).1
  obtain ⟨ψ₃⟩ := V.nonempty_homology_equiv_int (s := ψ.symm hne.some) fun b =>
    ψ.injective (Subsingleton.elim _ _)
  exact ⟨(φ.toAddEquiv.symm.trans (ψ₁.trans (ψ₂.trans ψ₃.toAddEquiv))).toIntLinearEquiv⟩

end FurtherProofs.MonopoleKnot
