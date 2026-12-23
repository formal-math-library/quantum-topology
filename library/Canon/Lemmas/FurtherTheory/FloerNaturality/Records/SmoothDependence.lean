/-
Smooth dependence of fields of endomorphisms on a parameter is a local property.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth dependence

Fields of endomorphisms on manifolds `Y p`, read on one manifold through maps `F p`, depend smoothly
on the parameter when they do so near every point, and this can be tested after a local
diffeomorphism.

## Main results

* `FloerAnalysis.DependsSmoothly.of_forall`: the property is local.
* `FloerAnalysis.DependsSmoothly.comp`, `FloerAnalysis.DependsSmoothly.exists_of_comp`: composition
  with local diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FloerAnalysis

variable {P E Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ, E) ∞ Z]
  {E' Y : P → Type*} [∀ p, NormedAddCommGroup (E' p)] [∀ p, NormedSpace ℝ (E' p)]
  [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)]
  {F : ∀ p, Z → Y p}
  {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
  {T : Set P} {A : Set Z}

/-- Smooth dependence on smaller sets. -/
theorem DependsSmoothly.mono {T' : Set P} {A' : Set Z}
    (h : DependsSmoothly (E := E) (E' := E') F N T A) (hT : T' ⊆ T) (hA : A' ⊆ A) :
    DependsSmoothly (E := E) (E' := E') F N T' A' := by
  obtain ⟨K, hK, hKs⟩ := h
  exact ⟨K, fun p hp z hz => hK p (hT hp) z (hA hz), hKs.mono fun q hq => ⟨hT hq.1, hA hq.2⟩⟩

/-- **Smooth dependence is local**, where the maps are immersions. -/
theorem DependsSmoothly.of_forall
    (hinj : ∀ p ∈ T, ∀ z ∈ A, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z))
    (h : ∀ z₀ ∈ A, ∃ u ∈ 𝓝 z₀, DependsSmoothly (E := E) (E' := E') F N T (A ∩ u)) :
    DependsSmoothly (E := E) (E' := E') F N T A := by
  choose! u hu K hK hKs using h
  have key : ∀ z₀ ∈ A, ∀ p ∈ T, ∀ z ∈ A ∩ u z₀, ∀ v, K z p z v = K z₀ p z v :=
    fun z₀ hz₀ p hp z hz v => hinj p hp z hz.1 ((hK z hz.1 p hp z
      ⟨hz.1, mem_of_mem_nhds (hu z hz.1)⟩ v).trans (hK z₀ hz₀ p hp z hz v).symm)
  refine ⟨fun p z => K z p z, fun p hp z hz v => hK z hz p hp z ⟨hz, mem_of_mem_nhds (hu z hz)⟩ v,
    fun q hq => ?_⟩
  have hz₀ : q.2.1 ∈ A := hq.2
  have hπ : Continuous fun q : P × TangentBundle 𝓘(ℝ, E) Z => q.2.1 :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) : Z → Type _)).comp continuous_snd
  have hnhds : {q' : P × TangentBundle 𝓘(ℝ, E) Z | q'.2.1 ∈ u q.2.1} ∈ 𝓝 q :=
    hπ.continuousAt (hu _ hz₀)
  refine (contMDiffWithinAt_inter hnhds).1 ?_
  refine ((hKs q.2.1 hz₀ q ⟨hq.1, hz₀, mem_of_mem_nhds (hu _ hz₀)⟩).mono
    fun q' hq' => ⟨hq'.1.1, hq'.1.2, hq'.2⟩).congr_of_mem (fun q' hq' => ?_)
      ⟨hq, mem_of_mem_nhds hnhds⟩
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (key _ hz₀ q'.1 hq'.1.1 _ ⟨hq'.1.2, hq'.2⟩ _))

/-- Smooth dependence is that of the values near the points of the set. -/
theorem DependsSmoothly.congr {F' : ∀ p, Z → Y p}
    {N' : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y}
    (h : DependsSmoothly (E := E) (E' := E') F N T A)
    (hF : ∀ p ∈ T, ∀ z ∈ A, F' p =ᶠ[𝓝 z] F p)
    (hN : ∀ p ∈ T, ∀ z ∈ A, ∀ v : E' p, N' p (F p z) v = N p (F p z) v) :
    DependsSmoothly (E := E) (E' := E') F' N' T A := by
  obtain ⟨K, hK, hKs⟩ := h
  refine ⟨K, fun p hp z hz v => ?_, hKs⟩
  have key : ∀ y y' : Y p, y = y' → ∀ w : E' p, (show E' p from N' p y w) = N' p y' w := by
    rintro y _ rfl w
    rfl
  rw [(hF p hp z hz).mfderiv_eq]
  exact (hK p hp z hz v).trans ((hN p hp z hz _).symm.trans
    (key _ _ (hF p hp z hz).eq_of_nhds.symm _))

variable {E₁ Z₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace Z₁]
  [ChartedSpace E₁ Z₁] [IsManifold 𝓘(ℝ, E₁) ∞ Z₁]

omit [IsManifold 𝓘(ℝ, E) ∞ Z] [IsManifold 𝓘(ℝ, E₁) ∞ Z₁] in
/-- The derivative of a map that is a local diffeomorphism is inverted by that of its inverse. -/
theorem inverse_mfderiv_of_eqOn {m : Z₁ → Z} {Φ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E) Z₁ Z ∞}
    (hm : EqOn m Φ Φ.source) {z : Z₁} (hz : z ∈ Φ.source) :
    (show E₁ →L[ℝ] E from mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) m z).inverse =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) Φ.symm (m z) := by
  have hmz : m z ∈ Φ.target := hm hz ▸ Φ.map_source hz
  have hback : Φ.symm (m z) = z := (congrArg Φ.symm (hm hz)).trans (Φ.left_inv hz)
  have hev : m =ᶠ[𝓝 z] Φ := hm.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz)
  have hmd : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E) m z :=
    (Φ.mdifferentiableAt (by simp) hz).congr_of_eventuallyEq hev
  have hsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E₁) Φ.symm (m z) :=
    Φ.symm.mdifferentiableAt (by simp) hmz
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · have h1 := mfderiv_comp (m z) (g := m) (f := Φ.symm) (hback.symm ▸ hmd) hsd
    have h2 : m ∘ Φ.symm =ᶠ[𝓝 (m z)] id := by
      filter_upwards [Φ.open_target.mem_nhds hmz] with y hy
      exact (hm (Φ.map_target hy)).trans (Φ.right_inv hy)
    rw [h2.mfderiv_eq, mfderiv_id, hback] at h1
    exact h1.symm
  · have h1 := mfderiv_comp z (g := Φ.symm) (f := m) hsd hmd
    have h2 : Φ.symm ∘ m =ᶠ[𝓝 z] id := by
      filter_upwards [Φ.open_source.mem_nhds hz] with y hy
      exact (congrArg Φ.symm (hm hy)).trans (Φ.left_inv hy)
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm

/-- **Smooth dependence after a local diffeomorphism.** -/
theorem DependsSmoothly.comp {m : Z₁ → Z} {A₁ : Set Z₁}
    (h : DependsSmoothly (E := E) (E' := E') F N T A) (hA : MapsTo m A₁ A)
    (hm : ∀ z ∈ A₁, IsLocalDiffeomorphAt 𝓘(ℝ, E₁) 𝓘(ℝ, E) ∞ m z)
    (hF : ∀ p ∈ T, ∀ z ∈ A, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z) :
    DependsSmoothly (E := E₁) (E' := E') (fun p => F p ∘ m) N T A₁ := by
  obtain ⟨K, hK, hKs⟩ := h
  set D : ∀ z : Z₁, E₁ →L[ℝ] E := fun z => mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) m z with hD
  refine ⟨fun p z => (D z).inverse.comp ((show E →L[ℝ] E from K p (m z)).comp (D z)),
    fun p hp z hz v => ?_, fun q hq => ?_⟩
  · have hc : ∀ w : E₁, (show E' p from mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E' p) (F p ∘ m) z w) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) (m z) (D z w) := fun w => by
      rw [mfderiv_comp z (hF p hp _ (hA hz)) ((hm z hz).mdifferentiableAt (by simp))]
      rfl
    have hinv : (D z).IsInvertible :=
      ⟨(hm z hz).mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have h1 : D z ((D z).inverse (K p (m z) (D z v))) = K p (m z) (D z v) :=
      ((hinv.inverse_apply_eq (x := (D z).inverse (K p (m z) (D z v)))).1 rfl).symm
    refine (hc _).trans ((congrArg _ h1).trans ((hK p hp (m z) (hA hz) (D z v)).trans ?_))
    exact congrArg (N p (F p (m z))) (hc v).symm
  · obtain ⟨Φ, hz, hmΦ⟩ := hm q.2.1 hq.2
    have hms : ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E) ∞ m Φ.source := Φ.contMDiffOn.congr hmΦ
    have h1 := hms.contMDiffOn_tangentMapWithin (m := ∞) (by simp) Φ.open_source.uniqueMDiffOn
    have h2 := Φ.symm.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      Φ.open_target.uniqueMDiffOn
    have h3 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E₁).tangent) (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) ∞
        (fun q' : P × TangentBundle 𝓘(ℝ, E₁) Z₁ =>
          (q'.1, tangentMapWithin 𝓘(ℝ, E₁) 𝓘(ℝ, E) m Φ.source q'.2))
        (T ×ˢ {v | v.1 ∈ A₁ ∩ Φ.source}) :=
      contMDiffOn_fst.prodMk (h1.comp contMDiffOn_snd fun q' hq' => hq'.2.2)
    have h4 := hKs.comp h3 fun q' hq' => ⟨hq'.1, hA hq'.2.1⟩
    have hmem : ∀ z ∈ Φ.source, m z ∈ Φ.target := fun z hz => hmΦ hz ▸ Φ.map_source hz
    have h5 := h2.comp h4 fun q' hq' => hmem _ hq'.2.2
    have hπ : Continuous fun q : P × TangentBundle 𝓘(ℝ, E₁) Z₁ => q.2.1 :=
      (FiberBundle.continuous_proj E₁ (TangentSpace 𝓘(ℝ, E₁) : Z₁ → Type _)).comp continuous_snd
    have hnhds : {q' : P × TangentBundle 𝓘(ℝ, E₁) Z₁ | q'.2.1 ∈ Φ.source} ∈ 𝓝 q :=
      hπ.continuousAt (Φ.open_source.mem_nhds hz)
    refine (contMDiffWithinAt_inter hnhds).1 ?_
    refine ((h5 q ⟨hq.1, hq.2, hz⟩).mono fun q' hq' => ⟨hq'.1.1, hq'.1.2, hq'.2⟩).congr_of_mem
      (fun q' hq' => ?_) ⟨hq, hz⟩
    have hs : q'.2.1 ∈ Φ.source := hq'.2
    refine Bundle.TotalSpace.ext
      ((congrArg Φ.symm (hmΦ hs)).trans (Φ.left_inv hs)).symm (heq_of_eq ?_)
    have h6 : mfderivWithin 𝓘(ℝ, E₁) 𝓘(ℝ, E) m Φ.source q'.2.1 = D q'.2.1 :=
      mfderivWithin_of_isOpen Φ.open_source hs
    have h7 : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E₁) Φ.symm Φ.target (m q'.2.1) = (D q'.2.1).inverse :=
      (mfderivWithin_of_isOpen Φ.open_target (hmem _ hs)).trans
        (inverse_mfderiv_of_eqOn hmΦ hs).symm
    show (D q'.2.1).inverse (K q'.1 (m q'.2.1) (D q'.2.1 q'.2.2)) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E₁) Φ.symm Φ.target (m q'.2.1)
        (K q'.1 (m q'.2.1) (mfderivWithin 𝓘(ℝ, E₁) 𝓘(ℝ, E) m Φ.source q'.2.1 q'.2.2))
    rw [h6, h7]
    rfl

/-- **Smooth dependence near a point can be tested after a local diffeomorphism.** -/
theorem DependsSmoothly.exists_of_comp {m : Z₁ → Z} {B : Set Z₁} {y₀ : Z₁} (hB : B ∈ 𝓝 y₀)
    (hm : IsLocalDiffeomorphAt 𝓘(ℝ, E₁) 𝓘(ℝ, E) ∞ m y₀)
    (hF : ∀ p ∈ T, ∀ y ∈ B, MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E' p) (F p ∘ m) y)
    (h : DependsSmoothly (E := E₁) (E' := E') (fun p => F p ∘ m) N T B) :
    ∃ u ∈ 𝓝 (m y₀), DependsSmoothly (E := E) (E' := E') F N T u := by
  obtain ⟨Φ, hy₀, hmΦ⟩ := hm
  have hmy : m y₀ ∈ Φ.target := hmΦ hy₀ ▸ Φ.map_source hy₀
  have hback : Φ.symm (m y₀) = y₀ := (congrArg Φ.symm (hmΦ hy₀)).trans (Φ.left_inv hy₀)
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' B, inter_mem (Φ.open_target.mem_nhds hmy)
    ((Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds hmy)).preimage_mem_nhds
      (hback.symm ▸ hB)), ?_⟩
  refine (h.comp (m := Φ.symm) (A₁ := Φ.target ∩ Φ.symm ⁻¹' B) (fun z hz => hz.2)
    (fun z hz => ⟨Φ.symm, hz.1, fun _ _ => rfl⟩) hF).congr (fun p _ z hz => ?_)
    fun p _ z _ v => rfl
  filter_upwards [Φ.open_target.mem_nhds hz.1] with y hy
  exact congrArg (F p) ((hmΦ (Φ.map_target hy)).trans (Φ.right_inv hy)).symm

end FloerAnalysis
