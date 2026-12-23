/-
Copies of the three-sphere, put together from halves of two others.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueParts
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSphere
import Canon.Lemmas.FurtherProofs.WebHomology.GluedBundle
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBifold
import Canon.Lemmas.FurtherProofs.WebHomology.TorusHeight

/-!
# Halves of three-spheres exchanged

Four orbifolds are copies of the three-sphere.  The middle torus between two great circles cuts each
of them into two halves.  If the halves of the first two orbifolds, `A` and `B`, are those of the
other two, then bundles over `A` and `B` which agree near the torus give bundles over the others.

## Main result

* `FurtherProofs.WebHomology.exists_halves_of_agreesAt`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Topology

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (ThreeSphere)

section Parts

variable {A B M : Type*} [TopologicalSpace A] [ChartedSpace Space A] [IsManifold (𝓡 3) ∞ A]
  [OrbifoldSpace (𝓡 3) A] [TopologicalSpace B] [ChartedSpace Space B] [IsManifold (𝓡 3) ∞ B]
  [OrbifoldSpace (𝓡 3) B] [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [OrbifoldSpace (𝓡 3) M] {oA : Manifold.Orientation (𝓡 3) A} {oB : Manifold.Orientation (𝓡 3) B}
  {o : Manifold.Orientation (𝓡 3) M} {KA VA : Set A} {KB VB : Set B} {K V : Set M}
  {TA : MetricFrame (𝓡 3) A 3} {TB : MetricFrame (𝓡 3) B 3} {FA : QuaternionBundle TA}
  {FB : QuaternionBundle TB}

omit [IsManifold (𝓡 3) ∞ A] in
private theorem IsBifold.mdifferentiableAt_proj (hA : IsBifold KA VA) :
    ∀ y ∈ (regular : Set (Cover (𝓡 3) A)), MDifferentiableAt (𝓡 3) (𝓡 3) proj y := fun y hy =>
  (hA.isLocalDiffeomorphAt ((hA.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp)

/-- A diffeomorphism which is one of the orbifolds on an open part. -/
private theorem exists_isPositive [Nonempty A] (hA : IsBifold KA VA) (hM : IsBifold K V)
    (hTA : TA.IsOver oA) {T : MetricFrame (𝓡 3) M 3} (hT : T.IsOver o)
    (c : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hc : oA.Preserves o c) {U : Set M} (hU : IsOpen U)
    (h : ∀ x, c x ∈ U → Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) c x) :
    ∃ j : OpenPartialHomeomorph A M, j.source = c ⁻¹' U ∧ j.target = U ∧ ⇑j = c ∧
      TA.IsPositive T j := by
  obtain ⟨j, hjs, hjt, hj, he⟩ := exists_openPartialHomeomorph_of_injOn
    (hU.preimage c.contMDiff.continuous) c.injective.injOn h
  refine ⟨j, hjs, hjt.trans (image_preimage_eq U c.surjective), hj, hTA.isPositive_of_isLift hT
    hA.mdifferentiableAt_proj hM.mdifferentiableAt_proj (fun y _ _ => ?_) he⟩
  rw [hj]
  exact ⟨c.contMDiff.mdifferentiableAt (by simp), hc _⟩

/-- Bundles over two open parts of an oriented orbifold, which are parts of other orbifolds. -/
private theorem exists_bundle [T2Space A] [T2Space M] [Nonempty A] [Nonempty B]
    (hA : IsBifold KA VA) (hB : IsBifold KB VB) (hM : IsBifold K V) (hTA : TA.IsOver oA)
    (hTB : TB.IsOver oB) (c : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (c' : B ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hc : oA.Preserves o c) (hc' : oB.Preserves o c') {U U' : Set M} (hU : IsOpen U)
    (hU' : IsOpen U') (hUU : U ∪ U' = univ) (hn : U.Nonempty) (hn' : U'.Nonempty)
    (h : ∀ x, c x ∈ U → Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) c x)
    (h' : ∀ x, c' x ∈ U' → Orbifold.OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) c' x)
    (hF : ∀ x, c' x ∈ U → c' x ∈ U' → FB.AgreesAt FA.toMetricBundle (fun x => c.symm (c' x)) x) :
    ∃ (T : MetricFrame (𝓡 3) M 3) (F : QuaternionBundle T), T.IsOver o ∧
      (∀ x, c x ∈ U → FA.AgreesAt F.toMetricBundle c x) ∧
      ∀ x, c' x ∈ U' → FB.AgreesAt F.toMetricBundle c' x := by
  obtain ⟨T, hT⟩ := hM.exists_isOver o
  obtain ⟨j, hjs, hjt, hj, hjp⟩ := exists_isPositive hA hM hTA hT c hc hU h
  obtain ⟨j', hjs', hjt', hj', hjp'⟩ := exists_isPositive hB hM hTB hT c' hc' hU' h'
  have h3 {z : B} (hz : z ∈ (j'.trans j.symm).source) : j.symm (j' z) = c.symm (c' z) :=
    c.injective (((congrFun hj _).symm.trans (j.right_inv hz.2)).trans
      ((congrFun hj' z).trans (c.apply_symm_apply _).symm))
  obtain ⟨T₁, F, hT₁, h1, h2⟩ := QuaternionBundle.exists_glued_of_isPositive FA FB hjp hjp'
    (hjs ▸ hn.preimage c.surjective) (hjs' ▸ hn'.preimage c'.surjective)
    (hjt.symm ▸ hjt'.symm ▸ hUU) (.of_forall fun x hx =>
      (hF x (hj' ▸ hjt.le hx.2) (hjs'.le hx.1)).congr (by
        filter_upwards [(j'.trans j.symm).open_source.mem_nhds hx] with z hz using h3 hz))
  exact ⟨T₁, F, hT.of_isIdentification hT₁ hM.mdifferentiableAt_proj,
    fun x hx => hj ▸ h1.agreesAt (hjs.ge hx), fun x hx => hj' ▸ h2.agreesAt (hjs'.ge hx)⟩

end Parts

variable {A B N : Type} [TopologicalSpace A] [ChartedSpace Space A] [IsManifold (𝓡 3) ∞ A]
  [OrbifoldSpace (𝓡 3) A] [TopologicalSpace B] [ChartedSpace Space B] [IsManifold (𝓡 3) ∞ B]
  [OrbifoldSpace (𝓡 3) B] [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  [OrbifoldSpace (𝓡 3) N] [OrbifoldSpace (𝓡 3) ThreeSphere]

/-- **Halves of three-spheres exchanged.**  Near the middle torus the bundles `FA` and `FB` are that
of the Hopf link.  So they are glued to bundles `F` over `N` and `F'` over the orbifold of the Hopf
link. -/
theorem exists_halves_of_agreesAt {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
    {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    {oA : Manifold.Orientation (𝓡 3) A} {oB : Manifold.Orientation (𝓡 3) B}
    {o : Manifold.Orientation (𝓡 3) N} (a : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (b : B ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) (d : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (hao : oA.Preserves (Manifold.sphereOrientation 3) a)
    (hbo : oB.Preserves (Manifold.sphereOrientation 3) b)
    (hdo : o.Preserves (Manifold.sphereOrientation 3) d) {KA VA : Set A} {KB VB : Set B}
    {K V : Set N} (hA : IsBifold KA VA) (hB : IsBifold KB VB) (hN : IsBifold K V) {δ : ℝ}
    (hδ : 0 < δ)
    (ha : ∀ x, torusHeight (a x) < δ →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => d.symm (a x)) x)
    (ha' : ∀ x, -δ < torusHeight (a x) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) a x)
    (hb : ∀ x, torusHeight (b x) < δ → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) b x)
    (hb' : ∀ x, -δ < torusHeight (b x) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => d.symm (b x)) x)
    {TA : MetricFrame (𝓡 3) A 3} {FA : QuaternionBundle TA} (hTA : TA.IsOver oA)
    (hFA : ∀ x, |torusHeight x| < δ → F₀.AgreesAt FA.toMetricBundle a.symm x)
    {TB : MetricFrame (𝓡 3) B 3} {FB : QuaternionBundle TB} (hTB : TB.IsOver oB)
    (hFB : ∀ x, |torusHeight x| < δ → F₀.AgreesAt FB.toMetricBundle b.symm x) :
    ∃ (T : MetricFrame (𝓡 3) N 3) (F : QuaternionBundle T) (T' : MetricFrame (𝓡 3) ThreeSphere 3)
      (F' : QuaternionBundle T'), T.IsOver o ∧ T'.IsOver (Manifold.sphereOrientation 3) ∧
      (∀ x, torusHeight (a x) < δ → FA.AgreesAt F.toMetricBundle (fun x => d.symm (a x)) x) ∧
      (∀ x, -δ < torusHeight (b x) → FB.AgreesAt F.toMetricBundle (fun x => d.symm (b x)) x) ∧
      (∀ x, -δ < torusHeight (a x) → FA.AgreesAt F'.toMetricBundle a x) ∧
      ∀ x, torusHeight (b x) < δ → FB.AgreesAt F'.toMetricBundle b x := by
  have z₀ : ThreeSphere := hopfCollar ((1, 1), 0)
  have : Nonempty ThreeSphere := ⟨z₀⟩
  have : Nonempty A := ⟨a.symm z₀⟩
  have : Nonempty B := ⟨b.symm z₀⟩
  have : Nonempty N := ⟨d.symm z₀⟩
  have : T2Space A := a.toHomeomorph.symm.t2Space
  have : T2Space B := b.toHomeomorph.symm.t2Space
  have : T2Space N := d.toHomeomorph.symm.t2Space
  -- the heights
  have hlow : IsOpen {x | torusHeight x < δ} := isOpen_lt continuous_torusHeight continuous_const
  have hhigh : IsOpen {x | -δ < torusHeight x} := isOpen_lt continuous_const continuous_torusHeight
  have hlh : {x | torusHeight x < δ} ∪ {x | -δ < torusHeight x} = univ :=
    eq_univ_of_forall fun x => (lt_or_ge (torusHeight x) δ).imp id fun h => by
      show -δ < torusHeight x
      linarith
  have hz₀ : torusHeight (hopfCollar ((1, 1), 0)) = 0 := by
    rw [torusHeight_hopfCollar, Real.tanh_zero]
  -- the two bundles agree near the torus
  have hBA (x : B) (hx : |torusHeight (b x)| < δ) :
      FB.AgreesAt FA.toMetricBundle (fun x => a.symm (b x)) x := by
    have h1 := (hFB (b x) hx).of_comp_eq (f := fun x => a.symm (b x)) (hFA (b x) hx)
      (.of_forall fun z => congrArg a.symm (b.apply_symm_apply z))
    rwa [b.symm_apply_apply] at h1
  obtain ⟨T, F, hT, hF1, hF2⟩ := exists_bundle hA hB hN hTA hTB (a.trans d.symm) (b.trans d.symm)
    (hdo.diffeomorph_symm.comp hao (d.symm.mdifferentiable (by simp)) (a.mdifferentiable (by simp)))
    (hdo.diffeomorph_symm.comp hbo (d.symm.mdifferentiable (by simp)) (b.mdifferentiable (by simp)))
    (hlow.preimage d.continuous) (hhigh.preimage d.continuous)
    (by rw [← preimage_union, hlh, preimage_univ]) ⟨d.symm (hopfCollar ((1, 1), 0)), by simpa [hz₀]⟩
    ⟨d.symm (hopfCollar ((1, 1), 0)), by simpa [hz₀]⟩ (fun x hx => ha x (by simpa using hx))
    (fun x hx => hb' x (by simpa using hx)) fun x hx hx' => (hBA x (abs_lt.2
      ⟨by simpa using hx', by simpa using hx⟩)).congr (.of_forall fun x => by simp)
  obtain ⟨T', F', hT', hF1', hF2'⟩ := exists_bundle hA hB
    (h₀.isHopfOver.isHopfSpace.isBifold h₀.isHopfOver.isHopfMap) hTA hTB a b hao hbo hhigh hlow
    ((union_comm _ _).trans hlh) ⟨hopfCollar ((1, 1), 0), by simpa [hz₀]⟩
    ⟨hopfCollar ((1, 1), 0), by simpa [hz₀]⟩ ha' hb fun x hx hx' => hBA x (abs_lt.2 ⟨hx, hx'⟩)
  exact ⟨T, F, T', F', hT, hT', fun x hx => hF1 x (by simpa using hx),
    fun x hx => hF2 x (by simpa using hx), hF1', hF2'⟩

end FurtherProofs.WebHomology
