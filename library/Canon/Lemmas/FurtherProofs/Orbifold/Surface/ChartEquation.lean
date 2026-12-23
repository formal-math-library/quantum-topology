/-
Links with a given local equation in a chart.
-/
import Canon.Lemmas.GaugeAnalysis.RegularZeroSet
import Canon.Lemmas.Manifold.EquationSystem
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Equations
import Canon.Lemmas.FurtherProofs.SingularCube.CubeSurface
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SubmanifoldChart
import Canon.Lemmas.FurtherProofs.SingularModel.RingTube

/-!
# Links with a given equation in a chart

A submanifold of codimension two in a closed manifold consists of the simple zeros of a function, in
a part of a chart.  Then it has local equations which are this function there, up to factors and
conjugation.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.exists_of_chart`: submanifolds.
* `FurtherProofs.SingularModel.IsRingTube.exists_coneStructure`: a link with the coordinate of a
  solid torus.
* `FurtherProofs.Orbifold.Ground.exists_coneStructure_of_chart`: links which are that of a ground
  near the region.
-/

open scoped ContDiff
open Set Filter Function Manifold

noncomputable section

open Metric in
/-- **Links in the 3-sphere have equations.** -/
private theorem Knot.Link.exists_isEquation {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ g, IsEquation (𝓡 3) K.carrier g := by
  classical
  choose f hf hf0 hfd using fun i => GaugeAnalysis.exists_regular_zeroSet_knot (K.component i)
  have hmem (i x) : x ∈ (K.component i).carrier ↔ ∃ t, K i t = x := by
    rw [Knot.Link.mem_carrier]
    exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hp (s : Finset (Fin n)) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => ∏ i ∈ s, f i x :=
    (contDiff_prod fun i _ => contDiff_apply ℝ ℂ i).contMDiff.comp (contMDiff_pi_space.2 hf)
  refine ⟨fun x => ∏ i, f i x, hp _, fun x => ?_, fun x hx c => ?_⟩
  · rw [Finset.prod_eq_zero_iff, Knot.Link.mem_carrier]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, (hmem i x).1 ((hf0 i x).1 h)⟩,
      fun ⟨i, h⟩ => ⟨i, Finset.mem_univ i, (hf0 i x).2 ((hmem i x).2 h)⟩⟩
  · obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 hx
    have hi : f i x = 0 := (hf0 i x).2 ((hmem i x).2 ⟨t, ht⟩)
    have hR : ∏ j ∈ Finset.univ.erase i, f j x ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj e => by
      obtain ⟨s, hs⟩ := (hmem j x).1 ((hf0 j x).1 e)
      exact (Finset.mem_erase.1 hj).1 (K.injective (hs.trans ht.symm)).1
    have h1 := ((hp (Finset.univ.erase i)).mdifferentiable (by simp) x).hasMFDerivAt.mul
      ((hf i).mdifferentiable (by simp) x).hasMFDerivAt
    have h2 : ((fun x => ∏ j ∈ Finset.univ.erase i, f j x) * f i) = fun x => ∏ j, f j x :=
      funext fun x => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    have h3 (r : ℂ) (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (hr : r ≠ 0) (hA : Surjective A)
        (c : ℂ) : ∃ v, (r • A + (0 : ℂ) • B) v = c := by
      obtain ⟨v, hv⟩ := hA (r⁻¹ * c)
      exact ⟨v, by simp [hv, hr]⟩
    rw [h2, hi] at h1
    rw [h1.mfderiv]
    exact h3 _ _ _ hR (hfd i x hi) c

namespace FurtherProofs.Orbifold

open SingularCube (IsSubmanifoldAt isClosed_of_forall_isSubmanifoldAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Nonempty N]
  {U A : Set N} {f : N → ℂ}

/-- **Submanifolds with a given equation in a chart.** -/
theorem ConeStructure.exists_of_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [J.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    [T2Space M] [CompactSpace M] {Z : Set M} (hZ : ∀ x, IsSubmanifoldAt J Z x) {φ : N → M}
    (hφ : IsLocalDiffeomorph I J ∞ φ) (hU : IsOpen U) (hi : InjOn φ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U) (h0 : ∀ x ∈ U, φ x ∈ Z ↔ f x = 0)
    (hs : ∀ x ∈ U, f x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ C : ConeStructure J M, C.zeros = Z ∧ ∀ k, ∀ x ∈ A, φ x ∈ C.source k →
      IsConformalAt I (C.equation k ∘ φ) f x := by
  have hZc : IsClosed Z := isClosed_of_forall_isSubmanifoldAt hZ
  let θ := invFunOn φ U
  have hθ {x} (hx : x ∈ U) : θ (φ x) = x := hi.leftInvOn_invFunOn hx
  have hθ' {x} (hx : x ∈ U) : IsLocalDiffeomorphAt J I ∞ θ (φ x) :=
    isLocalDiffeomorphAt_invFunOn hU hi hx (hφ x)
  have hfU {x} (hx : x ∈ U) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f (θ (φ x)) :=
    hf.contMDiffAt (hU.mem_nhds ((hθ hx).symm ▸ hx))
  have h : IsEquationSystem J Z (fun _ : Unit => φ '' U) fun _ => f ∘ θ := by
    refine ⟨fun _ => hφ.isOpenMap _ hU, fun _ => ?_, fun {_ y} hy => ?_, fun {_ y} hy hyZ => ?_,
      fun _ _ => .refl _ _⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ((hfU hx).comp (φ x) (hθ' hx).contMDiffAt).contMDiffWithinAt
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [comp_apply, hθ hx, h0 x hx]
    · obtain ⟨x, hx, rfl⟩ := hy
      have h1 : Surjective (mfderiv I 𝓘(ℝ, ℂ) f (θ (φ x))) := by
        rw [hθ hx]
        exact hs x hx ((h0 x hx).1 hyZ)
      rw [mfderiv_comp (I' := I) _ ((hfU hx).mdifferentiableAt (by simp))
        ((hθ' hx).contMDiffAt.mdifferentiableAt (by simp))]
      exact h1.comp ((hθ' hx).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨b, W, g, hg, hZW, hgW⟩ := h.exists_of_isCompact hZc
    (hA.image hφ.contMDiff.continuous).isClosed
    (fun x hx => mem_iUnion.2 ⟨(), image_mono hAU hx.2⟩)
    (hZc.sdiff isOpen_interior).isCompact fun x hx => by
      obtain ⟨g, hg, hs⟩ := hZ x
      exact ⟨g, hg, hs hx.1⟩
  refine ⟨hg.coneStructure hZc hZW, rfl, fun k x hx hk => ?_⟩
  have hxU := hAU hx
  set C := hg.coneStructure hZc hZW
  by_cases hxZ : φ x ∈ Z
  · refine ((C.isEquationSystem.isConformalAt (j := some (.inl ())) hk ((hgW ()).2.2
      ⟨⟨hxZ, mem_image_of_mem φ hx⟩, mem_image_of_mem φ hxU⟩)).comp hφ.contMDiff).congr .rfl
        (mem_of_superset (hU.mem_nhds hxU) fun y hy => ?_)
    show f y = g (.inl ()) (φ y)
    rw [(hgW ()).1, comp_apply, hθ hy]
  · exact .of_ne_zero ((hφ.contMDiff.continuous.continuousAt.eventually
      (C.eventually_contMDiffAt hk)).mono fun y hy => hy.comp y (hφ.contMDiff y))
      (mem_of_superset (hU.mem_nhds hxU) fun y hy => hf.contMDiffAt (hU.mem_nhds hy))
      (mt (C.isEquationSystem.eq_zero_iff hk).1 hxZ) (mt (h0 x hxU).2 hxZ)

open Metric in
/-- **A link with the coordinate of a solid torus as an equation.** -/
theorem _root_.FurtherProofs.SingularModel.IsRingTube.exists_coneStructure {n : ℕ}
    {Γ : SingularInstanton.ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Ψ : Quaternion ℝ → ℂ × ℂ} {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hτ : SingularModel.IsRingTube Γ Ψ τ) :
    ∃ C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      C.zeros = Γ.link.carrier ∧ ∀ k a, τ (a, 0) ∈ C.source k →
        IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (C.equation k ∘ τ) Prod.snd (a, 0) := by
  obtain ⟨g, hg⟩ := Γ.link.exists_isEquation
  obtain ⟨C, hC, h1⟩ := ConeStructure.exists_of_chart (Z := Γ.link.carrier) (U := univ)
    (A := univ ×ˢ {0}) (f := Prod.snd)
    (fun x => ⟨g, .of_forall fun y => ⟨hg.contMDiff y, (hg.eq_zero_iff y).symm⟩, hg.surjective x⟩)
    hτ.isLocalDiffeomorph isOpen_univ hτ.injective.injOn contMDiff_snd.contMDiffOn
    (fun x _ => hτ.mem_carrier_iff x) (fun x _ _ => by
      rw [mfderiv_snd]
      exact Prod.snd_surjective) (isCompact_univ.prod isCompact_singleton) (subset_univ _)
  exact ⟨C, hC, fun k a => h1 k (a, 0) ⟨trivial, rfl⟩⟩

/-- **Links with a given equation in a chart**, which are that of the ground near the region. -/
theorem Ground.exists_coneStructure_of_chart {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {G : Ground Y} {L O : Set Y} (hL : ∀ y, IsSubmanifoldAt (𝓡 3) L y) (hO : IsOpen O)
    (hGO : closure G.region ⊆ O) (hLO : ∀ y ∈ O, y ∈ L ↔ y ∈ G.link.zeros) {φ : N → Y}
    (hφ : IsLocalDiffeomorph I (𝓡 3) ∞ φ) (hU : IsOpen U) (hi : InjOn φ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U) (h0 : ∀ x ∈ U, φ x ∈ L ↔ f x = 0)
    (hs : ∀ x ∈ U, f x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) (hA : IsCompact A) (hAU : A ⊆ U)
    (hAG : ∀ x ∈ A, φ x ∉ closure G.region) :
    ∃ C : ConeStructure (𝓡 3) Y, C.zeros = L ∧ closure G.region ⊆ G.link.agreeSet C ∧
      ∀ k, ∀ x ∈ A, φ x ∈ C.source k → IsConformalAt I (C.equation k ∘ φ) f x := by
  obtain ⟨C, rfl, hC⟩ := ConeStructure.exists_of_chart hL hφ hU hi hf h0 hs hA hAU
  have hA' : IsClosed (φ '' A) := (hA.image hφ.contMDiff.continuous).isClosed
  obtain ⟨V, V', hV, hV', hGV, hAV, hVV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isClosed_closure (s := G.region)).isCompact hA'.isCompact
      (disjoint_right.2 (forall_mem_image.2 hAG))
  obtain ⟨C', hC', h1⟩ := ConeStructure.exists_agreeSet hL (κ := Bool) (C := Bool.rec G.link C)
    (A := Bool.rec (closure G.region) (φ '' A)) (O := Bool.rec (O ∩ V) V')
    (Bool.rec isClosed_closure hA') (Bool.rec (hO.inter hV) hV')
    (Bool.rec (subset_inter hGO hGV) hAV) (Bool.rec (fun x hx => hLO x hx.1) fun _ _ => .rfl)
    (by
      rintro (_ | _) (_ | _) h x hx
      exacts [(h rfl).elim, (hVV.le_bot ⟨hx.1.2, hx.2⟩).elim, (hVV.le_bot ⟨hx.2.2, hx.1⟩).elim,
        (h rfl).elim])
    isOpen_interior.isClosed_compl.isCompact
  refine ⟨C', hC', h1 false, fun k x hx hk => ?_⟩
  obtain ⟨l, hl⟩ := C.exists_mem_source (φ x)
  exact ((ConeStructure.isConformalAt_of_mem_agreeSet (h1 true (mem_image_of_mem φ hx)) hl hk).comp
    hφ.contMDiff).trans (hC l x hx hl)

end FurtherProofs.Orbifold
