/-
The charges of a field and of its opposite on one surgery gluing.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge

/-!
# The charges of opposite fields

On a gluing of the tubes of a framed link of space, a field adapted to the gluing is minus the
axis on the meridian discs and has the degree one there.  Its opposite is the axis, with the
degree zero, and a balance opposite to the charge.  So the charges `k` and `k'` of a field and of
its opposite satisfy `k' = 2 - k` up to twice the image of the linking matrix.

## Main results

* `FurtherTheory.ChargeChern.exists_add_eq_of_hasCharge_neg`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Metric Canon Canon.FieldDegree Matrix
open Canon.Link.IsSurgeryGluing (coordField)

namespace FurtherTheory.ChargeChern

/-- **The charges of opposite fields.**  On a gluing by positive tubes of a framed link of space,
the charges of a field and of its opposite add up to two, up to twice the image of the linking
matrix. -/
theorem exists_add_eq_of_hasCharge_neg {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} (hF : F.toLink.HasTubeFramings τ F.framingNumber)
    (hs : ∀ i, tubeSign (τ i) = 1) {u v : NonsingularVectorField 3 M}
    (huv : ∀ x, v x = -u x) {k k' : Fin F.numComponents → ℤ}
    (hk : F.toLink.HasCharge o τ ψ σ u k) (hk' : F.toLink.HasCharge o τ ψ σ v k') :
    ∃ d : Fin F.numComponents → ℤ,
      ∀ i, k i + k' i = 2 + 2 * (F.linkingMatrix *ᵥ d) i := by
  obtain ⟨g, ua, w, C, hC, hua, hcf, hka⟩ := hk
  obtain ⟨-, va, w', C', hC', hva, hcf', hka'⟩ := hk'
  have := g.t2Space
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  set A : Set M := {ψ Knot.spherePole}ᶜ
  have huv' : (fun x => -u x) = v.toFun := funext fun x => (huv x).symm
  -- the opposite of the adapted field of `u` against the adapted field of `v`
  have hhom : AreHomotopicOn A (fun x => -ua x) fun x => va x := by
    have h := (hua.areHomotopicOn (ψ Knot.spherePole)).neg.symm
    rw [show (fun x => -u x) = fun x => v x from huv'] at h
    exact h.trans (hva.areHomotopicOn _)
  have hpull : (pullVector (ψ ∘ toSphereThree) fun x => -ua x) =
      fun y => -pullVector (ψ ∘ toSphereThree) (fun x => ua x) y :=
    funext fun y => map_neg (differential (𝓡 3) (𝓡 3) _ y).inverse (ua _)
  have hrim : g.IsRimConstant hr (pullVector (ψ ∘ toSphereThree) fun x => -ua x) axis := by
    have h := hcf.isRimConstant g hs hr (by norm_num)
    refine ⟨fun i a => ?_, fun j a => ?_⟩
    · rw [hpull]
      show -pullVector _ _ _ = _
      rw [h.1, (isFrame_twisted (g.isFrame_longFrame i hr)).map_neg, neg_neg]
    · rw [hpull]
      show -pullVector _ _ _ = _
      rw [h.2, (g.isFrame_merFrame j hr).map_neg, neg_neg]
  obtain ⟨d, hd⟩ := g.exists_balance_sub hr hhom (fun i z _ => g.solid_ne_pole i _)
    (fun j t => g.solid_ne_pole j _) axis_ne_zero neg_axis_ne_zero hrim
    (hcf'.isRimConstant g hs hr (by norm_num))
  obtain ⟨ε, -, hε⟩ := F.exists_chain_boundary_eq_tubeBoundary hF
  refine ⟨fun j => ε j * d j, fun i => ?_⟩
  obtain ⟨S, hS, hSb⟩ := hε i hr
  have hSA : S ∈ chainsWithin (g.spaceDomain A) 2 :=
    chainsWithin_mono (show F.toLink.complement ⊆ g.spaceDomain A from fun y hy =>
      ⟨hy, fun e => Knot.stereoInv_ne_spherePole y (by
        rw [← Knot.toSphereThree_eq_stereoInv]
        exact g.exterior_injective (fun hm => hy (toSphereThree_injective.mem_set_image.1 hm))
          (fun ⟨x, _, e'⟩ => Knot.stereoInv_ne_spherePole x
            ((congrFun Knot.toSphereThree_eq_stereoInv x).symm.trans e')) e)⟩) hS
  -- on a meridian disc both adapted fields are minus the axis
  have hdisc : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖((0 : ℝ), ((1 / 8 : ℝ) : ℂ) * z).2‖ < 1 := fun {z} hz => by
    have h : ‖((1 / 8 : ℝ) : ℂ) * z‖ = 1 / 8 * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    show ‖((1 / 8 : ℝ) : ℂ) * z‖ < 1
    rw [h]
    linarith
  have hWu : ∀ z : ℂ, ‖z‖ ≤ 1 → ContinuousMap.const ℂ (-axis) z =
      coordField (σ i) (fun x => ua x) (0, ((1 / 8 : ℝ) : ℂ) * z) := fun z hz =>
    (hcf.coordField_left g hs i (hdisc hz)).symm
  have hWv : ∀ z : ℂ, ‖z‖ ≤ 1 → ContinuousMap.const ℂ (-axis) z =
      coordField (σ i) (fun x => va x) (0, ((1 / 8 : ℝ) : ℂ) * z) := fun z hz =>
    (hcf'.coordField_left g hs i (hdisc hz)).symm
  have hWn : ∀ z : ℂ, ‖z‖ ≤ 1 → ContinuousMap.const ℂ axis z =
      coordField (σ i) (fun x => -ua x) (0, ((1 / 8 : ℝ) : ℂ) * z) := fun z hz => by
    rw [Link.IsSurgeryGluing.coordField_neg, ← hWu z hz]
    exact (neg_neg _).symm
  have hdu : HasDiscDegree (g.longFrame i hr) (ContinuousMap.const ℂ axis) axis 0 := by
    have h := HasDiscDegree.neg (W' := ContinuousMap.const ℂ axis) (g.isFrame_longFrame _ hr)
      (fun _ => neg_axis_ne_zero) (fun _ => (neg_neg _).symm) neg_axis_ne_zero
      (hcf.hasDiscDegree g hs i hr (by norm_num) hWu) (g.hasTurnDegree_longFrame _ hr (hs _))
    rwa [neg_neg, neg_add_cancel] at h
  set c : Fin F.numComponents → ℤ := fun j => ε j * F.linkingMatrix i j
  have hbu := g.hasBalance_neg i c hr neg_axis_ne_zero
    (hcf.hasBalance g hs hC i c hr (by norm_num) hS hSb)
  rw [← hpull, neg_neg, ← hka] at hbu
  have hbv := hcf'.hasBalance g hs hC' i c hr (by norm_num) hS hSb
  rw [← hka'] at hbv
  have key := hd i c S hSA hSb _ _ _ _ _ _ hWn hWv hdu
    (hcf'.hasDiscDegree g hs i hr (by norm_num) hWv) hbu hbv
  have hsum : (F.linkingMatrix *ᵥ fun j => ε j * d j) i = ∑ j, c j * d j := by
    simp only [mulVec, dotProduct, c]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  linarith

end FurtherTheory.ChargeChern
