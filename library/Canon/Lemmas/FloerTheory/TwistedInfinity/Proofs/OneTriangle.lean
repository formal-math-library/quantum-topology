/-
The exact count of a product of triangles with permuted sides.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralProduct
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedTriangle

/-!
# One triangle at a product of factors

The odd count of a product of triangle factors is exactly one.

## Main results

* `FloerTheory.TwistedInfinity.hasOneTriangleAt_factors`
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {Ψ : Fin M.d → ℂ → M.Surface}
  (πa πb πc : Equiv.Perm (Fin M.d))

/-- **One triangle at a product of factors.**  When the basepoints are outside the factors, along
families that tend to the complex structure there is eventually one triangle of index zero in the
classes that vanish where that of the product does. -/
theorem hasOneTriangleAt_factors
    (hF : ∀ k, IsTriangleFactor (circleSet (M.curve i)) (circleSet (M.curve j))
      (circleSet (M.curve l)) (Ψ k))
    (hT : ∀ k, HasFactorTurns (M.curve i (πa k)) (M.curve j (πb k)) (M.curve l (πc k)) (Ψ k))
    (hdisj : Pairwise (onFun Disjoint fun k => Ψ k '' closedBall 0 1))
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hu : ∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) {ψ : M.TriClass x y v}
    (huψ : u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ)
    (hzero : ∀ p, (∀ k, p ∉ Ψ k '' closedBall 0 1) → IsTriangleMultiplicity p ψ 0)
    (hw : ∀ m k, M.w m ∉ Ψ k '' closedBall 0 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hadm : M.IsAdmissible) (Δ : MultiAnalyticData M) :
    HasOneTriangleAt Δ i j l x.1 y.1 v.1
      {p | (∀ m, p ∉ circleSet (M.curve m)) ∧ IsTriangleMultiplicity p ψ 0} := by
  intro J hJ hlim K hfam hK
  set D₀ : Set M.Surface := {p | (∀ m, p ∉ circleSet (M.curve m)) ∧ IsTriangleMultiplicity p ψ 0}
  have hoff : ∀ p ∈ D₀, ∀ m, p ∉ circleSet (M.curve m) := fun p hp => hp.1
  have hopen : IsOpen (⋃ k, Ψ k '' closedBall 0 1)ᶜ :=
    (isClosed_iUnion_of_finite fun k => (isCompact_factor_image hF k).isClosed).isOpen_compl
  have hdense : (⋃ k, Ψ k '' closedBall 0 1)ᶜ ⊆ closure D₀ := fun q hq =>
    closure_mono (fun p hp => by
      exact ⟨fun m h => hp.2 (mem_iUnion.2 ⟨m, h⟩),
        hzero p fun k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)⟩)
      ((M.dense_compl_curves.open_subset_closure_inter hopen) hq)
  have hw₀ : range M.w ⊆ D₀ := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun c hc => M.w_notMem_familySet m (mem_iUnion.2 ⟨c, hc⟩), hzero _ (hw m)⟩
  have hoff' : ∀ q ∈ D₀, ∀ k, q ∉ range (M.curve i k) ∧ q ∉ range (M.curve j k) ∧
      q ∉ range (M.curve l k) := fun q hq k =>
    ⟨fun h => hq.1 i (mem_iUnion.2 ⟨k, h⟩), fun h => hq.1 j (mem_iUnion.2 ⟨k, h⟩),
      fun h => hq.1 l (mem_iUnion.2 ⟨k, h⟩)⟩
  have huniq : {w | ∃ c : M.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u} :=
    eq_singleton_iff_unique_mem.2 ⟨⟨ψ, fun q hq => hq.2, huψ⟩, fun w ⟨c, hc, hwc⟩ =>
      eq_factors_of_zero hF hdisj hx hy hv hu hoff hdense hc hwc⟩
  have hm : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ Ψ k '' closedBall 0 1 := fun k z hz =>
    mem_image_of_mem _ hz
  choose h O χ w σa σb σc La Lb Lc mx my hχ hwc hwO hhw hLac hLcc hLbc ha hc hb hmx hmy hmv
    using hT
  have hcirc : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have himg : ∀ k, (h k ∘ w k) '' closedBall 0 1 ⊆ Ψ k '' closedBall 0 1 := fun k =>
    image_subset_iff.2 fun z hz => ⟨z, hz, (hhw k z hz).symm⟩
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hij hjl hil 1
  exact FarFloer.Signs.eventually_ncard_immersedTriangle Δ hij hjl hil (p := (3 : ℝ≥0∞))
    (by norm_num) ENNReal.ofNat_ne_top hfred hindex huψ.1 hw₀ hoff' huniq hJ hlim hfam hK hχ hwc hwO
    (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hhw k z z.2).symm)))
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hx
      fun k => (hF k).noDisc_x)
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hy
      fun k => (hF k).noDisc_y)
    (hasPositiveDiscsAt_factors hF hdisj hoff hdense (fun k => hm k _ (by simp)) hv
      fun k => (hF k).noDisc_v)
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw₀ x y v) πa πb πc
    (σa := fun s k => σa k s) (σb := fun s k => σb k s) (σc := fun s k => σc k s)
    (La := fun s k => La k s) (Lb := fun s k => Lb k s) (Lc := fun s k => Lc k s)
    (fun s hs k => (ha k s hs).1.trans (hhw k _ (hcirc s)).symm)
    (fun s hs k => (hc k s hs).1.trans (hhw k _ (hcirc s)).symm)
    (fun s hs k => (hb k s hs).1.trans (hhw k _ (hcirc s)).symm) hLac hLcc hLbc
    (fun s hs k => (ha k s hs).2) (fun s hs k => (hc k s hs).2) (fun s hs k => (hb k s hs).2)
    hmx hmy hmv fun _ => rfl

end FloerTheory.TwistedInfinity

end
