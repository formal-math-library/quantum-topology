/-
Degrees on the surface of a splitting of a rational homology sphere.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.PeriodicHomology
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.ClassCount

/-!
# Degrees determine classes on the surface

On the surface of a splitting of a rational homology sphere with a compatible field a class of
maps to the circle with degree zero along the circles of both sides extends over the manifold, so
it vanishes.  A multiple of a class thus has only one decomposition into classes killed by the
one and by the other side.

## Main results

* `FarFloer.Cosmetic.eq_zero_of_mem_degreeKer`: such a class vanishes.
* `FarFloer.Cosmetic.part_eq_of_degrees`: the part killed by the first side, from degrees.
-/

open scoped Manifold ContDiff Topology
open Set Function EulerVect FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]

/-- A class with no degree along the circles of either flow vanishes. -/
theorem eq_zero_of_mem_degreeKer_flows (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {g g' : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g) (G : LowerFlow w' g')
    (hcov : F.below ∪ G.below = univ) (hint : F.below ∩ G.below = F.level)
    (hlev : G.level = F.level) {a : Fin g → C(Circle, F.level)}
    {b : Fin g' → C(Circle, F.level)} (ha : ∀ i, Injective (a i)) (hb : ∀ j, Injective (b j))
    (har : ∀ i, range (Subtype.val ∘ a i) = F.circle i)
    (hbr : ∀ j, range (Subtype.val ∘ b j) = G.circle j) {z : M} (hz : z ∈ F.level)
    (hza : ∀ i, z ∉ F.circle i) (hzb : ∀ j, z ∉ G.circle j) {x : Bruschlinsky.H1 F.level}
    (hxa : x ∈ degreeKer a) (hxb : x ∈ degreeKer b) : x = 0 := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨v, rfl⟩ := Bruschlinsky.cls_surjective x
  obtain ⟨A, hA, hA0, hAe⟩ := F.exists_extension_of_degree ha har hz hza (mem_degreeKer.1 hxa)
  let j : C(G.level, F.level) := ⟨fun p => ⟨p, hlev ▸ p.2⟩, by fun_prop⟩
  let b' : Fin g' → C(Circle, G.level) := fun i =>
    ⟨fun r => ⟨b i r, hlev.symm ▸ (b i r).2⟩, by fun_prop⟩
  obtain ⟨B, hB, hB0, hBe⟩ := G.exists_extension_of_degree (a := b')
    (fun i r r' h => hb i (Subtype.ext (congrArg (fun x : G.level => (x : M)) h :)))
    (fun i => hbr i) (hlev.symm ▸ hz) hzb (u := v.comp j) fun i => mem_degreeKer.1 hxb i
  let C : M → ℂ := F.below.piecewise A B
  have hCB : EqOn C B G.below := fun p hp => by
    by_cases h : p ∈ F.below
    · have hl : p ∈ F.level := hint ▸ ⟨h, hp⟩
      simp only [C, piecewise_eq_of_mem _ _ _ h]
      rw [hAe p hl, hBe p (hlev.symm ▸ hl)]
      rfl
    · simp [C, h]
  have hC0 : ∀ p, C p ≠ 0 := fun p => by
    by_cases h : p ∈ F.below
    · simpa [C, h] using hA0 p h
    · rw [hCB ((hcov.ge (mem_univ p)).resolve_left h)]
      exact hB0 p ((hcov.ge (mem_univ p)).resolve_left h)
  have hC : Continuous C := by
    rw [← continuousOn_univ, ← hcov]
    exact (hA.congr fun p hp => piecewise_eq_of_mem _ _ _ hp).union_of_isClosed (hB.congr hCB)
      F.isClosed_below G.isClosed_below
  let U : C(M, Circle) :=
    ⟨fun p => ⟨C p / (‖C p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hC0 p))])⟩,
      (hC.div (Complex.continuous_ofReal.comp hC.norm) fun p =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hC0 p))).subtype_mk _⟩
  obtain ⟨R, hR⟩ := FloerAnalysis.Diag.isNull_of_isRationalHomologySphere hM U
  refine Bruschlinsky.cls_eq_zero_iff.2 ⟨R.comp ⟨Subtype.val, continuous_subtype_val⟩,
    fun p => (Circle.ext ?_ : v p = U p).trans (hR p)⟩
  show (v p : ℂ) = C p / (‖C p‖ : ℂ)
  rw [show C p = A p from piecewise_eq_of_mem _ _ _ (hint.ge p.2).1, hAe p p.2,
    Circle.norm_coe, Complex.ofReal_one, div_one]

variable {H₁ H₂ : Set M} {g : ℕ} {α β : Fin g → Circle → M}
  {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **A class with no degree along either side vanishes.** -/
theorem eq_zero_of_mem_degreeKer (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ)
    {a b : Fin g → C(Circle, ↥(H₁ ∩ H₂))} (ha : ∀ i, Injective (a i)) (hb : ∀ j, Injective (b j))
    (har : ∀ i z, (a i z : M) = α i z) (hbr : ∀ j z, (b j z : M) = β j z) {z : M}
    (hz : z ∈ H₁ ∩ H₂) (hza : ∀ i, z ∉ range (α i)) (hzb : ∀ j, z ∉ range (β j))
    {x : Bruschlinsky.H1 ↥(H₁ ∩ H₂)} (hxa : x ∈ degreeKer a) (hxb : x ∈ degreeKer b) : x = 0 := by
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  revert x hxa hxb a b hz
  rw [← hFl]
  intro a b ha hb har hbr hz x hxa hxb
  exact eq_zero_of_mem_degreeKer_flows hM F G (by rw [hFb, hGb, hH]) (by rw [hFb, hGb, hFl])
    (by rw [hGl, hFl, inter_comm]) ha hb
    (fun i => (congrArg range (funext (har i))).trans (hFc i).symm)
    (fun j => (congrArg range (funext (hbr j))).trans (hGc j).symm) hz
    (fun i => hFc i ▸ hza i) (fun j => hGc j ▸ hzb j) hxa hxb

/-- **The part killed by the first side.**  Let `m • d = β - α` with `α` killed by the first
side and `β` by the second, and let `f` be killed by the first side and have `m` times the
degrees of `d - c` along the second, for a class `c` killed by the first.  Then
`α = -(m • c + f)`. -/
theorem part_eq_of_degrees (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ)
    {a b : Fin g → C(Circle, ↥(H₁ ∩ H₂))} (ha : ∀ i, Injective (a i)) (hb : ∀ j, Injective (b j))
    (har : ∀ i z, (a i z : M) = α i z) (hbr : ∀ j z, (b j z : M) = β j z) {z : M}
    (hz : z ∈ H₁ ∩ H₂) (hza : ∀ i, z ∉ range (α i)) (hzb : ∀ j, z ∉ range (β j))
    {m : ℤ} {x y d c f : Bruschlinsky.H1 ↥(H₁ ∩ H₂)}
    (hx : x ∈ degreeKer a) (hy : y ∈ degreeKer b) (h : m • d = y - x)
    (hc : c ∈ degreeKer a) (hf : f ∈ degreeKer a) (hdeg : m • (d - c) - f ∈ degreeKer b) :
    x = -(m • c + f) := by
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_mem_degreeKer hM hw hH ha hb har hbr hz hza hzb
    (add_mem hx (add_mem (Submodule.smul_mem _ m hc) hf)) ?_)
  have : y - (m • (d - c) - f) = x + (m • c + f) := by
    rw [zsmul_sub, h]
    abel
  rw [← this]
  exact sub_mem hy hdeg

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
