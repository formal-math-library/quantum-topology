/-
Lemmas only: the classes of one generator at two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.TwiceDegree
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Pairings at two basepoints

A generator of a Heegaard diagram has a class of fields for each basepoint.  The pairings of two of
these classes with a periodic domain differ by twice the difference of its values at the basepoints,
because the Euler measure and the point measures of a constant are known.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 2.19 and Proposition 7.5.

## Main results

* `FurtherProofs.ContactClass.hasChernPairing_congr`: a constant does not matter.
* `FurtherProofs.ContactClass.hasChernPairing_rebase`: the pairings at two basepoints.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.SpinAdmissible

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {H₁ H₂ : Set Y}

/-- The pairing depends on the domain only off the circles, and up to a constant. -/
theorem hasChernPairing_congr {g : ℕ} {α β : Fin g → Circle → Y} {φ ψ : Y → ℤ}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {k : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s k) {n : ℤ}
    (hψ : ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), ψ y = φ y + n) :
    HasChernPairing o H₁ H₂ α β ψ s k :=
  let ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, hd, hk⟩ := h
  ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1,
    Orientation.isDual_congr (Orientation.isDual_add_const hd n) hψ, hk⟩

/-- **A smooth map to the circle has one pairing with each class**: that of all domains, on all
diagrams, to which it is dual. -/
theorem exists_forall_hasChernPairing [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    {θ : Y → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ y, ‖θ y‖ = 1)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ k : ℤ, ∀ {g : ℕ} {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y} {φ : Y → ℤ},
      HasChernPairing.IsDual H₁ H₂ α β φ θ → HasChernPairing o H₁ H₂ α β φ s k := by
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  induction s using Quotient.ind with
  | _ u =>
    obtain ⟨v, hv, hvs, hvc⟩ := exists_contMDiff_field he u.2
    obtain ⟨k, hk⟩ := exists_int_two_mul_degree o he ho hθ hθ1 hvs hv.2.1
    exact ⟨k, fun hd => ⟨e, he, v, hv, θ, ho, hvc, hvs, hθ, hθ1, hd, hk⟩⟩

/-- **The pairings at two basepoints.**  The classes of one generator at the basepoints `z` and `z'`
have pairings with a domain that differ by twice the difference of its values there. -/
theorem hasChernPairing_rebase {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {ι : S → Y} {a b : Fin (g + 1 - 1) → Circle → S} {z z' : S}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι)
    (h' : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z') ι) {p : Fin (g + 1 - 1) → S}
    (hp : SymmetricProductSpace.mk p ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {s s' : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι z) (ι ∘ p) s)
    (hs' : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι z') (ι ∘ p) s')
    {φ : Y → ℤ} {k : ℤ}
    (hk : HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) φ s k) :
    HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) φ s'
      (k + 2 * (φ (ι z) - φ (ι z'))) := by
  have hsp := h.isPointed.isHeegaardSplitting
  have : ConnectedSpace Y := hsp.connectedSpace
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses h (a := a) (b := b)
    fun _ _ => ⟨rfl, rfl⟩
  have hι := h.complexStructure
  have hinj := hι.isEmbedding.injective
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType S g 0 0 := Surface.isOfType_of_homeomorph_standard
    ((hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)).trans eS)
  have : ConnectedSpace S := hS.connectedSpace
  have : CompactSpace S := hS.compactSpace
  have hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ) := fun i =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (h.lower_isSmoothEmbedding i)).1
  have hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ) := fun i =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (h.upper_isSmoothEmbedding i)).1
  obtain ⟨-, -, -, -, θ, -, -, -, hθ, hθ1, hd, -⟩ := id hk
  -- the domain on the surface with its value at a point taken off
  have hP : ∀ w : S, Manifold3.IsPeriodicDomain univ (⋃ i, range (a i)) (⋃ i, range (b i)) {w}
      fun q => φ (ι q) - φ (ι w) := fun w => by
    have h1 := isPeriodicDomain_of_isDual hθ.continuous hθ1
      (Orientation.isDual_add_const hd (-φ (ι w))) (b := {ι w}) fun y hy => by
        rw [mem_singleton_iff.1 hy, add_neg_cancel]
    rw [← hι.range_eq, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp,
      ← image_singleton] at h1
    exact h1.comp hι.isEmbedding
  have key : ∀ w : S, IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι w) ι → ∀ t, IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (ι w) (ι ∘ p) t → ∃ K : ℤ,
        HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) φ t K ∧
        (K : ℚ) = eulerMeasure (range ∘ a) (range ∘ b) (fun q => φ (ι q) - φ (ι w)) +
          2 * pointMeasure (range ∘ a) (range ∘ b) (fun q => φ (ι q) - φ (ι w))
            (SymmetricProductSpace.mk p) := fun w hw t ht => by
    obtain ⟨⟨c, hc, hcp⟩, c', hc', hcp'⟩ := hp
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff c p).1 hcp
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff c' c).1 (hcp'.trans hcp.symm)
    have hcs : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι w) (ι ∘ c)
        t := by
      rw [show c = p ∘ π.symm from funext fun k => by simp [hπ]]
      exact SpinClass.isGeneratorSpinClass_comp_perm π.symm ht
    obtain ⟨v, hv, u, hu, hball, rfl⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hcs
    obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := g) hw.isPointed he ho
      hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab hsa hsb hv τ hc
      (fun k => by simpa [hτ] using hc' (τ k)) hu hball (hP w)
    refine ⟨K, hasChernPairing_congr hK (n := φ (ι w)) fun y hy => ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := hι.range_eq.ge hy.1
      rw [hinj.extend_apply, sub_add_cancel]
    · rw [hKe, ← hcp, IND.pointMeasure_mk]
  obtain ⟨K, hK, hKe⟩ := key z h s hs
  obtain ⟨K', hK', hKe'⟩ := key z' h' s' hs'
  obtain rfl := hasChernPairing_unique h.isPointed hk hK
  have hreg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ q ∈ R,
      (fun q => φ (ι q) - φ (ι z)) q = regionValue (fun q => φ (ι q) - φ (ι z)) R := by
    rintro _ ⟨r, hr, rfl⟩ q hq
    have hc := (hP z).1 r (compl_eq_univ_sdiff _ ▸ hr)
    rw [← compl_eq_univ_sdiff] at hc
    rw [regionValue, dif_pos ⟨q, hq⟩]
    exact (hc q hq).trans (hc _ (Nonempty.some_mem ⟨q, hq⟩)).symm
  have hcross : ∀ q ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk p),
      IsCrossing (range ∘ a) (range ∘ b) q := fun q hq =>
    let C : Cells.CurvePair S (g + 1 - 1) := ⟨fun c => if c then b else a,
      fun c => by cases c <;> assumption, hab⟩
    (Cells.CurvePair.isCrossing_iff C).2
      (Cells.CurvePair.mem_crossings_of_mem_points (P := C) hp hq)
  have he := eulerMeasure_add_const ha hb hab hsa hsb hreg (φ (ι z) - φ (ι z'))
  have hq := pointMeasure_add_const (fun q => φ (ι q) - φ (ι z)) (φ (ι z) - φ (ι z')) hcross
  simp only [sub_add_sub_cancel] at he hq
  rw [hS.eulerCharacteristic_eq_of_punctured] at he
  rw [he, hq] at hKe'
  convert hK' using 1
  have h2 : ((k + 2 * (φ (ι z) - φ (ι z')) : ℤ) : ℚ) = K' := by
    rw [hKe']
    push_cast
    linear_combination hKe
  exact_mod_cast h2

end FurtherProofs.ContactClass

end
