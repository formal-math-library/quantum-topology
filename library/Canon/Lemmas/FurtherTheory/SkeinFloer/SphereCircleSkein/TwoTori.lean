/-
The skein module of a three-manifold that is the union of two open solid tori.
-/
import Canon.Lemmas.Skein.CoreComplement.TwoCircles
import Canon.Lemmas.Skein.LensSpace.Assembly
import Canon.Lemmas.Skein.LensSpace.CableTriangular
import Canon.Lemmas.Skein.LensSpace.CoreCircles
import Canon.Lemmas.Skein.LensSpace.Gluing

/-!
# The skein module of a union of two open solid tori

Let an oriented three-manifold be covered by two charts of the open solid torus, each onto the
complement of the core of the other, which differ on the common thickened torus by the gluing map
of an integer matrix of determinant `-1`.  Then its skein module is the tensor product of Frohman
and Gelca.  The lens spaces are the case in which the meridians are different; here they may agree.

## Main results

* `FurtherTheory.SkeinFloer.nonempty_lensSkein_linearEquiv_of_solidTori`
-/

open Function Set Skein Skein.Lens Skein.QuantumTorus TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The core of a chart of the open solid torus is a tubed circle. -/
theorem isTubedCircle_core (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {T : (Circle × ℝ) × ℝ → M} (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T)
    (hTinj : Injective T) (hTo : (thickenedOrientation annulusOrientation).Preserves o T) :
    IsTubedCircle I (T '' {x | x.1.2 = 0 ∧ x.2 = 0}) := by
  have h := (isLatticeCover_tubeCover hT hTinj hTo).isTubedCircle o hE
  rw [← range_tubeCover_axis]
  convert h using 1
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, by simp, rfl⟩) ?_
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  refine ⟨p 0, congrArg _ ?_⟩
  ext j
  fin_cases j <;> simp [h1, h2]

/-- **The skein module of a union of two open solid tori.** -/
theorem nonempty_lensSkein_linearEquiv_of_solidTori (R : Type*) [CommRing R] (A : Rˣ)
    [SigmaCompactSpace M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {T₁ T₂ : (Circle × ℝ) × ℝ → M}
    (h₁ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T₁) (h₁i : Injective T₁)
    (h₁o : (thickenedOrientation annulusOrientation).Preserves o T₁)
    (h₂ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T₂) (h₂i : Injective T₂)
    (h₂o : (thickenedOrientation annulusOrientation).Preserves o T₂)
    {a b q : ℤ} {p : ℕ} (hdet : a * q - b * p = -1)
    (hglue : ∀ x, T₂ (shell (gluing (-q) b p (-a) x)) = T₁ (shell x))
    (hc₁ : range T₁ = (T₂ '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ)
    (hc₂ : range T₂ = (T₁ '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ) :
    Nonempty (LensSkein R A a b p q ≃ₗ[R] SkeinModule o R A) := by
  have hdet' : -q * -a - b * p = -1 := by linarith
  have hcl : ∀ {T : (Circle × ℝ) × ℝ → M}, IsTubedCircle I (T '' {x | x.1.2 = 0 ∧ x.2 = 0}) →
      IsClosed (T '' {x | x.1.2 = 0 ∧ x.2 = 0}) := fun h => h.isCompact.isClosed
  have ht₁ := isTubedCircle_core o hE h₁ h₁i h₁o
  have ht₂ := isTubedCircle_core o hE h₂ h₂i h₂o
  set c₁ := T₁ '' {x | x.1.2 = 0 ∧ x.2 = 0} with hc₁'
  set c₂ := T₂ '' {x | x.1.2 = 0 ∧ x.2 = 0} with hc₂'
  -- the complements of the cores
  let W : Opens M := ⟨(c₁ ∪ c₂)ᶜ, ((hcl ht₁).union (hcl ht₂)).isOpen_compl⟩
  let U₁ : Opens M := ⟨c₂ᶜ, (hcl ht₂).isOpen_compl⟩
  let U₂ : Opens M := ⟨c₁ᶜ, (hcl ht₁).isOpen_compl⟩
  have hWU₁ : W ≤ U₁ := fun x hx hB => hx (Or.inr hB)
  have hWU₂ : W ≤ U₂ := fun x hx hA => hx (Or.inl hA)
  have hdis : Disjoint c₁ c₂ := disjoint_left.2 fun x hx => by
    have : x ∈ range T₁ := image_subset_range _ _ hx
    rwa [hc₁] at this
  obtain ⟨hsurj, hker⟩ := SkeinModule.surjective_and_ker_map_val_compl_circles (R := R) (A := A)
    (W := W) (U₁ := U₁) (U₂ := U₂) o hE ht₁ ht₂ hdis rfl rfl rfl hWU₁ hWU₂
  have hW : range (T₁ ∘ shell) = W := by
    have h0 : {x : (Circle × ℝ) × ℝ | (x.1.2, x.2) ≠ (0, 0)} = {x | x.1.2 = 0 ∧ x.2 = 0}ᶜ := by
      ext x
      simp
    rw [range_comp, range_shell, h0, image_compl_eq_range_sdiff_image h₁i, hc₁, ← hc₁',
      sdiff_eq_compl_inter, ← compl_union]
    rfl
  have hs₂ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (shell ∘ gluing (-q) b p (-a)) := contMDiff_shell.comp (contMDiff_gluing _ _ _ _)
  have hs₂o : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation annulusOrientation) (shell ∘ gluing (-q) b p (-a)) := fun x =>
    (preserves_shell _).comp (preserves_gluing hdet' x)
      (contMDiff_shell.mdifferentiableAt (by simp))
      ((contMDiff_gluing _ _ _ _).mdifferentiableAt (by simp))
  have hjo : (thickenedOrientation Surface.torusOrientation).Preserves o (T₁ ∘ shell) := fun x =>
    (h₁o _).comp (preserves_shell x) (h₁.mdifferentiableAt (by simp))
      (contMDiff_shell.mdifferentiableAt (by simp))
  obtain ⟨hΦ, hkerΦ⟩ := SkeinModule.surjective_and_ker_map_of_charts (R := R) (A := A)
    (h₁.comp contMDiff_shell) (h₁i.comp injective_shell) hjo h₁ h₁i h₁o h₂ h₂i h₂o
    contMDiff_shell preserves_shell hs₂ hs₂o (fun _ => rfl) hglue
    (W := W) (U₁ := U₁) (U₂ := U₂) hW hc₁ hc₂ hWU₁ hWU₂ hsurj hker
  rw [SkeinModule.map_comp contMDiff_shell injective_shell preserves_shell
    (contMDiff_gluing _ _ _ _) (injective_gluing hdet') (preserves_gluing hdet')] at hkerΦ
  obtain ⟨⟨Υ, ⟨-, hΥ⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  obtain ⟨e, -⟩ := exists_lensSkein_linearEquiv_of_torus R A Υ hΥ hdet
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (T₁ ∘ shell)) hΦ
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation annulusOrientation) R A shell)
    (map_shell_eq_zero_iff R A Υ hΥ)
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation Surface.torusOrientation) R A (gluing (-q) b p (-a)))
    (by
      have h1 := map_gluing_algebraMap R A hdet' 1
      rwa [map_one] at h1)
    (map_gluing_torusThreaded R A hdet') hkerΦ
  exact ⟨e⟩

end FurtherTheory.SkeinFloer

end
