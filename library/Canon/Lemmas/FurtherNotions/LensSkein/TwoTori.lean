/-
The skein module of a union of two solid tori as a quotient of the skein algebra of the torus.
-/
import Canon.Lemmas.Skein.CoreComplement.TwoCircles
import Canon.Lemmas.Skein.LensSpace.CableTriangular
import Canon.Lemmas.Skein.LensSpace.CoreCircles
import Canon.Lemmas.FurtherNotions.LensSkein.TorusFlip
import Canon.Lemmas.Skein.LensSpace.ShellCollar

/-!
# The skein module of a union of two solid tori

Let an oriented 3-manifold `M` be the union of two open solid tori, each of them the complement of
the core of the other, which are glued along the thickened torus by the map of an integer matrix
of determinant `-1` (`FurtherNotions.IsTorusGluing`).  Every link in `M` moves into the thickened torus
between the two cores, so the Kauffman bracket skein module of `M` is a quotient of the skein
algebra of the torus.

## Main definitions and results

* `FurtherNotions.IsTorusGluing`: the union of two solid tori.
* `FurtherNotions.IsTorusGluing.symm`: the two solid tori exchanged.
* `FurtherNotions.IsTorusGluing.surjective_and_ker_map_shell`: the quotient.
-/

open Set Function TopologicalSpace Skein Skein.Lens
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The core of an open solid torus in a 3-manifold is a tubed circle. -/
theorem isTubedCircle_core (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {i : (Circle × ℝ) × ℝ → M} (hi : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ i)
    (hi' : Injective i) (ho : (thickenedOrientation annulusOrientation).Preserves o i) [T2Space M] :
    IsTubedCircle I (i '' {x | x.1.2 = 0 ∧ x.2 = 0}) := by
  have h := (isLatticeCover_tubeCover hi hi' ho).isTubedCircle o hE
  rw [← range_tubeCover_axis]
  convert h using 1
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, by simp, rfl⟩) ?_
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  refine ⟨p 0, congrArg _ ?_⟩
  ext j
  fin_cases j <;> simp [h1, h2]

/-- The oriented manifold `M` is the union of two open solid tori `i₁` and `i₂`, each of them the
complement of the core of the other, and the point `w` of the thickened torus around the first core
is the point `torusFlip a p b q w` of the thickened torus around the second. -/
structure IsTorusGluing (o : Manifold.Orientation I M) (i₁ i₂ : (Circle × ℝ) × ℝ → M)
    (a b p q : ℤ) : Prop where
  /-- The matrix has determinant `-1`. -/
  det : a * q - b * p = -1
  /-- The first solid torus is smooth. -/
  contMDiff₁ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ i₁
  /-- The first solid torus is embedded. -/
  injective₁ : Injective i₁
  /-- The first solid torus preserves orientation. -/
  preserves₁ : (thickenedOrientation annulusOrientation).Preserves o i₁
  /-- The second solid torus is smooth. -/
  contMDiff₂ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ i₂
  /-- The second solid torus is embedded. -/
  injective₂ : Injective i₂
  /-- The second solid torus preserves orientation. -/
  preserves₂ : (thickenedOrientation annulusOrientation).Preserves o i₂
  /-- The thickened tori around the cores are glued by the matrix. -/
  glue : ∀ w, i₁ (shell w) = i₂ (shell (torusFlip a p b q w))
  /-- The first solid torus is the complement of the core of the second. -/
  range₁ : range i₁ = (i₂ '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ
  /-- The second solid torus is the complement of the core of the first. -/
  range₂ : range i₂ = (i₁ '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ

namespace IsTorusGluing

variable {o : Manifold.Orientation I M} {i₁ i₂ : (Circle × ℝ) × ℝ → M} {a b p q : ℤ}

/-- The points of the two solid tori that are glued. -/
theorem eq_iff (h : IsTorusGluing o i₁ i₂ a b p q) {x y : (Circle × ℝ) × ℝ} :
    i₁ x = i₂ y ↔ ∃ w, shell w = x ∧ shell (torusFlip a p b q w) = y := by
  constructor
  · intro hxy
    have h1 : x ∈ range shell := by
      rw [range_shell]
      intro h0
      have h2 : i₂ y ∈ range i₂ := mem_range_self y
      rw [← hxy, h.range₂] at h2
      exact h2 ⟨x, ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩, rfl⟩
    obtain ⟨w, rfl⟩ := h1
    exact ⟨w, rfl, h.injective₂ ((h.glue w).symm.trans hxy)⟩
  · rintro ⟨w, rfl, rfl⟩
    exact h.glue w

/-- With the two solid tori exchanged, the gluing matrix becomes the inverse matrix. -/
theorem symm (h : IsTorusGluing o i₁ i₂ a b p q) : IsTorusGluing o i₂ i₁ (-q) b p (-a) where
  det := by linarith [h.det]
  contMDiff₁ := h.contMDiff₂
  injective₁ := h.injective₂
  preserves₁ := h.preserves₂
  contMDiff₂ := h.contMDiff₁
  injective₂ := h.injective₁
  preserves₂ := h.preserves₁
  glue w := by rw [h.glue, torusFlip_torusFlip' h.det]
  range₁ := h.range₂
  range₂ := h.range₁

/-- The thickened torus around the core of the first solid torus preserves orientation. -/
theorem preserves_comp_shell (h : IsTorusGluing o i₁ i₂ a b p q) :
    (thickenedOrientation Surface.torusOrientation).Preserves o (i₁ ∘ shell) := fun x =>
  (h.preserves₁ _).comp (preserves_shell x) (h.contMDiff₁.mdifferentiableAt (by simp))
    (contMDiff_shell.mdifferentiableAt (by simp))

/-- The second embedding of the thickened torus in the second solid torus is smooth. -/
theorem _root_.FurtherNotions.contMDiff_shell_torusFlip (a b c d : ℤ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (shell ∘ torusFlip a b c d) :=
  contMDiff_shell.comp (contMDiff_torusFlip a b c d)

/-- The second embedding of the thickened torus in the second solid torus preserves orientation. -/
theorem _root_.FurtherNotions.preserves_shell_torusFlip {a b c d : ℤ} (h : a * d - c * b = -1) :
    (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation annulusOrientation) (shell ∘ torusFlip a b c d) := fun x =>
  (preserves_shell _).comp (preserves_torusFlip h x) (contMDiff_shell.mdifferentiableAt (by simp))
    ((contMDiff_torusFlip a b c d).mdifferentiableAt (by simp))

variable (R : Type*) [CommRing R] (A : Rˣ) [T2Space M] [SigmaCompactSpace M]

/-- **The thickened torus in a union of two solid tori.**  The inclusion of the thickened torus
induces a surjection of skein modules, and the kernel is the sum of the kernels of the maps to the
skein modules of the two solid tori. -/
theorem surjective_and_ker_map_shell (h : IsTorusGluing o i₁ i₂ a b p q)
    (hE : Module.finrank ℝ E = 3) :
    Surjective (SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
        (i₁ ∘ shell)) ∧
      LinearMap.ker (SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
          (i₁ ∘ shell)) =
        LinearMap.ker (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A shell) ⊔
        LinearMap.ker (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A shell ∘ₗ skeinFlip R A a p b q) := by
  have ht₁ := isTubedCircle_core o hE h.contMDiff₁ h.injective₁ h.preserves₁
  have ht₂ := isTubedCircle_core o hE h.contMDiff₂ h.injective₂ h.preserves₂
  set c₁ := i₁ '' {x | x.1.2 = 0 ∧ x.2 = 0} with hc₁'
  set c₂ := i₂ '' {x | x.1.2 = 0 ∧ x.2 = 0} with hc₂'
  let W : Opens M :=
    ⟨(c₁ ∪ c₂)ᶜ, (ht₁.isCompact.isClosed.union ht₂.isCompact.isClosed).isOpen_compl⟩
  let U₁ : Opens M := ⟨c₂ᶜ, ht₂.isCompact.isClosed.isOpen_compl⟩
  let U₂ : Opens M := ⟨c₁ᶜ, ht₁.isCompact.isClosed.isOpen_compl⟩
  have hWU₁ : W ≤ U₁ := fun x hx hB => hx (Or.inr hB)
  have hWU₂ : W ≤ U₂ := fun x hx hA => hx (Or.inl hA)
  have hdis : Disjoint c₁ c₂ := disjoint_left.2 fun x hx => by
    have : x ∈ range i₁ := image_subset_range _ _ hx
    rwa [h.range₁] at this
  obtain ⟨hsurj, hker⟩ := SkeinModule.surjective_and_ker_map_val_compl_circles (R := R) (A := A)
    (W := W) (U₁ := U₁) (U₂ := U₂) o hE ht₁ ht₂ hdis rfl rfl rfl hWU₁ hWU₂
  have hW : range (i₁ ∘ shell) = W := by
    have h0 : {x : (Circle × ℝ) × ℝ | (x.1.2, x.2) ≠ (0, 0)} = {x | x.1.2 = 0 ∧ x.2 = 0}ᶜ := by
      ext x
      simp
    rw [range_comp, range_shell, h0, image_compl_eq_range_sdiff_image h.injective₁, h.range₁,
      ← hc₁', sdiff_eq_compl_inter, ← compl_union]
    rfl
  have key := SkeinModule.surjective_and_ker_map_of_charts (R := R) (A := A)
    (h.contMDiff₁.comp contMDiff_shell) (h.injective₁.comp injective_shell) h.preserves_comp_shell
    h.contMDiff₁ h.injective₁ h.preserves₁ h.contMDiff₂ h.injective₂ h.preserves₂
    contMDiff_shell preserves_shell (contMDiff_shell_torusFlip a p b q)
    (preserves_shell_torusFlip h.det) (fun _ => rfl) (fun w => (h.glue w).symm)
    (W := W) (U₁ := U₁) (U₂ := U₂) hW h.range₁ h.range₂ hWU₁ hWU₂ hsurj hker
  rwa [SkeinModule.map_comp contMDiff_shell injective_shell preserves_shell
    (contMDiff_torusFlip a p b q) (injective_torusFlip h.det) (preserves_torusFlip h.det)] at key

end IsTorusGluing

end FurtherNotions
