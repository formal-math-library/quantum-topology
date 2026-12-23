/-
Composition as the reduction of a product.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeUnique
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Reduction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product

/-!
# Composition as reduction

The reduction of a product along the middle factors is the composite of Hamiltonian schemes: a class
invariant modulo the moment ideal has an invariant representative by averaging, and the bracket of
two such classes does not depend on the representatives as the moment ideal is closed under the
bracket.

## Main results

* `FurtherTheory.GinzburgKazhdan.isComposite_split_iff`: composites are reductions of products.
-/

noncomputable section

open TensorProduct RightComodule
open GarsideBaxter.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α γ κ : Type}

/-- The composite of Hamiltonian schemes is the reduction of the scheme-theoretic zero fibre. -/
theorem isComposite_iff {ι κ μ : Type} {a : ι → ComplexAlgebraicGroup}
    {b : κ → ComplexAlgebraicGroup} {c : μ → ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (Sum.elim a b)} {Y : HamiltonianAlgebra (Sum.elim b c)}
    {Z : HamiltonianAlgebra (Sum.elim a c)} :
    X.IsComposite Y Z ↔
      HamiltonianAlgebra.IsCompositeAt X Y Z (HamiltonianAlgebra.momentIdeal X Y) := by
  unfold HamiltonianAlgebra.IsComposite
  exact Iff.rfl

/-- A reduction of a product along the middle factors is the composite. -/
theorem IsReduction.isComposite [Finite κ] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    {X : HamiltonianAlgebra fun _ : α ⊕ κ ↦ G} {Y : HamiltonianAlgebra fun _ : κ ⊕ γ ↦ G}
    {Z : HamiltonianAlgebra fun _ : α ⊕ γ ↦ G}
    (hZ : IsReduction (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
      (Sum.map Sum.inl Sum.inr) Z) :
    HamiltonianAlgebra.IsComposite X.split Y.split Z.split := by
  let i : κ → (α ⊕ κ) ⊕ (κ ⊕ γ) := Sum.inl ∘ Sum.inr
  let j : κ → (α ⊕ κ) ⊕ (κ ⊕ γ) := Sum.inr ∘ Sum.inl
  have hij : Function.Injective (Sum.elim i j) := by
    rintro (a | a) (b | b) h <;> simp [i, j] at h ⊢ <;> exact h
  obtain ⟨π, hπ⟩ := hZ
  obtain ⟨R, hR₁, hR₂, hR₃, hR₄⟩ := exists_pairAveraging (X := prod X Y) hμ hij
  let J : Ideal (prod X Y).carrier := pairIdeal (prod X Y) i j
  have hJ : HamiltonianAlgebra.momentIdeal X.split Y.split = J := by
    refine congrArg Ideal.span (Set.ext fun z ↦ ⟨?_, ?_⟩)
    · rintro ⟨⟨k, ξ⟩, rfl⟩
      exact ⟨(k, ξ), congrArg₂ (· + ·) (prod_comoment_inl _ ξ) (prod_comoment_inr _ ξ)⟩
    · rintro ⟨⟨k, ξ⟩, rfl⟩
      exact ⟨⟨k, ξ⟩, (congrArg₂ (· + ·) (prod_comoment_inl _ ξ) (prod_comoment_inr _ ξ)).symm⟩
  have hact : ∀ k g (z : (prod X Y).carrier),
      HamiltonianAlgebra.diagonalAct X.split Y.split k g z = pairAct (prod X Y) i j k g z := by
    intro k g z
    show Algebra.TensorProduct.map ((X.action (.inr k)).act g) ((Y.action (.inl k)).act g) z =
      ((prod X Y).action (.inl (.inr k))).act g (((prod X Y).action (.inr (.inl k))).act g z)
    rw [prod_act_inl, prod_act_inr]
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u v ↦ rfl :
      Algebra.TensorProduct.map ((X.action (.inr k)).act g) ((Y.action (.inl k)).act g) =
        (Algebra.TensorProduct.map ((X.action (.inr k)).act g) (AlgHom.id ℂ Y.carrier)).comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action (.inl k)).act g))) z
  let S := pairInvariants (prod X Y) i j
  let M : Subalgebra ℂ (prod X Y).carrier := HamiltonianAlgebra.invariantsModulo X.split Y.split
    (HamiltonianAlgebra.momentIdeal X.split Y.split)
  have hM : ∀ z, z ∈ M ↔ ∀ k g, pairAct (prod X Y) i j k g z - z ∈ J := fun z ↦
    forall_congr' fun k ↦ forall_congr' fun g ↦ by
      rw [← hJ, ← hact]
      exact Iff.rfl
  have hle : ∀ z ∈ S, z ∈ M := fun z hz ↦ (hM z).mpr fun k g ↦ by
    rw [mem_pairInvariants.mp hz k g, sub_self]
    exact Submodule.zero_mem _
  have hsub : ∀ z : M, R z - z ∈ J := fun z ↦
    hR₄ (J.restrictScalars ℂ) (fun k g y hy ↦ pairAct_mem_pairIdeal hij k g hy) z
      ((hM z.1).mp z.2)
  have hπR : ∀ (z : M) (s : S), (s : (prod X Y).carrier) - z.1 ∈ J →
      π ⟨R z, hR₁ _⟩ = π s := fun z s hs ↦ by
    rw [← sub_eq_zero, ← map_sub]
    refine (hπ.isInvariantQuotient.2 _).mpr ?_
    simpa using sub_mem (hsub z) hs
  let σ : M →ₐ[ℂ] Z.carrier :=
    AlgHom.ofLinearMap (π.toLinearMap ∘ₗ (R ∘ₗ M.val.toLinearMap).codRestrict
        (Subalgebra.toSubmodule S) fun z ↦ hR₁ _)
      ((hπR 1 1 (by simp)).trans (map_one π)) fun z w ↦ by
        refine (hπR (z * w) (⟨R z, hR₁ _⟩ * ⟨R w, hR₁ _⟩) ?_).trans (map_mul π _ _)
        simpa [show R z * R w - (z : (prod X Y).carrier) * w =
          R z * (R w - w) + w * (R z - z) by ring] using
            add_mem (J.mul_mem_left (R z) (hsub w))
              (J.mul_mem_left (w : (prod X Y).carrier) (hsub z))
  have hσ : ∀ z : M, σ z = π ⟨R z, hR₁ _⟩ := fun z ↦ rfl
  have hσs : ∀ (s : S) (hs : (s : (prod X Y).carrier) ∈ M), σ ⟨s, hs⟩ = π s := fun s hs ↦
    hπR ⟨s, hs⟩ s (by simp)
  have key : ∀ (w : (prod X Y).carrier) (r : S), (r : (prod X Y).carrier) - w ∈ J →
      ∃ q : M, (q : (prod X Y).carrier) = w ∧ σ q = π r := fun w r hr ↦ by
    have hw : w ∈ M := (hM w).mpr fun k g ↦ by
      have h := pairAct_mem_pairIdeal hij k g hr
      rw [map_sub, mem_pairInvariants.mp r.2 k g] at h
      simpa using sub_mem hr h
    exact ⟨⟨w, hw⟩, rfl, hπR ⟨w, hw⟩ r hr⟩
  have hbr : ∀ z w : M, ∀ r : S, (r : (prod X Y).carrier) = (prod X Y).poisson.bracket (R z) (R w) →
      (r : (prod X Y).carrier) - (prod X Y).poisson.bracket z.1 w.1 ∈ J := fun z w r hr ↦ by
    rw [hr, show (prod X Y).poisson.bracket (R z) (R w) - (prod X Y).poisson.bracket z.1 w.1 =
      (prod X Y).poisson.bracket (R z) (R w - w) - (prod X Y).poisson.bracket (R w) (R z - z) +
        (prod X Y).poisson.bracket (R w - w) (R z - z) by
      simp only [map_sub, LinearMap.sub_apply, (prod X Y).poisson.bracket_swap w.1 (R z),
        (prod X Y).poisson.bracket_swap w.1 z.1]; abel]
    exact add_mem (sub_mem (bracket_mem_pairIdeal hij (hR₁ _) (hsub w))
      (bracket_mem_pairIdeal hij (hR₁ _) (hsub z)))
        (bracket_mem_pairIdeal_of_mem hij (hsub w) (hsub z))
  have h₁ : Function.Surjective σ := fun u ↦ by
    obtain ⟨s, rfl⟩ := hπ.isInvariantQuotient.1 u
    exact ⟨⟨s, hle s s.2⟩, hσs s _⟩
  have h₂ : ∀ z : M, σ z = 0 ↔ (z : (prod X Y).carrier) ∈ J := fun z ↦ by
    rw [hσ, hπ.isInvariantQuotient.2]
    exact ⟨fun h ↦ by simpa using sub_mem h (hsub z), fun h ↦ by simpa using add_mem h (hsub z)⟩
  have h₃ : ∀ z w : M, ∃ r : M, (r : (prod X Y).carrier) = (prod X Y).poisson.bracket z.1 w.1 ∧
      σ r = Z.poisson.bracket (σ z) (σ w) := fun z w ↦ by
    obtain ⟨r, hr, hr'⟩ := hπ.bracket ⟨R z, hR₁ _⟩ ⟨R w, hR₁ _⟩
    obtain ⟨q, hq, hq'⟩ := key _ r (hbr z w r hr)
    exact ⟨q, hq, hq'.trans hr'⟩
  have h₄ : ∀ b g (z : M), ∃ r : M, (r : (prod X Y).carrier) =
      ((prod X Y).action (Sum.map Sum.inl Sum.inr b)).act g z.1 ∧
        σ r = (Z.action b).act g (σ z) := fun b g z ↦ by
    obtain ⟨r, hr, hr'⟩ := hπ.act b g ⟨R z, hR₁ _⟩
    obtain ⟨q, hq, hq'⟩ := key
      (((prod X Y).action (Sum.map Sum.inl Sum.inr b)).act g z.1) r (by
        rw [hr, ← map_sub]
        exact act_mem_pairIdeal (fun k ↦ by cases b <;> simp [i, j]) g (hsub z))
    exact ⟨q, hq, hq'.trans hr'⟩
  have h₅ : ∀ b ξ, ∃ r : M, (r : (prod X Y).carrier) =
      ((prod X Y).action (Sum.map Sum.inl Sum.inr b)).comoment ξ ∧
        σ r = (Z.action b).comoment ξ := fun b ξ ↦ by
    obtain ⟨r, hr, hr'⟩ := hπ.comoment b ξ
    exact ⟨⟨r, hle r r.2⟩, hr, (hσs r _).trans hr'⟩
  refine isComposite_iff.2
      ⟨σ, h₁, fun z ↦ (h₂ z).trans (iff_of_eq (congrArg (_ ∈ ·) hJ.symm)), h₃,
    fun a g z ↦ ?_, fun c g z ↦ ?_, fun a ξ ↦ ?_, fun c ξ ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := h₄ (.inl a) g z
    exact ⟨r, hr.trans (DFunLike.congr_fun (prod_act_inl (Sum.inl a) g) _), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := h₄ (.inr c) g z
    exact ⟨r, hr.trans (DFunLike.congr_fun (prod_act_inr (Sum.inr c) g) _), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := h₅ (.inl a) ξ
    exact ⟨r, hr.trans (prod_comoment_inl _ ξ), hr'⟩
  · obtain ⟨r, hr, hr'⟩ := h₅ (.inr c) ξ
    exact ⟨r, hr.trans (prod_comoment_inr _ ξ), hr'⟩

/-- Composites are the reductions of products along the middle factors. -/
theorem isComposite_split_iff [Finite κ] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    {X : HamiltonianAlgebra fun _ : α ⊕ κ ↦ G} {Y : HamiltonianAlgebra fun _ : κ ⊕ γ ↦ G}
    {Z : HamiltonianAlgebra fun _ : α ⊕ γ ↦ G} :
    HamiltonianAlgebra.IsComposite X.split Y.split Z.split ↔
      IsReduction (prod X Y) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)
        (Sum.map Sum.inl Sum.inr) Z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isComposite hμ⟩
  obtain ⟨Z', hZ'⟩ := exists_isReduction (X := prod X Y) (i := Sum.inl ∘ Sum.inr)
    (j := Sum.inr ∘ Sum.inl) (e := Sum.map (Sum.inl : α → α ⊕ κ) (Sum.inr : γ → κ ⊕ γ)) (by
      rintro ((a | a) | a | a) ((b | b) | b | b) hab <;> simp_all)
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 <|
    (hZ'.isComposite hμ).isomorphic (isomorphic_refl _) (isomorphic_refl _) h
  refine hZ'.of_isomorphic (isomorphic_iff.2 ⟨f, hf, ?_, ?_⟩)
  · rintro (a | c)
    exacts [hact (.inl a), hact (.inr c)]
  · rintro (a | c)
    exacts [hmom (.inl a), hmom (.inr c)]

end FurtherTheory.GinzburgKazhdan
