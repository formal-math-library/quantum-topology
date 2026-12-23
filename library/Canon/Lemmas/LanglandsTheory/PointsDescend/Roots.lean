import Canon.Lemmas.LanglandsTheory.PointsDescend.LinePairing
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RootedPointPush
import Mathlib.RingTheory.FiniteType

/-!
# Square roots on a descended chain descend

Let the chain of modifications of a chain with roots over an algebra `A` be the image of one over
an algebra of finite type inside `A`.  The lines of the runs, their squares and their products
descend to a larger algebra of finite type inside `A`, and the laws hold there as lines over it
embed into those over `A`.

## Main result

* `LanglandsTheory.exists_rootedChainPoint_descend`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Being pushed only depends on the morphism. -/
theorem isRunPushed_congr {P Q : ChainPoint.{u, w} X (hopfGroup k H)} {f g : ChainPoint.Hom P Q}
    (e : f = g) {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E) (h' : RootSet.IsComap g.operation D E)
    {a : P.RunDet D} {b : Q.RunDet E} (hab : ChainPoint.IsRunPushed f h a b) :
    ChainPoint.IsRunPushed g h' a b := by
  subst e
  exact hab

/-- **Roots on a descended chain descend.** -/
theorem exists_rootedChainPoint_descend
    (hinv : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hmul : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hcomp : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
          Q.IsRunComposite h' b₁ b₂ b₃)
    (A : RootedChainPoint.{u, w} k H X) {C : ChainPoint.{u, w} X (hopfGroup k H)}
    (f : ChainPoint.Hom C A.chain) [IsIso f.operation] (hC : Algebra.FiniteType k C.algebra) :
    ∃ (B : RootedChainPoint.{u, w} k H X) (m : B ⟶ A) (g : ChainPoint.Hom C B.chain)
      (hB : B.chain.operation = C.operation),
      Algebra.FiniteType k B.chain.algebra ∧
        Function.Injective (RootedChainPoint.Hom.chain m).map.hom ∧
        ChainPoint.Hom.comp g (RootedChainPoint.Hom.chain m) = f ∧
        g.operation = eqToHom hB.symm := by
  classical
  let o := f.operation
  let e : RootSet C.operation → RootSet A.chain.operation := RootSet.comap (inv o)
  have he : ∀ D, RootSet.IsComap o D (e D) := fun D => by
    have h : RootSet.IsComap (o ≫ inv o) (RootSet.comap o (e D)) D :=
      (RootSet.isComap_comap o (e D)).comp (RootSet.isComap_comap (inv o) D)
    rw [IsIso.hom_inv_id, RootSet.isComap_id_iff] at h
    exact Eq.mp (congrArg (fun D' => RootSet.IsComap o D' (e D)) h) (RootSet.isComap_comap o (e D))
  have hu : ∀ {D E}, RootSet.IsComap o D E → e D = E := fun {D E} h => by
    have h' := (RootSet.isComap_comap (inv o) D).comp h
    rwa [IsIso.inv_hom_id, RootSet.isComap_id_iff] at h'
  have hs : ∀ {D₁ D₂ D₃ : RootSet C.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      RootSet.IsSplit (e D₁) (e D₂) (e D₃) := fun h =>
    h.comap (RootSet.isComap_comap _ _) (RootSet.isComap_comap _ _) (RootSet.isComap_comap _ _)
  have : Finite (RootSet C.operation) :=
    Finite.of_injective RootSet.carrier fun _ _ h => RootSet.ext h
  let _ := Fintype.ofFinite (RootSet C.operation)
  have hrootA : ∀ E, Module.Invertible A.chain.algebra (A.root E) := A.invertible
  have hdetA := hinv A.chain
  have hdetC := hinv C
  -- generators over `A`
  choose T hT using fun D : RootSet C.operation =>
    (Module.Finite.fg_top : (⊤ : Submodule A.chain.algebra (A.root (e D))).FG)
  choose Z hZ using fun D : RootSet C.operation =>
    (Module.Finite.fg_top : (⊤ : Submodule C.algebra (C.RunDet D)).FG)
  choose p₀ hp₀ hp₀' using fun D => hpush f (he D)
  let U : ∀ D, Finset (A.chain.RunDet (e D)) := fun D => (Z D).image (p₀ D)
  have hU : ∀ D, Submodule.span A.chain.algebra (U D : Set (A.chain.RunDet (e D))) = ⊤ := fun D =>
    top_unique <| (hp₀ D).ge.trans <| Submodule.span_le.2 <| by
      rintro _ ⟨x, rfl⟩
      induction (hZ D).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem (p₀ D) hx)
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha
  choose sT hsT using fun D => Module.Invertible.exists_descend (T D) (T D) (hT D) (hT D)
  choose sQ hsQ using fun D => exists_finset_descend_pairing (A.square (e D))
    (A.square_bijective (e D)).surjective (T D) (T D) (U D) (hT D) (hT D) (hU D)
  have hsM₀ : ∀ p : {p : RootSet C.operation × RootSet C.operation × RootSet C.operation //
      RootSet.IsSplit p.1 p.2.1 p.2.2}, _ := fun p =>
    exists_finset_descend_pairing (A.mul (hs p.2)) (A.mul_bijective (hs p.2)).surjective
      (T p.1.1) (T p.1.2.1) (T p.1.2.2) (hT _) (hT _) (hT _)
  choose sM hsM using hsM₀
  obtain ⟨G, hG⟩ := hC.out
  let s : Finset A.chain.algebra := G.image f.map.hom ∪ Finset.univ.biUnion sT ∪
    Finset.univ.biUnion sQ ∪ Finset.univ.biUnion sM
  let S : Subalgebra k A.chain.algebra := Algebra.adjoin k (s : Set A.chain.algebra)
  have hGS : ∀ x, f.map.hom x ∈ S := fun x => by
    have hx : f.map.hom x ∈ (Algebra.adjoin k (G : Set C.algebra)).map f.map.hom :=
      ⟨x, hG ▸ Algebra.mem_top, rfl⟩
    rw [AlgHom.map_adjoin] at hx
    refine Algebra.adjoin_mono ?_ hx
    rintro _ ⟨y, hy, rfl⟩
    simp only [s, Finset.coe_union, Finset.coe_image]
    exact Or.inl (Or.inl (Or.inl ⟨y, hy, rfl⟩))
  let φ : C.algebra ⟶ CommAlgCat.of k S := CommAlgCat.ofHom (f.map.hom.codRestrict S hGS)
  let C' := LanglandsSpectral.ChainPoint.push C (𝟙 C.operation) φ
  let g : ChainPoint.Hom C C' := LanglandsSpectral.ChainPoint.toPush C (𝟙 C.operation) φ
  obtain ⟨χ, ⟨hχo, hχm, hχc⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor g f o
    (CommAlgCat.ofHom S.val) (Category.id_comp _) rfl
  let σ : C'.algebra →+* A.chain.algebra := χ.map.hom.toRingHom
  have hσval : ∀ x : S, σ x = (x : A.chain.algebra) := fun x => by
    show χ.map.hom x = _
    rw [hχm]
    rfl
  have hσ : Function.Injective σ := fun x y h => Subtype.ext ((hσval x).symm.trans
    (h.trans (hσval y)))
  have hmem : ∀ {x}, x ∈ s → x ∈ Set.range σ := fun {x} hx =>
    ⟨⟨x, Algebra.subset_adjoin hx⟩, hσval _⟩
  have heχ : ∀ D, RootSet.IsComap χ.operation D (e D) := fun D => hχo.symm ▸ he D
  have huχ : ∀ {D E}, RootSet.IsComap χ.operation D E → e D = E := fun h => hu (hχo ▸ h)
  -- the lines
  choose N₀ hN₁ hN₂ f₀ hN hf hfi hTf hTf' hTs hTs' using
    fun D : RootSet C'.operation => hsT D σ hσ fun x hx =>
    hmem (by
      simp only [s, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl (Or.inr ⟨D, Finset.mem_univ _, hx⟩)))
  let N : RootSet C'.operation → ModuleCat.{u} C'.algebra := fun D =>
    ModuleCat.of C'.algebra (N₀ D)
  have hNi : ∀ D, Module.Invertible C'.algebra (N D) := hN
  let i : ∀ D, N D →ₛₗ[σ] A.root (e D) := fun D =>
    { toFun := f₀ D, map_add' := (f₀ D).map_add, map_smul' := hf D }
  -- the relative determinants
  have hdet' : ∀ D : RootSet C'.operation, Module.Invertible C'.algebra (C'.RunDet D) := hinv C'
  choose p hp hp' using fun D => hpush χ (heχ D)
  choose pg hpg hpg' using fun D : RootSet C.operation =>
    hpush g (D := D) (E := D) (RootSet.isComap_id_iff.2 rfl)
  have hpi : ∀ D, Function.Injective (p D) := fun D => Module.Invertible.injective_of_semilinear hσ
    (p D).toAddMonoidHom (p D).map_smulₛₗ (hp D)
  have hp₀pg : ∀ D z, p₀ D z = p D (pg D z) := fun D z => ((hp₀' D z _).1
    (isRunPushed_congr hχc ((RootSet.isComap_id_iff.2 rfl).comp (heχ D)) (he D)
      (LanglandsSpectral.isRunPushed_comp g χ _ (heχ D) _ ((hpg' D z _).2 rfl)
        ((hp' D _ _).2 rfl)))).symm
  have hUp : ∀ D, (U D : Set (A.chain.RunDet (e D))) ⊆ Set.range (p D) := fun D x hx => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨pg D z, (hp₀pg D z).symm⟩
  have hUs : ∀ D, Submodule.span C'.algebra (p D ⁻¹' (U D : Set (A.chain.RunDet (e D)))) = ⊤ :=
      fun D => top_unique <| (hpg D).ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨x, rfl⟩
    induction (hZ D).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span (show p D (pg D x) ∈ (U D : Set (A.chain.RunDet (e D))) from
        (congrArg (· ∈ (U D : Set (A.chain.RunDet (e D)))) (hp₀pg D x)).mp
          (Finset.mem_image_of_mem (p₀ D) hx))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha
  -- squares and products
  choose sq hsqb hsq using fun D : RootSet C'.operation =>
    have : Module.Invertible C'.algebra (C'.RunDet D) := hdet' D
    hsQ D σ hσ
    (fun x hx => hmem (by
      simp only [s, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨D, Finset.mem_univ _, hx⟩)))
    (i D) (i D) (p D) (hTf D) (hTf D) (hUp D) (hTs D) (hTs D) (hUs D)
  choose μ hμb hμ using fun {D₁ D₂ D₃ : RootSet C'.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) => hsM ⟨(D₁, D₂, D₃), h⟩ σ hσ
    (fun x hx => hmem (by
      simp only [s, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨_, Finset.mem_univ _, hx⟩))
    (i D₁) (i D₂) (i D₃) (hTf _) (hTf _) (hTf _) (hTs _) (hTs _) (hTs _)
  let B : RootedChainPoint.{u, w} k H X :=
    { chain := C'
      root := N
      invertible := hNi
      square := sq
      square_bijective := hsqb
      mul := fun h => μ h
      mul_bijective := fun h => hμb h
      square_mul := fun {D₁ D₂ D₃} h => by
        obtain ⟨cB, hcB⟩ := hmul C' h
        obtain ⟨cA, hcA⟩ := hmul A.chain (hs h)
        intro x₁ y₁ x₂ y₂
        refine (hcB _ _ _).2 (hpi D₃ ?_)
        have h₁ := (hcA _ _ _).1 (hcomp χ (heχ D₁) (heχ D₂) (heχ D₃) h (hs h)
          ((hp' D₁ (sq D₁ (x₁ ⊗ₜ y₁)) _).2 rfl) ((hp' D₂ (sq D₂ (x₂ ⊗ₜ y₂)) _).2 rfl)
          ((hp' D₃ _ _).2 rfl) ((hcB _ _ _).2 rfl))
        erw [h₁, hsq, hsq, hsq, hμ h, hμ h]
        exact (hcA _ _ _).1 (A.square_mul (hs h) _ _ _ _)
      mul_mul := fun h₁₂ h h₂₃ h' x y z => hfi _ (by
        show i _ _ = i _ _
        erw [hμ, hμ, hμ, hμ]
        exact A.mul_mul (hs h₁₂) (hs h) (hs h₂₃) (hs h') _ _ _)
      mul_swap := fun h h' x y => hfi _ (by
        show i _ _ = i _ _
        erw [hμ, hμ]
        exact A.mul_swap (hs h) (hs h') _ _) }
  let m : B ⟶ A :=
    { chain := χ
      root := fun {D E} h => (A.rootCast (huχ h)).comp (i D)
      span_root := fun {D E} h => by
        obtain rfl := huχ h
        exact top_unique ((hT D).ge.trans (Submodule.span_mono fun x hx => hTf D hx))
      root_square := fun {D E} h => by
        obtain rfl := huχ h
        intro x y
        exact (hp' D _ _).2 (hsq D x y).symm
      root_mul := fun {D₁ D₂ D₃ E₁ E₂ E₃} e₁ e₂ e₃ h h' x y => by
        obtain rfl := huχ e₁
        obtain rfl := huχ e₂
        obtain rfl := huχ e₃
        exact hμ h x y }
  exact ⟨B, m, g, rfl, (Subalgebra.fg_iff_finiteType S).mp ⟨s, rfl⟩, hσ, hχc, rfl⟩

end LanglandsTheory
