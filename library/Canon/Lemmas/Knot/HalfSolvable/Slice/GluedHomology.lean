/-
The homology of a contractible piece glued to a product with the circle.
-/
import Canon.Lemmas.SingularHomology.ContractiblePiece
import Canon.Lemmas.SingularHomology.ProductCircleFirst
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# The homology of `B⁴ ∪ (H × S¹)`

A space is covered by a contractible piece and by `H × S¹`, meeting in a collared seam `C × J`
which lies in `H × S¹` by `c × j`, where `J` is contractible and `c : C → H` is onto on the first
homology.  Then the circle carries the first homology; if the homology of `C` and `H` is that of
a cut surface and a handlebody of genus `g` and `H₂(H × S¹)` is free of rank `g`, the second
homology is free of rank `2g`.  The space is orientable when `H × S¹` is and the seam lies in its
boundary.

## Main results

* `Knot.HalfSolvable.pathConnectedSpace_glued`, `bijective_circle_glued`, `homology_two_glued`,
  `nonempty_orientation_glued`.
-/

open CategoryTheory AlgebraicTopology SingularHomology Function Set Topology

noncomputable section

namespace Knot.HalfSolvable

/-- An extension of a finite free module by a finite free module is finite free. -/
private theorem nonempty_linearEquiv_of_ker_range {R A B : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (δ : B →ₗ[R] A) {ι κ : Type*} [Finite ι]
    (ek : LinearMap.ker δ ≃ₗ[R] (κ → R)) (eK : LinearMap.range δ ≃ₗ[R] (ι → R)) :
    Nonempty (B ≃ₗ[R] (κ ⊕ ι → R)) := by
  obtain ⟨σ, hσ⟩ := (eK.toLinearMap ∘ₗ δ.rangeRestrict).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (eK.surjective.comp δ.surjective_rangeRestrict))
  have hs : Exact (LinearMap.ker δ).subtype (eK.toLinearMap ∘ₗ δ.rangeRestrict) := fun b => by
    simp [LinearMap.rangeRestrict, Subtype.ext_iff]
  exact ⟨((hs.splitSurjectiveEquiv (LinearMap.ker δ).injective_subtype ⟨σ, hσ⟩).1.trans
    (ek.prodCongr (LinearEquiv.refl R _))).trans
    (LinearEquiv.sumArrowLequivProdArrow κ ι R R).symm⟩

variable {X X₁ H C J : Type} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace H]
  [TopologicalSpace C] [TopologicalSpace J] [ContractibleSpace X₁] [PathConnectedSpace H]
  [PathConnectedSpace C] [ContractibleSpace J]
  {e₁ : C(X₁, X)} {e₂ : C(H × Circle, X)} {s₁ : C(C × J, X₁)} {c : C(C, H)} {j : C(J, Circle)}

omit [ContractibleSpace X₁] [ContractibleSpace J] [PathConnectedSpace C] in
/-- The glued space is path connected. -/
theorem pathConnectedSpace_glued [PathConnectedSpace X₁] (x : C × J)
    (hcov : range e₁ ∪ range e₂ = univ) (hseam : ∀ p, e₁ (s₁ p) = e₂ (c.prodMap j p)) :
    PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_univ, ← hcov]
  exact (isPathConnected_range e₁.continuous).union (isPathConnected_range e₂.continuous)
    ⟨e₁ (s₁ x), mem_range_self _, _, (hseam x).symm⟩

omit [PathConnectedSpace C] in
/-- The projection of the seam to the surface is bijective on homology. -/
theorem bijective_fst_seam (n : ℕ) :
    Bijective ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.fst : C(C × J, C)))))) :=
  (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) n
    ((((ContinuousMap.HomotopyEquiv.refl C).prodCongr
      (ContractibleSpace.hequiv_unit J).some).trans
        (Homeomorph.prodPUnit C).toHomotopyEquiv))).bijective

omit [PathConnectedSpace C] in
/-- On the first homology the seam map is `c` followed by the slice. -/
theorem map_seam_one (z₀ : Circle)
    (v : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (C × J))) :
    (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (c.prodMap j)))) v =
      (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (FundamentalGroup.sliceLeft z₀ : C(H, H × Circle)))))
        ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))
          ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map
              (TopCat.ofHom (ContinuousMap.fst : C(C × J, C))))) v)) := by
  obtain ⟨h⟩ := (inferInstance : Nonempty H)
  conv_lhs => rw [← eq_slice_add_slice h z₀ ((ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (c.prodMap j)))) v)]
  rw [← homology_map_comp_apply _ ContinuousMap.fst (c.prodMap j),
    ← homology_map_comp_apply _ ContinuousMap.snd (c.prodMap j),
    show (ContinuousMap.snd : C(H × Circle, Circle)).comp (c.prodMap j) =
      j.comp (ContinuousMap.snd : C(C × J, J)) from rfl,
    map_eq_zero_of_contractibleSpace _ j _ one_ne_zero, map_zero, add_zero,
    show (ContinuousMap.fst : C(H × Circle, H)).comp (c.prodMap j) =
      c.comp (ContinuousMap.fst : C(C × J, C)) from rfl,
    homology_map_comp_apply]

variable {Q₁ : Set X₁} {Q₂ : Set (H × Circle)}
  (he₁ : IsClosedEmbedding e₁) (he₂ : IsClosedEmbedding e₂)
  (hcov : range e₁ ∪ range e₂ = univ) (hs₁ : IsEmbedding s₁)
  (hseam : ∀ p, e₁ (s₁ p) = e₂ (c.prodMap j p))
  (hmeet : ∀ x y, e₁ x = e₂ y → ∃ p, s₁ p = x ∧ c.prodMap j p = y)
  (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂) (hsQ₁ : range s₁ ⊆ Q₁) (hsQ₂ : range (c.prodMap j) ⊆ Q₂)
  (hd₁ : Q₁.DeformsInto (range s₁)) (hd₂ : Q₂.DeformsInto (range (c.prodMap j)))
  (hc : Surjective ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))))

include he₁ he₂ hcov hs₁ hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂

omit [PathConnectedSpace H] in
/-- The second piece is onto on the first homology. -/
theorem surjective_piece_glued :
    Surjective ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)))) :=
  (homology_of_contractiblePiece _ he₁ he₂ hcov hs₁ hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂).1

include hc

/-- **The circle carries the first homology.** -/
theorem bijective_circle_glued (h : H) :
    Bijective ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (e₂.comp (FundamentalGroup.sliceRight h)))))) := by
  obtain ⟨hsurj, hker, -⟩ :=
    homology_of_contractiblePiece (ModuleCat.of ℤ (ULift.{0} ℤ)) he₁ he₂ hcov hs₁ hseam hmeet
      hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Circle)
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun y => ?_⟩
  · rw [homology_map_comp_apply, hker] at hb
    obtain ⟨z, hz⟩ := hb
    rw [map_seam_one z₀] at hz
    have h' := congrArg (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.snd : C(H × Circle, Circle))))) hz
    simp only [← homology_map_comp_apply] at h'
    rw [show (ContinuousMap.snd : C(H × Circle, Circle)).comp (FundamentalGroup.sliceRight h) =
        ContinuousMap.id Circle from rfl,
      TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h'
    rw [← h', show (ContinuousMap.snd : C(H × Circle, Circle)).comp
        ((FundamentalGroup.sliceLeft z₀).comp (c.comp (ContinuousMap.fst : C(C × J, C)))) =
        (ContinuousMap.const PUnit z₀).comp (ContinuousMap.const (C × J) PUnit.unit) from rfl,
      map_eq_zero_of_contractibleSpace _ _ _ one_ne_zero]
  · obtain ⟨v, rfl⟩ := hsurj y
    refine ⟨(ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.snd : C(H × Circle, Circle))))) v, ?_⟩
    conv_rhs => rw [← eq_slice_add_slice h z₀ v]
    rw [map_add, ← homology_map_comp_apply _ e₂ (FundamentalGroup.sliceRight h)]
    refine (add_eq_right.2 ((hker _).2 ?_)).symm
    obtain ⟨a, ha⟩ := hc ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.fst : C(H × Circle, H))))) v)
    obtain ⟨z, rfl⟩ := (bijective_fst_seam (C := C) (J := J) 1).2 a
    exact ⟨z, by rw [map_seam_one z₀, ha]⟩

/-- The first homology of the glued space is infinite cyclic. -/
theorem homology_one_glued :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨h⟩ := (inferInstance : Nonempty H)
  exact ⟨(LinearEquiv.ofBijective _ (bijective_circle_glued he₁ he₂ hcov hs₁ hseam hmeet hQ₁ hQ₂
    hsQ₁ hsQ₂ hd₁ hd₂ hc h)).symm.trans (Hurewicz.circleHomologyOneEquiv ULift.moduleEquiv)⟩

/-- **The second homology of the glued space is free of rank `2g`.** -/
theorem homology_two_glued {g : ℕ}
    (hC₂ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of C)))
    (hC₁ : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of C) ≃ₗ[ℤ] (Fin (2 * g) → ℤ)))
    (hH₁ : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of H) ≃ₗ[ℤ] (Fin g → ℤ)))
    (hH₂ : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (H × Circle)) ≃ₗ[ℤ] (Fin g → ℤ))) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) := by
  obtain ⟨-, -, h2⟩ :=
    homology_of_contractiblePiece (ModuleCat.of ℤ (ULift.{0} ℤ)) he₁ he₂ hcov hs₁ hseam hmeet
      hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂
  obtain ⟨hinj, δ, hker, hrange⟩ := h2 ((LinearEquiv.ofBijective _
    (bijective_fst_seam (C := C) (J := J) 2)).toEquiv.subsingleton)
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Circle)
  obtain ⟨eC⟩ := hC₁
  obtain ⟨eH⟩ := hH₁
  obtain ⟨e2⟩ := hH₂
  -- the kernel of the seam is the kernel of `c`
  let eP := (LinearEquiv.ofBijective _ (bijective_fst_seam (C := C) (J := J) 1)).trans eC
  let f : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin g → ℤ) :=
    (eH.toLinearMap ∘ₗ (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)))) ∘ₗ eC.symm.toLinearMap
  have hf : Surjective f := (eH.surjective.comp hc).comp eC.symm.surjective
  have hinl : ∀ a, (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (FundamentalGroup.sliceLeft z₀ : C(H, H × Circle))))) a = 0 → a = 0 := by
    intro a ha
    have h' := congrArg (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.fst : C(H × Circle, H))))) ha
    rwa [← homology_map_comp_apply, map_zero,
      show (ContinuousMap.fst : C(H × Circle, H)).comp (FundamentalGroup.sliceLeft z₀) =
        ContinuousMap.id H from rfl,
      TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h'
  have hmap : (LinearMap.ker (ModuleCat.Hom.hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (c.prodMap j))))).map (eP : _ →ₗ[ℤ] _) = LinearMap.ker f := by
    ext w
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, map_seam_one z₀]
    have hw : (ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (ContinuousMap.fst : C(C × J, C))))) (eP.symm w) = eC.symm w :=
      eC.injective ((eP.apply_symm_apply w).trans (eC.apply_symm_apply w).symm)
    rw [hw]
    exact ⟨fun h => (congrArg eH (hinl _ h)).trans (map_zero eH),
      fun h => (congrArg _ ((eH.map_eq_zero_iff).1 h)).trans (map_zero _)⟩
  have hrankf : Module.finrank ℤ (LinearMap.ker f) = g := by
    have h := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [(f.quotKerEquivOfSurjective hf).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega
  let eK :=
    (LinearEquiv.ofEq _ _ hrange).trans (((eP.submoduleMap _).trans
      (LinearEquiv.ofEq _ _ hmap)).trans ((Module.finBasisOfFinrankEq ℤ _ hrankf).equivFun))
  let ek :=
    (LinearEquiv.ofEq _ _ hker).trans ((LinearEquiv.ofInjective _ hinj).symm.trans e2)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_ker_range δ ek eK
  exact ⟨e.trans
    (LinearEquiv.funCongrLeft ℤ ℤ (finSumFinEquiv.trans (finCongr (two_mul g).symm)).symm)⟩

omit hc hs₁ hseam hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂ [ContractibleSpace X₁] [PathConnectedSpace H]
  [PathConnectedSpace C] [ContractibleSpace J] in
/-- Off the seam the second piece is open in the glued space. -/
theorem isOpenEmbedding_piece_glued {U : Set (H × Circle)} (hU : IsOpen U)
    (hsU : Disjoint (range (c.prodMap j)) U) : IsOpenEmbedding fun y : U => e₂ y := by
  refine ⟨he₂.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have h : (range fun y : U => e₂ y) = (range e₁ ∪ e₂ '' Uᶜ)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ (⟨a, ha⟩ | ⟨b, hb, hb'⟩)
      · obtain ⟨q, -, hq⟩ := hmeet a y ha
        exact disjoint_left.1 hsU ⟨q, hq⟩ y.2
      · exact hb (he₂.injective hb' ▸ y.2)
    · intro hx
      rcases hcov.symm.subset (mem_univ x) with h | ⟨y, rfl⟩
      · exact absurd (Or.inl h) hx
      · exact ⟨⟨y, by_contra fun hy => hx (Or.inr ⟨y, hy, rfl⟩)⟩, rfl⟩
  rw [h]
  exact (he₁.isClosed_range.union (he₂.isClosedMap _ hU.isClosed_compl)).isOpen_compl

omit hc in
/-- **Orientability of the glued space.** -/
theorem nonempty_orientation_glued {n : ℕ} [NeZero n] [CompactSpace X] [ConnectedSpace X]
    [CompactSpace H] (hX : TopManifold.IsTopologicalManifold n X)
    (hH : TopManifold.IsTopologicalManifold n (H × Circle))
    (o : TopManifold.Orientation n (H × Circle))
    (hbd : range (c.prodMap j) ⊆ TopManifold.boundary n (H × Circle)) :
    Nonempty (TopManifold.Orientation n X) :=
  TopManifold.nonempty_orientation_of_surjective_homology hX hH o e₂
    (isOpenEmbedding_piece_glued he₁ he₂ hcov hmeet
      (TopManifold.isClosed_boundary_of_forall_exists_chart fun x => hH.exists_halfSpace_chart x).isOpen_compl
      (disjoint_compl_right.mono_left hbd))
    (surjective_piece_glued he₁ he₂ hcov hs₁ hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂)

end Knot.HalfSolvable

end
