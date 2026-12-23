import Canon.InfinityCat.AdjointableFamily
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre

/-!
# Transports along composites

Every morphism has a transport in a coCartesian fibration over the nerve of a category.  The
transport along a composite is naturally equivalent to the composite of the transports, and along
an identity to the identity; so the morphisms whose transports have left adjoints contain the
identities and are closed under composition.

## Main results

* `InfinityCat.Transport.exists_transport`: existence.
* `InfinityCat.Transport.exists_leftAdjoint_id`, `InfinityCat.Transport.exists_leftAdjoint_comp`:
  left adjoints along identities and composites.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]

namespace Transport

/-- Every morphism has a transport. -/
theorem exists_transport (hp : IsCoCartesianFibration p) {a b : P} (f : a ⟶ b) :
    Nonempty (Transport p f) := by
  obtain ⟨G, hG, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy (fibre p (nerveEquiv.symm a)).ι
    (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) (by
      rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero]
      exact (congrArg SSet.const (nerve.edgeMk f).src_eq).trans
        (fibre_ι_comp p (nerveEquiv.symm a)).symm)
  have hend : (ι₁ ≫ G) ≫ p = SSet.const (nerveEquiv.symm b) := by
    rw [Category.assoc, hG, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one]
    exact congrArg SSet.const (nerve.edgeMk f).tgt_eq
  let F : (fibre p (nerveEquiv.symm a) : SSet.{max u v}) ⟶ fibre p (nerveEquiv.symm b) :=
    Subcomplex.lift (ι₁ ≫ G) (range_le_fibre p _ _ hend)
  have hF : F ≫ (fibre p (nerveEquiv.symm b)).ι = ι₁ ≫ G := Subcomplex.lift_ι _ _
  exact ⟨{
    functor := ObjectProperty.homMk F
    homotopy := G
    isCoCartesian := ⟨hG, hGc⟩
    ι₀_homotopy := hG₀
    ι₁_homotopy := hF.symm }⟩

variable {a b c : P} {f : a ⟶ b} {g : b ⟶ c}

/-- The transport along a composite is the composite of the transports. -/
theorem nonempty_iso_comp (hp : IsCoCartesianFibration p) (t : Transport p f) (s : Transport p g)
    (w : Transport p (f ≫ g)) : Nonempty (t.functor ≫ s.functor ≅ w.functor) := by
  refine nonempty_iso_of_areNaturallyEquivalent ?_
  let K : SSet.{max u v} := fibre p (nerveEquiv.symm a)
  let F : K ⟶ fibre p (nerveEquiv.symm b) := t.functor.hom
  let G : (fibre p (nerveEquiv.symm b) : SSet.{max u v}) ⟶ fibre p (nerveEquiv.symm c) :=
    s.functor.hom
  let W : K ⟶ fibre p (nerveEquiv.symm c) := w.functor.hom
  let h : K ⊗ Δ[1] ⟶ X := t.homotopy
  let k : (fibre p (nerveEquiv.symm b) : SSet.{max u v}) ⊗ Δ[1] ⟶ X := s.homotopy
  let l : K ⊗ Δ[1] ⟶ X := w.homotopy
  have hh : IsCoCartesianTransformation p (nerve.edgeMk f).edge h := t.isCoCartesian
  have hk : IsCoCartesianTransformation p (nerve.edgeMk g).edge k := s.isCoCartesian
  have hl : IsCoCartesianTransformation p (nerve.edgeMk (f ≫ g)).edge l := w.isCoCartesian
  have hh₀ : ι₀ ≫ h = (fibre p (nerveEquiv.symm a)).ι := t.ι₀_homotopy
  have hh₁ : ι₁ ≫ h = F ≫ (fibre p (nerveEquiv.symm b)).ι := t.ι₁_homotopy
  have hk₀ : ι₀ ≫ k = (fibre p (nerveEquiv.symm b)).ι := s.ι₀_homotopy
  have hk₁ : ι₁ ≫ k = G ≫ (fibre p (nerveEquiv.symm c)).ι := s.ι₁_homotopy
  have hl₀ : ι₀ ≫ l = (fibre p (nerveEquiv.symm a)).ι := w.ι₀_homotopy
  have hl₁ : ι₁ ≫ l = W ≫ (fibre p (nerveEquiv.symm c)).ι := w.ι₁_homotopy
  change AreNaturallyEquivalent (F ≫ G) W
  let π₂ : Δ[2] ⟶ nerve P :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f g : (nerve P) _⦋2⦌)
  have hπ : stdSimplex.δ 2 ≫ π₂ = SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
      stdSimplex.δ 0 ≫ π₂ = SSet.yonedaEquiv.symm (nerve.edgeMk g).edge ∧
      stdSimplex.δ 1 ≫ π₂ = SSet.yonedaEquiv.symm (nerve.edgeMk (f ≫ g)).edge :=
    ⟨(stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve P) _ _).trans
        (congrArg SSet.yonedaEquiv.symm (nerve.δ₂_mk₂_eq f g)),
      (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve P) _ _).trans
        (congrArg SSet.yonedaEquiv.symm (nerve.δ₀_mk₂_eq f g)),
      (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve P) _ _).trans
        (congrArg SSet.yonedaEquiv.symm (nerve.δ₁_mk₂_eq f g))⟩
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_prism_over (q := p) h (F ▷ Δ[1] ≫ k)
    (by rw [hh₁, ι₀_comp_assoc, hk₀])
    (snd _ _ ≫ π₂)
    (by rw [whiskerLeft_snd_assoc, hπ.1, hh.1])
    (by rw [whiskerLeft_snd_assoc, hπ.2.1, Category.assoc, hk.1, whiskerRight_snd_assoc])
  refine hp.areNaturallyEquivalent_transport (nerve.edgeMk (f ≫ g))
    (h := K ◁ stdSimplex.δ 1 ≫ σ) (h' := l) ⟨?_, fun x => ?_⟩ hl ?_ ?_ hl₁
  · rw [Category.assoc, hσp, whiskerLeft_snd_assoc, hπ.2.2]
  · let T : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        X.δ i T = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ x i), stdSimplex.yonedaEquiv_δ_comp]
    rw [← face]
    refine IsCoCartesianEdge.long_of_triangle hp.1 T ?_ ?_
    · rw [face, hσ₂]
      exact hh.2 x
    · rw [face, hσ₀, lift_whiskerRight_assoc, const_comp]
      exact hk.2 _
  · have e : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ (1 : Fin 3) = ι₀ ≫ K ◁ stdSimplex.δ 2 :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
        ext d x
        exact SSet.stdSimplex.ext _ _ fun _ => rfl)
    rw [reassoc_of% e, hσ₂, hh₀, hl₀]
  · have e : (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ (1 : Fin 3) = ι₁ ≫ K ◁ stdSimplex.δ 0 :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
        ext d x
        exact SSet.stdSimplex.ext _ _ fun _ => rfl)
    rw [reassoc_of% e, hσ₀, ι₁_comp_assoc, hk₁, Category.assoc]

/-- Composites of morphisms whose transports have left adjoints have such transports. -/
theorem exists_leftAdjoint_comp (hp : IsCoCartesianFibration p)
    (hf : ∃ (t : Transport p f) (L : fibreQCat p b ⟶ fibreQCat p a),
      Nonempty (Bicategory.Adjunction L t.functor))
    (hg : ∃ (t : Transport p g) (L : fibreQCat p c ⟶ fibreQCat p b),
      Nonempty (Bicategory.Adjunction L t.functor)) :
    ∃ (t : Transport p (f ≫ g)) (L : fibreQCat p c ⟶ fibreQCat p a),
      Nonempty (Bicategory.Adjunction L t.functor) := by
  obtain ⟨t, L, ⟨adj⟩⟩ := hf
  obtain ⟨s, M, ⟨adj'⟩⟩ := hg
  obtain ⟨w⟩ := exists_transport hp (f ≫ g)
  obtain ⟨i⟩ := nonempty_iso_comp hp t s w
  exact ⟨w, M ≫ L, (adj'.comp adj).nonempty_of_isoRight i⟩

/-- The transport along an identity has a left adjoint. -/
theorem exists_leftAdjoint_id (a : P) :
    ∃ (t : Transport p (𝟙 a)) (L : fibreQCat p a ⟶ fibreQCat p a),
      Nonempty (Bicategory.Adjunction L t.functor) := by
  refine ⟨{
    functor := 𝟙 _
    homotopy := fst _ _ ≫ (fibre p (nerveEquiv.symm a)).ι
    isCoCartesian := ⟨?_, fun x => ?_⟩
    ι₀_homotopy := ι₀_fst_assoc _ _
    ι₁_homotopy := ι₁_fst_assoc _ _ }, 𝟙 _, ⟨Bicategory.Adjunction.id _⟩⟩
  · have he : (nerve.edgeMk (𝟙 a)).edge = (nerve P).σ 0 (nerveEquiv.symm a) := by
      have := mk₁_id_eq (D := P) (nerveEquiv.symm a)
      rwa [Equiv.apply_symm_apply] at this
    change (fst (fibre p (nerveEquiv.symm a) : SSet.{max u v}) Δ[1] ≫ _) ≫ p = _
    refine (Category.assoc _ _ _).trans
      ((congrArg (fst _ _ ≫ ·) (fibre_ι_comp p (nerveEquiv.symm a))).trans ?_)
    have key : ∀ s : (nerve P) _⦋0⦌,
        fst (fibre p (nerveEquiv.symm a) : SSet.{max u v}) Δ[1] ≫ SSet.const s =
          snd _ _ ≫ SSet.yonedaEquiv.symm ((nerve P).σ 0 s) := fun s => by
      rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, comp_const,
        comp_const, comp_const]
    exact (key _).trans (congrArg (fun w => snd _ _ ≫ SSet.yonedaEquiv.symm w) he.symm)
  · have key : ∀ x : (fibre p (nerveEquiv.symm a) : SSet.{max u v}) _⦋0⦌, IsCoCartesianEdge p
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ fst _ _ ≫
          (fibre p (nerveEquiv.symm a)).ι)) := fun x => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ (inferInstance : InnerFibration p) _
    exact key x

end Transport

end InfinityCat
