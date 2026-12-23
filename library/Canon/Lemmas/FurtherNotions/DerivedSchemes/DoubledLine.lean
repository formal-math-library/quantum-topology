import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPrestack
import Canon.Lemmas.FurtherNotions.DerivedSchemes.OpenAgreement
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The line with doubled origin has affine diagonal

Two copies of `Spec k` glued along a basic open have affine diagonal: over an algebra two points
agree on an affine open of its spectrum.

## Main results

* `FurtherNotions.exists_etale_of_isAffineOpen`: affine opens as étale epimorphisms.
* `FurtherNotions.hasAffineDiagonal_doubledPrestack`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- **An affine open is an étale epimorphism** through which the maps into it factor. -/
theorem exists_etale_of_isAffineOpen (R : CommAlgCat.{u} k) {W : (Spec (CommRingCat.of R)).Opens}
    (hW : IsAffineOpen W) : ∃ (R' : CommAlgCat.{u} k) (φ : R ⟶ R'), φ.hom.toRingHom.Etale ∧ Epi φ ∧
      ∀ (S : CommAlgCat.{u} k) (ψ : R ⟶ S),
        (∀ q, PrimeSpectrum.comap ψ.hom.toRingHom q ∈ W) ↔ ∃ g, φ ≫ g = ψ := by
  obtain ⟨φ₀, hφ₀⟩ := Spec.map_surjective hW.fromSpec
  have : IsOpenImmersion (Spec.map φ₀) := by
    rw [hφ₀]
    infer_instance
  have hr : Set.range (Spec.map φ₀) = W := by
    rw [hφ₀]
    exact hW.range_fromSpec
  let _ : Algebra k Γ(Spec (CommRingCat.of R), W) := (φ₀.hom.comp (algebraMap k R)).toAlgebra
  let φ : R ⟶ CommAlgCat.of k Γ(Spec (CommRingCat.of R), W) :=
    CommAlgCat.ofHom { φ₀.hom with commutes' := fun _ ↦ rfl }
  refine ⟨_, φ, HasRingHomProperty.Spec_iff (P := @Etale).1 inferInstance, ⟨fun f g h ↦ ?_⟩,
    fun S ψ ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h' : CommRingCat.ofHom f.hom.toRingHom = CommRingCat.ofHom g.hom.toRingHom := by
      refine Spec.map_injective ((cancel_mono (Spec.map φ₀)).1 ?_)
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun m ↦ Spec.map (CommRingCat.ofHom (CommAlgCat.Hom.hom m).toRingHom)) h
    exact CommAlgCat.hom_ext (AlgHom.ext fun x ↦ congrArg (fun m ↦ m.hom x) h')
  · let ψ₀ : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom ψ.hom.toRingHom
    obtain ⟨g₀, hg₀⟩ := Spec.map_surjective (IsOpenImmersion.lift (Spec.map φ₀) (Spec.map ψ₀)
      (hr ▸ Set.range_subset_iff.2 h))
    have hg : φ₀ ≫ g₀ = ψ₀ := Spec.map_injective (by
      rw [Spec.map_comp, hg₀, IsOpenImmersion.lift_fac])
    exact ⟨CommAlgCat.ofHom { g₀.hom with commutes' := fun c ↦
      (congrArg (fun m ↦ m.hom (algebraMap k R c)) hg).trans (ψ.hom.commutes c) },
      CommAlgCat.hom_ext (AlgHom.ext fun x ↦ congrArg (fun m ↦ m.hom x) hg)⟩
  · rintro ⟨g, rfl⟩ q
    exact hr.subset ⟨PrimeSpectrum.comap g.hom.toRingHom q, rfl⟩

section Agreement

variable {U : (Spec (CommRingCat.of k)).Opens} {T : Scheme.{u}} {a b : T ⟶ (doubledScheme U).left}

/-- A map into one copy is the one of its map to the base. -/
theorem eq_comp_copy (i : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ doubledScheme U)
    [IsOpenImmersion i.left] (h : ∀ t, a t ∈ Set.range i.left) :
    a = (a ≫ (doubledScheme U).hom) ≫ i.left := by
  have hi : i.left ≫ (doubledScheme U).hom = 𝟙 _ := Over.w i
  obtain ⟨l, rfl⟩ : ∃ l, l ≫ i.left = a := ⟨_, IsOpenImmersion.lift_fac i.left a
    (Set.range_subset_iff.2 h)⟩
  exact congrArg (· ≫ i.left) ((Category.comp_id l).symm.trans
    ((congrArg (l ≫ ·) hi.symm).trans (Category.assoc _ _ _).symm))

/-- **Maps to the doubled scheme over one map to the base agree as soon as they do on points.** -/
theorem eq_of_forall_apply_eq (h : a ≫ (doubledScheme U).hom = b ≫ (doubledScheme U).hom)
    (hab : ∀ t, a t = b t) : a = b := by
  let V : Fin 2 → T.Opens := ![a ⁻¹ᵁ (firstCopy U).left.opensRange,
    a ⁻¹ᵁ (secondCopy U).left.opensRange]
  have hV : TopologicalSpace.IsOpenCover V := top_le_iff.1 fun t _ ↦
    TopologicalSpace.Opens.mem_iSup.2 ((mem_range_firstCopy_or U (a t)).elim (fun h ↦ ⟨0, h⟩)
      fun h ↦ ⟨1, h⟩)
  have key : ∀ (i : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ doubledScheme U)
      [IsOpenImmersion i.left], (a ⁻¹ᵁ i.left.opensRange).ι ≫ a =
        (a ⁻¹ᵁ i.left.opensRange).ι ≫ b := fun i _ ↦
    (eq_comp_copy (a := (a ⁻¹ᵁ i.left.opensRange).ι ≫ a) i fun t ↦ t.2).trans
      ((congrArg (· ≫ i.left) (by rw [Category.assoc, h, Category.assoc])).trans
        (eq_comp_copy (a := (a ⁻¹ᵁ i.left.opensRange).ι ≫ b) i fun t ↦
          (hab t.1 ▸ t.2 : b t.1 ∈ Set.range i.left)).symm)
  exact (T.openCoverOfIsOpenCover V hV).hom_ext _ _ (Fin.forall_fin_two.2
    ⟨key (firstCopy U), key (secondCopy U)⟩)

end Agreement

/-- **An open of an affine scheme is affine as soon as it is so near every point.** -/
theorem isAffineOpen_of_forall_exists {X : Scheme.{u}} [IsAffine X] {W : X.Opens}
    (h : ∀ t, ∃ V : X.Opens, t ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen (W ⊓ V)) : IsAffineOpen W := by
  have : IsAffineHom W.ι := isAffineHom_of_forall_exists_isAffineOpen _ fun t ↦ by
    obtain ⟨V, ht, hV, hVW⟩ := h t
    refine ⟨V, ht, hV, W.ι.isAffineOpen_iff_of_isOpenImmersion.1 ?_⟩
    rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact isAffine_of_isAffineHom W.ι

/-- **With a principal closed part doubled, maps over one map to the base agree on an affine
open.** -/
theorem exists_isAffineOpen_apply_eq {U : (Spec (CommRingCat.of k)).Opens} {x : k}
    (hU : U = PrimeSpectrum.basicOpen x) {R : CommRingCat.{u}}
    {a b : Spec R ⟶ (doubledScheme U).left}
    (h : a ≫ (doubledScheme U).hom = b ≫ (doubledScheme U).hom) :
    ∃ W : (Spec R).Opens, IsAffineOpen W ∧ ∀ t, t ∈ W ↔ a t = b t := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (a ≫ (doubledScheme U).hom)
  have hs : ∀ t, t ∈ PrimeSpectrum.basicOpen (f x) ↔
      (firstCopy U).left (Spec.map f t) = (secondCopy U).left (Spec.map f t) := fun t ↦ by
    rw [firstCopy_eq_secondCopy_iff, hU]
    rfl
  have hi : ∀ (i : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ doubledScheme U) {z},
      z ∈ Set.range i.left → z = i.left ((doubledScheme U).hom z) := by
    rintro i _ ⟨z, rfl⟩
    exact congrArg i.left (congrArg (fun m : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) ↦
      m z) (Over.w i)).symm
  have cell : ∀ (i j : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ doubledScheme U)
      [IsOpenImmersion i.left] [IsOpenImmersion j.left] (y : R),
      (∀ t, t ∈ PrimeSpectrum.basicOpen y ↔ i.left (Spec.map f t) = j.left (Spec.map f t)) →
        ∀ t, a t ∈ Set.range i.left → b t ∈ Set.range j.left →
          ∃ r y : R, t ∈ PrimeSpectrum.basicOpen r ∧ ∀ t' ∈ PrimeSpectrum.basicOpen r,
            t' ∈ PrimeSpectrum.basicOpen y ↔ a t' = b t' := by
    intro i j _ _ y hy t ha hb
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, ht, hr⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
        (show t ∈ a ⁻¹ᵁ i.left.opensRange ⊓ b ⁻¹ᵁ j.left.opensRange from ⟨ha, hb⟩)
        (a ⁻¹ᵁ i.left.opensRange ⊓ b ⁻¹ᵁ j.left.opensRange).isOpen
    rw [hf] at hy
    refine ⟨r, y, ht, fun t' ht' ↦ (hy t').trans (Eq.congr (hi i (hr ht').1) ?_).symm⟩
    exact (hi j (hr ht').2).trans (congrArg (fun m : Spec R ⟶ Spec (CommRingCat.of k) ↦
      j.left (m t')) h.symm)
  have h₁ : ∀ t : Spec R, t ∈ PrimeSpectrum.basicOpen (1 : R) := fun t ↦ by
    rw [PrimeSpectrum.basicOpen_one]
    trivial
  have key : ∀ t, ∃ r y : R, t ∈ PrimeSpectrum.basicOpen r ∧
      ∀ t' ∈ PrimeSpectrum.basicOpen r, t' ∈ PrimeSpectrum.basicOpen y ↔ a t' = b t' := by
    intro t
    rcases mem_range_firstCopy_or U (a t) with ha | ha <;>
      rcases mem_range_firstCopy_or U (b t) with hb | hb
    · exact cell _ _ 1 (fun t ↦ iff_of_true (h₁ t) rfl) t ha hb
    · exact cell _ _ (f x) hs t ha hb
    · exact cell _ _ (f x) (fun t ↦ (hs t).trans eq_comm) t ha hb
    · exact cell _ _ 1 (fun t ↦ iff_of_true (h₁ t) rfl) t ha hb
  choose r y hr hy using key
  let W : (Spec R).Opens := ⨆ t, PrimeSpectrum.basicOpen (r t * y t)
  have hW : ∀ t, t ∈ W ↔ a t = b t := fun t ↦ by
    refine TopologicalSpace.Opens.mem_iSup.trans ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨t, ?_⟩⟩
    · rw [PrimeSpectrum.basicOpen_mul] at hi
      exact (hy i t hi.1).1 hi.2
    · rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨hr t, (hy t t (hr t)).2 h⟩
  refine ⟨W, isAffineOpen_of_forall_exists fun t ↦ ⟨PrimeSpectrum.basicOpen (r t), hr t,
    IsAffineOpen.Spec_basicOpen _, ?_⟩, hW⟩
  have h : W ⊓ PrimeSpectrum.basicOpen (r t) = PrimeSpectrum.basicOpen (r t * y t) := by
    rw [PrimeSpectrum.basicOpen_mul]
    ext t'
    exact and_comm.trans (and_congr_right fun ht' ↦ (hW t').trans (hy t t' ht').symm)
  exact h ▸ IsAffineOpen.Spec_basicOpen _

/-- **With a principal closed part doubled, the diagonal is affine.** -/
theorem hasAffineDiagonal_doubledPrestack [Algebra ℚ k] {U : (Spec (CommRingCat.of k)).Opens}
    {x : k} (hU : U = PrimeSpectrum.basicOpen x) : HasAffineDiagonal (doubledPrestack U).proj := by
  refine hasAffineDiagonal_of_etale fun R a b ↦ ?_
  obtain ⟨W, hW, hab⟩ := exists_isAffineOpen_apply_eq hU
    ((Over.w a.down).trans (Over.w b.down).symm)
  obtain ⟨R', φ, hφ, he, h⟩ := exists_etale_of_isAffineOpen R hW
  refine ⟨R', φ, hφ, he, fun S ψ ↦ Iff.trans ⟨fun hψ q ↦ (hab _).2 ?_, fun hψ ↦ ?_⟩ (h S ψ)⟩
  · exact congrArg (fun m ↦ m.down.left q) hψ
  · refine ULift.ext _ _ (Over.OverMorphism.ext (eq_of_forall_apply_eq ?_ fun q ↦ ?_))
    · exact (Over.w ((largeSchemePoints (doubledScheme U)).map ψ a).down).trans
        (Over.w ((largeSchemePoints (doubledScheme U)).map ψ b).down).symm
    · exact (hab _).1 (hψ q)

end FurtherNotions

end
