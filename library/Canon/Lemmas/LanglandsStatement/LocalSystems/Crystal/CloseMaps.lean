import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Basic
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Nilpotently close points of a scheme and gluing of affine points

Two points of a scheme over a ring with values in an algebra are close if they agree on the
reduced algebra; they are then points of the same open subschemes. Points with values in an
algebra are glued along localisations away from elements that generate the unit ideal.

## Main results

* `AlgebraicGeometry.IsClose.comp`: closeness is functorial.
* `AlgebraicGeometry.IsClose.exists_comp_eq`: close points lie in the same open subschemes.
* `AlgebraicGeometry.hom_ext_away`, `AlgebraicGeometry.existsUnique_glue_away`: gluing.
-/

noncomputable section

universe u

open CategoryTheory Limits DeRhamCrystal

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {S T T' : Type u} [CommRing S] [Algebra k S] [CommRing T]
  [Algebra k T] [CommRing T'] [Algebra k T'] {X Z : Over (Spec (CommRingCat.of k))}

/-- Two points with values in `T` that agree modulo the nilradical. -/
def IsClose (a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) : Prop :=
  algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ a =
    algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ b

namespace IsClose

variable {a b c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X}

/-- Closeness is reflexive. -/
theorem refl (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) : IsClose a a := rfl

/-- Closeness is symmetric. -/
theorem symm (h : IsClose a b) : IsClose b a := Eq.symm h

/-- Closeness is transitive. -/
theorem trans (h : IsClose a b) (h' : IsClose b c) : IsClose a c := Eq.trans h h'

/-- Close points stay close after a map of the scheme. -/
theorem comp_right (h : IsClose a b) (f : X ⟶ Z) : IsClose (a ≫ f) (b ≫ f) := by
  unfold IsClose at h ⊢
  rw [← Category.assoc, h, Category.assoc]

/-- Closeness is functorial in the algebra of values. -/
theorem comp (h : IsClose a b) (φ : T →ₐ[k] T') :
    IsClose (algHomEquivSpec φ ≫ a) (algHomEquivSpec φ ≫ b) := by
  let ψ : (T ⧸ nilradical T) →ₐ[k] T' ⧸ nilradical T' :=
    Ideal.Quotient.liftₐ (nilradical T) ((Ideal.Quotient.mkₐ k _).comp φ) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ((mem_nilradical.1 hx).map φ))
  have hψ : ψ.comp (Ideal.Quotient.mkₐ k _) = (Ideal.Quotient.mkₐ k (nilradical T')).comp φ :=
    AlgHom.ext fun x => rfl
  unfold IsClose at h ⊢
  rw [← algHomEquivSpec_comp_assoc, ← hψ, algHomEquivSpec_comp_assoc, h,
    ← algHomEquivSpec_comp_assoc, hψ, algHomEquivSpec_comp_assoc]

end IsClose

/-- Points of an affine scheme are close iff the algebra maps differ by nilpotents. -/
theorem isClose_algHomEquivSpec_iff {f g : S →ₐ[k] T} :
    IsClose (algHomEquivSpec f) (algHomEquivSpec g) ↔ IsNilClose f g := by
  rw [IsClose, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp, algHomEquivSpec.injective.eq_iff,
    AlgHom.ext_iff]
  exact forall_congr' fun b => (eq_comm.trans Ideal.Quotient.eq).trans mem_nilradical

/-- Points in an open subscheme are close iff they are close in it. -/
theorem isClose_comp_iff (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X) [Mono j.left]
    {f g : S →ₐ[k] T} :
    IsClose (algHomEquivSpec f ≫ j) (algHomEquivSpec g ≫ j) ↔ IsNilClose f g := by
  have : Mono j := Over.mono_of_mono_left j
  rw [← isClose_algHomEquivSpec_iff]
  refine ⟨fun h => ?_, fun h => h.comp_right j⟩
  unfold IsClose at h ⊢
  rwa [← Category.assoc, ← Category.assoc, cancel_mono] at h

/-- A point whose image lies in an affine open subscheme comes from it. -/
theorem exists_algHom_comp_eq (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X)
    [IsOpenImmersion j.left] (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X)
    (h : Set.range a.left ⊆ Set.range j.left) :
    ∃ f : S →ₐ[k] T, algHomEquivSpec f ≫ j = a := by
  let l := IsOpenImmersion.lift j.left a.left h
  have hl : l ≫ j.left = a.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨algHomEquivSpec.symm (Over.homMk l ?_), ?_⟩
  · rw [← Over.w j, reassoc_of% hl, Over.w a]
  · rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext hl

/-- **Close points have the same image.** -/
theorem IsClose.range_eq {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (h : IsClose a b) :
    ⇑a.left = ⇑b.left := by
  funext x
  let r := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ k (nilradical T)).toRingHom)
  obtain ⟨y, rfl⟩ : x ∈ Set.range r := by
    change x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical T)))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker]
    have := x.isPrime
    exact nilradical_le_prime x.asIdeal
  exact DFunLike.congr_fun (congrArg (fun m => m.left.base.hom) h) y

/-- **Close points lie in the same open subschemes.** -/
theorem IsClose.exists_comp_eq {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (h : IsClose a b)
    (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X) [IsOpenImmersion j.left]
    (ha : ∃ f : S →ₐ[k] T, algHomEquivSpec f ≫ j = a) :
    ∃ g : S →ₐ[k] T, algHomEquivSpec g ≫ j = b := by
  obtain ⟨f, rfl⟩ := ha
  refine exists_algHom_comp_eq j b ?_
  rw [← h.range_eq]
  rintro _ ⟨x, rfl⟩
  exact ⟨(algHomEquivSpec f).left x, rfl⟩

/-- The open immersion of a localisation. -/
theorem isOpenImmersion_algHomEquivSpec_away (r : T) :
    IsOpenImmersion (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r))).left :=
  IsOpenImmersion.of_isLocalization r

/-- **A point is determined by its restrictions to localisations covering the spectrum.** -/
theorem hom_ext_away {q q' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z}
    (h : ∀ x : PrimeSpectrum T, ∃ r : T, r ∉ x.asIdeal ∧
      algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ q =
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ q') : q = q' := by
  choose r hr hq using h
  refine Over.OverMorphism.ext (Scheme.Cover.hom_ext (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := .of T) r ?_).openCover _ _ fun x => congrArg CommaMorphism.left (hq x))
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
    Set.eq_empty_iff_forall_notMem]
  exact fun x hx => hr x (hx ⟨x, rfl⟩)

/-- **Points on localisations that agree wherever both are defined glue to one point.** -/
theorem existsUnique_glue_away {ι : Type u} (r : ι → T) (hr : Ideal.span (Set.range r) = ⊤)
    (q : ∀ i, (Spec (.of (Localization.Away (r i)))).asOver (Spec (.of k)) ⟶ Z)
    (hq : ∀ (i i' : ι) {T' : Type u} [CommRing T'] [Algebra k T']
      (φ : Localization.Away (r i) →ₐ[k] T') (φ' : Localization.Away (r i') →ₐ[k] T'),
      φ.comp (IsScalarTower.toAlgHom k T _) = φ'.comp (IsScalarTower.toAlgHom k T _) →
        algHomEquivSpec φ ≫ q i = algHomEquivSpec φ' ≫ q i') :
    ∃! p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z,
      ∀ i, algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away (r i))) ≫ p = q i := by
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of T) r hr).openCover
  refine existsUnique_of_exists_of_unique ?_ fun p p' hp hp' =>
    Over.OverMorphism.ext (Scheme.Cover.hom_ext 𝒰 _ _ fun i =>
      congrArg CommaMorphism.left ((hp i).trans (hp' i).symm))
  let g : ∀ i, Spec (.of (Localization.Away (r i))) ⟶ Z.left := fun i => (q i).left
  have haux : ∀ i i' : ι,
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r i)))))
          (Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r i'))))) ≫ g i =
        pullback.snd _ _ ≫ g i' := fun i i' => by
    rw [← cancel_epi (pullbackSpecIso T (Localization.Away (r i))
      (Localization.Away (r i'))).inv, ← Category.assoc, ← Category.assoc,
      pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd]
    have h := congrArg Over.Hom.left (hq i i'
      ((Algebra.TensorProduct.includeLeft (S := T) : Localization.Away (r i) →ₐ[T]
        TensorProduct T (Localization.Away (r i)) (Localization.Away (r i'))).restrictScalars k)
      ((Algebra.TensorProduct.includeRight : Localization.Away (r i') →ₐ[T]
        TensorProduct T (Localization.Away (r i)) (Localization.Away (r i'))).restrictScalars k)
      (AlgHom.ext fun x => (Algebra.TensorProduct.algebraMap_apply x).symm.trans
        (Algebra.TensorProduct.algebraMap_apply' x)))
    rw [Over.comp_left, Over.comp_left, algHomEquivSpec_left, algHomEquivSpec_left] at h
    exact h
  have hcompat : ∀ i i', pullback.fst (𝒰.f i) (𝒰.f i') ≫ (q i).left =
      pullback.snd _ _ ≫ (q i').left := haux
  refine ⟨Over.homMk (Scheme.Cover.glueMorphisms 𝒰 (fun i => (q i).left) hcompat) ?_,
    fun i => Over.OverMorphism.ext (Scheme.Cover.ι_glueMorphisms 𝒰 _ hcompat i)⟩
  exact Scheme.Cover.hom_ext 𝒰 _ _ fun i => (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Z.hom) (Scheme.Cover.ι_glueMorphisms 𝒰 _ hcompat i)).trans ((Over.w (q i)).trans
      (Over.w (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away (r i))))).symm))

end AlgebraicGeometry
