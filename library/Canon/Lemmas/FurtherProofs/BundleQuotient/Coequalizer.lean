/-
The spectrum of the base of an averaging operator as a coequaliser of schemes.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Averaging
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Quotients of affine schemes among all schemes

Let `s t : A → E` be maps of algebras over `S` with an averaging operator, for example the
projection and the action of a linearly reductive group.  A map from `Spec A` to any scheme, affine
or not, that equalises the two maps from `Spec E` factors through `Spec S`, in one way only.

## Main results

* `BundleQuotient.IsAveraging.epi`: the quotient map is an epimorphism.
* `BundleQuotient.IsAveraging.existsUnique_desc`: its universal property.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits PrimeSpectrum TensorProduct

namespace BundleQuotient

section Leaving

variable {A : Type u} [CommRing A] {Z : Scheme.{u}}

/-- The functions on `Spec A` that vanish at every point that a map sends outside of `U`. -/
def leavingIdeal (f : Spec (.of A) ⟶ Z) (U : Z.Opens) : Ideal A :=
  vanishingIdeal (f ⁻¹' (U : Set Z)ᶜ)

/-- The zeros of the functions that vanish at the points sent outside of `U`. -/
theorem zeroLocus_leavingIdeal (f : Spec (.of A) ⟶ Z) (U : Z.Opens) :
    zeroLocus (leavingIdeal f U : Set A) = f ⁻¹' (U : Set Z)ᶜ := by
  rw [leavingIdeal, zeroLocus_vanishingIdeal_eq_closure]
  exact (U.isOpen.isClosed_compl.preimage f.continuous).closure_eq

/-- The affine open sets of the target give functions without a common zero. -/
theorem iSup_leavingIdeal (f : Spec (.of A) ⟶ Z) :
    ⨆ U : Z.affineOpens, leavingIdeal f U = ⊤ := by
  rw [← zeroLocus_empty_iff_eq_top, zeroLocus_iSup, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  have h₁ := Set.mem_iInter.mp hx ⟨U, hU⟩
  rw [zeroLocus_leavingIdeal] at h₁
  exact h₁ hxU

/-- A map lands in `U` where a function is invertible that vanishes at the points sent outside. -/
theorem exists_lift {f : Spec (.of A) ⟶ Z} {U : Z.Opens} {g : A} (hg : g ∈ leavingIdeal f U)
    {R : Type u} [CommRing R] (φ : A →+* R) (hφ : IsUnit (φ g)) :
    ∃ f' : Spec (.of R) ⟶ U, f' ≫ U.ι = Spec.map (CommRingCat.ofHom φ) ≫ f := by
  refine ⟨IsOpenImmersion.lift U.ι (Spec.map (CommRingCat.ofHom φ) ≫ f) ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  by_contra hx
  have h₁ : Spec.map (CommRingCat.ofHom φ) x ∈ zeroLocus (leavingIdeal f U : Set A) := by
    rw [zeroLocus_leavingIdeal]
    exact hx
  exact x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ (h₁ hg) hφ)

end Leaving

/-- The elements of ideals with sum the whole ring generate the unit ideal. -/
theorem span_range_sigma_eq_top {S ι : Type*} [CommRing S] {I : ι → Ideal S} (h : ⨆ i, I i = ⊤) :
    Ideal.span (Set.range fun x : Σ i, I i ↦ (x.2 : S)) = ⊤ :=
  top_le_iff.mp (h ▸ iSup_le fun i x hx ↦ Ideal.subset_span ⟨⟨i, x, hx⟩, rfl⟩)

/-- Maps to an affine scheme that agree after an embedding of rings are equal. -/
theorem eq_of_injective {R A : Type u} [CommRing R] [CommRing A] {φ : R →+* A}
    (hφ : Function.Injective φ) {Y : Scheme.{u}} [IsAffine Y] {u v : Spec (.of R) ⟶ Y}
    (h : Spec.map (CommRingCat.ofHom φ) ≫ u = Spec.map (CommRingCat.ofHom φ) ≫ v) : u = v := by
  rw [← cancel_mono Y.isoSpec.hom]
  obtain ⟨a, ha⟩ := Spec.map_surjective (u ≫ Y.isoSpec.hom)
  obtain ⟨b, hb⟩ := Spec.map_surjective (v ≫ Y.isoSpec.hom)
  have h₁ : a ≫ CommRingCat.ofHom φ = b ≫ CommRingCat.ofHom φ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ha, hb, reassoc_of% h]
  rw [← ha, ← hb]
  congr 1
  ext x
  exact hφ (congr($h₁ x))

namespace IsAveraging

variable {S A E : Type u} [CommRing S] [CommRing A] [CommRing E] [Algebra S A] [Algebra S E]
  {s t : A →ₐ[S] E} {ρ : E →ₗ[S] A} {r : A →ₗ[S] S}

/-- The quotient map after base change, followed by the map to the first base. -/
@[reassoc]
theorem specMap_algebraMap_comp (R : Type u) [CommRing R] [Algebra S R] :
    Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[S] A))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S R)) =
      Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : A →ₐ[S] R ⊗[S] A).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  exact (IsScalarTower.algebraMap_apply S R (R ⊗[S] A) x).symm.trans
    (AlgHom.commutes Algebra.TensorProduct.includeRight x).symm

/-- The quotient map is an epimorphism of schemes. -/
theorem epi (h : IsAveraging s t ρ r) :
    Epi (Spec.map (CommRingCat.ofHom (algebraMap S A))) where
  left_cancellation {Z} u v huv := by
    have hpt : ∀ x, u x = v x := fun x ↦ by
      obtain ⟨y, rfl⟩ := h.comap_surjective x
      exact congr($huv y)
    refine Scheme.Cover.hom_ext (Scheme.affineOpenCoverOfSpanRangeEqTop _
      (span_range_sigma_eq_top (iSup_leavingIdeal u))).openCover _ _ fun ⟨U, g, hg⟩ ↦ ?_
    have hg' : g ∈ leavingIdeal v U := by
      have h₁ : ⇑u = ⇑v := funext hpt
      rwa [leavingIdeal, ← h₁]
    have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
    obtain ⟨u', hu⟩ := exists_lift hg _ hunit
    obtain ⟨v', hv⟩ := exists_lift hg' _ hunit
    have : IsAffine (U : Z.Opens) := U.2
    have h₂ : u' = v' := by
      refine eq_of_injective (h.baseChange (Localization.Away g)).algebraMap_injective ?_
      rw [← cancel_mono (U : Z.Opens).ι, Category.assoc, Category.assoc, hu, hv,
        specMap_algebraMap_comp_assoc, huv]
      exact (specMap_algebraMap_comp_assoc _ _).symm
    exact hu.symm.trans (h₂ ▸ hv)

/-- The square of a base change. -/
theorem isPullback_baseChange (R : Type u) [CommRing R] [Algebra S R] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[S] A))))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[S] R ⊗[S] A).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap S R)))
      (Spec.map (CommRingCat.ofHom (algebraMap S A))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct S R A)

/-- The quotient map is an epimorphism after every affine base change. -/
theorem epi_of_isPullback_spec (h : IsAveraging s t ρ r) {R : CommRingCat.{u}} {X : Scheme.{u}}
    {q : X ⟶ Spec R} {p : X ⟶ Spec (.of A)} {w : Spec R ⟶ Spec (.of S)}
    (H : IsPullback q p w (Spec.map (CommRingCat.ofHom (algebraMap S A)))) : Epi q := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective w
  let _ : Algebra S R := φ.hom.toAlgebra
  have h₁ := (h.baseChange R).epi
  rw [← H.isoIsPullback_hom_fst _ _ (isPullback_baseChange (S := S) (A := A) R)]
  exact epi_comp _ _

/-- The quotient map is an epimorphism after every base change. -/
theorem epi_of_isPullback (h : IsAveraging s t ρ r) {W X : Scheme.{u}} {q : X ⟶ W}
    {p : X ⟶ Spec (.of A)} {w : W ⟶ Spec (.of S)}
    (H : IsPullback q p w (Spec.map (CommRingCat.ofHom (algebraMap S A)))) : Epi q where
  left_cancellation {Z} u v huv := by
    have key : ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ W), a ≫ u = a ≫ v := fun R a ↦ by
      have h₁ := h.epi_of_isPullback_spec ((IsPullback.of_hasPullback a q).paste_vert H)
      rw [← cancel_epi (pullback.fst a q), pullback.condition_assoc, pullback.condition_assoc, huv]
    exact Scheme.Cover.hom_ext W.affineCover _ _ fun i ↦ key _ _

/-- A map descends to the quotient when it does so over the members of an open cover. -/
theorem exists_desc_of_openCover (h : IsAveraging s t ρ r) {W X Z : Scheme.{u}} {q : X ⟶ W}
    {p : X ⟶ Spec (.of A)} {w : W ⟶ Spec (.of S)}
    (H : IsPullback q p w (Spec.map (CommRingCat.ofHom (algebraMap S A)))) {f : X ⟶ Z}
    (𝒰 : W.OpenCover)
    (hf : ∀ i, ∃ g : 𝒰.X i ⟶ Z, pullback.fst (𝒰.f i) q ≫ g = pullback.snd (𝒰.f i) q ≫ f) :
    ∃ g : W ⟶ Z, q ≫ g = f := by
  choose g hg using hf
  have hlift : ∀ {V : Scheme.{u}} (i) (a : V ⟶ 𝒰.X i) (b : V ⟶ W), a ≫ 𝒰.f i = b →
      pullback.fst b q ≫ a ≫ g i = pullback.snd b q ≫ f := by
    rintro V i a _ rfl
    have h₁ := congr(pullback.lift (pullback.fst (a ≫ 𝒰.f i) q ≫ a) (pullback.snd _ q)
      (by rw [Category.assoc, pullback.condition]) ≫ $(hg i))
    rwa [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc] at h₁
  have hglue : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    intro i j
    have h₁ := h.epi_of_isPullback ((IsPullback.of_hasPullback
      (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) q).paste_vert H)
    rw [← cancel_epi (pullback.fst (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) q), hlift i _ _ rfl,
      hlift j _ _ pullback.condition.symm]
  refine ⟨𝒰.glueMorphisms g hglue, Scheme.Cover.hom_ext (𝒰.pullback₂ q) _ _ fun i ↦ ?_⟩
  exact (pullback.condition_assoc _).symm.trans ((congr(pullback.fst _ _ ≫
    $(Scheme.Cover.ι_glueMorphisms 𝒰 g hglue i))).trans (hg i))

/-- The universal property for maps to affine schemes. -/
theorem exists_desc_of_isAffine (h : IsAveraging s t ρ r) {Y : Scheme.{u}} [IsAffine Y]
    (f : Spec (.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom s.toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom t.toRingHom) ≫ f) :
    ∃ g : Spec (.of S) ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap S A)) ≫ g = f := by
  obtain ⟨a, ha⟩ := Spec.map_surjective (f ≫ Y.isoSpec.hom)
  have h₁ : a ≫ CommRingCat.ofHom s.toRingHom = a ≫ CommRingCat.ofHom t.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ha, reassoc_of% hf]
  obtain ⟨ψ, hψ⟩ := h.exists_ringHom a.hom fun x ↦ congr($h₁ x)
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ Y.isoSpec.inv, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ, CommRingCat.ofHom_hom, ha,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The points that a map sends outside of an open set form an invariant set when the map does not
distinguish the two maps from the spectrum of `E`. -/
theorem leavingIdeal_map_le {Z : Scheme.{u}} {f : Spec (.of A) ⟶ Z}
    (hf : Spec.map (CommRingCat.ofHom s.toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom t.toRingHom) ≫ f) (U : Z.Opens) :
    (leavingIdeal f U).map t ≤ ((leavingIdeal f U).map s).radical := by
  rw [← zeroLocus_subset_zeroLocus_iff]
  intro x hx
  have key : ∀ φ : A →+* E, x ∈ zeroLocus ((leavingIdeal f U).map φ : Set E) ↔
      (Spec.map (CommRingCat.ofHom φ) ≫ f) x ∉ U := fun φ ↦ by
    rw [mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]
    change comap φ x ∈ zeroLocus (leavingIdeal f U : Set A) ↔ _
    rw [zeroLocus_leavingIdeal]
    rfl
  have h₁ := (key s.toRingHom).mp hx
  rw [hf] at h₁
  exact (key t.toRingHom).mpr h₁

/-- The two maps from the spectrum of `E`, after base change and before it. -/
@[reassoc]
theorem specMap_map_comp (R : Type u) [CommRing R] [Algebra S R] (a : A →ₐ[S] E) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R R) a).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : A →ₐ[S] R ⊗[S] A).toRingHom) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : E →ₐ[S] R ⊗[S] E).toRingHom) ≫
        Spec.map (CommRingCat.ofHom a.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2

/-- A map that does not distinguish the two maps from the spectrum of `E` descends over every base
where a function is invertible that vanishes at the points sent outside of an affine open set. -/
theorem exists_desc_of_isUnit (h : IsAveraging s t ρ r) {Z : Scheme.{u}} {f : Spec (.of A) ⟶ Z}
    (hf : Spec.map (CommRingCat.ofHom s.toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom t.toRingHom) ≫ f) (U : Z.affineOpens) {g : S}
    (hg : g ∈ (leavingIdeal f U).comap (algebraMap S A)) (R : Type u) [CommRing R] [Algebra S R]
    (hR : IsUnit (algebraMap S R g)) :
    ∃ v : Spec (.of R) ⟶ Z, pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap S R)))
      (Spec.map (CommRingCat.ofHom (algebraMap S A))) ≫ v = pullback.snd _ _ ≫ f := by
  have : IsAffine (U : Z.Opens) := U.2
  obtain ⟨f', hf'⟩ := exists_lift (Ideal.mem_comap.mp hg)
    (Algebra.TensorProduct.includeRight : A →ₐ[S] R ⊗[S] A).toRingHom <| by
      have h₁ := hR.map (algebraMap R (R ⊗[S] A))
      rwa [← IsScalarTower.algebraMap_apply, ←
        (Algebra.TensorProduct.includeRight : A →ₐ[S] R ⊗[S] A).commutes] at h₁
  obtain ⟨v, hv⟩ := (h.baseChange R).exists_desc_of_isAffine f' <| by
    rw [← cancel_mono (U : Z.Opens).ι, Category.assoc, Category.assoc, hf', specMap_map_comp_assoc,
      specMap_map_comp_assoc, hf]
  refine ⟨v ≫ (U : Z.Opens).ι, ?_⟩
  rw [← cancel_epi (pullbackSpecIso S R A).inv, pullbackSpecIso_inv_fst_assoc,
    pullbackSpecIso_inv_snd_assoc]
  exact (reassoc_of% hv) _ |>.trans hf'

/-- The universal property of the quotient: a map from `Spec A` to any scheme that does not
distinguish the two maps from the spectrum of `E` factors through the quotient. -/
theorem exists_desc (h : IsAveraging s t ρ r) {Z : Scheme.{u}} (f : Spec (.of A) ⟶ Z)
    (hf : Spec.map (CommRingCat.ofHom s.toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom t.toRingHom) ≫ f) :
    ∃ g : Spec (.of S) ⟶ Z, Spec.map (CommRingCat.ofHom (algebraMap S A)) ≫ g = f := by
  have htop := h.iSup_comap_eq_top (I := fun U : Z.affineOpens ↦ leavingIdeal f U)
    (fun U ↦ leavingIdeal_map_le hf U) (iSup_leavingIdeal f)
  exact h.exists_desc_of_openCover (.id_vert _) (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := .of S) _ (span_range_sigma_eq_top htop)).openCover fun x ↦
      h.exists_desc_of_isUnit hf x.1 x.2.2 _ (IsLocalization.Away.algebraMap_isUnit (x.2 : S))

/-- **The quotient is universal** over every scheme above it: a map to any scheme that has the
same value at two points which come from one point of the spectrum of `E` factors through the
quotient in one way. -/
theorem existsUnique_desc (h : IsAveraging s t ρ r) {W X Z : Scheme.{u}} {q : X ⟶ W}
    {p : X ⟶ Spec (.of A)} {w : W ⟶ Spec (.of S)}
    (H : IsPullback q p w (Spec.map (CommRingCat.ofHom (algebraMap S A)))) (f : X ⟶ Z)
    (hf : ∀ ⦃V : Scheme.{u}⦄ (a b : V ⟶ X) (e : V ⟶ Spec (.of E)),
      a ≫ p = e ≫ Spec.map (CommRingCat.ofHom s.toRingHom) →
      b ≫ p = e ≫ Spec.map (CommRingCat.ofHom t.toRingHom) → a ≫ q = b ≫ q → a ≫ f = b ≫ f) :
    ∃! g : W ⟶ Z, q ≫ g = f := by
  have hq := h.epi_of_isPullback H
  suffices h₁ : ∃ g : W ⟶ Z, q ≫ g = f from
    h₁.imp fun g hg ↦ ⟨hg, fun g' hg' ↦ (cancel_epi q).mp (hg'.trans hg.symm)⟩
  have key : ∀ (R : CommRingCat.{u}) (c : Spec R ⟶ W),
      ∃ g : Spec R ⟶ Z, pullback.fst c q ≫ g = pullback.snd c q ≫ f := fun R c ↦ by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (c ≫ w)
    let _ : Algebra S R := φ.hom.toAlgebra
    have h₁ := (IsPullback.of_hasPullback c q).paste_vert H
    rw [← hφ] at h₁
    have h₂ := isPullback_baseChange (S := S) (A := A) R
    let e := h₂.isoIsPullback _ _ h₁
    have he₁ : e.hom ≫ pullback.fst c q = Spec.map (CommRingCat.ofHom
        (algebraMap R (R ⊗[S] A))) := h₂.isoIsPullback_hom_fst _ _ h₁
    have he₂ : e.hom ≫ pullback.snd c q ≫ p = _ := h₂.isoIsPullback_hom_snd _ _ h₁
    have hfst : ∀ a : A →ₐ[S] E, Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id R R) a).toRingHom) ≫ e.hom ≫ pullback.fst c q =
        Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[S] E))) := fun a ↦ by
      rw [he₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact (Algebra.TensorProduct.map (AlgHom.id R R) a).comp_algebraMap
    obtain ⟨g, hg⟩ := (h.baseChange R).exists_desc (e.hom ≫ pullback.snd c q ≫ f) (by
      have h₃ := hf (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id R R) s).toRingHom) ≫ e.hom ≫ pullback.snd c q)
        (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id R R) t).toRingHom) ≫ e.hom ≫ pullback.snd c q)
        (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : E →ₐ[S] R ⊗[S] E).toRingHom))
        (by rw [Category.assoc, Category.assoc, he₂, specMap_map_comp])
        (by rw [Category.assoc, Category.assoc, he₂, specMap_map_comp])
        (by
          have h₄ := congr($(hfst s) ≫ c)
          have h₅ := congr($(hfst t) ≫ c)
          simp only [Category.assoc, pullback.condition] at h₄ h₅ ⊢
          exact h₄.trans h₅.symm)
      simpa only [Category.assoc] using h₃)
    exact ⟨g, by rw [← cancel_epi e.hom, ← Category.assoc, he₁, hg]⟩
  exact h.exists_desc_of_openCover H W.affineCover fun i ↦ key _ _

end IsAveraging

end BundleQuotient
