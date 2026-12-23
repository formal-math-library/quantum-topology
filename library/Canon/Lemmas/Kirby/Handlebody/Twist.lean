import Canon.Lemmas.Kirby.Handlebody.SlideCancel
import Canon.Lemmas.CategoryTheory.Monoidal.Curl
import Canon.Lemmas.CategoryTheory.Monoidal.ActionAlgebra

/-!
# Curls of bundles

The curl of a bundle of strands, positive or negative, is the curl through the nested minima and
maxima. It is multiplicative up to the double crossing, passes dotted unknots, and the two signs
are inverse to each other.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

open KirbyDiagram

/-- The braiding whose crossings have the given sign. -/
@[instance_reducible]
def signedBraiding (b : Bool) : BraidedCategory KirbyTangleCat :=
  if b then KirbyTangleCat.braidedCategory else reverseBraiding KirbyTangleCat

theorem homMk_bundleCrossing (b : Bool) (m n : ℕ) :
    homMk (bundleCrossing b m n) =
      (@BraidedCategory.braiding _ _ _ (signedBraiding b) (KirbyTangleCat.mk m) ⟨n⟩).hom := by
  cases b <;> rfl

theorem nestedCap_strand : capAt strand = capOne := by
  refine (capAt_succ 0).trans ?_
  rw [show capAt (KirbyTangleCat.mk 0) = 𝟙 (𝟙_ KirbyTangleCat) from rfl]
  erw [Category.id_comp, Category.comp_id]
  exact eq_of_heq ((whiskerRight_unit_heq _).trans (unit_whiskerLeft_heq capOne))

/-- The curl of a bundle with the given sign. -/
def bundleTwist (b : Bool) (A : KirbyTangleCat) : A ⟶ A :=
  homMk (bundleKink b A.ends)

theorem bundleTwist_eq_curl (b : Bool) (A : KirbyTangleCat) :
    bundleTwist b A = @Curl.curl _ _ _ (signedBraiding b) A A (cupAt A) (capAt A) := by
  simp only [Curl.curl, monoidalComp, MonoidalCoherence.iso]
  simp only [associator_eq, rightUnitor_eq]
  simp
  rw [bundleTwist, bundleKink, homMk_comp, homMk_comp, homMk_comp, homMk_comp, homMk_strands,
    homMk_strands]
  change ((A ◁ cupAt A) ≫ _) ≫ (homMk (bundleCrossing b A.ends A.ends) ▷ A ≫ _ ≫ A ◁ capAt A) = _
  rw [homMk_bundleCrossing]
  repeat erw [Category.comp_id]
  repeat erw [Category.id_comp]
  simp only [Category.assoc]
  rfl

theorem bundleTwist_unit (b : Bool) : bundleTwist b (𝟙_ KirbyTangleCat) = 𝟙 _ := by
  rw [bundleTwist_eq_curl]
  let := signedBraiding b
  rw [show cupAt (𝟙_ KirbyTangleCat) = (λ_ (𝟙_ KirbyTangleCat)).inv from rfl,
    show capAt (𝟙_ KirbyTangleCat) = (λ_ (𝟙_ KirbyTangleCat)).hom from rfl]
  exact Curl.curl_unit

theorem curl_transport {A A' A'' : KirbyTangleCat} [BraidedCategory KirbyTangleCat] (h : A' = A'')
    (η : 𝟙_ KirbyTangleCat ⟶ A ⊗ A') (e : A ⊗ A' ⟶ 𝟙_ KirbyTangleCat) :
    Curl.curl (η ≫ A ◁ eqToHom h) (A ◁ eqToHom h.symm ≫ e) = Curl.curl η e := by
  subst h
  simp

theorem bundleTwist_succ (b : Bool) (n : ℕ) :
    letI := signedBraiding b
    bundleTwist b ((KirbyTangleCat.mk n) ⊗ strand) =
      (bundleTwist b ⟨n⟩ ⊗ₘ bundleTwist b strand) ≫ (β_ (KirbyTangleCat.mk n) strand).hom ≫
        (β_ strand (KirbyTangleCat.mk n)).hom := by
  let := signedBraiding b
  have h := Curl.curl_tensor (cupAt (KirbyTangleCat.mk n)) (capAt ⟨n⟩) cupOne capOne
  rw [← curl_transport (show strand ⊗ (KirbyTangleCat.mk n) = ⟨n + 1⟩ from
    congrArg mk (Nat.add_comm 1 n))] at h
  rw [tensorHom_def', Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
  rw [bundleTwist_eq_curl, bundleTwist_eq_curl, bundleTwist_eq_curl]
  change @Curl.curl _ _ _ (signedBraiding b) ⟨n + 1⟩ ⟨n + 1⟩ (cupAt ⟨n + 1⟩) (capAt ⟨n + 1⟩) = _
  rw [nestedCup_strand, nestedCap_strand]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    · rw [cupAt_succ]
      simp only [associator_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
      simp
    · rw [capAt_succ]
      simp only [associator_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
      simp
  · simp

/-- The double crossing undone by the opposite sign. -/
theorem signedBraiding_omega (b : Bool) (A B : KirbyTangleCat) :
    letI := signedBraiding b
    (β_ A B).hom ≫ (β_ B A).hom = @ActionAlgebra.omega _ _ _ (signedBraiding (!b)) A B := by
  cases b <;> rfl

/-- The curl of two bundles side by side. -/
theorem bundleTwist_tensor (b : Bool) (A B : KirbyTangleCat) :
    bundleTwist b (A ⊗ B) = (bundleTwist b A ⊗ₘ bundleTwist b B) ≫
      @ActionAlgebra.omega _ _ _ (signedBraiding (!b)) A B := by
  let := signedBraiding (!b)
  obtain ⟨n⟩ := B
  induction n with
  | zero =>
    change bundleTwist b (A ⊗ 𝟙_ KirbyTangleCat) =
      (bundleTwist b A ⊗ₘ bundleTwist b (𝟙_ KirbyTangleCat)) ≫
        ActionAlgebra.omega A (𝟙_ KirbyTangleCat)
    rw [bundleTwist_unit, tensorHom_id, MonoidalCategory.whiskerRight_id]
    simp [ActionAlgebra.omega]
    obtain ⟨m⟩ := A
    rw [rightUnitor_eq]
    simp
    erw [Category.id_comp]
    rfl
  | succ n ih =>
    have e : bundleTwist b (A ⊗ ((KirbyTangleCat.mk n) ⊗ strand)) =
        (α_ A ⟨n⟩ strand).inv ≫ bundleTwist b ((A ⊗ ⟨n⟩) ⊗ strand) ≫ (α_ A ⟨n⟩ strand).hom := by
      have h : ∀ {P Q : KirbyTangleCat} (h : P = Q),
          bundleTwist b Q = eqToHom h.symm ≫ bundleTwist b P ≫ eqToHom h := by
        intro P Q h
        subst h
        simp
      rw [associator_eq]
      exact h (congrArg mk (Nat.add_assoc _ _ _))
    change bundleTwist b (A ⊗ ((KirbyTangleCat.mk n) ⊗ strand)) = (bundleTwist b A ⊗ₘ
      bundleTwist b ((KirbyTangleCat.mk n) ⊗ strand)) ≫ ActionAlgebra.omega A (⟨n⟩ ⊗ strand)
    have hs : ∀ m, bundleTwist b ((KirbyTangleCat.mk m) ⊗ strand) =
        (bundleTwist b ⟨m⟩ ⊗ₘ bundleTwist b strand) ≫ ActionAlgebra.omega ⟨m⟩ strand := by
      intro m
      rw [bundleTwist_succ, signedBraiding_omega]
    rw [e, hs n, show bundleTwist b ((A ⊗ ⟨n⟩) ⊗ strand) =
      (bundleTwist b (A ⊗ ⟨n⟩) ⊗ₘ bundleTwist b strand) ≫ ActionAlgebra.omega (A ⊗ ⟨n⟩) strand
        from hs _, ih]
    have h1 : ∀ (x : A ⊗ ⟨n⟩ ⟶ A ⊗ ⟨n⟩) (y : A ⊗ ⟨n⟩ ⟶ A ⊗ ⟨n⟩) (z : strand ⟶ strand),
        ((x ≫ y) ⊗ₘ z) = (x ⊗ₘ z) ≫ y ▷ strand := fun x y z => by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : ∀ (x : A ⟶ A) (y : (KirbyTangleCat.mk n) ⊗ strand ⟶ ⟨n⟩ ⊗ strand)
        (z : (KirbyTangleCat.mk n) ⊗ strand ⟶ ⟨n⟩ ⊗ strand),
        (x ⊗ₘ y ≫ z) = (x ⊗ₘ y) ≫ A ◁ z := fun x y z => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h1, h2]
    simp only [Category.assoc]
    rw [reassoc_of% (ActionAlgebra.omega_cocycle A (KirbyTangleCat.mk n) strand)]
    simp only [Iso.inv_hom_id, Category.comp_id]
    rw [← associator_inv_naturality_assoc, Iso.inv_hom_id_assoc, ← id_tensorHom A
      (ActionAlgebra.omega (KirbyTangleCat.mk n) strand), ActionAlgebra.omega_natural]

theorem isRingNatural_id (A : KirbyTangleCat) : IsRingNatural (𝟙 A) := fun L M => by simp

theorem isRingNatural_cupAt (A : KirbyTangleCat) : IsRingNatural (cupAt A) := by
  obtain ⟨n⟩ := A
  induction n with
  | zero => exact isRingNatural_id (𝟙_ KirbyTangleCat)
  | succ n ih =>
    rw [cupAt_succ]
    exact ih.comp (((isRingNatural_cupOne.whiskerLeft _).whiskerRight _).comp
      (isRingNatural_eqToHom _))

theorem isRingNatural_capAt (A : KirbyTangleCat) : IsRingNatural (capAt A) := by
  obtain ⟨n⟩ := A
  induction n with
  | zero => exact isRingNatural_id (𝟙_ KirbyTangleCat)
  | succ n ih =>
    rw [capAt_succ]
    exact (isRingNatural_eqToHom _).comp (((isRingNatural_capOne.whiskerLeft _).whiskerRight _).comp
      ih)

theorem isRingNatural_signedBraiding (b : Bool) (A B : KirbyTangleCat) :
    IsRingNatural (@BraidedCategory.braiding _ _ _ (signedBraiding b) A B).hom := by
  cases b
  · exact IsRingNatural.inv (β_ B A) (isRingNatural_braiding B A)
  · exact isRingNatural_braiding A B

/-- A curl passes dotted unknots. -/
theorem isRingNatural_bundleTwist (b : Bool) (A : KirbyTangleCat) :
    IsRingNatural (bundleTwist b A) := by
  rw [bundleTwist_eq_curl]
  simp only [Curl.curl, monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, rightUnitor_eq]
  erw [Category.id_comp]
  exact ((isRingNatural_cupAt A).whiskerLeft A).comp ((isRingNatural_eqToHom _).comp
    (((isRingNatural_signedBraiding b A A).whiskerRight A).comp ((isRingNatural_eqToHom _).comp
      (((isRingNatural_capAt A).whiskerLeft A).comp (isRingNatural_id _)))))

attribute [local instance] strandPairing

theorem bundleTwist_strand (b : Bool) :
    bundleTwist b strand = @Curl.curlRight _ _ _ (signedBraiding b) strand strandPairing := by
  rw [bundleTwist_eq_curl, nestedCup_strand, nestedCap_strand]
  rfl

/-- The positive curl changes sides. -/
theorem curlRight_eq_curlLeft : Curl.curlRight strand = Curl.curlLeft strand := by
  refine (bundleTwist_strand true).symm.trans
    ((homMk_sound KirbyDiagram.TwoDeformation.kink_side).trans ?_)
  simp only [Curl.curlLeft, monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, leftUnitor_eq]
  rw [kinkLeft, homMk_comp, homMk_comp]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

theorem bundleTwist_strand_comp (b : Bool) :
    bundleTwist b strand ≫ bundleTwist (!b) strand = 𝟙 strand := by
  have hK : strand ◁ bundleTwist false strand ≫ ε_ strand strand =
      (β_ strand strand).hom ≫ ε_ strand strand := by
    rw [bundleTwist_strand]
    exact @Curl.whiskerLeft_curlRight_evaluation _ _ _ (signedBraiding false) strand strandPairing
  have h := Curl.curl_inverse curlRight_eq_curlLeft _ hK
  have ht : bundleTwist true strand = Curl.curlRight strand := bundleTwist_strand true
  cases b
  · rw [Bool.not_false, ht]
    exact h.2
  · rw [Bool.not_true, ht]
    exact h.1

/-- The two signs are inverse. -/
theorem bundleTwist_comp (b : Bool) (A : KirbyTangleCat) :
    bundleTwist b A ≫ bundleTwist (!b) A = 𝟙 A := by
  obtain ⟨n⟩ := A
  induction n with
  | zero =>
    change bundleTwist b (𝟙_ KirbyTangleCat) ≫ bundleTwist (!b) (𝟙_ KirbyTangleCat) = 𝟙 _
    rw [bundleTwist_unit, bundleTwist_unit, Category.comp_id]
  | succ n ih =>
    change bundleTwist b ((KirbyTangleCat.mk n) ⊗ strand) ≫
      bundleTwist (!b) ((KirbyTangleCat.mk n) ⊗ strand) = 𝟙 ((KirbyTangleCat.mk n) ⊗ strand)
    rw [bundleTwist_tensor, bundleTwist_tensor, Bool.not_not]
    simp only [Category.assoc]
    rw [← reassoc_of% (@ActionAlgebra.omega_natural _ _ _ (signedBraiding (!b)) _ _ _ _
      (bundleTwist (!b) (KirbyTangleCat.mk n)) (bundleTwist (!b) strand)),
      tensorHom_comp_tensorHom_assoc, ih, bundleTwist_strand_comp, id_tensorHom_id,
      Category.id_comp]
    rw [← signedBraiding_omega b]
    exact @ActionAlgebra.braiding_omega _ _ _ (signedBraiding b) _ _

end Kirby.KirbyTangleCat
