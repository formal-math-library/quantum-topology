/-
Open immersions into the moduli stack of framed representations.
-/
import Canon.Lemmas.ComplementaryLemmas.GeometricSpace.Points
import Canon.Lemmas.ComplementaryLemmas.Torsor.Trivial
import Canon.Lemmas.FockGoncharov.ModuliStack.Generators
import Canon.Lemmas.FockGoncharov.ModuliStack.Gluing
import Canon.Lemmas.FockGoncharov.ModuliStack.ZariskiSheaf

/-!
# Families of framed representations

A framed representation into `PGL_m(A)` gives a map from `Spec A` to the moduli stack `[X̃/PGL_m]`:
the trivial torsor with its orbit map to the scheme `X̃` of framed representations.

## Main definitions

* `FockGoncharov.framedReps m g n`: framed representations as a functor on algebras.
* `FockGoncharov.orbitMap σ`: the orbit map `(b, v) ↦ b • v(σ)` of a framed representation over `A`.
* `FockGoncharov.toQuotientStack σ`: the map from `Spec A` to the moduli stack.

## Main statements

* `FockGoncharov.injective_toQuotientStack_map`: if over local rings the orbit map is injective, it
  is injective over all rings.
* `FockGoncharov.isOpenSub_range_toQuotientStack_map`: if moreover its image contains with a
  field-valued point all points near it, the image is open.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Prestack ComplementaryLemmas

noncomputable section

namespace FockGoncharov

variable {m g n : ℕ}

/-- The framed representations into `PGL_m(R)`. -/
abbrev framedReps (m g n : ℕ) : CommAlgCat.{0} ℚ ⥤ Type :=
  FramedRepresentation.cosetPointsFunctor (projectiveLinear m) (projectiveBorel m)
    projectiveBorel_le_comap g n (some : Fin n → Option (Fin n))

instance (R : CommAlgCat.{0} ℚ) :
    MulAction ((projectiveLinear m).obj R) ((framedReps m g n).obj R) :=
  inferInstanceAs (MulAction ((projectiveLinear m).obj R)
    (FramedRepresentation ((projectiveLinear m).obj R) (projectiveBorel m R) g n _))

theorem framedReps_map_smul {R S : CommAlgCat.{0} ℚ} (φ : R ⟶ S) (b : (projectiveLinear m).obj R)
    (r : (framedReps m g n).obj R) :
    (framedReps m g n).map φ (b • r) =
      ((projectiveLinear m).map φ).hom b • (framedReps m g n).map φ r :=
  FramedRepresentation.mapPoints_smul φ (projectiveBorel_le_comap φ) b r

variable (m) in
/-- The product of `PGL_m` and an affine scheme, through its points. -/
def trivialTorsor (A : CommAlgCat.{0} ℚ) : CommAlgCat.{0} ℚ ⥤ Type where
  obj R := (projectiveLinear m).obj R × (A ⟶ R)
  map φ := TypeCat.ofHom fun p => (((projectiveLinear m).map φ).hom p.1, p.2 ≫ φ)
  map_id R := ConcreteCategory.hom_ext (C := Type) _ _ fun p =>
    Prod.ext (congrArg (fun f => f.hom p.1) ((projectiveLinear m).map_id R)) (Category.comp_id p.2)
  map_comp φ ψ := ConcreteCategory.hom_ext (C := Type) _ _ fun p =>
    Prod.ext (congrArg (fun f => f.hom p.1) ((projectiveLinear m).map_comp φ ψ))
      (Category.assoc p.2 φ ψ).symm

instance (A R : CommAlgCat.{0} ℚ) :
    MulAction ((projectiveLinear m).obj R) ((trivialTorsor m A).obj R) where
  smul b p := (b * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul b c p := Prod.ext (mul_assoc b c p.1) rfl

variable {A R : CommAlgCat.{0} ℚ}

/-- Jointly injective maps of algebras separate the points of the trivial torsor. -/
theorem trivialTorsor_ext {ι : Type*} {S : ι → CommAlgCat.{0} ℚ} (φ : ∀ t, R ⟶ S t)
    (hφ : ∀ x y : R, (∀ t, (φ t).hom x = (φ t).hom y) → x = y) {p q : (trivialTorsor m A).obj R}
    (h : ∀ t, (trivialTorsor m A).map (φ t) p = (trivialTorsor m A).map (φ t) q) : p = q :=
  Prod.ext (MatrixAut.eq_of_forall_map_eq (φ := fun t => (φ t).hom.toRingHom) hφ
    fun t => congrArg Prod.fst (h t)) (CommAlgCat.hom_ext (AlgHom.ext fun x => hφ _ _ fun t =>
      congrArg (fun p => p.2.hom x) (h t)))

/-- The points of the trivial torsor glue. -/
theorem exists_trivialTorsor_map_eq {s : Set R} (hs : Ideal.span s = ⊤)
    (e : ∀ f : s, (trivialTorsor m A).obj (.of ℚ (Localization.Away f.1)))
    (he : ∀ (f g : s) (S : CommAlgCat.{0} ℚ) (a : .of ℚ (Localization.Away f.1) ⟶ S)
      (b : .of ℚ (Localization.Away g.1) ⟶ S), toAway f.1 ≫ a = toAway g.1 ≫ b →
        (trivialTorsor m A).map a (e f) = (trivialTorsor m A).map b (e g)) :
    ∃ p : (trivialTorsor m A).obj R, ∀ f : s, (trivialTorsor m A).map (toAway f.1) p = e f := by
  obtain ⟨b, hb⟩ := MatrixAut.exists_map_eq hs (fun f => (e f).1) fun f g S a b hab =>
    congrArg Prod.fst (he f g S a b hab)
  obtain ⟨w, hw⟩ := exists_algebraMap_eq hs (fun f => (e f).2.hom) fun f g S a b hab t =>
    congrArg (fun p => p.2.hom t) (he f g S a b hab)
  have hext := eq_of_forall_algebraMap_eq hs
  let v : A →ₐ[ℚ] R :=
    { toFun := w
      map_one' := hext _ _ fun f => by rw [hw, map_one, map_one]
      map_mul' := fun x y => hext _ _ fun f => by rw [hw, map_mul, map_mul, hw, hw]
      map_zero' := hext _ _ fun f => by rw [hw, map_zero, map_zero]
      map_add' := fun x y => hext _ _ fun f => by rw [hw, map_add, map_add, hw, hw]
      commutes' := fun c => hext _ _ fun f => by
        rw [hw, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  exact ⟨(b, CommAlgCat.ofHom v), fun f => Prod.ext (hb f)
    (CommAlgCat.hom_ext (AlgHom.ext fun x => hw x f))⟩

/-- The **orbit map** `(b, v) ↦ b • v(σ)` of a framed representation `σ` over `A`. -/
def orbitMap (σ : (framedReps m g n).obj A) : trivialTorsor m A ⟶ framedReps m g n where
  app R := TypeCat.ofHom fun p : (projectiveLinear m).obj R × (A ⟶ R) =>
    p.1 • (framedReps m g n).map p.2 σ
  naturality R S φ := ConcreteCategory.hom_ext (C := Type) _ _ fun p => by
    change ((projectiveLinear m).map φ).hom p.1 • (framedReps m g n).map (p.2 ≫ φ) σ =
      (framedReps m g n).map φ (p.1 • (framedReps m g n).map p.2 σ)
    rw [framedReps_map_smul, Functor.map_comp_apply]

/-- The map from `Spec A` to the **moduli stack** `[X̃/PGL_m]` given by a framed representation over
`A`: the trivial torsor with the orbit map. -/
def toQuotientStack (σ : (framedReps m g n).obj A) :
    QuotientStack (projectiveLinear m) (framedPoints m g n) A where
  tot := trivialTorsor m A
  proj := { app R := TypeCat.ofHom Prod.snd }
  isTorsor := Torsor.isTorsor_of_equiv_prod (fun R => Equiv.refl _) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  map := orbitMap σ ≫ toZariskiSheaf (framedReps m g n)
  map_smul R b p := ZariskiSection.ext (F := framedReps m g n) (funext fun q => by
    change (framedReps m g n).map (toAtPrime q) ((b * p.1) • (framedReps m g n).map p.2 σ) =
      ((projectiveLinear m).map (toAtPrime q)).hom b •
        (framedReps m g n).map (toAtPrime q) (p.1 • (framedReps m g n).map p.2 σ)
    rw [← framedReps_map_smul, mul_smul])

variable {σ : (framedReps m g n).obj A}

/-- If over local rings different points of `PGL_m × Spec A` give different framed representations,
then over all rings. -/
theorem injective_toQuotientStack_map
    (h : ∀ (R : CommAlgCat.{0} ℚ) [IsLocalRing R] (v v' : A ⟶ R) (b : (projectiveLinear m).obj R),
      b • (framedReps m g n).map v σ = (framedReps m g n).map v' σ → v = v' ∧ b = 1) :
    Function.Injective ((toQuotientStack σ).map.app R) := by
  intro (p : (trivialTorsor m A).obj R) (q : (trivialTorsor m A).obj R) hpq
  refine trivialTorsor_ext (S := fun t : PrimeSpectrum R => _) toAtPrime (fun x y hxy => ?_)
    fun t => ?_
  · refine sub_eq_zero.1 (eq_zero_of_localization _ fun J hJ => ?_)
    rw [map_sub, sub_eq_zero]
    exact hxy ⟨J, hJ.isPrime⟩
  · have : IsLocalRing (CommAlgCat.of ℚ (Localization.AtPrime t.asIdeal)) :=
      inferInstanceAs (IsLocalRing (Localization.AtPrime t.asIdeal))
    have h1 : (framedReps m g n).map (toAtPrime t) ((orbitMap σ).app R p) =
        (framedReps m g n).map (toAtPrime t) ((orbitMap σ).app R q) :=
      congrFun (congrArg ZariskiSection.germ hpq) t
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h1
    have key (p q : (trivialTorsor m A).obj (.of ℚ (Localization.AtPrime t.asIdeal)))
        (h1 : (orbitMap σ).app _ p = (orbitMap σ).app _ q) : p = q := by
      obtain ⟨b, v⟩ := p
      obtain ⟨c, w⟩ := q
      change b • (framedReps m g n).map v σ = c • (framedReps m g n).map w σ at h1
      rw [← inv_smul_eq_iff, smul_smul] at h1
      obtain ⟨h2, h3⟩ := h _ _ _ _ h1
      exact Prod.ext (inv_mul_eq_one.1 h3).symm h2
    exact key _ _ h1

/-- If the image of the orbit map contains with a field-valued point all points near it, then it is
an open part of the scheme of framed representations. -/
theorem isOpenSub_range_toQuotientStack_map
    (hinj : ∀ R, Function.Injective ((toQuotientStack σ).map.app R))
    (h : ∀ (R K : CommAlgCat.{0} ℚ) (f : R ⟶ K) (r : (framedReps m g n).obj R), IsField K →
      (framedReps m g n).map f r ∈ Set.range ((orbitMap σ).app K) →
        ∃ c : R, f.hom c ≠ 0 ∧
          (framedReps m g n).map (toAway c) r ∈ Set.range ((orbitMap σ).app _)) :
    GeometricSpace.IsOpenSub (Subfunctor.range (toQuotientStack σ).map) := by
  let F := framedReps m g n
  let X := zariskiSheaf F
  suffices H : GeometricSpace.IsOpenSub (Subfunctor.range (orbitMap σ ≫ toZariskiSheaf F)) from H
  intro R r
  let s : Set R := {c | X.map (toAway c) r ∈ Set.range ((orbitMap σ ≫ toZariskiSheaf F).app _)}
  refine ⟨Ideal.span s, fun S φ => ⟨?_, fun hJ => ?_⟩⟩
  · rintro ⟨p, hp⟩
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let K : CommAlgCat.{0} ℚ := .of ℚ (S ⧸ M)
    have hK : IsField K := (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).1 hM
    let q : S ⟶ K := CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℚ M)
    obtain ⟨a, ha, y, hy, -⟩ :=
      ZariskiSection.exists_map_toAway_eq r (GeometricSpace.kernel hK (φ ≫ q))
    have hu {x : K} (hx : x ≠ 0) : IsUnit x :=
      let ⟨z, hz⟩ := hK.mul_inv_cancel hx
      IsUnit.of_mul_eq_one _ hz
    let f : .of ℚ (Localization.Away a) ⟶ K := awayLift (φ ≫ q) (hu ha)
    have h1 : F.map f y = (orbitMap σ).app K ((trivialTorsor m A).map q p) := by
      have : IsLocalRing K := @Field.instIsLocalRing _ hK.toField
      refine ZariskiSection.injective_app F ?_
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply, ← hy,
        ← Functor.map_comp_apply, toAway_awayLift, Functor.map_comp_apply]
      exact congrArg (X.map q) hp.symm
    obtain ⟨d, hd, p', hp'⟩ := h _ K f y hK ⟨_, h1.symm⟩
    obtain ⟨N, b, hb⟩ := IsLocalization.Away.surj a d
    -- over the localisation at `a * b` the point lies in the image
    have hc := isUnit_toAway (a * b)
    rw [map_mul, IsUnit.mul_iff] at hc
    let e : CommAlgCat.of ℚ (Localization.Away a) ⟶ CommAlgCat.of ℚ (Localization.Away (a * b)) :=
      awayLift (toAway (a * b)) hc.1
    have hed : IsUnit (e.hom d) := by
      have h2 : IsUnit (e.hom (algebraMap R _ b)) :=
        (congrArg (fun g => IsUnit (g.hom b)) (toAway_awayLift (toAway (a * b)) hc.1)).mpr hc.2
      rw [← hb, map_mul] at h2
      exact isUnit_of_mul_isUnit_left h2
    have hs : a * b ∈ s := by
      refine ⟨(trivialTorsor m A).map (awayLift e hed) p', ?_⟩
      rw [NatTrans.naturality_apply]
      change X.map _ ((toZariskiSheaf F).app _ ((orbitMap σ).app _ p')) = _
      rw [hp', NatTrans.naturality_apply, ← hy, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        toAway_awayLift, toAway_awayLift]
    have h2 : (φ ≫ q).hom (a * b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_map_of_mem φ.hom (Ideal.subset_span hs)))
    have := hK.isDomain
    have h3 : f.hom d * f.hom (algebraMap R _ a) ^ N = f.hom (algebraMap R _ b) := by
      rw [← hb, map_mul, map_pow]
    have h4 (x : R) : f.hom (algebraMap R _ x) = (φ ≫ q).hom x :=
      congrArg (fun g => g.hom x) (toAway_awayLift (φ ≫ q) (hu ha))
    rw [map_mul, mul_eq_zero, or_iff_right (a := (φ ≫ q).hom a = 0) ha] at h2
    rw [h4, h4, h2] at h3
    exact mul_ne_zero hd (pow_ne_zero N ha) h3
  · have hs : Ideal.span (φ.hom '' s) = ⊤ := by rw [← hJ, Ideal.map_span]
    have hr (f : φ.hom '' s) : ∃ p : (trivialTorsor m A).obj (.of ℚ (Localization.Away f.1)),
        (orbitMap σ ≫ toZariskiSheaf F).app _ p = X.map (toAway f.1) (X.map φ r) := by
      obtain ⟨_, c, ⟨p, hp⟩, rfl⟩ := f
      have hu : IsUnit ((φ ≫ toAway (φ.hom c)).hom c) := isUnit_toAway (φ.hom c)
      refine ⟨(trivialTorsor m A).map (awayLift _ hu) p, ?_⟩
      rw [NatTrans.naturality_apply, hp, ← Functor.map_comp_apply, toAway_awayLift,
        Functor.map_comp_apply]
    choose e he using hr
    obtain ⟨p, hp⟩ := exists_trivialTorsor_map_eq hs e fun f g T a b hab => hinj T <| by
      change (orbitMap σ ≫ toZariskiSheaf F).app T _ = (orbitMap σ ≫ toZariskiSheaf F).app T _
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, he, he, ← Functor.map_comp_apply,
        hab, Functor.map_comp_apply]
    refine ⟨p, ZariskiSection.eq_of_forall_map_toAway_eq hs fun f hf => ?_⟩
    rw [← NatTrans.naturality_apply, hp ⟨f, hf⟩]
    exact he ⟨f, hf⟩

end FockGoncharov
