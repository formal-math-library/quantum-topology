/-
Rational sections of the moduli stack of framed local systems.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.Away
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenOrbit
import Canon.Lemmas.FockGoncharov.ModuliStack.RationalPoint
import Canon.Lemmas.FockGoncharov.ModuliStack.ZariskiSheaf

/-!
# Rational sections of the moduli stack

An isomorphism of an open part of affine space with an open part of the moduli stack is a torsor
with an equivariant map to the scheme of framed representations.  On a smaller open part the torsor
has a section, which gives framed representations by matrices of rational functions.

## Main results

* `FockGoncharov.FramedMatrices.exists_framedPoint_eq`: over a local ring the points of the scheme
  of framed representations are given by matrices.
* `FockGoncharov.exists_rationalSection`: the section.
-/

open CategoryTheory ComplementaryLemmas AlgebraicGeometry MvPolynomial

noncomputable section

namespace FockGoncharov

variable {m g n : ℕ}

namespace FramedMatrices

variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra ℚ R] [Algebra ℚ R']

/-- Base change of the points of `X̃` given by matrices. -/
theorem map_framedPoint (f : R →ₐ[ℚ] R') (y : FramedMatrices m g n R) :
    (framedPoints m g n).map (CommAlgCat.ofHom f) (framedPoint y.representation) =
      framedPoint (y.map f.toRingHom).representation := by
  let T := FramedRepresentation.toPointsFunctor (projectiveLinear m) (projectiveBorel m)
    projectiveBorel_le_comap g n (some : Fin n → Option (Fin n))
  have h := NatTrans.naturality_apply T (CommAlgCat.ofHom f) y.representation
  have h1 := congrArg (T.app (.of ℚ R')) (framedReps_map_representation (CommAlgCat.ofHom f) y)
  exact h.symm.trans h1

/-- Over a local ring the points of `X̃` are given by matrices. -/
theorem exists_framedPoint_eq [IsLocalRing R] (s : (framedPoints m g n).obj (.of ℚ R)) :
    ∃ y : FramedMatrices m g n R, framedPoint y.representation = s := by
  obtain ⟨r, hr⟩ := ZariskiSection.surjective_app _ s
  obtain ⟨y, hy⟩ := exists_representation_eq r
  exact ⟨y, hy ▸ hr⟩

end FramedMatrices

/-- **Rational sections.**  A map from an open part of affine space to the moduli stack that is
injective with open image is given, on a smaller open part, by matrices of rational functions. -/
theorem exists_rationalSection {I : Type} {Δ : MvPolynomial I ℚ} (hΔ : Δ ≠ 0) (hn : 0 < n)
    (a : Prestack.QuotientStack (projectiveLinear m) (framedPoints m g n)
      (.of ℚ (Localization.Away Δ)))
    (hinj : ∀ R : CommAlgCat.{0} ℚ, Function.Injective (a.map.app R))
    (hopen : ∀ (R : CommAlgCat.{0} ℚ) (r : (framedPoints m g n).obj R), ∃ J : Ideal R,
      ∀ (R' : CommAlgCat.{0} ℚ) (f : R ⟶ R'),
        (framedPoints m g n).map f r ∈ Set.range (a.map.app R') ↔ J.map f.hom = ⊤) :
    ∃ Δ' : MvPolynomial I ℚ, Δ' ≠ 0 ∧ Δ ∣ Δ' ∧
      ∃ (y : FramedMatrices m g n (Localization.Away Δ'))
        (e : a.tot.obj (.of ℚ (Localization.Away Δ'))),
        a.map.app _ e = framedPoint y.representation ∧
        ∀ p : MvPolynomial I ℚ, (a.proj.app _ e).hom (algebraMap _ _ p) = algebraMap _ _ p := by
  let K := FractionRing (MvPolynomial I ℚ)
  let i {d : MvPolynomial I ℚ} (hd : d ≠ 0) : Localization.Away d →ₐ[ℚ] K := awayInclusion ℚ K hd
  have hi {d : MvPolynomial I ℚ} (hd : d ≠ 0) (q : MvPolynomial I ℚ) :
      i hd (algebraMap _ _ q) = algebraMap _ K q := awayInclusion_algebraMap ℚ hd q
  obtain ⟨e, he⟩ := exists_proj_eq_id ⟨0, hn⟩
    ((Prestack.QuotientStack.pullback (CommAlgCat.ofHom (i hΔ))).obj a)
  obtain ⟨y, hy⟩ := FramedMatrices.exists_framedPoint_eq (a.map.app (.of ℚ K) e.1.1)
  obtain ⟨f, rfl⟩ := y.exists_map_universal_eq
  obtain ⟨d, hd, f', hcd, hf⟩ := exists_awayInclusion_comp_eq f hΔ
  let y := (FramedMatrices.universal m g n).map f'.toRingHom
  have hy1 : (framedPoints m g n).map (CommAlgCat.ofHom (i hd)) (framedPoint y.representation) =
      a.map.app (.of ℚ K) e.1.1 := by
    rw [FramedMatrices.map_framedPoint, ← hy, ← hf]
    rfl
  obtain ⟨J, hJ⟩ := hopen (.of ℚ (Localization.Away d)) (framedPoint y.representation)
  obtain ⟨p, hp, hpJ⟩ : ∃ p : MvPolynomial I ℚ, p ≠ 0 ∧
      algebraMap _ (Localization.Away d) p ∈ J := by
    have h1 := (hJ (.of ℚ K) (CommAlgCat.ofHom (i hd))).1 ⟨_, hy1.symm⟩
    have hJ0 : J ≠ ⊥ := by
      rintro rfl
      rw [Ideal.map_bot] at h1
      exact bot_ne_top (α := Ideal K) h1
    obtain ⟨x, hxJ, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    obtain ⟨⟨q, t⟩, h⟩ := IsLocalization.surj (Submonoid.powers d) x
    refine ⟨q, fun hq => hx ?_, h ▸ J.mul_mem_right _ hxJ⟩
    rw [hq, map_zero] at h
    exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 h
  have hp' : d * p ≠ 0 := mul_ne_zero hd hp
  let j : Localization.Away d →ₐ[ℚ] Localization.Away (d * p) :=
    (IsLocalization.Away.awayToAwayRight d p).toRatAlgHom
  have hj (q : MvPolynomial I ℚ) : j (algebraMap _ _ q) = algebraMap _ _ q :=
    IsLocalization.Away.awayToAwayRight_eq d p q
  have hij : (i hp').comp j = i hd := AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (.powers d) (RingHom.ext fun q =>
      (congrArg (i hp') (hj q)).trans ((hi hp' q).trans (hi hd q).symm)))
  obtain ⟨e', he'⟩ := (hJ (.of ℚ (Localization.Away (d * p))) (CommAlgCat.ofHom j)).2
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hpJ) (by
      change IsUnit (j _)
      rw [hj]
      exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left p d))
        (IsLocalization.Away.algebraMap_isUnit (d * p))))
  have he2 : a.tot.map (CommAlgCat.ofHom (i hp')) e' = e.1.1 := hinj _ (by
    refine (NatTrans.naturality_apply a.map (CommAlgCat.ofHom (i hp')) e').trans ?_
    rw [he', ← hy1, ← hij, ← comp_apply, ← Functor.map_comp]
    rfl)
  refine ⟨d * p, hp', hcd.mul_right p, y.map j.toRingHom, e',
    he'.trans (FramedMatrices.map_framedPoint j y), fun q => ?_⟩
  have h1 : e.1.2 = 𝟙 (CommAlgCat.of ℚ K) := he
  have h2 : a.proj.app _ e.1.1 = CommAlgCat.ofHom (i hΔ) ≫ e.1.2 := e.2
  have h3 : a.proj.app _ (a.tot.map (CommAlgCat.ofHom (i hp')) e') =
      (a.proj.app _ e' : .of ℚ (Localization.Away Δ) ⟶ _) ≫ CommAlgCat.ofHom (i hp') :=
    NatTrans.naturality_apply a.proj (CommAlgCat.ofHom (i hp')) e'
  rw [he2, h2, h1, Category.comp_id] at h3
  have h4 : i hΔ (algebraMap _ _ q) = i hp' ((a.proj.app _ e').hom (algebraMap _ _ q)) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h3) (algebraMap (MvPolynomial I ℚ) _ q)
  exact awayInclusion_injective ℚ hp' (h4.symm.trans ((hi hΔ q).trans (hi hp' q).symm))

end FockGoncharov
