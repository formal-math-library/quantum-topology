import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Mathlib.RingTheory.RingHom.Etale

/-!
# Elliptic curves classified by étale maps

Elliptic curves can be pulled back along ring homomorphisms.  If a curve over `R` is classified by
an étale map to the moduli stack, its pullback to an `R`-algebra is so if and only if the algebra is
étale.

## Main results

* `AlgebraicGeometry.EllipticCurve.Total.exists_baseChange`: the pullback of an elliptic curve.
* `AlgebraicGeometry.EllipticCurve.IsEtaleClassified.of_etale`,
  `AlgebraicGeometry.EllipticCurve.IsEtaleClassified.etale`: the criterion.
-/

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.EllipticCurve

namespace Total

variable {X Y Z : Total.{u}}

/-- Morphisms of elliptic curves over different rings are determined by the ring homomorphism and
their composite with a given morphism. -/
theorem existsUnique_hom (f : Y ⟶ X) (h : Z ⟶ X) (σ : Y.R ⟶ Z.R) (hσ : f.ring ≫ σ = h.ring) :
    ∃! k : Z ⟶ Y, k.ring = σ ∧ k ≫ f = h := by
  have w : h.map ≫ X.E.obj.right.hom = (Z.E.obj.right.hom ≫ Spec.map σ) ≫ Spec.map f.ring := by
    rw [Category.assoc, ← Spec.map_comp, hσ, h.isPullback.w]
  have hk : IsPullback (f.isPullback.lift h.map _ w) Z.E.obj.right.hom Y.E.obj.right.hom
      (Spec.map σ) := by
    refine .of_right ?_ (f.isPullback.lift_snd _ _ _) f.isPullback
    rw [f.isPullback.lift_fst, ← Spec.map_comp, hσ]
    exact h.isPullback
  have hone : ∀ W : Total.{u}, W.E.obj.hom.left ≫ W.E.obj.right.hom = 𝟙 _ := fun W =>
    Over.w W.E.obj.hom
  refine ⟨⟨σ, f.isPullback.lift h.map _ w, hk, f.isPullback.hom_ext ?_ ?_⟩,
    ⟨rfl, Hom.ext hσ (f.isPullback.lift_fst _ _ _)⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, f.isPullback.lift_fst, f.zero_comp, h.zero_comp, ← hσ,
      Spec.map_comp, Category.assoc]
  · rw [Category.assoc, Category.assoc, f.isPullback.lift_snd, hone]
    exact (congrArg (· ≫ Spec.map σ) (hone Z)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · rintro k ⟨rfl, rfl⟩
    exact Hom.ext rfl (f.isPullback.hom_ext (f.isPullback.lift_fst _ _ _).symm
      (k.isPullback.w.trans (f.isPullback.lift_snd _ _ _).symm))

/-- The pullback of an elliptic curve along a ring homomorphism. -/
theorem exists_baseChange (X : Total.{u}) {R : CommRingCat.{u}} (φ : X.R ⟶ R) :
    ∃ (E : EllipticCurve R) (f : (⟨R, E⟩ : Total.{u}) ⟶ X), f.ring = φ := by
  let F := Over.pullback (Spec.map φ)
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := 1)
  obtain ⟨h₁, h₂, h₃, g, hg⟩ := X.E.property
  refine ⟨⟨Under.mk (Functor.LaxMonoidal.ε F ≫ F.map X.E.obj.hom),
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) h₁,
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) h₂,
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) h₃, F.grpObjObj, ?_⟩,
    ⟨φ, pullback.fst _ _, IsPullback.of_hasPullback _ _, ?_⟩, rfl⟩
  · exact congrArg (Functor.LaxMonoidal.ε F ≫ F.map ·) hg
  · change ((Functor.LaxMonoidal.ε F).left ≫ (F.map X.E.obj.hom).left) ≫ pullback.fst _ _ = _
    rw [Over.ε_pullback_left, Category.assoc, IsIso.inv_comp_eq]
    exact (pullback.lift_fst _ _ _).trans ((congrArg (· ≫ X.E.obj.hom.left)
      ((Category.comp_id _).symm.trans pullback.condition)).trans (Category.assoc _ _ _))

end Total

variable {X Y : Total.{u}}

open Total

/-- A curve over an étale algebra is classified by an étale map if the given curve is. -/
theorem IsEtaleClassified.of_etale (hX : IsEtaleClassified X) (f : Y ⟶ X)
    (hf : f.ring.hom.Etale) : IsEtaleClassified Y := by
  let := f.ring.hom.toAlgebra
  have : Algebra.Etale X.R Y.R := hf
  have := hX.1
  refine ⟨.trans ℤ X.R Y.R, fun A B q hq hk g => ?_⟩
  obtain ⟨h, hh, hu⟩ := hX.2 q hq hk (g ≫ f)
  have hr : h.ring ≫ q.ring = f.ring ≫ g.ring := congrArg Hom.ring hh
  let := h.ring.hom.toAlgebra
  let := (f.ring ≫ g.ring).hom.toAlgebra
  let g' : Y.R →ₐ[X.R] B.R := ⟨g.ring.hom, fun _ => rfl⟩
  let q' : A.R →ₐ[X.R] B.R := ⟨q.ring.hom, fun x => congrArg (fun φ => φ.hom x) hr⟩
  have hk' : IsNilpotent (RingHom.ker q') := ⟨2, hk⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective g' q' hq hk'
  obtain ⟨k, ⟨hkr, hkf⟩, hku⟩ := existsUnique_hom f h (CommRingCat.ofHom σ.toRingHom)
    (CommRingCat.hom_ext σ.comp_algebraMap)
  refine ⟨k, (existsUnique_hom f (g ≫ f) g.ring rfl).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩, fun l hl => ?_⟩
  · change k.ring ≫ q.ring = g.ring
    rw [hkr]
    exact CommRingCat.hom_ext (RingHom.ext
      (Algebra.FormallySmooth.liftOfSurjective_apply g' q' hq hk'))
  · rw [Category.assoc, hkf, hh]
  · have hlf : l ≫ f = h := hu _ (by rw [← hl, Category.assoc])
    let l' : Y.R →ₐ[X.R] A.R :=
      ⟨l.ring.hom, fun x => congrArg (fun φ : A ⟶ X => φ.ring.hom x) hlf⟩
    refine hku l ⟨CommRingCat.hom_ext (congrArg (fun φ : Y.R →ₐ[X.R] A.R => φ.toRingHom)
      (Algebra.FormallyUnramified.lift_unique' q' hk' l' σ (AlgHom.ext fun x => ?_))), hlf⟩
    exact (congrArg (fun φ : B ⟶ Y => φ.ring.hom x) hl).trans
      (Algebra.FormallySmooth.liftOfSurjective_apply g' q' hq hk' x).symm

/-- Morphisms between curves classified by étale maps are étale. -/
theorem IsEtaleClassified.etale (hX : IsEtaleClassified X) (hY : IsEtaleClassified Y) (f : Y ⟶ X) :
    f.ring.hom.Etale := by
  let := f.ring.hom.toAlgebra
  have := hX.1
  have := hY.1
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ I hI => ?_,
    .of_restrict_scalars_finitePresentation ℤ X.R Y.R⟩
  obtain ⟨E, a, ha⟩ := exists_baseChange X (CommRingCat.ofHom (algebraMap X.R B))
  obtain ⟨E', q, hq⟩ := exists_baseChange ⟨.of B, E⟩ (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hqs : Function.Surjective q.ring.hom := by
    rw [hq]
    exact Ideal.Quotient.mk_surjective
  have hqk : RingHom.ker q.ring.hom ^ 2 = ⊥ := by
    rw [hq]
    exact (congrArg (· ^ 2) Ideal.mk_ker).trans hI
  have hσ : ∀ σ : Y.R →ₐ[X.R] B, ∃ k : (⟨.of B, E⟩ : Total) ⟶ Y,
      k.ring = CommRingCat.ofHom σ.toRingHom ∧ k ≫ f = a := fun σ =>
    (existsUnique_hom f a _ ((CommRingCat.hom_ext σ.comp_algebraMap).trans ha.symm)).exists
  refine ⟨fun σ τ h => ?_, fun τ => ?_⟩
  · obtain ⟨k, hk, hkf⟩ := hσ σ
    obtain ⟨l, hl, hlf⟩ := hσ τ
    have hkl : q ≫ k = q ≫ l := (existsUnique_hom f (q ≫ a) (q ≫ l).ring (by
      rw [← hlf]; rfl)).unique ⟨by
        change k.ring ≫ q.ring = l.ring ≫ q.ring
        rw [hk, hl, hq]
        exact CommRingCat.hom_ext (congrArg (fun φ : Y.R →ₐ[X.R] B ⧸ I => φ.toRingHom) h), by
          rw [Category.assoc, hkf]⟩ ⟨rfl, by rw [Category.assoc, hlf]⟩
    have := (hY.2 q hqs hqk (q ≫ l)).unique hkl rfl
    rw [this, hl] at hk
    exact AlgHom.ext fun x => congrArg (fun φ => φ.hom x) hk.symm
  · obtain ⟨g, ⟨hg, hgf⟩, -⟩ := existsUnique_hom f (q ≫ a) (CommRingCat.ofHom τ.toRingHom) (by
      change _ = a.ring ≫ q.ring
      rw [ha, hq]
      exact CommRingCat.hom_ext τ.comp_algebraMap)
    obtain ⟨h, hh, -⟩ := hY.2 q hqs hqk g
    have hf : h ≫ f = a := (hX.2 q hqs hqk (q ≫ a)).unique (by rw [← hgf, ← hh, Category.assoc]) rfl
    have hr : f.ring ≫ h.ring = CommRingCat.ofHom (algebraMap X.R B) :=
      (congrArg Hom.ring hf).trans ha
    have hr' : h.ring ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
        CommRingCat.ofHom τ.toRingHom := by
      rw [← hq, ← hg, ← hh]
      rfl
    exact ⟨⟨h.ring.hom, fun x => congrArg (fun φ => φ.hom x) hr⟩,
      AlgHom.ext fun x => congrArg (fun φ => φ.hom x) hr'⟩

end AlgebraicGeometry.EllipticCurve
