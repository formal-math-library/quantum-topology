import Canon.Lemmas.ClassicalLanglands.Picard.AffineHoms
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PicardFamily
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingGm

/-!
# Line bundles on affine schemes are lines

The line bundles on the spectrum of an algebra are its invertible modules: global sections are an
equivalence of the stack of line bundles on affine schemes with the prestack of lines.

Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tag 01I6 and Tag 05JM; Colliot-Thélène, Skorobogatov, The
Brauer–Grothendieck group, Definition 2.5.1; Ribet, Stein, Modular Forms, Hecke Operators, and
Modular Abelian Varieties, 9.4.2.

## Main definitions

* `LanglandsStatement.gmLine k`: the global sections of line bundles on affine schemes, as a line.

## Main results

* `LanglandsStatement.reachesPoints_toLines_gmLine`: every line is one of global sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite

namespace LanglandsStatement

/-- The elements of the target of a morphism of lines are combinations of images. -/
theorem LinePoint.Hom.induction {k : Type u} [CommRing k] {M N : LinePoint k}
    (g : LinePoint.Hom M N) {p : N.module → Prop} (h : ∀ x, p (g.map x)) (h₀ : p 0)
    (h₁ : ∀ a b, p a → p b → p (a + b)) (h₂ : ∀ (c : N.base) a, p a → p (c • a)) (y : N.module) :
    p y :=
  Submodule.span_induction (p := fun y _ => p y) (Set.forall_mem_range.2 h) h₀
    (fun a b _ _ => h₁ a b) (fun c a _ => h₂ c a) (g.span_range.ge (Submodule.mem_top (x := y)))

open LanglandsSpectral.RK1 AlgebraicGeometry.LineBundleTensor LanglandsTheory.BunPicard

variable (k : Type u) [Field k]

/-- The universal line bundle over the stack of line bundles along the identity. -/
private def bundleModule : StackModule (StackLine.spectra (LineBundleTensor.bundlePrestack
    (Over.forget (Spec (CommRingCat.of k))) (algSpec (CommRingCat.of k)).rightOp)) :=
  .ofIsPullbackComp (fun b => b.unop.fiber.of.obj) (fun g => pointHom g.unop)
    (fun g => isIso_pointHom g.unop) (fun g h _ => isPullbackComp_pointHom h.unop g.unop)
    fun b => b.unop.fiber.of.property.isQuasicoherent

/-- The universal line bundle over the stack of line bundles on affine schemes. -/
def gmModule : StackModule (StackLine.spectra (classifyingGm (CommRingCat.of k))) :=
  bundleModule k

theorem isLineBundle_gmModule : (gmModule k).IsLineBundle :=
  ⟨fun y => StatementNotions.isLocallyFreeOfRank_one y.unop.fiber.of.property⟩

/-- **The global sections** of line bundles on affine schemes, as a line. -/
def gmLine : StackLine (classifyingGm (CommRingCat.of k)) :=
  .ofBundle (isLineBundle_gmModule k)

variable {k} {R S : CommAlgCat.{u} k}

/-- The module of a line bundle on the spectrum of an algebra. -/
def specBundle (M : (classifyingGmPoints (CommRingCat.of k)).obj ⟨R⟩) :
    (Spec (CommRingCat.of R)).Modules :=
  M.of.obj

theorem isInvertible_specBundle (M : (classifyingGmPoints (CommRingCat.of k)).obj ⟨R⟩) :
    (specBundle M).IsInvertible :=
  M.of.property

instance (M : (classifyingGmPoints (CommRingCat.of k)).obj ⟨R⟩) :
    (specBundle M).IsQuasicoherent :=
  (isInvertible_specBundle M).isQuasicoherent

/-- A map of algebras as a map of rings. -/
abbrev specRingHom (f : R ⟶ S) : CommRingCat.of R ⟶ CommRingCat.of S :=
  CommRingCat.ofHom f.hom.toRingHom

instance : (gmLine k).toLines.toFunctor.Faithful where
  map_injective {a b} φ ψ h := by
    obtain ⟨R, M⟩ := a
    obtain ⟨S, N⟩ := b
    obtain ⟨f, e⟩ := φ
    obtain ⟨g, e'⟩ := ψ
    obtain rfl : f = g := congrArg LinePoint.Hom.base h
    obtain rfl : e = e' := Core.hom_ext (ObjectProperty.hom_ext _
      (Scheme.Modules.pullback_specMap_hom_ext (M := specBundle M) (specRingHom f)
        fun x => congrArg (fun g : LinePoint.Hom _ _ => g.map x) h))
    rfl

instance : (gmLine k).toLines.toFunctor.Full where
  map_surjective {a b} (g : LinePoint.Hom _ _) := by
    obtain ⟨R, M⟩ := a
    obtain ⟨S, N⟩ := b
    let f : R ⟶ S := g.base
    let z : Γ(specBundle M, ⊤) →+ Γ(specBundle N, ⊤) := g.map.toAddMonoidHom
    obtain ⟨θ, hθ⟩ := Scheme.Modules.exists_pullback_specMap_hom (M := specBundle M)
      (specRingHom f) z fun r x => g.map.map_smulₛₗ r x
    have hs : Function.Surjective (θ.app ⊤) :=
      g.induction (p := fun y => ∃ x, θ.app ⊤ x = y) (fun x => ⟨_, hθ x⟩)
        ⟨0, map_zero (θ.app ⊤).hom⟩
        (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, (map_add (θ.app ⊤).hom a b).trans (congrArg₂ _ ha hb)⟩)
        fun c _ ⟨a, ha⟩ => ⟨(Scheme.ΓSpecIso (CommRingCat.of S)).inv c • a,
          (Scheme.Modules.Hom.app_smul θ _ _).trans (congrArg (_ • ·) ha)⟩
    have h := ((isInvertible_specBundle M).pullback
      (Spec.map (specRingHom f))).isIso_of_surjective_top (isInvertible_specBundle N) θ hs
    exact ⟨⟨f, ⟨ObjectProperty.isoMk _ (@asIso _ _ _ _ θ h)⟩⟩, LinePoint.Hom.ext_apply rfl hθ⟩

variable (k) in
/-- **Every line is that of a line bundle on the spectrum.** -/
theorem reachesPoints_toLines_gmLine : ReachesPoints (gmLine k).toLines := fun (L : LinePoint k) =>
  by
  let M : ModuleCat.{u} (CommRingCat.of L.base) := L.module
  have : Module.Invertible (CommRingCat.of L.base) M := L.invertible
  let x : (classifyingGm (CommRingCat.of k)).obj :=
    ⟨L.base, ⟨⟨tilde M, Scheme.Modules.isInvertible_tilde M⟩⟩⟩
  let φ : (gmLine k).toLines.obj x ⟶ L := show LinePoint.Hom _ _ from
    { base := 𝟙 L.base
      map :=
        { toFun := (tilde.isoTop M).inv.hom
          map_add' := map_add (tilde.isoTop M).inv.hom
          map_smul' := fun r y => (congrArg (tilde.isoTop M).inv.hom
            (Scheme.Modules.smul_Spec_top (tilde M) r y).symm).trans
              ((tilde.isoTop M).inv.hom.map_smul r y) }
      span_range := top_unique fun y _ => Submodule.subset_span
        ⟨(tilde.isoTop M).hom.hom y, congr($((tilde.isoTop M).hom_inv_id) y)⟩ }
  exact ⟨x, φ, IsHomLift.map (linePrestack k).p φ⟩

end LanglandsStatement

end
