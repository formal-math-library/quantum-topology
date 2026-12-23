import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant.TrivialBundle

/-!
# Ratios of the determinant line from a trivial bundle

Let a run of modifications lead from a trivial bundle to a bundle `P`.  The ratio of the determinant
line is `det Γ(X, g_P) ⊗ det Γ(X, g_{P⁰})⁻¹`, for the trivial bundle `P⁰`, and a family that
identifies the ratios of the line with relative determinants identifies this with the relative
determinant of the run.

## Main results

* `FurtherNotions.CrossChains.exists_ratio_equiv_adjointRatio`
* `FurtherNotions.CrossChains.exists_runDet_equiv_adjointRatio`
* `FurtherNotions.CrossChains.exists_ratio_equiv`: two lines with families have the same ratios.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral

namespace FurtherNotions.CrossChains

/-- The determinant line is free at a bundle with a section. -/
theorem nonempty_module_equiv_of_section {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    (a : (bunStack X (hopfGroup k H)).obj) {σ : X ⊗ testScheme a.algebra ⟶ a.torsor.tot}
    (hσ : σ ≫ a.torsor.proj = 𝟙 _) :
    Nonempty ((bunStack X (hopfGroup k H)).p.obj a ≃ₗ[(bunStack X (hopfGroup k H)).p.obj a]
      L.module a) := by
  obtain ⟨τ, hτ, hs, -⟩ := hL
  have hO : (Scheme.Modules.structureModule X.left).IsVectorBundle :=
    Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := X.left) ⊤⟩
  obtain ⟨φ⟩ := NormalisedDet.nonempty_value_iso_of_section (a := bunFamily a) hσ hO
    (HopfAlgebra.adjointComodule k H)
  let S := (Bun.toBase.obj (bunFamily a)).left
  let N : S.Modules := (Bun.detAdjoint H X).obj (bunFamily a)
  let ψ : Scheme.Modules.structureModule S ≅ N := φ.symm
  let e : Γ(Scheme.Modules.structureModule S, ⊤) := (1 : Γ(S, ⊤))
  obtain ⟨m, hm⟩ := (hτ a).2 (ψ.hom.app ⊤ e)
  have hb : Function.Bijective (ψ.hom.app ⊤) :=
    have : IsIso (ψ.hom.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    ConcreteCategory.bijective_of_isIso _
  let c : CommRingCat.of a.algebra ≅ Γ(S, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).symm
  have hc : Function.Bijective c.hom := ConcreteCategory.bijective_of_isIso _
  have key : ∀ r : (bunStack X (hopfGroup k H)).p.obj a, τ a (r • m) =
      ψ.hom.app ⊤ (show Γ(Scheme.Modules.structureModule S, ⊤) from
        c.hom (show a.algebra from r)) := fun r => by
    rw [hs, hm]
    refine (Scheme.Modules.Hom.app_smul ψ.hom _ e).symm.trans (congrArg (ψ.hom.app ⊤) ?_)
    exact mul_one (show Γ(S, ⊤) from c.hom (show a.algebra from r))
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ m) ⟨fun r s h => ?_, fun x => ?_⟩⟩
  · exact hc.1 (hb.1 ((key r).symm.trans ((congrArg (τ a) h).trans (key s))))
  · obtain ⟨y, hy⟩ := hb.2 (τ a x)
    obtain ⟨r, hr⟩ := hc.2 y
    exact ⟨r, (hτ a).1 ((key r).trans ((congrArg (ψ.hom.app ⊤) hr).trans hy))⟩

/-- Two bijective semilinear maps to one module identify their sources. -/
theorem exists_linearEquiv_of_semilinear {R S M M' N : Type*} [CommRing R] [CommRing S]
    {σ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N]
    [Module S N] {φ : M →ₛₗ[σ] N} {φ' : M' →ₛₗ[σ] N} (h : Function.Bijective φ)
    (h' : Function.Bijective φ') :
    ∃ e : M ≃ₗ[R] M', ∀ x, φ' (e x) = φ x := by
  choose g hg using fun x => h'.2 (φ x)
  let l : M →ₗ[R] M' :=
    { toFun := g
      map_add' := fun x y => h'.1 (by rw [map_add, hg, hg, hg, map_add])
      map_smul' := fun r x => h'.1 (by rw [hg, map_smulₛₗ, RingHom.id_apply, map_smulₛₗ, hg]) }
  refine ⟨LinearEquiv.ofBijective l ⟨fun x y e => h.1 ?_, fun y => ?_⟩, hg⟩
  · rw [← hg, ← hg]
    exact congrArg φ' e
  · obtain ⟨x, hx⟩ := h.2 (φ' y)
    exact ⟨x, h'.1 ((hg x).trans hx)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L L' : StackLine (bunStack X (hopfGroup k H))} {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B) (D : RootSet B.chain.operation)

section Trivial

attribute [local instance] StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable (X) in
/-- The determinant of the adjoint bundle of a family divided by that of the trivial bundle. -/
abbrev adjointRatio (P : Bun X (hopfGroup k H)) : P.base.left.Modules :=
  Scheme.Modules.tensorObj (detCohomology X.hom P.base P.torsor.adjointBundle)
    ((Scheme.Modules.pullback P.base.hom).obj (Scheme.Modules.dual
      (detCohomology X.hom (Bun.trivialPoint X _).base
        (Bun.trivialPoint X (hopfGroup k H)).torsor.adjointBundle)))

/-- **Where a run leads from a trivial bundle to `P`, the ratio of the determinant line is
`det Γ(X, g_P) ⊗ det Γ(X, g_{P⁰})⁻¹`**, for the trivial bundle `P⁰`. -/
theorem exists_ratio_equiv_adjointRatio (hL : IsDetLine L)
    {σ : X ⊗ testScheme A.algebra ⟶ (f.cutPoint D.before rfl).torsor.tot}
    (hσ : σ ≫ (f.cutPoint D.before rfl).torsor.proj = 𝟙 _) :
    ∃ e : f.LineRatio L D.before D.after rfl rfl ≃+
        Γ(adjointRatio X (bunFamily (f.cutPoint D.after rfl)), ⊤),
      ∀ (r : A.algebra) a, e (r • a) =
        (show Γ((bunFamily (f.cutPoint D.after rfl)).base.left, ⊤) from
          (Scheme.ΓSpecIso (CommRingCat.of A.algebra)).inv.hom r) • e a := by
  obtain ⟨t⟩ := nonempty_module_equiv_of_section hL (f.cutPoint D.before rfl) hσ
  let t' : A.algebra ≃ₗ[A.algebra] f.cutLine L D.before rfl := t
  let e : f.LineRatio L D.before D.after rfl rfl ≃ₗ[A.algebra] f.cutLine L D.after rfl :=
    (LinearEquiv.congrLeft _ A.algebra t'.symm).trans
      (LinearMap.ringLmapEquivSelf A.algebra A.algebra (f.cutLine L D.after rfl))
  obtain ⟨τ, hτ, hs, -⟩ := hL
  obtain ⟨φ⟩ := NormalisedDet.nonempty_adjoint_iso (bunFamily (f.cutPoint D.after rfl))
  let Q := f.cutPoint D.after rfl
  let S := (Bun.toBase.obj (bunFamily Q)).left
  let N : S.Modules := (Bun.detAdjoint H X).obj (bunFamily Q)
  let M : S.Modules := adjointRatio X (bunFamily Q)
  let ψ : N ≅ M := φ
  have hψ : Function.Bijective (ψ.hom.app ⊤) :=
    have : IsIso (ψ.hom.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    ConcreteCategory.bijective_of_isIso _
  refine ⟨(e.toAddEquiv.trans (AddEquiv.ofBijective (τ Q) (hτ Q))).trans
    (AddEquiv.ofBijective (ψ.hom.app ⊤).hom hψ), fun r a => ?_⟩
  have h := hs Q (show (bunStack X (hopfGroup k H)).p.obj Q from r) (e a)
  exact (congrArg (fun x => ψ.hom.app ⊤ (τ Q x)) (map_smul e r a)).trans
    ((congrArg (ψ.hom.app ⊤) h).trans (Scheme.Modules.Hom.app_smul ψ.hom _ _))

end Trivial

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (hf : Function.Bijective f.map.hom.toRingHom)

include hH hf

/-- A family identifies the ratio of the line with the relative determinant. -/
theorem bijective_ratio {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ) :
    Function.Bijective (χ f D) :=
  have := invertible_runDet_chainPoint hH B.chain D
  have : Module.Invertible A.algebra (f.cutLine L D.before rfl) :=
    L.invertible (f.cutPoint D.before rfl)
  have : Module.Invertible A.algebra (f.cutLine L D.after rfl) :=
    L.invertible (f.cutPoint D.after rfl)
  have : Module.Invertible A.algebra (f.LineRatio L D.before D.after rfl rfl) :=
    invertible_linearMap
  bijective_of_span_range hf (χ f D) (hχ.span_range f D)

/-- Two lines with families have the same ratios. -/
theorem exists_ratio_equiv {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ)
    {χ' : RatioFamily.{u, w} L'} (hχ' : IsDetRatio χ') :
    ∃ e : f.LineRatio L D.before D.after rfl rfl ≃ₗ[A.algebra]
        f.LineRatio L' D.before D.after rfl rfl, ∀ a, χ' f D (e a) = χ f D a :=
  exists_linearEquiv_of_semilinear (bijective_ratio f D hH hf hχ) (bijective_ratio f D hH hf hχ')

/-- **Where a run leads from a trivial bundle to `P`, its relative determinant is
`det Γ(X, g_P) ⊗ det Γ(X, g_{P⁰})⁻¹`**, for the trivial bundle `P⁰`. -/
theorem exists_runDet_equiv_adjointRatio {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ)
    {σ : X ⊗ testScheme A.algebra ⟶ (f.cutPoint D.before rfl).torsor.tot}
    (hσ : σ ≫ (f.cutPoint D.before rfl).torsor.proj = 𝟙 _) :
    ∃ e : B.chain.RunDet D ≃+ Γ(adjointRatio X (bunFamily (f.cutPoint D.after rfl)), ⊤),
      ∀ (r : A.algebra) ω, e (f.map.hom r • ω) =
        (show Γ((bunFamily (f.cutPoint D.after rfl)).base.left, ⊤) from
          (Scheme.ΓSpecIso (CommRingCat.of A.algebra)).inv.hom r) • e ω := by
  obtain ⟨e, he⟩ := exists_ratio_equiv_adjointRatio f D hχ.isDetLine hσ
  let c := AddEquiv.ofBijective (χ f D).toAddMonoidHom (bijective_ratio f D hH hf hχ)
  refine ⟨c.symm.trans e, fun r ω => ?_⟩
  obtain ⟨a, rfl⟩ := c.surjective ω
  have h : c (r • a) = f.map.hom r • c a := (χ f D).map_smulₛₗ r a
  refine (congrArg (c.symm.trans e) h.symm).trans ?_
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact he r a

end FurtherNotions.CrossChains

end
