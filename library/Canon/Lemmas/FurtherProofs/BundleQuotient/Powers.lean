/-
Powers and sections of line bundles on the quotient of a stack by charts modulo a group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.Sections
import Canon.Lemmas.StatementNotions.AmpleGenerator.Equivalence
import Canon.Lemmas.StatementNotions.AmpleGenerator.Represented

/-!
# Line bundles on a stack and on the quotient of a part of it

Let charts modulo an affine group with a normalised integral cover a part of a stack, and let `Q` be
the scheme glued from their quotients. Line bundles on `Q` that come from powers of one line bundle
on the stack have isomorphic powers, and their sections are those on the stack if these extend from
the part.

## Main results

* `AlgebraicGeometry.StackModule.nonempty_ofScheme_tensorPower`: inverse images of powers.
* `AlgebraicGeometry.QuotientCharts.Quotient.nonempty_iso_of_pullModule`: line bundles on `Q` with
  isomorphic inverse images.
* `AlgebraicGeometry.QuotientCharts.Quotient.nonempty_tensorPower_iso`: their powers.
* `AlgebraicGeometry.QuotientCharts.Quotient.identifiesQuasicoherent`: their sections.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits RightComodule StatementNotions

namespace AlgebraicGeometry

open Scheme.Modules

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))}

/-- The inverse image on a stack of a module on a scheme `X`, along the map to the stack of schemes
over `X`. -/
theorem StackModule.ofScheme_eq_pullbackAlong {X : Over (Spec (CommRingCat.of k))} {F : Y ⥤ Over X}
    {q : ∀ y, π.obj y ⟶ X} (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a)
    (h : F ⋙ Over.forget X = π) (hF : ∀ y, (F.obj y).hom ≍ q y) (N : X.left.Modules) :
    ofScheme q @hq N = (schemeModule X N).pullbackAlong F h := by
  subst h
  obtain rfl : (fun y ↦ (F.obj y).hom) = q := funext fun y ↦ eq_of_heq (hF y)
  exact (pullback_ofScheme (fun f ↦ Over.w f) F @hq N).symm

/-- The inverse image on a stack of a module on a scheme `X` is the inverse image of a module on the
stack of schemes over `X`. -/
theorem StackModule.exists_ofScheme_eq {X : Over (Spec (CommRingCat.of k))} {q : ∀ y, π.obj y ⟶ X}
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) :
    ∃ (F : Y ⥤ Over X) (h : F ⋙ Over.forget X = π), ∀ N : X.left.Modules,
      ofScheme q @hq N = (schemeModule X N).pullbackAlong F h :=
  ⟨{ obj y := Over.mk (q y), map f := Over.homMk (π.map f) (hq f) }, rfl,
    ofScheme_eq_pullbackAlong @hq rfl fun _ ↦ HEq.rfl⟩

/-- The inverse image on a stack of a power of a line bundle on a scheme. -/
theorem StackModule.nonempty_ofScheme_tensorPower {X : Over (Spec (CommRingCat.of k))}
    {q : ∀ y, π.obj y ⟶ X} (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) {N : X.left.Modules}
    (hN : N.IsInvertible) (m : ℕ) :
    Nonempty (ofScheme q hq (tensorPower N m) ≅ (ofScheme q hq N).tensorPow m) := by
  obtain ⟨F, rfl, hF⟩ := exists_ofScheme_eq hq
  have h := isLineBundle_schemeModule hN
  obtain ⟨hm, e⟩ := exists_mk_tensorPower_eq hN m
  obtain ⟨i⟩ := (universalClass_eq_iff (isLineBundle_schemeModule hm) (h.tensorPow m)).1 (by
    rw [universalClass_schemeModule hm, universalClass_tensorPow h, universalClass_schemeModule hN,
      e])
  rw [hF, hF]
  exact (nonempty_tensorPow_iso_pullback h (F := F) (Iso.refl _) m).map fun i' ↦
    (pullbackFunctor F).mapIso i ≪≫ i'.symm

namespace QuotientCharts.Quotient

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u} {μ : H →ₗ[k] k}

section

variable {A : QuotientCharts H π ι} (Q : A.Quotient) {N N' : Q.pt.left.Modules} [N.IsQuasicoherent]
  [N'.IsQuasicoherent]

/-- The inverse image of a power of a line bundle on the quotient. -/
theorem nonempty_pullModule_tensorPower (hN : N.IsInvertible) (n : ℕ) :
    Nonempty (Q.pullModule (tensorPower N n) ≅ (Q.pullModule N).tensorPow n) := by
  simpa only [StackModule.ofScheme_eq] using
    StackModule.nonempty_ofScheme_tensorPower (Cocone.w ⟨Q.pt, Q.q⟩) hN n

/-- Line bundles on the quotient are isomorphic if their inverse images are. -/
theorem nonempty_iso_of_pullModule (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    (hN : N.IsInvertible) (hN' : N'.IsInvertible) (i : Q.pullModule N ≅ Q.pullModule N') :
    Nonempty (N ≅ N') := by
  obtain ⟨f, hf, -⟩ := Q.existsUnique_hom hA hμ hN' i.hom
  obtain ⟨g, hg, -⟩ := Q.existsUnique_hom hA hμ hN i.inv
  refine ⟨f, g, (Q.existsUnique_hom hA hμ hN (𝟙 _)).unique (fun y ↦ ?_) fun y ↦ ?_,
    (Q.existsUnique_hom hA hμ hN' (𝟙 _)).unique (fun y ↦ ?_) fun y ↦ ?_⟩
  · rw [Functor.map_comp, hf, hg]
    exact congr(($(i.hom_inv_id)).app y)
  · exact CategoryTheory.Functor.map_id _ _
  · rw [Functor.map_comp, hf, hg]
    exact congr(($(i.inv_hom_id)).app y)
  · exact CategoryTheory.Functor.map_id _ _

end

variable {Z : Type w'} [Category.{v'} Z] {F : Z ⥤ Y} {A : QuotientCharts H (F ⋙ π) ι}
  (Q : A.Quotient) {L : StackModule π} {N N' : Q.pt.left.Modules} [N.IsQuasicoherent]
  [N'.IsQuasicoherent]

/-- **Powers of line bundles on the quotient** that come from powers of one on the stack. -/
theorem nonempty_tensorPower_iso (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    (hN : N.IsInvertible) (hN' : N'.IsInvertible) (hL : L.IsLineBundle) {a b : ℕ}
    (i : Q.pullModule N ≅ (L.tensorPow a).pullback F)
    (i' : Q.pullModule N' ≅ (L.tensorPow b).pullback F) :
    Nonempty (tensorPower N b ≅ tensorPower N' a) := by
  obtain ⟨e₁⟩ := Q.nonempty_pullModule_tensorPower hN b
  obtain ⟨e₂⟩ := nonempty_tensorPow_iso_pullback (hL.tensorPow a) i b
  obtain ⟨e₃⟩ := Q.nonempty_pullModule_tensorPower hN' a
  obtain ⟨e₄⟩ := nonempty_tensorPow_iso_pullback (hL.tensorPow b) i' a
  obtain ⟨e⟩ := (((hL.tensorPow a).tensorPow b).class_eq_iff ((hL.tensorPow b).tensorPow a)).1 (by
    rw [(hL.tensorPow a).class_tensorPow, (hL.tensorPow b).class_tensorPow, hL.class_tensorPow,
      hL.class_tensorPow, ← pow_mul, ← pow_mul, mul_comm])
  exact Q.nonempty_iso_of_pullModule hA hμ (isInvertible_tensorPower hN b)
    (isInvertible_tensorPower hN' a)
    (e₁ ≪≫ e₂ ≪≫ (StackModule.pullbackFunctor F).mapIso e ≪≫ e₄.symm ≪≫ e₃.symm)

/-- **The sections of a line bundle on the stack** and of one on the quotient with the same inverse
image are identified if those of the inverse image extend to the stack. -/
theorem identifiesQuasicoherent (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ) (hN : N.IsInvertible)
    (hL : ∀ σ ∈ (L.pullback F).sections, ∃! τ, τ ∈ L.sections ∧ ∀ z, τ (F.obj z) = σ z)
    (i : Q.pullModule N ≅ L.pullback F) :
    L.IdentifiesQuasicoherent F Q.q.app (Cocone.w ⟨Q.pt, Q.q⟩) N i := by
  have hi (z : Z) (x : Γ((Q.pullModule N).obj z, ⊤)) (y : Γ((L.pullback F).obj z, ⊤)) :
      (i.hom.app z).app ⊤ x = y ↔ x = (i.inv.app z).app ⊤ y :=
    ⟨fun h ↦ h ▸ congr((($(i.hom_inv_id)).app z).app ⊤ x).symm,
      fun h ↦ h ▸ congr((($(i.inv_hom_id)).app z).app ⊤ y)⟩
  refine ⟨fun σ hσ ↦ ?_, fun s ↦ ?_⟩
  · have h : (fun z ↦ σ (F.obj z)) ∈ (L.pullback F).sections := fun a b f ↦ hσ _ _ (F.map f)
    exact (existsUnique_congr fun s ↦ funext_iff.trans (forall_congr' fun z ↦ (hi z _ _).symm)).1
      (Q.existsUnique_section hA hμ hN (StackModule.app_mem_sections i.inv h))
  · obtain ⟨τ, hτ, hτ'⟩ := hL _ (StackModule.app_mem_sections i.hom (Q.pull_mem_sections s))
    exact ⟨τ, ⟨hτ.1, fun z ↦ (hτ.2 z).symm⟩, fun τ' h ↦ hτ' τ' ⟨h.1, fun z ↦ (h.2 z).symm⟩⟩

end QuotientCharts.Quotient

end AlgebraicGeometry
