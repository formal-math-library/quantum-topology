/-
Twisted groups of diffeomorphic based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Isothermal.DeformedDiagram
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Biholomorphism
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Deformed

/-!
# Twisted groups and diffeomorphisms

An orientation preserving diffeomorphism of admissible based diagrams gives a deformation of the
complex structure with ends biholomorphic to the two diagrams.  So it carries the systems of
orientations, with their ratios and their groups on corresponding sets of generators, and with them
the groups of twisted systems for rules that correspond.

## Main results

* `FurtherNotions.SuturedTransfer.carriesSystems_of_isPointedDiffeomorphism`: the systems.
* `FurtherNotions.SuturedTransfer.HasTwistedGroups.of_isPointedDiffeomorphism`: the twisted groups.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FarFloer.Based FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {P Q : BasedDiagram} {Λ : Type*}

/-- Back along a biholomorphism the families of circles correspond. -/
private theorem range_range_comp_symm {E D : BasedDiagram}
    (σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface) {n n' : ℕ} {a : Fin n → Circle → E.Surface}
    {a' : Fin n' → Circle → D.Surface}
    (h : range (fun i => range (σ ∘ a i)) = range (range ∘ a')) :
    range (fun i => range (σ.symm ∘ a' i)) = range (range ∘ a) := by
  rw [show (fun i => range (σ.symm ∘ a' i)) = (σ.symm '' ·) ∘ (range ∘ a') from
    funext fun i => range_comp _ _, range_comp, ← h, ← range_comp]
  refine congrArg range (funext fun i => ?_)
  simp only [Function.comp_apply]
  rw [← range_comp]
  exact congrArg range (funext fun u => σ.symm_apply_apply (a i u))

/-- **Systems are carried along a pointed diffeomorphism** of admissible diagrams, for closed sets
of generators that correspond by the points. -/
theorem carriesSystems_of_isPointedDiffeomorphism
    (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (hP : P.IsAdmissible) (hQ : Q.IsAdmissible)
    (he : P.IsPointedDiffeomorphism Q e) {S : Set P.Generator} {S' : Set Q.Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (hcorr : ∀ (x : P.Generator) (y : Q.Generator), SymmetricProductSpace.points y.1 =
      (SymmetricProductSpace.points x.1).map e → (x ∈ S ↔ y ∈ S')) : CarriesSystems e S S' := by
  set F := FloerAnalysis.Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ :=
    FarFloer.Based.Beltrami.Deformation.exists_biholomorph_diagramAt_zero F (t := 0)
      Real.smoothTransition.zero
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ :=
    FarFloer.Based.Beltrami.Deformation.exists_biholomorph_diagramAt_one e he (t := 1)
      Real.smoothTransition.one
  let at_ : ℝ → BasedDiagram := FarFloer.Based.Beltrami.Deformation.diagramAt F
  have hadm : ∀ t, (at_ t).IsAdmissible := fun t =>
    FarFloer.Based.Beltrami.Deformation.isAdmissible_diagramAt F hP t
  have hcl : ∀ t, IsClassClosed (selectedAt F t S) := fun t => hS.image_pushGenerator _ _
  -- the generators at a parameter have the points of those of the first diagram
  have hpts : ∀ t (z : (at_ t).Generator), ∃ x : P.Generator, (z ∈ selectedAt F t S ↔ x ∈ S) ∧
      (SymmetricProductSpace.points z.1).map (F.toBase t) = SymmetricProductSpace.points x.1 := by
    intro t z
    obtain ⟨x, rfl⟩ := (P.pushGenerator (F.toBase t).symm
      (F.isOrientationPreservingOn_fromBase t)).surjective z
    refine ⟨x, (Equiv.injective _).mem_set_image, ?_⟩
    show ((SymmetricProductSpace.points x.1).map (F.toBase t).symm).map (F.toBase t) = _
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun p _ => (F.toBase t).apply_symm_apply p).trans
      (Multiset.map_id' _)
  have h₀ : CarriesSystems (P := P) (Q := at_ 0) σ₀.symm S (selectedAt F 0 S) :=
    carriesSystems_of_biholomorph hl₀ hu₀ hw₀ (hadm 0) (hcl 0) fun z x hxz => by
      obtain ⟨x', hx', hp⟩ := hpts 0 z
      obtain rfl : x = x' := Subtype.ext (Sym.coe_injective
        ((hxz.trans (Multiset.map_congr rfl fun p _ => hσ₀ p)).trans hp))
      exact hx'
  have h₁ : CarriesSystems (P := at_ 1) (Q := Q) σ₁ (selectedAt F 1 S) S' := by
    refine carriesSystems_of_biholomorph (σ := σ₁.symm) (range_range_comp_symm σ₁ hl₁)
      (range_range_comp_symm σ₁ hu₁) ?_ hQ hS' fun y z hzy => ?_
    · exact (congrArg (image σ₁.symm) hw₁).symm.trans (σ₁.toEquiv.symm_image_image _)
    · obtain ⟨x, hx, hp⟩ := hpts 1 z
      refine (hcorr x y ?_).symm.trans hx.symm
      rw [← hp, hzy, Multiset.map_map, Multiset.map_map]
      exact ((Multiset.map_congr rfl fun p _ => (hσ₁ _).symm.trans
        (σ₁.apply_symm_apply p)).trans (Multiset.map_id' _)).symm
  have key := (h₀.trans (carriesSystems_diagramAt F hP hS 0 1)).trans h₁
  have hcomp : σ₁ ∘ F.identify 0 1 ∘ σ₀.symm = e := funext fun p =>
    (hσ₁ _).trans (congrArg e ((hσ₀ _).symm.trans (σ₀.apply_symm_apply p)))
  exact hcomp ▸ key

/-- **Twisted groups are carried along a pointed diffeomorphism** of admissible diagrams, for closed
sets of generators and for rules that correspond. -/
theorem HasTwistedGroups.of_isPointedDiffeomorphism
    (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (hP : P.IsAdmissible) (hQ : Q.IsAdmissible)
    (he : P.IsPointedDiffeomorphism Q e) {S : Set P.Generator} {S' : Set Q.Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (hcorr : ∀ (x : P.Generator) (y : Q.Generator), SymmetricProductSpace.points y.1 =
      (SymmetricProductSpace.points x.1).map e → (x ∈ S ↔ y ∈ S'))
    {R : Λ → SignRule P} {R' : Λ → SignRule Q} (hR : ∀ l F ε, R l (F ∘ e) ε ↔ R' l F ε)
    (htot : ∀ l, IsTotalOn (R' l) S') (htw : ∀ l p, ∃ p₁, IsTwist (R l) S p p₁)
    {G : Λ → ModuleCat.{0} ℤ} (hG : HasTwistedGroups R S G) : HasTwistedGroups R' S' G :=
  hG.of_carriesSystems (fun i => he.2.2.2 ▸ mem_image_of_mem e (mem_range_self i))
    (carriesSystems_of_isPointedDiffeomorphism e hP hQ he hS hS' hcorr)
    (fun l F ε => (hR l F ε).2) htot htw

end FurtherNotions.SuturedTransfer

end
