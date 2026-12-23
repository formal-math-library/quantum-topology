import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.FurtherNotions.CollarCocone
import Canon.Lemmas.FurtherNotions.IncreasingUnion

/-!
# Functors given by the spaces of manifolds are continuous

Let `F` be a functor on `B`-manifolds that forgets the structures and whose value on a manifold
depends on its space only. If `F` sends increasing unions of open subspaces to colimits, then it is
continuous.

## Main results

* `FurtherNotions.SpacesContinuity.isContinuous`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold Limits
open FurtherNotions.OneMember FurtherNotions.CollarCocone

noncomputable section

namespace FurtherNotions.SpacesContinuity

/-- Chains of natural numbers, with morphisms in either universe. -/
def chainsIso : nerve (ULift.{1} ℕ) ≅ nerve Steps where
  hom :=
    { app := fun d => ↾fun x => (x : ComposableArrows (ULift.{1} ℕ) d.unop.len) ⋙
        { obj := fun k => k
          map := fun f => InducedCategory.homMk (homOfLE (ULift.down_le.2 (leOfHom f))) }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun d => ↾fun x => (x : ComposableArrows Steps d.unop.len) ⋙
        { obj := fun k => k
          map := fun f => homOfLE (ULift.down_le.1 (leOfHom f.hom)) }
      naturality := fun _ _ _ => rfl }

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}}
  {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {Φ : snglrTensorNerve ⟶ V}

/-- **A functor on manifolds given by their spaces is continuous** if it sends increasing unions of
open subspaces to colimits. -/
theorem isContinuous {Ψ : nerve TopCat.{0} ⟶ (underlying q : SSet.{1})}
    (hΦ : nerveMap single ≫ CoherentNerve.ofNerve SnglrFam ≫ Φ =
      nerveMap space ≫ Ψ ≫ (underlying q).ι)
    (hΨ : ∀ {X : Steps ⥤ TopCat.{0}} (c : Cocone X), (∀ k, IsOpenEmbedding (c.ι.app k)) →
      (∀ x : c.pt, ∃ k, x ∈ range (c.ι.app k)) →
        IsColimitCocone (nerveCocone c ≫ Ψ) (Ψ.app _ (nerveEquiv.symm c.pt))) :
    IsContinuous B q (toFam (P := P) ≫ Φ) := by
  intro M d _ hM hd
  have hd' : IsByEmbeddings B ((chainsIso.inv ≫ d) ▷ Δ[1] ≫ altSliceOver.cocone M ≫
      (underlying (mfldTensor.proj B P)).ι) := by
    obtain ⟨s, hs⟩ := hd
    exact ⟨chainsIso.inv ▷ Δ[1] ≫ s, congrArg (chainsIso.inv ▷ Δ[1] ≫ ·) hs⟩
  obtain ⟨D, leg, hs, hr⟩ := exists_strictCocone hd'
  let c := space.mapCocone ⟨manifold M, leg⟩
  refine ⟨chainsIso.hom ▷ Δ[1] ≫ nerveCocone c ≫ Ψ, Ψ.app _ (nerveEquiv.symm c.pt), ?_, ?_, ?_⟩
  · refine (congrArg (chainsIso.hom ▷ Δ[1] ≫ ·) (nerveCocone_space_comp hΦ hs)).trans ?_
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  · have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (manifold M))) hΦ
    refine Eq.trans ?_ (h₁.symm.trans (congrArg (Φ.app (op ⦋0⦌)) ?_))
    · exact congrArg ((Ψ ≫ (underlying q).ι).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    · exact (congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋0⦌))
        (ComposableArrows.ext₀ (single_manifold M))).trans (SnglrFam.eq_ofNerve_mk₀ _).symm
  · refine (isColimitCocone_whiskerRight_iff chainsIso _ _ ?_).2 (hΨ c ?_ ?_)
    · exact (congrArg (· ≫ Ψ) (ι₁_nerveCocone c)).trans (SSet.const_comp _ _)
    · exact fun k => isOpenEmbedding_space_map (leg.app k)
    · intro x
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hM.symm ▸ mem_univ (point M x))
      have e : chainsIso.inv.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up k)) =
        nerveEquiv.symm (ULift.up k) := ComposableArrows.ext₀ rfl
      exact ⟨ULift.up k, (Set.ext_iff.1 (hr (ULift.up k)) x).2
        (congrArg (fun z => overRange M (d.app _ z)) e ▸ hk)⟩

end FurtherNotions.SpacesContinuity

end
