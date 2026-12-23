/-
The points of the spectrum of a symmetric multifusion category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ActionTransport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Component
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Restriction
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.SuperRep
import Canon.Lemmas.TensorCat.FaithfulOfFusion

/-!
# Fibre functors of a component

A simple direct summand of the unit of a symmetric multifusion category over an algebraically closed
field of characteristic zero has exactly one super fibre functor, up to isomorphism, that does not
kill it.

## Main result

* `FurtherProofs.MultifusionClassification.exists_point`: this super fibre functor.
-/

open CategoryTheory MonoidalCategory TensorCat HigherFusion FurtherProofs.EmergentFermions

universe v u

namespace FurtherProofs.MultifusionClassification

variable (k : Type v) [Field k] {E : Type u} [Category.{v} E] [MonoidalCategory E]
  [SymmetricCategory E] [Preadditive E] [Linear k E] {U : E} (R : Retract U (𝟙_ E))

/-- **The fibre functor of a component**: it does not kill the component, and every super fibre
functor that does not kill the component is isomorphic to it. It is faithful on the component, and
identifies the objects of the component with the super vector spaces with an action of its
automorphisms in which the parity acts by the parity. -/
theorem exists_point [IsAlgClosed k] [CharZero k] [IsMultifusion k E] [Simple U] :
    ∃ t : SuperFiberFunctor k E, t.functor.map (R.r ≫ R.i) ≠ 0 ∧
      (∀ t' : SuperFiberFunctor k E, t'.functor.map (R.r ≫ R.i) ≠ 0 → Nonempty (t ⟶ t')) ∧
      (∀ {X Y : E} (f : X ⟶ Y), t.functor.map f = 0 → ComponentCenter.act R X ≫ f = 0) ∧
      ∃ (G : Type v) (_ : Group G) (g₀ : G) (a : Equivariantization t.functor G g₀
        fun V => (HigherFusion.parity k).toIdInvolution.app V),
          ∀ σ : t ⟶ t, ∃ g, ∀ X, σ.iso.hom.app X = a.act g X := by
  obtain ⟨G, _, _, u, hu, hu2, Q, _, _, _, _, _, hQ⟩ := exists_functor_super R k
  obtain ⟨s⟩ := nonempty_superFiberFunctor k u
  have : s.functor.Additive := s.linear.1
  obtain ⟨a, ha⟩ := exists_equivariantization_super s
  have hE : Limits.HasKernels E := IsLocallyFinite.hasKernels k E
  have hF : IsFusion k (FDRep.Super k G u) := fdRep_isFusion k G
  have hF' : Simple (𝟙_ (FDRep.Super k G u)) := IsFusion.simple_unit k _
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  have hs : s.functor.Faithful := faithful_of_isFusion k s.functor (id_nonzero _)
  have h1 {X Y : E} (f : X ⟶ Y) (h : s.functor.map (Q.map f) = 0) :
      ComponentCenter.act R X ≫ f = 0 := (hQ f).1 (s.functor.map_eq_zero_iff.1 h)
  have h2 : RetractPres.Generates Q.obj := fun Y =>
    let i := Q.objObjPreimageIso Y
    ⟨1, fun _ => Q.objPreimage Y, ⟨fun _ => i.inv, fun _ => i.hom, by simp⟩⟩
  refine ⟨(SuperFiberFunctor.restrict Q).obj s, fun h => ?_, fun t' ht' => ?_, h1, G,
    inferInstance, u, a.precomp Q, fun σ => ?_⟩
  · have h3 : R.r ≫ R.i = 0 := by
      rw [← h1 _ h, ComponentCenter.act_unit, Category.assoc, R.retract_assoc]
    exact id_nonzero U (by rw [← R.retract, ← R.retract_assoc (R.i ≫ R.r), reassoc_of% h3,
      Limits.zero_comp, Limits.comp_zero])
  · obtain ⟨s', ⟨i⟩⟩ := exists_restrict_iso k Q two_ne_zero (fun X _ => ⟨Q.objPreimage X,
      (Q.objObjPreimageIso X).inv, inferInstance⟩) t' fun {X} f e he h0 => by
        have := t'.linear.1
        have h3 : R.i ≫ f = 0 := IsSemisimpleObject.eq_zero_of_map_eq_zero
          (exists_bicone_simple k X) t'.functor (fun h => ht' (by
            rw [← Category.id_comp R.i, Functor.map_comp, Functor.map_comp, h, Limits.zero_comp,
              Limits.comp_zero])) _ (by
            rw [Functor.map_comp, h0, Limits.comp_zero])
        have h4 : Q.map f = 0 := (hQ f).2 (by
          rw [ComponentCenter.act_unit, Category.assoc, h3, Limits.comp_zero])
        rw [h4, Limits.zero_comp, Limits.comp_zero] at he
        exact id_nonzero _ he.symm
    obtain ⟨σ⟩ := nonempty_hom_super s s'
    exact ⟨(SuperFiberFunctor.restrict Q).map σ ≫ i.hom⟩
  · obtain ⟨τ, hτ⟩ := h2.exists_natIso (G := s.functor) (G' := s.functor) (fun X => σ.iso.app X)
      fun {X Y} f => by
        obtain ⟨f, rfl⟩ := Q.map_surjective f
        exact σ.iso.hom.naturality f
    have h3 : Functor.whiskerLeft Q τ.hom = σ.iso.hom := NatTrans.ext (funext hτ)
    obtain ⟨g, hg⟩ := ha { iso := τ, isMonoidal := h2.isMonoidal τ.hom (h3 ▸ σ.isMonoidal) }
    exact ⟨g, fun X => (hτ X).symm.trans (hg (Q.obj X))⟩

end FurtherProofs.MultifusionClassification
