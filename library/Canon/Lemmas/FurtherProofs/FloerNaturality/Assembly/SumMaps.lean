/-
The isomorphisms of the sums over all Spin^c structures that based diffeomorphisms induce.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.MappingClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.InducedMaps
import Mathlib.RepresentationTheory.Basic

/-!
# Induced isomorphisms on the sum over `Spin^c` structures

The isomorphisms between the modules of compatible families that a based diffeomorphism induces for
the single `Spin^c` structures add up to an isomorphism between the direct sums.  These are
functorial and depend on the isotopy class alone, so the based mapping class group acts on the sum
and the stabiliser of a structure on its summand.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X X' X'' : BasedThreeManifold}

/-- The bijection of `Spin^c` structures given by a based diffeomorphism. -/
theorem exists_spinEquiv (d : BasedDiffeomorphism X X') :
    ∃ σ : X.SpinClass ≃ X'.SpinClass, ∀ s, d.PushesForward s (σ s) := by
  choose t ht using fun s => (d.existsUnique_pushesForward s).exists
  choose t' ht' using fun s' => (d.inv.existsUnique_pushesForward s').exists
  exact ⟨⟨t, t', fun s => (ht' _).unique (ht s).inv, fun s' =>
    (ht _).unique (ht' s').inv⟩, ht⟩

variable {f : Flavour}
  (Φ : ∀ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s),
    n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)

/-- The isomorphism `T` of the sums is *induced* by `d`: on each summand it is the isomorphism that
`d` induces. -/
def IsInducedSum (d : BasedDiffeomorphism X X')
    (T : (⨁ s : X.SpinClass, compatibleFamilies (Φ X s)) ≃ₗ[(ZMod 2)[X]]
      ⨁ s : X'.SpinClass, compatibleFamilies (Φ X' s)) : Prop :=
  ∀ s s' F, IsInduced (Φ X s) (Φ X' s') d F → ∀ x, T x s' = F (x s)

variable {Φ} (hΦ : ∀ X s, IsJoinedSystem (Φ X s))
include hΦ

/-- **A based diffeomorphism induces exactly one isomorphism of the sums.** -/
theorem existsUnique_isInducedSum (d : BasedDiffeomorphism X X') : ∃! T, IsInducedSum Φ d T := by
  obtain ⟨σ, hσ⟩ := exists_spinEquiv d
  choose F hF hu using fun s => (hΦ X s).existsUnique_isInduced (hΦ X' _) (hσ s)
  let C : (⨁ s, compatibleFamilies (Φ X' s)) ≃ₗ[(ZMod 2)[X]]
      Π₀ s, compatibleFamilies (Φ X' (σ s)) :=
    DirectSum.lequivCongrLeft (ZMod 2)[X] (M := fun s => compatibleFamilies (Φ X' s)) σ.symm
  refine ⟨(DFinsupp.mapRange.linearEquiv F).trans C.symm, fun s s' G hG x => ?_, fun T hT => ?_⟩
  · obtain rfl := hG.1.unique (hσ s)
    rw [hu s G hG]
    exact DFunLike.congr_fun (C.apply_symm_apply (DFinsupp.mapRange.linearEquiv F x)) s
  · refine LinearEquiv.ext fun x => DFunLike.ext _ _ fun s' => ?_
    obtain ⟨s, rfl⟩ := σ.surjective s'
    rw [hT s _ _ (hF s) x]
    exact (DFunLike.congr_fun (C.apply_symm_apply (DFinsupp.mapRange.linearEquiv F x)) s).symm

/-- The identity induces the identity. -/
theorem isInducedSum_refl {d : BasedDiffeomorphism X X} (hd : ∀ p, d p = p) :
    IsInducedSum Φ d (LinearEquiv.refl _ _) := by
  intro s s' F hF x
  obtain rfl : d = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hd
  obtain rfl := hF.1.unique (BasedDiffeomorphism.pushesForward_id s)
  rw [((hΦ X s').existsUnique_isInduced (hΦ X s') hF.1).unique hF ((hΦ X s').isInduced_refl hd)]
  rfl

/-- The composite of induced isomorphisms is induced by the composite. -/
theorem isInducedSum_trans {d : BasedDiffeomorphism X X'} {e : BasedDiffeomorphism X' X''}
    {c : BasedDiffeomorphism X X''} (hc : ∀ p, c p = e (d p)) {T U}
    (hT : IsInducedSum Φ d T) (hU : IsInducedSum Φ e U) : IsInducedSum Φ c (T.trans U) := by
  intro s s'' H hH x
  obtain ⟨s', hs', -⟩ := d.existsUnique_pushesForward s
  obtain ⟨t, ht, -⟩ := e.existsUnique_pushesForward s'
  obtain rfl : c = e.comp d := BasedDiffeomorphism.ext hc
  obtain rfl := hH.1.unique (hs'.comp ht)
  obtain ⟨F, hF, -⟩ := (hΦ X s).existsUnique_isInduced (hΦ X' s') hs'
  obtain ⟨G, hG, -⟩ := (hΦ X' s').existsUnique_isInduced (hΦ X'' s'') ht
  rw [((hΦ X s).existsUnique_isInduced (hΦ X'' s'') hH.1).unique hH
    ((hΦ X'' s'').isInduced_trans hc hF hG)]
  exact (hU _ _ _ hG _).trans (congrArg G (hT _ _ _ hF x))

/-- Isotopic diffeomorphisms induce the same isomorphism. -/
theorem isInducedSum_of_areIsotopic {d d' : BasedDiffeomorphism X X'} (hdd : d.AreIsotopic d') {T}
    (hT : IsInducedSum Φ d T) : IsInducedSum Φ d' T := by
  intro s s' F hF x
  obtain ⟨t, ht, -⟩ := d.existsUnique_pushesForward s
  obtain rfl := hF.1.unique (hdd.pushesForward ht)
  obtain ⟨G, hG, -⟩ := (hΦ X s).existsUnique_isInduced (hΦ X' s') ht
  rw [((hΦ X s).existsUnique_isInduced (hΦ X' s') hF.1).unique hF
    ((hΦ X' s').isInduced_of_areIsotopic hdd hG)]
  exact hT _ _ _ hG x

/-- **The based mapping class group acts** on the sum by the induced isomorphisms, and the
stabiliser of a `Spin^c` structure acts on the summand. -/
theorem exists_representation (X : BasedThreeManifold) :
    ∃ (A : Representation (ZMod 2)[X] (Surface.Mod X.orientation {X.basepoint})
        (⨁ s : X.SpinClass, compatibleFamilies (Φ X s)))
      (S : X.SpinClass → Subgroup (Surface.Mod X.orientation {X.basepoint}))
      (B : ∀ s, Representation (ZMod 2)[X] (S s) (compatibleFamilies (Φ X s))),
      ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint}) (d : BasedDiffeomorphism X X) T,
        (∀ p, d p = g.1 p) → IsInducedSum Φ d T → A (QuotientGroup.mk g) = T ∧
          ∀ s, (QuotientGroup.mk g ∈ S s ↔ d.PushesForward s s) ∧
            ∀ hg x, T x s = B s ⟨QuotientGroup.mk g, hg⟩ (x s) := by
  choose T hT hu using existsUnique_isInducedSum hΦ (X := X) (X' := X)
  have hI : IsInducedFamily (R := (ZMod 2)[X])
      (M := fun s : X.SpinClass => compatibleFamilies (Φ X s))
      fun d s s' F => IsInduced (Φ X s) (Φ X s') d F :=
    { existsUnique := fun _ s s' hs => (hΦ X s).existsUnique_isInduced (hΦ X s') hs
      pushesForward := fun h => h.1
      comp := fun hF hG => (hΦ X _).isInduced_trans (fun _ => rfl) hF hG
      congr := fun hdd _ _ _ hF => (hΦ X _).isInduced_of_areIsotopic hdd hF }
  choose S B hB using hI.exists_stabiliser_action
  let ρ : Surface.diffeoGroup X.orientation {X.basepoint} →*
      Module.End (ZMod 2)[X] (⨁ s : X.SpinClass, compatibleFamilies (Φ X s)) :=
    { toFun := fun g => (T (.ofDiffeoGroup g)).toLinearMap
      map_one' := by
        rw [BasedDiffeomorphism.ofDiffeoGroup_one,
          ← hu _ _ (isInducedSum_refl hΦ fun _ => rfl)]
        rfl
      map_mul' := fun g h => by
        rw [BasedDiffeomorphism.ofDiffeoGroup_mul,
          ← hu _ _ (isInducedSum_trans hΦ (fun _ => rfl) (hT _) (hT _))]
        rfl }
  have hρ : Surface.smoothIsotopicToOne X.orientation {X.basepoint} ≤ ρ.ker := fun g hg => by
    have e : (QuotientGroup.mk 1 : Surface.Mod X.orientation {X.basepoint}) = QuotientGroup.mk g :=
      ((QuotientGroup.eq_one_iff g).2 hg).symm
    have h := isInducedSum_of_areIsotopic hΦ (BasedDiffeomorphism.areIsotopic_ofDiffeoGroup e)
      (hT (.ofDiffeoGroup 1))
    exact (congrArg LinearEquiv.toLinearMap (hu _ _ h)).symm.trans ρ.map_one
  refine ⟨QuotientGroup.lift _ ρ hρ, S,
    fun s => LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (B s),
    fun g d U hd hU => ?_⟩
  obtain rfl := BasedDiffeomorphism.eq_ofDiffeoGroup hd
  refine ⟨congrArg LinearEquiv.toLinearMap (hu _ _ hU).symm, fun s =>
    ⟨(hB s g _ hd).1, fun hg x => ?_⟩⟩
  obtain ⟨F, hF, -⟩ := hI.existsUnique _ s s (((hB s g _ hd).1).1 hg)
  rw [hU s s F hF x, ← (hB s g _ hd).2 hg F hF]
  rfl

end FurtherProofs.FloerNaturality

end
