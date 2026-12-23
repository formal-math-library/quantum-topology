/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.BorelDegrees
import Canon.Lemmas.ClassicalLanglands.BunG.Linked.Proofs.TorusDeformations
import Canon.Lemmas.ClassicalLanglands.Semistable.TorusBundle
import Canon.Lemmas.SatakeTheory.TorusTorsors.UniversalTorsor
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Mathlib.RingTheory.DualNumber

/-!
# Bundles on a curve of genus one that are induced from a torus

On a curve of genus one the torsors of degree zero of a maximal torus of a reductive group induce a
family of semistable bundles over a power of the curve. The first-order deformations of its general
members lie in the family.

## Main results

* `ClassicalLanglands.hasSemistableAdjoint_inducedBundle`
* `ClassicalLanglands.exists_torusFamily`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open AlgebraicGeometry.SplitTorus LanglandsTheory.BunPicard
open ComplementaryLemmas (exists_mapAlong_of_mapOver hasFibreDegree_character_of_mapOver)
open LanglandsSpectral (pullbackComparison isIso_pullbackComparison)
open SatakeTheory.MainEquivalence (curveGenus)

attribute [local instance] SatakeTheory.Tori.flat_hopfGroup
  SatakeTheory.Tori.locallyOfFinitePresentation_hopfGroup BorelTorus.isMonHom_algHomEquivSpec

namespace ClassicalLanglands

variable {k H Λ : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] {X : Over (Spec (CommRingCat.of k))}

/-- **A family of bundles induced from a torus** is semistable if the lines of the torus bundles
have degree zero. -/
theorem hasSemistableAdjoint_inducedBundle (hH : IsReductive k H)
    [IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom]
    (ν : H →ₐc[k] AddMonoidAlgebra k Λ) {a : Bun X (scheme k Λ)}
    (ha : ∀ χ, HasFibreDegree (a.torsor.associatedBundle (FDComod.character k χ)) 0) :
    ((StatementNotions.inducedBundle X
      (algHomEquivSpec (ν : H →ₐ[k] AddMonoidAlgebra k Λ))).obj a).HasSemistableAdjoint := by
  intro K _ _ b s _
  let m := SchemeTorsor.MapOver.ofPullback a.torsor (X ◁ s)
  obtain ⟨j, hj, hj'⟩ := exists_mapAlong_of_mapOver (.ofPullback (inducedAlong
    (algHomEquivSpec (ν : H →ₐ[k] AddMonoidAlgebra k Λ)) a.torsor) (X ◁ s)) m
    (toInducedAlong_proj _ _) (act_toInducedAlong _ _)
  refine SchemeTorsor.hasSemistableAdjoint_of_torsorMapAlong hH ⟨j, hj, hj'⟩ fun χ ↦
    ⟨0, le_rfl, ?_⟩
  have := isIso_pullbackComparison m (FDComod.character k χ)
  exact (ha χ K b s).of_iso (asIso (pullbackComparison m _))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {ι Y : Type*} [AddCommGroup Y]
  (D : CellDatum k H ι Λ Y)

include D

/-- **The bundles induced from a maximal torus** on a curve of genus one: there is a semistable
family over a proper variety to which every bundle over the dual numbers maps whose closed fibre is
a general member. -/
theorem exists_torusFamily [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
    (hX : curveGenus X = 1) :
    ∃ y : Bun X ((Spec (.of H)).asOver (Spec (.of k))), y.HasSemistableAdjoint ∧
      IsIntegral y.base.left ∧ IsProper y.base.hom ∧ ∃ W : y.base.left.Opens,
        (W : Set y.base.left).Nonempty ∧
          ∀ {w z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
            (_ : w.base ≅ (Spec (.of k)).asOver (Spec (.of k)))
            (_ : z.base ≅ (Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k))) (v : w ⟶ y),
            Set.range v.base.left ⊆ W → (w ⟶ z) → Nonempty (z ⟶ y) := by
  have : Algebra.Smooth k H := hH.1
  have := StatementNotions.isAffineHom_asOver (k := k) (A := H)
  obtain ⟨S, F, ⟨_, _⟩, hF, hS⟩ := exists_universalTorsor k Λ X
  let φ := algHomEquivSpec (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
  have hR : (Set.range D.P.root).Finite := by
    have : Finite ι := Set.finite_univ_iff.1 (((D.lneg.finite_toSet).union
      (D.lpos.finite_toSet)).subset fun i _ ↦ (em (i ∈ D.lpos)).symm.imp_left (D.mem_lneg_iff i).2)
    exact Set.finite_range _
  obtain ⟨W, hW, hWF⟩ := exists_opens_forall_not_iso (hX.trans_ne one_ne_zero) hF
    (fun E hE ↦ hS E (inferInstanceAs (Subsingleton (PrimeSpectrum k)))
      (inferInstanceAs (LocallyOfFiniteType (𝟙 _))) hE) hR fun ⟨i, hi⟩ ↦ D.P.ne_zero i hi
  let a : Bun X (scheme k Λ) := ⟨S, F⟩
  let I := StatementNotions.inducedBundle X φ
  refine ⟨I.obj a, hasSemistableAdjoint_inducedBundle hH D.torus hF, ‹_›, ‹_›, W, hW,
    fun {w z} e e' v hv u ↦ ?_⟩
  -- the bundle is induced from a member of the family
  let c : Bun X (scheme k Λ) := ⟨w.base, F.pullback (X ◁ v.base)⟩
  let f : c ⟶ a := ⟨v.base, .ofPullback _ _⟩
  let t : I.obj c ⟶ w := ⟨𝟙 w.base, v.map.lift (I.map f).map (X ◁ 𝟙 w.base)
    (show X ◁ 𝟙 w.base ≫ X ◁ v.base = X ◁ v.base by simp)⟩
  have hw : Nonempty w.base.left := ⟨e.inv.left (IsLocalRing.closedPoint k)⟩
  obtain ⟨b, g, ⟨i⟩⟩ := exists_inducedBundle_iso D hX (a := c) e
    (fun i ↦ hasFibreDegree_character_of_mapOver f.map (hF _))
    (fun i ↦ hWF f.map hw hv _ ⟨i, rfl⟩) e' (t ≫ u)
  -- it deforms in the family
  let j₀ : b.base ≅ z.base := Bun.toBase.mapIso (show I.obj b ≅ z from i)
  have : IsIso (j₀ ≪≫ e').hom.left := ((Over.forget _).mapIso (j₀ ≪≫ e')).isIso_hom
  have hN (p : PrimeSpectrum (TrivSqZeroExt k k)) (x) : x ∈ p.asIdeal ↔ IsNilpotent x :=
    ⟨fun hx ↦ (TrivSqZeroExt.isUnit_or_isNilpotent x).resolve_left fun h ↦
      p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx h), fun h ↦ nilradical_le_prime p.asIdeal h⟩
  have : Subsingleton ((Spec (.of (TrivSqZeroExt k k))).asOver (Spec (.of k))).left :=
    ⟨fun p q ↦ PrimeSpectrum.ext (Ideal.ext fun x ↦ (hN p x).trans (hN q x).symm)⟩
  have hb : Subsingleton b.base.left := (j₀ ≪≫ e').hom.left.homeomorph.injective.subsingleton
  have : Nonempty b.base.left := hw.map g.base.left
  have : ConnectedSpace b.base.left :=
    { isPreconnected_univ := Set.subsingleton_univ.isPreconnected, toNonempty := ‹_› }
  have : Module.Finite k (TrivSqZeroExt k k) := inferInstanceAs (Module.Finite k (k × k))
  have := StatementNotions.locallyOfFinitePresentation_asOver (k := k) (A := TrivSqZeroExt k k)
  have : LocallyOfFiniteType b.base.hom := Over.w (j₀ ≪≫ e').hom ▸ inferInstance
  obtain ⟨s, ⟨m⟩⟩ := hS b.torsor ‹_› ‹_› fun χ ↦ by
    obtain ⟨d, hd⟩ := ComplementaryLemmas.Picard.exists_hasFibreDegree
      ⟨_, isInvertible_character b.torsor χ⟩
    have hc := hasFibreDegree_character_of_mapOver g.map hd
    have h0 := hasFibreDegree_character_of_mapOver f.map (hF χ)
    obtain rfl := HasFibreDegree.eq (isInvertible_character c.torsor χ) hw.some hc h0
    exact hd
  exact ⟨i.inv ≫ I.map (⟨s, m⟩ : b ⟶ a)⟩

end ClassicalLanglands

end
