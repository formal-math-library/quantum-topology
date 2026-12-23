/-
The homology of the cellular complexes of surfaces with incoming circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.IncomingCircles
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.ModuliCaps
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.EntryHomology

/-!
# Cellular complexes and chains on moduli spaces between any boundaries

The cellular complex of surfaces between any two boundaries, with or without circles on either side,
has the homology of the moduli space with coefficients in `det^d`.  Annuli turn the circles on both
sides into open boundaries that are alone on their boundary circles, for surfaces and for cells, and
such open surfaces form corresponding parts of the two complexes.

## Main results

* `FurtherNotions.OpenClosedModuli.hasHomology_iff`
* `FurtherNotions.OpenClosedModuli.nonempty_homology_iso_of_nonempty`
-/

open CategoryTheory ChainFactorization ChainFactorization.ClosedSector Set
open ChainFactorization.DerivedExtension StatementNotions.OpenModuli OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions

variable {L : Type u} {α δ : OpenClosedBoundary L} {β γ : OpenBoundary L}

namespace CircleCapping

open OpenClosedModuli (OrientedFamily openMap)

/-- The surfaces that turn open boundaries into incoming circles have degree `0`. -/
theorem IsPrecapping.degree_eq {W : OpenClosedFamily γ.1 α 0}
    {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier} (hW : IsPrecapping W e g) :
    W.degree = 0 := by
  obtain ⟨h, hW⟩ := hW
  have h₁ := hW.degree_eq
  have he := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at he
  obtain ⟨c, h₂, h₃⟩ : ∃ c : ℤ, (turnFamily W h).degree = c - γ.1.numOpen ∧
    W.degree = c - α.numOpen := ⟨_, rfl, rfl⟩
  have h₄ : ((turned α).numClosed : ℤ) = α.numClosed := rfl
  omega

variable {K : Type u} [Field K] {d : ℤ} {w : OrientedFamily γ.1 α 0}
  {e₀ : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g₀ : Fin α.numClosed → EuclideanHalfSpace 2 → w.1.carrier} {a : OrientedFamily δ β.1 0}
  {e : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin β.1.numOpen}
  {g : Fin δ.numClosed → EuclideanHalfSpace 2 → a.1.carrier}

/-- Turning the circles on both sides into open boundaries lowers the degree by `d` for each
outgoing circle. -/
theorem capChains_mem (hw : IsPrecapping w.1 e₀ g₀) (ha : IsCapping a.1 e g) {n : ℤ}
    {x : ((OpenClosedModuli.surfaceCategory L).hom α δ).Chains K d}
    (hx : x ∈ ((OpenClosedModuli.surfaceCategory L).hom α δ).ofDegree K d n) :
    capChains K d w a x ∈ ((surfaceCategory L).hom γ β).ofDegree K d (n - δ.numClosed * d) := by
  have hw' := chain_mem (K := K) (d := d) w.cls
  have ha' := chain_mem (K := K) (d := d) a.cls
  rw [OpenClosedModuli.OrientedFamily.degree_cls, hw.degree_eq] at hw'
  rw [OpenClosedModuli.OrientedFamily.degree_cls, ha.degree_eq] at ha'
  have h := (openMap γ β).mapChains_mem (OrientedPairing.cross_mem
    ((OpenClosedModuli.surfaceCategory L).comp γ.1 δ β.1) ha' (OrientedPairing.cross_mem
      ((OpenClosedModuli.surfaceCategory L).comp γ.1 α δ) hx hw'))
  rwa [show (0 : ℕ) + d * -δ.numClosed + (n + ((0 : ℕ) + d * 0)) = n - δ.numClosed * d by
    push_cast; ring] at h

/-- The surfaces with given rims and entries are those in which the circles on both sides have been
turned into open boundaries. -/
theorem isCapPart_ends (e₀ : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen)
    (e : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin β.1.numOpen) :
    IsCapPart e₀ e ((rimsPart γ.1 (range fun k => e (.inl k)) ⊓
      entriesPart β.1 (range fun k => e₀ (.inl k))).surfaceClasses
        (SurfaceFamily.detOrientationTheory L)) := fun {n} z => by
  refine (GluingSystem.Part.mem_classes_iff
    (ModuliPart.oriented _ (SurfaceFamily.detOrientationTheory L)) (n := n)
      (x := ⟨z.1.toOpen, z.2⟩)).trans ?_
  change (_ ∧ ∀ k ∈ range _, _) ↔ _
  rw [forall_mem_range]
  exact .rfl

end CircleCapping

namespace OpenClosedModuli

open CircleCapping CircleCap

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {H : ℤ → ModuleCat.{u} K}

/-- **The cellular complexes and the chains on the moduli spaces** of surfaces between any two
boundaries have the same homology. -/
theorem hasHomology_iff [Nonempty L] (α δ : OpenClosedBoundary L) :
    HasHomology (CellChains K d L) (α, δ) H ↔ HasHomology (moduliComplex K α δ) (det K d α δ) H := by
  obtain ⟨b⟩ := ‹Nonempty L›
  let opened (α : OpenClosedBoundary L) : OpenBoundary L :=
    ⟨⟨0, α.numClosed + α.numOpen, Fin.append (fun _ => b) α.src, Fin.append (fun _ => b) α.tgt⟩,
      rfl⟩
  have h₁ (α : OpenClosedBoundary L) (k) : (opened α).1.src (finSumFinEquiv (.inl k)) = b ∧
      (opened α).1.tgt (finSumFinEquiv (.inl k)) = b :=
    ⟨Fin.append_left (fun _ => b) α.src k, Fin.append_left (fun _ => b) α.tgt k⟩
  have h₂ (α : OpenClosedBoundary L) (k) : (opened α).1.src (finSumFinEquiv (.inr k)) = α.src k ∧
      (opened α).1.tgt (finSumFinEquiv (.inr k)) = α.tgt k :=
    ⟨Fin.append_right (fun _ => b) α.src k, Fin.append_right (fun _ => b) α.tgt k⟩
  obtain ⟨ε, hε⟩ := CircleCap.exists_isCaps K d (α := δ) (β := (opened δ).1) b rfl finSumFinEquiv
    (h₁ δ) (h₂ δ)
  obtain ⟨W, g₀, hW⟩ := exists_isPrecapping (α := α) (γ := opened α) finSumFinEquiv
    (fun k => (h₁ α k).1.trans (h₁ α k).2.symm) (fun k => (h₂ α k).1) fun k => (h₂ α k).2
  obtain ⟨A, g, hA⟩ := exists_isCapping (α := δ) (β := opened δ) finSumFinEquiv
    (fun k => (h₁ δ k).1.trans (h₁ δ k).2.symm) (fun k => (h₂ δ k).1) fun k => (h₂ δ k).2
  obtain ⟨o⟩ := nonempty_orientation W
  obtain ⟨o'⟩ := nonempty_orientation A
  let w : OrientedFamily (opened α).1 α 0 := ⟨W, o⟩
  let a : OrientedFamily δ (opened δ).1 0 := ⟨A, o'⟩
  obtain ⟨r, hr, hq⟩ := IsCapPart.exists_isHomologyIso (K := K) (d := d) (w := w) (a := a)
    (k := δ.numClosed * d) (isCapPart_ends (γ := opened α) (β := opened δ) finSumFinEquiv
      finSumFinEquiv) hW hA ⟨-(δ.numClosed * d), by rw [hA.degree_eq]; ring⟩
  refine (hasHomology_cellChains_iff (γ := (opened α).1) rfl finSumFinEquiv b (h₁ α) (h₂ α)
    hε).trans (Iff.trans (hasHomology_ends_iff (α := opened α) (β := opened δ) _ _).symm ?_)
  refine (hasHomology_shift_iff (g := r ∘ₗ (classEquiv K d α δ).toLinearMap) (fun {n x} hx => ?_)
    (IsHomologyIso.comp (.of_bijective (LinearMap.ext fun y => classEquiv_boundary y)
      (classEquiv K d α δ).bijective) hq)).symm
  have h := capChains_mem (w := w) (a := a) hW hA (mem_ofDegree_iff.1 hx)
  rwa [← hr] at h

/-- **The cellular complexes compute the homology of the moduli spaces** of surfaces between any two
boundaries, with coefficients in `det^d`. -/
theorem nonempty_homology_iso_of_nonempty [Nonempty L] (α δ : OpenClosedBoundary L) (n : ℤ) :
    Nonempty (homology (CellChains K d L) (α, δ) n ≅
      homology (moduliComplex K α δ) (det K d α δ) n) :=
  ((hasHomology_iff α δ).2 (hasHomology_homology _ _)).nonempty_homology_iso n

end OpenClosedModuli

end FurtherNotions

end
