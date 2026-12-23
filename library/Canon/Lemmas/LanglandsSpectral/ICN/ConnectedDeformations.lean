import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteComparison
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates

/-!
# Comparison of prestacks with connected deformations

Let `f : X ⟶ Y` be a map of Postnikov local left fibrations over animated algebras that is a weak
equivalence over ordinary algebras.  If a point over `T` has one component of deformations over
`T ⊕ N[n]` for `n ≥ 1`, in `X` and in `Y`, then `f` is an equivalence: nothing is asked of the
automorphisms over ordinary algebras.  So local systems on an affine curve are compared with
torsors that have a derivation lifting a vector field.

## Main results

* `LanglandsSpectral.isEquivalenceOver_of_connectedDeformations`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat DerivedGeometry
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap commQuotientMap_surjective)
open SSet (overFibreMap leftFibrations hoObj edgeClass)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The induction over one module. -/
theorem isWeakEquivalence_fibre_squareZeroShift_of_connectedDeformations
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hsX : ∀ m : ℕ, SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) X)
    (hsY : ∀ m : ℕ, SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) Y)
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)))
    (hiX : ∀ n : ℕ, InjectiveOnShift X (n + 1 : ℕ))
    (hiY : ∀ n : ℕ, InjectiveOnShift Y (n + 1 : ℕ)) (n : ℕ) :
    HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (squareZeroShift k T N (n : ℕ)))) := by
  have := animatedAlgebras.quasicategory k
  have hsh : ∀ m : ℕ, ∀ i : ℤ, i < 0 → (squareZeroShift k T N m).obj.deg i = ⊥ := fun m =>
    squareZeroShift_connective k T N (Int.natCast_nonneg m)
  have hcov : ∀ m : ℕ, ∀ i : ℤ, i < 0 → (splitSquareZero k T N m).cover.obj.deg i = ⊥ := fun m =>
    (splitSquareZero k T N m).cover_connective (hsh m)
  have hQd : ∀ j : ℤ, ∀ i : ℤ, i ≠ 0 →
      (commQuotient (splitSquareZero k T N j).isDGIdeal_ann).obj.deg i = ⊥ :=
    splitSquareZero_quotient_discrete k T N
  have hdc : ∀ m : ℕ, HigherCat.IsWeakEquivalence
      (overFibreMap f (resolvedPoint (splitSquareZero k T N m).cover)) :=
    fun m => (isWeakEquivalence_fibre_resolvedPoint_iff hX hY f (hcov m)
      (fun i hi => hQd m i hi.ne) _ (splitSquareZero k T N m).toQuot_surjective
      fun a ha hda => (splitSquareZero k T N m).exists_toQuot_primitive' ha hda).2 (hd _ (hQd m))
  induction n with
  | zero => exact hd _ (squareZeroShift_zero_discrete k T N)
  | succ n ih =>
    let S := splitSquareZero k T N (n : ℕ)
    let S' := splitSquareZero k T N (n + 1 : ℕ)
    let q' := commQuotientMap S'.isDGIdeal_ann
    let A := squareZeroShift k T N (n + 1 : ℕ)
    let Q := commQuotient S'.isDGIdeal_ann
    let h : commQuotient S.isDGIdeal_ann ⟶ A :=
      splitSection k T N (n : ℕ) ≫ S.incl ≫ S.toBase ≫ splitBaseMap k T N (n : ℕ)
    have hbij : Function.Bijective (h ≫ q').hom.toAlgHom := by
      simp only [h, Category.assoc]
      exact bijective_splitQuotientStep T N (n : ℕ)
    obtain ⟨b, hb₁, hb₂⟩ := exists_inv_resolvedClass
      (fun i hi => hQd n i hi.ne) (fun i hi => hQd (n + 1 : ℕ) i hi.ne) (h ≫ q') hbij.2
      fun a ha _ => ⟨0, by
        rw [hbij.1 (ha.trans (map_zero _).symm)]; exact ⟨map_zero _, map_zero _⟩⟩
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX (resolvedPoint A)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY (resolvedPoint A)
    -- over every point of the quotient there is one at which the loops agree
    have htriv : ∀ y' : (algebraFibre X Q) _⦋0⦌, ∃ t : (algebraFibre X A) _⦋0⦌,
        Transports (resolvedClass q') t y' ∧ HigherCat.IsWeakEquivalence
          (HigherCat.pathsMap (overFibreMap f (resolvedPoint A))
            (SSet.const t) (SSet.const t)) := by
      intro y'
      obtain ⟨y, hy⟩ := Transports.exists_left hX hb₂ y'
      obtain ⟨a, ha⟩ :=
        Transports.exists_right hX (resolvedClass (splitSection k T N (n : ℕ))) y
      obtain ⟨z, hz, hloop⟩ := exists_isWeakEquivalence_pathsMap_base S hX hY f (hsX _) (hsY _)
        (hdc _) (hd _ (hQd _)) ih a
      obtain ⟨t, ht⟩ := Transports.exists_right hX (resolvedClass (splitBaseMap k T N (n : ℕ))) z
      obtain ⟨w, hw⟩ := Transports.exists_right hX (resolvedClass q') t
      refine ⟨t, hw.congr hX rfl ?_, ?_⟩
      · refine Transports.π₀_mk_eq hX ?_ hy
        have e := ((ha.trans hX hz).trans hX ht).trans hX hw
        simp only [← resolvedClass_comp] at e
        simpa only [h, q', Category.assoc] using e
      · obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (resolvedClass (splitBaseMap k T N (n : ℕ)))
        obtain ⟨i, hi₁, hi₂⟩ := exists_inv_resolvedClass
          (splitSquareZero_base_connective T N (Int.natCast_nonneg n)) (hsh (n + 1))
          (splitBaseMap k T N (n : ℕ)) (splitBaseMap_bijective k T N _).2 fun a ha _ => ⟨0, by
            rw [(splitBaseMap_bijective k T N _).1 (ha.trans (map_zero _).symm)]
            exact ⟨map_zero _, map_zero _⟩⟩
        refine (isWeakEquivalence_pathsMap_iff_of_transports hX hY f e
          ((isInvertibleEdge_iff_isIso_class e).2 (by rw [he]; exact ⟨i, hi₁, hi₂⟩)) ?_).1 hloop
        rw [show edgeClass e = resolvedClass (splitBaseMap k T N (n : ℕ)) from he]
        exact ht
    have hQ := (hd Q (hQd _)).bijective_mapπ₀
    refine HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops _ ⟨?_, ?_⟩ fun x => ?_
    · intro p p' hp
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective p
      obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective p'
      obtain ⟨y, hy⟩ := Transports.exists_right hX (resolvedClass q') x
      obtain ⟨y', hy'⟩ := Transports.exists_right hX (resolvedClass q') x'
      refine hiX n T N x x' y hy (hy'.congr hX rfl (hQ.1 ?_))
      simp only [SSet.mapπ₀_mk] at hp ⊢
      exact Transports.π₀_mk_eq hY ((hy'.map f).congr hY hp.symm rfl) (hy.map f)
    · intro p
      obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective p
      obtain ⟨v, hv⟩ := Transports.exists_right hY (resolvedClass q') z
      obtain ⟨s, hs⟩ := hQ.2 (SSet.π₀.mk v)
      obtain ⟨y', rfl⟩ := SSet.π₀.mk_surjective s
      obtain ⟨t, ht, -⟩ := htriv y'
      refine ⟨SSet.π₀.mk t, ?_⟩
      rw [SSet.mapπ₀_mk] at hs ⊢
      exact hiY n T N _ z v ((ht.map f).congr hY rfl hs) hv
    · obtain ⟨x, rfl⟩ : ∃ z, SSet.const z = x := ⟨_, HigherCat.const_yonedaEquiv x⟩
      obtain ⟨y, hy⟩ := Transports.exists_right hX (resolvedClass q') x
      obtain ⟨t, ht, hloop⟩ := htriv y
      refine (isWeakEquivalence_pathsMap_iff_of_transports hX hY f (SSet.Edge.id _)
        (InfinityCat.isInvertibleEdge_id _) ?_).1 hloop
      rw [show edgeClass (SSet.Edge.id (resolvedPoint A)) = 𝟙 _ from
        HomotopyCategory.homMk_id _]
      exact (transports_id_iff hX).2 (hiX n T N t x y ht hy)

/-- **Equivalences from connected deformations.** A map of Postnikov local left fibrations that is
a weak equivalence over ordinary algebras is an equivalence when in both of them a point has one
component of deformations over `T ⊕ N[n]`, `n ≥ 1`. -/
theorem isEquivalenceOver_of_connectedDeformations
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y) (hlX : IsPostnikovLocal X) (hlY : IsPostnikovLocal Y)
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)))
    (hiX : ∀ n : ℕ, InjectiveOnShift X (n + 1 : ℕ))
    (hiY : ∀ n : ℕ, InjectiveOnShift Y (n + 1 : ℕ)) :
    IsEquivalenceOver X.hom Y.hom f.left :=
  have := animatedAlgebras.quasicategory k
  isEquivalenceOver_of_isWeakEquivalence_fibres hX hY f fun x =>
    isWeakEquivalence_fibre_of_postnikov hT hX hY f hlX.tower hlY.tower hd
      (fun _ hA _ n => isWeakEquivalence_fibre_postnikovBase hX hY f
        (fun T _ _ N _ _ _ _ _ _ m =>
          isWeakEquivalence_fibre_squareZeroShift_of_connectedDeformations T N hX hY f
            (hlX.split T N) (hlY.split T N) hd hiX hiY (m + 1)) hA n) x

end LanglandsSpectral

end
