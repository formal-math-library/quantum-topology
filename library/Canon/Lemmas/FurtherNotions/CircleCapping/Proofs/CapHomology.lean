/-
Capping closed boundaries is a quasi-isomorphism.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.ShiftPairing
import Canon.Lemmas.FurtherNotions.CircleCapping.CappedHomotopy
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.CapClasses
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.CappedHomology

/-!
# Capping closed boundaries on chains

## Main results

* `FurtherNotions.CircleCapping.IsCapPart.exists_isHomologyIso`
* `FurtherNotions.CircleCapping.IsCapping.exists_isHomologyIso`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension Function Set Simplicial
open StatementNotions.OpenModuli OrientedSimplicialSet GComplex

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

open OpenClosedModuli (OrientedFamily openMap)

variable {L : Type u} {α δ : OpenClosedBoundary L} {β γ : OpenBoundary L}
  {w : OrientedFamily γ.1 α 0} {e₀ : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g₀ : Fin α.numClosed → EuclideanHalfSpace 2 → w.1.carrier} {a : OrientedFamily δ β.1 0}
  {e : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin β.1.numOpen}
  {g : Fin δ.numClosed → EuclideanHalfSpace 2 → a.1.carrier} {K : Type u} [Field K] {d k : ℤ}

theorem boundary_capChains (hk : Even (d * a.1.degree - k))
    (x : ((OpenClosedModuli.surfaceCategory L).hom α δ).Chains K d) :
    capChains K d w a (boundary K d _ x) = (koszul K k • boundary K d _) (capChains K d w a x) := by
  let S := OpenClosedModuli.surfaceCategory L
  let v : (S.hom γ.1 α).Chains K d := chain K d w.cls
  let u : (S.hom δ β.1).Chains K d := chain K d a.cls
  have h₀ : ∀ x : (S.hom α δ).Chains K d, boundary K d _ ((S.comp γ.1 α δ).cross K d x v) =
      (S.comp γ.1 α δ).cross K d (boundary K d _ x) v := fun x =>
    LinearMap.congr_fun (f := boundary K d _ ∘ₗ ((S.comp γ.1 α δ).cross K d).flip v)
      (g := ((S.comp γ.1 α δ).cross K d).flip v ∘ₗ boundary K d _) (chains_ext fun σ => by
        refine ((S.comp γ.1 α δ).boundary_cross_chain σ w.cls).trans ?_
        rw [OrientedPairing.boundary_chain_zero, map_zero, smul_zero, add_zero]
        rfl) x
  have h : ∀ y : (S.hom γ.1 δ).Chains K d, boundary K d _ ((S.comp γ.1 δ β.1).cross K d u y) =
      koszul K k • (S.comp γ.1 δ β.1).cross K d u (boundary K d _ y) := fun y => by
    refine ((S.comp γ.1 δ β.1).boundary_cross (chain_mem a.cls) y).trans ?_
    rw [OrientedPairing.boundary_chain_zero, map_zero, LinearMap.zero_apply, zero_add]
    refine congrArg (· • _) (koszul_congr (R := K) ?_)
    rwa [Nat.cast_zero, zero_add, OpenClosedModuli.OrientedFamily.degree_cls]
  have h' := (openMap γ β).boundary_mapChains (K := K) (d := d)
    ((S.comp γ.1 δ β.1).cross K d u ((S.comp γ.1 α δ).cross K d x v))
  rw [h, h₀, map_smul] at h'
  rw [LinearMap.smul_apply]
  refine Eq.trans ?_ (congrArg (koszul K k • ·) h').symm
  rw [smul_smul, koszul_self, one_smul]
  rfl

theorem cappedInclusion_chain {κ : Type} {s : κ → Fin γ.1.numOpen ⊕ Fin β.1.numOpen} {n : ℕ}
    (σ : (cappedSurfaces (SurfaceFamily.detOrientationTheory L) s).simplices _⦋n⦌) :
    cappedInclusion K d s (chain K d σ) =
      chain K d (X := (surfaceCategory L).hom γ β) σ.1 := Hom.mapChains_chain _ σ

theorem injective_cappedInclusion {κ : Type} {s : κ → Fin γ.1.numOpen ⊕ Fin β.1.numOpen} :
    Function.Injective (cappedInclusion K d s) :=
  injective_of_chain (X := cappedSurfaces (SurfaceFamily.detOrientationTheory L) s)
    (F := fun _ σ => σ.1) (fun _ _ _ => Subtype.ext) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => 1) fun σ => (cappedInclusion_chain σ).trans (one_smul _ _).symm

/-- The boundaries of chains on a part. -/
theorem smul_boundary_mem_range {X : OrientedSimplicialSet.{u}} (A : X.Part) (c : K)
    {y : X.Chains K d} (hy : y ∈ LinearMap.range (A.proj K d)) :
    (c • boundary K d X) y ∈ LinearMap.range (A.proj K d) := by
  obtain ⟨y, rfl⟩ := hy
  exact ⟨(c • boundary K d X) y, by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, A.boundary_proj]⟩

namespace IsCapPart

variable {A : ((surfaceCategory L).hom γ β).Part} (hA : IsCapPart e₀ e A)
  (hw : IsPrecapping w.1 e₀ g₀) (ha : IsCapping a.1 e g)

include hA hw ha

theorem proj_capChains (x : ((OpenClosedModuli.surfaceCategory L).hom α δ).Chains K d) :
    A.proj K d (capChains K d w a x) = capChains K d w a x :=
  LinearMap.congr_fun (f := A.proj K d ∘ₗ capChains K d w a) (chains_ext fun σ => by
    rw [LinearMap.comp_apply, capChains_chain, LinearMap.map_smul_of_tower,
      Part.proj_chain (hA.mem_capClass hw ha σ)]) x

theorem proj_mem_range (y : (cappedSurfaces (SurfaceFamily.detOrientationTheory L)
      (Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k)))).Chains K d) :
    A.proj K d (cappedInclusion K d _ y) ∈ LinearMap.range (capChains K d w a) := by
  have h : (LinearMap.range (capChains K d w a)).mkQ ∘ₗ A.proj K d ∘ₗ
      cappedInclusion K d (Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k))) = 0 :=
    chains_ext fun {n} σ => by
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      rw [LinearMap.comp_apply, cappedInclusion_chain]
      by_cases h : A.mem σ.1
      · obtain ⟨ρ, hρ⟩ := hA.exists_capClass hw ha h σ.2
        refine ⟨(d * a.1.degree * n).negOnePow • chain K d ρ, ?_⟩
        rw [LinearMap.map_smul_of_tower, capChains_chain, smul_smul, Int.units_mul_self, one_smul,
          hρ]
        exact (Part.proj_chain h).symm
      · have h₀ : A.proj K d (chain K d σ.1) = 0 := Part.proj_chain_of_not h
        exact h₀ ▸ zero_mem _
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h y)

/-- **Capping closed boundaries** is a quasi-isomorphism to the chains on open surfaces whose capped
boundaries are alone on their boundary circles. -/
theorem exists_isHomologyIso [CharZero K] (hk : Even (d * a.1.degree - k)) :
    ∃ r : ((OpenClosedModuli.surfaceCategory L).hom α δ).Chains K d →ₗ[K]
        LinearMap.range (A.proj K d), (∀ x, (r x).1 = capChains K d w a x) ∧
      IsHomologyIso (boundary K d _) ((koszul K k • boundary K d _).restrict
        fun _ => smul_boundary_mem_range A _) r := by
  have hT := SurfaceFamily.isSmooth_detOrientationTheory L
  have hs : Function.Injective (Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k)) :
      Fin α.numClosed ⊕ Fin δ.numClosed → Fin γ.1.numOpen ⊕ Fin β.1.numOpen) :=
    Sum.map_injective.2 ⟨e₀.injective.comp Sum.inl_injective, e.injective.comp Sum.inl_injective⟩
  have hp : ∀ y, A.proj K d ((koszul K k • boundary K d _) y) =
      (koszul K k • boundary K d _) (A.proj K d y) := fun y => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, Part.boundary_proj]
  exact ⟨_, fun _ => rfl, isHomologyIso_codRestrict boundary_boundary (injective_capChains hw ha)
    (boundary_capChains hk) hp (Part.proj_proj _) (fun x => ⟨_, hA.proj_capChains hw ha x⟩)
    (fun _ => smul_boundary_mem_range A _) injective_cappedInclusion
    (isHomologyIso_smul (isHomologyIso_cappedSurfaces hT hs K d) k)
    (hA.proj_mem_range hw ha) fun x hx => ha.exists_sub_mem_range hw hx⟩

end IsCapPart

/-- Without incoming circles the thinnest strips are caps. -/
theorem exists_isPrecapping_strip (γ : OpenBoundary L) :
    ∃ (w : OrientedFamily γ.1 γ.1 0) (e₀ : _) (g₀ : _), IsPrecapping w.1 e₀ g₀ ∧
      w.cls = (OpenClosedModuli.surfaceCategory L).strip 0 (.refl γ.1) := by
  obtain ⟨w, hw⟩ := OrientedFamily.exists_isThin 0 (.refl γ.1)
  have h₀ := StatementNotions.OpenModuli.OpenClosedFamily.isEmpty_closed γ
  have h : ∀ k b z, w.1.outgoing k b z = w.1.incoming k b z := fun k b z => by
    have h := hw.1.1 b ⟨k, z⟩
    rwa [OpenClosedModuli.EndPoint.map_refl] at h
  refine ⟨w, Equiv.emptySum _ _, isEmptyElim, ⟨isTurnable_of_open w.1, isEmptyElim,
    fun _ => isEmptyElim, isEmptyElim, isEmptyElim, fun b p => .inr ?_, isEmptyElim, isEmptyElim,
    fun k b z => (h (.inr k) b _).symm⟩, (OrientedFamily.strip_eq hw).symm⟩
  obtain ⟨⟨k | k, z⟩, rfl⟩ := hw.1.2 b p
  · exact isEmptyElim k
  · exact ⟨k, turnCollar z, (h _ b _).trans (congrArg _ (turnCollar_turnCollar z))⟩

variable (e K d) in
/-- The chains on open surfaces whose capped boundaries are alone on their boundary circles. -/
abbrev capSummand :
    Summand (homFunctor (.id K (OrientedCategory.ChainCategory (surfaceCategory L) K d)) ⟨β⟩) :=
  (surfaceRims (SurfaceFamily.detOrientationTheory L) (range fun k => e (.inl k))).classes.summand
    (.id K _)

/-- Capping closed boundaries of surfaces from open ones is a quasi-isomorphism to the chains on
open surfaces whose capped boundaries are alone on their boundary circles. -/
theorem IsCapping.exists_isHomologyIso [CharZero K] (ha : IsCapping a.1 e g)
    (hk : Even (d * a.1.degree - k)) :
    ∃ r : ((OpenClosedModuli.surfaceCategory L).hom γ.1 δ).Chains K d →ₗ[K]
        (capSummand e K d).functor.obj ⟨γ⟩, (∀ x, (r x).1 = (openMap γ β).mapChains K d
          (((OpenClosedModuli.surfaceCategory L).comp γ.1 δ β.1).cross K d (chain K d a.cls) x)) ∧
      IsHomologyIso (boundary K d _) ((shiftFunctor (capSummand e K d).functor k).d ⟨γ⟩) r := by
  obtain ⟨w, e₀, g₀, hw, h⟩ := exists_isPrecapping_strip γ
  have h₀ := StatementNotions.OpenModuli.OpenClosedFamily.isEmpty_closed γ
  let I := surfaceRims (SurfaceFamily.detOrientationTheory L) (range fun k => e (.inl k))
  have hA : IsCapPart e₀ e (I.classes.part γ) := fun {n} z =>
    (I.mem_classes_iff (n := n) (x := ⟨z.1.toOpen, z.2⟩)).trans (and_iff_left isEmptyElim).symm
  obtain ⟨r, hr, hr'⟩ := hA.exists_isHomologyIso (K := K) hw ha hk
  refine ⟨r, fun x => (hr x).trans ?_, hr'⟩
  refine congrArg (fun x => (openMap γ β).mapChains K d
    (((OpenClosedModuli.surfaceCategory L).comp γ.1 δ β.1).cross K d (chain K d a.cls) x)) ?_
  exact (congrArg (fun v => ((OpenClosedModuli.surfaceCategory L).comp γ.1 γ.1 δ).cross K d x
    (chain K d v)) h).trans ((OpenClosedModuli.surfaceCategory L).comp_stripChain_refl x)

end FurtherNotions.CircleCapping
