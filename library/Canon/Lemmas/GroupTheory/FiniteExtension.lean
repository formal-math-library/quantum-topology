import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.Index

/-!
# Finite extensions and finite generation

A finitely presented group is obtained from any finitely generated group mapping to it by
adjoining finitely many generators and finitely many relators, and finite generation passes to
extensions and to overgroups of finite index.

## Main results

* `Group.IsFinitelyPresented.exists_coprod_freeGroup`
* `Group.fg_of_fg_ker_of_fg_range`
* `Subgroup.fg_of_finiteIndex_fg`
-/

open Monoid

universe u v

variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- A finitely presented group is a finite extension, by generators and relators, of every
finitely generated group that maps to it. -/
theorem Group.IsFinitelyPresented.exists_coprod_freeGroup [Group.IsFinitelyPresented G]
    [Group.FG H] (f : H →* G) :
    ∃ (k : ℕ) (h : Fin k → G),
      Function.Surjective (Coprod.lift f (FreeGroup.lift h)) ∧
        (Coprod.lift f (FreeGroup.lift h)).ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n, φ, hφ, R, hR, hRφ⟩ := Group.IsFinitelyPresented.out (G := G)
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.1 ‹Group.FG H›
  choose w hw using fun x : H => hφ (f x)
  have hlift : FreeGroup.lift (fun i => φ (FreeGroup.of i)) = φ :=
    FreeGroup.ext_hom _ _ fun i => by simp
  refine ⟨n, fun i => φ (FreeGroup.of i), ?_, ?_⟩
  · intro g
    obtain ⟨z, rfl⟩ := hφ g
    exact ⟨Coprod.inr z, by rw [Coprod.lift_apply_inr, hlift]⟩
  let T : Set (Coprod H (FreeGroup (Fin n))) :=
    (fun x => Coprod.inl x * (Coprod.inr (w x))⁻¹) '' S ∪ Coprod.inr '' R
  refine ⟨T, (hSfin.image _).union (hR.image _), ?_⟩
  set N := Subgroup.normalClosure T
  rw [hlift]
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) fun z hz => ?_
  · rintro _ (⟨x, -, rfl⟩ | ⟨r, hr, rfl⟩)
    · simp [hw]
    · have : r ∈ φ.ker := hRφ ▸ Subgroup.subset_normalClosure hr
      simpa using this
  -- modulo the relators every element comes from the free group
  have hall : (QuotientGroup.mk' N).range ≤ ((QuotientGroup.mk' N).comp Coprod.inr).range := by
    rw [MonoidHom.range_eq_map, ← Coprod.range_inl_sup_range_inr, Subgroup.map_sup,
      sup_le_iff, ← MonoidHom.range_comp, ← MonoidHom.range_comp]
    refine ⟨?_, le_rfl⟩
    rw [MonoidHom.range_eq_map, ← hS, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨w x, ?_⟩
    have : QuotientGroup.mk' N (Coprod.inl x * (Coprod.inr (w x))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inl ⟨x, hx, rfl⟩))
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    exact this.symm
  obtain ⟨y, hy⟩ := hall ⟨z, rfl⟩
  have hmem : (Coprod.inr y)⁻¹ * z ∈ N := QuotientGroup.eq.1 hy
  have hN : N ≤ (Coprod.lift f φ).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨x, -, rfl⟩ | ⟨r, hr, rfl⟩)
    · simp [hw]
    · have : r ∈ φ.ker := hRφ ▸ Subgroup.subset_normalClosure hr
      simpa using this
  have hyker : y ∈ φ.ker := by
    have := MonoidHom.mem_ker.1 (hN hmem)
    rw [map_mul, MonoidHom.mem_ker.1 hz, mul_one, map_inv, inv_eq_one, Coprod.lift_apply_inr]
      at this
    exact this
  have hyN : Coprod.inr y ∈ N := by
    have hle : Subgroup.normalClosure R ≤ N.comap Coprod.inr :=
      Subgroup.normalClosure_le_normal fun r hr =>
        Subgroup.subset_normalClosure (Or.inr ⟨r, hr, rfl⟩)
    exact hle (hRφ.symm ▸ hyker)
  simpa using N.mul_mem hyN hmem

/-- A group is finitely generated if a homomorphism out of it has finitely generated kernel and
range. -/
theorem Group.fg_of_fg_ker_of_fg_range (f : G →* H) (hker : f.ker.FG) (hrange : f.range.FG) :
    Group.FG G := by
  obtain ⟨K, hK, hKfin⟩ := (Subgroup.fg_iff _).1 hker
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).1 hrange
  have hlift : ∀ t : T, ∃ g, f g = (t : H) := fun t =>
    MonoidHom.mem_range.1 (hT ▸ Subgroup.subset_closure t.2)
  choose s hs using hlift
  have : Finite T := hTfin
  refine Group.fg_iff.2 ⟨K ∪ Set.range s, ?_, hKfin.union (Set.finite_range s)⟩
  rw [eq_top_iff]
  intro g _
  have hle : f.range ≤ (Subgroup.closure (K ∪ Set.range s)).map f := by
    rw [← hT, Subgroup.closure_le]
    exact fun t ht => ⟨s ⟨t, ht⟩, Subgroup.subset_closure (Or.inr ⟨_, rfl⟩), hs ⟨t, ht⟩⟩
  obtain ⟨g', hg', hfg⟩ := hle ⟨g, rfl⟩
  have : g'⁻¹ * g ∈ Subgroup.closure (K ∪ Set.range s) := by
    refine Subgroup.closure_mono Set.subset_union_left ?_
    rw [hK]
    simp [hfg]
  simpa using Subgroup.mul_mem _ hg' this

/-- A group with a finitely generated subgroup of finite index is finitely generated. -/
theorem Subgroup.fg_of_finiteIndex_fg (K : Subgroup G) [K.FiniteIndex] (hK : K.FG) :
    Group.FG G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).1 hK
  let r : G ⧸ K → G := Quotient.out
  refine Group.fg_iff.2 ⟨S ∪ Set.range r, ?_, hSfin.union (Set.finite_range r)⟩
  rw [eq_top_iff]
  intro g _
  have h1 : (r g)⁻¹ * g ∈ Subgroup.closure (S ∪ Set.range r) := by
    refine Subgroup.closure_mono Set.subset_union_left ?_
    rw [hS]
    exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ K))
  have h2 : r g ∈ Subgroup.closure (S ∪ Set.range r) :=
    Subgroup.subset_closure (Or.inr ⟨(g : G ⧸ K), rfl⟩)
  simpa using Subgroup.mul_mem _ h2 h1
