/-
Nilpotent quotients of a group over whose maps central extensions split.
-/
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Stallings' theorem on nilpotent quotients, group-theoretic part

Let `f` be a homomorphism from a free group `F` to a group `G` that induces a bijection of the
abelianisations.  Suppose that every homomorphism from `G` to a group `Q` lifts to every central
extension of `Q`, as is the case when the second homology of `G` vanishes.  Then `f` induces a
bijection of the quotients by every term of the lower central series.

The inverse is built by induction on the term: the inverse modulo the `m`-th term lifts to a
homomorphism to the central extension `F / F_(m + 1)` of `F / F_m`, and the lift is corrected by
a homomorphism to the kernel, which is prescribed on the images of the generators.

## Main results

* `MonoidHom.exists_mul_of_mem_center`: a homomorphism may be multiplied by one with central
  values.
* `FreeGroup.exists_leftInverse_modLowerCentral`: the left inverses.
* `FreeGroup.comap_lowerCentralSeries_eq`: no element outside a term of the series maps into it.
* `FreeGroup.bijective_map_lowerCentralSeries`: the bijections of the quotients.
-/

universe u v

/-- The product of a homomorphism with a homomorphism with central values is a homomorphism. -/
theorem MonoidHom.exists_mul_of_mem_center {G E : Type*} [Group G] [Group E] (φ χ : G →* E)
    (hχ : ∀ g, χ g ∈ Subgroup.center E) : ∃ ψ : G →* E, ∀ g, ψ g = φ g * χ g := by
  refine ⟨MonoidHom.mk' (fun g => φ g * χ g) fun a b => ?_, fun _ => rfl⟩
  have h : φ b * χ a = χ a * φ b := Subgroup.mem_center_iff.1 (hχ a) (φ b)
  rw [map_mul, map_mul, mul_assoc (φ a), mul_assoc (φ a), ← mul_assoc (φ b), h, mul_assoc (χ a)]

namespace FreeGroup

open scoped commutatorElement

variable {α : Type u} {G : Type v} [Group G]

/-- For every `m` there is a homomorphism from `G` to `F / F_m` that undoes `f`, if the
abelianisation of `f` is bijective and homomorphisms from `G` lift to the central extensions
`F / F_(m + 1) → F / F_m`. -/
theorem exists_leftInverse_modLowerCentral (f : FreeGroup α →* G)
    (hab : Function.Bijective (Abelianization.map f))
    (hlift : ∀ (E Q : Type u) [Group E] [Group Q] (p : E →* Q), Function.Surjective p →
      p.ker ≤ Subgroup.center E → ∀ ψ : G →* Q, ∃ ψ' : G →* E, ∀ g, p (ψ' g) = ψ g)
    (m : ℕ) :
    ∃ ψ : G →* FreeGroup α ⧸ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m,
      ∀ x, ψ (f x) = QuotientGroup.mk x := by
  induction m with
  | zero =>
    exact ⟨1, fun x => ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_top x)).symm⟩
  | succ m ih =>
    obtain ⟨ψ, hψ⟩ := ih
    let L := (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m
    let L' := (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries (m + 1)
    have hle : L' ≤ L := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ m)
    let p : FreeGroup α ⧸ L' →* FreeGroup α ⧸ L := QuotientGroup.map L' L (MonoidHom.id (FreeGroup α)) hle
    have hp : Function.Surjective p := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨QuotientGroup.mk x, rfl⟩
    have hker : p.ker ≤ Subgroup.center (FreeGroup α ⧸ L') := by
      intro y hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have hx : x ∈ L := (QuotientGroup.eq_one_iff x).1 hy
      rw [Subgroup.mem_center_iff]
      intro z
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
      have h : ⁅x, a⁆ ∈ L' := Subgroup.commutator_mem_commutator hx (Subgroup.mem_top a)
      have h1 := (QuotientGroup.eq_one_iff ⁅x, a⁆).2 h
      rw [← QuotientGroup.mk'_apply, map_commutatorElement] at h1
      exact (commutatorElement_eq_one_iff_mul_comm.1 h1).symm
    obtain ⟨φ, hφ⟩ := hlift (FreeGroup α ⧸ L') (FreeGroup α ⧸ L) p hp hker ψ
    let Z := Subgroup.center (FreeGroup α ⧸ L')
    let _ : CommGroup Z :=
      { (inferInstance : Group Z) with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }
    have hmem : ∀ a : α, (φ (f (of a)))⁻¹ * QuotientGroup.mk (of a) ∈ Z := by
      intro a
      apply hker
      refine MonoidHom.mem_ker.2 ((p.map_mul _ _).trans ?_)
      exact (congrArg (· * _) ((p.map_inv _).trans (congrArg _ ((hφ _).trans (hψ _))))).trans
        (inv_mul_cancel _)
    let w : FreeGroup α →* Z := lift fun a => ⟨_, hmem a⟩
    let χ : G →* Z := ((Abelianization.lift w).comp
      (MulEquiv.ofBijective _ hab).symm.toMonoidHom).comp Abelianization.of
    have hχ : ∀ a, χ (f (of a)) = w (of a) := by
      intro a
      change Abelianization.lift w ((MulEquiv.ofBijective _ hab).symm
        (Abelianization.of (f (of a)))) = _
      have e : (MulEquiv.ofBijective _ hab) (Abelianization.of (of a)) =
          Abelianization.of (f (of a)) := Abelianization.map_of f _
      rw [← e, MulEquiv.symm_apply_apply]
      exact Abelianization.lift_apply_of _ _
    obtain ⟨θ, hθ⟩ := φ.exists_mul_of_mem_center (Z.subtype.comp χ) fun g => (χ g).2
    refine ⟨θ, fun x => ?_⟩
    have h : θ.comp f = QuotientGroup.mk' L' := by
      refine FreeGroup.ext_hom _ _ fun a => ?_
      rw [MonoidHom.comp_apply, hθ, MonoidHom.comp_apply, hχ]
      simp only [w, FreeGroup.lift_apply_of, Subgroup.coe_subtype, mul_inv_cancel_left,
        QuotientGroup.mk'_apply]
    exact DFunLike.congr_fun h x

/-- An element that `f` maps into a term of the lower central series of `G` lies in that term
of the series of the free group. -/
theorem comap_lowerCentralSeries_eq (f : FreeGroup α →* G)
    (hab : Function.Bijective (Abelianization.map f))
    (hlift : ∀ (E Q : Type u) [Group E] [Group Q] (p : E →* Q), Function.Surjective p →
      p.ker ≤ Subgroup.center E → ∀ ψ : G →* Q, ∃ ψ' : G →* E, ∀ g, p (ψ' g) = ψ g)
    (m : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries m).comap f =
      (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m := by
  obtain ⟨ψ, hψ⟩ := exists_leftInverse_modLowerCentral f hab hlift m
  apply le_antisymm
  · intro x hx
    have h : ψ (f x) ∈ ((⊤ : Subgroup G).lowerCentralSeries m).map ψ :=
      Subgroup.mem_map_of_mem _ hx
    rw [Subgroup.map_lowerCentralSeries, hψ] at h
    have h0 : ((⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m).map
        (QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m)) = ⊥ :=
      QuotientGroup.map_mk'_self _
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h0
    have h2 := Subgroup.lowerCentralSeries_mono m (le_top : (⊤ : Subgroup G).map ψ ≤ ⊤) h
    simp only [h0, Subgroup.mem_bot] at h2
    exact (QuotientGroup.eq_one_iff x).1 h2
  · rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono m le_top

/-- **Stallings' theorem, group-theoretic part**: `f` induces bijections of the quotients by
the terms of the lower central series. -/
theorem bijective_map_lowerCentralSeries (f : FreeGroup α →* G)
    (hab : Function.Bijective (Abelianization.map f))
    (hlift : ∀ (E Q : Type u) [Group E] [Group Q] (p : E →* Q), Function.Surjective p →
      p.ker ≤ Subgroup.center E → ∀ ψ : G →* Q, ∃ ψ' : G →* E, ∀ g, p (ψ' g) = ψ g)
    (m : ℕ) :
    Function.Bijective (QuotientGroup.map ((⊤ : Subgroup (FreeGroup α)).lowerCentralSeries m)
      ((⊤ : Subgroup G).lowerCentralSeries m) f
      (comap_lowerCentralSeries_eq f hab hlift m).ge) := by
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    refine (QuotientGroup.eq_one_iff x).2 ?_
    rw [← comap_lowerCentralSeries_eq f hab hlift m]
    exact (QuotientGroup.eq_one_iff (f x)).1 (MonoidHom.mem_ker.1 hy)
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hgen : f.range ⊔ _root_.commutator G = ⊤ := by
      rw [eq_top_iff]
      intro g' _
      obtain ⟨c, hc⟩ := hab.2 (Abelianization.of g')
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      have h : (f x)⁻¹ * g' ∈ _root_.commutator G := QuotientGroup.eq.1 hc
      rw [← mul_inv_cancel_left (f x) g']
      exact Subgroup.mul_mem_sup ⟨x, rfl⟩ h
    have hg : g ∈ f.range ⊔ (⊤ : Subgroup G).lowerCentralSeries m := by
      rw [Subgroup.sup_lowerCentralSeries_eq_top _ hgen]
      exact Subgroup.mem_top _
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hg
    obtain ⟨-, ⟨x, rfl⟩, z, hz, rfl⟩ := hg
    refine ⟨QuotientGroup.mk x, ?_⟩
    rw [QuotientGroup.map_mk]
    refine QuotientGroup.eq.2 ?_
    rw [inv_mul_cancel_left]
    exact hz

end FreeGroup
