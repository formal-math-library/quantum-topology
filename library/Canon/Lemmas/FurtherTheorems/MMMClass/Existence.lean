/-
Existence and uniqueness of the Mumford–Morita–Miller classes of closed surfaces.
-/
import Canon.Lemmas.FurtherTheorems.MMMClass.Choices
import Canon.Lemmas.StableMappingClass.Capping.ClosedFibre
import Canon.Lemmas.StableMappingClass.Forget.Surjective
import Canon.Lemmas.StableMappingClass.Kappa.CochainPower

/-!
# Existence and uniqueness of the Mumford–Morita–Miller classes

The kernel of forgetting the marked point is the group of a closed surface, and the vertical Euler
class takes the value `2 - 2g` on its fundamental cycle.  So over an integral domain of
characteristic zero each power of the Euler class has exactly one integral for a fundamental class
of the fibre with this value; it does not depend on the marked point, as two points are related by a
diffeomorphism.

## Main results

* `FurtherTheorems.MMMClass.IsEulerClass.exists_fibre`: the value on the fibre.
* `FurtherTheorems.MMMClass.existsUnique_isMMMClass`: there is exactly one class in each degree.
-/

open Set Function groupCohomology CategoryTheory StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.MMMClass

variable {k : Type} [CommRing k] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {x : S} {g : ℕ}

/-- **The fibre of the universal bundle**: the kernel of forgetting the point is the group of the
surface, and the Euler class takes the value `2 - 2g` on its fundamental cycle. -/
theorem IsEulerClass.exists_fibre (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2}
    (he : IsEulerClass k o x e) :
    ∃ ρ : Surface.surfaceGroup g ≃* (forgetMarked o ({x} : Set S)).ker,
      IsFibreValue (forgetMarked o {x}) e
        (surfaceChain k _ ((forgetMarked o {x}).ker.subtype.comp ρ.toMonoidHom))
        (2 - 2 * (g : k)) := by
  obtain ⟨S₁, _, _, _, o₁, f, cap, t, hf, hxf, hcap, ht, he⟩ := he
  exact he.exists_closedFibre hS hg hf hxf hcap ht

/-- From genus two on the Euler characteristic is not zero in characteristic zero. -/
theorem two_sub_ne_zero [IsDomain k] [CharZero k] (hg : 2 ≤ g) : (2 - 2 * (g : k)) ≠ 0 := by
  rw [sub_ne_zero]
  have h : (2 : ℕ) ≠ 2 * g := by omega
  exact_mod_cast h

/-- At each point every class has exactly one integral. -/
theorem IsEulerClass.existsUnique_integral [IsDomain k] [CharZero k]
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2}
    (he : IsEulerClass k o x e) {n : ℕ}
    (a : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) (n + 2)) :
    ∃! κ, ∃ T, IsFibreValue (forgetMarked o {x}) e (T 0 ![]) (2 - 2 * (g : k)) ∧
      IsFibreIntegral (forgetMarked o {x}) T a κ := by
  have := hS.t2Space
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨ρ, hρ⟩ := he.exists_fibre hS hg
  exact existsUnique_isFibreIntegral_of_surface (forgetMarked_singleton_surjective o x) (by omega) ρ
    (two_sub_ne_zero hg) hρ a

variable (k) in
/-- **There is exactly one Mumford–Morita–Miller class** in each degree on a closed surface of genus
at least two. -/
theorem existsUnique_isMMMClass [IsDomain k] [CharZero k] (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) S) (i : ℕ) : ∃! κ, IsMMMClass k o i κ := by
  have := hS.t2Space
  have := hS.connectedSpace
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨x⟩ : Nonempty S := inferInstance
    obtain ⟨e, he, -⟩ := existsUnique_isEulerClass k hS (by omega) o x
    obtain ⟨κ, ⟨T, hv, hT⟩, -⟩ := he.existsUnique_integral hS hg (cupPow e i)
    exact ⟨κ, g, x, e, T, hg, hS, he, hv, hT⟩
  · rintro κ κ' ⟨g₁, x, e, T, -, h₁, he, hv, hT⟩ ⟨g₂, x', e', T', -, h₂, he', hv', hT'⟩
    obtain rfl := h₁.genus_unique hS
    obtain rfl := h₂.genus_unique hS
    obtain ⟨H, hH, hx⟩ := exists_diffeomorph_image_singleton o x x'
    have : LocallyPathConnectedSpace S :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨ρ, -⟩ := he'.exists_fibre hS hg
    obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup k (by omega : 1 ≤ g₂) ρ
    let ψ := (Published2.MappingClass.congr H hH hx).toMonoidHom
    let φ := (Published2.MappingClass.congr H hH (image_empty H)).toMonoidHom
    have hψ : (forgetMarked o ({x'} : Set S)).comp ψ = φ.comp (forgetMarked o ({x} : Set S)) :=
      MonoidHom.ext fun y => by
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
        rfl
    have hee : groupCohomology.map ψ (𝟙 (Rep.trivial k (Surface.Mod o ({x} : Set S)) k)) 2 e' = e :=
      (existsUnique_isEulerClass k hS (by omega) o x).unique (he'.map_congr H hH hx) he
    have hpow : groupCohomology.map ψ (𝟙 (Rep.trivial k (Surface.Mod o ({x} : Set S)) k))
        (2 * i + 2) (cupPow e' i) = cupPow e i :=
      (map_cupPow ψ e' i).trans (congrArg (fun a => cupPow a i) hee)
    have h := hT'.2.2.map_eq (forgetMarked_singleton_surjective o x') e₂
      (fun i hi => isZero_groupHomology_surfaceGroup k (by omega : 1 ≤ g₂) ρ _ hi) hψ
      (two_sub_ne_zero hg) hv' (T' := T) (c := 1) (b' := κ) (by rw [hee, one_mul]; exact hv)
      (by rw [hpow]; exact hT.2.2)
    rw [one_smul] at h
    exact h.trans (map_congr_self H hH (image_empty H) κ')

end FurtherTheorems.MMMClass
