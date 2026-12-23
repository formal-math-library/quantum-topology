/-
Renamings that move a vertex to a part of a manifold separated from it.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Invariants

/-!
# Separated renamings

When every simplex of a decorated manifold lies inside or outside a set of vertices, a renaming
that moves some vertex out of that set does not give the identity morphism.

## Main results

* `FurtherTheory.DefectBord.not_collarEquiv_renumber_of_separated`
* `FurtherTheory.DefectBord.renameHom_ne_id`
-/

open Finset CategoryTheory

noncomputable section

universe u

namespace FurtherTheory.DefectBord

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {X : DefectObj D} {f : ℕ → ℕ} {C : Set ℕ} {v : ℕ}

/-- The cylinder read through a renaming that moves `v` out of a union of components is not
related to the cylinder. -/
theorem not_collarEquiv_renumber_of_separated (hf : Set.InjOn f X.complex.vertices)
    (hc : X.complex = X.complex.map f)
    (hC : ∀ s ∈ X.complex.faces, (∀ p ∈ s, p ∈ C) ∨ ∀ p ∈ s, p ∉ C)
    (hv : v ∈ X.complex.vertices) (hvC : v ∈ C) (hfC : f v ∉ C) :
    ¬ (renumber X X f).CollarEquiv (cylinder X) := by
  intro h
  have hX := hasEnds_cylinder X
  have hcol : (cylinder X).collared.IsoRelEnds (cylinder X) :=
    (IsoRelEnds.comp (hX.comp hX) hX hX hX (isoRelEnds_cylinder_comp_cylinder X) (.refl hX)).trans
      (isoRelEnds_cylinder_comp_cylinder X)
  obtain ⟨e, hei, heo⟩ := (IsoRelEnds.twistOut hcol hf hc).symm.trans
    (((isoRelEnds_collared_twistOut hX hf hc).symm.trans
      (renumber_eq_twistOut X X f ▸ h)).trans hcol)
  let A : Set ℕ := {p | p / 3 ∈ C}
  have hA : ∀ t ∈ (cylinder X).complex.faces, (∀ p ∈ t, p ∈ A) ∨ ∀ p ∈ t, p ∉ A := fun t ht => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ht)
    exact (hC _ (by rw [mem_faces, (label_prism (M := X.complex) hx).2]; rfl)).imp
      (fun h p hp => h _ (mem_image_of_mem (· / 3) hp))
      fun h p hp => h _ (mem_image_of_mem (· / 3) hp)
  have hedge : ∀ a b, a / 3 = v → b / 3 = v → a % 3 + 1 = b % 3 →
      ({a, b} : Finset ℕ) ∈ ((cylinder X).twistOut X f).complex.faces := by
    intro a b ha hb hab
    have himg : (({a, b} : Finset ℕ).image (· / 3)) = {v} := by simp [image_insert, ha, hb]
    change (prismLabel X.complex {a, b}).isSome
    rw [prismLabel, if_pos ⟨fun p hp q hq => by
        simp only [mem_insert, mem_singleton] at hp hq; omega, fun p hp q hq _ => by
        simp only [mem_insert, mem_singleton] at hp hq; omega⟩, himg]
    exact hv
  have hend := (e.mem_iff_of_edge hA (u := 3 * v) (v := 3 * v + 1) (by omega)
      (hedge _ _ (by omega) (by omega) (by omega))).trans
    (e.mem_iff_of_edge hA (u := 3 * v + 1) (v := 3 * v + 2) (by omega)
      (hedge _ _ (by omega) (by omega) (by omega)))
  have hfv : f v ∈ X.complex.vertices := by
    rw [hc, vertices_map hf]
    exact ⟨v, hv, rfl⟩
  have hmark : ∀ (g : ℕ → ℕ) (a : ℕ), markPoint g {a} (Pi.single a 1) = Pi.single (g a) 1 :=
    fun g a => funext fun q => by
      by_cases hq : g a = q
      · subst hq; simp [markPoint, filter_singleton]
      · simp [markPoint, filter_singleton, hq, Ne.symm hq]
  obtain ⟨x, hx, hex⟩ := hei {v} hv (Pi.single v 1)
    (fun q => by by_cases hq : q = v <;> simp [hq]) (by simp)
  obtain ⟨y, hy, hey⟩ := heo {f v} hfv (Pi.single (f v) 1)
    (fun q => by by_cases hq : q = f v <;> simp [hq]) (by simp)
  rw [hmark] at hx hex hy hey
  have hxe : x = ⟨_, single_mem_points (P := (cylinder X).complex)
      (mem_vertices_prism.2 (show 3 * v / 3 ∈ X.complex.vertices by
        rwa [show 3 * v / 3 = v by omega]))⟩ := Subtype.ext hx
  have hye : y = ⟨_, single_mem_points (P := (cylinder X).complex)
      (mem_vertices_prism.2 (show (3 * v + 2) / 3 ∈ X.complex.vertices by
        rwa [show (3 * v + 2) / 3 = v by omega]))⟩ := Subtype.ext (by
    rw [hy]; simp [twistOut, cylinder, hf.leftInvOn_invFunOn hv])
  subst hxe hye
  have hsupp : ∀ q, q ∈ (prism X.complex).vertices →
      (prism X.complex).support (Pi.single q 1) = {q} := fun q hq => by
    ext p
    by_cases hp : p = q
    · subst hp
      simp [StratifiedComplex.support, mem_vertexFinset, hq]
    · simp [StratifiedComplex.support, hp]
  simp only [twistOut, cylinder, inMap_mk, outMap_mk, complex_mk] at hex hey hend
  rw [hex, hey, hsupp _ (mem_vertices_prism.2 (by rwa [show 3 * v / 3 = v by omega])),
    hsupp _ (mem_vertices_prism.2 (by rwa [show (3 * f v + 2) / 3 = f v by omega]))] at hend
  have hout := hend.1 (fun p hp => by
    rw [mem_singleton.1 hp]
    show 3 * v / 3 ∈ C
    rwa [show 3 * v / 3 = v by omega]) _ (mem_singleton_self _)
  exact hfC ((show (3 * f v + 2) / 3 = f v by omega) ▸ hout)

/-- A renaming that moves a vertex out of a union of components is not the identity morphism. -/
theorem renameHom_ne_id (hf : Set.InjOn f X.complex.vertices)
    (hc : X.complex = X.complex.map f)
    (hC : ∀ s ∈ X.complex.faces, (∀ p ∈ s, p ∈ C) ∨ ∀ p ∈ s, p ∉ C)
    (hv : v ∈ X.complex.vertices) (hvC : v ∈ C) (hfC : f v ∉ C) :
    DefectObj.renameHom f hf hc ≠ 𝟙 X := fun h => by
  rw [← DefectBordism.toHom_cylinder] at h
  exact not_collarEquiv_renumber_of_separated hf hc hC hv hvC hfC (Quotient.exact h)

end FurtherTheory.DefectBord

end
