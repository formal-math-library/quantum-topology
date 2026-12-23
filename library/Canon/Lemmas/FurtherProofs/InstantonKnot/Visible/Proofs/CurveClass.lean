/-
Weights of instanton homology depend on the class of the curve only.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CurveChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights

/-!
# Weights and the class of the curve

The closed curves of one class modulo two have the same instanton homology.  So the bound on a
surface is taken for all of them or for none.

## Main results

* `FurtherProofs.InstantonKnot.Laws.exists_int_of_isWeight`
* `FurtherProofs.InstantonKnot.Laws.exists_isWeight_of_hasSign`
-/

noncomputable section

open Set Module InstantonFloer.Admissible
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open AdmissibleFloer

variable (L : Laws) {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {w w' : Set N} {θ θ' : N → ℂ} {g : ℕ}
include L

/-- **The bound on a surface**, and where it is taken. -/
theorem Laws.exists_int_of_isWeight (h : IsOddSurface w θ g) {K : (N → ℂ) → ℂ}
    (hK : IsWeight N o w K) : ∃ n : ℤ, K θ = n ∧ n ≤ 2 * g - 2 ∧ (n = 2 * g - 2 →
      ∃ (a : FloerData o w) (d : OrientationData a),
        topEigenspace (d.muOfMap θ) d.muPoint g ≠ ⊥) := by
  obtain ⟨-, _, _, a, d, x, hx0, hx2, hx⟩ := hK
  have h3 := hx _ h.toIsCircleMap
  obtain ⟨k, hk, hz⟩ := L.exists_eq_two_mul (A := h.marked o) h d
    ((Submodule.ne_bot_iff _).2 ⟨x, ⟨h3, hx2⟩, hx0⟩)
  have hk' := (abs_lt.1 hk).2
  refine ⟨2 * k, by rw [hz]; push_cast; rfl, by omega, fun hk => ⟨a, d,
    (Submodule.ne_bot_iff _).2 ⟨x, ⟨?_, hx2⟩, hx0⟩⟩⟩
  have h4 : (2 * k : ℂ) = 2 * ((g : ℤ) : ℂ) - 2 := by exact_mod_cast hk
  rw [hz, h4] at h3
  exact h3

/-- Diffeomorphic marked manifolds have the same top summand. -/
private theorem exists_topEigenspace_iff {A B : Marked} (h : A.IsDiffeo B) :
    (∃ (a : FloerData A.orientation A.curve) (d : OrientationData a),
        topEigenspace (d.muOfMap A.surface) d.muPoint A.genus ≠ ⊥) ↔
      ∃ (b : FloerData B.orientation B.curve) (d : OrientationData b),
        topEigenspace (d.muOfMap B.surface) d.muPoint B.genus ≠ ⊥ := by
  obtain ⟨hg, f, hf, hs, -, hb⟩ := h
  have key {a : FloerData A.orientation A.curve} (d : OrientationData a)
      {b : FloerData B.orientation B.curve} (d' : OrientationData b) :
      topEigenspace (d.muOfMap A.surface) d.muPoint A.genus ≠ ⊥ ↔
        topEigenspace (d'.muOfMap B.surface) d'.muPoint B.genus ≠ ⊥ := by
    obtain ⟨e, he, hp, -⟩ := L.exists_equiv_of_diffeomorph f hf hb d d'
    have h1 : d.muOfMap (B.surface ∘ f) = d.muOfMap A.surface :=
      (L.isAdditive_mu d).eq_of_sameClassOn A.isCircleMap_surface
        ⟨B.contMDiff_surface.comp f.contMDiff, fun y => B.norm_surface (f y)⟩ hs
    obtain ⟨e'⟩ := nonempty_topEigenspace_equiv e (R := d.muOfMap A.surface)
        (R' := d'.muOfMap B.surface)
      (fun x => by rw [← h1, he _ B.isCircleMap_surface]) hp A.genus
    rw [← hg, ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
    exact e'.toEquiv.nontrivial_congr
  refine ⟨fun ⟨a, d, h⟩ => ?_, fun ⟨b, d, h⟩ => ?_⟩
  · obtain ⟨b, ⟨d'⟩⟩ := L.exists_data B
    exact ⟨b, d', (key d d').1 h⟩
  · obtain ⟨a, ⟨d'⟩⟩ := L.exists_data A
    exact ⟨a, d', (key d' d).2 h⟩

/-- **The bound is taken for all curves of one class** modulo two. -/
theorem Laws.exists_isWeight_of_hasSign (h : IsOddSurface w θ g) (h' : IsOddSurface w' θ' g)
    (hs : SameClassOn univ θ θ') (hw : ∀ ρ ε, HasSign ρ w' ε → HasSign ρ w ε) {a : FloerData o w}
    (d : OrientationData a) (hd : topEigenspace (d.muOfMap θ) d.muPoint g ≠ ⊥) :
    ∃ K, IsWeight N o w' K ∧ K θ' = 2 * g - 2 := by
  have h1 := Marked.apply_eq_of_hasSign (fun h => propext (exists_topEigenspace_iff L h))
    (A := h.marked o) (B := h'.marked o) rfl (.refl _ _ _) (fun y => o.preservesAt_id y) hs hs
    fun ρ ε hρ => (image_id w).symm ▸ hw ρ ε hρ
  obtain ⟨b, d', hd'⟩ := h1.mp ⟨a, d, hd⟩
  exact L.exists_isWeight h' d' h'.toIsCircleMap hd'

end FurtherProofs.InstantonKnot

end
