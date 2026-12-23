/-
Lemmas only: the complex of the decorations computes tilde homology, and the top of tilde homology
is the top of hat homology.
-/
import Canon.Lemmas.Grid.TileSurface.LayerIso
import Canon.Lemmas.Grid.TileSurface.Nonvanishing

/-!
# Tilde homology at the top

The homology of the complex of the decorations on the states of one Alexander grading is tilde
homology (`Grid.Diagram.nonempty_avoidingHomology_markCells_equiv`).  On a diagram of a knot, in
a grading above which hat homology vanishes, tilde homology is hat homology
(`Grid.Diagram.nonempty_gridHomology_univ_equiv_singleton`).
-/

open Finsupp

namespace Grid

/-- An injective map commuting with the differentials keeps the homology of a pair of pieces. -/
theorem nonempty_cyclesModBoundaries_map_equiv {k V W : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (D : V →ₗ[k] V) (D' : W →ₗ[k] W) (f : V →ₗ[k] W)
    (hf : Function.Injective f) (h : ∀ v, D' (f v) = f (D v)) (A B : Submodule k V) :
    Nonempty (cyclesModBoundaries D A B ≃ₗ[k] cyclesModBoundaries D' (A.map f) (B.map f)) := by
  let g : ↥(LinearMap.ker D ⊓ A) →ₗ[k] ↥(LinearMap.ker D' ⊓ A.map f) :=
    LinearMap.codRestrict _ (f.comp (Submodule.subtype _)) fun z =>
      ⟨by simp [h, LinearMap.mem_ker.1 z.2.1], Submodule.mem_map_of_mem z.2.2⟩
  let F : cyclesModBoundaries D A B →ₗ[k] cyclesModBoundaries D' (A.map f) (B.map f) :=
    Submodule.mapQ _ _ g (by
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map]
      exact ⟨f w, Submodule.mem_map_of_mem hw, by
        rw [h, hwz]
        rfl⟩)
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.mem_map] at hq
    obtain ⟨w', hw', hwz⟩ := hq
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hw'
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    exact ⟨w, hw, hf ((h w).symm.trans hwz)⟩
  · intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨hyD, hyA⟩ := Submodule.mem_inf.1 hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hyA
    refine ⟨Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.2 (hf ?_), hz⟩, ?_⟩
    · rw [map_zero, ← h]
      exact LinearMap.mem_ker.1 hyD
    · rw [Submodule.mapQ_apply]
      exact congrArg _ (Subtype.ext rfl)

namespace Diagram

variable {n : ℕ} {G : Diagram n}

/-- **Tilde homology** is the homology of the complex of the decorations on the states of the
grading. -/
theorem nonempty_avoidingHomology_markCells_equiv {k : Type*} [CommRing k]
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.avoidingHomology k S G.markCells {x | G.alexander x = s} d ≃ₗ[k]
      G.gridHomology k S Finset.univ d s) := by
  classical
  set j : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) × (Fin n → ℕ) := fun x => (x, 0) with hj
  have hinj : Function.Injective j := fun a b h => congrArg Prod.fst h
  have hpiece : ∀ e, G.gradedPiece k Finset.univ e s =
      (supported k k (G.degreePart {x | G.alexander x = s} e)).map (lmapDomain k k j) := by
    intro e
    rw [lmapDomain_supported]
    unfold gradedPiece
    congr 1
    ext g
    constructor
    · rintro ⟨h0, h1⟩
      have hg : g = (g.1, 0) := Prod.ext rfl (funext fun i => h0 i (Finset.mem_univ i))
      rw [hg, G.generatorDegree_zero, Prod.mk.injEq] at h1
      exact ⟨g.1, ⟨h1.2, h1.1⟩, hg.symm⟩
    · rintro ⟨x, ⟨hxs, hxd⟩, rfl⟩
      exact ⟨fun i _ => rfl, by rw [G.generatorDegree_zero, hxs, hxd]⟩
  rw [G.gridHomology_eq k S Finset.univ hS]
  unfold blockedHomology
  rw [hpiece, hpiece]
  exact nonempty_cyclesModBoundaries_map_equiv _ _ _ (mapDomain_injective hinj)
    (fun v => G.blockedBoundary_univ_mapDomain S v) _ _

/-- On a knot diagram, in a grading above which hat homology vanishes, tilde homology is hat
homology. -/
theorem nonempty_gridHomology_univ_equiv_singleton {k : Type*} [CommRing k]
    (hG : ∀ i j, G.comp i = G.comp j) {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (i : Fin n) (d s : ℤ)
    (hvan : ∀ j : ℕ, 0 < j →
      Subsingleton (G.gridHomology k S {i} (d + j) fun _ => ((s + j : ℤ) : ℚ))) :
    Nonempty (G.gridHomology k S Finset.univ d (fun _ => (s : ℚ)) ≃ₗ[k]
      G.gridHomology k S {i} d fun _ => (s : ℚ)) := by
  classical
  have := G.subsingleton_component_of_forall_comp_eq hG
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k hS (fun _ => i)
    (fun c => Subsingleton.elim _ _) d fun _ => (s : ℚ)
  have himg : Finset.univ.image (fun _ : G.Component => i) = {i} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨G.comp i, h.symm⟩⟩
  rw [himg] at e
  let T₀ : {T : Finset (Fin n) // T ⊆ ({i} : Finset (Fin n))ᶜ} := ⟨∅, Finset.empty_subset _⟩
  have hsum : ∀ T : Finset (Fin n),
      (fun _ => (s : ℚ)) + ∑ j ∈ T, Pi.single (G.comp j) (1 : ℚ) =
        fun _ => ((s + (T.card : ℤ) : ℤ) : ℚ) := by
    intro T
    ext c
    have h1 : ∀ j, (Pi.single (G.comp j) (1 : ℚ) : G.Component → ℚ) c = 1 := fun j => by
      rw [Subsingleton.elim c (G.comp j), Pi.single_eq_same]
    simp [Pi.add_apply, Finset.sum_apply, h1]
  have hsub : ∀ T : {T : Finset (Fin n) // T ⊆ ({i} : Finset (Fin n))ᶜ}, T ≠ T₀ →
      Subsingleton (G.gridHomology k S {i} (d + T.1.card)
        ((fun _ => (s : ℚ)) + ∑ j ∈ T.1, Pi.single (G.comp j) 1)) := fun T hT => by
    rw [hsum]
    exact hvan T.1.card (Finset.card_pos.2
      (Finset.nonempty_iff_ne_empty.2 fun h => hT (Subtype.ext h)))
  let p := e.trans (LinearEquiv.ofBijective (LinearMap.proj T₀) ⟨fun a b h => funext fun T => by
      by_cases hT : T = T₀
      · subst hT
        exact h
      · exact (hsub T hT).elim _ _,
    fun a => ⟨Pi.single T₀ a, by simp⟩⟩)
  have h0 : (G.gridHomology k S {i} (d + T₀.1.card)
      ((fun _ => (s : ℚ)) + ∑ j ∈ T₀.1, Pi.single (G.comp j) 1)) =
      G.gridHomology k S {i} d fun _ => (s : ℚ) := by simp [T₀]
  exact h0 ▸ ⟨p⟩

end Diagram

end Grid
