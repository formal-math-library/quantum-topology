import Canon.Lemmas.LinkPoly.FoamEvaluation.FiniteCheck
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Mathlib.Data.Fin.VecNotation

/-!
# Spheres of four triangles with given corners

* `GlFoam.exists_tetrahedron_at`: for any four different points there is a closed decorated foam
  with four triangles, the faces of the tetrahedron on these points.
-/

namespace GlFoam

open Triangulation FiniteCheck

/-- Four different points are the corners of a closed decorated foam of four triangles. -/
theorem exists_tetrahedron_at {β : Type} [DecidableEq β] (φ : Fin 4 → β)
    (hφ : Function.Injective φ) :
    ∃ F : DecoratedFoam β, ∃ h : F.numTriangles = 4, F.toFoam.IsClosed ∧
      (∀ s, ¬ IsBinding F.vertex s) ∧ ∀ t k,
      F.vertex t k = φ ((![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] :
        Fin 4 → Fin 3 → Fin 4) (t.cast h) k) := by
  let v : Fin 4 → Fin 3 → Fin 4 := ![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]]
  let v' : Fin 4 → Fin 3 → β := fun t k => φ (v t k)
  have he : ∀ s s', edge v' s = edge v' s' ↔ edge v s = edge v s' := fun s s' => by
    show Sym2.map φ (edge v s) = Sym2.map φ (edge v s') ↔ _
    exact (Sym2.map.injective hφ).eq_iff
  have hs : ∀ s, (sidesAlong v' s).card = (sidesAlong v s).card := fun s =>
    congrArg Finset.card (Finset.filter_congr fun x _ => he x s)
  have two : ∀ s, (sidesAlong v s).card = 2 := by decide +kernel
  have opp : ∀ s s', s ≠ s' → edge v s' = edge v s → tail v s' = head v s := by decide +kernel
  have inj : ∀ t, Function.Injective (v t) := by decide +kernel
  have img : Function.Injective fun t => Finset.univ.image (v t) := by decide +kernel
  have two' : ∀ s, (sidesAlong v' s).card = 2 := fun s => (hs s).trans (two s)
  have nb : ∀ s, ¬ IsBinding v' s := fun s h => by
    have := two' s
    rw [IsBinding] at h
    omega
  have tr : IsTransport v id v' id id φ :=
    ⟨fun _ _ e => e, hφ, fun _ _ => rfl, fun _ => rfl⟩
  have hp : ∀ w ∈ points v', ∃ x, φ x = w := by
    intro w hw
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨_, rfl⟩
  have lk : ∀ x, IsInteriorLink (linkGraph v x) := fun x => by
    have key : ∀ x, ∃ a, reach (linkGraph v x).Adj 4 a = Finset.univ ∧
        (∀ w, (Finset.univ.filter fun y => (linkGraph v x).Adj w y).card = 2) ∧
        (∀ a b, (linkGraph v x).Adj a b → b ∈ reach (without (linkGraph v x) a b).Adj 4 a) ∧
        (branchFinset (linkGraph v x)).card = 0 := by decide +kernel
    obtain ⟨a, h1, h2, h3, h4⟩ := key x
    exact isInteriorLink_of_check _ 4 a h1 (fun w => Or.inl (h2 w)) h3 (Or.inl h4)
      fun u hu => absurd hu (by rw [Finset.card_eq_zero.1 h4]; exact Finset.notMem_empty u)
  have cp : ∀ x, IsCompatibleAt v id x := fun x =>
    isCompatibleAt_of_certificate v id
      (fun d => (fun n : ℕ => ((Fin.ofNat 4 (n / 6), Fin.ofNat 3 (n / 2 % 3)),
        decide (n % 2 = 1))) (([12, 7, 6, 23, 22, 13, 16, 19, 18, 5, 4, 17, 20, 9, 8, 3, 2, 21, 14,
          1, 0, 11, 10, 15] : List ℕ).getD
            (6 * d.1.1.val + 2 * d.1.2.val + (if d.2 then 1 else 0)) 0))
      (fun d => ([0, 1, 2, 3, 4, 5, 2, 1, 8, 5, 4, 11, 0, 5, 8, 3, 2, 11, 8, 1, 0, 11, 4, 3] :
        List ℕ).getD (6 * d.1.1.val + 2 * d.1.2.val + (if d.2 then 1 else 0)) 0) 4
      (by decide +kernel) (by decide +kernel) (by decide +kernel) x
      (by revert x; decide +kernel)
  refine ⟨{ numTriangles := 4, vertex := v', prev := id
            vertex_injective := fun t => hφ.comp (inj t)
            triangle_injective := fun t t' e => img (Finset.image_injective hφ (by
              simpa [v', Finset.image_image, Function.comp_def] using e))
            sides_le := fun s => by have := two' s; omega
            regular_opposite := fun s s' hne e _ => congrArg φ (opp s s' hne ((he s' s).1 e))
            prev_of_not_binding := fun _ _ => rfl
            prev_of_binding := fun s h => absurd h (nb s)
            exists_thick := fun s h => absurd h (nb s)
            thickness := fun _ => 1
            thickness_pos := fun _ => Nat.one_pos
            flow := fun s h => absurd h.1 (nb s)
            link := fun w hw => ?_
            compatible := fun w hw => ?_
            decoration := fun _ => 1 }, rfl, fun s h => ?_, nb, fun _ _ => rfl⟩
  · obtain ⟨x, rfl⟩ := hp w hw
    exact tr.link_map (fun t _ => ⟨t, rfl⟩) (Or.inl (lk x))
  · obtain ⟨x, rfl⟩ := hp w hw
    exact tr.compatible_map (fun t _ => ⟨t, rfl⟩) (cp x)
  · exact absurd ((two' s).symm.trans h) (by decide)

end GlFoam
