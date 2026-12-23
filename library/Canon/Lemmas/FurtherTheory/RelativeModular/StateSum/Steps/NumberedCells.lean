/-
The complexes of one H-triangulation with different positive numberings.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.IsotopyStep
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowCells

/-!
# Change of the positive numbering

The complex of an H-triangulation has the faces of the triangulation, and the scalar sum of a
rank free system does not depend on the positive numbering.

## Main results

* `SpineCalculus.faceOf_toTetComplex`: the face of a side of the complex.
* `SpineCalculus.rankedSum_eq_of_numberings`: independence of the numbering.
-/

open TuraevViro RelativeModular
open Equiv (Perm)
open scoped Manifold

universe w₁ w v

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L : Set M} {H : HTriangulation M L}
  {π π' : H.tri.Tet → Perm (Fin 4)}

/-- The face of a side of the complex is the face of the side with the numbered opposite
vertex. -/
theorem faceOf_toTetComplex (hπ : H.tri.IsPositiveNumbering o π) (t : H.tri.Tet) (a : Fin 4) :
    (toTetComplex H hπ).faceOf t a = faceAt H.tri (t, π t a) :=
  rfl

/-- The scalar sum of a rank free system is the same for two positive numberings. -/
theorem rankedSum_eq_of_numberings {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w}
    [Field k] {Λ : Type v} [DecidableEq Λ] {S : SymbolSystem G X k Λ} (hS : S.IsRankFree)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H.tri.IsPositiveNumbering o π')
    {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) (rk : (toTetComplex H hπ).Vertex ↪ ℕ)
    (rk' : (toTetComplex H hπ').Vertex ↪ ℕ) :
    (toTetComplex H hπ).rankedSum rk S (toColouring H Φ hπ) =
      (toTetComplex H hπ').rankedSum rk' S (toColouring H Φ hπ') := by
  have hs : ∀ t, Perm.sign (π' t) = Perm.sign ((1 : H.tri.Tet → Perm (Fin 4)) t) *
      Perm.sign (π t) := fun t => by
    have h := sign_symm_mul_of_isPositiveNumbering H.quasiRegular hπ hπ' t
    have key : ∀ x y : ℤˣ, x * y = 1 → y = x := by decide
    rw [map_mul, Perm.sign_symm] at h
    simp [key _ _ h]
  have hmap : ∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H.tri.ideal (Equiv.refl H.tri.Tet t))),
      (∀ a, (p' : Fin 4 → ℝ) ((1 : H.tri.Tet → Perm (Fin 4)) t a) = (p : Fin 4 → ℝ) a) →
        (Equiv.refl M) (H.tri.tetrahedronMap t p) =
          H.tri.tetrahedronMap (Equiv.refl H.tri.Tet t) p' := fun t p p' h => by
    obtain rfl : p' = p := Subtype.ext (funext h)
    rfl
  let R := renamingOfCarried (Equiv.refl M) (Equiv.refl H.tri.Tet) 1 hmap hπ hπ' hs
    fun t s s' h => by
      obtain rfl : s' = s := Subtype.ext (h.trans Finset.image_id)
      rfl
  let rk₀ : (toTetComplex H hπ).Vertex ↪ ℕ := R.vertex.toEmbedding.trans rk'
  rw [hS _ _ (toColouring_isAdmissible H Φ hπ hΦ) rk rk₀]
  refine (R.rankedSum_eq S (rk := rk₀) (fun v => rfl) _ _ fun x v hv => ?_).symm
  obtain ⟨t, a, b, hab, rfl⟩ := (toTetComplex H hπ).exists_edge_eq x
  rw [(toTetComplex H hπ).ends_edge t a b hab, Sym2.mem_iff] at hv
  have key : ∀ a b, a ≠ b →
      (toColouring H Φ hπ').value
          (R.edge ((toTetComplex H hπ).edge t a b)) (R.vertex ((toTetComplex H hπ).vertex t a)) =
        (toColouring H Φ hπ).value
          ((toTetComplex H hπ).edge t a b) ((toTetComplex H hπ).vertex t a) := fun a b hab => by
    rw [← R.edge_eq t a b hab, ← R.vertex_eq]
    change (toColouring H Φ hπ').value (edgeOf _ _ _ _) (cornerVertex _ _ _) =
      (toColouring H Φ hπ).value (edgeOf _ _ _ _) (cornerVertex _ _ _)
    rw [toColouring_value _ _ _ _ ((π' (R.tet t)).injective.ne ((R.relist t).injective.ne hab)),
      toColouring_value _ _ _ _ ((π t).injective.ne hab)]
    simp [R, renamingOfCarried, Equiv.Perm.mul_def]
  rcases hv with rfl | rfl
  · exact key a b hab
  · rw [← (toTetComplex H hπ).edge_symm t a b]
    exact key b a hab.symm

end SpineCalculus
