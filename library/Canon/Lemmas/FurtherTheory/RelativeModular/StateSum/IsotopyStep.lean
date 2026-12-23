/-
The scalar state sum across an isotopy of H-triangulations.
-/
import Canon.Lemmas.SpineCalculus.HMoves.Positivity
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.CarriedTriangulation
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Renaming
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Tracks

/-!
# Isotopic H-triangulations

An isotopy gives, for any positive numberings on both sides, a renaming of the complexes: the
relistings are even because an isotopy keeps the orientation. A cocycle admissible on the target
pulls back to one of the same class admissible on the source with the same degrees, so the scalar
sums agree.

## Main results

* `SpineCalculus.renamingOfCarried`: the renaming of the complexes.
* `SpineCalculus.exists_rankedSum_eq_of_isIsotopic`: the scalar sum across an isotopy.
-/

open TuraevViro RelativeModular
open Equiv (Perm)
open scoped Manifold

universe w₁ w v

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'}

section Renaming

variable (f : M ≃ M) (e : H.tri.Tet ≃ H'.tri.Tet) (ρ : H.tri.Tet → Perm (Fin 4))
  (hmap : ∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (e t))),
    (∀ a, (p' : Fin 4 → ℝ) (ρ t a) = (p : Fin 4 → ℝ) a) →
      f (H.tri.tetrahedronMap t p) = H'.tri.tetrahedronMap (e t) p')

include hmap in
/-- A carried corner is a corner. -/
theorem cornerPoint_of_carried (t : H.tri.Tet) (a : Fin 4) :
    f (cornerPoint H.quasiRegular t a) = cornerPoint H'.quasiRegular (e t) (ρ t a) :=
  hmap t _ _ fun b => by
    change (Pi.single (ρ t a) 1 : Fin 4 → ℝ) (ρ t b) = (Pi.single a 1 : Fin 4 → ℝ) b
    simp [Pi.single_apply]

include hmap in
/-- The points at the corners are carried onto the points at the corners. -/
theorem cornerSet_of_carried (x : M) : x ∈ cornerSet H ↔ f x ∈ cornerSet H' := by
  constructor
  · rintro ⟨⟨t, a⟩, rfl⟩
    exact ⟨(e t, ρ t a), (cornerPoint_of_carried f e ρ hmap t a).symm⟩
  · rintro ⟨⟨t', a'⟩, h⟩
    obtain ⟨t, rfl⟩ := e.surjective t'
    obtain ⟨a, rfl⟩ := (ρ t).surjective a'
    exact ⟨(t, a), f.injective ((cornerPoint_of_carried f e ρ hmap t a).trans h)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
  (hπ' : H'.tri.IsPositiveNumbering o π')
  (hsign : ∀ t, Perm.sign (π' (e t)) = Perm.sign (ρ t) * Perm.sign (π t))
  (hlink : ∀ (t : H.tri.Tet) (s s' : TetEdge), s'.1 = s.1.image (ρ t) →
    (H'.tri.edge (e t) s' ∈ H'.linkEdges ↔ H.tri.edge t s ∈ H.linkEdges))

/-- A map that carries the tetrahedra of one H-triangulation onto those of another, with the
parities of the positive numberings and the links, renames the complexes. -/
noncomputable def renamingOfCarried :
    TetComplex.Renaming (toTetComplex H hπ) (toTetComplex H' hπ') where
  tet := e
  relist t := (π' (e t)).symm * ρ t * π t
  sign_relist t := by
    rw [map_mul, map_mul, Equiv.Perm.sign_symm, hsign, mul_assoc, Int.units_mul_self]
  face := carriedFace H.quasiRegular H'.quasiRegular e ρ hmap
  edge := carriedEdge H.quasiRegular H'.quasiRegular e ρ hmap
  vertex := f.subtypeEquiv (cornerSet_of_carried f e ρ hmap)
  vertex_eq t a := Subtype.ext <| by
    simp [cornerVertex, Equiv.Perm.mul_def, cornerPoint_of_carried f e ρ hmap]
  edge_eq t a b hab := by
    simp [Equiv.Perm.mul_def, carriedEdge_edgeOf H.quasiRegular H'.quasiRegular e ρ hmap t
      ((π t).injective.ne hab)]
  faceOf_eq t a := by
    change (H'.tri.side.symm (e t, π' (e t) _)).1 =
      carriedFace _ _ e ρ hmap (H.tri.side.symm (t, π t a)).1
    rw [carriedFace_side]
    simp [Equiv.Perm.mul_def]
  mem_link := Quot.ind fun p => hlink p.1 p.2 _ rfl

end Renaming

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w}
  [Field k] {Λ : Type v} [DecidableEq Λ]

/-- **The state sum across an isotopy.** For any positive numberings on both sides a class has
admissible colourings with equal scalar sums. -/
theorem exists_rankedSum_eq_of_isIsotopic (S : SymbolSystem G X k Λ) (hX : IsSmallSymmetric X)
    (φ : FirstCohomologyClass M G) (h : IsIsotopic H H') {π : H.tri.Tet → Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) {π' : H'.tri.Tet → Perm (Fin 4)}
    (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ (Φ : H.Colouring G) (Φ' : H'.Colouring G) (rk : (toTetComplex H hπ).Vertex ↪ ℕ)
      (rk' : (toTetComplex H' hπ').Vertex ↪ ℕ), Φ.IsAdmissible X ∧ Φ'.IsAdmissible X ∧
      Φ.Represents φ ∧ Φ'.Represents φ ∧
      (toTetComplex H hπ).rankedSum rk S (toColouring H Φ hπ) =
        (toTetComplex H' hπ').rankedSum rk' S (toColouring H' Φ' hπ') := by
  obtain ⟨g, e, ρ, hg, hg0, hmap, hlink⟩ := h
  let f : C(M, M) := g 1
  have hf : (ContinuousMap.id M).Homotopic f :=
    ⟨⟨⟨_, hg⟩, fun x => (DFunLike.congr_fun hg0 x :), fun x => rfl⟩⟩
  obtain ⟨ψ, hψ, hA⟩ := exists_toClass_eq_forall_isAdmissible hX (fun _ : Unit => H') φ
  have hval : ∀ t a b, (cocycleColouring H (ψ.comap f)).value t a b =
      (cocycleColouring H' ψ).value (e t) (ρ t a) (ρ t b) := fun t a b => by
    have := cocycleColouring_comap_value (H := H') (H' := H) f ψ (t' := t) (t := e t)
      (ρ := (ρ t).symm) (a := ρ t a) (b := ρ t b)
      fun p p' _ hp => hmap t p' p fun i => by rw [← hp, Equiv.symm_apply_apply]
    simpa using this
  let R := renamingOfCarried (g 1).toEquiv e ρ hmap hπ hπ'
    (sign_numbering_of_isIsotopic hg hg0 hmap hπ hπ') hlink
  let rk : (toTetComplex H hπ).Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  refine ⟨cocycleColouring H (ψ.comap f), cocycleColouring H' ψ, rk,
    R.vertex.symm.toEmbedding.trans rk, fun t a b hab => ?_, hA (),
    cocycleColouring_represents H ?_, cocycleColouring_represents H' hψ,
    (R.rankedSum_eq S (fun v => by simp) _ _ ?_).symm⟩
  · rw [hval]
    exact hA () _ _ _ ((ρ t).injective.ne hab)
  · rw [PathCocycle.toClass_comap_of_homotopic _ hf, hψ]
  intro x v hv
  obtain ⟨t, a, b, hab, rfl⟩ := (toTetComplex H hπ).exists_edge_eq x
  rw [(toTetComplex H hπ).ends_edge t a b hab, Sym2.mem_iff] at hv
  have key : ∀ a b, a ≠ b →
      (toColouring H' (cocycleColouring H' ψ) hπ').value
          (R.edge ((toTetComplex H hπ).edge t a b)) (R.vertex ((toTetComplex H hπ).vertex t a)) =
        (toColouring H (cocycleColouring H (ψ.comap f)) hπ).value
          ((toTetComplex H hπ).edge t a b) ((toTetComplex H hπ).vertex t a) := fun a b hab => by
    rw [← R.edge_eq t a b hab, ← R.vertex_eq]
    change (toColouring H' (cocycleColouring H' ψ) hπ').value (edgeOf _ _ _ _)
        (cornerVertex _ _ _) =
      (toColouring H (cocycleColouring H (ψ.comap f)) hπ).value (edgeOf _ _ _ _)
        (cornerVertex _ _ _)
    rw [toColouring_value _ _ _ _ ((π' (R.tet t)).injective.ne ((R.relist t).injective.ne hab)),
      toColouring_value _ _ _ _ ((π t).injective.ne hab), hval]
    simp [R, renamingOfCarried, Equiv.Perm.mul_def]
  rcases hv with rfl | rfl
  · exact key a b hab
  · rw [← (toTetComplex H hπ).edge_symm t a b]
    exact key b a hab.symm

end SpineCalculus
