/-
The projection to the states of a drawn sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.CommutingStrands

/-!
# The projection to the states

The strands along all pieces of the walls on a drawn sphere, one after the other in any order, are
one projection on the space of the sphere with punctures.  Its image consists of the morphisms that
no strand changes.

## Main results

* `FurtherNotions.RTDefect.finite_isPieceStrand`: there are finitely many strands.
* `FurtherNotions.RTDefect.prod_isPieceStrand`: their product and its image.
* `FurtherNotions.RTDefect.prod_eq_of_isPieceStrand`: the order does not matter.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT DefectTQFT.RTDefect
open FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  (d : EquatorialSphere P E)

attribute [local instance] wallFrobenius

/-- There are finitely many strands along pieces of walls. -/
theorem finite_isPieceStrand : {p | IsPieceStrand d p}.Finite := by
  let F (behind r b c : Bool) (i : Fin (d.marks b).length) (j : Fin (d.marks c).length)
      (x : ℕ × WallAction P E (d.obj b i)) (z : ℕ × WallAction P E (d.obj c j)) :
      Set (Module.End k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))) :=
    {p | ∃ w s s' a a', x.2 = ⟨w, s, a⟩ ∧ z.2 = ⟨w, s', a'⟩ ∧ p = alongPiece k behind b c i j
      (strandTurn (regionProduct E d.regions).twist behind s b c (!r).toNat r.toNat _ ▷ _ ≫ a)
      (strandTurn (regionProduct E d.regions).twist behind s' c b r.toNat (!r).toNat _ ▷ _ ≫ a')}
  refine Set.Finite.subset (s := ⋃ behind, ⋃ r, ⋃ b, ⋃ c, ⋃ i, ⋃ j,
    ⋃ x ∈ {x | x ∈ d.ends b i behind}, ⋃ z ∈ {z | z ∈ d.ends c j behind}, F behind r b c i j x z)
    ?_ ?_
  · refine Set.finite_iUnion fun behind => Set.finite_iUnion fun r => Set.finite_iUnion fun b =>
      Set.finite_iUnion fun c => Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
        Set.Finite.biUnion (List.finite_toSet _) fun x _ => Set.Finite.biUnion
          (List.finite_toSet _) fun z _ => Set.Subsingleton.finite ?_
    rintro _ ⟨w, s, s', a, a', hx, hz, rfl⟩ _ ⟨w', r, r', e, e', hx', hz', rfl⟩
    cases hx.symm.trans hx'
    cases hz.symm.trans hz'
    rfl
  · rintro _ @⟨behind, r, b, i, u, c, j, t, w, s, s', a, a', hi, hj, -, -, -⟩
    simp only [Set.mem_iUnion]
    exact ⟨behind, r, b, c, i, j, _, hi, _, hj, w, s, s', a, a', rfl, rfl, rfl⟩

variable {d}

/-- The strands along all pieces of the walls, one after the other, are a projection to the
morphisms that no strand changes. -/
theorem prod_isPieceStrand {ps : List (Module.End k
      (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)))}
    (h : ∀ p, p ∈ ps ↔ IsPieceStrand d p) : IsIdempotentElem ps.prod ∧
      ∀ f, f ∈ LinearMap.range ps.prod ↔ ∀ p, IsPieceStrand d p → p f = f := by
  have hps (i : Fin ps.length) : IsPieceStrand d (ps.get i) := (h _).1 (List.get_mem ps i)
  have hP := isProj_prod (W := fun i => LinearMap.eqLocus (ps.get i) 1) (p := ps.get)
    (fun i => ⟨LinearMap.congr_fun (hps i).isIdempotentElem, fun _ hx => hx⟩)
    fun i j _ hx => (LinearMap.congr_fun ((hps j).commute (hps i)).eq _).trans (congrArg _ hx)
  rw [List.ofFn_get] at hP
  refine ⟨LinearMap.ext fun f => hP.map_id _ (hP.map_mem f), fun f => ⟨?_, fun hf =>
    ⟨f, hP.map_id f ((Submodule.mem_iInf _).2 fun i => hf _ (hps i))⟩⟩⟩
  rintro ⟨f, rfl⟩ p hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ((h p).2 hp)
  exact (Submodule.mem_iInf _).1 (hP.map_mem f) i

/-- Their product does not depend on their order. -/
theorem prod_eq_of_isPieceStrand {ps qs : List (Module.End k
      (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)))}
    (hp : ∀ p, p ∈ ps ↔ IsPieceStrand d p) (hq : ∀ p, p ∈ qs ↔ IsPieceStrand d p) :
    ps.prod = qs.prod := by
  have key {ps qs : List (Module.End k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)))}
      (hp : ∀ p, p ∈ ps ↔ IsPieceStrand d p) (hq : ∀ p, p ∈ qs ↔ IsPieceStrand d p) :
      ps.prod * qs.prod = qs.prod := LinearMap.ext fun f => by
    have h := ((prod_isPieceStrand hq).2 _).1 ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := ((prod_isPieceStrand hp).2 _).2 h
    exact (congrArg _ hg.symm).trans ((LinearMap.congr_fun (prod_isPieceStrand hp).1 g).trans hg)
  rw [← key hq hp, (Commute.list_prod_left _ _ fun p h => Commute.list_prod_right _ _ fun q h' =>
    ((hq p).1 h).commute ((hp q).1 h')).eq, key hp hq]

end FurtherNotions.RTDefect

end
