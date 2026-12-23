import Canon.Lemmas.Links3.Surface.SubsurfaceExtension
import Canon.Published2.SurfaceWord.Subsurface
import Canon.Published3.Surface.SymplecticRep

/-!
# The two notations for the generators of a bordered surface

The mapping classes of a surface of genus `g` with one boundary circle are the automorphisms of a
free group on two generators for every handle that fix the surface word.  In
`Published2.SurfaceWord` the generators are indexed by `Fin g ⊕ Fin g`, and in
`Published3.BoundaryAut` by `Fin g × Fin 2`.  Here the two groups of mapping classes are identified,
and with them the extensions of mapping classes from consecutive handles.

## Main definitions

* `Published2.SurfaceWord.toBoundaryAut g`: the isomorphism of the two groups.
* `Published2.SurfaceWord.consecutive h`: the choice of the handles `p, …, p + k - 1`.

## Main results

* `Published2.SurfaceWord.toBoundaryAut_map`: the isomorphism renames the generators.
* `Published2.SurfaceWord.toBoundaryAut_eq`: it is determined by the images of the generators.
* `Published2.SurfaceWord.toBoundaryAut_subsurface`: the extensions by the identity agree.
-/

noncomputable section

namespace Published2.SurfaceWord

open Published3 (BoundaryAut)
open Published3.BoundaryAut (letter letter_injective)
open FreeGroup (of map)
open commutatorElement

variable {g : ℕ}

/-- The two notations have the same generators. -/
theorem letter_bijective : Function.Bijective (letter : Fin g ⊕ Fin g → Fin g × Fin 2) := by
  refine ⟨letter_injective, fun ⟨i, t⟩ => ?_⟩
  fin_cases t
  exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]

/-- The surface word in the two notations. -/
theorem map_letter_relator (g : ℕ) :
    map letter (SurfaceGroup.relator g) = FreeGroup.mk (FlatConnection.surfaceWord g) := by
  rw [Published3.mk_surfaceWord, SurfaceGroup.relator, map_list_prod, List.map_ofFn]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  simp [map_commutatorElement, letter]

/-- The isomorphism of free groups that renames the generators. -/
def rename (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g × Fin 2) :=
  FreeGroup.freeGroupCongr (.ofBijective letter letter_bijective)

/-- The **mapping classes in the two notations** for the generators: the automorphisms of the free
group on `Fin g ⊕ Fin g` that fix the surface word are those of the free group on `Fin g × Fin 2`
that fix it. -/
def toBoundaryAut (g : ℕ) : stabilizer g ≃* BoundaryAut g :=
  ((MulAut.congr (rename g)).subgroupMap (stabilizer g)).trans (MulEquiv.subgroupCongr (by
    refine Subgroup.ext fun ψ => Subgroup.mem_map_equiv.trans ?_
    refine (MulAction.mem_stabilizer_iff.trans ?_).trans MulAction.mem_stabilizer_iff.symm
    rw [← map_letter_relator]
    exact (rename g).symm_apply_eq))

/-- The isomorphism renames the generators. -/
theorem toBoundaryAut_map (φ : stabilizer g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    (toBoundaryAut g φ).1 (map letter w) = map letter (φ.1 w) :=
  congrArg (fun x => map letter (φ.1 x)) ((rename g).symm_apply_apply w)

/-- Two mapping classes correspond to each other if the images of the generators do. -/
theorem toBoundaryAut_eq {φ : stabilizer g} {ψ : BoundaryAut g}
    (h : ∀ i, ψ.1 (of (i, 0)) = map letter (φ.1 (a i)) ∧ ψ.1 (of (i, 1)) = map letter (φ.1 (b i))) :
    toBoundaryAut g φ = ψ := by
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_))
  obtain ⟨x, rfl⟩ := letter_bijective.2 x
  rw [← FreeGroup.map.of (f := letter)]
  refine (toBoundaryAut_map φ _).trans ?_
  rw [FreeGroup.map.of]
  rcases x with i | i
  exacts [(h i).1.symm, (h i).2.symm]

/-- The choice of the handles `p, …, p + k - 1` of a surface of genus `g`. -/
def consecutive {p k : ℕ} (h : p + k ≤ g) : Fin k ↪o Fin g :=
  (Fin.natAddOrderEmb p).trans (Fin.castLEOrderEmb h)

/-- The extension of mapping classes from consecutive handles is the same in the two notations. -/
theorem toBoundaryAut_subsurface {p k : ℕ} (h : p + k ≤ g) (φ : stabilizer k) :
    (toBoundaryAut g (subsurface h φ)).1 =
      BoundaryAut.stabilise (consecutive h) (toBoundaryAut k φ).1 := by
  set ψ := toBoundaryAut k φ
  have hl (w : FreeGroup (Fin k ⊕ Fin k)) : map letter (map (handles h) w) =
      map (Prod.map (consecutive h) id) (map letter w) := by
    rw [FreeGroup.map.comp, FreeGroup.map.comp]
    refine congrArg (fun f => map f w) (funext fun x => ?_)
    rcases x with i | i <;> rfl
  refine congrArg Subtype.val (toBoundaryAut_eq (ψ := ⟨_, (BoundaryAut.stabilise_mem_iff
    (consecutive h) ψ.1).2 ψ.2⟩) fun i => ?_)
  change BoundaryAut.stabilise (consecutive h) ψ.1 _ = _ ∧
    BoundaryAut.stabilise (consecutive h) ψ.1 _ = _
  by_cases hi : i ∈ Set.range (consecutive h)
  · obtain ⟨j, rfl⟩ := hi
    have key (x : Fin k ⊕ Fin k) : BoundaryAut.stabilise (consecutive h) ψ.1
        (of (Prod.map (consecutive h) id (letter x))) =
          map letter ((subsurface h φ).1 (of (handles h x))) := by
      rw [subsurface_of, hl, ← toBoundaryAut_map, ← BoundaryAut.stabilise_map, FreeGroup.map.of,
        FreeGroup.map.of]
    exact ⟨key (.inl j), key (.inr j)⟩
  · have hi' : i.1 < p ∨ p + k ≤ i.1 := by
      by_contra h1
      rw [not_or, not_lt, not_le] at h1
      exact hi ⟨⟨i.1 - p, by omega⟩, Fin.ext (Nat.add_sub_of_le h1.1)⟩
    obtain ⟨q, hq, hp⟩ : ∃ q, ψ.1 q = q ∧ q = Fin.partialProd (Function.extend (consecutive h)
        (fun j => ⁅of (j, (0 : Fin 2)), of (j, (1 : Fin 2))⁆) 1) i.castSucc := by
      rcases hi' with h1 | h1
      · refine ⟨1, map_one _, ((Published3.partialProd_extend _ _ _ 0 fun l => ?_).trans
          (Fin.partialProd_zero _)).symm⟩
        exact iff_of_false (Nat.not_lt.2 (h1.le.trans (Nat.le_add_right p l.1))) (Nat.not_lt_zero _)
      · refine ⟨_, ψ.2, (Published3.mk_surfaceWord k).trans (Eq.trans ?_
          (Published3.partialProd_extend _ _ _ (Fin.last k) fun l => ?_).symm)⟩
        · rw [Fin.partialProd, List.take_of_length_le (by simp)]
        · exact iff_of_true (lt_of_lt_of_le (Nat.add_lt_add_left l.2 p) h1) l.2
    have key (t : Fin 2) :
        BoundaryAut.stabilise (consecutive h) ψ.1 (of (i, t)) = of (i, t) := by
      rw [BoundaryAut.stabilise_of_notMem _ ψ.1 hi t hp, hq, inv_mul_cancel, map_one, one_mul,
        inv_one, mul_one]
    rw [key, key, (subsurface_of_outside h φ hi').1, (subsurface_of_outside h φ hi').2]
    simp [letter]

end Published2.SurfaceWord
