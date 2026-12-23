/-
The commutator of a diagram on the strands with the chord to the extra strand.
-/
import Canon.Lemmas.Jacobi.Forest.AttachStar
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.LegSlide
import Canon.Lemmas.Jacobi.SymmetrizationLegCount

/-!
# The commutator with the chord to the extra strand

For a diagram `D` on `m` strands and the chord `τ_j` from the strand `j` to the extra strand `*`,
the difference of the two stacks of `D` and `τ_j` is the sum, over the legs of `D` on the strand
`j`, of the diagrams in which a new leg on `*` is attached to the edge at that leg. The same
holds after symmetrization: for a diagram `D` with free legs of `m` colours, the commutator of
the symmetrization of `D` with `τ_j` is the symmetrization of the sum over the legs of `D` of
the colour `j`.

## Main definitions

* `Jacobi.Forest.strandSymm k m`, `Jacobi.Forest.starSymm k m`: the symmetrization isomorphisms
  of the `m` strands, without and with the extra strand.
* `Jacobi.Forest.strutCommutator k j`: the linear map `x ↦ x τ_j - τ_j x`.
* `Jacobi.Forest.attachSum G j D`: the sum of `G` over the diagrams obtained from `D` by
  attaching a new leg on `*` to the edge at a leg on the strand `j`.

## Main results

* `Jacobi.Forest.stack_emb_strut_sub`: the commutator of a diagram on the strands with `τ_j`.
* `Jacobi.Forest.strutCommutator_emb_strandSymm_of`: the commutator of the symmetrization of a
  diagram with free legs with `τ_j`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] {κ : S → SiteKind}

/-- Moving the last leg `a` on a component of the skeleton to the first place changes the class
of a diagram by the classes of the diagrams in which `a` is merged into one of the other legs of
that component; these legs are listed as the values `g x` of a function. -/
theorem of_sub_of_setLegs_cons (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {a : F.L} {α : Type*} {g : α → F.L}
    (hg : ∀ x, g x ≠ a) {r : List α} (h : F.legs s = r.map g ++ [a]) :
    of k κ F - of k κ (F.setLegs s (a :: r.map g))
      = (r.map fun x => of k κ (F.fuse (g x) a (hg x))).sum := by
  have hperm : ([] ++ a :: (r.map g ++ [])).Perm (F.legs s) := by
    rw [h, List.nil_append, List.append_nil]
    exact (List.perm_append_singleton _ _).symm
  have key := of_setLegs_slide (k := k) (κ := κ) F hs a (r.map g) [] [] hperm
  rw [List.nil_append, List.append_nil, List.nil_append, List.append_nil, ← h, setLegs_self]
    at key
  rw [← neg_sub, key, neg_neg, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [Function.comp_apply, slideTerm, dif_pos (hg x)]
  refine congrArg (of k κ) ?_
  have h2 : (r.map g).filterMap (F.keepLeg a) = (F.fuse (g x) a (hg x)).legs s := by
    change _ = (F.legs s).filterMap (F.keepLeg a)
    simp only [h, List.filterMap_append, List.filterMap_cons, keepLeg_self, List.filterMap_nil,
      List.append_nil]
  rw [h2]
  exact setLegs_self _ s

end TangleDiagram

namespace Forest

variable (k : Type*) [CommRing k] {m : ℕ}

/-- The legs on the strand `j` of a diagram on the strands followed by the chord `τ_j`. -/
theorem stack_addStar_strut_legs (D : TangleDiagram (Fin m)) (j : Fin m) :
    (D.addStar.stack (strut j)).legs (Sum.inl j)
      = (D.legs j).map Sum.inl ++ [Sum.inr (0 : Fin 2)] := by
  change (D.addStar.legs (Sum.inl j)).map Sum.inl ++ ((strut j).legs (Sum.inl j)).map Sum.inr = _
  rw [addStar_legs_inl, strut_legs_inl, if_pos rfl]
  rfl

/-- The chord `τ_j` followed by a diagram on the strands is the diagram followed by the chord,
with the foot of the chord moved to the start of the strand `j`. -/
theorem iso_strut_stack_addStar (D : TangleDiagram (Fin m)) (j : Fin m) :
    Iso (starKinds m) ((strut j).stack D.addStar)
      ((D.addStar.stack (strut j)).setLegs (Sum.inl j)
        (Sum.inr (0 : Fin 2) :: (D.legs j).map Sum.inl)) := by
  have hperm : (Sum.inr (0 : Fin 2) :: (D.legs j).map Sum.inl : List (D.L ⊕ Fin 2)).Perm
      ((D.addStar.stack (strut j)).legs (Sum.inl j)) := by
    rw [stack_addStar_strut_legs]
    exact (List.perm_append_singleton _ _).symm
  refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _,
    Diagram.sum_comm (strut j).graph D.addStar.graph, fun t => ?_⟩
  refine SiteKind.SameLegs.of_eq _ ?_
  have e : (((strut j).legs t).map Sum.inl ++ (D.addStar.legs t).map Sum.inr).map
      (Equiv.sumComm (strut j).L D.addStar.L)
      = ((strut j).legs t).map Sum.inr ++ (D.addStar.legs t).map Sum.inl := legs_sumComm _ _
  refine Eq.trans ?_ e.symm
  by_cases ht : t = Sum.inl j
  · subst ht
    rw [setLegs_legs_self _ hperm, strut_legs_inl, if_pos rfl, addStar_legs_inl]
    rfl
  · rw [setLegs_legs_of_ne _ _ ht]
    refine stack_legs_comm_of_nil ((strut j).legs t) (D.addStar.legs t) ?_
    rcases t with i | u
    · exact Or.inl ((strut_legs_inl j i).trans (if_neg fun h => ht (congrArg Sum.inl h)))
    · exact Or.inr (addStar_legs_inr D u)

/-- The commutator of a diagram `D` on the strands with the chord `τ_j` from the strand `j` to
the extra strand `*`: the diagram followed by the chord, minus the chord followed by the diagram,
is the sum over the legs `l` of `D` on the strand `j` of the diagrams in which a new leg on `*`
is attached to the edge at `l`. -/
theorem stack_emb_strut_sub (D : TangleDiagram (Fin m)) (j : Fin m) :
    TangleSpace.stack k (starKinds m) (starKinds_free m) (emb k m (of k _ D)) (strutClass k m j)
        - TangleSpace.stack k (starKinds m) (starKinds_free m) (strutClass k m j)
          (emb k m (of k _ D))
      = ((D.legs j).map fun l => of k (starKinds m) (D.attachStar j l)).sum := by
  rw [emb_of, strutClass, stack_of_of, stack_of_of, ← of_iso (iso_strut_stack_addStar D j)]
  exact of_sub_of_setLegs_cons k (D.addStar.stack (strut j)) (Or.inl rfl) (g := Sum.inl)
    (fun _ => Sum.inl_ne_inr) (stack_addStar_strut_legs D j)

end Forest

namespace TangleDiagram

variable {m : ℕ}

/-- Attaching a new leg on `*` commutes with reordering the legs on a strand. -/
theorem setLegs_attachStar (D : TangleDiagram (Fin m)) (j : Fin m) (l : D.L) (s : Fin m)
    {p : List D.L} (hp : p.Perm (D.legs s)) :
    (D.setLegs s p).attachStar j l
      = (D.attachStar j l).setLegs (Sum.inl s) (p.map (D.attachStarLeg j l)) := by
  have hp' : (p.map (D.attachStarLeg j l)).Perm ((D.attachStar j l).legs (Sum.inl s)) := by
    rw [attachStar_legs_inl]
    exact hp.map _
  refine mk_legs_congr _ (funext fun t => ?_) ..
  change ((D.setLegs s p).attachStar j l).legs t
    = ((D.attachStar j l).setLegs (Sum.inl s) (p.map (D.attachStarLeg j l))).legs t
  by_cases ht : t = Sum.inl s
  · subst ht
    rw [setLegs_legs_self _ hp']
    refine (attachStar_legs_inl (D.setLegs s p) j l s).trans ?_
    rw [setLegs_legs_self D hp]
    rfl
  · rw [setLegs_legs_of_ne _ _ ht]
    rcases t with i | u
    · have hi : i ≠ s := fun h => ht (congrArg Sum.inl h)
      refine (attachStar_legs_inl (D.setLegs s p) j l i).trans ?_
      rw [setLegs_legs_of_ne D p hi, attachStar_legs_inl]
      rfl
    · rfl

end TangleDiagram

namespace Forest

section sums

variable {M : Type*} [AddCommMonoid M] {m : ℕ}

/-- The two orders of summation of a double sum over two lists give the same value. -/
theorem list_sum_map_sum_comm {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → M) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum
      = (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [ih, List.sum_map_add]

/-- The sum, over the legs `l` of a diagram `D` on the strand `j`, of the values of a function
`G` on the diagrams in which a new leg on `*` is attached to the edge at `l`. -/
def attachSum (G : TangleDiagram (Fin m ⊕ Unit) → M) (j : Fin m) (D : TangleDiagram (Fin m)) : M :=
  ((D.legs j).map fun l => G (D.attachStar j l)).sum

/-- Listing the legs on one strand in all orders and then attaching a new leg on `*` in all
ways gives the same diagrams as attaching the new leg first. -/
theorem sum_attachSum_setLegs (G : TangleDiagram (Fin m ⊕ Unit) → M) (j : Fin m)
    (E : TangleDiagram (Fin m)) (s : Fin m) :
    (((E.legs s).permutations.map fun p => E.setLegs s p).map (attachSum G j)).sum
      = attachSum (fun E' => (((E'.legs (Sum.inl s)).permutations.map
          fun p' => E'.setLegs (Sum.inl s) p').map G).sum) j E := by
  have h1 : ∀ p ∈ (E.legs s).permutations,
      (attachSum G j ∘ fun p => E.setLegs s p) p = ((E.legs j).map fun l =>
        G ((E.attachStar j l).setLegs (Sum.inl s) (p.map (E.attachStarLeg j l)))).sum := by
    intro p hp
    have hp' := List.mem_permutations.mp hp
    have hperm : ((E.setLegs s p).legs j).Perm (E.legs j) := by
      by_cases hj : j = s
      · subst hj
        rw [setLegs_legs_self E hp']
        exact hp'
      · rw [setLegs_legs_of_ne E p hj]
        exact List.Perm.refl _
    change (((E.setLegs s p).legs j).map fun l => G ((E.setLegs s p).attachStar j l)).sum = _
    rw [(hperm.map _).sum_eq]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    rw [setLegs_attachStar E j l s hp']
  rw [List.map_map, List.map_congr_left h1, list_sum_map_sum_comm]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  beta_reduce
  rw [attachStar_legs_inl, ← List.map_permutations, List.map_map, List.map_map]
  rfl

/-- Listing the legs on the strands of a list in all orders and then attaching a new leg on `*`
in all ways gives the same diagrams as attaching the new leg first. -/
theorem sum_attachSum_reorderings (G : TangleDiagram (Fin m ⊕ Unit) → M) (j : Fin m)
    (D : TangleDiagram (Fin m)) (L : List (Fin m)) :
    ((D.reorderings L).map (attachSum G j)).sum
      = attachSum (fun E' => ((E'.reorderings (L.map Sum.inl)).map G).sum) j D := by
  induction L generalizing G with
  | nil => simp [attachSum]
  | cons s L ih =>
    have h1 : ∀ E ∈ D.reorderings L,
        (((E.legs s).permutations.map fun p => E.setLegs s p).map (attachSum G j)).sum
          = attachSum (fun E' => (((E'.legs (Sum.inl s)).permutations.map
              fun p' => E'.setLegs (Sum.inl s) p').map G).sum) j E :=
      fun E _ => sum_attachSum_setLegs G j E s
    rw [reorderings_cons, list_sum_map_flatMap, List.map_congr_left h1, ih]
    unfold attachSum
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    beta_reduce
    rw [List.map_cons, reorderings_cons, list_sum_map_flatMap]

end sums

section symm

variable (k : Type*) [Field k] [CharZero k] (m : ℕ)

/-- The list of the `m` strands among the sites `Fin m ⊕ Unit` has no repetition. -/
theorem nodup_map_inl_finRange :
    ((List.finRange m).map (Sum.inl : Fin m → Fin m ⊕ Unit)).Nodup :=
  (List.nodup_finRange m).map Sum.inl_injective

/-- The extra strand `*` is not one of the `m` strands. -/
theorem inr_notMem_map_inl_finRange :
    (Sum.inr () : Fin m ⊕ Unit) ∉ (List.finRange m).map Sum.inl := by
  intro h
  obtain ⟨i, -, hi⟩ := List.mem_map.mp h
  exact Sum.inl_ne_inr hi

/-- The strands are free colours before the symmetrization and intervals after it. -/
theorem starKinds_of_mem_map_inl (s : Fin m ⊕ Unit) (hs : s ∈ (List.finRange m).map Sum.inl) :
    starMixedKinds m s = SiteKind.asterisk ∧ starKinds m s = SiteKind.interval := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl, rfl⟩

/-- The extra strand is an interval before and after the symmetrization of the strands. -/
theorem starKinds_of_notMem_map_inl (t : Fin m ⊕ Unit)
    (ht : t ∉ (List.finRange m).map Sum.inl) : starKinds m t = starMixedKinds m t := by
  rcases t with i | u
  · exact absurd (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) ht
  · rfl

/-- No site of the diagrams with free legs of `m` colours and legs on `*` is a circled
colour. -/
theorem starMixedKinds_ne_circledAsterisk (t : Fin m ⊕ Unit) :
    starMixedKinds m t ≠ SiteKind.circledAsterisk := by
  rcases t with i | u <;> simp

/-- The symmetrization map of the `m` strands: the Poincaré–Birkhoff–Witt isomorphism from the
space of diagrams with free legs of `m` colours onto the space of diagrams on `m` strands. -/
def strandSymm : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) ≃ₗ[k]
    TangleSpace k (fun _ : Fin m => SiteKind.interval) :=
  symmetrizationEquiv k (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ => by simp)

/-- The symmetrization map of the `m` strands in the presence of the extra strand `*`: the
isomorphism from the space of diagrams with free legs of `m` colours and legs on `*` onto the
space of diagrams on the `m` strands and `*`. -/
def starSymm : TangleSpace k (starMixedKinds m) ≃ₗ[k] TangleSpace k (starKinds m) :=
  symmetrizationEquiv k ((List.finRange m).map Sum.inl) (starMixedKinds m) (starKinds m)
    (nodup_map_inl_finRange m) (starKinds_of_mem_map_inl m) (starKinds_of_notMem_map_inl m)
    (starMixedKinds_ne_circledAsterisk m)

/-- The symmetrization of a diagram with free legs of `m` colours: the average of the diagrams
with the legs of every colour in all orders on the strand of that colour. -/
theorem strandSymm_of (D : TangleDiagram (Fin m)) :
    strandSymm k m (of k _ D)
      = ((List.finRange m).map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings (List.finRange m)).map fun E => of k _ E).sum :=
  symmetrization_of k (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) D

/-- The symmetrization of a diagram with free legs of `m` colours and legs on `*`: the average
of the diagrams with the legs of every colour in all orders on the strand of that colour. -/
theorem starSymm_of (D : TangleDiagram (Fin m ⊕ Unit)) :
    starSymm k m (of k _ D)
      = (((List.finRange m).map Sum.inl).map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings ((List.finRange m).map Sum.inl)).map fun E => of k _ E).sum :=
  symmetrization_of k ((List.finRange m).map Sum.inl) (starMixedKinds m) (starKinds m)
    (nodup_map_inl_finRange m) (starKinds_of_mem_map_inl m) (starKinds_of_notMem_map_inl m) D

variable {m}

/-- The commutator with the chord `τ_j` from the strand `j` to `*`: the linear map
`x ↦ x τ_j - τ_j x` of the space of diagrams on the `m` strands and `*`. -/
def strutCommutator (k : Type*) [CommRing k] (j : Fin m) :
    TangleSpace k (starKinds m) →ₗ[k] TangleSpace k (starKinds m) :=
  (TangleSpace.stack k (starKinds m) (starKinds_free m)).flip (strutClass k m j)
    - TangleSpace.stack k (starKinds m) (starKinds_free m) (strutClass k m j)

/-- The commutator of a diagram on the strands with the chord to `*`, as a sum over the legs. -/
theorem strutCommutator_emb_of (k : Type*) [CommRing k] (D : TangleDiagram (Fin m)) (j : Fin m) :
    strutCommutator k j (emb k m (of k _ D)) = attachSum (of k (starKinds m)) j D :=
  stack_emb_strut_sub k D j

/-- The commutator with the chord `τ_j` from the strand `j` to `*` of the symmetrization of a
diagram `D` with free legs is the symmetrization of the sum, over the legs `l` of `D` of the
colour `j`, of the diagrams in which a new leg on `*` is attached to the edge at `l`. -/
theorem strutCommutator_emb_strandSymm_of (D : TangleDiagram (Fin m)) (j : Fin m) :
    strutCommutator k j (emb k m (strandSymm k m (of k _ D)))
      = starSymm k m (attachSum (of k (starMixedKinds m)) j D) := by
  have h1 := strandSymm_of k m D
  have h2 : ∀ l : D.L, starSymm k m (of k (starMixedKinds m) (D.attachStar j l))
      = ((List.finRange m).map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        (((D.attachStar j l).reorderings ((List.finRange m).map Sum.inl)).map
          fun E => of k (starKinds m) E).sum := by
    intro l
    refine (starSymm_of k m (D.attachStar j l)).trans ?_
    rw [List.map_map]
    refine congrArg (fun c : k => c • _) (congrArg List.prod (List.map_congr_left fun s _ => ?_))
    have h3 : (D.attachStar j l).numLegs (Sum.inl s) = D.numLegs s :=
      (congrArg List.length (attachStar_legs_inl D j l s)).trans (List.length_map _)
    rw [Function.comp_apply, h3]
  rw [h1, map_smul, map_smul, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have h4 : ∀ E ∈ D.reorderings (List.finRange m),
      ((⇑(strutCommutator k j) ∘ ⇑(emb k m)) ∘ fun E => of k _ E) E
        = attachSum (of k (starKinds m)) j E :=
    fun E _ => strutCommutator_emb_of k E j
  rw [List.map_congr_left h4, sum_attachSum_reorderings]
  unfold attachSum
  rw [map_list_sum, List.map_map, List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  rw [Function.comp_apply, Function.comp_apply, h2]

/-- The inverse of the symmetrization map carries the commutator with the chord `τ_j` of the
symmetrization of a diagram `D` with free legs to the sum, over the legs `l` of `D` of the
colour `j`, of the diagrams in which a new leg on `*` is attached to the edge at `l`. -/
theorem starSymm_symm_strutCommutator (D : TangleDiagram (Fin m)) (j : Fin m) :
    (starSymm k m).symm (strutCommutator k j (emb k m (strandSymm k m (of k _ D))))
      = ((D.legs j).map fun l => of k (starMixedKinds m) (D.attachStar j l)).sum :=
  (LinearEquiv.symm_apply_eq _).mpr (strutCommutator_emb_strandSymm_of k D j)

end symm

end Forest

end Jacobi

end
