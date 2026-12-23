import Canon.Lemmas.Links3.Proofs.BassSerre.GraphGroup

/-!
# The elements of normal words in a graph of groups

The normal words from a vertex are the same in the proofs and officially. A normal word also stands
for the same element of the fundamental group.

## Main definitions and results

* `Published3.Links.GraphGroups.wordEquiv`: the normal words from a vertex.
* `Published3.Links.GraphGroups.groupEquiv_wordValue`: the element of a normal word.
-/

namespace Published3.Links.GraphGroups

open LowDimensionalTopology Published3.BassSerre

variable {K : Type} [Group K] {V D : Type} {Γ : GraphGroup K V D} {O : Set D}
  (hO : IsOrientation Γ O)

/-- The end of a path that does not begin with its last edge. -/
theorem endpoint_cons {G : _root_.BassSerre.GraphOfGroups} (v : G.V)
    (y : Σ x : G.E × Bool, G.vertexGroup (source x)) (l) :
    endpoint v (y :: l) = endpoint (target y.1) l := by
  rw [endpoint, endpoint, List.getLast?_cons]
  cases l.getLast? <;> rfl

/-- The element of a reduced path with a last element `k`. -/
theorem groupEquiv_value (v : V) (l : List (Σ d : O × Bool, Γ.grp (source (Γ := graph hO) d)))
    (hl : IsReducedPath (transversal hO) v l) (k : K)
    (hk : k ∈ Γ.grp (endpoint (Γ := graph hO) v l)) :
    groupEquiv hO (Γ.value v (l.map (step hO)) k) =
      (l.map fun x => ofVertex (Γ := graph hO) (tree Γ O) _ x.2 *
        stableLetter (Γ := graph hO) (tree Γ O) x.1).prod *
          ofVertex (Γ := graph hO) (tree Γ O) (endpoint (Γ := graph hO) v l) ⟨k, hk⟩ := by
  induction l generalizing v with
  | nil =>
    refine Eq.trans ?_ (one_mul _).symm
    exact (congrArg _ (Γ.vertOf_mem hk)).trans (groupEquiv_vert hO _ _)
  | cons y l ih =>
    obtain ⟨rfl, -, -, hl⟩ := hl
    have key : ∀ v w : V, v = w → ∀ (hv : k ∈ Γ.grp v) (hw : k ∈ Γ.grp w),
        ofVertex (Γ := graph hO) (tree Γ O) v ⟨k, hv⟩ =
          ofVertex (Γ := graph hO) (tree Γ O) w ⟨k, hw⟩ := by
      rintro v _ rfl _ _
      rfl
    have he := endpoint_cons (G := graph hO) (source (Γ := graph hO) y.1) y l
    have h := (congrArg (fun v => groupEquiv hO (Γ.value v (l.map (step hO)) k))
      (tgt_dart hO y.1)).trans (ih _ hl (he ▸ hk))
    change groupEquiv hO (Γ.vertOf (source (Γ := graph hO) y.1) y.2.1 * Γ.dart (dart Γ y.1) *
      Γ.value (Γ.tgt (dart Γ y.1)) (l.map (step hO)) k) = _
    rw [map_mul, map_mul, h, Γ.vertOf_mem y.2.2, groupEquiv_vert, groupEquiv_dart]
    exact (mul_assoc _ _ _).symm.trans (congrArg (HMul.hMul _) (key _ _ he.symm _ _))

/-- **Normal words.** The official normal words are those of the proofs. -/
noncomputable def wordEquiv (v : V) : NormalWord (transversal hO) v ≃ Γ.Word v :=
  normalWordEquiv hO v

/-- **The element of a normal word.** -/
theorem groupEquiv_wordValue {v : V} (w : NormalWord (transversal hO) v) :
    groupEquiv hO (Γ.wordValue (wordEquiv hO v w)) = w.prod (tree Γ O) :=
  groupEquiv_value hO v w.path w.isReducedPath w.last.1 w.last.2

end Published3.Links.GraphGroups
