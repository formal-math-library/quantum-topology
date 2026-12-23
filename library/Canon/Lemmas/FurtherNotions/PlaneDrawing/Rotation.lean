import Canon.Lemmas.CombinatorialMap.GenusZeroCycles
import Canon.Lemmas.Graph.PlanarPotentials
import Canon.Lemmas.FurtherNotions.PlaneDrawing.Words

/-!
# Planarity from the words around the vertices

A multigraph is planar as soon as its darts can be listed around the vertices in such a way that
every flow comes from a function on the faces (`FurtherNotions.HasPlaneWords`). The rotation system
takes every dart to the next one in the list of its vertex.
-/

namespace FurtherNotions

open CombinatorialMapB Equiv Function

variable {D K : Type*}

/-- The value of the corner in front of a dart is the starting value plus the flow through the
darts before it. -/
theorem CornerWalk.apply_getElem {b z : D → ℚ} {s : ℚ} {l : List D} (h : CornerWalk b z s l)
    (i : ℕ) (hi : i < l.length) : b l[i] = s + ((l.take i).map z).sum := by
  induction l generalizing s i with
  | nil => exact absurd hi (by simp)
  | cons d l ih =>
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have h1 := ih h.2 i (by simpa using hi)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [h1, add_assoc]

/-- When the flow through all darts of a vertex vanishes, the value of the corners changes by the
flow through a dart from this dart to the next one around the vertex. -/
theorem CornerWalk.apply_formPerm [DecidableEq D] {b z : D → ℚ} {s : ℚ} {l : List D}
    (h : CornerWalk b z s l) (hl : l.Nodup) (hz : (l.map z).sum = 0) {x : D} (hx : x ∈ l) :
    b (l.formPerm x) = b x + z x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 : s + ((l.take (i + 1)).map z).sum = b l[i] + z l[i] := by
    rw [h.apply_getElem i hi, List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rw [List.formPerm_apply_getElem l hl i hi, ← h1]
  by_cases hi' : i + 1 < l.length
  · rw [h.apply_getElem _ (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt hi']
  · have h2 : i + 1 = l.length := by omega
    rw [h.apply_getElem _ (Nat.mod_lt _ (by omega))]
    simp [h2, hz]

/-- A finite plane map given by words has a rotation about its vertices for which every one-cycle
has a face potential. -/
theorem HasPlaneWords.exists_rotation [Fintype D] {τ : D → D} {base : D → K}
    (h : HasPlaneWords τ (fun _ => True) base) :
    ∃ σ : Perm D, (∀ d, base (σ d) = base d) ∧ (∀ d d', base d = base d' → σ.SameCycle d d') ∧
      HasFacePotentials σ τ := by
  classical
  obtain ⟨L, hL⟩ := h
  have hmem : ∀ d, d ∈ L (base d) := fun d => (hL.mem_iff _ _).2 ⟨trivial, rfl⟩
  have hb1 : ∀ d, base ((L (base d)).formPerm d) = base d := fun d =>
    ((hL.mem_iff _ _).1 (List.formPerm_apply_mem_of_mem (hmem d))).2
  have hb2 : ∀ d, base ((L (base d)).formPerm.symm d) = base d := fun d => by
    refine ((hL.mem_iff _ _).1 ?_).2
    rw [← List.formPerm_mem_iff_mem, Equiv.apply_symm_apply]
    exact hmem d
  let σ : Perm D :=
    { toFun := fun d => (L (base d)).formPerm d
      invFun := fun d => (L (base d)).formPerm.symm d
      left_inv := fun d => by
        show (L (base ((L (base d)).formPerm d))).formPerm.symm ((L (base d)).formPerm d) = d
        rw [hb1, Equiv.symm_apply_apply]
      right_inv := fun d => by
        show (L (base ((L (base d)).formPerm.symm d))).formPerm ((L (base d)).formPerm.symm d) = d
        rw [hb2, Equiv.apply_symm_apply] }
  have hσ : ∀ d, σ d = (L (base d)).formPerm d := fun _ => rfl
  refine ⟨σ, hb1, fun d d' hdd' => ?_, fun z hz => ?_⟩
  · refine sameCycle_of_agree (hL.nodup (base d)) (fun x hx => ?_) (hmem d) (hdd' ▸ hmem d')
    rw [hσ, ((hL.mem_iff _ _).1 hx).2]
  · have hsum : ∀ v, ((L v).map z).sum = 0 := by
      intro v
      have h1 := hz.2 (fun d => if base d = v then 1 else 0) fun d => by rw [hσ, hb1]
      simp only [ite_mul, one_mul, zero_mul] at h1
      rw [← Finset.sum_filter] at h1
      rw [← h1, ← List.sum_toFinset z (hL.nodup v)]
      refine Finset.sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
      simp [hL.mem_iff]
    obtain ⟨b, hb, hw⟩ := hL.exists_corner z hz.1 hsum
    have key : ∀ x, b (σ x) = b x + z x := fun x => by
      obtain ⟨s, hs⟩ := hw (base x)
      exact hs.apply_formPerm (hL.nodup _) (hsum _) (hmem x)
    refine ⟨fun d => -b d, fun d => ?_, fun d => ?_⟩
    · show -b (σ (τ d)) = -b d
      rw [key, hb d trivial, hz.1]
      ring
    · show z d = -b d - -b (τ d)
      rw [hb d trivial]
      ring

/-- **Planarity from words.** A finite multigraph is planar when its darts, based at the ends of
their edges, form a plane map for suitable orders around the vertices. -/
theorem isPlanar_of_hasPlaneWords {α β : Type*} {G : Graph α β} (hV : G.vertexSet.Finite)
    (hE : G.edgeSet.Finite) {base : ↥G.edgeSet × Bool → α}
    (hbase : ∀ e, G.IsLink e.1 (base (e, false)) (base (e, true)))
    (h : HasPlaneWords G.dartFlip (fun _ => True) base) : G.IsPlanar := by
  classical
  have : Fintype ↥G.edgeSet := hE.fintype
  obtain ⟨σ, h1, h2, h3⟩ := h.exists_rotation
  refine Graph.isPlanar_of_hasFacePotentials G hV (Equiv.refl _) σ G.dartFlip base (fun _ => rfl)
    (fun d => ?_) h1 h2 h3
  obtain ⟨e, c⟩ := d
  cases c
  · exact hbase e
  · exact (hbase e).symm

end FurtherNotions
