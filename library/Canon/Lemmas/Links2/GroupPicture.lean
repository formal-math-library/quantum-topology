import Canon.Lemmas.CombinatorialMap.DualPeriod
import Canon.Lemmas.CombinatorialMap.PureGauge
import Canon.Published2.GroupPicture

/-!
# The regions of a picture over a group presentation

If the relators of a presentation are trivial in a group, then the elements of the group label the
regions of every connected picture over the presentation.  Conversely, the word around a disc is
trivial in the group as soon as the regions have labels.
-/

namespace Published2.GroupPicture

open CombinatorialMapB Function

variable {ι D V E F G : Type*} [Finite D] [Group G]

/-- Whether a word has the value `1` does not depend on the letter with which it begins. -/
theorem lift_mk_eq_one_of_isRotated {ν : ι → G} {v w : List (ι × Bool)} (h : v ~r w)
    (hv : FreeGroup.lift ν (.mk v) = 1) : FreeGroup.lift ν (.mk w) = 1 := by
  obtain ⟨n, rfl⟩ := h
  rw [FreeGroup.lift_mk] at hv ⊢
  rw [List.map_rotate]
  exact List.prod_rotate_eq_one_of_prod_eq_one hv n

/-- The inverse word has the value `1` if the word has. -/
theorem lift_mk_invRev_eq_one {ν : ι → G} {w : List (ι × Bool)} (h : FreeGroup.lift ν (.mk w) = 1) :
    FreeGroup.lift ν (.mk (FreeGroup.invRev w)) = 1 := by
  rw [← FreeGroup.inv_mk, map_inv, h, inv_one]

/-- The value of a word is the product of the values of its letters. -/
theorem lift_mk_map {ν : ι → G} {X : Type*} (f : X → ι × Bool) (l : List X) :
    FreeGroup.lift ν (.mk (l.map f)) = (l.map fun x => FreeGroup.lift ν (.mk [f x])).prod := by
  simp [FreeGroup.lift_mk, Function.comp_def]

omit [Finite D] in
/-- The inverses of the values of `c` along the orbit of a permutation, multiplied in the order of
the orbit, against the values in the opposite order. -/
theorem prod_inv_iterate (e : Equiv.Perm D) (c : D → G) (x : D) (n : ℕ) :
    ((List.range n).map fun k => (c (e^[k] x))⁻¹).prod =
      ((List.range n).map fun k => c (e.symm^[k] (e.symm (e^[n] x)))).prod⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.prod_range_succ, ih, List.prod_range_succ', mul_inv_rev, iterate_succ_apply',
      e.symm_apply_apply]
    rfl

variable {M : CombinatorialMapB D V E F} {label : D → ι × Bool} {ν : ι → G}

omit [Group G] in
/-- A connected map on the sphere has a single component, of Euler characteristic two. -/
theorem componentEulerChar_eq_of_hasGenus {n : ℕ} (hM : M.HasGenus n) (c : M.Component) :
    M.componentEulerChar c = 2 - 2 * n := by
  have h : {d | M.component d = c} = Set.univ := Set.eq_univ_of_forall fun d => by
    induction c using Quotient.inductionOn' with | _ d'
    obtain ⟨s, hs, hd⟩ := hM.2.1 d' d
    exact Quotient.sound' ⟨⟨s, hs⟩, hd⟩
  simp only [componentEulerChar, h, Set.image_univ, M.vert_surjective.range_eq,
    M.edge_surjective.range_eq, M.face_surjective.range_eq, Set.ncard_univ, ← hM.2.2]

/-- The word around a disc, from the arc end `d` on. -/
theorem discWord_eq (d : D) : discWord M label d =
    ((List.range (minimalPeriod M.rot.symm d)).map fun k => label (M.rot.symm^[k] d) : List _) := by
  simp [discWord, periodicOrbit, Function.comp_def]

/-- The word around a disc, from any arc end on, has the value `1` if the relators have. -/
theorem IsPicture.prod_eq_one {R : Set (List (ι × Bool))} (h : IsPicture M label R)
    (hR : ∀ r ∈ R, FreeGroup.lift ν (.mk r) = 1) (d : D) :
    ((List.range (minimalPeriod M.rot.symm d)).map fun k =>
      FreeGroup.lift ν (.mk [label (M.rot.symm^[k] d)])).prod = 1 := by
  obtain ⟨r, hr, h1⟩ := h.exists_discWord_eq d
  rw [← lift_mk_map fun k => label (M.rot.symm^[k] d)]
  rw [discWord_eq, Cycle.coe_eq_coe, Cycle.coe_eq_coe] at h1
  obtain h1 | h1 := h1
  · exact lift_mk_eq_one_of_isRotated h1.symm (hR r hr)
  · exact lift_mk_eq_one_of_isRotated h1.symm (lift_mk_invRev_eq_one (hR r hr))

/-- If the relators are trivial in the group `G`, then the elements of `G` label the regions of
every connected picture. -/
theorem IsPicture.exists_isRegionLabelling {R : Set (List (ι × Bool))} (h : IsPicture M label R)
    (hM : M.HasGenus 0) (hR : ∀ r ∈ R, FreeGroup.lift ν (.mk r) = 1) :
    ∃ g : F → G, IsRegionLabelling M label ν g := by
  have hflip : ∀ d, FreeGroup.lift ν (.mk [label (M.flip d)]) =
      (FreeGroup.lift ν (.mk [label d]))⁻¹ := fun d => by
    rw [h.label_flip, ← map_inv, FreeGroup.inv_mk]
    rfl
  have hflat : M.dual.IsFlat fun d => FreeGroup.lift ν (.mk [label d]) := by
    have hpow (k : ℕ) (d : D) :
        ((M.dual.rot⁻¹ * M.dual.flip) ^ k) d = M.flip (M.rot^[k] (M.flip d)) := by
      have hinv : M.flip⁻¹ = M.flip := inv_eq_of_mul_eq_one_left (Equiv.ext M.flip_flip)
      rw [show M.dual.rot⁻¹ * M.dual.flip = M.flip * M.rot * M.flip⁻¹ by
        simp [CombinatorialMapB.dual, hinv], conj_pow, hinv, Equiv.Perm.iterate_eq_pow]
      rfl
    refine ⟨hflip, fun d n hn => ?_⟩
    rw [hpow] at hn
    replace hn : M.rot^[n] (M.flip d) = M.flip d := by
      rw [← M.flip_flip (M.rot^[n] (M.flip d)), hn]
    simp only [hpow, hflip]
    rw [prod_inv_iterate M.rot (fun d => FreeGroup.lift ν (.mk [label d])), hn, inv_eq_one]
    refine prod_map_range_iterate_eq_one M.rot.symm (fun d => FreeGroup.lift ν (.mk [label d])) _
      (minimalPeriod M.rot.symm (M.rot.symm (M.flip d))) ?_ ?_ ?_ (h.prod_eq_one hR _) n ?_
    · exact minimalPeriod_pos_of_mem_periodicPts (M.rot.symm.injective.mem_periodicPts _)
    · exact iterate_minimalPeriod
    · exact fun j hj h0 => not_isPeriodicPt_of_pos_of_lt_minimalPeriod h0.ne' hj
    · rw [← iterate_succ_apply, iterate_succ_apply']
      conv_lhs => rw [← hn]
      exact congrArg M.rot.symm (LeftInverse.iterate M.rot.symm_apply_apply n _)
  obtain ⟨g, hg⟩ := hflat.exists_potential hM.dual
  exact ⟨g, fun d => by rw [hg d]; exact (mul_inv_cancel_left _ _).symm⟩

/-- If the regions of a picture have labels, then the words around the discs have the value `1`. -/
theorem IsRegionLabelling.lift_eq_one {g : F → G} (h : IsRegionLabelling M label ν g) {d : D}
    {w : List (ι × Bool)} (hw : discWord M label d = w) : FreeGroup.lift ν (.mk w) = 1 := by
  have key (n : ℕ) : g (M.face (M.rot.symm^[n] d)) = g (M.face d) * FreeGroup.lift ν
      (.mk ((List.range n).map fun k => label (M.rot.symm^[k] d))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ← face_flip_eq, h, ih, lift_mk_map fun k => label (M.rot.symm^[k] d),
        lift_mk_map fun k => label (M.rot.symm^[k] d), List.prod_range_succ, mul_assoc]
  rw [discWord_eq, Cycle.coe_eq_coe] at hw
  refine lift_mk_eq_one_of_isRotated hw ?_
  have h3 := key (minimalPeriod M.rot.symm d)
  rwa [iterate_minimalPeriod, left_eq_mul] at h3

end Published2.GroupPicture
