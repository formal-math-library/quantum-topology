/-
The hull of a set of faces that lies in a disc.
-/
import Canon.Lemmas.LatticeConjectures.Surface.GaugeRegion
import Canon.Lemmas.LatticeConjectures.Surface.Tree

/-!
# The hull of a set of faces that lies in a disc

A set `S` of faces that lies in a disc has a hull `H`: a set of faces that contains `S`, leaves a
face of every component outside, has a connected complement in every component, and in which every
cycle modulo two on the edges is the boundary of a chain of faces of `H`. The complement of the
hull in a component is the exceptional region of the skeleton of `S`, or any region outside `S`
if there is none.

## Main results

* `LatticeConjectures.Surface.exists_hull`: the hull.
-/

namespace LatticeConjectures.Surface

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

/-- Two darts at vertices joined in a set of darts are in one component of the map. -/
theorem exists_mem_closure_of_joined {K : Set D} {a b : D}
    (h : Joined Γ K (Γ.vert a) (Γ.vert b)) :
    ∃ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, s a = b := by
  let C : D → Set D := fun d => {x | ∃ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, s d = x}
  have hC : ∀ t ∈ Subgroup.closure {Γ.rot, Γ.flip}, ∀ d, C (t d) = C d := fun t ht d =>
    Set.ext fun x => ⟨fun ⟨s, hs, hsx⟩ => ⟨s * t, mul_mem hs ht, hsx⟩,
      fun ⟨s, hs, hsx⟩ => ⟨s * t⁻¹, mul_mem hs (inv_mem ht), by simpa using hsx⟩⟩
  have hr : Γ.rot ∈ Subgroup.closure {Γ.rot, Γ.flip} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hf : Γ.flip ∈ Subgroup.closure {Γ.rot, Γ.flip} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have heq : C a = C b := corner_eq_of_joined (fun d => hC Γ.rot.symm (inv_mem hr) d)
    (fun d _ => hC (Γ.rot⁻¹ * Γ.flip) (mul_mem (inv_mem hr) hf) d) h
  exact (heq ▸ ⟨1, one_mem _, rfl⟩ : b ∈ C a)

/-- A cycle modulo two on a trivalent map is a flat labelling with values modulo two. -/
theorem isCrossingFlat_ofAdd_of_cycle [Fintype D] [DecidableEq V] (hΓ : Γ.IsTrivalent)
    {z : D → ZMod 2} (hz : ∀ d, z (Γ.flip d) = z d)
    (hzv : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), z d = 0) :
    IsCrossingFlat Γ fun d => Multiplicative.ofAdd (z d) := by
  classical
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [hz d, ← ofAdd_neg, ZMod.neg_eq_self_mod_two]
  · have hfil : Finset.univ.filter (fun x => Γ.vert x = Γ.vert d) =
        {d, Γ.rot (Γ.rot d), Γ.rot d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with h | h | h <;> simp [h]
      · rcases hx with rfl | rfl | rfl <;> simp [vert_rot_eq]
    have hsum := hzv (Γ.vert d)
    rw [hfil, Finset.sum_insert (by simp [(hΓ.rot_rot_ne d).symm, (hΓ.rot_ne d).symm]),
      Finset.sum_insert (by simp [hΓ.rot_rot_ne_rot d]), Finset.sum_singleton,
      ← add_assoc] at hsum
    rw [← ofAdd_add, ← ofAdd_add, hsum, ofAdd_zero]

/-- Let `X` be a set of corners that is a union of regions of `K`, of one region in each class
of `sd`, and `H` the faces off it. A cycle with sides in `H` and a potential that runs constant
along the faces of `H` bounds inside `H`. -/
theorem exists_chain_of_potential [Fintype D] [DecidableEq V] {K : Set D} {H : Set F}
    {X : D → Prop} (hKflip : ∀ d ∈ K, Γ.flip d ∈ K) (hK : Kills Γ K)
    (hXface : ∀ d, X (Γ.rot.symm (Γ.flip d)) ↔ X d)
    (hXacross : ∀ d ∉ K, (X (Γ.rot.symm d) ↔ X d)) (hmem : ∀ d, Γ.face d ∈ H ↔ ¬ X d)
    (sd : D → D) (hsdr : ∀ d, sd (Γ.rot.symm d) = sd d)
    (hsdφ : ∀ d, sd (Γ.rot.symm (Γ.flip d)) = sd d)
    (hXreg : ∀ d, X d → SameRegion Γ K (Γ.face (sd d)) (Γ.face d))
    {z ℓ : D → ZMod 2} (hz : ∀ d, z (Γ.flip d) = z d)
    (hzH : ∀ d, z d ≠ 0 → Γ.face d ∈ H ∨ Γ.face (Γ.flip d) ∈ H)
    (hzv : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), z d = 0)
    (hℓ : ∀ d, ℓ d = z d + ℓ (Γ.rot.symm d))
    (hℓface : ∀ d, ¬ X d → ℓ (Γ.rot.symm (Γ.flip d)) = ℓ d) :
    ∃ m : F → ZMod 2, (∀ p, p ∉ H → m p = 0) ∧
      ∀ d, z d = m (Γ.face d) + m (Γ.face (Γ.flip d)) := by
  classical
  have hmemH : ∀ p, p ∈ H ↔ ¬ X (Function.surjInv Γ.face_surjective p) := fun p => by
    conv_lhs => rw [← Function.surjInv_eq Γ.face_surjective p]
    exact hmem _
  let g : F → ZMod 2 := fun p =>
    if p ∈ H then ℓ (Function.surjInv Γ.face_surjective p) else 0
  have hg : ∀ d, g (Γ.face d) = if X d then 0 else ℓ d := fun d => by
    have h := apply_eq_of_sameCycle (f := Γ.rot⁻¹ * Γ.flip)
      (g := fun x => if X x then 0 else ℓ x)
      (fun x => by
        change (if X (Γ.rot.symm (Γ.flip x)) then 0 else ℓ (Γ.rot.symm (Γ.flip x))) = _
        by_cases hx : X x
        · simp [hx, (hXface x).2 hx]
        · simp [hx, mt (hXface x).1 hx, hℓface x hx])
      ((Γ.face_eq_iff _ d).1 (Function.surjInv_eq Γ.face_surjective (Γ.face d)))
    rw [← h]
    simp only [g, hmemH, ite_not]
  let z' : D → ZMod 2 := fun d => z d + (g (Γ.face d) + g (Γ.face (Γ.flip d)))
  have hz' : ∀ d, (X (Γ.rot.symm d) ↔ X d) → z' d = 0 := fun d h => by
    simp only [z', face_flip_eq Γ d]
    rw [hg, hg]
    simp only [h]
    by_cases hd : X d
    · have : z d = 0 := by
        by_contra hne
        rcases hzH d hne with h' | h'
        · exact (hmem d).1 h' hd
        · rw [face_flip_eq, hmem] at h'
          exact h' (h.2 hd)
      simp [hd, this]
    · rw [if_neg hd, if_neg hd, hℓ d, add_comm (z d) (ℓ (Γ.rot.symm d)),
        add_comm (ℓ (Γ.rot.symm d)) (z d), add_assoc (z d), CharTwo.add_self_eq_zero,
        add_zero, CharTwo.add_self_eq_zero]
  obtain ⟨T, hT⟩ := exists_fill hKflip hK z' (fun d => by
      simp only [z', hz, Γ.flip_flip, add_comm (g (Γ.face d))])
    (fun d hd => by_contra fun h => hd (hz' d (hXacross d h)))
    fun v => by
      simp only [z', face_flip_eq Γ, Finset.sum_add_distrib, hzv, zero_add]
      simp only [Finset.sum_filter]
      rw [← Equiv.sum_comp Γ.rot
        (fun d => if Γ.vert d = v then g (Γ.face (Γ.rot.symm d)) else 0)]
      simp only [vert_rot_eq, Equiv.symm_apply_apply, CharTwo.add_self_eq_zero]
  have hTX : ∀ d, X d → T (Γ.face d) = T (Γ.face (sd d)) := fun d hd => by
    refine (corner_eq_of_sameRegion (f := fun x => T (Γ.face x))
      (fun x => by simp only [face_rot_symm_flip]) (fun x hx => ?_) (hXreg d hd)).symm
    have h := hT x
    rw [hz' x (hXacross x hx)] at h
    rw [← face_flip_eq]
    exact (CharTwo.add_eq_zero.1 h).symm
  let c : F → ZMod 2 := fun p => T (Γ.face (sd (Function.surjInv Γ.face_surjective p)))
  have hc : ∀ d, c (Γ.face d) = T (Γ.face (sd d)) := fun d => by
    simp only [c, apply_eq_of_sameCycle (g := sd) hsdφ
      ((Γ.face_eq_iff _ d).1 (Function.surjInv_eq Γ.face_surjective (Γ.face d)))]
  refine ⟨fun p => g p + T p + c p, fun p hp => ?_, fun d => ?_⟩
  · obtain ⟨d, rfl⟩ := Γ.face_surjective p
    rw [hmem, not_not] at hp
    simp only [hg, hc, if_pos hp, zero_add, hTX d hp, CharTwo.add_self_eq_zero]
  · have h := hT d
    have hcc : c (Γ.face (Γ.flip d)) = c (Γ.face d) := by
      rw [face_flip_eq, hc, hc, hsdr]
    dsimp only
    rw [hcc, show g (Γ.face d) + T (Γ.face d) + c (Γ.face d) +
        (g (Γ.face (Γ.flip d)) + T (Γ.face (Γ.flip d)) + c (Γ.face d)) =
        g (Γ.face d) + g (Γ.face (Γ.flip d)) + (T (Γ.face d) + T (Γ.face (Γ.flip d))) +
          (c (Γ.face d) + c (Γ.face d)) by abel,
      h, CharTwo.add_self_eq_zero, add_zero]
    simp only [z']
    rw [show ∀ a b : ZMod 2, a + (b + a) = a + a + b from fun a b => by abel,
      CharTwo.add_self_eq_zero, zero_add]

/-- Where the edges off `K` do not leave a set `H` of faces, two faces of one region outside `H`
are linked outside `H`. -/
theorem linked_compl_of_sameRegion {K : Set D} {H : Set F}
    (hacross : ∀ x ∉ K, (Γ.face (Γ.flip x) ∈ H ↔ Γ.face x ∈ H)) {a b : D} (ha : Γ.face a ∉ H)
    (h : SameRegion Γ K (Γ.face a) (Γ.face b)) : Linked Γ Hᶜ (Γ.face a) (Γ.face b) := by
  have h' := corner_eq_of_sameRegion (f := fun x => Linked Γ Hᶜ (Γ.face a) (Γ.face x))
    (fun x => by simp only [face_rot_symm_flip]) (fun x hx => propext (by
      rw [← face_flip_eq Γ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact h.tail ⟨h.mem ha, fun h' => h.mem ha ((hacross x hx).2 h'), Γ.flip x, rfl,
          by rw [Γ.flip_flip]⟩
      · exact h.tail ⟨h.mem ha, fun h' => h.mem ha ((hacross x hx).1 h'), x, rfl, rfl⟩)) h
  exact h'.mp Relation.ReflTransGen.refl

/-- A set of faces that lies in a disc is contained in a set of faces that leaves a face of every
component outside, whose complement is connected in each component, and whose cycles modulo two
bound inside it. -/
theorem exists_hull [Fintype D] [DecidableEq V] (hΓ : Γ.IsTrivalent) {S : Set F}
    (hS : Γ.LiesInDisc S) :
    ∃ H : Set F, S ⊆ H ∧
      (∀ d, Γ.face d ∈ H → ∃ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, Γ.face (s d) ∉ H) ∧
      (∀ d, Γ.face d ∉ H → ∀ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, Γ.face (s d) ∉ H →
        Linked Γ Hᶜ (Γ.face d) (Γ.face (s d))) ∧
      ∀ z : D → ZMod 2, (∀ d, z (Γ.flip d) = z d) →
        (∀ d, z d ≠ 0 → Γ.face d ∈ H ∨ Γ.face (Γ.flip d) ∈ H) →
        (∀ v, ∑ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), z d = 0) →
        ∃ m : F → ZMod 2, (∀ p, p ∉ H → m p = 0) ∧
          ∀ d, z d = m (Γ.face d) + m (Γ.face (Γ.flip d)) := by
  classical
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv _ Multiplicative.ofAdd
  obtain ⟨⟨d₀, hd₀, hd₀S⟩, -⟩ := id hS
  obtain ⟨K, hKflip, hSK, hK, hspan⟩ := exists_kills_spanning hS
  have hL : ∀ c : {c : D → Multiplicative (ZMod 2) // IsCrossingFlat Γ c},
      ∃ L : D → Multiplicative (ZMod 2), (∀ d, L d = c.1 d * L (Γ.rot.symm d)) ∧
        ∀ d, d ∈ K → L (Γ.rot.symm (Γ.flip d)) = L d :=
    fun c => exists_cornerPotential hΓ (· ∈ K)
      (fun _ h => hK.exists_potential hKflip h) c.2
  choose L hLr hLK using hL
  have hjoin : ∀ d, Joined Γ K (Γ.vert d) (Γ.vert (Γ.flip d)) :=
    fun d => hspan Γ.flip (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) d
  let r : Setoid V := ⟨Joined Γ K, fun _ => Relation.ReflTransGen.refl, Joined.symm hKflip,
    fun h h' => Relation.ReflTransGen.trans h h'⟩
  let cls : D → Quotient r := fun d => Quotient.mk r (Γ.vert d)
  have hclsr : ∀ d, cls (Γ.rot.symm d) = cls d := fun d => by
    simp only [cls, vert_rot_symm_eq]
  have hclsφ : ∀ d, cls (Γ.rot.symm (Γ.flip d)) = cls d := fun d =>
    (hclsr _).trans (Quotient.sound (Joined.symm hKflip (hjoin d)))
  let J : D → Prop := fun e => ∃ c, L c (Γ.rot.symm (Γ.flip e)) ≠ L c e
  have hJS : ∀ e, J e → Γ.face e ∉ S := fun e ⟨c, hc⟩ he => hc (hLK c e (hSK e (Or.inl he)))
  -- a corner outside `S` in each component, exceptional if possible
  have hseed : ∀ q : Quotient r, ∃ e, cls e = q ∧ Γ.face e ∉ S ∧
      ((∃ e', J e' ∧ cls e' = q) → J e) := by
    intro q
    by_cases hq : ∃ e', J e' ∧ cls e' = q
    · obtain ⟨e, he, heq⟩ := hq
      exact ⟨e, heq, hJS e he, fun _ => he⟩
    · induction q using Quotient.inductionOn with
      | h v =>
        obtain ⟨d, rfl⟩ := Γ.vert_surjective v
        by_cases hd : Γ.face d ∈ S
        · obtain ⟨s, hs, hsd⟩ := hd₀S d hd
          exact ⟨d₀, Quotient.sound (hsd ▸ hspan s hs d₀), hd₀, fun h => absurd h hq⟩
        · exact ⟨d, rfl, hd, fun h => absurd h hq⟩
  choose seed hseed_cls hseedS hseedJ using hseed
  let X : D → Prop := fun d => SameRegion Γ K (Γ.face (seed (cls d))) (Γ.face d)
  have hXface : ∀ d, X (Γ.rot.symm (Γ.flip d)) ↔ X d := fun d => by
    simp only [X, hclsφ, face_rot_symm_flip]
  have hXacross : ∀ d ∉ K, (X (Γ.rot.symm d) ↔ X d) := fun d hd => by
    have h : SameRegion Γ K (Γ.face d) (Γ.face (Γ.rot.symm d)) :=
      Relation.EqvGen.rel _ _ ⟨d, hd, rfl, face_flip_eq Γ d⟩
    simp only [X, hclsr]
    exact ⟨fun h1 => h1.trans _ _ _ h.symm, fun h1 => h1.trans _ _ _ h⟩
  let H : Set F := {p | ¬ X (Function.surjInv Γ.face_surjective p)}
  have hmem : ∀ d, Γ.face d ∈ H ↔ ¬ X d := fun d => by
    have h := apply_eq_of_sameCycle (g := X) (fun x => propext (hXface x))
      ((Γ.face_eq_iff _ d).1 (Function.surjInv_eq Γ.face_surjective (Γ.face d)))
    change ¬ X _ ↔ _
    rw [h]
  have hXS : ∀ d, Γ.face d ∈ S → ¬ X d := fun d hd hX =>
    hseedS _ ((face_mem_iff_of_sameRegion hSK hX).2 hd)
  have hXseed : ∀ q, X (seed q) := fun q => by
    simp only [X, hseed_cls]
    exact Relation.EqvGen.refl _
  refine ⟨H, fun p hp => ?_, fun d _ => ?_, fun d hd s hs hsd => ?_, fun z hz hzH hzv => ?_⟩
  · obtain ⟨d, rfl⟩ := Γ.face_surjective p
    exact (hmem d).2 (hXS d hp)
  · obtain ⟨s, hs, hsd⟩ :=
      exists_mem_closure_of_joined (Quotient.exact (hseed_cls (cls d)).symm)
    exact ⟨s, hs, fun h => (hmem _).1 h (hsd ▸ hXseed _)⟩
  · rw [hmem, not_not] at hd hsd
    have hcls : cls (s d) = cls d := Quotient.sound (Joined.symm hKflip (hspan s hs d))
    have hreg : SameRegion Γ K (Γ.face d) (Γ.face (s d)) :=
      (hd.symm).trans _ _ _ (by rw [← hcls]; exact hsd)
    exact linked_compl_of_sameRegion (fun x hx => by
        rw [face_flip_eq Γ, hmem, hmem, hXacross x hx])
      (fun h => (hmem d).1 h hd) hreg
  · -- a cycle is a flat labelling with values modulo two
    have hflat := isCrossingFlat_ofAdd_of_cycle hΓ hz hzv
    refine exists_chain_of_potential hKflip hK hXface hXacross hmem (fun d => seed (cls d))
      (fun d => by simp only [hclsr]) (fun d => by simp only [hclsφ]) (fun d hd => hd) hz hzH hzv
      (ℓ := fun d => Multiplicative.toAdd (L ⟨_, hflat⟩ d))
      (fun d => congrArg Multiplicative.toAdd (hLr ⟨_, hflat⟩ d)) fun d hd => ?_
    refine congrArg Multiplicative.toAdd ?_
    by_contra h
    obtain ⟨c, hc⟩ := hseedJ (cls d) ⟨d, ⟨_, h⟩, rfl⟩
    exact hd (sameRegion_of_defects hKflip hK c.2 (hLr c) (hLK c) hflat (hLr _) (hLK _) hc h
      hjoin (Quotient.exact (hseed_cls (cls d))))

end LatticeConjectures.Surface
