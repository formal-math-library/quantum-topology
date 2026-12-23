import Canon.Lemmas.TopManifold.BoundaryGluing
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Topology.ClosedMapHausdorff
import Canon.Published2.CappedSurface

/-!
# The topology of a capped surface

First facts about the surface `Published2.CappedSurface ψ`, which is made of a surface and of a disc
for each of its boundary circles.

## Main results

* `Published2.CappedSurface.isClosedEmbedding_inclusion`: the surface is a closed subspace.
* `Published2.CappedSurface.exists_homeomorph`: a Hausdorff space covered by a closed copy of the
  surface and by discs that meet it and each other only in the boundary circles is the capped
  surface.
* `Published2.CappedSurface.isClosedManifold`: capping all boundary circles of a compact surface
  gives a closed surface.
-/

namespace Published2.CappedSurface

open Metric Set Function Topology

variable {A S : Type*} [TopologicalSpace S] (ψ : A → C(Circle, S))

/-- The disc that is glued on along the circle `ψ a`, as a map into the capped surface. -/
def disc (a : A) : C(closedBall (0 : ℂ) 1, CappedSurface ψ) where
  toFun z := Quot.mk _ (.inr ⟨a, z⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)

variable {ψ}

/-- On its boundary the disc is the circle `ψ a`. -/
theorem disc_circle (a : A) (z : Circle) (hz : (z : ℂ) ∈ closedBall (0 : ℂ) 1) :
    disc ψ a ⟨z, hz⟩ = inclusion ψ (ψ a z) :=
  (Quot.sound ⟨a, z, rfl, rfl⟩).symm

/-- A point of a disc on the unit circle lies on the surface. -/
theorem disc_of_norm_eq_one (a : A) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    disc ψ a z = inclusion ψ (ψ a ⟨z, mem_sphere_zero_iff_norm.2 hz⟩) :=
  disc_circle a ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ z.2

variable (ψ) in
/-- The capped surface carries the quotient topology of the disjoint union of the surface and the
discs. -/
theorem isQuotientMap_sumElim : IsQuotientMap
    (Sum.elim (inclusion ψ) fun p : (_ : A) × closedBall (0 : ℂ) 1 => disc ψ p.1 p.2) := by
  have h : (Sum.elim (inclusion ψ) fun p : (_ : A) × closedBall (0 : ℂ) 1 => disc ψ p.1 p.2) =
      Quot.mk _ := funext fun x => by rcases x with x | p <;> rfl
  rw [h]
  exact isQuotientMap_quot_mk

/-- The capped surface consists of the surface and the discs. -/
theorem exists_eq (p : CappedSurface ψ) : (∃ x, p = inclusion ψ x) ∨ ∃ a z, p = disc ψ a z := by
  obtain ⟨x | ⟨a, z⟩, rfl⟩ := Quot.exists_rep p
  exacts [.inl ⟨x, rfl⟩, .inr ⟨a, z, rfl⟩]

open Classical in
/-- Moves the boundary points of the discs to the surface. -/
private noncomputable def retract (ψ : A → C(Circle, S)) :
    S ⊕ (_ : A) × closedBall (0 : ℂ) 1 → S ⊕ (_ : A) × closedBall (0 : ℂ) 1
  | .inl x => .inl x
  | .inr ⟨a, z⟩ => if h : ‖(z : ℂ)‖ = 1 then .inl (ψ a ⟨z, mem_sphere_zero_iff_norm.2 h⟩)
      else .inr ⟨a, z⟩

/-- The same, on the capped surface. -/
private noncomputable def retractLift (ψ : A → C(Circle, S)) :
    CappedSurface ψ → S ⊕ (_ : A) × closedBall (0 : ℂ) 1 :=
  Quot.lift (retract ψ) (by
    rintro _ _ ⟨a, z, rfl, rfl⟩
    simp only [retract]
    rw [dif_pos z.norm_coe]
    rfl)

/-- The inclusion of the surface is injective. -/
theorem injective_inclusion : Injective (inclusion ψ) := fun x y h =>
  Sum.inl.inj (congrArg (retractLift ψ) h : retract ψ (.inl x) = retract ψ (.inl y))

/-- A point of a disc lies on the surface exactly when it is a point of the boundary circle, at its
place. -/
theorem inclusion_eq_disc_iff {x : S} {a : A} {z : closedBall (0 : ℂ) 1} :
    inclusion ψ x = disc ψ a z ↔
      ∃ h : ‖(z : ℂ)‖ = 1, x = ψ a ⟨z, mem_sphere_zero_iff_norm.2 h⟩ := by
  constructor
  · intro h
    have h' : retract ψ (.inl x) = retract ψ (.inr ⟨a, z⟩) := congrArg (retractLift ψ) h
    by_cases hz : ‖(z : ℂ)‖ = 1
    · simp only [retract, hz, dif_pos] at h'
      exact ⟨hz, Sum.inl.inj h'⟩
    · simp [retract, hz] at h'
  · rintro ⟨h, rfl⟩
    exact (disc_of_norm_eq_one a z h).symm

/-- Points inside the discs are different from each other. -/
theorem disc_eq_disc_iff {a b : A} {z w : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    disc ψ a z = disc ψ b w ↔ a = b ∧ z = w := by
  constructor
  · intro h
    have h' : retract ψ (.inr ⟨a, z⟩) = retract ψ (.inr ⟨b, w⟩) := congrArg (retractLift ψ) h
    by_cases hw : ‖(w : ℂ)‖ = 1
    · simp [retract, hw, hz.ne] at h'
    · simp only [retract, hz.ne, hw, dif_neg, not_false_eq_true] at h'
      have := Sum.inr.inj h'
      simp only [Sigma.mk.injEq, heq_eq_eq] at this
      exact this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The surface is a closed subspace of the capped surface. -/
theorem isClosedEmbedding_inclusion : IsClosedEmbedding (inclusion ψ) := by
  refine .of_continuous_injective_isClosedMap (map_continuous _) injective_inclusion fun C hC => ?_
  rw [← (isQuotientMap_sumElim ψ).isClosed_preimage, isClosed_sum_iff]
  constructor
  · convert hC
    ext x
    exact injective_inclusion.mem_set_image
  · rw [isClosed_sigma_iff]
    intro a
    have h : {z : closedBall (0 : ℂ) 1 | disc ψ a z ∈ inclusion ψ '' C} =
        (fun z : Circle => (⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩ :
          closedBall (0 : ℂ) 1)) '' (ψ a ⁻¹' C) := by
      ext z
      constructor
      · rintro ⟨x, hx, hxz⟩
        obtain ⟨h1, rfl⟩ := inclusion_eq_disc_iff.1 hxz
        exact ⟨⟨z, _⟩, hx, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨_, hu, (disc_circle a u _).symm⟩
    change IsClosed {z : closedBall (0 : ℂ) 1 | disc ψ a z ∈ inclusion ψ '' C}
    rw [h]
    exact ((hC.preimage (map_continuous (ψ a))).isCompact.image (by fun_prop)).isClosed

/-- The open discs are disjoint open subspaces of the capped surface. -/
theorem isOpenEmbedding_openDiscs : IsOpenEmbedding fun p : (_ : A) × ball (0 : ℂ) 1 =>
    disc ψ p.1 ⟨p.2, ball_subset_closedBall p.2.2⟩ := by
  refine .of_continuous_injective_isOpenMap
    (continuous_sigma fun a => (map_continuous (disc ψ a)).comp (by fun_prop)) ?_ fun U hU => ?_
  · rintro ⟨a, z⟩ ⟨b, w⟩ h
    obtain ⟨rfl, h'⟩ := (disc_eq_disc_iff (mem_ball_zero_iff.1 z.2)).1 h
    exact congrArg (Sigma.mk a) (Subtype.ext (Subtype.mk.inj h'))
  · rw [← (isQuotientMap_sumElim ψ).isOpen_preimage, isOpen_sum_iff]
    constructor
    · convert isOpen_empty
      refine eq_empty_of_forall_notMem fun x => ?_
      rintro ⟨⟨a, z⟩, -, h⟩
      obtain ⟨h1, -⟩ := inclusion_eq_disc_iff.1 h.symm
      exact (mem_ball_zero_iff.1 z.2).ne h1
    · rw [isOpen_sigma_iff]
      intro a
      obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hU.preimage (continuous_sigmaMk (i := a)))
      have h : {z : closedBall (0 : ℂ) 1 | disc ψ a z ∈ (fun p : (_ : A) × ball (0 : ℂ) 1 =>
          disc ψ p.1 ⟨p.2, ball_subset_closedBall p.2.2⟩) '' U} =
          Subtype.val ⁻¹' (V ∩ ball (0 : ℂ) 1) := by
        ext z
        constructor
        · rintro ⟨⟨b, w⟩, hw, h⟩
          obtain ⟨rfl, rfl⟩ := (disc_eq_disc_iff (mem_ball_zero_iff.1 w.2)).1 h
          exact ⟨(Set.ext_iff.1 hVU w).2 hw, w.2⟩
        · rintro ⟨hz, hz1⟩
          exact ⟨⟨a, ⟨z, hz1⟩⟩, (Set.ext_iff.1 hVU ⟨z, hz1⟩).1 hz, rfl⟩
      change IsOpen {z : closedBall (0 : ℂ) 1 | disc ψ a z ∈ (fun p : (_ : A) × ball (0 : ℂ) 1 =>
        disc ψ p.1 ⟨p.2, ball_subset_closedBall p.2.2⟩) '' U}
      rw [h]
      exact (hV.inter isOpen_ball).preimage continuous_subtype_val

/-- The open discs are what the capping adds to the surface. -/
theorem range_openDiscs : range (fun p : (_ : A) × ball (0 : ℂ) 1 =>
    disc ψ p.1 ⟨p.2, ball_subset_closedBall p.2.2⟩) = (range (inclusion ψ))ᶜ := by
  ext p
  constructor
  · rintro ⟨⟨a, z⟩, rfl⟩ ⟨x, h⟩
    exact (mem_ball_zero_iff.1 z.2).ne (inclusion_eq_disc_iff.1 h).1
  · intro hp
    rcases exists_eq p with ⟨x, rfl⟩ | ⟨a, z, rfl⟩
    · exact (hp ⟨x, rfl⟩).elim
    · refine ⟨⟨a, ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) ?_)⟩⟩, rfl⟩
      exact fun h => hp ⟨_, (disc_of_norm_eq_one a z h).symm⟩

/-- The capped surface of a compact surface with finitely many discs is compact. -/
theorem compactSpace [CompactSpace S] [Finite A] : CompactSpace (CappedSurface ψ) :=
  inferInstanceAs (CompactSpace (Quot _))

/-- The discs are closed maps. -/
theorem isClosedMap_disc [T2Space S] (a : A) : IsClosedMap (disc ψ a) := by
  intro C hC
  set K : Set S := ψ a '' {u : Circle | (⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ :
    closedBall (0 : ℂ) 1) ∈ C} with hK
  have hKc : IsClosed K := by
    refine (IsClosed.isCompact ?_).image (map_continuous _) |>.isClosed
    exact hC.preimage (by fun_prop)
  have hdisc : disc ψ a '' C = inclusion ψ '' K ∪ disc ψ a '' C := by
    refine (union_eq_self_of_subset_left ?_).symm
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, hu, disc_circle a u _⟩
  rw [← (isQuotientMap_sumElim ψ).isClosed_preimage, isClosed_sum_iff]
  constructor
  · convert hKc
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨h1, rfl⟩ := inclusion_eq_disc_iff.1 (Eq.symm hzx)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, hz, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, disc_circle a u _⟩
  · rw [isClosed_sigma_iff]
    intro b
    have h : {z : closedBall (0 : ℂ) 1 | disc ψ b z ∈ disc ψ a '' C} =
        {z | disc ψ b z ∈ inclusion ψ '' K} ∪ {z | a = b ∧ z ∈ C} := by
      ext z
      constructor
      · rintro ⟨w, hw, hwz⟩
        by_cases h1 : ‖(w : ℂ)‖ < 1
        · obtain ⟨rfl, rfl⟩ := (disc_eq_disc_iff h1).1 hwz
          exact .inr ⟨rfl, hw⟩
        · have h1' : ‖(w : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 w.2) (not_lt.1 h1)
          refine .inl ⟨_, ⟨⟨w, mem_sphere_zero_iff_norm.2 h1'⟩, hw, rfl⟩, ?_⟩
          rw [← hwz, disc_of_norm_eq_one a w h1']
      · rintro (h' | ⟨rfl, hz⟩)
        · change disc ψ b z ∈ disc ψ a '' C
          rw [hdisc]
          exact .inl h'
        · exact ⟨z, hz, rfl⟩
    change IsClosed {z : closedBall (0 : ℂ) 1 | disc ψ b z ∈ disc ψ a '' C}
    rw [h]
    refine .union ((isClosedEmbedding_inclusion.isClosedMap _ hKc).preimage (map_continuous _)) ?_
    by_cases hab : a = b
    · simpa [hab] using hC
    · simp [hab]

/-- The capped surface of a compact Hausdorff surface with finitely many discs is Hausdorff. -/
theorem t2Space [CompactSpace S] [T2Space S] [Finite A] : T2Space (CappedSurface ψ) := by
  have hf : IsClosedMap
      (Sum.elim (inclusion ψ) fun p : (_ : A) × closedBall (0 : ℂ) 1 => disc ψ p.1 p.2) := by
    refine isClosedEmbedding_inclusion.isClosedMap.sumElim fun C hC => ?_
    have h : (fun p : (_ : A) × closedBall (0 : ℂ) 1 => disc ψ p.1 p.2) '' C =
        ⋃ a, disc ψ a '' {z | (⟨a, z⟩ : (_ : A) × closedBall (0 : ℂ) 1) ∈ C} := by
      ext p
      simp only [mem_image, Sigma.exists, mem_iUnion, mem_ofPred_eq]
    rw [h]
    exact isClosed_iUnion_of_finite fun a => isClosedMap_disc a _ (hC.preimage continuous_sigmaMk)
  have hs := (isQuotientMap_sumElim ψ).surjective
  refine Topology.t2Space_of_isClosedMap hf hs fun p => ?_
  obtain ⟨x, rfl⟩ := hs p
  refine IsClosed.preimage (isQuotientMap_sumElim ψ).continuous ?_
  simpa using hf {x} isClosed_singleton

/-- **Recognition.** Let a Hausdorff space `X` be covered by a closed copy `j` of the surface and by
finitely many discs `d a` that are glued to it along the circles `ψ a` and are injective and
disjoint from each other and from the surface inside. Then `X` is the capped surface. -/
theorem exists_homeomorph [Finite A] {X : Type*} [TopologicalSpace X] [T2Space X] {j : S → X}
    (hj : IsClosedEmbedding j) (d : A → C(closedBall (0 : ℂ) 1, X))
    (hd : ∀ a (z : Circle), d a ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩ = j (ψ a z))
    (hinj : ∀ a b (z w : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → d a z = d b w → a = b ∧ z = w)
    (hdisj : ∀ a (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → d a z ∉ range j)
    (hcov : ∀ x, x ∈ range j ∨ ∃ a, x ∈ range (d a)) :
    ∃ e : CappedSurface ψ ≃ₜ X, (∀ x, e (inclusion ψ x) = j x) ∧ ∀ a z, e (disc ψ a z) = d a z := by
  set F : S ⊕ (_ : A) × closedBall (0 : ℂ) 1 → X := Sum.elim j fun p => d p.1 p.2
  have hFq : IsQuotientMap F := by
    have hc : Continuous fun p : (_ : A) × closedBall (0 : ℂ) 1 => d p.1 p.2 :=
      continuous_sigma fun a => map_continuous (d a)
    refine (hj.isClosedMap.sumElim hc.isClosedMap).isQuotientMap (hj.continuous.sumElim hc) ?_
    intro x
    rcases hcov x with ⟨s, rfl⟩ | ⟨a, z, rfl⟩
    exacts [⟨.inl s, rfl⟩, ⟨.inr ⟨a, z⟩, rfl⟩]
  let f : CappedSurface ψ → X := Quot.lift F (by
    rintro _ _ ⟨a, z, rfl, rfl⟩
    exact (hd a z).symm)
  have hfj : ∀ x, f (inclusion ψ x) = j x := fun _ => rfl
  have hfd : ∀ a z, f (disc ψ a z) = d a z := fun _ _ => rfl
  have hfc : Continuous f := continuous_quot_lift _ hFq.continuous
  have key : ∀ x a z, j x = d a z → inclusion ψ x = disc ψ a z := fun x a z h => by
    by_cases h1 : ‖(z : ℂ)‖ < 1
    · exact (hdisj a z h1 ⟨x, h⟩).elim
    · have h1' : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 h1)
      rw [disc_of_norm_eq_one a z h1']
      exact congrArg _ (hj.injective (h.trans (hd a ⟨z, mem_sphere_zero_iff_norm.2 h1'⟩)))
  have hfi : Injective f := by
    intro p q hpq
    rcases exists_eq p with ⟨x, rfl⟩ | ⟨a, z, rfl⟩ <;> rcases exists_eq q with ⟨y, rfl⟩ | ⟨b, w, rfl⟩
    · exact congrArg _ (hj.injective hpq)
    · exact key _ _ _ hpq
    · exact (key _ _ _ (Eq.symm hpq)).symm
    · by_cases h1 : ‖(z : ℂ)‖ < 1
      · obtain ⟨rfl, rfl⟩ := hinj a b z w h1 hpq
        rfl
      · have h1' : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 h1)
        rw [disc_of_norm_eq_one a z h1'] at hpq ⊢
        exact key _ _ _ hpq
  have hfh : IsHomeomorph f := by
    rw [isHomeomorph_iff_isQuotientMap_injective]
    exact ⟨IsQuotientMap.of_comp continuous_quot_mk hfc hFq, hfi⟩
  exact ⟨hfh.homeomorph, hfj, hfd⟩

/-- If the circles `ψ a` have no double points and do not meet each other, the discs together form a
closed subspace of the capped surface. -/
theorem isClosedEmbedding_discs [T2Space S] [Finite A]
    (hψ : Injective fun p : (_ : A) × Circle => ψ p.1 p.2) :
    IsClosedEmbedding fun p : (_ : A) × closedBall (0 : ℂ) 1 => disc ψ p.1 p.2 := by
  refine .of_continuous_injective_isClosedMap (continuous_sigma fun a => map_continuous (disc ψ a))
    ?_ fun C hC => ?_
  · rintro ⟨a, z⟩ ⟨b, w⟩ h
    change disc ψ a z = disc ψ b w at h
    by_cases hz : ‖(z : ℂ)‖ < 1
    · obtain ⟨rfl, rfl⟩ := (disc_eq_disc_iff hz).1 h
      rfl
    by_cases hw : ‖(w : ℂ)‖ < 1
    · obtain ⟨rfl, rfl⟩ := (disc_eq_disc_iff hw).1 h.symm
      rfl
    have hz1 : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 hz)
    have hw1 : ‖(w : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 w.2) (not_lt.1 hw)
    rw [disc_of_norm_eq_one a z hz1, disc_of_norm_eq_one b w hw1] at h
    have h' := hψ (a₁ := ⟨a, ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩⟩)
      (a₂ := ⟨b, ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩⟩) (injective_inclusion h)
    obtain ⟨rfl, h2⟩ :=
      Prod.mk.inj (congrArg (fun p : (_ : A) × Circle => (p.1, (p.2 : ℂ))) h')
    exact congrArg (Sigma.mk a) (Subtype.ext h2)
  · have h : (fun p : (_ : A) × closedBall (0 : ℂ) 1 => disc ψ p.1 p.2) '' C =
        ⋃ a, disc ψ a '' {z | (⟨a, z⟩ : (_ : A) × closedBall (0 : ℂ) 1) ∈ C} := by
      ext p
      simp only [mem_image, Sigma.exists, mem_iUnion, mem_ofPred_eq]
    rw [h]
    exact isClosed_iUnion_of_finite fun a => isClosedMap_disc a _ (hC.preimage continuous_sigmaMk)

/-- **Capping all boundary circles closes the surface.** If the circles `ψ a` parametrise the
boundary of the compact surface `S`, the capped surface is a closed surface. -/
theorem isClosedManifold [CompactSpace S] [Finite A]
    (hS : TopManifold.IsTopologicalManifold 2 S)
    (hψ : Injective fun p : (_ : A) × Circle => ψ p.1 p.2)
    (hbd : range (fun p : (_ : A) × Circle => ψ p.1 p.2) = TopManifold.boundary 2 S) :
    TopManifold.IsClosedManifold 2 (CappedSurface ψ) := by
  have : T2Space S := hS.t2Space
  have : CompactSpace (CappedSurface ψ) := compactSpace
  have : T2Space (CappedSurface ψ) := t2Space
  refine TopManifold.isClosedManifold_of_compactSpace fun p => ?_
  have hj : IsClosedEmbedding (inclusion ψ) := isClosedEmbedding_inclusion
  have hd := isClosedEmbedding_discs hψ
  have hmem : ∀ x, inclusion ψ x ∈ range (fun p : (_ : A) × closedBall (0 : ℂ) 1 => disc ψ p.1 p.2)
      ↔ x ∈ TopManifold.boundary 2 S := by
    intro x
    rw [← hbd]
    constructor
    · rintro ⟨⟨a, z⟩, h⟩
      obtain ⟨h1, rfl⟩ := inclusion_eq_disc_iff.1 h.symm
      exact ⟨⟨a, _⟩, rfl⟩
    · rintro ⟨⟨a, z⟩, rfl⟩
      exact ⟨⟨a, ⟨z, _⟩⟩, disc_circle a z (mem_closedBall_zero_iff.2 z.norm_coe.le)⟩
  have hmem' : ∀ a z, disc ψ a z ∈ range (inclusion ψ) ↔
      z ∈ TopManifold.boundary 2 (closedBall (0 : ℂ) 1) := by
    intro a z
    rw [TopManifold.boundary_complexClosedBall]
    constructor
    · rintro ⟨x, h⟩
      exact (inclusion_eq_disc_iff.1 h).1
    · intro h
      exact ⟨_, (disc_of_norm_eq_one a z h).symm⟩
  refine TopManifold.exists_chart_of_isClosed_union hj.isClosed_range hd.isClosed_range ?_ ?_ ?_ ?_
    ?_ p
  · refine eq_univ_of_forall fun q => ?_
    rcases exists_eq q with ⟨x, rfl⟩ | ⟨a, z, rfl⟩
    exacts [.inl ⟨x, rfl⟩, .inr ⟨⟨a, z⟩, rfl⟩]
  · exact (hS.of_homeomorph hj.toHomeomorph).exists_halfSpace_chart
  · intro y
    obtain ⟨Φ, hΦ⟩ := Sigma.exists_chart (ι := A)
      TopManifold.isTopologicalManifold_complexClosedBall.exists_halfSpace_chart
      (hd.toHomeomorph.symm y)
    exact ⟨hd.toHomeomorph.symm.toOpenPartialHomeomorph.trans Φ, by simpa using hΦ⟩
  · ext ⟨_, x, rfl⟩
    exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      hj.toHomeomorph.isOpenEmbedding x).trans (hmem x).symm
  · ext ⟨_, ⟨a, z⟩, rfl⟩
    exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      hd.toHomeomorph.isOpenEmbedding ⟨a, z⟩).trans
        ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
          (IsOpenEmbedding.sigmaMk (σ := fun _ : A => closedBall (0 : ℂ) 1)) z).trans
            (hmem' a z).symm)

end Published2.CappedSurface
