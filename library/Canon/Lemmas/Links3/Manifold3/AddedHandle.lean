/-
Closed 3-manifolds with a handle added, and the sphere that removes the handle again.
-/
import Canon.Lemmas.Links3.Manifold3.CylinderCut
import Canon.Lemmas.Topology.GluedSpaceOpen
import Canon.Published3.Manifold3.SphereReduction

/-!
# Adding a handle to a 3-manifold

Two disjoint balls in a 3-manifold `N` are replaced by a tube `S² × ℝ` which connects their
boundaries.  Surgery along the middle sphere of the tube gives `N` back.

## Main results

* `Published3.exists_isSphereSurgeryMap_of_balls`.
-/

open Metric Set Topology

namespace Published3

/-- The distance from the origin in two copies of `ℝ³`. -/
private noncomputable def radius : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) → ℝ :=
  Sum.elim norm norm

private theorem continuous_radius : Continuous radius := continuous_norm.sumElim continuous_norm

/-- The height in the cylinder is the distance from the origin, up to sign. -/
private theorem radius_cylinderToBalls (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    radius (cylinderToBalls p) = |p.2| := by
  unfold cylinderToBalls
  split_ifs <;> simp [radius, norm_smul]

private theorem radius_eq_zero {v : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)} :
    radius v = 0 ↔ v = .inl 0 ∨ v = .inr 0 := by
  rcases v with v | v <;> simp [radius]

/-- Every point off the two origins comes from the cylinder. -/
private theorem exists_cylinderToBalls_eq {v : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)}
    (hv : radius v ≠ 0) : ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ, p.2 ≠ 0 ∧
      cylinderToBalls p = v :=
  image_cylinderToBalls.superset (mt radius_eq_zero.2 hv)

/-- The charts of an open subspace are charts of the space. -/
private theorem exists_chart_apply {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] {j : X → Y} (hj : IsOpenEmbedding j) {x : X}
    {φ : OpenPartialHomeomorph X E} (hφ : x ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph Y E, j x ∈ ψ.source := by
  have : Nonempty X := ⟨x⟩
  refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans φ, ⟨x, trivial, rfl⟩, ?_⟩
  have h : (hj.toOpenPartialHomeomorph j).symm (j x) = x :=
    (hj.toOpenPartialHomeomorph j).left_inv (mem_univ x)
  exact (congrArg (· ∈ φ.source) h).mpr hφ

/-- A 3-manifold with two disjoint balls comes by surgery along one sphere from a 3-manifold with a
handle more, which is closed if the given one is. -/
theorem exists_isSphereSurgeryMap_of_balls {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N]
    (hN : ∀ y : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source)
    {β : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) → N} (hβ : IsOpenEmbedding β) :
    ∃ (M : Type) (_ : TopologicalSpace M)
      (c : Unit → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) (f : M → N),
      CompactSpace M ∧ T2Space M ∧
      (∀ y : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source) ∧
      IsSphereSurgeryMap c f := by
  let A : Set N := {β (.inl 0), β (.inr 0)}ᶜ
  have hA : IsOpen A := (toFinite _).isClosed.isOpen_compl
  have hmem : ∀ v, β v ∈ A ↔ radius v ≠ 0 := fun v => by
    simp [A, hβ.injective.eq_iff, radius_eq_zero]
  let W : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := {p | p.2 ≠ 0}
  let a : W → A := fun p => ⟨β (cylinderToBalls p), (hmem _).2 (by
    rw [radius_cylinderToBalls]
    exact abs_ne_zero.2 p.2)⟩
  have ha : IsOpenEmbedding a := .of_comp _ hA.isOpenEmbedding_subtypeVal
    (hβ.comp isOpenEmbedding_domRestrict_cylinderToBalls)
  have hW : IsOpenEmbedding (Subtype.val : W → _) :=
    (isOpen_ne_fun continuous_snd continuous_const).isOpenEmbedding_subtypeVal
  have hseam : ∀ p (hp : p ∈ W),
      GluedSpace.inr a Subtype.val p = GluedSpace.inl a _ (a ⟨p, hp⟩) := fun p hp =>
    (GluedSpace.inl_seam (b := (Subtype.val : W → _)) ⟨p, hp⟩).symm
  have hl := GluedSpace.isOpenEmbedding_inl_of_isOpen ha hW
  have hr := GluedSpace.isOpenEmbedding_inr_of_isOpen ha hW
  let f : GluedSpace a (Subtype.val : W → _) → N :=
    GluedSpace.desc Subtype.val (β ∘ cylinderToBalls) fun _ => rfl
  refine ⟨GluedSpace a (Subtype.val : W → _), inferInstance,
    fun _ => GluedSpace.inr a Subtype.val, f, isCompact_univ_iff.1 ?_, ?_, ?_, ?_⟩
  · have h₁ : IsCompact (Subtype.val ⁻¹' (β '' {v | radius v < 1})ᶜ : Set A) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2]
      · exact (hβ.isOpenMap _
          (isOpen_lt continuous_radius continuous_const)).isClosed_compl.isCompact
      · refine compl_subset_compl.2 ?_
        rintro - (rfl | rfl)
        exacts [⟨_, by simp [radius], rfl⟩, ⟨_, by simp [radius], rfl⟩]
    refine ((h₁.image hl.continuous).union ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ))
      (b := 1))).image hr.continuous)).of_isClosed_subset isClosed_univ fun y _ => ?_
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · by_cases hx : x.1 ∈ β '' {v | radius v < 1}
      · obtain ⟨v, hv, hvx⟩ := hx
        obtain ⟨p, hp, rfl⟩ := exists_cylinderToBalls_eq ((hmem v).1 (hvx ▸ x.2))
        obtain rfl : a ⟨p, hp⟩ = x := Subtype.ext hvx
        rw [mem_ofPred_eq, radius_cylinderToBalls, abs_lt] at hv
        exact .inr ⟨p, ⟨trivial, hv.1.le, hv.2.le⟩, hseam p hp⟩
      · exact .inl ⟨x, hx, rfl⟩
    · by_cases hp : |p.2| ≤ 1
      · exact .inr ⟨p, ⟨trivial, abs_le.1 hp⟩, rfl⟩
      · have hp0 : p.2 ≠ 0 := fun h => hp (by simp [h])
        refine .inl ⟨a ⟨p, hp0⟩, ?_, (hseam p hp0).symm⟩
        rintro ⟨v, hv, hvp⟩
        obtain rfl := hβ.injective hvp
        rw [mem_ofPred_eq, radius_cylinderToBalls] at hv
        exact hp hv.le
  · refine GluedSpace.t2Space_of_isOpen ha hW fun x hx z hz =>
      ⟨Subtype.val ⁻¹' (β '' {v | radius v ≤ 1 / 2})ᶜ, {p | |p.2| < 1 / 2}, ?_,
        isOpen_lt (by fun_prop) continuous_const, ?_, ?_, fun y hy hy' => hy ⟨_, ?_, rfl⟩⟩
    · have h : {v | radius v ≤ 1 / 2} = Sum.inl '' closedBall 0 (1 / 2) ∪
          Sum.inr '' closedBall 0 (1 / 2) := by
        ext v
        rcases v with v | v <;> simp [radius]
      have hK : IsCompact {v | radius v ≤ 1 / 2} := h ▸ ((isCompact_closedBall _ _).image
        continuous_inl).union ((isCompact_closedBall _ _).image continuous_inr)
      exact (hK.image hβ.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val
    · rintro ⟨v, -, hvx⟩
      obtain ⟨p, hp, rfl⟩ := exists_cylinderToBalls_eq ((hmem v).1 (hvx ▸ x.2))
      exact hx ⟨⟨p, hp⟩, Subtype.ext hvx⟩
    · have hz0 : z.2 = 0 := not_not.1 fun h => hz ⟨⟨z, h⟩, rfl⟩
      simp [hz0]
    · rw [mem_ofPred_eq, radius_cylinderToBalls]
      exact (show |y.1.2| < 1 / 2 from hy').le
  · intro y
    rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨φ, hφ⟩ := hN x
      have : Nonempty A := ⟨x⟩
      exact exists_chart_apply hl (φ :=
        (hA.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans φ) ⟨trivial, hφ⟩
    · let e : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        .ofFinrankEq (by simp)
      exact exists_chart_apply hr (φ := (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
        p).transHomeomorph e.toHomeomorph) (mem_chart_source (ModelProd _ ℝ) p)
  · have hS : (cutSpheres fun _ : Unit => GluedSpace.inr a Subtype.val)ᶜ =
        range (GluedSpace.inl a Subtype.val) := by
      rw [cutSpheres, iUnion_const]
      ext y
      constructor
      · intro hy
        rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨p, rfl⟩
        · exact ⟨x, rfl⟩
        · exact ⟨_, (hseam p fun h => hy ⟨p.1, congrArg _ (Prod.ext rfl h.symm)⟩).symm⟩
      · rintro ⟨x, rfl⟩ ⟨z, hz⟩
        obtain ⟨w, -, hw⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hW.injective).1 hz.symm
        exact w.2 (congrArg Prod.snd hw).symm
    refine ⟨inferInstance, fun _ => hr, Subsingleton.pairwise,
      isOpenEmbedding_domRestrict_of_comp hl hS.symm hA.isOpenEmbedding_subtypeVal,
      fun k => β ∘ cond k.2 .inl .inr, ?_, fun _ x t ht =>
        ⟨congrArg β (cylinderToBalls_apply ht).symm,
          congrArg β (cylinderToBalls_apply_neg ht).symm⟩, ?_⟩
    · rintro ⟨-, _ | _⟩
      exacts [hβ.comp .inr, hβ.comp .inl]
    · rw [hS, ← range_comp]
      refine (congrArg compl Subtype.range_coe).trans ((compl_compl _).trans (Set.ext fun y => ?_))
      constructor
      · rintro (rfl | rfl)
        exacts [⟨((), true), rfl⟩, ⟨((), false), rfl⟩]
      · rintro ⟨⟨-, _ | _⟩, rfl⟩
        exacts [.inr rfl, .inl rfl]

end Published3
