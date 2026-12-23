/-
Classes of degree two of a closed surface relative to the complement of finitely many points.
-/
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.TwoPoints
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.TopManifold.ModTwoTop

/-!
# Counting points modulo two with a relative class

Let `P` be a finite subset of a closed connected surface `F` and `v` a class of
`H²(F, F ∖ P; ℤ/2)` that does not vanish near any point of `P`.  Its image in `H²(F; ℤ/2)` is not
zero exactly when the number of points of `P` is odd.

## Main results

* `RefinedNotions.forget_ne_zero_iff_odd_ncard`
-/

open AlgebraicTopology CategoryTheory Set Topology

noncomputable section

namespace RefinedNotions

/-- The group `H²(ℝ², ℝ² ∖ 0; ℤ/2)` has two elements. -/
theorem natCard_relativeCohomology_plane : Nat.card (relativeCohomology (ZMod 2)
    (Fin 2 → ℝ) (ZMod 2) ({0}ᶜ : Set (Fin 2 → ℝ)) 2) = 2 := by
  rw [← Nat.card_eq_of_bijective
    (fun r : ZMod 2 => r • relativeCohomology.euclideanGenerator (ZMod 2) 2)
    ((Function.bijective_iff_existsUnique _).2 fun c => ?_), Nat.card_zmod]
  simpa only [eq_comm] using relativeCohomology.existsUnique_eq_smul_euclideanGenerator (ZMod 2) 2 c

/-- The pull-back along a composite, for a map equal to it. -/
theorem map_map_of_forall_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {S : Set X} {T : Set Y} {U : Set Z} {g : C(Y, Z)} {f : C(X, Y)}
    {h : C(X, Z)} (hg : MapsTo g T U) (hf : MapsTo f S T) (hh : MapsTo h S U)
    (e : ∀ x, g (f x) = h x) (c : relativeCohomology (ZMod 2) Z (ZMod 2) U 2) :
    relativeCohomology.map (ZMod 2) (ZMod 2) 2 f hf
      (relativeCohomology.map (ZMod 2) (ZMod 2) 2 g hg c) =
        relativeCohomology.map (ZMod 2) (ZMod 2) 2 h hh c := by
  obtain rfl : g.comp f = h := ContinuousMap.ext e
  exact relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 g f hg hf c hh

/-- Excision for an open embedding. -/
theorem bijective_map_of_isOpenEmbedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(X, Y)} (he : IsOpenEmbedding e) {V : Set Y} (hV : IsOpen V) {S : Set X}
    (hS : S = e ⁻¹' V) (hc : ∀ y, y ∈ range e ∨ y ∈ V) (h : MapsTo e S V) :
    Function.Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) 2 e h) := by
  subst hS
  refine relativeCohomology.bijective_map_excision (ZMod 2) (ZMod 2) e he.isEmbedding V ?_ 2 h
  rw [he.isOpen_range.interior_eq, hV.interior_eq]
  exact eq_univ_of_forall hc

section Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The second cohomology modulo two of a closed connected surface has two elements. -/
theorem natCard_singularCohomologyB_surface [CompactSpace F] [ConnectedSpace F] :
    Nat.card (singularCohomologyB (ZMod 2) F (ZMod 2) 2) = 2 := by
  have h1 := TopManifold.finrank_singularHomology_top_zmod_two (M := F) (n := 1)
  rw [(singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of (ZMod 2) (ZMod 2))
    (B := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv.symm 2 F).finrank_eq] at h1
  have := Module.finite_of_finrank_eq_succ h1
  rw [Nat.card_eq_of_bijective _
    (singularCohomologyB.kronecker_bijective_of_field (ZMod 2) F (ZMod 2) 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact (congrArg (2 ^ ·) (Subspace.dual_finrank_eq.trans h1)).trans (pow_one 2)

/-- The second cohomology modulo two of a connected surface without one of its points vanishes. -/
theorem subsingleton_singularCohomologyB_compl_singleton [ConnectedSpace F]
    {e : (Fin 2 → ℝ) → F} (he : IsOpenEmbedding e) :
    Subsingleton (singularCohomologyB (ZMod 2) ↥({e 0}ᶜ : Set F) (ZMod 2) 2) := by
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hc : IsPathConnected ({e 0}ᶜ : Set F) := by
    refine isPathConnected_of_isOpen_union_of_inter isOpen_compl_singleton he.isOpen_range
      (eq_univ_of_forall fun y => (em (y = e 0)).elim (fun h => Or.inr ⟨0, h.symm⟩) Or.inl) ?_
    have h : ({e 0}ᶜ ∩ range e : Set F) = e '' {0}ᶜ := by
      rw [image_compl_eq_range_sdiff_image he.injective, image_singleton, inter_comm, Set.sdiff_eq]
    rw [h]
    exact (isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [← Module.finrank_eq_rank]) 0).image he.continuous
  have := isConnected_iff_connectedSpace.1 hc.isConnected
  have : NoncompactSpace ↥({e 0}ᶜ : Set F) := by
    refine ⟨fun h => not_isOpen_singleton (0 : Fin 2 → ℝ) ?_⟩
    have h1 := (isCompact_iff_isCompact_univ.2 h).isClosed.isOpen_compl.preimage he.continuous
    rwa [compl_compl, ← image_singleton, preimage_image_eq _ he.injective] at h1
  have h2 := subsingleton_singularHomology_of_noncompactSpace (ZMod 2) (n := 2)
    (Y := ↥({e 0}ᶜ : Set F)) (fun y => ?_) (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
    ULift.moduleEquiv
  · exact (singularCohomologyB.kronecker_bijective_of_field (ZMod 2) _ (ZMod 2) 2).1.subsingleton
  · exact Manifold.exists_chart_halfSpace (d := 1)
      (M := (⟨{e 0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens F)) y

/-- Every class of degree two of a connected surface comes from a class relative to the complement
of a point. -/
theorem exists_forget_eq [ConnectedSpace F] {e : (Fin 2 → ℝ) → F}
    (he : IsOpenEmbedding e) (a : singularCohomologyB (ZMod 2) F (ZMod 2) 2) :
    ∃ c, relativeCohomology.forget (ZMod 2) F (ZMod 2) {e 0}ᶜ 2 c = a := by
  have := subsingleton_singularCohomologyB_compl_singleton he
  have hid : MapsTo (ContinuousMap.id F) (∅ : Set F) {e 0}ᶜ := mapsTo_empty _ _
  obtain ⟨a', rfl⟩ := (relativeCohomology.forget_empty_bijective (ZMod 2) (ZMod 2) rfl _).2 a
  have := (relativeCohomology.forget_injective_of_eq_empty (X := ↥({e 0}ᶜ : Set F)) (ZMod 2)
    (ZMod 2) (preimage_empty (f := Subtype.val)) 2).subsingleton
  obtain ⟨c, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero (ZMod 2) (ZMod 2)
    2 hid (fun _ hx => hx) a' (Subsingleton.elim _ _)
  exact ⟨c, (relativeCohomology.forget_map_id (ZMod 2) (ZMod 2) 2 hid c).symm⟩

/-- **Counting points modulo two.**  Let `P` be a finite subset of a closed connected surface and
`v` a class of degree two relative to its complement, modulo two, that does not vanish on a disc
about each point of `P`.  Read in the absolute cohomology, `v` is zero exactly when the number of
points of `P` is even. -/
theorem forget_ne_zero_iff_odd_ncard [CompactSpace F] [ConnectedSpace F] {P : Set F}
    (hP : P.Finite) (v : relativeCohomology (ZMod 2) F (ZMod 2) Pᶜ 2)
    (hv : ∀ p ∈ P, ∃ (e : C(Fin 2 → ℝ, F)) (he : MapsTo e {0}ᶜ Pᶜ),
      IsOpenEmbedding e ∧ e 0 = p ∧ relativeCohomology.map (ZMod 2) (ZMod 2) 2 e he v ≠ 0) :
    relativeCohomology.forget (ZMod 2) F (ZMod 2) Pᶜ 2 v ≠ 0 ↔ Odd P.ncard := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    have := relativeCohomology.subsingleton_of_forall_mem (ZMod 2) (ZMod 2)
      (S := (∅ᶜ : Set F)) (fun x => notMem_empty x) 2
    simp [Subsingleton.elim v 0]
  | @insert p P hpP hP ih =>
    obtain ⟨e, he, heo, rfl, hev⟩ := hv p (mem_insert _ _)
    have hPo : IsOpen Pᶜ := hP.isClosed.isOpen_compl
    -- the class `δ` of the point `e 0`
    have h0 : ({0}ᶜ : Set (Fin 2 → ℝ)) = e ⁻¹' {e 0}ᶜ :=
      Set.ext fun x => (heo.injective.ne_iff (x := x) (y := 0)).symm
    have he0 : MapsTo e {0}ᶜ {e 0}ᶜ := h0.subset
    have hbij : Function.Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) 2 e he0) :=
      bijective_map_of_isOpenEmbedding heo isOpen_compl_singleton h0
        (fun y => (em (y = e 0)).imp (fun h => ⟨0, h.symm⟩) id) he0
    obtain ⟨δ, hδ⟩ := hbij.2 (relativeCohomology.map (ZMod 2) (ZMod 2) 2 e he v)
    have hid : MapsTo (ContinuousMap.id F) (insert (e 0) P)ᶜ {e 0}ᶜ := fun y hy h =>
      hy (Or.inl h)
    have hid' : MapsTo (ContinuousMap.id F) (insert (e 0) P)ᶜ Pᶜ := fun y hy h => hy (Or.inr h)
    -- the difference comes from a class `w` relative to the complement of `P`
    have hι : MapsTo ((ContinuousMap.id F).restrict Pᶜ) (Subtype.val ⁻¹' (insert (e 0) P)ᶜ)
        (insert (e 0) P)ᶜ := fun _ hx => hx
    obtain ⟨w, hw⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero (ZMod 2) (ZMod 2)
      2 hid' hι (v - relativeCohomology.map (ZMod 2) (ZMod 2) 2 _ hid δ) (by
        let e' : C(Fin 2 → ℝ, ↥Pᶜ) := ⟨fun x => ⟨e x, fun h => (em (x = 0)).elim
          (fun hx => hpP (hx ▸ h)) fun hx => he hx (Or.inr h)⟩, by fun_prop⟩
        have ho' : IsOpenEmbedding e' := .of_comp _ hPo.isOpenEmbedding_subtypeVal heo
        have he' : MapsTo e' {0}ᶜ (Subtype.val ⁻¹' (insert (e 0) P)ᶜ) := fun x hx => he hx
        refine (bijective_map_of_isOpenEmbedding ho'
          ((hP.insert (e 0)).isClosed.isOpen_compl.preimage continuous_subtype_val)
          (Set.ext fun x => ⟨fun hx => he' hx, fun hx h => hx (Or.inl (h ▸ rfl))⟩)
          (fun y => (em (y.1 = e 0)).imp (fun h => ⟨0, Subtype.ext h.symm⟩)
            fun h h' => h'.elim h y.2) he').1 (Eq.trans ?_ (map_zero _).symm)
        rw [map_map_of_forall_eq hι he' he fun _ => rfl, map_sub, map_map_of_forall_eq hid he he0
          fun _ => rfl, hδ, sub_self])
    have hfv : relativeCohomology.forget (ZMod 2) F (ZMod 2) (insert (e 0) P)ᶜ 2 v =
        relativeCohomology.forget (ZMod 2) F (ZMod 2) Pᶜ 2 w +
          relativeCohomology.forget (ZMod 2) F (ZMod 2) {e 0}ᶜ 2 δ := by
      rw [← relativeCohomology.forget_map_id (ZMod 2) (ZMod 2) 2 hid', hw, map_sub,
        relativeCohomology.forget_map_id, sub_add_cancel]
    have hδ0 : relativeCohomology.forget (ZMod 2) F (ZMod 2) {e 0}ᶜ 2 δ ≠ 0 := by
      obtain ⟨a, ha, -⟩ := (Nat.card_eq_two_iff' 0).1 (natCard_singularCohomologyB_surface (F := F))
      obtain ⟨δ', rfl⟩ := exists_forget_eq heo a
      have h1 := (Nat.card_eq_of_bijective _ hbij).trans natCard_relativeCohomology_plane
      rwa [((Nat.card_eq_two_iff' 0).1 h1).unique (y₁ := δ) (y₂ := δ')
        (fun h => hev (by rw [← hδ, h, map_zero])) fun h => ha (by rw [h, map_zero])]
    have ihw := ih w fun q hq => by
      obtain ⟨g, hg, hgo, rfl, hgv⟩ := hv q (mem_insert_of_mem _ hq)
      have hge (S : Set (Fin 2 → ℝ)) : MapsTo g S {e 0}ᶜ := fun x _ =>
        (em (x = 0)).elim (fun hx h => hpP (h ▸ hx ▸ hq)) fun hx h => hg hx (Or.inl h)
      have hg' : MapsTo g {0}ᶜ Pᶜ := hid'.comp hg
      refine ⟨g, hg', hgo, rfl, ?_⟩
      have := relativeCohomology.subsingleton_of_forall_mem (ZMod 2) (ZMod 2)
        (S := (univ : Set (Fin 2 → ℝ))) mem_univ 2
      rw [← map_map_of_forall_eq hid' hg hg' fun _ => rfl, hw, map_sub,
        map_map_of_forall_eq hid hg (hge _) fun _ => rfl,
        ← map_map_of_forall_eq (hge univ) (mapsTo_univ (ContinuousMap.id _) _) (hge _)
          fun _ => rfl, Subsingleton.eq_zero (relativeCohomology.map (ZMod 2) (ZMod 2) 2 g
          (hge univ) δ), LinearMap.map_zero, sub_zero]
      exact hgv
    rw [ncard_insert_of_notMem hpP hP, Nat.odd_add_one, ← ihw, hfv, not_not]
    refine ⟨fun h => by_contra fun hw0 => h ?_, fun h => by rwa [h, zero_add]⟩
    rw [((Nat.card_eq_two_iff' 0).1 natCard_singularCohomologyB_surface).unique hw0 hδ0]
    exact ZModModule.add_self _

end Surface

end RefinedNotions

end
