/-
From sections over single cells to a section over a neighbourhood of a skeleton.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellSection
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton

/-!
# Sections over a skeleton

Let a map of closed four-manifolds be standard over the simplices of smaller dimension.  If sums
with copies of `S² × S²` give it sections over the single simplices of dimension `k`, where it is a
positive local diffeomorphism, they give it one over a neighbourhood of all these simplices.

## Main definitions

* `HandleCalculus.Gompf.IsLift`: a compact set which a map identifies with a set of its target.

## Main results

* `HandleCalculus.Gompf.IsLift.exists_section`: a lift extends to a section over a neighbourhood.
* `HandleCalculus.Gompf.exists_section_skeleton`: from single cells to a skeleton.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory (FourOver)
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ} {f : M.carrier → N.carrier} {S S' : Set M.carrier}
  {C C' : Set N.carrier}

/-- The compact set `S` is sent bijectively to `C`, and the map is a positive local diffeomorphism
at its points. -/
structure IsLift (f : M.carrier → N.carrier) (S : Set M.carrier) (C : Set N.carrier) : Prop where
  isCompact : IsCompact S
  bijOn : BijOn f S C
  isLocalDiffeomorphAt : ∀ x ∈ S, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x
  preservesAt : ∀ x ∈ S, M.orientation.PreservesAt N.orientation f x

/-- A map has a lift where it is standard. -/
theorem IsStandardOver.isLift (h : IsStandardOver f C) (hf : Continuous f) (hC : IsClosed C) :
    IsLift f (f ⁻¹' C) C where
  isCompact := (hC.preimage hf).isCompact
  bijOn := ⟨fun _ hx => hx, h.injOn, fun q hq => by
    obtain ⟨p, rfl⟩ := h.subset_range hq
    exact ⟨p, hq, rfl⟩⟩
  isLocalDiffeomorphAt _ hx := h.isLocalDiffeomorphAt hx
  preservesAt _ hx := h.preservesAt hx

/-- Lifts of two sets are one of the union if the map is standard over the common part. -/
theorem IsLift.union (h : IsLift f S C) (h' : IsLift f S' C') (hs : IsStandardOver f (C ∩ C')) :
    IsLift f (S ∪ S') (C ∪ C') where
  isCompact := h.isCompact.union h'.isCompact
  bijOn := h.bijOn.union h'.bijOn (by
    rintro x (hx | hx) y (hy | hy) hxy
    · exact h.bijOn.injOn hx hy hxy
    · exact hs.injOn ⟨h.bijOn.mapsTo hx, hxy ▸ h'.bijOn.mapsTo hy⟩
        ⟨hxy ▸ h.bijOn.mapsTo hx, h'.bijOn.mapsTo hy⟩ hxy
    · exact hs.injOn ⟨hxy ▸ h.bijOn.mapsTo hy, h'.bijOn.mapsTo hx⟩
        ⟨h.bijOn.mapsTo hy, hxy ▸ h'.bijOn.mapsTo hx⟩ hxy
    · exact h'.bijOn.injOn hx hy hxy)
  isLocalDiffeomorphAt x hx := hx.elim (h.isLocalDiffeomorphAt x) (h'.isLocalDiffeomorphAt x)
  preservesAt x hx := hx.elim (h.preservesAt x) (h'.preservesAt x)

/-- **A lift extends to a section over a neighbourhood**. -/
theorem IsLift.exists_section [Nonempty M.carrier] (h : IsLift f S C) :
    ∃ (O : Set N.carrier) (s : N.carrier → M.carrier), IsOpen O ∧ C ⊆ O ∧ ∀ q ∈ O, f (s q) = q ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ s q ∧ N.orientation.PreservesAt M.orientation s q := by
  obtain ⟨V, hV, hfV⟩ := h.bijOn.injOn.exists_mem_nhdsSet h.isCompact
    (fun x hx => (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hx, hΦ⟩ := h.isLocalDiffeomorphAt x hx
      exact ⟨_, Φ.open_source.mem_nhds hx, Φ.injOn.congr hΦ.symm⟩
  let W : Set M.carrier := {x | ∀ᶠ y in 𝓝 x, y ∈ V ∧ IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y ∧
    M.orientation.PreservesAt N.orientation f y}
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  have hWf : ∀ x ∈ W, x ∈ V ∧ IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧
    M.orientation.PreservesAt N.orientation f x := fun x hx => hx.self_of_nhds
  have hWi : InjOn f W := hfV.mono fun x hx => (hWf x hx).1
  have hs : ∀ x ∈ W, invFunOn f W (f x) = x := fun x hx => hWi.leftInvOn_invFunOn hx
  refine ⟨f '' W, invFunOn f W, isOpen_iff_mem_nhds.2 ?_, fun q hq => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← (hWf x hx).2.1.map_nhds_eq']
    exact image_mem_map (hW.mem_nhds hx)
  · obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn hq
    have hd := h.isLocalDiffeomorphAt x hx
    obtain ⟨Φ, hxΦ, hΦ⟩ := id hd
    have hV : ∀ᶠ y in 𝓝 x, y ∈ V := mem_nhdsSet_iff_forall.1 hV x hx
    exact mem_image_of_mem f (hV.and (((Φ.open_source.eventually_mem hxΦ).mono fun y hy =>
      ⟨Φ, hy, hΦ⟩).and ((h.preservesAt x hx).eventually (hd.contMDiffAt.of_le (by simp)))))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨-, h1, h2⟩ := hWf x hx
    have h3 : invFunOn f W ∘ f =ᶠ[𝓝 x] id := eventually_of_mem (hW.mem_nhds hx) hs
    have h4 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (invFunOn f W) (f x) :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1
        ((Diffeomorph.refl (𝓡∂ 4) M.carrier ∞).isLocalDiffeomorph x) h3
    exact ⟨congrArg f (hs x hx), h4, h2.of_comp_right
      ((M.orientation.preservesAt_id x).congr_of_eventuallyEq h3.symm)
      (h4.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩

/-- A lift is carried along where the manifold does not change. -/
theorem AgreeOver.exists_isLift {A B : FourOver N.carrier} {U : Set N.carrier} (h : AgreeOver A B U)
    (hU : IsOpen U) (hCU : C ⊆ U) {S : Set A.space.carrier} (hS : IsLift A.map S C) :
    ∃ S' : Set B.space.carrier, IsLift B.map S' C := by
  obtain ⟨φ, -, h⟩ := h
  have hSU : ∀ x ∈ S, A.map x ∈ U := fun x hx => hCU (hS.bijOn.mapsTo hx)
  have hd : ∀ x ∈ S, B.map ∘ φ =ᶠ[𝓝 x] A.map := fun x hx =>
    eventually_of_mem ((hU.preimage A.map.continuous).mem_nhds (hSU x hx)) fun y hy => (h y hy).2.2
  have h4 : ∀ x ∈ S, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ B.map (φ x) := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h x (hSU x hx)).1
      (hS.isLocalDiffeomorphAt x hx) (hd x hx)
  refine ⟨φ '' S, ⟨hS.isCompact.image_of_continuousOn fun x hx =>
    (h x (hSU x hx)).1.contMDiffAt.continuousAt.continuousWithinAt, ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h x (hSU x hx)).2.2 ▸ hS.bijOn.mapsTo hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [(h x (hSU x hx)).2.2, (h y (hSU y hy)).2.2] at hxy
    rw [hS.bijOn.injOn hx hy hxy]
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := hS.bijOn.surjOn hq
    exact ⟨φ x, mem_image_of_mem φ hx, (h x (hSU x hx)).2.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h4 x hx
  · rintro _ ⟨x, hx, rfl⟩
    exact (h x (hSU x hx)).2.1.of_comp_right ((hS.preservesAt x hx).congr_of_eventuallyEq
      (hd x hx).symm) ((h4 x hx).mdifferentiableAt (by simp))
      ((h x (hSU x hx)).1.mdifferentiableAt (by simp))

/-- A section over the cell of a tube gives a lift of a simplex if the map is standard over the
rest of the simplex. -/
theorem IsCellSection.exists_isLift {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    {σ : EuclideanSpace ℝ (Fin k) → M.carrier} (hσ : IsCellSection f φ σ) (hf : Continuous f)
    (hC : IsClosed C) (hCφ : ∀ p, φ p ∈ C ↔ p.2 = 0) {R : ℝ}
    (hs : ∀ q ∈ C, (∀ p, φ p = q → R ≤ ‖p.1‖) → IsStandardAt f q) : ∃ S, IsLift f S C := by
  have hD : IsLift f (σ '' closedBall 0 R) ((fun x => φ (x, 0)) '' closedBall 0 R) :=
    { isCompact := (isCompact_closedBall 0 R).image hσ.continuous
      bijOn := ⟨by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hσ.apply_eq x).symm⟩, by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
        rw [hσ.apply_eq, hσ.apply_eq] at h
        exact congrArg (fun p => σ p.1) (hφ.injective h), by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨σ x, mem_image_of_mem σ hx, hσ.apply_eq x⟩⟩
      isLocalDiffeomorphAt := by
        rintro _ ⟨x, -, rfl⟩
        exact hσ.isLocalDiffeomorphAt x
      preservesAt := by
        rintro _ ⟨x, -, rfl⟩
        exact hσ.preservesAt x }
  have hO : IsOpen (φ '' {p | ‖p.1‖ < R}) :=
    hφ.isLocalDiffeomorph.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hE : IsStandardOver f (C \ φ '' {p | ‖p.1‖ < R}) := fun q hq =>
    hs q hq.1 fun p hp => not_lt.1 fun h => hq.2 ⟨p, h, hp⟩
  suffices h : (fun x => φ (x, 0)) '' closedBall 0 R ∪ C \ φ '' {p | ‖p.1‖ < R} = C from
    ⟨_, h ▸ hD.union (hE.isLift hf (hC.sdiff hO)) (hE.mono inter_subset_right)⟩
  refine Subset.antisymm (union_subset ?_ sdiff_subset) fun q hq => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact (hCφ _).2 rfl
  · by_cases h : q ∈ φ '' {p | ‖p.1‖ < R}
    · obtain ⟨p, hp, rfl⟩ := h
      exact .inl ⟨p.1, mem_closedBall_zero_iff.2 (le_of_lt hp), congrArg φ
        (Prod.ext rfl ((hCφ p).1 hq).symm)⟩
    · exact .inr ⟨hq, h⟩

/-- The simplices with at most `m` vertices form a closed set. -/
theorem isClosed_skeleton {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (m : ℕ) :
    IsClosed (skeleton T m) := by
  refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  filter_upwards [(EulerVect.isOpen_setOf_subset_carrier (T := T) (carrier T x)).mem_nhds
    (show carrier T x ⊆ carrier T x from subset_rfl)] with y hy h
  exact hx ((Finset.card_le_card hy).trans h)

variable {T : TriangulationB N.carrier}

/-- **From sections over single simplices to a section over a skeleton.** -/
theorem exists_section_skeleton (hT : T.IsOfClass (𝓡∂ 4) ∞) (hkl : k + l = 4)
    (hcell : ∀ (s : T.Simplex k) (φ : CellModel k l → N.carrier), IsSimplexTube s φ →
      ∀ A, IsAdmissible A → IsStandardOver A.map (skeleton T k) →
      IsStandardOver A.map (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) →
      ∃ B K σ, IsCompact K ∧ K ⊆ range φ ∧ IsMoveOver K A B ∧ IsCellSection B.map φ σ)
    {A : FourOver N.carrier} (hA : IsAdmissible A) (hs : IsStandardOver A.map (skeleton T k)) :
    ∃ B, IsMoveOver (skeleton T k)ᶜ A B ∧ ∃ (O : Set N.carrier) (s : N.carrier → B.space.carrier),
      IsOpen O ∧ skeleton T (k + 1) ⊆ O ∧ ∀ q ∈ O, B.map (s q) = q ∧
        IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ s q ∧
        N.orientation.PreservesAt B.space.orientation s q := by
  classical
  have key : ∀ F : Finset (T.Simplex k), ∃ B, IsMoveOver (skeleton T k)ᶜ A B ∧
      IsStandardOver B.map (skeleton T k) ∧
      ∃ S, IsLift B.map S (skeleton T k ∪ ⋃ s ∈ F, T.simplex s.1) := fun F => by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨A, .refl _ A, hs, A.map ⁻¹' skeleton T k, ?_⟩
      simpa using hs.isLift A.map.continuous (isClosed_skeleton T k)
    | insert s F hsF ih =>
      obtain ⟨B, hAB, hBk, S, hS⟩ := ih
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_isCellTube_simplex hT s hkl
        (isOpen_setOf_isStandardAt B.map.continuous) fun x hx => hBk x
          (Nat.lt_succ_iff.1 ((Finset.card_lt_card hx).trans_eq s.2.2))
      have hφ : IsSimplexTube s φ := ⟨h1, h2, h3⟩
      obtain ⟨C, K, σ, hK, hKφ, hBC, hσ⟩ := hcell s φ hφ B (hAB.isAdmissible hA) hBk h5
      have hoff : ∀ q, q ∉ K → IsStandardAt B.map q → IsStandardAt C.map q := fun q hq =>
        hBC.agreeOver.isStandardAt hK.isClosed.isOpen_compl hq
      have hkφ : ∀ q ∈ skeleton T k ∪ ⋃ s ∈ F, T.simplex s.1, q ∉ range φ := by
        rintro q (hq | hq)
        · exact disjoint_left.1 hφ.disjoint_skeleton hq
        · rintro ⟨p, rfl⟩
          obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 hq
          have h6 : s = t := Subtype.ext (Finset.eq_of_subset_of_card_le
            ((h2 p).trans (mem_simplex_iff_carrier_subset.1 hqt)) (by rw [s.2.2, t.2.2]))
          exact hsF (h6 ▸ ht)
      obtain ⟨S₁, hS₁⟩ := hBC.agreeOver.exists_isLift hK.isClosed.isOpen_compl
        (fun q hq h => hkφ q hq (hKφ h)) hS
      obtain ⟨R, hR1, hR⟩ : ∃ R, 1 ≤ R ∧ ∀ p, φ p ∈ K → ‖p.1‖ < R := by
        obtain ⟨R, hR⟩ := (hK.image_of_continuousOn
          (h1.continuousOn_invFun.mono hKφ)).isBounded.exists_norm_le
        refine ⟨|R| + 1, by simp, fun p hp => ?_⟩
        have h := hR _ (mem_image_of_mem _ hp)
        rw [leftInverse_invFun h1.injective] at h
        exact ((norm_fst_le p).trans (h.trans (le_abs_self R))).trans_lt (lt_add_one _)
      obtain ⟨S₂, hS₂⟩ := hσ.exists_isLift h1 C.map.continuous (isClosed_simplex s.1) h3 (R := R)
        fun q hq hqR => by
          by_cases hqφ : q ∈ range φ
          · obtain ⟨p, rfl⟩ := hqφ
            exact hoff _ (fun h => (hR p h).not_ge (hqR p rfl))
              (h5 ⟨p, ⟨hR1.trans (hqR p rfl), (h3 p).1 hq⟩, rfl⟩)
          · exact hoff q (fun h => hqφ (hKφ h))
              ((h4 hq).resolve_right fun ⟨p, _, hp⟩ => hqφ ⟨p, hp⟩)
      refine ⟨C, hAB.trans (hBC.mono fun q hq h =>
        disjoint_left.1 hφ.disjoint_skeleton h (hKφ hq)), fun q hq =>
        hoff q (fun h => hkφ q (.inl hq) (hKφ h)) (hBk q hq), S₁ ∪ S₂, ?_⟩
      rw [Finset.set_biUnion_insert, union_comm (T.simplex s.1), ← union_assoc]
      exact hS₁.union hS₂ fun q hq => hoff q (fun h => hkφ q hq.1 (hKφ h))
        ((h4 hq.2).resolve_right fun ⟨p, _, hp⟩ => hkφ q hq.1 ⟨p, hp⟩)
  obtain ⟨B, hB, -, S, hS⟩ := key Finset.univ
  have : Nonempty B.space.carrier := (hB.isAdmissible hA).connectedSpace.toNonempty
  obtain ⟨O, s, hO, hCO, h⟩ := hS.exists_section
  refine ⟨B, hB, O, s, hO, fun q hq => hCO ?_, h⟩
  rcases (show (carrier T q).card ≤ k + 1 from hq).lt_or_eq with h | h
  · exact .inl (Nat.lt_succ_iff.1 h)
  · exact .inr (mem_iUnion₂.2 ⟨⟨carrier T q, EulerVect.carrier_mem_faces q, h⟩, Finset.mem_univ _,
      mem_simplex_iff_carrier_subset.2 subset_rfl⟩)

end HandleCalculus.Gompf
