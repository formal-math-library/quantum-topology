/-
Fingers of cuts towards base points on the frontier of the fixed set.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers

/-!
# Fingers towards a frontier

Let the closed set `P` miss a family of cuts and let the closure of every component of the
complement of the cuts and `P` contain a base point of `P`.  Unlike in
`FloerAnalysis.Isotopy.exists_fingers_of_isClosed`, the set `P` may disconnect the components of
the complement of the cuts.  Still an isotopy of compact support off `P` makes, for every cut and
sign, a short path from a base point cross that moved cut once with that sign and no other.

## Main results

* `FarFloer.Isotopy.exists_finger_of_closure`: one finger.
* `FarFloer.Isotopy.exists_fingers_of_closure`: all of them.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FarFloer.Isotopy

open FloerAnalysis FloerAnalysis.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  [LocallyPathConnectedSpace M] {ι : Type*} [Fintype ι] {b P : Set M} {U : M → Set M}

/-- **One finger towards a frontier.** -/
theorem exists_finger_of_closure (F : CutFamily M ι) (hP : IsClosed P) (hbP : b ⊆ P)
    (hPF : Disjoint P F.union)
    (hF : ∀ a ∉ F.union ∪ P, ∃ x ∈ b, x ∈ closure (connectedComponentIn (F.union ∪ P)ᶜ a))
    (hU : ∀ x ∈ b, IsOpen (U x) ∧ x ∈ U x) (i : ι) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ L : Set M, IsCompact L ∧ Disjoint L P ∧ ∃ (D : AmbientIsotopy I Lᶜ) (q : M), q ∉ P ∧
      D.back 1 q ∉ F.union ∧
      ∃ x ∈ b, q ∈ U x ∧ ∃ γ : Path x q, (∀ t, γ t ∈ U x) ∧
        crossing ((F.comap (D.back 1)).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F.comap (D.back 1)).isCut j) γ = 0 := by
  classical
  obtain ⟨a, q₀, haP, haF, -, hq₀F, σ', hσP, hσi, hσj⟩ :=
    exists_crossing_path F hP hPF i he
  have haK : a ∈ (F.union ∪ P)ᶜ := fun h => h.elim haF haP
  obtain ⟨x, hxb, hxK⟩ := hF a haK
  set K := connectedComponentIn (F.union ∪ P)ᶜ a
  have hKsub : K ⊆ (F.union ∪ P)ᶜ := connectedComponentIn_subset _ _
  have hKo : IsOpen K := (F.isClosed_union.union hP).isOpen_compl.connectedComponentIn
  have hxP : x ∈ P := hbP hxb
  have hxF : x ∉ F.union := fun h => disjoint_left.1 hPF hxP h
  obtain ⟨hUo, hxU⟩ := hU x hxb
  set T := connectedComponentIn F.unionᶜ x
  have hTo : IsOpen T := F.isClosed_union.isOpen_compl.connectedComponentIn
  have hTF : T ⊆ F.unionᶜ := connectedComponentIn_subset _ _
  obtain ⟨q, hqV, hqK⟩ := mem_closure_iff.1 hxK _ ((hUo.inter hTo).pathComponentIn x)
    (mem_pathComponentIn_self ⟨hxU, mem_connectedComponentIn hxF⟩)
  have hxq : JoinedIn (U x ∩ T) x q := hqV
  have hqa : JoinedIn K q a := (hKo.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 haK)).joinedIn q hqK a (mem_connectedComponentIn haK)
  set γ := hxq.somePath
  set η := hqa.somePath
  have hδ : ∀ t, (η.trans σ').symm t ∈ Pᶜ := fun t => by
    have : ∀ s, (η.trans σ') s ∈ Pᶜ := fun s => by
      rw [Path.trans_apply]
      split_ifs
      exacts [fun h => hKsub (hqa.somePath_mem _) (Or.inr h), (hσP _).1]
    exact this _
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hδL, hLP⟩ := exists_compact_between
    (isCompact_range (η.trans σ').symm.continuous) hP.isOpen_compl (range_subset_iff.2 hδ)
  obtain ⟨Δ⟩ := exists_drag (I := I) (isOpen_interior (s := L)) (η.trans σ').symm
    (W := interior L) fun t => hδL (mem_range_self t)
  let D : AmbientIsotopy I Lᶜ :=
    { map := Δ.map
      contMDiff_map := Δ.contMDiff_map
      contMDiff_symm := Δ.contMDiff_symm
      map_zero := Δ.map_zero
      map_eq_self := fun t z hz => Δ.map_of_notMem t z fun h => hz (interior_subset h) }
  have hback : D.back 1 q = q₀ := by
    rw [← Δ.map_one]
    exact D.back_one_map q₀
  refine ⟨L, hL, disjoint_left.2 fun z hz hzP => hLP hz hzP, D, q,
    fun h => hKsub hqK (Or.inr h), hback.symm ▸ hq₀F, x, hxb, hxq.target_mem.1, γ,
    fun t => (hxq.somePath_mem t).1, ?_⟩
  have key : ∀ j, crossing ((F.comap (D.back 1)).isCut j) γ = crossing (F.isCut j) σ' := by
    intro j
    have h3 : crossing (F.isCut j) γ = 0 :=
      crossing_eq_zero _ _ fun t h => hTF (hxq.somePath_mem t).2 (F.mem_union.2 ⟨j, h⟩)
    have h4 : crossing (F.isCut j) η = 0 :=
      crossing_eq_zero _ _ fun t h => hKsub (hqa.somePath_mem t) (Or.inl (F.mem_union.2 ⟨j, h⟩))
    rw [crossing_comap_drag F D Δ (fun _ => rfl) (fun h => hLP h hxP : x ∈ Lᶜ) γ j,
      crossing_symm, crossing_trans, h3, h4, zero_add, zero_sub, neg_neg]
  exact ⟨(key i).trans hσi, fun j hj => (key j).trans (hσj j hj)⟩

/-- **Fingers towards a frontier, for every cut and sign.** -/
theorem exists_fingers_of_closure (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι)
    (hP : IsClosed P) (hbP : b ⊆ P) (hPF : Disjoint P F.union)
    (hF : ∀ a ∉ F.union ∪ P, ∃ x ∈ b, x ∈ closure (connectedComponentIn (F.union ∪ P)ᶜ a))
    (hU : ∀ x ∈ b, IsOpen (U x) ∧ x ∈ U x) :
    ∃ L : Set M, IsCompact L ∧ Disjoint L P ∧ ∃ (A : AmbientIsotopy I Lᶜ) (Q : Set M),
      Q.Finite ∧ Disjoint Q P ∧ Disjoint Q (F.comap (A.back 1)).union ∧
      ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y ∈ Q, y ∈ U x ∧ ∃ γ : Path x y,
        (∀ t, γ t ∈ U x) ∧ crossing ((F.comap (A.back 1)).isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing ((F.comap (A.back 1)).isCut j) γ = 0 := by
  classical
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  let sgn : Bool → ℝ := fun s => if s then 1 else -1
  suffices h : ∀ s : Finset (ι × Bool),
      ∃ L : Set M, IsCompact L ∧ Disjoint L P ∧ ∃ (A : AmbientIsotopy I Lᶜ) (Q : Set M),
        Q.Finite ∧ Disjoint Q P ∧ Disjoint Q (F.comap (A.back 1)).union ∧
        ∀ k ∈ s, ∃ x ∈ b, ∃ y ∈ Q, y ∈ U x ∧ ∃ γ : Path x y, (∀ t, γ t ∈ U x) ∧
          crossing ((F.comap (A.back 1)).isCut k.1) γ = sgn k.2 ∧
          ∀ j, j ≠ k.1 → crossing ((F.comap (A.back 1)).isCut j) γ = 0 by
    obtain ⟨L, hL, hLP, A, Q, hQ, hQP, hQF, h⟩ := h Finset.univ
    refine ⟨L, hL, hLP, A, Q, hQ, hQP, hQF, fun i e he => ?_⟩
    rcases he with rfl | rfl
    · simpa [sgn] using h (i, true) (Finset.mem_univ _)
    · simpa [sgn] using h (i, false) (Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨∅, isCompact_empty, empty_disjoint P, AmbientIsotopy.refl, ∅, finite_empty, by simp,
      by simp, by simp⟩
  | insert k s _ ih =>
    obtain ⟨L₁, hL₁, hL₁P, A, Q, hQ, hQP, hQF, hw⟩ := ih
    set F₁ := F.comap (A.back 1) with hF₁
    have hPA : ∀ z ∈ P, A.back 1 z = z := fun z hz =>
      A.back_eq_self 1 fun h => disjoint_left.1 hL₁P h hz
    have hdis : Disjoint (P ∪ Q) F₁.union := by
      refine disjoint_union_left.2 ⟨disjoint_left.2 fun z hz h => ?_, hQF⟩
      rw [hF₁, F.union_comap, mem_preimage, hPA z hz] at h
      exact disjoint_left.1 hPF hz h
    -- the moved components still reach the base points, also without the tips
    have hF' : ∀ a ∉ F₁.union ∪ (P ∪ Q),
        ∃ x ∈ b, x ∈ closure (connectedComponentIn (F₁.union ∪ (P ∪ Q))ᶜ a) := by
      intro a ha
      let g : M ≃ₜ M := (A.back 1).symm
      have hg : ∀ w ∈ P, g w = w := fun w hw => (A.back 1).symm_apply_eq.2 (hPA w hw).symm
      have himg : g '' (F.union ∪ P)ᶜ = (F₁.union ∪ P)ᶜ := by
        rw [image_compl_eq g.bijective, image_union, image_congr hg, image_id', hF₁,
          F.union_comap, ← Homeomorph.preimage_symm]
        rfl
      have ha' : a ∈ g '' (F.union ∪ P)ᶜ := himg ▸ fun h => ha (h.imp id Or.inl)
      obtain ⟨a₀, ha₀, rfl⟩ := ha'
      obtain ⟨x, hxb, hx⟩ := hF a₀ ha₀
      refine ⟨x, hxb, ?_⟩
      set K := connectedComponentIn (F₁.union ∪ P)ᶜ (g a₀)
      have hK : x ∈ closure K := by
        rw [← hg x (hbP hxb), show K = g '' connectedComponentIn (F.union ∪ P)ᶜ a₀ by
          rw [g.image_connectedComponentIn ha₀, himg], ← g.image_closure]
        exact mem_image_of_mem _ hx
      have hKo : IsOpen K := (F₁.isClosed_union.union hP).isOpen_compl.connectedComponentIn
      have haK : g a₀ ∈ K := mem_connectedComponentIn fun h => ha (h.imp id Or.inl)
      have hsub : K \ Q ⊆ connectedComponentIn (F₁.union ∪ (P ∪ Q))ᶜ (g a₀) := by
        refine (Manifold.isPreconnected_diff_finite (I := I) hE hKo
          isPreconnected_connectedComponentIn
          (fun _ _ => BoundarylessManifold.isInteriorPoint (I := I)) hQ).subset_connectedComponentIn
          ⟨haK, fun h => ha (Or.inr (Or.inr h))⟩ fun z hz => ?_
        rintro (h | h | h)
        exacts [connectedComponentIn_subset _ _ hz.1 (Or.inl h),
          connectedComponentIn_subset _ _ hz.1 (Or.inr h), hz.2 h]
      exact closure_mono hsub
        (closure_minimal ((dense_compl_of_finite I hQ).open_subset_closure_inter hKo)
          isClosed_closure hK)
    have hsgn : sgn k.2 = 1 ∨ sgn k.2 = -1 := by cases k.2 <;> simp [sgn]
    obtain ⟨L₂, hL₂, hL₂P, D, q, hqP, hqF, x, hxb, hqU, γ, hγU, hγi, hγj⟩ :=
      exists_finger_of_closure (I := I) F₁ (hP.union hQ.isClosed)
        (hbP.trans subset_union_left) hdis hF' hU k.1 hsgn
    have h₁ : (L₁ ∪ L₂)ᶜ ⊆ L₁ᶜ := compl_subset_compl.2 subset_union_left
    obtain ⟨B, hB⟩ := (A.restrict h₁).exists_trans (compl_subset_compl.2 subset_union_right) D
    have hfun : ∀ j, (F.comap (B.back 1)).cut j = (F₁.comap (D.back 1)).cut j :=
      fun j => funext fun z => congrArg (F.cut j) (hB z).2
    have hDfix : ∀ t, ∀ z ∈ P ∪ Q, D.back t z = z := fun t z hz =>
      D.back_eq_self t fun h => disjoint_left.1 hL₂P h hz
    refine ⟨L₁ ∪ L₂, hL₁.union hL₂,
      disjoint_union_left.2 ⟨hL₁P, hL₂P.mono_right subset_union_left⟩, B, insert q Q, hQ.insert q,
      disjoint_left.2 fun z hz hzP => ?_, disjoint_left.2 fun z hz hzF => ?_, fun k' hk' => ?_⟩
    · rcases hz with rfl | hz
      · exact hqP (Or.inl hzP)
      · exact disjoint_left.1 hQP hz hzP
    · rw [F.union_comap, mem_preimage, (hB z).2] at hzF
      rcases hz with rfl | hz
      · rw [hF₁, F.union_comap] at hqF
        exact hqF hzF
      · rw [hDfix 1 z (Or.inr hz)] at hzF
        exact disjoint_left.1 hQF hz (by rw [hF₁, F.union_comap]; exact hzF)
    · rcases Finset.mem_insert.1 hk' with rfl | hk'
      · refine ⟨x, hxb, q, mem_insert _ _, hqU, γ, hγU, ?_, fun j hj => ?_⟩
        · rw [crossing_congr _ ((F₁.comap (D.back 1)).isCut k'.1) (hfun _) γ]
          exact hγi
        · rw [crossing_congr _ ((F₁.comap (D.back 1)).isCut j) (hfun _) γ]
          exact hγj j hj
      · obtain ⟨x', hx', y', hy', hyU, γ', hγ', h1, h2⟩ := hw k' hk'
        have hkeep : ∀ j, crossing ((F.comap (B.back 1)).isCut j) γ' =
            crossing (F₁.isCut j) γ' := fun j => by
          refine (crossing_congr ((F.comap (B.back 1)).isCut j)
            ((F₁.comap (D.back 1)).isCut j) (hfun j) γ').trans ?_
          exact crossing_comp_eq_self (e := D.back) D.continuous_back D.back_zero
            (F₁.isCut j) (fun t => hDfix t x' (Or.inl (hbP hx')))
            (fun t => hDfix t y' (Or.inr hy')) γ'
        exact ⟨x', hx', y', mem_insert_of_mem _ hy', hyU, γ', hγ', (hkeep _).trans h1,
          fun j hj => (hkeep j).trans (h2 j hj)⟩

end FarFloer.Isotopy

end
