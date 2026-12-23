/-
Disjoint good circles over a triangle of Arf invariant zero.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Annuli
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreCircle
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreHandles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleJoin
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleSpan
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Move
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ReversedChart
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SlideAnnuli
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SlideParity

/-!
# Good circles over a triangle

A handle of a surface in a four-manifold is bad if the frames along both its circles are odd.  A
handle slide changes two bad handles into two disjoint annuli with even frames which do not
disconnect the surface.  So disjoint handles of Arf invariant zero may be replaced by as many
disjoint good circles.

## Main definitions

* `HandleCalculus.Gompf.annulusCore`: the core of an annulus.

## Main results

* `HandleCalculus.Gompf.exists_isGoodCut`: good circles cut the part over a triangle of Arf
  invariant zero into a planar piece.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour CircleModel IsCircleTube thinCircle TurnBounds squash)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {M : ClosedFour}
  {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier}

/-- The core of an annulus. -/
def annulusCore (A : Circle × ℝ → S) : Set S :=
  range fun θ => A (θ, 0)

/-- The core is compact. -/
theorem IsAnnulus.isCompact_core {A : Circle × ℝ → S} (h : IsAnnulus o A) :
    IsCompact (annulusCore A) :=
  isCompact_range (h.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const))

namespace IsHandleSystem

variable {ι : Type*} {ε : ι → Circle × Circle → S}

/-- Two of the handles. -/
private theorem pair (h : IsHandleSystem o ε) {i j : ι} (hij : i ≠ j) :
    IsHandleSystem o ![ε i, ε j] where
  isLocalDiffeomorphAt := Fin.forall_fin_two.2
    ⟨h.isLocalDiffeomorphAt i, h.isLocalDiffeomorphAt j⟩
  preservesAt := Fin.forall_fin_two.2 ⟨h.preservesAt i, h.preservesAt j⟩
  injOn := Fin.forall_fin_two.2 ⟨h.injOn i, h.injOn j⟩
  disjoint a b hab := by
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, h.disjoint hij, h.disjoint hij.symm, absurd rfl hab]

/-- The circles of a handle are compact. -/
private theorem isCompact_image (h : IsHandleSystem o ε) (i : ι) : IsCompact (ε i '' wedge) :=
  isCompact_wedge.image_of_continuousOn fun p hp =>
    (h.isLocalDiffeomorphAt i p hp).contMDiffAt.continuousAt.continuousWithinAt

variable [T2Space S]

/-- The circles of a handle have no interior. -/
private theorem dense_compl (h : IsHandleSystem o ε) (i : ι) : Dense (ε i '' wedge)ᶜ := by
  obtain ⟨δ, hδ, hinj, hε⟩ := h.exists_thickWedge i isClosed_empty fun _ _ => id
  have hw : wedge ⊆ thickWedge δ := wedge_subset_thickWedge hδ.1
  have hd : Dense (wedgeᶜ : Set (Circle × Circle)) := by
    have : Nontrivial Circle := ⟨1, -1, fun h => by
      have := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at this⟩
    have := ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space (1 : Circle)
    have h1 : (wedgeᶜ : Set (Circle × Circle)) = {1}ᶜ ×ˢ {1}ᶜ := by
      ext p
      exact not_or
    rw [h1]
    exact (dense_compl_singleton 1).prod (dense_compl_singleton 1)
  intro x
  by_cases hx : x ∈ ε i '' wedge
  · obtain ⟨p, hp, rfl⟩ := hx
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨q, ⟨hqO, hqδ⟩, hq⟩ := mem_closure_iff_nhds.1 (hd p) _ (inter_mem
      ((hε p (hw hp)).1.contMDiffAt.continuousAt hO) ((isOpen_thickWedge δ).mem_nhds (hw hp)))
    refine ⟨ε i q, hqO, ?_⟩
    rintro ⟨q', hq', he⟩
    exact hq (hinj (hw hq') hqδ he ▸ hq')
  · exact subset_closure hx

variable (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
  (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)

include ht hti hto

/-- An annulus about a circle of a handle. -/
private theorem exists_isAnnulus (h : IsHandleSystem o ε) (i : ι)
    {P : Circle × ℝ → Circle × Circle}
    (hP : IsPositive (Surface.circleOrientation.prod Manifold.lineOrientation)
      (Surface.circleOrientation.prod Surface.circleOrientation) P)
    (hw : ∀ θ, P (θ, 0) ∈ wedge) (hi : Injective fun θ => P (θ, 0)) :
    ∃ A, IsAnnulus o A ∧ annulusCore A ⊆ ε i '' wedge ∧
      tubeParity (annulusTube t A) = tubeParity (annulusTube t (ε i ∘ P)) := by
  obtain ⟨A, hA, -, hAP⟩ := Gompf.exists_isAnnulus (A := ε i ∘ P) (U := univ) (o := o)
    (fun θ => (hP.1 _).comp _ _ (h.isLocalDiffeomorphAt i _ (hw θ)))
    (fun θ => (h.preservesAt i _ (hw θ)).comp (hP.2 _)
      ((h.isLocalDiffeomorphAt i _ (hw θ)).mdifferentiableAt (by simp))
      ((hP.1 _).mdifferentiableAt (by simp)))
    (fun θ θ' he => hi (h.injOn i (hw θ) (hw θ') he)) isOpen_univ fun _ => mem_univ _
  refine ⟨A, hA, ?_, (tubeParity_congr (eventually_mem_nhdsWithin.mono fun r hr =>
    (hA.isCircleTube ht hti hto).thin hr) fun θ => ?_).symm⟩
  · rintro _ ⟨θ, rfl⟩
    exact ⟨_, hw θ, (hAP θ).eq_of_nhds.symm⟩
  · have hc : Continuous fun p : CircleModel => ((p.2, -p.1 2) : Circle × ℝ) := by fun_prop
    have h1 := hc.tendsto (0, θ)
    simp only [PiLp.zero_apply, neg_zero] at h1
    filter_upwards [h1.eventually (hAP θ)] with p hp
    exact congrArg (fun x => t (x, _)) hp.symm

/-- One of the two circles of a good handle has a good tube. -/
private theorem exists_tubeParity_eq_zero (h : IsHandleSystem o ε) (i : ι)
    (ha : tubeParity (firstTube fun p => t (ε i p.1, p.2)) *
      tubeParity (secondTube fun p => t (ε i p.1, p.2)) = 0) :
    ∃ A, IsAnnulus o A ∧ annulusCore A ⊆ ε i '' wedge ∧ tubeParity (annulusTube t A) = 0 := by
  have hz : ∀ a b : ZMod 2, a * b = 0 → a = 0 ∨ b = 0 := by decide
  rcases hz _ _ ha with h0 | h0
  · obtain ⟨A, hA, hAi, h1⟩ := h.exists_isAnnulus ht hti hto i isPositive_exp.id_prodMap
      (fun θ => .inr Circle.exp_zero) fun θ θ' he => congrArg Prod.fst he
    exact ⟨A, hA, hAi, h1.trans h0⟩
  · obtain ⟨A, hA, hAi, h1⟩ := h.exists_isAnnulus ht hti hto i isPositive_secondAnnulus
      (fun θ => .inl (by simp)) fun θ θ' he => congrArg Prod.snd he
    refine ⟨A, hA, hAi, h1.trans (Eq.trans (congrArg _ (funext fun p => ?_)) h0)⟩
    simp only [annulusTube, comp_apply, secondTube, neg_neg]

end IsHandleSystem

/-- There are disjoint good annuli, one for each index in `s`, off the closed set `C`, whose cores
do not disconnect the surface together with `C`. -/
private def HasGoodAnnuli {ι : Type*} (o : Manifold.Orientation (𝓡 2) S)
    (t : S × EuclideanSpace ℝ (Fin 2) → M.carrier) (s : Finset ι) (C : Set S) : Prop :=
  ∃ A : ι → Circle × ℝ → S, (∀ i ∈ s, IsAnnulus o (A i) ∧ Disjoint (annulusCore (A i)) C ∧
    tubeParity (annulusTube t (A i)) = 0) ∧
    ((s : Set ι).Pairwise fun i j => Disjoint (annulusCore (A i)) (annulusCore (A j))) ∧
    IsPreconnected ((⋃ i ∈ s, annulusCore (A i)) ∪ C)ᶜ

/-- One more annulus. -/
private theorem HasGoodAnnuli.insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {C : Set S}
    {B : Circle × ℝ → S} (h : HasGoodAnnuli o t s (annulusCore B ∪ C)) {i : ι} (hi : i ∉ s)
    (hB : IsAnnulus o B) (hBC : Disjoint (annulusCore B) C)
    (hB0 : tubeParity (annulusTube t B) = 0) : HasGoodAnnuli o t (insert i s) C := by
  obtain ⟨A, hA, hAd, hAc⟩ := h
  have hne : ∀ j ∈ s, update A i B j = A j := fun j hj =>
    update_of_ne (by rintro rfl; exact hi hj) _ _
  have hd : ∀ j ∈ s, Disjoint (annulusCore B) (annulusCore (A j)) := fun j hj =>
    (disjoint_union_right.1 (hA j hj).2.1).1.symm
  refine ⟨update A i B, ?_, ?_, ?_⟩
  · rw [Finset.forall_mem_insert, update_self]
    exact ⟨⟨hB, hBC, hB0⟩, fun j hj => by
      rw [hne j hj]
      exact ⟨(hA j hj).1, (disjoint_union_right.1 (hA j hj).2.1).2, (hA j hj).2.2⟩⟩
  · rw [Finset.coe_insert]
    refine Set.Pairwise.insert (fun j hj k hk hjk => ?_) fun j hj _ => ?_
    · simp only [hne j hj, hne k hk]
      exact hAd hj hk hjk
    · simp only [hne j hj, update_self]
      exact ⟨hd j hj, (hd j hj).symm⟩
  · convert hAc using 2
    rw [Finset.set_biUnion_insert, update_self,
      iUnion₂_congr fun j hj => congrArg annulusCore (hne j hj), union_comm (annulusCore B),
      union_assoc]

/-- **Good circles.**  Disjoint handles of Arf invariant zero, which together with a closed set do
not disconnect the surface, may be replaced by as many disjoint good annuli. -/
private theorem IsHandleSystem.hasGoodAnnuli {ι : Type*} [DecidableEq ι]
    {ε : ι → Circle × Circle → S} [T2Space S] [ConnectedSpace S] [ConnectedSpace M.carrier]
    (hM : ∀ x : M.carrier, ¬TurnBounds univ x)
    (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
    (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)
    (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ range fun p => t (p, 0)) → γ.Nullhomotopic)
    (h : IsHandleSystem o ε) (s : Finset ι) {C : Set S} (hC : IsClosed C)
    (hd : ∀ i ∈ s, Disjoint (ε i '' wedge) C)
    (hc : IsPreconnected ((⋃ i ∈ s, ε i '' wedge) ∪ C)ᶜ)
    (ha : ∑ i ∈ s, tubeParity (firstTube fun p => t (ε i p.1, p.2)) *
      tubeParity (secondTube fun p => t (ε i p.1, p.2)) = 0) : HasGoodAnnuli o t s C := by
  induction s using Finset.strongInduction generalizing C with
  | _ s ih =>
    have hK : ∀ i, IsClosed (ε i '' wedge) := fun i => (h.isCompact_image i).isClosed
    by_cases hg : ∃ i ∈ s, tubeParity (firstTube fun p => t (ε i p.1, p.2)) *
        tubeParity (secondTube fun p => t (ε i p.1, p.2)) = 0
    · -- a good handle
      obtain ⟨i, hi, h0⟩ := hg
      obtain ⟨B, hB, hBi, hB0⟩ := h.exists_tubeParity_eq_zero ht hti hto i h0
      have hBC : Disjoint (annulusCore B) C := (hd i hi).mono_left hBi
      have hBc := hB.isCompact_core.isClosed
      have hO : IsOpen ((⋃ j ∈ s.erase i, ε j '' wedge) ∪ (annulusCore B ∪ C))ᶜ :=
        ((isClosed_biUnion_finset fun j _ => hK j).union (hBc.union hC)).isOpen_compl
      have hs := (congrArg (fun s : Finset ι => ⋃ j ∈ s, ε j '' wedge)
        (Finset.insert_erase hi)).symm
      rw [Finset.set_biUnion_insert] at hs
      rw [← Finset.insert_erase hi]
      refine (ih _ (Finset.erase_ssubset hi) (hBc.union hC) (fun j hj => disjoint_union_right.2
        ⟨(h.disjoint (Finset.ne_of_mem_erase hj)).mono_right hBi,
          hd j (Finset.mem_of_mem_erase hj)⟩) ?_ ?_).insert (Finset.notMem_erase i s) hB hBC hB0
      · refine hc.subset_closure ?_ (((h.dense_compl i).open_subset_closure_inter hO).trans
          (closure_mono ?_))
        · rw [hs]
          rintro x hx (hx' | hx' | hx')
          exacts [hx (.inl (.inr hx')), hx (.inl (.inl (hBi hx'))), hx (.inr hx')]
        · rw [hs]
          rintro x ⟨hx, hx'⟩ ((h | h) | h)
          exacts [hx' h, hx (.inl h), hx (.inr (.inr h))]
      · rwa [← Finset.add_sum_erase s _ hi, h0, zero_add] at ha
    · -- all handles are bad
      have hz : ∀ a b : ZMod 2, a * b ≠ 0 → a = 1 ∧ b = 1 := by decide
      have h1 := fun i hi => hz _ _ fun h0 => hg ⟨i, hi, h0⟩
      have h2 : ∀ i ∈ s, tubeParity (firstTube fun p => t (ε i p.1, p.2)) *
          tubeParity (secondTube fun p => t (ε i p.1, p.2)) = 1 := fun i hi => by
        rw [(h1 i hi).1, (h1 i hi).2, one_mul]
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact ⟨fun i q => ε i (q.1, 1), by simp, by simp, by simpa using hc⟩
      rw [← Finset.add_sum_erase s _ hi, h2 i hi] at ha
      rcases (s.erase i).eq_empty_or_nonempty with he | ⟨j, hj⟩
      · rw [he, Finset.sum_empty, add_zero] at ha
        exact absurd ha one_ne_zero
      have hjs := Finset.mem_of_mem_erase hj
      rw [← Finset.add_sum_erase _ _ hj, h2 j hjs, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add] at ha
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      set s' := (s.erase i).erase j with hs'
      have hs's : ∀ k ∈ s', k ∈ s ∧ k ≠ i ∧ k ≠ j := fun k hk =>
        ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk),
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk⟩
      have hs : s = insert j (insert i s') := by
        rw [Finset.insert_comm, Finset.insert_erase hj, Finset.insert_erase hi]
      set C' := (⋃ k ∈ s', ε k '' wedge) ∪ C
      have hC' : IsClosed C' := (isClosed_biUnion_finset fun k _ => hK k).union hC
      have hdC : Disjoint (ε i '' wedge ∪ ε j '' wedge) C' := by
        simp only [C', disjoint_union_left, disjoint_union_right, disjoint_iUnion₂_right]
        exact ⟨fun k hk => ⟨h.disjoint (hs's k hk).2.1.symm, h.disjoint (hs's k hk).2.2.symm⟩,
          hd i hi, hd j hjs⟩
      have hc' : IsPreconnected (ε i '' wedge ∪ ε j '' wedge ∪ C')ᶜ := by
        convert hc using 2
        rw [hs, Finset.set_biUnion_insert, Finset.set_biUnion_insert, ← union_assoc,
          ← union_assoc, union_comm (ε i '' wedge)]
      obtain ⟨E, r, hE⟩ := exists_isJoined (h.pair hij) hC' hdC hc'
      obtain ⟨A, B, hA, hB, hAB, hABC, hA0, hB0, hc''⟩ :=
        hE.exists_isAnnulus (h.pair hij) hC' hdC hc'
      have hcA : annulusCore A ⊆ range A := range_comp_subset_range _ A
      have hcB : annulusCore B ⊆ range B := range_comp_subset_range _ B
      simp only [C', disjoint_union_left, disjoint_union_right, disjoint_iUnion₂_right] at hABC
      have hA1 := (hE.tubeParity_annulusTube hM ht hti hto hn (h.pair hij) hA).1 hA0
      have hB1 := (hE.tubeParity_annulusTube hM ht hti hto hn (h.pair hij) hB).2 hB0
      rw [(h1 i hi).1, (h1 j hjs).1, CharTwo.add_self_eq_zero] at hA1
      rw [(h1 i hi).2, (h1 j hjs).2, CharTwo.add_self_eq_zero] at hB1
      rw [hs]
      refine ((ih s' ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hi))
        (C := annulusCore A ∪ (annulusCore B ∪ C))
        (hA.isCompact_core.isClosed.union (hB.isCompact_core.isClosed.union hC))
        (fun k hk => ?_) ?_ ha).insert (by simp [hs']) hA ?_ hA1).insert
          (by simp [hs', hij.symm]) hB ?_ hB1
      · simp only [disjoint_union_right]
        exact ⟨(hABC.1 k hk).1.symm.mono_right hcA, (hABC.1 k hk).2.symm.mono_right hcB,
          hd k (hs's k hk).1⟩
      · convert hc'' using 2
        show _ = annulusCore A ∪ annulusCore B ∪ _
        rw [union_assoc, union_left_comm, union_left_comm (⋃ k ∈ s', ε k '' wedge)]
      · exact disjoint_union_right.2 ⟨hAB.mono hcA hcB, hABC.2.1.mono_left hcA⟩
      · exact hABC.2.2.mono_left hcB

/-- **Good circles over a triangle.**  The part over the triangle `D` is given by a tube over a tube
about the triangle, and its handles have Arf invariant zero. -/
theorem exists_isGoodCut_of_tube [ConnectedSpace M.carrier] [ConnectedSpace S]
    (hM : ∀ x : M.carrier, ¬TurnBounds univ x) {N : ClosedFour} {f : C(M.carrier, N.carrier)}
    {D : Set N.carrier} (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, f (γ θ) ∈ D) → γ.Nullhomotopic)
    (hreg : ∀ y, f y ∈ D → IsStandardAt f (f y) ∨ IsRegularOver f D y) {g : ℕ}
    (hg : Surface.IsOfType ↥(f ⁻¹' D) g 1 0) {φ : CellModel 2 2 → N.carrier} (hφ : IsCellTube N φ)
    (hφD : ∀ p, φ p ∈ D ↔ p.2 = 0) (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
    (hti : Injective t)
    (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t) {R : ℝ}
    (htr : range (fun p => t (p, 0)) = f ⁻¹' (φ '' {p | ‖p.1‖ < R ∧ p.2 = 0})) {δ : ℝ}
    (hδ : 0 < δ) (htf : ∀ p v, ∃ x, f (t (p, v)) = φ (x, squash δ v))
    {ε : Fin g → Circle × Circle → S} (h : IsHandleSystem o ε)
    (ha : ∑ i, tubeParity (firstTube fun p => t (ε i p.1, p.2)) *
      tubeParity (secondTube fun p => t (ε i p.1, p.2)) = 0) :
    ∃ V : Fin g → CircleModel → M.carrier, IsGoodCut f D V := by
  have htc : Continuous fun p => t (p, 0) :=
    ht.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hi0 : Injective fun p => t (p, 0) := fun p q he => congrArg Prod.fst (hti he)
  have : T2Space S := .of_injective_continuous hi0 htc
  have hD : ∀ p, f (t (p, 0)) ∈ D := fun p => by
    obtain ⟨⟨x, v⟩, ⟨-, hv⟩, he⟩ := htr.subset (mem_range_self p)
    exact he ▸ (hφD _).2 hv
  have hc : ∀ s : Finset (Fin g), IsPreconnected (⋃ i ∈ s, ε i '' wedge)ᶜ := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isPreconnected_univ
    | @insert i s hi ih =>
      have h1 := h.isPreconnected_diff i (A := (⋃ i ∈ s, ε i '' wedge)ᶜ)
        (isClosed_biUnion_finset fun j _ => (h.isCompact_image j).isClosed).isOpen_compl ih
        (subset_compl_iff_disjoint_right.2 (disjoint_iUnion₂_right.2 fun j hj =>
          h.disjoint (by rintro rfl; exact hi hj)))
      rwa [Finset.set_biUnion_insert, compl_union, inter_comm, ← sdiff_eq]
  obtain ⟨A, hA, hAd, hAc⟩ := h.hasGoodAnnuli hM ht hti hto (fun γ hγ => hn γ fun θ => by
    obtain ⟨p, hp⟩ := hγ θ
    exact hp ▸ hD p) Finset.univ isClosed_empty (fun i _ => disjoint_empty _)
      (by simpa using hc Finset.univ) ha
  simp only [Finset.mem_univ, true_implies, disjoint_empty, true_and, iUnion_true, union_empty,
    Finset.coe_univ] at hA hAd hAc
  have hV : ∀ i, range (fun θ => annulusTube t (A i) (0, θ)) =
      (fun p => t (p, 0)) '' annulusCore (A i) := fun i => by
    rw [annulusCore, ← range_comp]
    exact congrArg range (funext fun θ => annulusTube_zero t (A i) θ)
  refine ⟨fun i => annulusTube t (A i), hreg, hg, fun i => (hA i).1.isCircleTube ht hti hto,
    fun i => (hA i).2, fun i j hij => ?_, ?_, φ, hφ, hφD, δ, hδ,
    fun i θ => .of_forall fun q => htf _ _⟩
  · simp only [hV, disjoint_image_iff hi0]
    exact hAd (mem_univ i) (mem_univ j) hij
  · have hF : IsPreconnected (f ⁻¹' D) := by
      have := hg.connectedSpace
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    have hU : IsOpen (φ '' {p | ‖p.1‖ < R}) := hφ.isLocalDiffeomorph.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
    have hFU : f ⁻¹' D ∩ f ⁻¹' (φ '' {p | ‖p.1‖ < R}) = range fun p => t (p, 0) := by
      rw [htr, ← preimage_inter]
      congr 1
      ext y
      constructor
      · rintro ⟨hy, p, hp, rfl⟩
        exact ⟨p, ⟨hp, (hφD p).1 hy⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hφD p).2 hp.2, p, hp.1, rfl⟩
    simp only [hV, ← image_iUnion]
    refine isPreconnected_diff_of_inter hF (hU.preimage f.continuous)
      ((isCompact_iUnion fun i => (hA i).1.isCompact_core).image htc).isClosed
      ((image_subset_range _ _).trans (hFU.symm.subset.trans inter_subset_right)) ?_
    rw [hFU, ← image_univ, ← image_sdiff hi0, ← compl_eq_univ_sdiff]
    exact hAc.image _ htc.continuousOn

/-- **Good circles over a triangle of Arf invariant zero.** -/
theorem exists_isGoodCut {N : ClosedFour} {T : TriangulationB N.carrier}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) {A : FurtherTheorems.StableTheory.FourOver N.carrier}
    (hA : IsAdmissible A) (hs : IsStandardOver A.map (skeleton T 2)) {s : T.Simplex 2}
    (ho : HasArf A.map (T.simplex s.1) 0) :
    ∃ (g : ℕ) (V : Fin g → CircleModel → A.space.carrier), IsGoodCut A.map (T.simplex s.1) V := by
  have := hA.connectedSpace
  have := contractibleSpace_simplex T s.2.1
  obtain ⟨φ, hφ, -, hφD, -, -, S, _, _, _, _, o, t, ht, hti, hto, htr, ⟨δ, hδ, htf⟩, g, ε, hε, hg,
    ha⟩ := HasArf.exists_fibreHandles hT (fun q hq => hs q (Nat.lt_succ_iff.1
      ((Finset.card_lt_card hq).trans_eq s.2.2))) isOpen_univ (fun _ _ => mem_univ _) ho one_lt_two
  refine ⟨g, exists_isGoodCut_of_tube hA.not_turnBounds (fun γ hγ => hA.injectiveOnLoops γ ?_) ho.1
    hg hφ hφD ht hti hto htr hδ htf hε ha.symm⟩
  let c : C(Circle, ↥(T.simplex s.1)) := ⟨fun θ => ⟨A.map (γ θ), hγ θ⟩, by fun_prop⟩
  exact ((id_nullhomotopic ↥(T.simplex s.1)).comp_left c).comp_right
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(T.simplex s.1), N.carrier))

end HandleCalculus.Gompf
