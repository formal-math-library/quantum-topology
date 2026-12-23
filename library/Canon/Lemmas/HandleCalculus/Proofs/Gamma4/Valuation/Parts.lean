/-
The two parts of a sphere in space which meets a standard box in a vertical cylinder.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Sides
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Induction

/-!
# The parts on the two sides of a neck

A compact connected set in `ℂ × ℝ` which every embedded circle separates and which meets a box
in the vertical unit cylinder is made up of the middle of the cylinder and two connected parts.

## Main results

* `HandleCalculus.Gamma4.exists_parts`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder cutBox SeparatedByCircles)

/-- Cylinders over intervals are connected. -/
theorem isConnected_cylinder {I : Set ℝ} (hI : Convex ℝ I) (hne : I.Nonempty) :
    IsConnected (cylinder I) := by
  have h : cylinder I = sphere (0 : ℂ) 1 ×ˢ I := by
    ext p; simp [cylinder]
  rw [h]
  exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).prod
    ⟨hne, hI.isPreconnected⟩

/-- Cylinders over closed intervals are compact. -/
theorem isCompact_cylinder (a b : ℝ) : IsCompact (cylinder (Icc a b)) := by
  have h : cylinder (Icc a b) = sphere (0 : ℂ) 1 ×ˢ Icc a b := by
    ext p; simp [cylinder]
  exact h ▸ (isCompact_sphere _ _).prod isCompact_Icc

/-- A point of the cylinder over heights between `-5` and `5` is in the box. -/
theorem cylinder_subset_cutBox {κ : ℝ} (hκ : 0 ≤ κ) {I : Set ℝ} (hI : I ⊆ Icc (-5) 5) :
    cylinder I ⊆ cutBox κ := fun _ hp =>
  Canon.Alexander.mem_cutBox hκ hp.1.le (hI hp.2).1 (hI hp.2).2

/-- **The parts on the two sides of a neck.** -/
theorem exists_parts {S : Set (ℂ × ℝ)} (hS : IsCompact S) (hc : IsConnected S)
    (hsep : SeparatedByCircles S) {κ : ℝ} (hκ : 0 < κ)
    (hbox : S ∩ cutBox κ = cylinder (Icc (-5) 5)) :
    ∃ P Q : Set (ℂ × ℝ), IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧
      P ∩ cutBox κ = cylinder (Icc 2 5) ∧ Q ∩ cutBox κ = cylinder (Icc (-5) (-2)) ∧
      S = P ∪ cylinder (Icc (-2) 2) ∪ Q ∧ IsPreconnected P ∧ IsPreconnected Q := by
  set C : Set (ℂ × ℝ) := cylinder {0}
  have hcylS : ∀ {I : Set ℝ}, I ⊆ Icc (-5) 5 → cylinder I ⊆ S := fun hI p hp =>
    (hbox.symm ▸ ⟨hp.1, hI hp.2⟩ : p ∈ S ∩ cutBox κ).1
  have hCS : C ⊆ S := hcylS (by simp)
  have hCc : IsClosed C := by
    simpa [C, Icc_self] using (isCompact_cylinder 0 0).isClosed
  have hne : ¬ IsPreconnected (S \ C) := by
    have e : C = (fun z : ℂ => (z, (0 : ℝ))) '' sphere 0 1 := by
      ext ⟨x, z⟩
      simp only [C, cylinder, mem_ofPred_eq, mem_singleton_iff, mem_image, mem_sphere_zero_iff_norm,
        Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨x, h1, rfl, h2.symm⟩, fun ⟨w, hw, e1, e2⟩ => ⟨e1 ▸ hw, e2.symm⟩⟩
    rw [e] at hCS ⊢
    exact hsep _ (continuous_id.prodMk continuous_const).continuousOn
      (fun a _ b _ h => congrArg Prod.fst h) hCS
  simp only [IsPreconnected, not_forall] at hne
  obtain ⟨U, V, hU, hV, hUV, hUne, hVne, hmeet⟩ := hne
  have hhalf : ∀ I : Set ℝ, Convex ℝ I → I.Nonempty → I ⊆ Icc (-5) 5 → (0 : ℝ) ∉ I →
      cylinder I ⊆ U ∨ cylinder I ⊆ V := fun I hI hIne hI' h0 =>
    isPreconnected_iff_subset_of_disjoint.1 (isConnected_cylinder hI hIne).isPreconnected U V hU hV
      (fun p hp => hUV ⟨hcylS hI' hp, fun h => h0 ((h.2 : p.2 = 0) ▸ hp.2)⟩)
      (eq_empty_iff_forall_notMem.2 fun p ⟨hp, hpUV⟩ =>
        hmeet ⟨p, ⟨hcylS hI' hp, fun h => h0 ((h.2 : p.2 = 0) ▸ hp.2)⟩, hpUV⟩)
  set Hu : Set (ℂ × ℝ) := cylinder (Ioc 0 5)
  set Hl : Set (ℂ × ℝ) := cylinder (Ico (-5) 0)
  have hboth : ∀ A B : Set (ℂ × ℝ), IsOpen A → IsOpen B → S \ C ⊆ A ∪ B →
      ((S \ C) ∩ B).Nonempty → ¬ ((S \ C) ∩ (A ∩ B)).Nonempty → Hu ⊆ A → Hl ⊆ A → False := by
    intro A B hA hB hcov ⟨q, hq, hqB⟩ hmeet hu hl
    set N : Set (ℂ × ℝ) := ball 0 (1 + κ) ×ˢ Ioo (-5) 5
    have hN : S ∩ N ⊆ cylinder (Ioo (-5) 5) := fun p hp => by
      have hb : p ∈ cylinder (Icc (-5) 5) :=
        hbox ▸ ⟨hp.1, ball_subset_closedBall hp.2.1, Ioo_subset_Icc_self hp.2.2⟩
      exact ⟨hb.1, hp.2.2⟩
    have hone : ((1 : ℂ), (0 : ℝ)) ∈ C := by simp [C, cylinder]
    obtain ⟨p, hpS, hpA, hpB, hpC⟩ := hc.isPreconnected (A ∪ N) (B \ C)
      (hA.union (isOpen_ball.prod isOpen_Ioo)) (hB.sdiff hCc) (fun p hp => by
        by_cases hpC : p ∈ C
        · refine Or.inl (Or.inr ⟨?_, ?_⟩)
          · rw [mem_ball_zero_iff, hpC.1]; linarith
          · rw [show p.2 = 0 from hpC.2]; norm_num
        · exact (hcov ⟨hp, hpC⟩).imp Or.inl fun h => ⟨h, hpC⟩)
      ⟨_, hCS hone, Or.inr ⟨by simp [hκ], by simp⟩⟩
      ⟨q, hq.1, hqB, hq.2⟩
    refine hmeet ⟨p, ⟨hpS, hpC⟩, hpA.elim id fun hpN => ?_, hpB⟩
    obtain ⟨h1, h2⟩ := hN ⟨hpS, hpN⟩
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact hl ⟨h1, h2.1.le, h⟩
    · exact absurd ⟨h1, h⟩ hpC
    · exact hu ⟨h1, h, h2.2.le⟩
  have hgoal : ∀ A B : Set (ℂ × ℝ), IsOpen A → IsOpen B → S \ C ⊆ A ∪ B →
      ¬ ((S \ C) ∩ (A ∩ B)).Nonempty → Hu ⊆ A → Hl ⊆ B →
      ∃ P Q : Set (ℂ × ℝ), IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧
        P ∩ cutBox κ = cylinder (Icc 2 5) ∧ Q ∩ cutBox κ = cylinder (Icc (-5) (-2)) ∧
        S = P ∪ cylinder (Icc (-2) 2) ∪ Q ∧ IsPreconnected P ∧ IsPreconnected Q := by
    intro A B hA hB hcov hmeet hu hl
    set T : Set (ℂ × ℝ) := S \ (ball 0 (1 + κ) ×ˢ Ioo (-2) 2)
    have hT : IsCompact T := hS.diff (isOpen_ball.prod isOpen_Ioo)
    have hTC : T ⊆ S \ C := fun p hp => ⟨hp.1, fun h => hp.2 ⟨by
      rw [mem_ball_zero_iff, h.1]; linarith, by rw [show p.2 = 0 from h.2]; norm_num⟩⟩
    have hdisj : ∀ p ∈ T, p ∈ A → p ∉ B := fun p hp ha hb => hmeet ⟨p, hTC hp, ha, hb⟩
    have hTcyl : ∀ p ∈ T, p ∈ cutBox κ → ‖p.1‖ = 1 ∧
        (p.2 ∈ Icc 2 5 ∨ p.2 ∈ Icc (-5) (-2)) := fun p hp hb => by
      obtain ⟨h1, h2⟩ : p ∈ cylinder (Icc (-5) 5) := hbox ▸ ⟨hp.1, hb⟩
      refine ⟨h1, ?_⟩
      by_contra h
      rw [not_or, mem_Icc, mem_Icc] at h
      exact hp.2 ⟨by rw [mem_ball_zero_iff, h1]; linarith,
        not_le.1 fun h' => h.2 ⟨h2.1, h'⟩, not_le.1 fun h' => h.1 ⟨h', h2.2⟩⟩
    have hmemT : ∀ p, ‖p.1‖ = 1 → p.2 ∈ Icc 2 5 ∨ p.2 ∈ Icc (-5) (-2) → p ∈ T := fun p h1 h2 =>
      ⟨hcylS Subset.rfl ⟨h1, by rcases h2 with h | h <;> constructor <;> linarith [h.1, h.2]⟩,
        fun h => by rcases h2 with h' | h' <;> linarith [h.2.1, h.2.2, h'.1, h'.2]⟩
    have e1 : T \ B ∩ cutBox κ = cylinder (Icc 2 5) := by
      ext p
      refine ⟨fun ⟨⟨hp, hpB⟩, hb⟩ => ?_, fun ⟨h1, h2⟩ => ⟨⟨hmemT p h1 (Or.inl h2), fun hpB =>
        hdisj p (hmemT p h1 (Or.inl h2)) (hu ⟨h1, by linarith [h2.1], h2.2⟩) hpB⟩,
        cylinder_subset_cutBox hκ.le Subset.rfl ⟨h1, by constructor <;> linarith [h2.1, h2.2]⟩⟩⟩
      obtain ⟨h1, h2⟩ := hTcyl p hp hb
      exact ⟨h1, h2.resolve_right fun h => hpB (hl ⟨h1, h.1, by linarith [h.2]⟩)⟩
    have e2 : T \ A ∩ cutBox κ = cylinder (Icc (-5) (-2)) := by
      ext p
      refine ⟨fun ⟨⟨hp, hpA⟩, hb⟩ => ?_, fun ⟨h1, h2⟩ => ⟨⟨hmemT p h1 (Or.inr h2), fun hpA =>
        hdisj p (hmemT p h1 (Or.inr h2)) hpA (hl ⟨h1, h2.1, by linarith [h2.2]⟩)⟩,
        cylinder_subset_cutBox hκ.le Subset.rfl ⟨h1, by constructor <;> linarith [h2.1, h2.2]⟩⟩⟩
      obtain ⟨h1, h2⟩ := hTcyl p hp hb
      exact ⟨h1, h2.resolve_left fun h => hpA (hu ⟨h1, by linarith [h.1], h.2⟩)⟩
    have e : S = T \ B ∪ cylinder (Icc (-2) 2) ∪ T \ A := by
      refine Subset.antisymm (fun p hp => ?_) (union_subset (union_subset (fun p hp => hp.1.1)
        (hcylS (Icc_subset_Icc (by norm_num) (by norm_num)))) fun p hp => hp.1.1)
      by_cases hN : p ∈ ball (0 : ℂ) (1 + κ) ×ˢ Ioo (-2 : ℝ) 2
      · have hb : p ∈ cylinder (Icc (-5) 5) := hbox ▸ ⟨hp, ball_subset_closedBall hN.1,
          by linarith [hN.2.1], by linarith [hN.2.2]⟩
        exact Or.inl (Or.inr ⟨hb.1, Ioo_subset_Icc_self hN.2⟩)
      · by_cases hB' : p ∈ B
        · exact Or.inr ⟨⟨hp, hN⟩, fun hA' => hdisj p ⟨hp, hN⟩ hA' hB'⟩
        · exact Or.inl (Or.inl ⟨⟨hp, hN⟩, hB'⟩)
    have hdPQ : Disjoint (T \ B) (T \ A) := disjoint_left.2 fun p hp hp' =>
      (hcov (hTC hp.1)).elim hp'.2 hp.2
    -- connectedness of a part, the other one and the middle serving as a bridge
    have hpre : ∀ (P R : Set (ℂ × ℝ)) (z : ℝ), IsCompact P → IsCompact R →
        S = P ∪ R → P ∩ R ⊆ cylinder {z} → cylinder {z} ⊆ P → cylinder {z} ⊆ R →
        IsPreconnected P := by
      intro P R z hP hR he hPR hzP hzR
      rw [isPreconnected_closed_iff]
      intro t t' ht ht' hcov ⟨a, haP, hat⟩ ⟨b, hbP, hbt⟩
      by_contra hno
      have hsub : cylinder {z} ⊆ t ∨ cylinder {z} ⊆ t' := by
        rcases isPreconnected_iff_subset_of_fully_disjoint_closed (s := cylinder {z})
          (by simpa [Icc_self] using (isCompact_cylinder z z).isClosed) |>.1
          (isConnected_cylinder (convex_singleton z) (singleton_nonempty z)).isPreconnected
          (t ∩ P) (t' ∩ P) (ht.inter hP.isClosed) (ht'.inter hP.isClosed)
          (fun p hp => (hcov (hzP hp)).imp (fun h => ⟨h, hzP hp⟩) fun h => ⟨h, hzP hp⟩)
          (disjoint_left.2 fun p hp hp' => hno ⟨p, hp.2, hp.1, hp'.1⟩) with h | h
        · exact Or.inl fun p hp => (h hp).1
        · exact Or.inr fun p hp => (h hp).1
      have key : ∀ t t' : Set (ℂ × ℝ), IsClosed t → IsClosed t' → P ⊆ t ∪ t' →
          cylinder {z} ⊆ t → ∀ b ∈ P, b ∈ t' → (P ∩ (t ∩ t')).Nonempty := by
        intro t t' ht ht' hcov hzt b hbP hbt
        have hzne := (isConnected_cylinder (convex_singleton z) (singleton_nonempty z)).nonempty
        obtain ⟨p, hpS, hp1, hp2⟩ := isPreconnected_closed_iff.1 hc.isPreconnected (t ∩ P ∪ R)
          (t' ∩ P) ((ht.inter hP.isClosed).union hR.isClosed) (ht'.inter hP.isClosed)
          (fun p hp => by
            rcases (he ▸ hp : p ∈ P ∪ R) with h | h
            · exact (hcov h).imp (fun h' => Or.inl ⟨h', h⟩) fun h' => ⟨h', h⟩
            · exact Or.inl (Or.inr h))
          (hzne.imp fun p hp => ⟨he ▸ Or.inr (hzR hp), Or.inr (hzR hp)⟩)
          ⟨b, he ▸ Or.inl hbP, hbt, hbP⟩
        exact ⟨p, hp2.2, hp1.elim And.left fun h => hzt (hPR ⟨hp2.2, h⟩), hp2.1⟩
      rcases hsub with h | h
      · exact hno (key t t' ht ht' hcov h b hbP hbt)
      · exact hno ((key t' t ht' ht (union_comm t t' ▸ hcov) h a haP hat).imp
          fun p hp => ⟨hp.1, hp.2.2, hp.2.1⟩)
    have hA' : IsCompact (T \ B) := hT.diff hB
    have hB' : IsCompact (T \ A) := hT.diff hA
    have hmid := isCompact_cylinder (-2) 2
    have hrim : ∀ z : ℝ, z ∈ Icc (-2) 2 → cylinder {z} ⊆ cylinder (Icc (-2) 2) :=
      fun z hz p hp => ⟨hp.1, (hp.2 : p.2 = z) ▸ hz⟩
    refine ⟨T \ B, T \ A, hA', hB', hdPQ, e1, e2, e, ?_, ?_⟩
    · refine hpre (T \ B) (cylinder (Icc (-2) 2) ∪ T \ A) 2 hA' (hmid.union hB')
        (by rw [← union_assoc]; exact e) (fun p hp => ?_) (fun p hp => ?_)
        fun p hp => Or.inl (hrim 2 (by norm_num) hp)
      · rcases hp.2 with h | h
        · obtain ⟨-, h2⟩ : p ∈ cylinder (Icc 2 5) := e1 ▸ ⟨hp.1, cylinder_subset_cutBox hκ.le
            (Icc_subset_Icc (by norm_num) (by norm_num)) h⟩
          exact ⟨h.1, le_antisymm h.2.2 h2.1⟩
        · exact absurd h (disjoint_left.1 hdPQ hp.1)
      · exact (e1.symm ▸ ⟨hp.1, by rw [show p.2 = 2 from hp.2]; norm_num⟩ :
          p ∈ T \ B ∩ cutBox κ).1
    · refine hpre (T \ A) (T \ B ∪ cylinder (Icc (-2) 2)) (-2) hB' (hA'.union hmid)
        (by rw [union_comm (T \ A)]; exact e) (fun p hp => ?_) (fun p hp => ?_)
        fun p hp => Or.inr (hrim (-2) (by norm_num) hp)
      · rcases hp.2 with h | h
        · exact absurd hp.1 (disjoint_left.1 hdPQ h)
        · obtain ⟨-, h2⟩ : p ∈ cylinder (Icc (-5) (-2)) := e2 ▸ ⟨hp.1, cylinder_subset_cutBox hκ.le
            (Icc_subset_Icc (by norm_num) (by norm_num)) h⟩
          exact ⟨h.1, le_antisymm h2.2 h.2.1⟩
      · exact (e2.symm ▸ ⟨hp.1, by rw [show p.2 = -2 from hp.2]; norm_num⟩ :
          p ∈ T \ A ∩ cutBox κ).1
  have hUne' : ((S \ C) ∩ U).Nonempty := hUne
  rcases hhalf (Ioc 0 5) (convex_Ioc _ _) ⟨1, by norm_num⟩ (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (by simp) with hu | hu <;>
    rcases hhalf (Ico (-5) 0) (convex_Ico _ _) ⟨-1, by norm_num⟩
      (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (by simp) with hl | hl
  · exact absurd (hboth U V hU hV hUV hVne hmeet hu hl) not_false
  · exact hgoal U V hU hV hUV hmeet hu hl
  · exact hgoal V U hV hU (union_comm U V ▸ hUV) (inter_comm U V ▸ hmeet) hu hl
  · exact absurd (hboth V U hV hU (union_comm U V ▸ hUV) hUne' (inter_comm U V ▸ hmeet) hu hl)
      not_false

end HandleCalculus.Gamma4

end
