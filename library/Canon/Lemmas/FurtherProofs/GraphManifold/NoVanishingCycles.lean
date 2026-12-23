/-
Taut foliations without compact leaves have no vanishing cycles.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafUniversalCover
import Canon.Lemmas.FurtherProofs.GraphManifold.SimpleChain
import Canon.Lemmas.FurtherProofs.GraphManifold.TightChain

/-!
# There are no vanishing cycles

A loop in a leaf of a taut foliation that is a limit of loops which close up in the leaf planes
closes up in its leaf plane.  The proof is by induction on the number of steps.  A shortest
counterexample is a limit of a family of loops along a transversal that do not touch themselves, and
of these either all close up or none does.

## Main results

* `exists_noVanishing`: there are no vanishing cycles.
-/

open Set Filter Topology Topology.Pseudogroup

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] [CompactSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {T : Type*} [MetricSpace T] {γ : C(T, Y)} {E ε r ρ s v w : ℝ}

/-- Chains whose ends are near and have close images close up by a step. -/
theorem exists_isStep_of_dist_lt (hS : IsCoorientation F S) (hE : IsBoxSize S E) (hsE : s < E)
    (hr : 0 < r) (hρ : 0 < ρ) (hv : 0 < v) (hvw : v < w) :
    ∃ ω > 0, ∀ q : ℂ → Y, IsLeafPlane F q → ∀ a b c, IsStep γ r ρ q v a b → IsNear q s a c →
      dist (q a) (q c) < ω → IsStep γ r ρ q w c a := by
  obtain ⟨u, hvu, huw⟩ := exists_between hvw
  obtain ⟨θ, hθ, H⟩ := exists_isSmallPath_of_close γ hr hρ hv hvu
  obtain ⟨ω, hω, hωθ⟩ := exists_isNear_of_dist_lt hS hE hsE hθ
  refine ⟨ω, hω, fun q hq a b c ⟨v', hv', δ, hδ⟩ hac hd => ?_⟩
  obtain ⟨e, he⟩ := hωθ q hq a c hac hd
  exact IsStep.symm ⟨u, huw, e, H q q a b a c δ e (hδ.mono hr hv'.le) fun t =>
    ⟨0, by simpa using he t 0⟩⟩

/-- **There are no vanishing cycles.** -/
theorem exists_noVanishing [CompactSpace T]
    (hF : ∀ C : Set (Leafwise F), IsOpen C → C.Nonempty → ¬ IsCompact C) (hS : IsCoorientation F S)
    (hE : IsBoxSize S E) (hE0 : 0 < E) (hγ : IsDenseTransversal F ε γ) (hε : 16 * ε ≤ E)
    (hρ : 0 < ρ) : ∃ r > 0, ∃ s ≥ r, 16 * s ≤ E ∧ ∀ m, NoVanishing F γ r ρ s m := by
  obtain ⟨s, hs, hsE, r, hr, hrs, η₀, hη₀, H⟩ := exists_isNear_of_isTight hS hE hE0 hγ hε hρ
  obtain ⟨ω, hω, hωs⟩ := exists_isNear_of_dist_lt hS hE (r := 3 * s) (by linarith) hs
  refine ⟨r, hr, s, hrs, hsE, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rintro J l _ p q hp hq _ _ ha ⟨z, rfl, rfl, hz⟩ hab hclose
    rcases m.eq_zero_or_pos with rfl | hm
    · rfl
    by_contra hne
    -- a family of leaf planes
    obtain ⟨κ, hκ, hκ0, hlev⟩ := hS.exists_levels (p (z 0).1)
    choose P hP hP0 using fun h : ℝ => exists_isLeafPlane hF (κ h)
    obtain ⟨X, hX0, hX, hXn⟩ := hp.exists_slides_subset hS hP (l := 𝓝 0) (a := (z 0).1)
      (x := fun _ => 0) (by simpa [hP0, ← hκ0] using hκ.tendsto 0)
    -- a common size of the steps
    obtain ⟨v, hv, hv1⟩ : ∃ v, (∀ i < m, IsStep γ r ρ p v (z i).1 (z (i + 1)).1) ∧ v < 1 :=
      (((eventually_all_finite (l := 𝓝[<] 1) (finite_Iio m)).2 fun i hi => by
        obtain ⟨v, hv, h⟩ := (hz i hi).1
        exact mem_of_superset (Ioo_mem_nhdsLT hv) fun u hu => ⟨v, hu.1, h⟩).and
          self_mem_nhdsWithin).exists
    have hv0 : 0 < v := by
      obtain ⟨u, hu, δ, hδ⟩ := hv 0 hm
      exact (hδ.pos hr).trans hu
    obtain ⟨w, hvw, hw⟩ := exists_between hv1
    obtain ⟨ω', hω', hωw⟩ :=
      exists_isStep_of_dist_lt (γ := γ) hS hE (s := s) (by linarith) hr hρ hv0 hvw
    obtain ⟨η, hη, hηη, hηω, hηω'⟩ : ∃ η > 0, η ≤ η₀ ∧ 2 * η ≤ ω ∧ 2 * η ≤ ω' :=
      ⟨min η₀ (min (ω / 2) (ω' / 2)), by positivity, by simp, by
        linarith [min_le_right η₀ (min (ω / 2) (ω' / 2)), min_le_left (ω / 2) (ω' / 2)], by
        linarith [min_le_right η₀ (min (ω / 2) (ω' / 2)), min_le_right (ω / 2) (ω' / 2)]⟩
    have h1 : ∀ᶠ h in 𝓝 0, ∀ i < m, IsStep γ r ρ (P h) v (X (z i).1 h) (X (z (i + 1)).1 h) :=
      (eventually_all_finite (finite_Iio m)).2 fun i hi =>
        (hv i hi).eventually_of_slides hr hρ (hXn _ _)
    have h2 : ∀ᶠ h in 𝓝 0, ∀ i ≤ m, dist (P h (X (z i).1 h)) (p (z i).1) < η :=
      (eventually_all_finite (finite_Iic m)).2 fun i _ =>
        (hX _).eventually (Metric.ball_mem_nhds _ hη)
    have hn : ∀ {q a b}, IsStep γ r ρ q v a b → IsNear q s a b := fun h =>
      (h.isNear hr).mono ((mul_le_of_le_one_left hr.le hv1.le).trans hrs)
    have h3 := eventually_not_isStep hS hE hr (by linarith) hrs hρ hw hp hP ih
      (c := fun i => (z i).1) (x := fun i => X (z i).1) (fun i _ => hX _)
      (fun i hi => ⟨(hz i hi).1, h1.mono fun h hh => hn (hh i hi), hX _⟩) hab hne
    obtain ⟨θ, hθ, hU⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
    have hd : ∀ h ∈ Metric.ball (0 : ℝ) θ,
        dist (P h (X (z 0).1 h)) (P h (X (z m).1 h)) < 2 * η := fun h hh => by
      have h4 := (hU h hh).2.1 0 (Nat.zero_le m)
      rw [hab] at h4
      linarith [dist_triangle_right (P h (X (z 0).1 h)) (P h (X (z m).1 h)) (p (z m).1),
        (hU h hh).2.1 m le_rfl]
    have hT : ∀ h ∈ Metric.ball (0 : ℝ) θ, IsTight γ r ρ s w η₀ m (fun i => p (z i).1) (P h)
        fun i => X (z i).1 h := fun h hh =>
      { isStep := fun i hi => ((hU h hh).1 i hi).mono hvw.le
        dist_lt := fun i hi => ((hU h hh).2.1 i hi).trans_le hηη
        isStep_of_isNear := fun h4 => hωw _ (hP h) _ _ _ ((hU h hh).1 0 hm) h4
          ((hd h hh).trans_le hηω')
        not_isStep := fun h4 i hi j hj hij b hib hjb => by
          rcases hij with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · exact (hU h hh).2.2 h4 i hi j hj h5 h6 b hib hjb
          · exact (hU h hh).2.2 h4 j hj i hi h5 h6 b hjb hib }
    -- one of the chains closes up
    obtain ⟨h, hh, hclosed⟩ : ∃ h ∈ Metric.ball (0 : ℝ) θ,
        IsNear (P h) s (X (z 0).1 h) (X (z m).1 h) := by
      have h4 : ∀ i ≤ m, Tendsto (fun j => q j ((z i).2 j)) l (𝓝 (p (z i).1))
        | 0, _ => ha
        | i + 1, hi => (hz i hi).2.2
      have h5 : ∀ᶠ j in l, ∀ i ≤ m, dist (q j ((z i).2 j)) (p (z i).1) < ω - η :=
        (eventually_all_finite (finite_Iic m)).2 fun i hi =>
          (h4 i hi).eventually (Metric.ball_mem_nhds _ (by linarith))
      obtain ⟨j, hj, hj5, hj0, h, hhθ, hh⟩ := (((eventually_all_finite (finite_Iio m)).2
        fun i hi => (hz i hi).2.1).and (h5.and (hclose.and
          (ha.eventually (hlev (min θ s) (by positivity)))))).exists
      have hhU : h ∈ Metric.ball (0 : ℝ) θ := by simpa using hhθ.trans_le (min_le_left _ _)
      obtain ⟨b, hb, hjb⟩ := IsNear.exists_lift hh (hq j) rfl
      obtain ⟨e, heb, he⟩ := (hq j).exists_map (hP h) (a := b) (b := 0)
        ((hP0 h).trans ((Leafwise.of F).injective hb).symm)
      have h6 := isNear_of_chain (hωs _ (hP h)) (x := fun i => e ((z i).2 j))
        (y := fun i => X (z i).1 h) (fun i hi => (hj i hi).map e.continuous he)
        (fun i hi => hn ((hU h hhU).1 i hi)) (fun i hi => by
          rw [he]
          linarith [dist_triangle_right (q j ((z i).2 j)) (P h (X (z i).1 h)) (p (z i).1), hj5 i hi,
            (hU h hhU).2.1 i hi]) (by
          have h7 := IsNear.map (hjb.mono (min_le_right _ _)) e.continuous he
          rwa [heb, ← congrFun hX0 h] at h7)
      exact ⟨h, hhU, hωs _ (hP h) _ _ ((((h6 0 (Nat.zero_le m)).symm.trans (hj0.map e.continuous
        he)).trans (h6 m le_rfl)).mono (by linarith)) ((hd h hhU).trans_le hηω)⟩
    -- so all do
    have h0 := H w hw.le m _ hab P hP (fun i => X (z i).1) (by simpa [hX0, hP0] using hκ) _
      Metric.isOpen_ball (convex_ball 0 θ).isPreconnected hT h hh hclosed 0
      (Metric.mem_ball_self hθ)
    obtain ⟨e, he0, he⟩ := (hP 0).exists_map hp (a := 0) (b := (z 0).1) (by rw [hP0, hκ0])
    have h4 := isNear_of_chain (hωs p hp) (x := fun i => (z i).1) (y := fun i => e (X (z i).1 0))
      (fun i hi => hn (hv i hi)) (fun i hi => (hn ((hU 0 (Metric.mem_ball_self hθ)).1 i hi)).map
        e.continuous he) (fun i hi => by
        rw [he, dist_comm]
        linarith [(hU 0 (Metric.mem_ball_self hθ)).2.1 i hi]) (by
        simpa [hX0, he0] using IsNear.refl p hs (z 0).1) m le_rfl
    have h5 := h0.map e.continuous he
    rw [hX0, he0] at h5
    exact hne (hp.eq_of_isNear hS hE ((h5.trans h4.symm).mono (by linarith)) hab)

end FurtherProofs.GraphManifold
