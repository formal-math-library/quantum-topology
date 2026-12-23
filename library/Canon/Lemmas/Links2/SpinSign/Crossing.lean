/-
The sign of a framed link changes when a crossing is smoothed.
-/
import Canon.Lemmas.Links2.SpinSign.CrossingNeighbourhood
import Canon.Lemmas.Links2.SpinSign.LinkSign
import Canon.Lemmas.Skein.CoreComplement.TripleOpens

/-!
# The sign of a framed link and its smoothings

The sign of a framed link in a spin 3-manifold changes when a crossing is smoothed, in either way.

## Main result

* `Manifold.RigidSpinStructure.sign_skeinTriple`
-/

open Module Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.FrameSign

open Skein Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {S C : Set M}

/-- If a family of bands is covered by two disjoint closed sets, the bands in one of these sets form
a family. -/
theorem exists_bandSet_inter (hb : IsBandFamily I b) (hS : IsClosed S) (hC : IsClosed C)
    (hd : Disjoint S C) (hbSC : bandSet b ⊆ S ∪ C) : ∃ (k : ℕ) (f : Fin k → Fin n),
      Function.Injective f ∧ bandSet (fun i => b (f i)) = bandSet b ∩ C ∧
        ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ C → ∃ j, f j = i := by
  have key : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ C → band b i ⊆ C := fun i s t ht hst =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 (hb.isConnected_band i).isPreconnected S C hS hC
      ((subset_iUnion _ i).trans ((bandSet_eq_iUnion b).symm.subset.trans hbSC))
      (by rw [hd.inter_eq, inter_empty])).resolve_left fun h =>
        Set.disjoint_left.1 hd (h ⟨(s, t), ⟨trivial, abs_le.1 ht⟩, rfl⟩) hst
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // band b i ⊆ C}
  refine ⟨k, fun j => e.symm j, Subtype.val_injective.comp e.symm.injective, ?_,
    fun i s t ht hst => ⟨e ⟨i, key i s t ht hst⟩, by simp⟩⟩
  ext x
  constructor
  · rintro ⟨j, s, t, ht, rfl⟩
    exact ⟨⟨_, s, t, ht, rfl⟩, (e.symm j).2 ⟨(s, t), ⟨trivial, abs_le.1 ht⟩, rfl⟩⟩
  · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
    exact ⟨e ⟨i, key i s t ht hx⟩, s, t, ht, by simp⟩

variable [IsManifold I ∞ M] [T2Space M]

/-- If a framed link is covered by two disjoint closed sets, its part in one of these sets is a
framed link. -/
theorem exists_framedLink_inter (L : FramedLink I M) (hS : IsClosed S) (hC : IsClosed C)
    (hd : Disjoint S C) (hL : (L : Set M) ⊆ S ∪ C) :
    ∃ K : FramedLink I M, (K : Set M) = (L : Set M) ∩ C := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  obtain ⟨k, f, hf, hset, -⟩ := exists_bandSet_inter hb hS hC hd (hLb ▸ hL)
  exact ⟨⟨(L : Set M) ∩ C, k, _, hb.reindex hf, by rw [hset, hLb]⟩, rfl⟩

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}

/-- If the framed links of a skein triple are covered by two disjoint closed sets, one of which
contains the ball of the crossing, their parts in this set form a skein triple. -/
theorem exists_isSkeinTripleAt_inter
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) (hS : IsClosed S) (hC : IsClosed C)
    (hd : Disjoint S C) (hball : φ '' standardBall ⊆ C) (hp : (Lp : Set M) ⊆ S ∪ C)
    (h0 : (L0 : Set M) ⊆ S ∪ C) (hi : (Li : Set M) ⊆ S ∪ C) :
    ∃ (k : ℕ) (b' : Fin k → ℝ × ℝ → M) (j₁ j₂ : Fin k) (Kp K0 Ki : FramedLink I M),
      IsSkeinTripleAt o φ b' j₁ j₂ t₁ c₁ e₁ t₂ c₂ e₂ Kp K0 Ki ∧ (Kp : Set M) = (Lp : Set M) ∩ C ∧
        (K0 : Set M) = (L0 : Set M) ∩ C ∧ (Ki : Set M) = (Li : Set M) ∩ C := by
  obtain ⟨k, f, hf, hset, hfC⟩ := exists_bandSet_inter h.bands hS hC hd (h.coe_eq ▸ hp)
  have hz3 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hz1 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨j₁, rfl⟩ := hfC i₁ (t₁ + c₁ * 0) (e₁ * 0) (by simp)
    (hball (h.over 0 hz3 0 hz1 ▸ ⟨_, overStrip_mem_standardBall ⟨hz3, hz1⟩, rfl⟩))
  obtain ⟨j₂, rfl⟩ := hfC i₂ (t₂ + c₂ * 0) (e₂ * 0) (by simp)
    (hball (h.under 0 hz3 0 hz1 ▸ ⟨_, underStrip_mem_standardBall ⟨hz3, hz1⟩, rfl⟩))
  obtain ⟨K0, hK0⟩ := exists_framedLink_inter L0 hS hC hd h0
  obtain ⟨Ki, hKi⟩ := exists_framedLink_inter Li hS hC hd hi
  have hin : ∀ A : Set M, A ∩ C ∩ φ '' standardBall = A ∩ φ '' standardBall := fun A => by
    rw [inter_assoc, inter_eq_self_of_subset_right hball]
  refine ⟨k, _, j₁, j₂, ⟨(Lp : Set M) ∩ C, k, _, h.bands.reindex hf, by rw [hset, h.coe_eq]⟩, K0,
    Ki, ⟨h.ball, h.bands.reindex hf, (congrArg (· ∩ C) h.coe_eq).trans hset.symm, h.speed_over,
      h.side_over, h.over, h.speed_under, h.side_under, h.under, (hin _).trans h.inter_crossing,
      by rw [hK0, hin, h.inter_zero], by rw [hKi, hin, h.inter_infty], ?_, ?_⟩, rfl, hK0, hKi⟩
  · rw [hK0]
    exact inter_sdiff_right_comm.trans (h.diff_zero ▸ inter_sdiff_right_comm.symm)
  · rw [hKi]
    exact inter_sdiff_right_comm.trans (h.diff_infty ▸ inter_sdiff_right_comm.symm)

open Manifold.RigidSpinStructure in
/-- **Smoothing a crossing changes the sign** of a framed link, in either way. -/
theorem _root_.Manifold.RigidSpinStructure.sign_skeinTriple {σ : RigidSpinStructure o}
    (h : 3 = finrank ℝ E) (ht : IsSkeinTriple o Lp L0 Li) :
    σ.sign L0 = -σ.sign Lp ∧ σ.sign Li = -σ.sign Lp := by
  obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, ht⟩ := isSkeinTriple_iff_exists.1 ht
  obtain ⟨S, C, V, τ, hS, hC, hd, hp, hball, hV, hVc, hτ⟩ := exists_opens_crossing h ht
  -- away from the ball the three framed links agree
  have hout : ∀ {A : Set M}, (Lp : Set M) \ φ '' standardBall = A \ φ '' standardBall →
      A ⊆ S ∪ C ∧ A ∩ S = (Lp : Set M) ∩ S := by
    refine fun {A} hL => ⟨fun x hx => ?_, ?_⟩
    · by_cases hxb : x ∈ φ '' standardBall
      · exact Or.inr (hball hxb)
      · exact hp (hL.symm.subset ⟨hx, hxb⟩).1
    · have hS' : ∀ A : Set M, A ∩ S = A \ φ '' standardBall ∩ S := fun A => by
        rw [← inter_sdiff_right_comm,
          sdiff_eq_left.2 ((hd.mono_right hball).mono_left inter_subset_right)]
      rw [hS', ← hL, ← hS']
  obtain ⟨k, b', j₁, j₂, Kp, K0, Ki, hK, hKp, hK0, hKi⟩ := exists_isSkeinTripleAt_inter ht hS hC hd
    hball hp (hout ht.diff_zero).1 (hout ht.diff_infty).1
  obtain ⟨T, hT⟩ := exists_framedLink_inter Lp hC hS hd.symm (union_comm S C ▸ hp)
  have hmul : ∀ {L K : FramedLink I M}, (L : Set M) ⊆ S ∪ C → (L : Set M) ∩ S = (Lp : Set M) ∩ S →
      (K : Set M) = (L : Set M) ∩ C → σ.sign L = σ.sign K * σ.sign T :=
    fun {L K} h1 h2 h3 => sign_union h
      (h3 ▸ hT ▸ hd.symm.mono inter_subset_right inter_subset_right) (by
        rw [h3, hT, ← h2, ← inter_union_distrib_left, union_comm, inter_eq_self_of_subset_left h1])
  obtain ⟨Kp', K0', Ki', hK', hp', h0', hi'⟩ := CoreComplement.exists_isSkeinTriple_opens hK
    (hball.trans hV) (hKp ▸ inter_subset_right.trans hV) (hK0 ▸ inter_subset_right.trans hV)
    (hKi ▸ inter_subset_right.trans hV)
  obtain ⟨s, hs, -, hflip, -⟩ := exists_sign_opens σ hτ h
  obtain ⟨h0, h1⟩ := hflip _ _ _ _ hK'
  rw [hmul hp rfl hKp, hmul (hout ht.diff_zero).1 (hout ht.diff_zero).2 hK0,
    hmul (hout ht.diff_infty).1 (hout ht.diff_infty).2 hKi, sign_eq_of_forall h hs hp',
    sign_eq_of_forall h hs h0', sign_eq_of_forall h hs hi', h0, h1, neg_mul]
  exact ⟨rfl, rfl⟩

end Published2.Links.FrameSign
