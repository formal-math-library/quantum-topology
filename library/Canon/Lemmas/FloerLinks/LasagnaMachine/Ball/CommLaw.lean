/-
The lasagna machine without quantum degrees: products for balls from products on separated links
(Ball, CommLaw).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Comm
import Canon.Lemmas.Lasagna.GlTwo.Ball.CommLaw

/-!
# Without quantum degrees: products for balls from products on separated links

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Ball.CommLaw`,
whose other lemmas are used as they are.

## Main definitions and results

* `SphereTheory.ballProd_comm`
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)
  {L K M : SpaceLink} {o o' : R3} {ρ ρ' : ℝ}

/-- **Two insertions commute with the Koszul sign.** -/
theorem SphereTheory.ballProd_comm (h : IsBallSplit L K o ρ) (h' : IsBallSplit L M o' ρ')
    (h₁ : IsBallSplit (L.insert K h) M o' ρ') (h₂ : IsBallSplit (L.insert M h') K o ρ)
    (hd : Disjoint (closedBall o ρ) (closedBall o' ρ'))
    (C : Knot.LinkCobordism ((L.insert K h).insert M h₁).2 ((L.insert M h').insert K h₂).2)
    (hC : IsProductOver C) {a b c ab ac d : ℤ} (hab : a + b = ab) (hac : a + c = ac)
    (e₁ : ab + c = d) (e₂ : ac + b = d) (x : A.space L a) (y : A.space K b) (z : A.space M c) :
    A.map C d (SphereTheory.ballProd B P h₁ e₁ (SphereTheory.ballProd B P h hab x y) z) =
      ((-1 : k) ^ (b * c)) • SphereTheory.ballProd B P h₂ e₂ (SphereTheory.ballProd B P h' hac x z)
          y := by
  obtain ⟨R₀, hR₀, hLR⟩ := L.2.exists_forall_norm_le
  set R := R₀ + |o 0| + |o' 0| with hR
  have hbound : ∀ w ∈ L.2.carrier, w 0 ≤ R := fun w hw => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
    have h1 := ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (L.2 i t) 0))).trans (hLR i t)
    linarith [abs_nonneg (o 0), abs_nonneg (o' 0)]
  have hoR : o 0 ≤ R ∧ o' 0 ≤ R := by
    constructor <;> linarith [abs_nonneg (o 0), abs_nonneg (o' 0), le_abs_self (o 0),
      le_abs_self (o' 0), hR₀.le]
  set pa : R3 := EuclideanSpace.single 0 (R + 4)
  set pb : R3 := EuclideanSpace.single 0 (R + 8)
  have hpa : pa 0 = R + 4 := by simp [pa]
  have hpb : pb 0 = R + 8 := by simp [pb]
  have hoo : o ≠ o' := fun e =>
    disjoint_left.1 hd (mem_closedBall_self h.pos.le) (e ▸ mem_closedBall_self h'.pos.le)
  have hoL : o ∉ L.2.carrier := disjoint_right.1 h.2.1 (mem_closedBall_self h.pos.le)
  have ho'L : o' ∉ L.2.carrier := disjoint_right.1 h'.2.1 (mem_closedBall_self h'.pos.le)
  obtain ⟨γ, η₁, hγ, hη₁, hγ0, hγ1, hrun⟩ := exists_ball_path isOpen_univ convex_univ L
    (finite_singleton o') (mem_univ pa) (mem_univ o)
    (by
      rintro (hp | hp)
      · linarith [hbound _ hp]
      · rw [mem_singleton_iff] at hp
        rw [hp] at hpa
        linarith [hoR.2])
    (by rintro (hp | hp); exacts [hoL hp, hoo hp])
  obtain ⟨γ', η₂, hγ', hη₂, hγ'0, hγ'1, hrun'⟩ := exists_ball_path isOpen_univ convex_univ L
    (finite_singleton pa) (mem_univ pb) (mem_univ o')
    (by
      rintro (hp | hp)
      · linarith [hbound _ hp]
      · rw [mem_singleton_iff] at hp
        rw [hp] at hpb
        linarith)
    (by
      rintro (hp | hp)
      · exact ho'L hp
      · rw [mem_singleton_iff] at hp
        rw [← hp] at hpa
        linarith [hoR.2])
  set η := min (min (η₁ / 2) (η₂ / 2)) (min (min ρ ρ') 1)
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (lt_min h.pos h'.pos) one_pos)
  have h1η : η ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2η : η ≤ η₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρη : η ≤ ρ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρη' : η ≤ ρ' := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have small : ∀ {γ : ℝ → R3} {ε : ℝ} {S : Set R3} {u : ℝ}, η ≤ ε / 2 →
      closedBall (γ u) ε ⊆ univ \ (L.2.carrier ∪ S) →
      Disjoint L.2.carrier (closedBall (γ u) η) ∧
        ∀ p ∈ S, Disjoint (closedBall (γ u) η) (closedBall p η) := by
    intro γ ε S u hε hu
    refine ⟨disjoint_left.2 fun w hw hw' => (hu (closedBall_subset_closedBall ?_ hw')).2 (Or.inl
        hw),
      fun p hp => disjoint_left.2 fun w hw hw' => (hu ?_).2 (Or.inr hp)⟩
    · linarith [(dist_nonneg (x := w) (y := γ u)).trans (mem_closedBall.1 hw')]
    · rw [mem_closedBall] at hw hw' ⊢
      linarith [dist_triangle p w (γ u), dist_comm p w]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the second ball runs out
  have stage₁ : ∀ K₀ M₀ : SpaceLink, SphereTheory.CommutesAt B P L K₀ M₀ pa η o' η :=
      fun K₀ M₀ => by
    have key := SphereTheory.commutesAt_of_move B P (L := L) (K := K₀) (M := M₀) (o := fun _ => pa)
      (ρ := fun _ => η) (o' := γ') (ρ' := fun _ => η) contDiff_const contDiff_const (fun _ => hη)
      hγ' contDiff_const (fun _ => hη)
      (fun _ _ => by simpa [hγ0] using (small (γ := γ) h1η (hrun 0 h01)).1)
      (fun u hu => (small h2η (hrun' u hu)).1)
      (fun u hu => ((small h2η (hrun' u hu)).2 pa rfl).symm)
      fun K₁ M₁ => by
        rw [hγ'0]
        exact SphereTheory.commutesAt_axis B P (c := R + 1) hη
          (fun w hw => by linarith [hbound w hw]) (by linarith) (by linarith)
    simp only [hγ'1] at key
    exact key
  -- the first ball runs out
  have stage₂ : ∀ K₀ M₀ : SpaceLink, SphereTheory.CommutesAt B P L K₀ M₀ o η o' η := fun K₀ M₀ => by
    have key := SphereTheory.commutesAt_of_move B P (L := L) (K := K₀) (M := M₀) (o := γ)
      (ρ := fun _ => η) (o' := fun _ => o') (ρ' := fun _ => η) hγ contDiff_const (fun _ => hη)
      contDiff_const contDiff_const (fun _ => hη)
      (fun u hu => (small h1η (hrun u hu)).1)
      (fun _ _ => h'.2.1.mono_right (closedBall_subset_closedBall hρη'))
      (fun u hu => (small h1η (hrun u hu)).2 o' rfl)
      fun K₁ M₁ => by
        rw [hγ0]
        exact stage₁ K₁ M₁
    simp only [hγ1] at key
    exact key
  -- the balls shrink where they are
  have key := SphereTheory.commutesAt_of_move B P (L := L) (K := K) (M := M) (o := fun _ => o)
    (ρ := growPath η ρ) (o' := fun _ => o') (ρ' := growPath η ρ') contDiff_const
    (contDiff_growPath η ρ) (growPath_pos hη hρη) contDiff_const (contDiff_growPath η ρ')
    (growPath_pos hη hρη')
    (fun u _ => h.2.1.mono_right (closedBall_subset_closedBall (growPath_le hρη u)))
    (fun u _ => h'.2.1.mono_right (closedBall_subset_closedBall (growPath_le hρη' u)))
    (fun u _ => hd.mono (closedBall_subset_closedBall (growPath_le hρη u))
      (closedBall_subset_closedBall (growPath_le hρη' u)))
    fun K₀ M₀ => by
      simp only [growPath_zero]
      exact stage₂ K₀ M₀
  simp only [growPath_one] at key
  exact key h h' h₁ h₂ C hC hab hac e₁ e₂ x y z

end FloerLinks.LasagnaMachine

end
