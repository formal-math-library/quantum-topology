/-
The lasagna machine over a commutative ring: assoc (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Assoc
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Ball.Linear

/-!
# Over a commutative ring: assoc

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Assoc`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.AssociatesAt`: the two products agree for these links and balls, whatever the
  product between the groupings.
* `SphereTheory.associatesAt_linear`: below a plane and above the next: the associativity of
  separated links.
* `SphereTheory.associatesAt_of_move`: **Moving the balls with their links keeps the agreement.**
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

/-- The two products agree for these links and balls, whatever the product between the groupings. -/
def SphereTheory.AssociatesAt (L K M : SpaceLink) (o : R3) (ρ : ℝ) (o' : R3) (ρ' : ℝ) : Prop :=
  ∀ (h : IsBallSplit L K o ρ) (hKM : IsBallSplit K M o' ρ')
    (h₁ : IsBallSplit (L.insert K h) M o' ρ') (h₂ : IsBallSplit L (K.insert M hKM) o ρ)
    (C : Knot.LinkCobordism ((L.insert K h).insert M h₁).2 (L.insert (K.insert M hKM) h₂).2),
    IsProductOver C → ∀ {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
      (e₁ : ab + c = d) (e₂ : a + bc = d) (x : A.space L a) (y : A.space K b) (z : A.space M c),
      A.map C d (SphereTheory.ballProd B P h₁ e₁ (SphereTheory.ballProd B P h hab x y) z) =
        SphereTheory.ballProd B P h₂ e₂ x (SphereTheory.ballProd B P hKM hbc y z)

/-- Below a plane and above the next: the associativity of separated links. -/
theorem SphereTheory.associatesAt_linear {L K M : SpaceLink} {o o' : R3} {ρ ρ' c₁ c₂ : ℝ}
    (hL : ∀ y ∈ L.2.carrier, y 0 < c₁) (hc₁ : c₁ + ρ ≤ o 0)
    (hK : ∀ y ∈ K.2.carrier, y 0 < c₂) (hc₂ : c₂ + ρ' ≤ o' 0) (h12 : c₁ ≤ c₂) :
    SphereTheory.AssociatesAt B P L K M o ρ o' ρ' := by
  intro h hKM h₁ h₂ C hC a b c ab bc d hab hbc e₁ e₂ x y z
  have hLK : ∀ w ∈ (L.insert K h).2.carrier, w 0 < c₂ := fun w hw =>
    ((SpaceLink.mem_carrier_insert h w).1 hw).elim (fun hw => (hL w hw).trans_le h12) (hK w)
  have s : IsSeparated L K := h.isSeparated_of_plane hL hc₁
  have sKM : IsSeparated K M := hKM.isSeparated_of_plane hK hc₂
  have s₁ : IsSeparated (L.insert K h) M := h₁.isSeparated_of_plane hLK hc₂
  have s₂ : IsSeparated L (K.insert M hKM) := h₂.isSeparated_of_plane hL hc₁
  rw [SphereTheory.ballProd_eq_mul_plane B P h₁ hLK hc₂ s₁, SphereTheory.ballProd_eq_mul_plane B P
      h hL hc₁ s,
    SphereTheory.ballProd_eq_mul_plane B P h₂ hL hc₁ s₂, SphereTheory.ballProd_eq_mul_plane B P hKM
        hK hc₂ sKM]
  exact P.mul_assoc' s sKM s₁ s₂ C hC hab hbc e₁ e₂ x y z

/-- **Moving the balls with their links keeps the agreement.** -/
theorem SphereTheory.associatesAt_of_move {L K M : SpaceLink} {o o' : ℝ → R3} {ρ ρ' : ℝ → ℝ}
    (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t) (ho' : ContDiff ℝ ∞ o')
    (hρ' : ContDiff ℝ ∞ ρ') (hpos' : ∀ t, 0 < ρ' t)
    (hL : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint L.2.carrier (closedBall (o u) (ρ u)))
    (hsub : ∀ u ∈ Icc (0 : ℝ) 1, closedBall (o' u) (ρ' u) ⊆ ball (o u) (ρ u))
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ K.2.carrier,
      o u + (ρ u / ρ 1) • (y - o 1) ∉ closedBall (o' u) (ρ' u))
    (hstart : ∀ K₀ M₀ : SpaceLink, (∀ w ∈ K₀.2.carrier, carryBall o ρ 1 w ∈ K.2.carrier) →
      SphereTheory.AssociatesAt B P L K₀ M₀ (o 0) (ρ 0) (o' 0) (ρ' 0)) :
    SphereTheory.AssociatesAt B P L K M (o 1) (ρ 1) (o' 1) (ρ' 1) := by
  intro h hKM h₁ h₂ C hC a b c ab bc d hab hbc e₁ e₂ x y z
  obtain ⟨K₀, RK, mK, cK, bK⟩ := B.exists_carry_track ho hρ hpos K
  obtain ⟨M₀, RM, mM, cM, bM⟩ := B.exists_carry_track ho' hρ' hpos' M
  obtain ⟨y₀, rfl⟩ := (bK b).2 y
  obtain ⟨z₀, rfl⟩ := (bM c).2 z
  have hr : ∀ t, ramp t ∈ Icc (0 : ℝ) 1 := ramp_mem
  -- where the levels are
  have hKin : ∀ p ∈ RK.carrier, p.1 ∈ ball (o (ramp p.2)) (ρ (ramp p.2)) := fun p hp => by
    obtain ⟨w, hw, e⟩ := (cK p.1 p.2).1 hp
    rw [e, carryBall_mem_ball hpos]
    exact (carryBall_mem_ball hpos 1 w).1 (h.1 ((mK w).1 hw))
  have hMin : ∀ p ∈ RM.carrier, p.1 ∈ ball (o' (ramp p.2)) (ρ' (ramp p.2)) := fun p hp => by
    obtain ⟨w, hw, e⟩ := (cM p.1 p.2).1 hp
    rw [e, carryBall_mem_ball hpos']
    exact (carryBall_mem_ball hpos' 1 w).1 (hKM.1 ((mM w).1 hw))
  have hKout : ∀ p ∈ RK.carrier, p.1 ∉ closedBall (o' (ramp p.2)) (ρ' (ramp p.2)) := fun p hp => by
    obtain ⟨w, hw, e⟩ := (cK p.1 p.2).1 hp
    rw [e, carryBall_eq_end hpos]
    exact hK _ (hr _) _ ((mK w).1 hw)
  have hMin' : ∀ p ∈ RM.carrier, p.1 ∈ ball (o (ramp p.2)) (ρ (ramp p.2)) := fun p hp =>
    hsub _ (hr _) (ball_subset_closedBall (hMin p hp))
  have hCout : ∀ p ∈ (Knot.LinkCobordism.cylinder L.2).carrier,
      p.1 ∉ closedBall (o (ramp p.2)) (ρ (ramp p.2)) := fun p hp =>
    disjoint_left.1 (hL _ (hr _)) hp
  have hCout' : ∀ p ∈ (Knot.LinkCobordism.cylinder L.2).carrier,
      p.1 ∉ closedBall (o' (ramp p.2)) (ρ' (ramp p.2)) := fun p hp hp' =>
    hCout p hp (ball_subset_closedBall (hsub _ (hr _) hp'))
  -- the start
  have hK₀ : K₀.2.carrier ⊆ ball (o 0) (ρ 0) := fun w hw =>
    (carryBall_mem_ball hpos 1 w).1 (h.1 ((mK w).1 hw))
  have hM₀ : M₀.2.carrier ⊆ ball (o' 0) (ρ' 0) := fun w hw =>
    (carryBall_mem_ball hpos' 1 w).1 (hKM.1 ((mM w).1 hw))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hK₀out : ∀ w ∈ K₀.2.carrier, w ∉ closedBall (o' 0) (ρ' 0) := fun w hw => by
    simpa using hKout (w, 0) ((cK w 0).2 ⟨w, hw, by rw [ramp_zero, carryBall_zero hpos]⟩)
  have g : IsBallSplit L K₀ (o 0) (ρ 0) := ⟨hK₀, hL 0 h0, hpos 0⟩
  have gKM : IsBallSplit K₀ M₀ (o' 0) (ρ' 0) := ⟨hM₀, disjoint_left.2 hK₀out, hpos' 0⟩
  have g₁ : IsBallSplit (L.insert K₀ g) M₀ (o' 0) (ρ' 0) := ⟨hM₀, disjoint_left.2 fun w hw hw' =>
    ((SpaceLink.mem_carrier_insert g w).1 hw).elim
      (fun hw => disjoint_left.1 (hL 0 h0) hw (ball_subset_closedBall (hsub 0 h0 hw')))
      (fun hw => hK₀out w hw hw'), hpos' 0⟩
  have g₂ : IsBallSplit L (K₀.insert M₀ gKM) (o 0) (ρ 0) := ⟨fun w hw =>
    ((SpaceLink.mem_carrier_insert gKM w).1 hw).elim (fun hw => hK₀ hw)
      (fun hw => hsub 0 h0 (ball_subset_closedBall (hM₀ hw))), hL 0 h0, hpos 0⟩
  -- the four unions
  obtain ⟨TLK, hLK⟩ : ∃ T : Knot.LinkCobordism (L.insert K₀ g).2 (L.insert K h).2,
      IsUnionOf (L := L) (L' := L) T (Knot.LinkCobordism.cylinder L.2) RK :=
    exists_isUnionOf_disjoint (L := L) (L' := L)
    (Knot.LinkCobordism.cylinder L.2) RK (disjoint_left.2 fun p hp hp' =>
      hCout p hp (ball_subset_closedBall (hKin p hp'))) g.disjoint h.disjoint
  obtain ⟨TKM, hKMu⟩ : ∃ T : Knot.LinkCobordism (K₀.insert M₀ gKM).2 (K.insert M hKM).2,
      IsUnionOf T RK RM := exists_isUnionOf_disjoint RK RM (disjoint_left.2 fun p hp hp' =>
      hKout p hp (ball_subset_closedBall (hMin p hp'))) gKM.disjoint hKM.disjoint
  obtain ⟨T₁, hT₁⟩ : ∃ T : Knot.LinkCobordism ((L.insert K₀ g).insert M₀ g₁).2
      ((L.insert K h).insert M h₁).2, IsUnionOf T TLK RM :=
    exists_isUnionOf_disjoint (L := L.insert K₀ g) (L' := L.insert K h) TLK RM
    (disjoint_left.2 fun p hp hp' => by
      rw [hLK.1] at hp
      exact hp.elim (fun hp => hCout' p hp (ball_subset_closedBall (hMin p hp')))
        (fun hp => hKout p hp (ball_subset_closedBall (hMin p hp')))) g₁.disjoint h₁.disjoint
  obtain ⟨T₂, hT₂⟩ : ∃ T : Knot.LinkCobordism (L.insert (K₀.insert M₀ gKM) g₂).2
      (L.insert (K.insert M hKM) h₂).2,
      IsUnionOf (L := L) (L' := L) T (Knot.LinkCobordism.cylinder L.2) TKM :=
    exists_isUnionOf_disjoint (L := L) (L' := L) (K := K₀.insert M₀ gKM)
    (K' := K.insert M hKM) (Knot.LinkCobordism.cylinder L.2) TKM (disjoint_left.2 fun p hp hp' => by
      rw [hKMu.1] at hp'
      exact hp'.elim (fun hp' => hCout p hp (ball_subset_closedBall (hKin p hp')))
        (fun hp' => hCout p hp (ball_subset_closedBall (hMin' p hp')))) g₂.disjoint h₂.disjoint
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Knot.LinkCobordism ((L.insert K₀ g).insert M₀ g₁).2
      (L.insert (K₀.insert M₀ gKM) g₂).2, IsProductOver C₀ :=
    exists_isProductOver_append_assoc g.disjoint gKM.disjoint g₁.disjoint g₂.disjoint
  -- naturality of the four products
  have hrest : ∀ {γ : ℝ → R3} {δ : ℝ → ℝ}, ∃ ε > 0,
      (∀ t < ε, γ (ramp t) = γ 0 ∧ δ (ramp t) = δ 0) ∧
        ∀ t > 1 - ε, γ (ramp t) = γ 1 ∧ δ (ramp t) = δ 1 := fun {γ δ} =>
    ⟨1 / 3, by norm_num, fun t ht => by rw [ramp_of_le ht.le]; exact ⟨rfl, rfl⟩,
      fun t ht => by rw [ramp_of_ge (by linarith)]; exact ⟨rfl, rfl⟩⟩
  have nLK := fun x y => SphereTheory.map_ballProd B P (o := fun t => o (ramp t)) (ρ := fun t => ρ
      (ramp t))
    (ho.comp contDiff_ramp) (hρ.comp contDiff_ramp) g h (Knot.LinkCobordism.cylinder L.2) RK TLK
    hrest (fun t => hpos _) hCout hKin hLK hab x y
  have nKM := fun y z => SphereTheory.map_ballProd B P (o := fun t => o' (ramp t)) (ρ := fun t =>
      ρ' (ramp t))
    (ho'.comp contDiff_ramp) (hρ'.comp contDiff_ramp) gKM hKM RK RM TKM
    hrest (fun t => hpos' _) hKout hMin hKMu hbc y z
  have n₁ := fun x z => SphereTheory.map_ballProd B P (o := fun t => o' (ramp t)) (ρ := fun t => ρ'
      (ramp t))
    (ho'.comp contDiff_ramp) (hρ'.comp contDiff_ramp) g₁ h₁ TLK RM T₁
    hrest (fun t => hpos' _) (fun p hp => by
      rw [hLK.1] at hp
      exact hp.elim (hCout' p) (hKout p)) hMin hT₁ e₁ x z
  have n₂ := fun x y => SphereTheory.map_ballProd B P (o := fun t => o (ramp t)) (ρ := fun t => ρ
      (ramp t))
    (ho.comp contDiff_ramp) (hρ.comp contDiff_ramp) g₂ h₂ (Knot.LinkCobordism.cylinder L.2) TKM T₂
    hrest (fun t => hpos _) hCout (fun p hp => by
      rw [hKMu.1] at hp
      exact hp.elim (hKin p) (hMin' p)) hT₂ e₂ x y
  obtain ⟨hcar, hcov⟩ := hLK.cover_assoc hT₁ hKMu hT₂
  have hsq : A.map T₂ d (A.map C₀ d (SphereTheory.ballProd B P g₁ e₁ (SphereTheory.ballProd B P g
      hab x y₀) z₀)) =
      A.map C d (A.map T₁ d (SphereTheory.ballProd B P g₁ e₁ (SphereTheory.ballProd B P g hab x y₀)
          z₀)) :=
    DFunLike.congr_fun (A.map_comp_isProductOver hcar hcov hC₀ hC d) _
  have hx : ∀ x, A.map (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) a x = x := fun x => by
    rw [A.map_cylinder']; rfl
  rw [hstart K₀ M₀ (fun w hw => (mK w).1 hw) g gKM g₁ g₂ C₀ hC₀ hab hbc e₁ e₂ x y₀ z₀, n₁,
    nLK, n₂, nKM, hx] at hsq
  exact hsq.symm

end KhovanovStudies.RingMachine

end
