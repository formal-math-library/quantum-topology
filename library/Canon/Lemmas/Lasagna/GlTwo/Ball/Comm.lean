/-
Two insertions commute with the Koszul sign: the position on the axis and moves.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.AssocLaw
import Canon.Lemmas.Lasagna.GlTwo.Ball.CommPair

/-!
# Commutation along moves

Far out on the axis two insertions are insertions into one big ball, in which they exchange by a
half turn; moving the two balls with their links carries the exchange along.

## Main definitions and results

* `SphereTheory.CommutesAt`: the exchange in a position;
* `SphereTheory.commutesAt_axis`, `SphereTheory.commutesAt_of_move`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

/-- Two insertions in this position commute with the sign, whatever the product between the two
orders. -/
def SphereTheory.CommutesAt (L K M : SpaceLink) (o : R3) (ρ : ℝ) (o' : R3) (ρ' : ℝ) : Prop :=
  ∀ (h : IsBallSplit L K o ρ) (h' : IsBallSplit L M o' ρ')
    (h₁ : IsBallSplit (L.insert K h) M o' ρ') (h₂ : IsBallSplit (L.insert M h') K o ρ)
    (C : Knot.LinkCobordism ((L.insert K h).insert M h₁).2 ((L.insert M h').insert K h₂).2),
    IsProductOver C → ∀ {a b c ab ac d : ℤ} (hab : a + b = ab) (hac : a + c = ac)
      (e₁ : ab + c = d) (e₂ : ac + b = d) (x : A.space L a) (y : A.space K b) (z : A.space M c),
      A.map C d (B.ballProd P h₁ e₁ (B.ballProd P h hab x y) z) =
        ((-1 : k) ^ (b * c)) • B.ballProd P h₂ e₂ (B.ballProd P h' hac x z) y

/-- A ball on the axis is split from what it is split from inside a bigger one. -/
theorem IsBallSplit.big_ball {L K : SpaceLink} {o : R3} {ρ : ℝ} (h : IsBallSplit L K o ρ) {c : ℝ}
    (hL : ∀ w ∈ L.2.carrier, w 0 < c) {m : R3} {r : ℝ} (hm : c + r ≤ m 0) (hr : 0 < r)
    (ho : c + ρ ≤ o 0) (hsub : closedBall o ρ ⊆ ball m r) :
    ∀ t ∈ Icc (0 : ℝ) 1, IsBallSplit L K ((1 - t) • o + t • m) ((1 - t) * ρ + t * r) := by
  intro t ht
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hpos : 0 < (1 - t) * ρ + t * r := by
    rcases ht.1.eq_or_lt with rfl | h'
    · simpa using h.pos
    · nlinarith [mul_nonneg ht' h.pos.le, mul_pos h' hr]
  refine ⟨fun y hy => ?_, disjoint_left.2 fun y hy hy' => ?_, hpos⟩
  · have h1 := h.1 hy
    have h2 := hsub (ball_subset_closedBall h1)
    rw [mem_ball, dist_eq_norm] at h1 h2 ⊢
    have e1 : y - ((1 - t) • o + t • m) = (1 - t) • (y - o) + t • (y - m) := by module
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht', Real.norm_of_nonneg ht.1]
    rcases ht.1.eq_or_lt with rfl | h'
    · simpa using h1
    · nlinarith [mul_lt_mul_of_pos_left h2 h', mul_le_mul_of_nonneg_left h1.le ht']
  · have h1 := (coord_mem_of_mem_closedBall hy').1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    nlinarith [hL y hy, mul_le_mul_of_nonneg_left hm ht.1, mul_le_mul_of_nonneg_left ho ht']

/-- **Far out on the axis two insertions commute.** -/
theorem SphereTheory.commutesAt_axis {L K M : SpaceLink} {a b η c : ℝ} (hη : 0 < η)
    (hL : ∀ w ∈ L.2.carrier, w 0 < c) (hc : c + 2 * η ≤ a) (hab : a + η < b - η) :
    B.CommutesAt P L K M (EuclideanSpace.single 0 a) η (EuclideanSpace.single 0 b) η := by
  -- the centres and the radius stay variables, so that the kernel compares no coordinates
  suffices H : ∀ o o' : R3, o = EuclideanSpace.single 0 a → o' = EuclideanSpace.single 0 b →
      B.CommutesAt P L K M o η o' η from H _ _ rfl rfl
  intro o o' ho ho' h h' h₁ h₂ C hC i j l ij il d hij hil e₁ e₂ x y z
  have hpair : ∀ (hKM : IsBallSplit K M o' η) (hMK : IsBallSplit M K o η)
      (C' : Knot.LinkCobordism (K.insert M hKM).2 (M.insert K hMK).2), IsProductOver C' →
      ∀ {n : ℤ} (e : j + l = n) (e' : l + j = n), A.map C' n (B.ballProd P hKM e y z) =
        ((-1 : k) ^ (j * l)) • B.ballProd P hMK e' z y := by
    subst ho ho'
    exact fun hKM hMK C' hC' _ e e' => B.ballProd_comm_pair P hab hKM hMK C' hC' e e' y z
  obtain ⟨m, hm⟩ : ∃ m : R3, m = EuclideanSpace.single 0 ((a + b) / 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b - a) / 2 + 2 * η := ⟨_, rfl⟩
  have hsub : ∀ s : ℝ, |s - (a + b) / 2| ≤ (b - a) / 2 →
      closedBall (EuclideanSpace.single (0 : Fin 3) s : R3) η ⊆ ball m r := fun s hs w hw => by
    rw [mem_ball]
    refine (dist_triangle _ (EuclideanSpace.single (0 : Fin 3) s) _).trans_lt ?_
    have h3 : dist (EuclideanSpace.single (0 : Fin 3) s : R3) m = |s - (a + b) / 2| := by
      rw [hm, PiLp.dist_single_same, Real.dist_eq]
    rw [h3, hr]
    linarith [mem_closedBall.1 hw]
  have sa : closedBall o η ⊆ ball m r :=
    ho ▸ hsub a (by rw [abs_le]; constructor <;> linarith)
  have sb : closedBall o' η ⊆ ball m r :=
    ho' ▸ hsub b (by rw [abs_le]; constructor <;> linarith)
  have hr0 : 0 < r := by rw [hr]; linarith
  have hm0 : c + r ≤ m 0 := by simp [hm, hr]; linarith
  have ha0 : c + η ≤ o 0 := by simp [ho]; linarith
  have hb0 : c + η ≤ o' 0 := by simp [ho']; linarith
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have g : IsBallSplit L K m r := by simpa using h.big_ball hL hm0 hr0 ha0 sa 1 ht
  have g' : IsBallSplit L M m r := by simpa using h'.big_ball hL hm0 hr0 hb0 sb 1 ht
  have gKM : IsBallSplit K M o' η := ⟨h₁.1, h₁.2.1.mono_left fun w hw =>
    (SpaceLink.mem_carrier_insert h w).2 (Or.inr hw), hη⟩
  have gMK : IsBallSplit M K o η := ⟨h₂.1, h₂.2.1.mono_left fun w hw =>
    (SpaceLink.mem_carrier_insert h' w).2 (Or.inr hw), hη⟩
  have g₂ : IsBallSplit L (K.insert M gKM) m r := ⟨fun w hw =>
    ((SpaceLink.mem_carrier_insert gKM w).1 hw).elim (fun hw => g.1 hw) (fun hw => g'.1 hw),
    g.2.1, hr0⟩
  have g₂' : IsBallSplit L (M.insert K gMK) m r := ⟨fun w hw =>
    ((SpaceLink.mem_carrier_insert gMK w).1 hw).elim (fun hw => g'.1 hw) (fun hw => g.1 hw),
    g.2.1, hr0⟩
  rw [B.ballProd_eq_of_interpolate P h g (h.big_ball hL hm0 hr0 ha0 sa),
    B.ballProd_eq_of_interpolate P h' g' (h'.big_ball hL hm0 hr0 hb0 sb)]
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : Knot.LinkCobordism ((L.insert K h).insert M h₁).2
      (L.insert (K.insert M gKM) g₂).2, IsProductOver C₁ :=
    exists_isProductOver_append_assoc h.disjoint gKM.disjoint h₁.disjoint g₂.disjoint
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : Knot.LinkCobordism ((L.insert M h').insert K h₂).2
      (L.insert (M.insert K gMK) g₂').2, IsProductOver C₂ :=
    exists_isProductOver_append_assoc h'.disjoint gMK.disjoint h₂.disjoint g₂'.disjoint
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : Knot.LinkCobordism (K.insert M gKM).2 (M.insert K gMK).2,
      IsProductOver C₃ := exists_isProductOver_append_comm gKM.disjoint gMK.disjoint
  obtain ⟨U, hU⟩ : ∃ U : Knot.LinkCobordism (L.insert (K.insert M gKM) g₂).2
      (L.insert (M.insert K gMK) g₂').2,
      IsUnionOf (L := L) (L' := L) U (Knot.LinkCobordism.cylinder L.2) C₃ :=
    exists_isUnionOf_disjoint (L := L) (L' := L) (Knot.LinkCobordism.cylinder L.2) C₃
      (disjoint_left.2 fun p hp hp' => disjoint_left.1 g.2.1 hp
        (ball_subset_closedBall (g₂.1 ((hC₃ p.2 p.1).1 hp')))) g₂.disjoint g₂'.disjoint
  refine (A.map_bijective_of_isProductOver hC₂ d).1 ?_
  have hUp : IsProductOver U := (isProductOver_cylinder L).union hC₃ hU
  have hsq : ∀ w, A.map C₂ d (A.map C d w) = A.map U d (A.map C₁ d w) := fun w => by
    have e := congrFun (A.map_eq_of_isProductOver (hC.stack hC₂) (hC₁.stack hUp)) d
    rw [A.map_stack', A.map_stack'] at e
    exact DFunLike.congr_fun e w
  have hjl : j + l = j + l := rfl
  have assoc₁ := B.ballProd_assoc P g gKM h₁ g₂ sb C₁ hC₁ hij hjl e₁
    (show i + (j + l) = d by omega) x y z
  have assoc₂ := B.ballProd_assoc P g' gMK h₂ g₂' sa C₂ hC₂ hil (show l + j = j + l by omega) e₂
    (show i + (j + l) = d by omega) x z y
  rw [hsq, map_smul]
  refine (congrArg (A.map U d) assoc₁).trans (Eq.trans ?_
    (congrArg (fun w => ((-1 : k) ^ (j * l)) • w) assoc₂).symm)
  rw [B.map_ballProd P (o := fun _ => m) (ρ := fun _ => r) contDiff_const contDiff_const g₂ g₂'
    (Knot.LinkCobordism.cylinder L.2) C₃ U
    ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩ (fun _ => hr0)
    (fun p hp => disjoint_left.1 g.2.1 hp) (fun p hp => g₂.1 ((hC₃ p.2 p.1).1 hp)) hU,
    A.map_cylinder', LinearMap.id_apply,
    hpair gKM gMK C₃ hC₃ hjl (show l + j = j + l by omega), map_smul]

/-- **Moving the two balls with their links keeps the exchange.** -/
theorem SphereTheory.commutesAt_of_move {L K M : SpaceLink} {o o' : ℝ → R3} {ρ ρ' : ℝ → ℝ}
    (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t) (ho' : ContDiff ℝ ∞ o')
    (hρ' : ContDiff ℝ ∞ ρ') (hpos' : ∀ t, 0 < ρ' t)
    (hL : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint L.2.carrier (closedBall (o u) (ρ u)))
    (hL' : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint L.2.carrier (closedBall (o' u) (ρ' u)))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (closedBall (o u) (ρ u)) (closedBall (o' u) (ρ' u)))
    (hstart : ∀ K₀ M₀ : SpaceLink, B.CommutesAt P L K₀ M₀ (o 0) (ρ 0) (o' 0) (ρ' 0)) :
    B.CommutesAt P L K M (o 1) (ρ 1) (o' 1) (ρ' 1) := by
  intro h h' h₁ h₂ C hC a b c ab ac d hab hac e₁ e₂ x y z
  obtain ⟨K₀, RK, mK, cK, bK⟩ := B.exists_carry_track ho hρ hpos K
  obtain ⟨M₀, RM, mM, cM, bM⟩ := B.exists_carry_track ho' hρ' hpos' M
  obtain ⟨y₀, rfl⟩ := (bK b).2 y
  obtain ⟨z₀, rfl⟩ := (bM c).2 z
  have hr : ∀ t, ramp t ∈ Icc (0 : ℝ) 1 := ramp_mem
  have hKin : ∀ p ∈ RK.carrier, p.1 ∈ ball (o (ramp p.2)) (ρ (ramp p.2)) := fun p hp => by
    obtain ⟨w, hw, e⟩ := (cK p.1 p.2).1 hp
    rw [e, carryBall_mem_ball hpos]
    exact (carryBall_mem_ball hpos 1 w).1 (h.1 ((mK w).1 hw))
  have hMin : ∀ p ∈ RM.carrier, p.1 ∈ ball (o' (ramp p.2)) (ρ' (ramp p.2)) := fun p hp => by
    obtain ⟨w, hw, e⟩ := (cM p.1 p.2).1 hp
    rw [e, carryBall_mem_ball hpos']
    exact (carryBall_mem_ball hpos' 1 w).1 (h'.1 ((mM w).1 hw))
  have hKout : ∀ p ∈ RK.carrier, p.1 ∉ closedBall (o' (ramp p.2)) (ρ' (ramp p.2)) := fun p hp =>
    disjoint_left.1 (hd _ (hr _)) (ball_subset_closedBall (hKin p hp))
  have hMout : ∀ p ∈ RM.carrier, p.1 ∉ closedBall (o (ramp p.2)) (ρ (ramp p.2)) := fun p hp =>
    disjoint_right.1 (hd _ (hr _)) (ball_subset_closedBall (hMin p hp))
  have hCout : ∀ p ∈ (Knot.LinkCobordism.cylinder L.2).carrier,
      p.1 ∉ closedBall (o (ramp p.2)) (ρ (ramp p.2)) := fun p hp =>
    disjoint_left.1 (hL _ (hr _)) hp
  have hCout' : ∀ p ∈ (Knot.LinkCobordism.cylinder L.2).carrier,
      p.1 ∉ closedBall (o' (ramp p.2)) (ρ' (ramp p.2)) := fun p hp =>
    disjoint_left.1 (hL' _ (hr _)) hp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hK₀ : K₀.2.carrier ⊆ ball (o 0) (ρ 0) := fun w hw =>
    (carryBall_mem_ball hpos 1 w).1 (h.1 ((mK w).1 hw))
  have hM₀ : M₀.2.carrier ⊆ ball (o' 0) (ρ' 0) := fun w hw =>
    (carryBall_mem_ball hpos' 1 w).1 (h'.1 ((mM w).1 hw))
  have g : IsBallSplit L K₀ (o 0) (ρ 0) := ⟨hK₀, hL 0 h0, hpos 0⟩
  have g' : IsBallSplit L M₀ (o' 0) (ρ' 0) := ⟨hM₀, hL' 0 h0, hpos' 0⟩
  have g₁ : IsBallSplit (L.insert K₀ g) M₀ (o' 0) (ρ' 0) := ⟨hM₀, disjoint_left.2 fun w hw =>
    ((SpaceLink.mem_carrier_insert g w).1 hw).elim (fun hw => disjoint_left.1 (hL' 0 h0) hw)
      (fun hw => disjoint_left.1 (hd 0 h0) (ball_subset_closedBall (hK₀ hw))), hpos' 0⟩
  have g₂ : IsBallSplit (L.insert M₀ g') K₀ (o 0) (ρ 0) := ⟨hK₀, disjoint_left.2 fun w hw =>
    ((SpaceLink.mem_carrier_insert g' w).1 hw).elim (fun hw => disjoint_left.1 (hL 0 h0) hw)
      (fun hw => disjoint_right.1 (hd 0 h0) (ball_subset_closedBall (hM₀ hw))), hpos 0⟩
  obtain ⟨TLK, hLK⟩ : ∃ T : Knot.LinkCobordism (L.insert K₀ g).2 (L.insert K h).2,
      IsUnionOf (L := L) (L' := L) T (Knot.LinkCobordism.cylinder L.2) RK :=
    exists_isUnionOf_disjoint (L := L) (L' := L) (Knot.LinkCobordism.cylinder L.2) RK
      (disjoint_left.2 fun p hp hp' => hCout p hp (ball_subset_closedBall (hKin p hp')))
      g.disjoint h.disjoint
  obtain ⟨TLM, hLM⟩ : ∃ T : Knot.LinkCobordism (L.insert M₀ g').2 (L.insert M h').2,
      IsUnionOf (L := L) (L' := L) T (Knot.LinkCobordism.cylinder L.2) RM :=
    exists_isUnionOf_disjoint (L := L) (L' := L) (Knot.LinkCobordism.cylinder L.2) RM
      (disjoint_left.2 fun p hp hp' => hCout' p hp (ball_subset_closedBall (hMin p hp')))
      g'.disjoint h'.disjoint
  have hLKout : ∀ p ∈ TLK.carrier,
      p.1 ∉ closedBall (o' (ramp p.2)) (ρ' (ramp p.2)) := fun p hp => by
    rw [hLK.1] at hp
    exact hp.elim (hCout' p) (hKout p)
  have hLMout : ∀ p ∈ TLM.carrier, p.1 ∉ closedBall (o (ramp p.2)) (ρ (ramp p.2)) := fun p hp => by
    rw [hLM.1] at hp
    exact hp.elim (hCout p) (hMout p)
  obtain ⟨T₁, hT₁⟩ : ∃ T : Knot.LinkCobordism ((L.insert K₀ g).insert M₀ g₁).2
      ((L.insert K h).insert M h₁).2, IsUnionOf T TLK RM :=
    exists_isUnionOf_disjoint TLK RM (disjoint_left.2 fun p hp hp' =>
      hLKout p hp (ball_subset_closedBall (hMin p hp'))) g₁.disjoint h₁.disjoint
  obtain ⟨T₂, hT₂⟩ : ∃ T : Knot.LinkCobordism ((L.insert M₀ g').insert K₀ g₂).2
      ((L.insert M h').insert K h₂).2, IsUnionOf T TLM RK :=
    exists_isUnionOf_disjoint TLM RK (disjoint_left.2 fun p hp hp' =>
      hLMout p hp (ball_subset_closedBall (hKin p hp'))) g₂.disjoint h₂.disjoint
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Knot.LinkCobordism ((L.insert K₀ g).insert M₀ g₁).2
      ((L.insert M₀ g').insert K₀ g₂).2, IsProductOver C₀ :=
    exists_isProductOver_append_swap g.disjoint g'.disjoint g₁.disjoint g₂.disjoint
  have hrest : ∀ {γ : ℝ → R3} {δ : ℝ → ℝ}, ∃ ε > 0,
      (∀ t < ε, γ (ramp t) = γ 0 ∧ δ (ramp t) = δ 0) ∧
        ∀ t > 1 - ε, γ (ramp t) = γ 1 ∧ δ (ramp t) = δ 1 := fun {γ δ} =>
    ⟨1 / 3, by norm_num, fun t ht => by rw [ramp_of_le ht.le]; exact ⟨rfl, rfl⟩,
      fun t ht => by rw [ramp_of_ge (by linarith)]; exact ⟨rfl, rfl⟩⟩
  have nLK := fun x y => B.map_ballProd P (o := fun t => o (ramp t)) (ρ := fun t => ρ (ramp t))
    (ho.comp contDiff_ramp) (hρ.comp contDiff_ramp) g h (Knot.LinkCobordism.cylinder L.2) RK TLK
    hrest (fun t => hpos _) hCout hKin hLK hab x y
  have nLM := fun x z => B.map_ballProd P (o := fun t => o' (ramp t)) (ρ := fun t => ρ' (ramp t))
    (ho'.comp contDiff_ramp) (hρ'.comp contDiff_ramp) g' h' (Knot.LinkCobordism.cylinder L.2) RM
    TLM hrest (fun t => hpos' _) hCout' hMin hLM hac x z
  have n₁ := fun x z => B.map_ballProd P (o := fun t => o' (ramp t)) (ρ := fun t => ρ' (ramp t))
    (ho'.comp contDiff_ramp) (hρ'.comp contDiff_ramp) g₁ h₁ TLK RM T₁
    hrest (fun t => hpos' _) hLKout hMin hT₁ e₁ x z
  have n₂ := fun x y => B.map_ballProd P (o := fun t => o (ramp t)) (ρ := fun t => ρ (ramp t))
    (ho.comp contDiff_ramp) (hρ.comp contDiff_ramp) g₂ h₂ TLM RK T₂
    hrest (fun t => hpos _) hLMout hKin hT₂ e₂ x y
  obtain ⟨hcar, hcov⟩ := hLK.cover_swap hT₁ hLM hT₂
  have hsq : A.map T₂ d (A.map C₀ d (B.ballProd P g₁ e₁ (B.ballProd P g hab x y₀) z₀)) =
      A.map C d (A.map T₁ d (B.ballProd P g₁ e₁ (B.ballProd P g hab x y₀) z₀)) :=
    DFunLike.congr_fun (A.map_comp_isProductOver hcar hcov hC₀ hC d) _
  have hx : ∀ x, A.map (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) a x = x := fun x => by
    rw [A.map_cylinder']; rfl
  rw [hstart K₀ M₀ g g' g₁ g₂ C₀ hC₀ hab hac e₁ e₂ x y₀ z₀, map_smul, n₁, nLK, n₂, nLM, hx] at hsq
  exact hsq.symm

end Lasagna.GlTwo

end
