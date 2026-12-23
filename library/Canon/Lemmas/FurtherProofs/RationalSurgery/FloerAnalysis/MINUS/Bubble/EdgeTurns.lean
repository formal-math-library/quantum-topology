/-
Discs with the same turns of maps to the circle have domains that differ by a constant.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.ClassExistence

/-!
# Turns along the edges and domains

On a surface let two families of circles have dual maps to the circle, as cut systems have.  The
product of such a map over the entries of a tuple has an angle along a Whitney disc, whose
increase from the lower to the upper end is its increase along either edge, so it sees how often
the edges turn round the circles of that family.  A disc and a chain of discs between the same
two generators for which all these increases agree therefore have domains with the same jumps:
the domain of the disc is the sum of those of the chain and a constant.

## Main results

* `FloerAnalysis.Bubble.exists_angle_closedBall`: angles on the closed disc.
* `FloerAnalysis.Bubble.exists_eq_sum_add_const_of_turns`: the domains.
-/

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

open _root_.FloerAnalysis

/-- A map from the closed disc to the circle has a continuous angle. -/
theorem exists_angle_closedBall (g : C(closedBall (0 : ℂ) 1, Circle)) :
    ∃ Θ : C(closedBall (0 : ℂ) 1, ℝ), ∀ z, Circle.exp (Θ z) = g z := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g o
    (Complex.arg (g o)) (Circle.exp_arg _)
  exact ⟨L, congrFun hL⟩

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The increase of an angle of the product map along an arc in the torus of a family is the sum
of the increases of its angles along the circles. -/
theorem turn_eq_sum {c : Fin d → Circle → S} {W : C(S, Circle)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {v : Fin d → ℝ → ℝ} (hv : IsBoundaryLift c u t₀ t₁ v) {H : Fin d → C(ℝ, ℝ)}
    (hH : ∀ k θ, Circle.exp (H k θ) = W (c k (Circle.exp θ)))
    {Θ : C(closedBall (0 : ℂ) 1, ℝ)}
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z))
    {z₀ z₁ : closedBall (0 : ℂ) 1} (h₀ : (z₀ : ℂ) = Complex.exp (t₀ * Complex.I))
    (h₁ : (z₁ : ℂ) = Complex.exp (t₁ * Complex.I)) :
    Θ z₁ - Θ z₀ = ∑ k, (H k (v k t₁) - H k (v k t₀)) := by
  let pt : ℝ → closedBall (0 : ℂ) 1 := fun t =>
    ⟨Complex.exp (t * Complex.I),
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le⟩
  have hpt : Continuous pt := Continuous.subtype_mk (by fun_prop) _
  have hconst := Circle.isCoveringMap_exp.constOn_of_comp (s := Icc t₀ t₁) isPreconnected_Icc
    (g := fun t => Θ (pt t) - ∑ k, H k (v k t))
    (((Θ.continuous.comp hpt).continuousOn).sub
      (continuousOn_finsetSum _ fun k _ => (H k).continuous.comp_continuousOn (hv.1 k)))
    (fun t htI t' htI' => by
      have key : ∀ s ∈ Icc t₀ t₁, Circle.exp (Θ (pt s) - ∑ k, H k (v k s)) = 1 := fun s hs => by
        rw [Circle.exp_sub, hΘ, div_eq_one]
        have h := hv.2 s hs
        rw [diskExtension, dif_pos (pt s).2] at h
        rw [← h, ClassExistence.productMap_mk]
        exact ((map_sum Circle.expHom _ _).trans
          (congrArg _ (funext fun k => hH k (v k s)))).symm
      rw [key t htI, key t' htI'])
    (right_mem_Icc.2 ht) (left_mem_Icc.2 ht)
  rw [Finset.sum_sub_distrib, show z₀ = pt t₀ from Subtype.ext h₀,
    show z₁ = pt t₁ from Subtype.ext h₁]
  linarith

/-- Passages do not change when both ends make the same whole turns. -/
theorem crossCount_add_two_pi_both (θ s t : ℝ) (n : ℤ) :
    crossCount θ (s + n * (2 * π)) (t + n * (2 * π)) = crossCount θ s t := by
  have hs := DomainDetermines.crossCount_add_int_mul θ s n
  have ht := DomainDetermines.crossCount_add_int_mul θ t n
  have := crossCount_add θ s (s + n * (2 * π)) (t + n * (2 * π))
  have := crossCount_add θ s t (t + n * (2 * π))
  omega

variable [ChartedSpace ℂ S]

/-- If the dual maps turn along the angles of an arc as often as along those of a chain of arcs
between the same points, the arc passes every angle as often as the chain. -/
theorem crossCount_eq_sum [T2Space S] {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {U : Fin d → C(S, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨c j, hc.continuous j⟩) = if j = i then 1 else 0)
    {H : Fin d → Fin d → C(ℝ, ℝ)} (hH : ∀ i k θ, Circle.exp (H i k θ) = U i (c k (Circle.exp θ)))
    {l : ℕ} {p : Fin (l + 1) → SymmetricProductSpace S d} {s t : Fin d → ℝ}
    {σ τ : Fin l → Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = p 0)
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = p (Fin.last l))
    (hσ : ∀ j, SymmetricProductSpace.mk (fun k => c k (Circle.exp (σ j k))) = p j.castSucc)
    (hτ : ∀ j, SymmetricProductSpace.mk (fun k => c k (Circle.exp (τ j k))) = p j.succ)
    (hturn : ∀ i, ∑ k, (H i k (t k) - H i k (s k)) =
      ∑ j, ∑ k, (H i k (τ j k) - H i k (σ j k))) (k : Fin d) (θ : ℝ) :
    crossCount θ (s k) (t k) = ∑ j, crossCount θ (σ j k) (τ j k) := by
  have huniq : ∀ {a b : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (a k))) =
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (b k))) →
      ∀ k, ∃ n : ℤ, a k = b k + n * (2 * π) := fun h k =>
    Circle.exp_eq_exp.1 (congrFun ((isClosedEmbedding_mk_curves hc).injective h) k)
  -- the angles of the chain, joined up
  let γ : Fin (l + 1) → Fin d → ℝ :=
    Fin.induction s fun j prev k => prev k + (τ j k - σ j k)
  have hγ0 : γ 0 = s := Fin.induction_zero _ _
  have hγs : ∀ j, γ j.succ = fun k => γ j.castSucc k + (τ j k - σ j k) := fun j =>
    Fin.induction_succ _ _ j
  have hγp : ∀ j, SymmetricProductSpace.mk (fun k => c k (Circle.exp (γ j k))) = p j := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hγ0]; exact hs
    | succ j ih =>
      choose n hn using huniq (ih.trans (hσ j).symm)
      rw [← hτ j, hγs]
      refine congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨n k, ?_⟩))
      dsimp only
      rw [hn]
      ring
  choose n hn using fun j => huniq ((hγp j.castSucc).trans (hσ j).symm)
  choose m hm using huniq ((hγp (Fin.last l)).trans ht.symm)
  have hstep : ∀ j k, γ j.succ k = τ j k + n j k * (2 * π) := fun j k => by
    simp only [hγs]
    rw [hn]
    ring
  have htel : ∀ F : ℝ → ℝ, ∀ k, ∑ j : Fin l, (F (γ j.succ k) - F (γ j.castSucc k)) =
      F (γ (Fin.last l) k) - F (s k) := fun F k => by
    have h := (Fin.sum_univ_castSucc fun j => F (γ j k)).symm.trans
      (Fin.sum_univ_succ fun j => F (γ j k))
    rw [hγ0] at h
    rw [Finset.sum_sub_distrib]
    linarith
  have hcont : ∀ i k, ∀ x, Circle.exp (H i k x) =
      ((U i).comp ⟨c k, hc.continuous k⟩) (Circle.exp x) := hH
  have hm0 : ∀ i, m i = 0 := by
    intro i
    have h1 : ∀ j k, H i k (τ j k) - H i k (σ j k) =
        H i k (γ j.succ k) - H i k (γ j.castSucc k) := fun j k => by
      rw [hstep, hn, Circle.lift_add_int_mul (H i k).continuous (hcont i k),
        Circle.lift_add_int_mul (H i k).continuous (hcont i k)]
      ring
    have h2 := hturn i
    simp only [h1] at h2
    rw [Finset.sum_comm] at h2
    simp only [htel, hm, Circle.lift_add_int_mul (H i _).continuous (hcont i _)] at h2
    simp only [hU, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
    have h3 : ∑ k, (m k : ℝ) * ((if k = i then 1 else 0 : ℤ) : ℝ) * (2 * π) =
        m i * (2 * π) := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [h3] at h2
    have h4 : (m i : ℝ) * (2 * π) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h4).resolve_right Real.two_pi_pos.ne'
  have hend : γ (Fin.last l) k = t k := by simp [hm, hm0]
  have hcc : ∀ j, crossCount θ (γ j.castSucc k) (γ j.succ k) =
      crossCount θ (σ j k) (τ j k) := fun j => by
    rw [hstep, hn, crossCount_add_two_pi_both]
  rw [← Finset.sum_congr rfl fun j _ => hcc j]
  simp only [crossCount]
  rw [← hend, Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_castSucc fun j => ⌊(γ j k - θ) / (2 * π)⌋).symm.trans
    (Fin.sum_univ_succ fun j => ⌊(γ j k - θ) / (2 * π)⌋)
  simp only [hγ0] at h
  linarith

/-- Jumps of finitely many functions add. -/
theorem hasJump_sum {ι : Type*} (T : Finset ι) {f : ι → S → ℤ} {c : Circle → S} {θ : ℝ}
    {n : ι → ℤ} (h : ∀ i ∈ T, HasJump (f i) c θ (n i)) :
    HasJump (fun q => ∑ i ∈ T, f i q) c θ (∑ i ∈ T, n i) := by
  filter_upwards [(Finset.eventually_all T).2 h] with ε hε
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hε

variable [RiemannSurface S] [Nonempty S]

/-- **Domains from turns.**  Let both families have dual maps to the circle.  A disc and a chain
of discs between the same generators along which the products of these maps turn equally often
from the lower to the upper end have domains that differ by a constant. -/
theorem exists_eq_sum_add_const_of_turns [PreconnectedSpace S] {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {U V : Fin d → C(S, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨a j, ha.continuous j⟩) = if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨b j, hb.continuous j⟩) = if j = i then 1 else 0)
    {l : ℕ} {p : Fin (l + 1) → SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) (p 0) (p (Fin.last l)) u)
    {f : S → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) f)
    {v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) (p j.castSucc) (p j.succ)
      (v j))
    {g : Fin l → S → ℤ} (hg : ∀ j, FloerAnalysis.IsDomain (range ∘ a) (range ∘ b)
        (Quot.mk _ ⟨v j, hv j⟩) (g j))
    (hturn : ∀ W ∈ range U ∪ range V, ∀ (Θ : C(closedBall (0 : ℂ) 1, ℝ))
      (Θ' : Fin l → C(closedBall (0 : ℂ) 1, ℝ)),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z)) →
      (∀ j z, Circle.exp (Θ' j z) = ClassExistence.productMap W (v j z)) →
      ∀ zb zt : closedBall (0 : ℂ) 1, (zb : ℂ) = -Complex.I → (zt : ℂ) = Complex.I →
        Θ zt - Θ zb = ∑ j, (Θ' j zt - Θ' j zb)) :
    ∃ K : ℤ, ∀ q ∈ offCurves (range ∘ a) (range ∘ b), f q = ∑ j, g j q + K := by
  rcases (offCurves (range ∘ a) (range ∘ b)).eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
  · exact ⟨0, fun q hq => absurd hq (he ▸ notMem_empty q)⟩
  refine ⟨f q₀ - ∑ j, g j q₀, fun q hq => ?_⟩
  set F : S → ℤ := f - fun q => ∑ j, g j q with hF
  suffices h : F q = F q₀ by simp only [hF, Pi.sub_apply] at h; linarith
  have hcl : ∀ {χ : Fin d → Circle → S}, IsCurveFamily χ → ∀ k, IsClosed (range (χ k)) :=
    fun hχ k => (isCompact_range (hχ.continuous k)).isClosed
  have hloc : ∀ {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus (range ∘ a))
      (torus (range ∘ b)) x y} {h : S → ℤ}, FloerAnalysis.IsDomain (range ∘ a) (range ∘ b) φ h →
      ∀ r ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 r, h z = h r := fun {x y φ h} hh r hr => by
    obtain ⟨hra, hrb⟩ := notMem_of_mem_offCurves hr
    have hopen : IsOpen (offCurves (range ∘ a) (range ∘ b)) :=
      ((isClosed_iUnion_of_finite fun k => hcl ha k).union
        (isClosed_iUnion_of_finite fun k => hcl hb k)).isOpen_compl
    filter_upwards [CLS.eventually_hasClassMultiplicity (hcl ha) (hcl hb) hra hrb
      ((hh r hr _).2 rfl), hopen.mem_nhds hr] with z hz hzo
    exact ((hh z hzo _).1 hz).symm
  -- angles along the arcs
  have hπ := ModelDisk.neg_pi_div_two_le_pi_div_two
  have hπ' := ModelDisk.pi_div_two_le_three_pi_div_two
  let zb : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let zt : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  have hzt : (zt : ℂ) = Complex.exp ((π / 2 : ℝ) * Complex.I) :=
    ModelDisk.exp_pi_div_two_mul_I'.symm
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hlifts : ∀ {x y : SymmetricProductSpace S d}
      {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)},
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y w →
      ∃ va vb, IsBoundaryLift a w (-(π / 2)) (π / 2) va ∧
        IsBoundaryLift b w (π / 2) (3 * π / 2) vb := by
    intro x y w hw
    refine (exists_isBoundaryLift ha fun t ht => ?_).elim fun va hva =>
      (exists_isBoundaryLift hb fun t ht => ?_).elim fun vb hvb => ⟨va, vb, hva, hvb⟩
    · rw [diskExtension, dif_pos (hball t)]
      exact hw.2.2.1 _ (Complex.norm_exp_ofReal_mul_I t)
        (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
    · rw [diskExtension, dif_pos (hball t)]
      exact hw.2.2.2 _ (Complex.norm_exp_ofReal_mul_I t) (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  obtain ⟨va, vb, hva, hvb⟩ := hlifts hu
  choose wa wb hwa hwb using fun j => hlifts (hv j)
  have hI : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := ModelDisk.exp_pi_div_two_mul_I'
  have hends : ∀ {x y : SymmetricProductSpace S d}
      {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)},
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y w →
      diskExtension w (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x ∧
      diskExtension w (Complex.exp ((π / 2 : ℝ) * Complex.I)) = y ∧
      diskExtension w (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x := by
    intro x y w hw
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, hI, ModelDisk.exp_three_pi_div_two_mul_I,
      diskExtension, dif_pos zb.2, diskExtension, dif_pos zt.2]
    exact ⟨hw.1 _ rfl, hw.2.1 _ rfl, hw.1 _ rfl⟩
  choose Θ' hΘ' using fun (W : C(S, Circle)) (j : Fin l) =>
    exists_angle_closedBall ((ClassExistence.productMap (d := d) W).comp (v j))
  choose Θ hΘ using fun W : C(S, Circle) =>
    exists_angle_closedBall ((ClassExistence.productMap (d := d) W).comp u)
  choose Ha hHa using fun i k => Circle.exists_lift ((U i).comp ⟨a k, ha.continuous k⟩)
  choose Hb hHb using fun i k => Circle.exists_lift ((V i).comp ⟨b k, hb.continuous k⟩)
  have hta : ∀ k θ, crossCount θ (va k (-(π / 2))) (va k (π / 2)) =
      ∑ j, crossCount θ (wa j k (-(π / 2))) (wa j k (π / 2)) :=
    crossCount_eq_sum ha hU hHa (p := p) (s := fun k => va k (-(π / 2)))
      (t := fun k => va k (π / 2)) (σ := fun j k => wa j k (-(π / 2)))
      (τ := fun j k => wa j k (π / 2))
      ((hva.2 _ (left_mem_Icc.2 hπ)).trans (hends hu).1)
      ((hva.2 _ (right_mem_Icc.2 hπ)).trans (hends hu).2.1)
      (fun j => ((hwa j).2 _ (left_mem_Icc.2 hπ)).trans (hends (hv j)).1)
      (fun j => ((hwa j).2 _ (right_mem_Icc.2 hπ)).trans (hends (hv j)).2.1)
      fun i => by
        have hb' : (zb : ℂ) = Complex.exp ((-(π / 2) : ℝ) * Complex.I) :=
          ModelDisk.exp_neg_pi_div_two_mul_I.symm
        rw [← turn_eq_sum hπ hva (hHa i) (hΘ (U i)) hb' hzt,
          hturn (U i) (Or.inl (mem_range_self i)) _ _ (hΘ _) (hΘ' _) zb zt rfl rfl]
        exact Finset.sum_congr rfl fun j _ =>
          turn_eq_sum hπ (hwa j) (hHa i) (hΘ' (U i) j) hb' hzt
  have htb : ∀ k θ, crossCount θ (vb k (π / 2)) (vb k (3 * π / 2)) =
      ∑ j, crossCount θ (wb j k (π / 2)) (wb j k (3 * π / 2)) := fun k θ => by
    have h := crossCount_eq_sum hb hV hHb (p := p) (s := fun k => vb k (3 * π / 2))
      (t := fun k => vb k (π / 2)) (σ := fun j k => wb j k (3 * π / 2))
      (τ := fun j k => wb j k (π / 2))
      ((hvb.2 _ (right_mem_Icc.2 hπ')).trans (hends hu).2.2)
      ((hvb.2 _ (left_mem_Icc.2 hπ')).trans (hends hu).2.1)
      (fun j => ((hwb j).2 _ (right_mem_Icc.2 hπ')).trans (hends (hv j)).2.2)
      (fun j => ((hwb j).2 _ (left_mem_Icc.2 hπ')).trans (hends (hv j)).2.1)
      (fun i => by
        have hb' : (zb : ℂ) = Complex.exp ((3 * π / 2 : ℝ) * Complex.I) :=
          ModelDisk.exp_three_pi_div_two_mul_I.symm
        have e0 := turn_eq_sum hπ' hvb (hHb i) (hΘ (V i)) hzt hb'
        have e1 := fun j =>
          turn_eq_sum hπ' (hwb j) (hHb i) (hΘ' (V i) j) hzt hb'
        have e := hturn (V i) (Or.inr (mem_range_self i)) _ _ (hΘ _) (hΘ' _) zb zt rfl rfl
        simp only [Finset.sum_sub_distrib] at e0 e1 e ⊢
        have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e1 j
        simp only [Finset.sum_sub_distrib] at this
        linarith) k θ
    rw [crossCount_swap θ (vb k (3 * π / 2)), h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (crossCount_swap θ (wb j k (3 * π / 2)) _).symm
  refine eq_of_forall_hasJump_zero ha hb hab (f := F) (fun r hr => ?_) (fun k θ h => ?_)
    (fun k θ h => ?_) hq hq₀
  · filter_upwards [hloc hf r hr, eventually_all.2 fun j => hloc (hg j) r hr] with z h1 h2
    simp only [hF, Pi.sub_apply, h1, Finset.sum_congr rfl fun j _ => h2 j]
  · have h1 := hasJump_lower ha hb hu hva
      (fun w hwa hwb => hasWindingAt_of_isDomain hu hf hwa hwb) k θ h
    have h2 := hasJump_sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      hasJump_lower ha hb (hv j) (hwa j)
        (fun w hwa' hwb' => hasWindingAt_of_isDomain (hv j) (hg j) hwa' hwb') k θ h
    simpa [hta] using h1.sub h2
  · have h1 := hasJump_upper ha hb hu hvb
      (fun w hwa hwb => hasWindingAt_of_isDomain hu hf hwa hwb) k θ h
    have h2 := hasJump_sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      hasJump_upper ha hb (hv j) (hwb j)
        (fun w hwa' hwb' => hasWindingAt_of_isDomain (hv j) (hg j) hwa' hwb') k θ h
    simpa [htb] using h1.sub h2

end FurtherProofs.RationalSurgery.FloerAnalysis.Bubble
