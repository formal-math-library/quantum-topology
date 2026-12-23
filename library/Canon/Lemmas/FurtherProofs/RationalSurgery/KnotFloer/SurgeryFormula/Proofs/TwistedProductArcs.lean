/-
The arcs of the reference triangles of the product.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedWindowProduct

/-!
# The arcs of the product

The jumps of a reference triangle from the window `w` to the window `v` beside it fix the lengths
of its arcs on the two twisted curves.  As no turns of the map to the circle are left, its arc on
the meridian is that between the levels of the two strands less `m (w - 1)` turns.  So reference
triangles are the products of the window product of a twisted system.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_product_arcs`: the arcs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Arcs with the same ends that pass one angle equally often have one length. -/
private theorem length_eq_of_crossCount {s e s' e' θ : ℝ} (hs : Circle.exp s' = Circle.exp s)
    (he : Circle.exp e' = Circle.exp e) (h : crossCount θ s' e' = crossCount θ s e) :
    e' - s' = e - s := by
  obtain ⟨i, rfl⟩ := Circle.exp_eq_exp.1 hs
  obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 he
  rw [← crossCount_add θ _ e _, DomainDetermines.crossCount_add_int_mul,
    ← crossCount_add θ _ s e, crossCount_swap, DomainDetermines.crossCount_add_int_mul] at h
  obtain rfl : j = i := by omega
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {e : ℕ}
  {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- **The arcs of a reference triangle** between the windows `w` and `v`. -/
theorem exists_product_arcs (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
    (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) (hη : b + ε * q ≤ F.s₀ + η / 2)
    (hι : Topology.IsEmbedding ι) (hM : IsBandLifts F M)
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) {w v : ℤ} (hv : v = w ∨ v = w - 1)
    {ψ₀ : TriangleClass (torus (range ∘ shiftedFamily F φ γ))
      (torus (range ∘ fractionalFamily F δ)) (torus (range ∘ F.core)) (D.firstCorner (n * w)).1
      (D.secondCorner (D.windowResidue v)).1 (D.thirdCorner (D.windowResidue v)).1} {f₀ : S → ℤ}
    (h₀ : D.IsCornerReference p (D.windowResidue v) w v ψ₀ f₀) :
    ∃ Δa Δb Δc, HasArcs (shiftedFamily F φ γ) (fractionalFamily F δ) F.core p
        (D.firstCorner (n * w)).1 (D.secondCorner (D.windowResidue v)).1
        (D.thirdCorner (D.windowResidue v)).1 Δa Δb Δc 0 ∧
      Δb F.μ = cornerAngles F a₀ δ₀ q m a c φ w F.μ - secondAngles F a₀ q v F.μ ∧
      Δc F.μ = coreAngles F q n m a ε (b + c) v F.μ - (b + slotLevel q ε (n * v)) -
        (m * (w - 1) : ℤ) * (2 * π) := by
  obtain ⟨g, -, hg, hj, hgp, -⟩ := IsCornerReference.exists_windows D Pf G hη hι h₀ hv
  have hA := D.isCurveFamily_first
  have hB : IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
  have hC := F.isCurveFamily_core
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hconst, hmult, he₁, he₂, he₃, hsum⟩ :=
    exists_triangle_edges hA hB hC ψ₀
  have hgf : ∀ {x : S}, x ∉ circleSet (shiftedFamily F φ γ) → x ∉ circleSet (fractionalFamily F δ) →
      x ∉ circleSet F.core → g x = f x := fun {x} h1 h2 h3 =>
    (hmult x h1 h2 h3 _).1 (hg x (fun k h => h1 (mem_iUnion.2 ⟨k, h⟩))
      (fun k h => h2 (mem_iUnion.2 ⟨k, h⟩)) fun k h => h3 (mem_iUnion.2 ⟨k, h⟩))
  have hp := D.base_notMem Pf G
  have hfp : f p = 0 := (hgf (hp 1) (hp 2) (hp 3)).symm.trans hgp
  obtain ⟨hμ, -⟩ := h₀
  have h : HasArcs (shiftedFamily F φ γ) (fractionalFamily F δ) F.core p
      (D.firstCorner (n * w)).1 (D.secondCorner (D.windowResidue v)).1
      (D.thirdCorner (D.windowResidue v)).1 (ea - sa) (eb - sb) (ec - sc) 0 :=
    ⟨ψ₀, 0, f, sa, ea, sb, eb, sc, ec, hμ,
      fun x h₁ h₂ h₃ => (hmult x (fun h => (mem_iUnion.1 h).elim h₁)
        (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl,
      hconst, he₁, he₃, he₂, hsum, rfl, rfl, rfl, by rw [hfp]; rfl⟩
  obtain ⟨hγw, hδw, hcorner⟩ := D.firstCorner_window hM hγ hδ w
  obtain ⟨hδv, hcv, hturns⟩ := D.secondCorner_window hδ v
  obtain ⟨hl₁, hl₂, hl₃⟩ := isMeridianLift (φ := φ) hM hγ hδ
  -- the third corner by its angles
  set tγ : Fin (t + 1) → ℝ := update (fun _ => π - φ) F.μ ((a₀ + v * (2 * π)) / q) with htγ
  set tc : Fin (t + 1) → ℝ := update (fun _ => π - φ) F.μ (b + slotLevel q ε (n * v)) with htc
  have hv₁ : SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k (Circle.exp (tγ k))) =
      (D.thirdCorner (D.windowResidue v)).1 := by
    refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg _ ?_)
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [htγ, update_self, update_self, (D.strandParam_windowResidue v).1]
    · rw [htγ, update_of_ne hk, update_of_ne hk]
  have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  have hpt : γ (Circle.exp ((a₀ + v * (2 * π)) / q)) =
      F.band F.μ (b + slotLevel q ε (n * v), 0) := by
    have h := D.first.exp_window_eq (n := v) (l := 0) (j := n * v) (by ring) a₀
    rw [h, ← turnLevel_of_le (q := q) (n := n) (ε := ε) (j := n * v)
        (by norm_num : (0 : ℝ) ≤ 5 / 8), ← D.first.apply_strandParam _ h0]
    simp [strandParam]
  have hwave : shiftHeight φ (π - φ) = 0 := by simp [shiftHeight]
  have hv₃ : SymmetricProductSpace.mk (fun k => F.core k (Circle.exp (tc k))) =
      (D.thirdCorner (D.windowResidue v)).1 := by
    refine Eq.trans (congrArg SymmetricProductSpace.mk (funext fun k => ?_)) hv₁
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [htc, update_self, htγ, update_self, shiftedFamily_self, F.core_exp, hpt]
    · rw [htc, update_of_ne hk, htγ, update_of_ne hk, shiftedFamily_exp φ γ hk, hwave, F.core_exp]
  have hM₃ : ∑ k, update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ k (tγ k) =
      ∑ k, M k (tc k, 0) := Finset.sum_congr rfl fun k _ => by
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [htc, update_self, htγ, update_self, update_self]
      have := hγ.window v 0 h0
      rwa [mul_zero, sub_zero, turnLevel_of_le (by norm_num : (0 : ℝ) ≤ 5 / 8)] at this
    · rw [htc, update_of_ne hk, htγ, update_of_ne hk, update_of_ne hk, hwave]
  -- the lengths on the two curves
  have hfree : ∀ {A B C : Fin (t + 1) → Circle → S}, IsCurveFamily A → IsCurveFamily B →
      IsCurveFamily C → Crosses B A → Crosses C A → ∀ k, ∃ θ,
      (∀ j, A k (Circle.exp θ) ∉ range (B j)) ∧ ∀ j, A k (Circle.exp θ) ∉ range (C j) := by
    intro A B C hA hB hC hAB hAC k
    obtain ⟨θ, hθ⟩ := exists_free_point hA (n := 2) (b := ![B, C])
      (Fin.forall_fin_two.2 ⟨hB, hC⟩) (Fin.forall_fin_two.2 ⟨hAB, hAC⟩) k
    exact ⟨θ, hθ 0, hθ 1⟩
  have hnot : ∀ {A : Fin (t + 1) → Circle → S} {x : S}, (∀ j, x ∉ range (A j)) → x ∉ circleSet A :=
    fun h hx => (mem_iUnion.1 hx).elim h
  have hlenB : (eb - sb) F.μ =
      cornerAngles F a₀ δ₀ q m a c φ w F.μ - secondAngles F a₀ q v F.μ := by
    obtain ⟨θ, hθA, hθC⟩ := hfree hB hA hC D.crosses_first_second
      (Duality.crosses_symm D.isWavePair_second_core.crosses) F.μ
    refine length_eq_of_crossCount (exp_eq_of_mk_eq hB he₃.start hδv F.μ)
      (exp_eq_of_mk_eq hB he₃.finish hδw F.μ) (θ := θ) ?_
    have h1 := he₃.jump F.μ θ fun h => h.elim (hnot hθA) (hnot hθC)
    rw [fractionalFamily_self] at hθA hθC h1
    refine h1.unique ?_
    have h2 := hj.2 θ fun h => h.elim (hnot hθA) (hnot hθC)
    simp only [cornerAngles, secondAngles, update_self]
    have hθA' : ∀ j, fractionalFamily F δ F.μ (Circle.exp θ) ∉ range (shiftedFamily F φ γ j) :=
      fun j => by rw [fractionalFamily_self]; exact hθA j
    have hθC' : ∀ j, fractionalFamily F δ F.μ (Circle.exp θ) ∉ range (F.core j) :=
      fun j => by rw [fractionalFamily_self]; exact hθC j
    filter_upwards [h2, Stab.eventually_sidePoint_mem_offCurves hB hA hθA',
      Stab.eventually_sidePoint_mem_offCurves hB hC hθC'] with ε' h hab hac
    rw [fractionalFamily_self] at hab hac
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, not_or] at hab hac
    rwa [← hgf hab.1.2 hab.1.1 hac.1.2, ← hgf hab.2.2 hab.2.1 hac.2.2]
  have hlenA : (ea - sa) F.μ = tγ F.μ - cornerAngles F a₀ δ₀ q m a c φ w F.μ := by
    obtain ⟨θ, hθB, hθC⟩ := hfree hA hB hC (Duality.crosses_symm D.crosses_first_second)
      (Duality.crosses_symm D.crosses_first_core) F.μ
    refine length_eq_of_crossCount (exp_eq_of_mk_eq hA he₁.start hγw F.μ)
      (exp_eq_of_mk_eq hA he₁.finish hv₁ F.μ) (θ := θ) ?_
    have h1 := he₁.jump F.μ θ fun h => h.elim (hnot hθB) (hnot hθC)
    rw [shiftedFamily_self] at hθB hθC h1
    refine h1.unique ?_
    have h2 := hj.1 θ fun h => h.elim (hnot hθB) (hnot hθC)
    simp only [htγ, cornerAngles, update_self]
    have hθB' : ∀ j, shiftedFamily F φ γ F.μ (Circle.exp θ) ∉ range (fractionalFamily F δ j) :=
      fun j => by rw [shiftedFamily_self]; exact hθB j
    have hθC' : ∀ j, shiftedFamily F φ γ F.μ (Circle.exp θ) ∉ range (F.core j) :=
      fun j => by rw [shiftedFamily_self]; exact hθC j
    filter_upwards [h2, Stab.eventually_sidePoint_mem_offCurves hA hB hθB',
      Stab.eventually_sidePoint_mem_offCurves hA hC hθC'] with ε' h hab hac
    rw [shiftedFamily_self] at hab hac
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, not_or] at hab hac
    rwa [← hgf hab.1.1 hab.1.2 hac.1.2, ← hgf hab.2.1 hab.2.2 hac.2.2]
  refine ⟨_, _, _, h, hlenB, ?_⟩
  -- the turns at the start of the arc on the cores
  set r : Fin (t + 1) → ℝ := fun k => coreAngles F q n m a ε (b + c) v k - (ec k - sc k) with hr
  have hrv : SymmetricProductSpace.mk (fun k => F.core k (Circle.exp (r k))) =
      (D.thirdCorner (D.windowResidue v)).1 := by
    refine (congrArg _ (funext fun k => congrArg (F.core k) ?_)).trans he₂.start
    rw [hr, Circle.exp_sub, Circle.exp_sub, exp_eq_of_mk_eq hC hcv he₂.finish k, div_div_cancel]
  have hedge : ∀ {E : Fin (t + 1) → Circle → S} {H : Fin (t + 1) → ℝ → ℝ} {N : ℤ},
      IsCurveFamily E → IsMeridianLift F.map E F.μ N H →
      ∀ {x : SymmetricProductSpace S (t + 1)} {s s' : Fin (t + 1) → ℝ},
      SymmetricProductSpace.mk (fun k => E k (Circle.exp (s k))) = x →
      SymmetricProductSpace.mk (fun k => E k (Circle.exp (s' k))) = x → s F.μ = s' F.μ →
      ∑ k, H k (s k) = ∑ k, H k (s' k) := by
    intro E H N hE hH x s s' hs hs' he
    obtain ⟨i, hi, h⟩ := hH.exists_sum_eq hE hs' hs
    rw [he] at hi
    obtain rfl : i = 0 := by
      have : (i : ℝ) * (2 * π) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
    simpa using h
  have hend : ∀ {E : Fin (t + 1) → Circle → S} {x y : SymmetricProductSpace S (t + 1)}
      {s s' e' : Fin (t + 1) → ℝ}, IsCurveFamily E →
      SymmetricProductSpace.mk (fun k => E k (Circle.exp (s k))) = x →
      SymmetricProductSpace.mk (fun k => E k (Circle.exp (s' k))) = x →
      SymmetricProductSpace.mk (fun k => E k (Circle.exp (e' k))) = y →
      SymmetricProductSpace.mk (fun k => E k (Circle.exp (s k + (e' k - s' k)))) = y :=
    fun hE hs hs' he' => (congrArg _ (funext fun k => congrArg _ (by
      rw [Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq hE hs hs' k, mul_div_cancel]))).trans he'
  have hS := h.sum_eq_zero hA hB hC hγw hδv hrv F.map hl₁.isLift hl₂.isLift hl₃.isLift
  simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hS
  rw [hedge hA hl₁ (hend hA hγw he₁.start he₁.finish) hv₁
      (by simp only [Pi.sub_apply] at hlenA; linarith),
    hedge hB hl₂ (hend hB hδv he₃.start he₃.finish) hδw
      (by simp only [Pi.sub_apply] at hlenB; linarith), ← hturns] at hS
  simp only [hr, sub_add_cancel] at hS
  obtain ⟨i, hi, hi'⟩ := hl₃.exists_sum_eq hC hv₃ hrv
  simp only [hr] at hi'
  have hi₀ : i = m * (w - 1) := by
    have : ((i * 1 : ℤ) : ℝ) * (2 * π) = ((m * (w - 1) : ℤ) : ℝ) * (2 * π) := by linarith
    have := mul_right_cancel₀ Real.two_pi_pos.ne' this
    exact_mod_cast (by simpa using this : (i : ℝ) = ((m * (w - 1) : ℤ) : ℝ))
  subst hi₀
  simp only [hr, htc, update_self] at hi
  simp only [Pi.sub_apply]
  linarith

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
