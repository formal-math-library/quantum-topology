/-
Lemmas only: the turns of one map to the circle on the lifts of the vertices of triangles.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.WindowTurns
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Classes.Turns
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair

/-!
# Turn values of third vertices

A map `u` to the circle that turns along one circle `b l` of the middle family only, and of the
third family only along `c l`, gives a point of the first and third tori the number
`∑ F (s k) - ∑ H (r k)`, read on lifts `F`, `H` of `u` along the two families.  It changes along
a disc by a multiple of the degree on `c l`.  For triangles whose edges on the third family keep
off a turn, equal values at the third vertices say that the middle edges turn alike, so the third
vertices are joined as soon as the first ones are, and conversely.

## Main results

* `FloerTheory.NegativeDefinite.exists_turns_of_path`: the displacement along a path in a torus.
* `FloerTheory.NegativeDefinite.nonempty_whitneyClass_of_middle_displacement`: one map decides.
* `FloerTheory.NegativeDefinite.exists_turnValue_sub_eq`: the values along a disc.
* `FloerTheory.NegativeDefinite.nonempty_whitneyClass_of_turnValue`: joined third vertices.
* `FloerTheory.NegativeDefinite.nonempty_whitneyClass_first_of_turnValue`: joined first vertices.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Orientation Manifold3 FarFloer.Signs
open scoped Real unitInterval

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' θ v v' : SymmetricProductSpace S d}

/-- **The displacement along a path in a torus.**  It is the change of the lifts at the ends and
whole turns of the curves, none on a curve with an angle that the path avoids and the ends do not
separate. -/
theorem exists_turns_of_path (hc : IsCurveFamily c) (u : C(S, Circle))
    {H : Fin d → C(ℝ, ℝ)} (hH : ∀ k w, Circle.exp (H k w) = u (c k (Circle.exp w)))
    (p : Path x v) (hp : ∀ r, p r ∈ torus (range ∘ c)) {s t : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = v) :
    ∃ n : Fin d → ℤ,
      Circle.displacement (ClassExistence.productMap u) p =
          (∑ k, (H k (t k) - H k (s k))) / (2 * π) +
            ∑ k, (n k : ℝ) * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) ∧
        ∀ k w, (∀ r, c k (Circle.exp w) ∉ SymmetricProductSpace.points (p r)) →
          crossCount w (s k) (t k) = -n k := by
  have hemb := isClosedEmbedding_torusParam hc
  choose τ hτ using fun r => exists_param_of_mem_torus (hp r)
  have hτc : Continuous τ := by
    rw [hemb.isEmbedding.continuous_iff]
    exact p.continuous.congr fun r => (hτ r).symm
  have h0 : τ 0 = fun k => Circle.exp (s k) :=
    hemb.injective ((hτ 0).trans (p.source.trans hs.symm))
  have h1 : τ 1 = fun k => Circle.exp (t k) :=
    hemb.injective ((hτ 1).trans (p.target.trans ht.symm))
  let P : ∀ k, Path (τ 0 k) (τ 1 k) := fun k =>
    ⟨⟨fun r => τ r k, (continuous_apply k).comp hτc⟩, rfl, rfl⟩
  choose L hL using fun k => Circle.exists_angle (ContinuousMap.id Circle) (P k)
  have hLτ : ∀ k r, Circle.exp (L k r) = τ r k := hL
  choose m hm using fun k => Circle.exp_eq_exp.1 ((hLτ k 0).trans (congrFun h0 k))
  choose q hq using fun k => Circle.exp_eq_exp.1 ((hLτ k 1).trans (congrFun h1 k))
  set M : Fin d → C(I, ℝ) := fun k => ⟨fun r => L k r - m k * (2 * π), by fun_prop⟩
  have hM : ∀ k r, Circle.exp (M k r) = τ r k := fun k r => by
    simp [M, Circle.exp_sub, hLτ]
  have hM0 : ∀ k, M k 0 = s k := fun k => by simp [M, hm k]
  have hM1 : ∀ k, M k 1 = t k + (q k - m k : ℤ) * (2 * π) := fun k => by
    simp [M, hq k]
    ring
  refine ⟨fun k => q k - m k, ?_, fun k w hw => ?_⟩
  · rw [Circle.displacement_eq _ p ⟨fun r => ∑ k, H k (M k r), by fun_prop⟩ fun r => by
      rw [← hτ r, ClassExistence.productMap_mk]
      refine (map_sum Circle.expHom (fun k => H k (M k r)) Finset.univ).trans
        (congrArg _ (funext fun k => ?_))
      rw [← hM k r]
      exact hH k (M k r)]
    simp only [ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM0 k, hM1 k, Circle.lift_add_int_mul (f := u.comp ⟨c k, hc.continuous k⟩)
      (H k).continuous (hH k)]
    field_simp
    ring
  · have hzero : crossCount w (M k 0) (M k 1) = 0 :=
      FarFloer.Cosmetic.crossCount_eq_zero fun j hj => by
        obtain ⟨r, hr⟩ : ∃ r, M k r = w + j * (2 * π) := by
          rcases le_total (M k 0) (M k 1) with h | h
          · rw [uIcc_of_le h] at hj
            exact intermediate_value_univ 0 1 (M k).continuous hj
          · rw [uIcc_of_ge h] at hj
            exact intermediate_value_univ 1 0 (M k).continuous hj
        refine hw r ?_
        rw [← hτ r]
        refine SymmetricProductSpace.mem_points_mk.2 ⟨k, ?_⟩
        rw [← hM k r, hr, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    rw [hM0 k, hM1 k, ← crossCount_add w (s k) (t k),
      DomainDetermines.crossCount_add_int_mul] at hzero
    linarith

/-- The displacement along a path in a torus on whose curves the map does not turn. -/
theorem displacement_eq_of_degree_eq_zero (hc : IsCurveFamily c) (u : C(S, Circle))
    {H : Fin d → C(ℝ, ℝ)} (hH : ∀ k w, Circle.exp (H k w) = u (c k (Circle.exp w)))
    (h0 : ∀ k, Circle.degree (u.comp ⟨c k, hc.continuous k⟩) = 0)
    (p : Path x v) (hp : ∀ r, p r ∈ torus (range ∘ c)) {s t : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = v) :
    Circle.displacement (ClassExistence.productMap u) p =
      (∑ k, (H k (t k) - H k (s k))) / (2 * π) := by
  obtain ⟨n, hn, -⟩ := exists_turns_of_path hc u hH p hp hs ht
  simp [hn, h0]

/-- The displacement along a path in a torus whose one turning curve has an angle that the path
avoids and the ends do not separate. -/
theorem displacement_eq_of_avoided (hc : IsCurveFamily c) (u : C(S, Circle))
    {H : Fin d → C(ℝ, ℝ)} (hH : ∀ k w, Circle.exp (H k w) = u (c k (Circle.exp w))) (l : Fin d)
    (h0 : ∀ k, k ≠ l → Circle.degree (u.comp ⟨c k, hc.continuous k⟩) = 0)
    (p : Path x v) (hp : ∀ r, p r ∈ torus (range ∘ c)) {s t : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = v) {w : ℝ}
    (hw : ∀ r, c l (Circle.exp w) ∉ SymmetricProductSpace.points (p r))
    (hst : crossCount w (s l) (t l) = 0) :
    Circle.displacement (ClassExistence.productMap u) p =
      (∑ k, (H k (t k) - H k (s k))) / (2 * π) := by
  obtain ⟨n, hn, hcc⟩ := exists_turns_of_path hc u hH p hp hs ht
  have hnl : n l = 0 := by linarith [hcc l w hw]
  rw [hn, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · simp [hnl]
  · simp [h0 k hk]

/-- **One map decides.**  If all middle circles but `b l` are combinations of the last family, a
map turns along none of them and along `b l`, and the two middle edges turn alike under it, the
third vertices are joined. -/
theorem nonempty_whitneyClass_of_middle_displacement {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (u₀ : C(S, Circle)) (l : Fin d)
    (hspan : ∀ k, k ≠ l → ∃ ν : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨b k, hb.continuous k⟩) =
        ∑ i, ν i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩))
    (hb0 : ∀ k, k ≠ l → Circle.degree (u₀.comp ⟨b k, hb.continuous k⟩) = 0)
    (hbl : Circle.degree (u₀.comp ⟨b l, hb.continuous l⟩) ≠ 0)
    (pa : Path x v) (pb : Path x θ) (pc : Path θ v) (hpa : ∀ r, pa r ∈ torus (range ∘ a))
    (hpb : ∀ r, pb r ∈ torus (range ∘ b)) (hpc : ∀ r, pc r ∈ torus (range ∘ c))
    (pa' : Path x v') (pb' : Path x θ) (pc' : Path θ v') (hpa' : ∀ r, pa' r ∈ torus (range ∘ a))
    (hpb' : ∀ r, pb' r ∈ torus (range ∘ b)) (hpc' : ∀ r, pc' r ∈ torus (range ∘ c))
    (hsum : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) pa =
      Circle.displacement (ClassExistence.productMap u) pb +
        Circle.displacement (ClassExistence.productMap u) pc)
    (hsum' : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) pa' =
      Circle.displacement (ClassExistence.productMap u) pb' +
        Circle.displacement (ClassExistence.productMap u) pc')
    (heq : Circle.displacement (ClassExistence.productMap u₀) pb' =
      Circle.displacement (ClassExistence.productMap u₀) pb) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') := by
  classical
  obtain ⟨n, hn⟩ := exists_turns_of_loop hb (pb.symm.trans pb') (mem_trans (mem_symm hpb) hpb')
  have hn' : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap u) pb' =
      Circle.displacement (ClassExistence.productMap u) pb +
        ∑ k, (n k : ℝ) * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) := fun u => by
    have e := hn u
    rw [Circle.displacement_trans, Circle.displacement_symm] at e
    push_cast at e
    linarith
  have hnl : n l = 0 := by
    have h := hn' u₀
    rw [heq, Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun k _ hk => by
      simp [hb0 k hk]] at h
    have h' : (n l : ℝ) * Circle.degree (u₀.comp ⟨b l, hb.continuous l⟩) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h').resolve_right (by exact_mod_cast hbl)
  choose ν hν using hspan
  let νs : Fin d → Fin d → ℤ := fun k => if hk : k = l then 0 else ν k hk
  refine nonempty_whitneyClass_of_middle_turns hS hd ha hb hc pa pb pc hpa hpc pa' pb' pc' hpa'
    hpc' hsum hsum' (n := n) (fun u => ?_) (μ := 0) (ν := fun i => ∑ k, n k * νs k i) fun u => ?_
  · rw [hn' u]
    push_cast
    rfl
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne k l with rfl | hk
    · simp [hnl]
    · simp only [νs, dif_neg hk, hν k hk u, Finset.mul_sum, mul_assoc]

/-- **The values along a disc** change by a multiple of the degree on the one turning curve of
the third family. -/
theorem exists_turnValue_sub_eq (ha : IsCurveFamily a) (hc : IsCurveFamily c) (u : C(S, Circle))
    {F H : Fin d → C(ℝ, ℝ)} (hF : ∀ k w, Circle.exp (F k w) = u (a k (Circle.exp w)))
    (hH : ∀ k w, Circle.exp (H k w) = u (c k (Circle.exp w))) (l : Fin d)
    (ha0 : ∀ k, Circle.degree (u.comp ⟨a k, ha.continuous k⟩) = 0)
    (hc0 : ∀ k, k ≠ l → Circle.degree (u.comp ⟨c k, hc.continuous k⟩) = 0)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') {s s' r r' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = v)
    (hs' : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s' k))) = v')
    (hr : SymmetricProductSpace.mk (fun k => c k (Circle.exp (r k))) = v)
    (hr' : SymmetricProductSpace.mk (fun k => c k (Circle.exp (r' k))) = v') :
    ∃ j : ℤ, ∑ k, (F k (s' k) - H k (r' k)) - ∑ k, (F k (s k) - H k (r k)) =
      j * Circle.degree (u.comp ⟨c l, hc.continuous l⟩) * (2 * π) := by
  induction φ using Quot.ind with
  | mk w =>
  obtain ⟨p, q, hp, hq, h⟩ := exists_paths_of_disc w.2
  obtain ⟨n, hn, -⟩ := exists_turns_of_path hc u hH q hq hr hr'
  refine ⟨n l, ?_⟩
  have hl : ∑ k, (n k : ℝ) * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) =
      n l * Circle.degree (u.comp ⟨c l, hc.continuous l⟩) :=
    Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun k _ hk => by simp [hc0 k hk]
  rw [← Circle.displacement_homotopic _ h,
    displacement_eq_of_degree_eq_zero ha u hF ha0 p hp hs hs', hl] at hn
  field_simp at hn
  simp only [Finset.sum_sub_distrib] at hn ⊢
  linarith

/-- **Joined third vertices.**  Triangles at joined first vertices whose edges on the third
family turn by the change of the lifts have joined third vertices if the values agree. -/
theorem nonempty_whitneyClass_of_turnValue {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (u : C(S, Circle)) {F H : Fin d → C(ℝ, ℝ)}
    (hF : ∀ k w, Circle.exp (F k w) = u (a k (Circle.exp w))) (l : Fin d)
    (hspan : ∀ k, k ≠ l → ∃ ν : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨b k, hb.continuous k⟩) =
        ∑ i, ν i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩))
    (ha0 : ∀ k, Circle.degree (u.comp ⟨a k, ha.continuous k⟩) = 0)
    (hb0 : ∀ k, k ≠ l → Circle.degree (u.comp ⟨b k, hb.continuous k⟩) = 0)
    (hbl : Circle.degree (u.comp ⟨b l, hb.continuous l⟩) ≠ 0)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    (A : Path x v) (B : Path x θ) (C : Path θ v) (hA : ∀ r, A r ∈ torus (range ∘ a))
    (hB : ∀ r, B r ∈ torus (range ∘ b)) (hC : ∀ r, C r ∈ torus (range ∘ c))
    (A' : Path x' v') (B' : Path x' θ) (C' : Path θ v') (hA' : ∀ r, A' r ∈ torus (range ∘ a))
    (hB' : ∀ r, B' r ∈ torus (range ∘ b)) (hC' : ∀ r, C' r ∈ torus (range ∘ c))
    (hsum : ∀ w : C(S, Circle), Circle.displacement (ClassExistence.productMap w) A =
      Circle.displacement (ClassExistence.productMap w) B +
        Circle.displacement (ClassExistence.productMap w) C)
    (hsum' : ∀ w : C(S, Circle), Circle.displacement (ClassExistence.productMap w) A' =
      Circle.displacement (ClassExistence.productMap w) B' +
        Circle.displacement (ClassExistence.productMap w) C')
    {sx sv sv' e r r' : Fin d → ℝ}
    (hsx : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sx k))) = x)
    (hsv : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sv k))) = v)
    (hsv' : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sv' k))) = v')
    (hCu : Circle.displacement (ClassExistence.productMap u) C =
      (∑ k, (H k (r k) - H k (e k))) / (2 * π))
    (hCu' : Circle.displacement (ClassExistence.productMap u) C' =
      (∑ k, (H k (r' k) - H k (e k))) / (2 * π))
    (heq : ∑ k, (F k (sv k) - H k (r k)) = ∑ k, (F k (sv' k) - H k (r' k))) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') := by
  induction φ using Quot.ind with
  | mk w =>
  obtain ⟨p, q, hp, hq, h⟩ := exists_paths_of_disc w.2
  refine nonempty_whitneyClass_of_middle_displacement hS hd ha hb hc u l hspan hb0 hbl A B C hA
    hB hC (p.trans A') (q.trans B') C' (mem_trans hp hA') (mem_trans hq hB') hC' hsum
    (fun f => ?_) ?_
  · rw [Circle.displacement_trans, Circle.displacement_trans, hsum' f,
      Circle.displacement_homotopic _ h]
    ring
  · have eA := displacement_eq_of_degree_eq_zero ha u hF ha0 A hA hsx hsv
    have eA' := displacement_eq_of_degree_eq_zero ha u hF ha0 (p.trans A') (mem_trans hp hA')
      hsx hsv'
    rw [Circle.displacement_trans, Circle.displacement_homotopic _ h, hsum' u, hCu'] at eA'
    rw [hsum u, hCu] at eA
    rw [Circle.displacement_trans]
    have := congrArg (fun z : ℝ => z / (2 * π)) heq
    simp only [Finset.sum_sub_distrib, sub_div] at eA eA' this ⊢
    linarith

/-- **Joined first vertices.**  Triangles with joined third vertices whose edges on the third
family turn by the change of the lifts have joined first vertices if the values agree. -/
theorem nonempty_whitneyClass_first_of_turnValue {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (u : C(S, Circle)) {F H : Fin d → C(ℝ, ℝ)}
    (hF : ∀ k w, Circle.exp (F k w) = u (a k (Circle.exp w))) (l : Fin d)
    (hspan : ∀ k, k ≠ l → ∃ ν : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨c k, hc.continuous k⟩) =
        ∑ i, ν i * Circle.degree (u.comp ⟨b i, hb.continuous i⟩))
    (ha0 : ∀ k, Circle.degree (u.comp ⟨a k, ha.continuous k⟩) = 0)
    (hc0 : ∀ k, k ≠ l → Circle.degree (u.comp ⟨c k, hc.continuous k⟩) = 0)
    (hcl : Circle.degree (u.comp ⟨c l, hc.continuous l⟩) ≠ 0)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v')
    (A : Path x v) (B : Path x θ) (C : Path θ v) (hA : ∀ r, A r ∈ torus (range ∘ a))
    (hB : ∀ r, B r ∈ torus (range ∘ b)) (hC : ∀ r, C r ∈ torus (range ∘ c))
    (A' : Path x' v') (B' : Path x' θ) (C' : Path θ v') (hA' : ∀ r, A' r ∈ torus (range ∘ a))
    (hB' : ∀ r, B' r ∈ torus (range ∘ b)) (hC' : ∀ r, C' r ∈ torus (range ∘ c))
    (hsum : ∀ w : C(S, Circle), Circle.displacement (ClassExistence.productMap w) A =
      Circle.displacement (ClassExistence.productMap w) B +
        Circle.displacement (ClassExistence.productMap w) C)
    (hsum' : ∀ w : C(S, Circle), Circle.displacement (ClassExistence.productMap w) A' =
      Circle.displacement (ClassExistence.productMap w) B' +
        Circle.displacement (ClassExistence.productMap w) C')
    {sv sv' e r r' : Fin d → ℝ}
    (hsv : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sv k))) = v)
    (hsv' : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sv' k))) = v')
    (hCu : Circle.displacement (ClassExistence.productMap u) C =
      (∑ k, (H k (r k) - H k (e k))) / (2 * π))
    (hCu' : Circle.displacement (ClassExistence.productMap u) C' =
      (∑ k, (H k (r' k) - H k (e k))) / (2 * π))
    (heq : ∑ k, (F k (sv k) - H k (r k)) = ∑ k, (F k (sv' k) - H k (r' k))) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') := by
  induction φ using Quot.ind with
  | mk w =>
  obtain ⟨p, q, hp, hq, h⟩ := exists_paths_of_disc w.2
  refine nonempty_whitneyClass_of_middle_displacement hS hd ha hc hb u l hspan hc0 hcl A.symm
    C.symm B.symm (mem_symm hA) (mem_symm hC) (mem_symm hB) (p.trans A'.symm) (q.trans C'.symm)
    B'.symm (mem_trans hp (mem_symm hA')) (mem_trans hq (mem_symm hC')) (mem_symm hB')
    (fun f => ?_) (fun f => ?_) ?_
  · simp only [Circle.displacement_symm, hsum f]
    ring
  · simp only [Circle.displacement_trans, Circle.displacement_symm, hsum' f,
      Circle.displacement_homotopic _ h]
    ring
  · have ep := displacement_eq_of_degree_eq_zero ha u hF ha0 p hp hsv hsv'
    rw [Circle.displacement_homotopic _ h] at ep
    simp only [Circle.displacement_trans, Circle.displacement_symm, hCu, hCu']
    have := congrArg (fun z : ℝ => z / (2 * π)) heq
    simp only [Finset.sum_sub_distrib, sub_div] at ep this ⊢
    linarith

end FloerTheory.NegativeDefinite

end
