/-
The generators joined to a given one by classes of Whitney disks are odd in number.
-/
import Canon.Lemmas.HeegaardFloer.EulerCharacteristic.CrossingRing
import Canon.Lemmas.LinearAlgebra.MatrixRowQuotient
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.EulerCharacteristic.ArcTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.EulerCharacteristic.CrossingJumps

/-!
# Generators up to Whitney classes

Let maps `uᵢ` of a closed surface of genus `g` to the circle be `-1` on the circle `aᵢ` only and
change there the sign of their imaginary part, with degree zero along the circles of the family
`a` and dual loops, and let the circles have dual maps.  The integer parts of the angles of the
`uᵢ` at the crossings label the generators in the cokernel of the degrees along the circles of
`b`.  Two generators are joined by a class exactly when their labels agree, and when the cokernel
is finite every label has an odd number of generators: the first is the invariant `ε`, the second
is the reduction modulo two of the Euler characteristic `±1` in each `Spin^c` structure.  So a
map to the circle which is `1` on `a`, has degree one on some loop and degree a multiple of `n`
along each circle of `b` turns between a fixed generator and others by every residue modulo `n`.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.4; *properties and applications*, Proposition 5.1.

## Main results

* `FloerAnalysis.CrossingRing.exists_label`: the labels and the count.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Bruschlinsky Function
open scoped Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

open _root_.FloerAnalysis _root_.FloerAnalysis.CrossingRing

/-- Degrees of a system of maps along a family of circles, one row for each circle. -/
def degreeMatrix {S : Type*} [TopologicalSpace S] {g : ℕ} (u : Fin g → C(S, Circle))
    (b : Fin g → C(Circle, S)) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun j m => Circle.degree ((u m).comp (b j))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {a b : Fin g → Circle → S}

/-- **Labels of the generators.**  In the cokernel of the degrees along the circles of `b` of
maps `u` as in the introduction, generators have labels that agree exactly for generators joined
by a class, and each label is that of an odd number of generators when the determinant of the
degrees is not zero.  Then the turns along `b` of a map of degree one on a loop which is `1` on
`a` reach every residue for which they are defined. -/
theorem exists_label (hS : Surface.IsOfType S g 0 0) (hd : 0 < g) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (u : Fin g → C(S, Circle)) (W : Fin g → Set S)
    (ht : Fin g → S → ℝ) (hW : ∀ i, IsOpen (W i)) (haW : ∀ i, range (a i) ⊆ W i)
    (hcont : ∀ i, ContinuousOn (ht i) (W i))
    (hzero : ∀ i, ∀ x ∈ W i, ht i x = 0 ↔ x ∈ range (a i))
    (hsign : ∀ i, ∀ x ∈ range (a i), ∀ N ∈ 𝓝 x,
      (∃ y ∈ N, 0 < ht i y) ∧ ∃ y ∈ N, ht i y < 0)
    (hroot : ∀ i x, u i x = -1 ↔ x ∈ range (a i))
    (him : ∀ i, ∀ x ∈ W i, |ht i x| < 1 / 2 → ht i x ≠ 0 → ht i x * (u i x : ℂ).im < 0)
    (hnull : ∀ i k, Circle.degree ((u i).comp ⟨a k, ha.continuous k⟩) = 0)
    (γ : Fin g → C(Circle, S))
    (hdual : ∀ i k, Circle.degree ((u i).comp (γ k)) = if i = k then 1 else 0)
    (v : Fin g → C(S, Circle))
    (hv : ∀ i k, Circle.degree ((v i).comp ⟨a k, ha.continuous k⟩) = if i = k then 1 else 0) :
    let N := degreeMatrix u fun j => ⟨b j, hb.continuous j⟩
    ∃ lab : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) →
        (Fin g → ℤ) ⧸ Submodule.span ℤ (range N),
      (∀ x y, Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) ↔
        lab x = lab y) ∧
      (N.det ≠ 0 → ∀ η, Odd {x | lab x = η}.ncard) ∧
      (N.det ≠ 0 → ∀ (n : ℕ) (w : C(S, Circle)), (∀ i z, w (a i z) = 1) →
        (∀ j, (Circle.degree (w.comp ⟨b j, hb.continuous j⟩) : ZMod n) = 0) →
        ∀ l : C(Circle, S), Circle.degree (w.comp l) = 1 →
        ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))) (r : ZMod n),
          ∃ y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)), ∀ θ θ' : Fin g → ℝ,
            SymmetricProductSpace.mk (fun j => b j (Circle.exp (θ j))) = x.1 →
            SymmetricProductSpace.mk (fun j => b j (Circle.exp (θ' j))) = y.1 →
            ∀ k : ℤ, ∑ j, Circle.displacement w
              (curvePath (b j) (hb.continuous j) (θ j) (θ' j)) = k → (k : ZMod n) = r) := by
  classical
  intro N
  have := hS.pathConnectedSpace
  have hd' : 2 ≤ g ∨ (g = 1 ∧ g ≤ 1) := by omega
  -- angles along the circles
  choose A hA using fun m i => Circle.exists_lift ((u m).comp ⟨a i, ha.continuous i⟩)
  choose B hB using fun m j => Circle.exists_lift ((u m).comp ⟨b j, hb.continuous j⟩)
  set GA : Fin g → Fin g → ℝ → ℝ := fun m i θ => (A m i θ - π) / (2 * π) with hGA
  set G : Fin g → Fin g → ℝ → ℝ := fun m j θ => (B m j θ - π) / (2 * π) with hG
  have hGc : ∀ m j, Continuous (G m j) := fun m j =>
    ((B m j).continuous.sub continuous_const).div_const _
  have hGAc : ∀ m i, Continuous (GA m i) := fun m i =>
    ((A m i).continuous.sub continuous_const).div_const _
  have hint : ∀ {H : ℝ} {z : Circle}, Circle.exp H = z →
      (z = -1 ↔ ∃ n : ℤ, (H - π) / (2 * π) = n) := fun {H z} h => by
    rw [← h, Circle.exp_eq_neg_one_iff]
    refine exists_congr fun n => ?_
    rw [div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hGroot : ∀ m j θ, b j (Circle.exp θ) ∈ range (a m) ↔ ∃ n : ℤ, G m j θ = n := fun m j θ => by
    rw [← hroot]
    exact hint (hB m j θ)
  -- along the circles of `a` the integer parts are constant
  have hAfloor : ∀ m i θ θ', ⌊GA m i θ⌋ = ⌊GA m i θ'⌋ := by
    intro m i
    have key : ∀ θ θ', θ ≤ θ' → ⌊GA m i θ⌋ = ⌊GA m i θ'⌋ := by
      intro θ θ' hle
      rcases eq_or_ne i m with rfl | hne
      · have hval : ∀ φ, GA i i φ ∈ range ((↑) : ℤ → ℝ) := fun φ => by
          obtain ⟨n, hn⟩ := (hint (hA i i φ)).1 ((hroot i _).2 (mem_range_self _))
          exact ⟨n, hn.symm⟩
        have h := (Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.2
          inferInstance) _ (range_subset_iff.2 hval) (isPreconnected_range (hGAc i i))
        exact congrArg _ (h (mem_range_self θ) (mem_range_self θ'))
      · refine BDC.floor_eq_of_forall_ne (hGAc m i) hle fun φ _ n hn => ?_
        exact disjoint_left.1 (ha.disjoint hne) (mem_range_self _)
          ((hroot m _).1 ((hint (hA m i φ)).2 ⟨n, hn⟩))
    intro θ θ'
    rcases le_total θ θ' with h | h
    exacts [key _ _ h, (key _ _ h).symm]
  -- the label of angles on the circles of `b`
  set K := Submodule.span ℤ (range N)
  set F : (Fin g → ℝ) → (Fin g → ℤ) ⧸ K := fun θ =>
    Submodule.Quotient.mk fun m => ∑ j, ⌊G m j (θ j)⌋ with hFdef
  have hFper : ∀ θ θ', (∀ j, Circle.exp (θ j) = Circle.exp (θ' j)) → F θ = F θ' := by
    intro θ θ' h
    choose n hn using fun j => Circle.exp_eq_exp.1 (h j)
    rw [hFdef, Submodule.Quotient.eq]
    have e : ((fun m => ∑ j, ⌊G m j (θ j)⌋) - fun m => ∑ j, ⌊G m j (θ' j)⌋) =
        ∑ j, n j • N j := by
      funext m
      simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : G m j (θ j) = G m j (θ' j) + ((n j * N j m : ℤ) : ℝ) := by
        simp only [hG, N, degreeMatrix, Matrix.of_apply, hn j,
          Circle.lift_add_int_mul (B m j).continuous (hB m j)]
        push_cast
        field_simp
        ring
      rw [this, Int.floor_add_intCast, smul_eq_mul]
      ring
    rw [e]
    exact sum_mem fun j _ => K.smul_mem _ (Submodule.subset_span (mem_range_self j))
  have hlift : ∀ {c : Fin g → Circle → S}, ∀ z ∈ torus (range ∘ c),
      ∃ ϑ : Fin g → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (ϑ k))) = z := by
    rintro c z ⟨p, hp, rfl⟩
    choose w hw using hp
    choose ϑ hϑ using fun k => Circle.exp_surjective (w k)
    exact ⟨ϑ, congrArg _ (funext fun k => by rw [hϑ, hw])⟩
  choose tb htb using fun x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) => hlift _ x.2.2
  choose ta hta using fun x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) => hlift _ x.2.1
  have hlabeq : ∀ {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {θ : Fin g → ℝ},
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (θ k))) = x.1 → F θ = F (tb x) :=
    fun {x θ} h => hFper _ _ (congrFun
      ((isClosedEmbedding_mk_curves hb).injective (h.trans (htb x).symm)))
  -- the degrees along a cycle of arcs are the difference of the labels
  obtain ⟨o⟩ := ‹Nonempty S›
  set L := BDC.degreeHom o u
  set bb : Fin g → C(Circle, S) := fun j => ⟨b j, hb.continuous j⟩
  have hL : ∀ {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {s t s' t' : Fin g → ℝ},
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x.1 →
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y.1 →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y.1 →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x.1 →
      ∃ z, (∀ w : C(S, Circle), (loopPairing o (cls w) z : ℝ) =
        ∑ k, Circle.displacement w (curvePath (a k) (ha.continuous k) (s k) (t k)) +
          ∑ k, Circle.displacement w (curvePath (b k) (hb.continuous k) (s' k) (t' k))) ∧
        Submodule.Quotient.mk (p := K) (L z) = F (tb x) - F (tb y) := by
    intro x y s t s' t' hs ht hs' ht'
    obtain ⟨z, hz⟩ := exists_loop_sum o ha.continuous hb.continuous hs ht hs' ht'
    refine ⟨z, hz, ?_⟩
    rw [← hlabeq ht', ← hlabeq hs', hFdef, ← Submodule.Quotient.mk_sub]
    refine congrArg _ (funext fun m => ?_)
    have h := (hz (u m)).trans (sum_displacement_eq_floor (u m) ha.continuous hb.continuous
      (fun i => (A m i).continuous) (hA m) (fun j => (B m j).continuous) (hB m) hs ht hs' ht')
    rw [Finset.sum_eq_zero fun k _ => sub_eq_zero.2 (hAfloor m k (t k) (s k)), zero_add,
      Finset.sum_sub_distrib] at h
    exact_mod_cast h
  have hl : ∀ (w : C(S, Circle)) (c : C(Circle, S)),
      loopPairing o (cls w) (BDC.loopCls o c) = Circle.degree (w.comp c) := fun w c =>
    congrFun (BDC.degreeHom_loopCls o (fun _ : Unit => w) c) ()
  -- what the maps detect is a combination of the circles
  have hcomb : ∀ z, L z ∈ K → ∃ ν μ : Fin g → ℤ, ∀ w : C(S, Circle), loopPairing o (cls w) z =
      ∑ k, ν k * Circle.degree (w.comp ⟨a k, ha.continuous k⟩) +
        ∑ j, μ j * Circle.degree (w.comp (bb j)) := by
    intro z hLz
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hLz
    set zb := ∑ j, μ j • BDC.loopCls o (bb j)
    have hker : z - zb ∈ L.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, ← hμ, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_zsmul, BDC.degreeHom_loopCls]
        rfl
    obtain ⟨E⟩ := hS.nonempty_addEquiv_abelianization_of_closed o
    rw [BDC.ker_eq_closure_range E L (BDC.degreeHom o v) (BDC.surjective_degreeHom o u γ hdual)
      (fun i => BDC.loopCls o ⟨a i, ha.continuous i⟩)
      (fun l => by funext i; rw [BDC.degreeHom_loopCls]; exact hnull i l)
      (fun l => by funext i; simp [BDC.degreeHom_loopCls, hv, Pi.single_apply]),
      ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hker
    obtain ⟨ν, hν⟩ := hker
    refine ⟨ν, μ, fun w => ?_⟩
    rw [← sub_add_cancel z zb, ← hν]
    simp [zb, map_sum, map_zsmul, hl]
  suffices hodd : N.det ≠ 0 → ∀ η, Odd {x | F (tb x) = η}.ncard by
    refine ⟨fun x => F (tb x), fun x y => ⟨fun ⟨φ⟩ => ?_, fun h => ?_⟩, hodd,
      fun hdet n w hw hdeg l hl₁ x r => ?_⟩
    · obtain ⟨s, t, s', t', hs, ht, hs', ht', h0⟩ := exists_arcs_of_class ha hb φ
      obtain ⟨z, hz, hLz⟩ := hL hs ht hs' ht'
      have : L z = 0 := funext fun m => by exact_mod_cast (hz (u m)).trans (h0 (u m))
      rw [this, Submodule.Quotient.mk_zero] at hLz
      exact sub_eq_zero.1 hLz.symm
    · -- equal labels: a combination of the circles is taken off the arcs
      obtain ⟨z, hz, hLz⟩ := hL (hta x) (hta y) (htb y) (htb x)
      rw [sub_eq_zero.2 h, Submodule.Quotient.mk_eq_zero] at hLz
      obtain ⟨ν, μ, hνμ⟩ := hcomb z hLz
      refine exists_whitneyClass_of_angles hS hd' ha hb (s := ta x)
        (t := fun k => ta y k + (-ν k : ℤ) * (2 * π)) (s' := tb y)
        (t' := fun k => tb x k + (-μ k : ℤ) * (2 * π)) (hta x) ?_ (htb y) ?_ fun w => ?_
      · exact Eq.trans (congrArg _ (funext fun k => congrArg _
          (Circle.exp_eq_exp.2 ⟨-ν k, rfl⟩))) (hta y)
      · exact Eq.trans (congrArg _ (funext fun k => congrArg _
          (Circle.exp_eq_exp.2 ⟨-μ k, rfl⟩))) (htb x)
      · have eA : ∀ k, Circle.displacement w (curvePath (a k) (ha.continuous k) (ta x k)
            (ta y k + (-ν k : ℤ) * (2 * π))) =
            Circle.displacement w (curvePath (a k) (ha.continuous k) (ta x k) (ta y k)) +
              (-ν k : ℤ) * Circle.degree (w.comp ⟨a k, ha.continuous k⟩) := fun k =>
          Joined.displacement_curvePath_add w ⟨a k, ha.continuous k⟩ _ _ _
        have eB : ∀ k, Circle.displacement w (curvePath (b k) (hb.continuous k) (tb y k)
            (tb x k + (-μ k : ℤ) * (2 * π))) =
            Circle.displacement w (curvePath (b k) (hb.continuous k) (tb y k) (tb x k)) +
              (-μ k : ℤ) * Circle.degree (w.comp (bb k)) := fun k =>
          Joined.displacement_curvePath_add w (bb k) _ _ _
        simp only [eA, eB, Finset.sum_add_distrib]
        have e := hνμ w
        have hz' := hz w
        rw [e] at hz'
        push_cast at hz'
        simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
        linarith
    · -- the turns reach each residue
      obtain ⟨r₀, rfl⟩ := ZMod.intCast_surjective r
      set z₀ := r₀ • BDC.loopCls o l
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero
        (hodd hdet (F (tb x) + Submodule.Quotient.mk (L z₀))).pos.ne'
      refine ⟨y, fun θ θ' hθ hθ' k hk => ?_⟩
      obtain ⟨z, hz, hLz⟩ := hL (hta x) (hta y) hθ' hθ
      rw [show F (tb y) = _ from hy, sub_add_cancel_left, eq_neg_iff_add_eq_zero,
        ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero, ← map_add] at hLz
      obtain ⟨ν, μ, hνμ⟩ := hcomb _ hLz
      choose H hH using fun j => Circle.exists_lift (w.comp (bb j))
      have hA₀ : ∀ i s t, Circle.displacement w (curvePath (a i) (ha.continuous i) s t) = 0 :=
        fun i s t => by
          rw [displacement_curvePath_eq w _ (H := fun _ => 0) continuous_const
            fun θ => by rw [Circle.exp_zero, hw]]
          simp
      have hB₀ : ∀ j s t, Circle.displacement w (curvePath (b j) (hb.continuous j) s t) =
          -Circle.displacement w (curvePath (b j) (hb.continuous j) t s) := fun j s t => by
        rw [displacement_curvePath_eq w (c := b j) _ (H j).continuous (hH j),
          displacement_curvePath_eq w (c := b j) _ (H j).continuous (hH j)]
        ring
      have hdegA : ∀ i, Circle.degree (w.comp ⟨a i, ha.continuous i⟩) = 0 := fun i => by
        rw [show w.comp ⟨a i, ha.continuous i⟩ = ContinuousMap.const Circle 1 from
          ContinuousMap.ext (hw i), Circle.degree_const]
      have hzk : loopPairing o (cls w) z = -k := by
        have h' := hz w
        simp only [hA₀, hB₀ _ (θ' _), Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib,
          hk] at h'
        exact_mod_cast h'
      have h' := congrArg (Int.cast (R := ZMod n)) (hνμ w)
      simp only [map_add, z₀, map_zsmul, hl, hl₁, hdegA, hzk] at h'
      simp only [smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, zero_add, Int.cast_add,
        Int.cast_neg, Int.cast_sum, Int.cast_mul, hdeg, bb] at h'
      exact (neg_add_eq_zero.1 h').symm ▸ rfl
  intro hdet η
  -- the crossings
  let P := {q : Fin g × Circle // b q.1 q.2 ∈ ⋃ i, range (a i)}
  have : Finite P := by
    refine Finite.to_subtype ?_
    refine (finite_iUnion fun ij : Fin g × Fin g => (finite_crossings ha hb hab ij.1 ij.2).image
      fun z => (ij.2, z.2)).subset fun q hq => ?_
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨(i, q.1), (z, q.2), hz, rfl⟩
  have : Fintype P := Fintype.ofFinite P
  choose r hr using fun p : P => mem_iUnion.1 p.2
  have hrq : ∀ (p : P) i, b p.1.1 p.1.2 ∈ range (a i) ↔ r p = i := fun p i => by
    refine ⟨fun h => ?_, fun h => h ▸ hr p⟩
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) (hr p) h
  -- parameters off the crossings
  have hbase : ∀ j, ∃ τ : ℝ, b j (Circle.exp τ) ∉ ⋃ i, range (a i) := fun j => by
    by_contra hall
    push Not at hall
    have : Finite Circle := Finite.of_injective (fun z : Circle => (⟨(j, z), by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact hall θ⟩ : P)) fun z z' h => congrArg (fun p : P => p.1.2) h
    have : Infinite Circle := Infinite.of_injective (fun n : ℕ => Circle.exp (1 / (n + 1))) <| by
      intro n n' he
      have hI : ∀ n : ℕ, (1 : ℝ) / (n + 1) ∈ Ioc (-π) π := fun n => by
        have h0 : (0 : ℝ) < 1 / (n + 1) := by positivity
        have h1 : (1 : ℝ) / (n + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have h2 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) he
      simp only [Circle.arg_exp (hI n).1 (hI n).2, Circle.arg_exp (hI n').1 (hI n').2] at h2
      exact_mod_cast add_right_cancel (inv_injective (by simpa using h2) : ((n : ℝ) + 1) = n' + 1)
    exact not_finite Circle
  choose τ hτ using hbase
  have hTex : ∀ p : P, ∃ θ ∈ Ioo (τ p.1.1) (τ p.1.1 + 2 * π), Circle.exp θ = p.1.2 := fun p => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1.2
    have hmem := toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 2 * π) (τ p.1.1) θ
    have hexp : Circle.exp (toIcoMod (by positivity : (0 : ℝ) < 2 * π) (τ p.1.1) θ) = p.1.2 := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, hθ]
    refine ⟨_, ⟨lt_of_le_of_ne hmem.1 fun h => hτ p.1.1 ?_, hmem.2⟩, hexp⟩
    rw [h, hexp]
    exact p.2
  choose T hT hTz using hTex
  have hTinj : ∀ p q : P, p.1.1 = q.1.1 → T p = T q → p = q := fun p q h h' =>
    Subtype.ext (Prod.ext h (by rw [← hTz, h', hTz]))
  have hbT : ∀ p : P, b p.1.1 (Circle.exp (T p)) ∈ range (a (r p)) := fun p => hTz p ▸ hr p
  choose σ hσ using fun p : P => exists_crossing_sign ha hb hab ha.disjoint (hbT p) (hW (r p))
    (haW (r p)) (hcont (r p)) (hzero (r p)) (hsign (r p)) (u (r p)) (him (r p))
  -- the jumps of the integer parts
  have hjump : ∀ m j θ, θ ∈ Icc (τ j) (τ j + 2 * π) → ⌊G m j θ⌋ - ⌊G m j (τ j)⌋ =
      ∑ p ∈ Finset.univ.filter (fun p : P => p.1.1 = j),
        ((if T p < θ then if r p = m then (σ p : ℤ) else 0 else 0) +
          if T p = θ then if r p = m then upper (σ p) else 0 else 0) := by
    intro m j θ hθ
    let ι := {p : P // p.1.1 = j ∧ r p = m}
    have hside : ∀ i : ι, (∀ᶠ v in 𝓝[<] T i.1, ⌊G m j v⌋ = ⌊G m j (T i.1)⌋ - upper (σ i.1)) ∧
        (∀ᶠ v in 𝓝[>] T i.1, ⌊G m j v⌋ = ⌊G m j (T i.1)⌋ - upper (σ i.1) + σ i.1) := by
      rintro ⟨p, rfl, rfl⟩
      obtain ⟨n, hn⟩ := (hGroot _ _ _).1 (hbT p)
      refine eventually_floor_eq (hGc _ _) hn (σ p) ((hσ p).mono fun v hv => ?_)
      have him' : (u (r p) (b p.1.1 (Circle.exp v)) : ℂ).im =
          -Real.sin (2 * π * (G (r p) p.1.1 v - n)) := by
        have hBv : Circle.exp (B (r p) p.1.1 v) = u (r p) (b p.1.1 (Circle.exp v)) :=
          hB (r p) p.1.1 v
        rw [← hBv, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          show 2 * π * (G (r p) p.1.1 v - n) = B (r p) p.1.1 v - π - n * (2 * π) by
            simp only [hG]; field_simp, Real.sin_sub_int_mul_two_pi, Real.sin_sub_pi, neg_neg]
      rw [him'] at hv
      linarith
    have key := floor_sub_eq_sum (hGc m j) (T := fun i : ι => T i.1)
      (fun i i' h => Subtype.ext (hTinj _ _ (i.2.1.trans i'.2.1.symm) h)) (fun i => σ i.1)
      (a := τ j) (b := τ j + 2 * π) (fun t ht n hn => ?_)
      (fun ⟨p, hp, _⟩ => hp ▸ (hT p).1)
      (fun i => (hside i).1) (fun i => (hside i).2) hθ
    · rw [key]
      refine (Finset.sum_subtype (Finset.univ.filter fun p : P => p.1.1 = j ∧ r p = m) (by simp)
        (fun p => (if T p < θ then (σ p : ℤ) else 0) + if T p = θ then upper (σ p) else 0)).symm
        |>.trans ?_
      rw [← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    · have hmem := (hGroot m j t).2 ⟨n, hn⟩
      have hlt : t < τ j + 2 * π := lt_of_le_of_ne ht.2 fun e => hτ j (by
        rw [e, Circle.periodic_exp] at hmem
        exact mem_iUnion.2 ⟨m, hmem⟩)
      let p : P := ⟨(j, Circle.exp t), mem_iUnion.2 ⟨m, hmem⟩⟩
      refine ⟨⟨p, rfl, (hrq p m).1 hmem⟩, ?_⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hTz p : Circle.exp (T p) = Circle.exp t)
      have h1 : (k : ℝ) < 1 := by nlinarith [ht.1, (hT p).2, Real.pi_pos]
      have h2 : (-1 : ℝ) < k := by nlinarith [hlt, (hT p).1, Real.pi_pos]
      obtain rfl : k = 0 := by
        have : k < 1 := by exact_mod_cast h1
        have : -1 < k := by exact_mod_cast h2
        omega
      simpa [eq_comm] using hk
  set h : Fin g → (Fin g → ℤ) ⧸ K := fun i => Submodule.Quotient.mk (Pi.single i 1)
  have hsingle : ∀ (e : P → ℤ) (s : Finset P),
      Submodule.Quotient.mk (p := K) (fun m => ∑ p ∈ s, if r p = m then e p else 0) =
        ∑ p ∈ s, e p • h (r p) := fun e s => by
    rw [show (fun m => ∑ p ∈ s, if r p = m then e p else 0) =
      ∑ p ∈ s, e p • (Pi.single (r p) (1 : ℤ) : Fin g → ℤ) by
        funext m; simp [Finset.sum_apply, Pi.single_apply, eq_comm],
      ← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_zsmul K.mkQ _ _
  have hN : ∀ j m, N j m = ∑ p ∈ Finset.univ.filter (fun p : P => p.1.1 = j),
      if r p = m then (σ p : ℤ) else 0 := fun j m => by
    have h' := hjump m j (τ j + 2 * π) ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [show G m j (τ j + 2 * π) = G m j (τ j) + ((N j m : ℤ) : ℝ) by
      simp only [hG, N, degreeMatrix, Matrix.of_apply,
        Circle.lift_add_two_pi (B m j).continuous (hB m j)]
      field_simp
      ring, Int.floor_add_intCast, add_sub_cancel_left] at h'
    rw [h']
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain rfl := (Finset.mem_filter.1 hp).2
    rw [if_pos (hT p).2, if_neg (hT p).2.ne, add_zero]
  let lam : P → (Fin g → ℤ) ⧸ K := fun p => Submodule.Quotient.mk fun m => ⌊G m p.1.1 (T p)⌋
  let β : Fin g → (Fin g → ℤ) ⧸ K := fun j => Submodule.Quotient.mk fun m => ⌊G m j (τ j)⌋
  have hfin : Finite ((Fin g → ℤ) ⧸ K) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [Matrix.natCard_quotient_span_range, Int.natAbs_ne_zero]
    exact hdet
  have key := odd_ncard_generators r (fun p : P => p.1.1) σ T hTinj h ?_ (fun j => ?_) h β lam
    (fun p => ?_) ?_ η
  rotate_left
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K x
    rw [show x = ∑ i, x i • (Pi.single i (1 : ℤ) : Fin g → ℤ) from pi_eq_sum_univ' x,
      ← Submodule.mkQ_apply, map_sum]
    exact sum_mem fun i _ => by
      rw [map_zsmul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (mem_range_self i)) _
  · rw [← hsingle, Submodule.Quotient.mk_eq_zero, show (fun m => ∑ p ∈ Finset.univ.filter
      (fun p : P => p.1.1 = j), if r p = m then (σ p : ℤ) else 0) = N j from
        funext fun m => (hN j m).symm]
    exact Submodule.subset_span (mem_range_self j)
  · have e : (fun m => ⌊G m p.1.1 (T p)⌋) = (fun m => ⌊G m p.1.1 (τ p.1.1)⌋) +
        ((fun m => ∑ q ∈ (Finset.univ.filter (fun q : P => q.1.1 = p.1.1)).filter
            (fun q => T q < T p), if r q = m then (σ q : ℤ) else 0) +
          fun m => ∑ q ∈ ({p} : Finset P), if r q = m then upper (σ q) else 0) := by
      funext m
      have h' := hjump m p.1.1 (T p) ⟨(hT p).1.le, (hT p).2.le⟩
      rw [Finset.sum_add_distrib, ← Finset.sum_filter (p := fun q => T q < T p),
        ← Finset.sum_filter (p := fun q => T q = T p),
        show (Finset.univ.filter (fun q : P => q.1.1 = p.1.1)).filter (fun q => T q = T p) = {p}
          from Finset.ext fun q => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hTinj _ _ h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩] at h'
      simp only [Pi.add_apply]
      linarith
    show Submodule.Quotient.mk _ = _
    rw [e, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, hsingle, hsingle,
      Finset.sum_singleton]
    simp only [β, upper]
    split_ifs with h1 <;> simp [h] <;> abel
  · rw [Matrix.natCard_quotient_span_range]
    congr 2
    ext j i
    rw [Matrix.of_apply, hN, ← Finset.filter_filter, Finset.sum_filter]
  -- choices of crossings are generators
  convert key using 1
  have hgen : ∀ (x : Fin g → P) (hx : (∀ i, r (x i) = i) ∧ Bijective fun i => (x i).1.1),
      SymmetricProductSpace.mk
        (fun j => b j (Circle.exp (T (x ((Equiv.ofBijective _ hx.2).symm j))))) =
        SymmetricProductSpace.mk fun i => b (x i).1.1 (x i).1.2 := fun x hx => by
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.ofBijective _ hx.2, funext fun i => ?_⟩
    simp [hTz]
  have hlabx : ∀ (x : Fin g → P) (hx : (∀ i, r (x i) = i) ∧ Bijective fun i => (x i).1.1)
      (X : ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
      X.1 = SymmetricProductSpace.mk (fun i => b (x i).1.1 (x i).1.2) →
        F (tb X) = ∑ i, lam (x i) := fun x hx X hX => by
    rw [← hlabeq ((hgen x hx).trans hX.symm), hFdef]
    set e := Equiv.ofBijective _ hx.2
    have he : ∀ i, e i = (x i).1.1 := fun i => rfl
    show Submodule.Quotient.mk (p := K) (fun m => ∑ j, ⌊G m j (T (x (e.symm j)))⌋) = _
    rw [show (fun m => ∑ j, ⌊G m j (T (x (e.symm j)))⌋) =
      ∑ j, fun m => ⌊G m j (T (x (e.symm j)))⌋ from funext fun m => by simp [Finset.sum_apply],
      ← Submodule.mkQ_apply, map_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.symm_apply_apply, he i, Submodule.mkQ_apply]
  refine (Set.ncard_congr (fun (x : Fin g → P) (hx : (∀ i, r (x i) = i) ∧
    (Bijective fun i => (x i).1.1) ∧
    ∑ i, lam (x i) = η) => (⟨SymmetricProductSpace.mk fun i => b (x i).1.1 (x i).1.2,
      ⟨fun i => b (x i).1.1 (x i).1.2, fun i => (hrq (x i) i).2 (hx.1 i), rfl⟩,
      ⟨_, fun j => mem_range_self _, hgen x ⟨hx.1, hx.2.1⟩⟩⟩ :
        ↥(torus (range ∘ a) ∩ torus (range ∘ b)))) ?_ ?_ ?_).symm
  · intro x hx
    exact (hlabx x ⟨hx.1, hx.2.1⟩ _ rfl).trans hx.2.2
  · intro x x' hx hx' heq
    have h1 := congrFun (MaslovUnique.eq_of_forall_mem
      (fun p p' h => ((SymmetricProductSpace.mk_eq_mk_iff p p').1 h).imp fun _ h => h)
      (c := fun k => range (a k)) ha.disjoint (fun i => (hrq (x i) i).2 (hx.1 i))
      (fun i => (hrq (x' i) i).2 (hx'.1 i)) (congrArg Subtype.val heq))
    refine funext fun i => Subtype.ext ?_
    have h2 : b (x' i).1.1 (x' i).1.2 = b (x i).1.1 (x i).1.2 := h1 i
    have hc : (x' i).1.1 = (x i).1.1 := by
      by_contra hne
      exact disjoint_left.1 (hb.disjoint hne) (mem_range_self _) ⟨_, h2.symm⟩
    exact (Prod.ext hc (hb.injective _ (hc ▸ h2))).symm
  · intro X hX
    obtain ⟨⟨p, hp, hpX⟩, ⟨p', hp', hp'X⟩⟩ := X.2
    obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hp'X.trans hpX.symm)
    choose w hw using hp'
    have hw' : ∀ i, b (e i) (w (e i)) = p i := fun i => (hw (e i)).trans (congrFun he i).symm
    let x : Fin g → P := fun i => ⟨(e i, w (e i)), mem_iUnion.2 ⟨i, (hw' i).symm ▸ hp i⟩⟩
    have hx : (∀ i, r (x i) = i) ∧ Bijective fun i => (x i).1.1 :=
      ⟨fun i => (hrq (x i) i).1 (show b (e i) (w (e i)) ∈ range (a i) by rw [hw']; exact hp i),
        e.bijective⟩
    have hXx : X.1 = SymmetricProductSpace.mk (fun i => b (x i).1.1 (x i).1.2) :=
      hpX.symm.trans (congrArg _ (funext fun i => (hw' i).symm))
    exact ⟨x, ⟨hx.1, hx.2, (hlabx x hx X hXx).symm.trans hX⟩, Subtype.ext hXx.symm⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.CrossingRing

end
