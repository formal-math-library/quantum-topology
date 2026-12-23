/-
The Seifert form of a surface and its transpose on two closed curves of the surface.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Vassiliev.Curve

/-!
# The Seifert form minus its transpose on two curves

Let `F` be a compact smooth surface in `ℝ³` with boundary curve `C` and a smooth field `ν` of unit
normal vectors, and let `a`, `b` be smooth closed curves of `F`.  The linking number of `a` with
the push-off of `b` along `ν` and the linking number of `b` with the push-off of `a` are the two
values `S(a, b)` and `S(b, a)` of the Seifert form.  Moving both curves at once shows that
`S(b, a)` is the linking number of `a` with the push-off of `b` to the other side of the surface,
so that `S(a, b) - S(b, a)` measures the change of the Gauss linking integral when `b` is pushed
through the surface, from one side of `a` to the other.

* `Knot.eventually_curveLinkingNumber_pushOff_comm`: if `a` and `b` do not meet, then
  `S(a, b) = S(b, a)`;
* `Knot.eventually_curveLinkingNumber_pushOff_sub_eq`: if `a` and `b` meet in exactly one point,
  and there with linearly independent velocities, then `S(a, b) - S(b, a)` is `1` or `-1`, the
  sign opposite to that of the triple product of the two velocities and `ν`;
* `Knot.eventually_curveLinkingNumber_pushOff_sub`: the same without the value of the sign.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Both sides of a surface.**  Let `F` be a compact smooth surface in `ℝ³` with boundary curve
`C`, and `ν` a field of unit vectors, continuous on `F`, orthogonal to the curves of `F`.  There
is `ε₀ > 0` such that the push-offs of `F` by amounts `u ε` against `ν` and `(1 - u) ε` along `ν`
do not meet for `0 < ε < ε₀` and `u ∈ [0, 1]`, and such that no point of `F` moved by a non-zero
amount `c` with `|c| < ε₀` along `ν` lies in `F`. -/
theorem exists_pos_forall_ne_add_smul (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContinuousOn ν F) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    ∃ ε₀ > 0, (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ F, ∀ q ∈ F,
        p - (u * ε) • ν p ≠ q + ((1 - u) * ε) • ν q) ∧
      ∀ c : ℝ, c ≠ 0 → |c| < ε₀ → ∀ p ∈ F, ∀ q ∈ F, p ≠ q + c • ν q := by
  obtain ⟨ε₀, hε₀, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul hF hint hedge hν hunit ho
  refine ⟨ε₀, hε₀, hcol, fun c hc hcε p hp q hq => ?_⟩
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h := hcol (-c) (neg_pos.2 hneg) (by rwa [abs_of_neg hneg] at hcε) 1
      ⟨zero_le_one, le_refl 1⟩ q hq p hp
    intro hpq
    apply h
    rw [hpq]
    simp
  · have h := hcol c hpos (by rwa [abs_of_pos hpos] at hcε) 0
      ⟨le_refl 0, zero_le_one⟩ p hp q hq
    simpa using h

/-- The linking integral of a closed curve `b` of a surface with the push-off of a closed curve
`a` of the surface along `ν` is the linking integral of `a` with the push-off of `b` against
`ν`, as soon as the push-offs of the surface to its two sides do not meet and the push-off
against `ν` leaves the surface. -/
theorem linkingIntegral_pushOff_eq_pushOff_neg (hν : ContDiff ℝ ∞ ν) {ε : ℝ}
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ F, ∀ q ∈ F,
      p - (u * ε) • ν p ≠ q + ((1 - u) * ε) • ν q)
    (hoff : ∀ p ∈ F, ∀ q ∈ F, p ≠ q + (-ε) • ν q)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    linkingIntegral b (IsSeifertMatrix.pushOff ν ε a) =
      linkingIntegral a (IsSeifertMatrix.pushOff ν (-ε) b) := by
  have h1 : linkingIntegral b (IsSeifertMatrix.pushOff ν ε a) =
      linkingIntegral (fun t => b t - ε • ν (b t)) a :=
    linkingIntegral_add_smul_eq_sub_smul hν hne hb ha hpb hpa hbF haF
  have hb' : (fun t => b t - ε • ν (b t)) = IsSeifertMatrix.pushOff ν (-ε) b := by
    funext t
    simp [IsSeifertMatrix.pushOff, sub_eq_add_neg]
  have hsm : ContDiff ℝ 1 (fun t => b t - ε • ν (b t)) :=
    (hb.sub ((hν.comp hb).const_smul ε)).of_le ENat.LEInfty.out
  rw [h1, linkingIntegral_symm hsm (ha.of_le ENat.LEInfty.out) (fun s t h => ?_), hb']
  refine hoff (a t) (haF t) (b s) (hbF s) ?_
  rw [← h, neg_smul, sub_eq_add_neg]

/-- The family of the push-offs of a smooth curve along a smooth vector field, by all amounts, is
twice continuously differentiable in the amount and the parameter of the curve. -/
theorem contDiff_pushOff_family (hν : ContDiff ℝ ∞ ν) {b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => IsSeifertMatrix.pushOff ν p.1 b p.2 :=
  ((hb.comp contDiff_snd).add
    (contDiff_fst.smul (hν.comp (hb.comp contDiff_snd)))).of_le ENat.LEInfty.out

/-- **The Seifert form is symmetric on disjoint curves.**  Let `F` be a compact smooth surface in
`ℝ³` with boundary curve `C` and a smooth field `ν` of unit normal vectors, and let `a`, `b` be
smooth closed curves of `F` that do not meet.  Then, for every small enough `ε > 0`, the linking
number of `a` with the push-off of `b` by `ε` along `ν` is the linking number of `b` with the
push-off of `a`: the push-offs of `b` to the two sides of the surface are joined by push-offs
that do not meet `a`. -/
theorem eventually_curveLinkingNumber_pushOff_comm (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) (hab : ∀ s t, a s ≠ b t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (IsSeifertMatrix.pushOff ν ε b) =
        curveLinkingNumber b (IsSeifertMatrix.pushOff ν ε a) := by
  obtain ⟨ε₀, hε₀, hcol, hoff⟩ := exists_pos_forall_ne_add_smul hF hint hedge
    hν.continuous.continuousOn hunit ho
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hswap := linkingIntegral_pushOff_eq_pushOff_neg hν (hcol ε hε.1 hε.2)
    (hoff (-ε) (neg_ne_zero.2 hε.1.ne') (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2))
    ha hb hpa hpb haF hbF
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ s => a s)
    (g₂ := fun u t => IsSeifertMatrix.pushOff ν u b t)
    ((ha.comp contDiff_snd).of_le ENat.LEInfty.out) (contDiff_pushOff_family hν hb)
    (fun _ s => hpa s) (fun u t => by simp only [IsSeifertMatrix.pushOff, hpb t])
    (u := ε) (u' := -ε) (fun v hv s t h => by
      by_cases hv0 : v = 0
      · subst hv0
        refine hab s t ?_
        simpa [IsSeifertMatrix.pushOff] using h
      · have hvε : |v| < ε₀ := by
          rw [Set.mem_uIcc] at hv
          rcases hv with hv | hv
          · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hε.1], hv.2.trans (by linarith [hε.1])⟩)
              hε.2
          · exact lt_of_le_of_lt (abs_le.2 ⟨hv.1, hv.2⟩) hε.2
        exact hoff v hv0 hvε (a s) (haF s) (b t) (hbF t) h)
  unfold curveLinkingNumber
  rw [hswap]
  exact congrArg (fun x => round (x / (4 * Real.pi))) key

/-- **The Seifert form on two curves that cross once, with the sign.**  Let `F` be a compact
smooth surface in `ℝ³` with boundary curve `C` and a smooth field `ν` of unit normal vectors, and
let `a`, `b` be smooth closed curves of `F` that meet in exactly one point `a s₀ = b t₀`, each
passing through it once in a period, with linearly independent velocities there.  Then, for every
small enough `ε > 0`, the linking number of `a` with the push-off of `b` by `ε` along `ν` minus
the linking number of `b` with the push-off of `a` is `1` if the triple product of the velocity
of `a`, the velocity of `b` and `ν` at the crossing is negative, and `-1` if it is positive: when
`b` is pushed through the surface from one side to the other it passes through `a` once, and the
Gauss linking integral jumps by `± 4π`. -/
theorem eventually_curveLinkingNumber_pushOff_sub_eq (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) {s₀ t₀ : ℝ} (h0 : a s₀ = b t₀)
    (honly : ∀ s t, a s = b t →
      (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi))
    (hli : LinearIndependent ℝ ![deriv a s₀, deriv b t₀]) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (IsSeifertMatrix.pushOff ν ε b) -
        curveLinkingNumber b (IsSeifertMatrix.pushOff ν ε a) =
          if tripleProduct (deriv a s₀) (deriv b t₀) (ν (b t₀)) < 0 then 1 else -1 := by
  obtain ⟨ε₀, hε₀, hcol, hoff⟩ := exists_pos_forall_ne_add_smul hF hint hedge
    hν.continuous.continuousOn hunit ho
  -- the normal vector at the crossing is orthogonal to the two velocities
  have hoa : inner ℝ (ν (b t₀)) (deriv a s₀) = 0 := by
    have hd : HasDerivAt (fun s => a (s₀ + s)) (deriv a s₀) 0 := by
      have h2 : HasDerivAt a (deriv a s₀) (s₀ + 0) := by
        rw [add_zero]
        exact (ha.differentiable (by simp)).differentiableAt.hasDerivAt
      exact h2.comp_const_add s₀ 0
    have h := ho (fun s => a (s₀ + s)) (deriv a s₀) (fun s _ => haF _) hd.hasDerivWithinAt
    simpa [h0] using h
  have hob : inner ℝ (ν (b t₀)) (deriv b t₀) = 0 := by
    have hd : HasDerivAt (fun s => b (t₀ + s)) (deriv b t₀) 0 := by
      have h2 : HasDerivAt b (deriv b t₀) (t₀ + 0) := by
        rw [add_zero]
        exact (hb.differentiable (by simp)).differentiableAt.hasDerivAt
      exact h2.comp_const_add t₀ 0
    have h := ho (fun s => b (t₀ + s)) (deriv b t₀) (fun s _ => hbF _) hd.hasDerivWithinAt
    simpa using h
  -- so the two velocities and the normal vector have non-zero triple product
  have hτ : tripleProduct (deriv a s₀) (deriv b t₀) (ν (b t₀)) ≠ 0 := by
    apply Vassiliev.tripleProduct_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have h2 : g 2 = 0 := by
      have h := congrArg (fun x => inner ℝ (ν (b t₀)) x) hg
      simp only [inner_add_right, inner_smul_right, hoa, hob, inner_zero_right,
        real_inner_self_eq_norm_sq, hunit _ (hbF t₀)] at h
      simpa using h
    have h01 := LinearIndependent.pair_iff.1 hli (g 0) (g 1) (by
      rw [h2, zero_smul, add_zero] at hg
      exact hg)
    intro i
    fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h2
  set τ := tripleProduct (deriv a s₀) (deriv b t₀) (ν (b t₀)) with hτdef
  have e0 : IsSeifertMatrix.pushOff ν 0 b = b := by
    funext t
    simp [IsSeifertMatrix.pushOff]
  have e1 : deriv (fun v : ℝ => IsSeifertMatrix.pushOff ν v b t₀) 0 = ν (b t₀) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (ν (b t₀))).const_add (b t₀)
    have h' : HasDerivAt (fun v : ℝ => IsSeifertMatrix.pushOff ν v b t₀) (ν (b t₀)) 0 := by
      simpa [IsSeifertMatrix.pushOff] using h
    exact h'.deriv
  have e2 : tripleProduct (deriv a s₀) (deriv b t₀) (0 - ν (b t₀)) = -τ := by
    rw [zero_sub, ← neg_one_smul ℝ (ν (b t₀)), Vassiliev.tripleProduct_smul_right]
    ring
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hswap := linkingIntegral_pushOff_eq_pushOff_neg hν (hcol ε hε.1 hε.2)
    (hoff (-ε) (neg_ne_zero.2 hε.1.ne') (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2))
    ha hb hpa hpb haF hbF
  have key := linkingIntegral_sub_eq_of_crossing (g₁ := fun _ s => a s)
    (g₂ := fun u t => IsSeifertMatrix.pushOff ν u b t) (a := -ε) (b := ε) (s₀ := s₀) (t₀ := t₀)
    (neg_lt_zero.2 hε.1) hε.1
    ((ha.comp contDiff_snd).of_le ENat.LEInfty.out) (contDiff_pushOff_family hν hb)
    (fun _ s => hpa s) (fun u t => by simp only [IsSeifertMatrix.pushOff, hpb t])
    (by simp [IsSeifertMatrix.pushOff, h0])
    (fun u hu s t h => by
      have hu0 : u = 0 := by
        by_contra hu0
        exact hoff u hu0 (lt_of_le_of_lt (abs_le.2 ⟨hu.1, hu.2⟩) hε.2) (a s) (haF s) (b t)
          (hbF t) h
      subst hu0
      refine ⟨rfl, honly s t ?_⟩
      simpa [IsSeifertMatrix.pushOff] using h)
    (by
      simp only [e0, e1, deriv_const, e2]
      exact neg_ne_zero.2 hτ)
  simp only [e0, e1, deriv_const, e2] at key
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hdiv : linkingIntegral a (IsSeifertMatrix.pushOff ν ε b) / (4 * Real.pi) =
      linkingIntegral a (IsSeifertMatrix.pushOff ν (-ε) b) / (4 * Real.pi) +
        ((if τ < 0 then 1 else -1 : ℤ) : ℝ) := by
    have h : linkingIntegral a (IsSeifertMatrix.pushOff ν ε b) =
        linkingIntegral a (IsSeifertMatrix.pushOff ν (-ε) b) +
          4 * Real.pi * Real.sign (-τ) := by
      linarith [key]
    rw [h, add_div, mul_div_cancel_left₀ _ hpi]
    congr 1
    split_ifs with hlt
    · rw [Real.sign_of_pos (neg_pos.2 hlt)]
      simp
    · have hpos : 0 < τ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hτ)
      rw [Real.sign_of_neg (neg_neg_of_pos hpos)]
      simp
  unfold curveLinkingNumber
  rw [hswap, hdiv, round_add_intCast]
  ring

/-- **The Seifert form on two curves that cross once.**  Let `F` be a compact smooth surface in
`ℝ³` with boundary curve `C` and a smooth field `ν` of unit normal vectors, and let `a`, `b` be
smooth closed curves of `F` that meet in exactly one point `a s₀ = b t₀`, each passing through it
once in a period, with linearly independent velocities there.  Then there is a sign `σ = ± 1`
such that, for every small enough `ε > 0`, the linking number of `a` with the push-off of `b` by
`ε` along `ν` exceeds the linking number of `b` with the push-off of `a` by `σ`: when `b` is
pushed through the surface from one side to the other it passes through `a` once, and the Gauss
linking integral jumps by `± 4π`. -/
theorem eventually_curveLinkingNumber_pushOff_sub (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) {s₀ t₀ : ℝ} (h0 : a s₀ = b t₀)
    (honly : ∀ s t, a s = b t →
      (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi))
    (hli : LinearIndependent ℝ ![deriv a s₀, deriv b t₀]) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (IsSeifertMatrix.pushOff ν ε b) -
        curveLinkingNumber b (IsSeifertMatrix.pushOff ν ε a) = σ :=
  ⟨_, by split_ifs <;> simp, eventually_curveLinkingNumber_pushOff_sub_eq hF hint hedge hν hunit
    ho ha hb hpa hpb haF hbF h0 honly hli⟩

end Knot
