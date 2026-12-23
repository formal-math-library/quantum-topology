/-
The signs of problems that are glued from others.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Filled
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FramedByFilled
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluedLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PieceValues
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Reindex

/-!
# The signs of glued problems

A problem that is glued from others is framed by equations near theirs, and its sign is the product
of their signs, up to the order of the equations.

## Main results

* `KnotContact.DiscProblem.Gluing.exists_hasSign`: the sign of a glued problem.

Role: lemma.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Near equations in another order, and images of the added unknowns in another order and up to
positive factors, change the sign by those of the two permutations. -/
theorem EndOperator.IsCap.exists_hasSign_of_near_perm {top : EndOperator} {r : Vec}
    (h : top.IsCap r) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ (η A' M' : ℝ),
      0 < η ∧ ∀ (Z Z' : EndProblem) (σ : ℤˣ), Z.IsComparable top r →
        (∀ j, Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) → Z.IsPiece N A M δ →
        Z.HasSign top r σ → Z'.frame = Z.frame → Z'.potential = Z.potential →
        ∀ (hm : Z'.unknowns = Z.unknowns) (hn : Z'.equations = Z.equations)
          (u : Equiv.Perm (Fin Z.unknowns)) (q : Equiv.Perm (Fin Z.equations)),
          (∀ j, ∃ c > (0 : ℝ), Z'.image j = c • Z.image (u (Fin.cast hm j))) →
          (∀ i, ∃ f f' : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z, ‖f' z - f z‖ ≤ η * ‖f z‖) ∧
            (∀ ξ, Z.form (q (Fin.cast hn i)) ξ = f.sum fun z ℓ => ℓ (ξ z)) ∧
              ∀ ξ, Z'.form i ξ = f'.sum fun z ℓ => ℓ (ξ z)) →
          Z'.IsPiece N A' M' δ ∧ Z'.IsComparable top r ∧
            Z'.HasSign top r (Equiv.Perm.sign q * Equiv.Perm.sign u * σ) := by
  obtain ⟨δ₀, hδ₀, hnear⟩ := h.exists_hasSign_of_near
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := h.exists_realisation
  refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨η, A', M', hη, hnear⟩ := hnear δ hδ N A M
  refine ⟨η, A', M', hη, fun Z Z' σ hZ hi hp hs hF hB hm hn u q hu hq => ?_⟩
  choose c hc hcu using hu
  choose f f' hff' hf hf' using hq
  obtain ⟨h1, h2, h3⟩ := hnear Z σ (fun i => f (Fin.cast hn.symm (q.symm i)))
    (fun i => f' (Fin.cast hn.symm (q.symm i))) (fun j => c (Fin.cast hm.symm (u.symm j))) hZ hi hp
    hs (fun j => hc _) (fun i ξ => by
      rw [← hf, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]) fun i => hff' _
  have hu' j : Z'.image j = c (Fin.cast hm.symm (u.symm (u (Fin.cast hm j)))) •
      Z.image (u (Fin.cast hm j)) := by
    rw [hcu, Equiv.symm_apply_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hq' i : Z'.form i = fun ξ => (f' (Fin.cast hn.symm (q.symm (q (Fin.cast hn i))))).sum
      fun z ℓ => ℓ (ξ z) := by
    funext ξ
    rw [hf', Equiv.symm_apply_apply, Fin.cast_cast, Fin.cast_eq_self]
  exact ⟨h1.reindex ((finCongr hm).trans u) ((finCongr hn).trans q) hF hB hu' hq',
    h2.reindex hF hB ((finCongr hm).trans u) ((finCongr hn).trans q) hu' hq',
    h3.reindex R h.isFramed h2 hF hB hm hn u q hu' hq'⟩

/-- Near equations are sums over points that are near sums. -/
theorem IsNearForm.exists_sum {η η' b y lam : ℝ} {f : ℂ →₀ (Vec →L[ℝ] ℝ)}
    {q : (ℂ → Vec) → ℝ} (h : IsNearForm η f y lam q) (hlam : lam ≠ 0) (hη' : 0 ≤ η')
    (hη : η ≤ η' * b) (hb : ∀ z ∈ f.support, b ≤ ‖f z‖) :
    ∃ g g' : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z, ‖g' z - g z‖ ≤ η' * ‖g z‖) ∧
      (∀ ξ : ℂ → Vec, (f.sum fun z ℓ => ℓ (ξ (y + lam * z))) = g.sum fun z ℓ => ℓ (ξ z)) ∧
        (∀ ξ, q ξ = g'.sum fun z ℓ => ℓ (ξ z)) ∧
          ∀ w ∈ g'.support, ∃ z ∈ f.support, w = y + lam * z := by
  obtain ⟨f', hsupp, hf', hq⟩ := h
  have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  let e : ℂ ↪ ℂ := ⟨fun z => y + lam * z, fun z w h => mul_left_cancel₀ hlam' (add_left_cancel h)⟩
  refine ⟨f.embDomain e, f'.embDomain e, fun w => ?_, fun ξ => ?_, fun ξ => ?_, fun w hw => ?_⟩
  · by_cases hw : w ∈ range e
    · obtain ⟨z, rfl⟩ := hw
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
      by_cases hz : z ∈ f.support
      · exact (hf' z).trans (hη.trans (mul_le_mul_of_nonneg_left (hb z hz) hη'))
      · have h1 : f' z = 0 := Finsupp.notMem_support_iff.1 fun h => hz (hsupp h)
        rw [h1, Finsupp.notMem_support_iff.1 hz, sub_zero, norm_zero, mul_zero]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hw, Finsupp.embDomain_of_notMem_range _ _ _ hw,
        sub_zero, norm_zero, mul_zero]
  · rw [Finsupp.sum_embDomain]
    rfl
  · rw [hq, Finsupp.sum_embDomain]
    rfl
  · rw [Finsupp.support_embDomain, Finset.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, hsupp hz, rfl⟩

namespace DiscProblem

variable {P : DiscProblem} {m : ℕ}

/-- Points away from the punctures of the problems are no punctures of what is glued from them. -/
private theorem Gluing.exists_forall_ne (G : Gluing P m) (hinj : Function.Injective P.puncture)
    (L : ℝ) {d : ℝ} (hd : 0 < d) : ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀, ∀ {X : Finset ℂ} {Y : Fin m → Finset ℂ}
      {t : ℝ} {q : Fin P.arity → ℝ} {lam ρ : Fin m → ℝ} {a : Fin G.arity → ℝ}
      {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {φ : Fin P.unknowns → ℂ → Vec}
      {ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec}, G.IsGlued X Y t η q lam ρ a F B φ ψ →
      (∀ z : ℂ, (∀ j, d ≤ ‖z - P.puncture j‖) → ∀ l, z ≠ a l) ∧
        ∀ i (z : ℂ), ‖z‖ ≤ L → (∀ l, d ≤ ‖z - (G.lower i).puncture l‖) →
          ∀ l, (q (G.place i) + lam i * z : ℂ) ≠ a l := by
  obtain ⟨s, hs, hs'⟩ : ∃ s > 0, ∀ j j', j ≠ j' → s ≤ |P.puncture j - P.puncture j'| := by
    obtain ⟨s, hs⟩ := Finite.exists_ge fun x : {x : Fin P.arity × Fin P.arity // x.1 ≠ x.2} =>
      (⟨|P.puncture x.1.1 - P.puncture x.1.2|, abs_pos.2 (sub_ne_zero.2 (hinj.ne x.2))⟩ :
        Ioi (0 : ℝ))
    exact ⟨s, s.2, fun j j' h => hs ⟨(j, j'), h⟩⟩
  choose B hB using fun i => Finite.exists_le fun l => |(G.lower i).puncture l|
  obtain ⟨b, hb⟩ := Finite.exists_le B
  have hden : 0 < |b| + |L| + 4 := by positivity
  refine ⟨min 1 (min d s / (2 * (|b| + |L| + 4))), by positivity, fun η hη => ?_⟩
  intro X Y t q lam ρ a F T φ ψ h
  have hη1 : η ≤ 1 := hη.2.trans (min_le_left _ _)
  have hη2 : η * (|b| + |L| + 4) < min d s := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hη.2.trans (min_le_right _ _))
    have h2 : 0 < min d s := lt_min hd hs
    linarith
  have hη3 := hη2.trans_le (min_le_left _ _)
  have hη4 := hη2.trans_le (min_le_right _ _)
  have hη0 := hη.1
  have hlam i : lam i ≤ η := by
    have h1 : 0 < η * ρ i := (h.pos i).trans_le (h.lam_le i)
    nlinarith [h.lam_le i, h.radius_le i]
  have hpos := h.pos
  have ha' i l : |(a (G.index i l) - q (G.place i)) / lam i| ≤ |b| + 1 := by
    have h1 := (h.lower i).abs_sub_le l
    have h2 := abs_sub_abs_le_abs_sub ((a (G.index i l) - q (G.place i)) / lam i)
      ((G.lower i).puncture l)
    linarith [hB i l, hb i, le_abs_self b]
  have haq l : |a l - P.puncture (G.source l)| ≤ η * (|b| + 2) := by
    have h1 := h.upper.abs_sub_le (G.source l)
    by_cases hl : G.source l ∈ range G.place
    · obtain ⟨i, hi⟩ := hl
      obtain ⟨l, rfl⟩ := (G.range_index i).superset hi.symm
      rw [← hi] at h1 ⊢
      have h2 := ha' i l
      rw [abs_div, abs_of_pos (hpos i), div_le_iff₀ (hpos i)] at h2
      have h3 := mul_le_mul_of_nonneg_left (hlam i) (show 0 ≤ |b| + 1 by positivity)
      linarith [abs_sub_le (a (G.index i l)) (q (G.place i)) (P.puncture (G.place i))]
    · rw [h.eq_puncture l hl] at h1
      nlinarith [abs_nonneg b]
  have hL := mul_nonneg hη0.le (abs_nonneg L)
  have hb' := mul_nonneg hη0.le (abs_nonneg b)
  refine ⟨fun z hz l hl => ?_, fun i z hzL hz l hl => ?_⟩
  · have h1 := hz (G.source l)
    rw [hl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [haq l]
  · have h1 : (lam i : ℂ) * z = (a l - q (G.place i) : ℝ) := by
      rw [Complex.ofReal_sub, ← hl, add_sub_cancel_left]
    by_cases hi : G.source l = G.place i
    · obtain ⟨l, rfl⟩ := (G.range_index i).superset hi
      have h2 : z = ((a (G.index i l) - q (G.place i)) / lam i : ℝ) := by
        rw [Complex.ofReal_div, ← h1, mul_div_cancel_left₀]
        exact_mod_cast (hpos i).ne'
      have h3 := hz l
      rw [h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
      linarith [(h.lower i).abs_sub_le l]
    · have h2 := hs' _ _ hi
      have h3 : |a l - q (G.place i)| ≤ η * |L| := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hpos i).le]
        exact mul_le_mul (hlam i) (hzL.trans (le_abs_self L)) (norm_nonneg _) hη0.le
      have h4 := abs_sub_le (P.puncture (G.source l)) (a l) (P.puncture (G.place i))
      have h5 := abs_sub_le (a l) (q (G.place i)) (P.puncture (G.place i))
      rw [abs_sub_comm _ (a l)] at h4
      linarith [haq l, h.upper.abs_sub_le (G.place i)]

private theorem form_cast {W W' : EndProblem} (h : W = W') (h' : W'.equations = W.equations) (y) :
    W.form (Fin.cast h' y) = W'.form y := by
  subst h
  rfl

private theorem image_cast {W W' : EndProblem} (h : W = W') (h' : W'.unknowns = W.unknowns) (y) :
    W.image (Fin.cast h' y) = W'.image y := by
  subst h
  rfl

/-- Glued problems are so with a larger bound. -/
theorem Gluing.IsGlued.mono {G : Gluing P m} {X : Finset ℂ} {Y : Fin m → Finset ℂ} {t η η' : ℝ}
    {q : Fin P.arity → ℝ} {lam ρ : Fin m → ℝ} {a : Fin G.arity → ℝ}
    {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {φ : Fin P.unknowns → ℂ → Vec}
    {ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec} (h : G.IsGlued X Y t η q lam ρ a F B φ ψ)
    (hη0 : 0 < η) (hη : η ≤ η') : G.IsGlued X Y t η' q lam ρ a F B φ ψ := by
  have hρ i : 0 < ρ i := pos_of_mul_pos_right ((h.pos i).trans_le (h.lam_le i)) hη0.le
  have himage {ψ φ : ℂ → Vec} (h : IsNearImage η ψ φ) : IsNearImage η' ψ φ :=
    let ⟨b, hb, h⟩ := h
    ⟨b, hb, fun z => ⟨(h z).1.trans hη, (h z).2⟩⟩
  exact ⟨h.strictMono, h.pos, fun i => (h.lam_le i).trans (mul_le_mul_of_nonneg_right hη (hρ i).le),
    fun i => (h.radius_le i).trans hη, h.eq_puncture, h.upper.mono hη, fun i => (h.lower i).mono hη,
    fun j => himage (h.image j), fun i l => himage (h.image_lower i l)⟩

section Order

variable {n u : ℕ} {n' : Fin m → ℕ} (G : Gluing P m) {C : Fin G.arity → EndOperator}
  {Z : Fin P.arity → EndProblem} {Q : Fin n → (ℂ → Vec) → ℝ} {Q' : ∀ i, Fin (n' i) → (ℂ → Vec) → ℝ}
  {φ : Fin u → ℂ → Vec} {ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec} {q lam' : Fin P.arity → ℝ}
  {lam : Fin m → ℝ} {a : Fin G.arity → ℝ} {μ : ℝ}
  {T₀ : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)}
  {T : Fin m → Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)}

/-- The equations of two levels in the order of the punctures that remain. -/
private theorem Gluing.exists_perm_form (hlam : ∀ i, lam i ≠ 0)
    (hZ : ∀ i, lam' (G.place i) = lam i ∧ Z (G.place i) = .assembled (ψ i) (Q' i)
      (fun l => (C (G.index i l)).toProblem)
      (fun l => (a (G.index i l) - q (G.place i)) / lam i) (fun _ => μ / lam i) (T i))
    (hZ' : ∀ l, G.source l ∉ range G.place → q (G.source l) = a l ∧ lam' (G.source l) = μ ∧
      ∃ F B, Z (G.source l) = { (C l).toProblem with frame := F, potential := B }) :
    let D := EndProblem.assembled φ Q Z q lam' T₀
    ∃ (h : n + ∑ i, n' i + ∑ l, (C l).index = D.equations) (π : Equiv.Perm (Fin D.equations)),
      Equiv.Perm.sign π = ∏ i, (-1) ^ (n' i * ∑ l with G.source l < G.place i, (C l).index) ∧
      (∀ j, D.form (π (Fin.cast h (Fin.castAdd _ (Fin.castAdd _ j)))) = Q j) ∧
      (∀ i j ξ, D.form (π (Fin.cast h (Fin.castAdd _ (Fin.natAdd n (finSigmaFinEquiv ⟨i, j⟩))))) ξ =
        Q' i j fun z => ξ (q (G.place i) + lam i * z)) ∧
      ∀ l j ξ, D.form (π (Fin.cast h (Fin.natAdd _ (finSigmaFinEquiv ⟨l, j⟩)))) ξ =
        (C l).forms j fun z => ξ (a l + μ * z) := by
  have he i : (Z (G.place i)).equations = n' i + ∑ l, (C (G.index i l)).index := by
    rw [(hZ i).2]
    rfl
  have he' l (hl : G.source l ∉ range G.place) : (Z (G.source l)).equations = (C l).index := by
    obtain ⟨F, B, h⟩ := (hZ' l hl).2.2
    rw [h]
    rfl
  intro D
  obtain ⟨h, π, hπ, h1, h2, h3, h4⟩ := G.exists_perm n n' (fun l => (C l).index)
    (e := fun j => (Z j).equations) he he'
  refine ⟨h, π, hπ, fun j => ?_, fun i j ξ => ?_, fun l j ξ => ?_⟩
  · exact (congrArg D.form (h1 j)).trans (EndProblem.assembled_form_left j)
  · refine (congrArg (D.form · ξ) (h2 i j)).trans
      ((EndProblem.assembled_form_right _ _ ξ).trans ?_)
    rw [(hZ i).1]
    exact (congrFun (form_cast (hZ i).2 (he i).symm _) _).trans
      (congrFun (EndProblem.assembled_form_left j) _)
  · by_cases hl : G.source l ∈ range G.place
    · obtain ⟨i, hi⟩ := hl
      obtain ⟨l, rfl⟩ := (G.range_index i).superset hi.symm
      refine (congrArg (D.form · ξ) (h3 i l j)).trans
        ((EndProblem.assembled_form_right _ _ ξ).trans ?_)
      rw [(hZ i).1]
      refine (congrFun (form_cast (hZ i).2 (he i).symm _) _).trans
        ((EndProblem.assembled_form_right _ _ _).trans ?_)
      have h5 : (lam i : ℂ) ≠ 0 := by exact_mod_cast hlam i
      refine congrArg _ (funext fun z => congrArg ξ ?_)
      push_cast
      field_simp
      ring
    · refine (congrArg (D.form · ξ) (h4 l hl j)).trans
        ((EndProblem.assembled_form_right _ _ ξ).trans ?_)
      obtain ⟨h5, h6, F, B, h7⟩ := hZ' l hl
      rw [h5, h6]
      exact congrFun (form_cast h7 (he' l hl).symm _) _

/-- The added unknowns of two levels are those of their problems. -/
private theorem Gluing.exists_perm_image
    (hZ : ∀ i, lam' (G.place i) = lam i ∧ Z (G.place i) = .assembled (ψ i) (Q' i)
      (fun l => (C (G.index i l)).toProblem)
      (fun l => (a (G.index i l) - q (G.place i)) / lam i) (fun _ => μ / lam i) (T i))
    (hZ' : ∀ l, G.source l ∉ range G.place → (Z (G.source l)).unknowns = 0) :
    let D := EndProblem.assembled φ Q Z q lam' T₀
    ∃ (h : u + ∑ i, (G.lower i).unknowns + ∑ _l : Fin G.arity, 0 = D.unknowns)
      (π : Equiv.Perm (Fin D.unknowns)), Equiv.Perm.sign π = 1 ∧
      (∀ j, D.image (π (Fin.cast h (Fin.castAdd _ (Fin.castAdd _ j)))) = φ j) ∧
      ∀ i j z, D.image (π (Fin.cast h
        (Fin.castAdd _ (Fin.natAdd u (finSigmaFinEquiv ⟨i, j⟩))))) z =
          (lam i)⁻¹ • ψ i j ((z - q (G.place i)) / lam i) := by
  have he i : (Z (G.place i)).unknowns = (G.lower i).unknowns + ∑ l : Fin (G.lower i).arity, 0 := by
    rw [(hZ i).2]
    rfl
  intro D
  obtain ⟨h, π, hπ, h1, h2, -⟩ := G.exists_perm u (fun i => (G.lower i).unknowns) (fun _ => 0)
    (e := fun j => (Z j).unknowns) he hZ'
  refine ⟨h, π, hπ.trans (by simp), fun j => ?_, fun i j z => ?_⟩
  · exact (congrArg D.image (h1 j)).trans (EndProblem.assembled_image_left j)
  · refine (congrArg (D.image · z) (h2 i j)).trans
      ((EndProblem.assembled_image_right _ _ z).trans ?_)
    rw [(hZ i).1]
    exact congrArg _ ((congrFun (image_cast (hZ i).2 (he i).symm _) _).trans
      (congrFun (EndProblem.assembled_image_left j) _))

end Order

variable {n : ℕ} {k : ℤ} {top : EndOperator} {E : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {σ : ℤˣ} {X : Finset ℂ}

/-- **The sign of a glued problem** is the product of the signs of its parts, up to that of the
order of the equations. -/
theorem Gluing.exists_hasSign (G : Gluing P m) (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hE : ∀ j, (E j).IsCap (r j)) (hends : P.HasEnds top E) {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ j, ∀ z ∈ (f j).support, z ∈ puncturedHalf P.puncture)
    (hQ : P.IsFramedBy fun j ξ => (f j).sum fun z ℓ => ℓ (ξ z))
    (h : P.HasSign top E (fun j ξ => (f j).sum fun z ℓ => ℓ (ξ z)) σ) (hX : P.IsMarkedBy X)
    {C : Fin G.arity → EndOperator} (hC : ∀ l, ∃ v, (C l).IsCap v)
    (hCE : ∀ l, G.source l ∉ range G.place → C l = E (G.source l)) {n' : Fin m → ℕ}
    {f' : ∀ i, Fin (n' i) → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf' : ∀ i j, ∀ z ∈ (f' i j).support, z ∈ puncturedHalf (G.lower i).puncture)
    {τ : Fin m → ℤˣ} {Y : Fin m → Finset ℂ}
    (hlower : ∀ i, let Z := G.lower i; let e := E (G.place i); let c l := C (G.index i l)
      let Q' j (ξ : ℂ → Vec) := (f' i j).sum fun z ℓ => ℓ (ξ z)
      (∃ k', Z.HasIndex k') ∧ Z.radial = r (G.place i) ∧ Z.HasEnds e c ∧ Z.IsFramedBy Q' ∧
        Even Z.unknowns ∧ Z.HasSign e c Q' (τ i) ∧ Z.IsMarkedBy (Y i)) :
    ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁, ∃ η > 0, ∀ (q : Fin P.arity → ℝ) (lam ρ : Fin m → ℝ)
      (a : Fin G.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
      (φ : Fin P.unknowns → ℂ → Vec) (ψ : ∀ i, Fin (G.lower i).unknowns → ℂ → Vec),
      G.IsGlued X Y t η q lam ρ a F B φ ψ →
      let R := G.problem a F B φ ψ
      (∃ k', R.HasIndex k') → R.HasEnds top C → R.IsRegular →
      ∀ (Q : Fin n → (ℂ → Vec) → ℝ) (Q' : ∀ i, Fin (n' i) → (ℂ → Vec) → ℝ),
        (∀ j, IsNearForm η (f j) 0 1 (Q j)) →
        (∀ i j, IsNearForm η (f' i j) (q (G.place i)) (lam i) (Q' i j)) →
        let S := Fin.append Q fun j => Q' (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
        R.IsFramedBy S ∧ R.HasSign top C S ((∏ i, (-1) ^ (n' i *
          ∑ l with G.source l < G.place i, (C l).index)) * (σ * ∏ i, τ i)) := by
  obtain ⟨δ₁, hδ₁, htwo⟩ := G.exists_hasSign_assembled hP htop hE hends hQ h hX hC hCE hlower
  obtain ⟨δ₂, hδ₂, hnear⟩ := htop.exists_hasSign_of_near_perm
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (show 0 < min δ₁ (min δ₂ (1 / 2)) by positivity)
  rw [lt_min_iff, lt_min_iff] at hδ
  obtain ⟨N, A, M, η₁, hη₁, htwo⟩ := htwo δ ⟨hδ0, hδ.1⟩
  obtain ⟨η₂, A', M', hη₂, hnear⟩ := hnear δ ⟨hδ0, hδ.2.1⟩ N A M
  have hinj {D : DiscProblem} {k' : ℤ} (hD : D.HasIndex k') : Function.Injective D.puncture := by
    obtain ⟨-, -, Φ, T, b, hΦ, -⟩ := hD
    exact hΦ.injective_puncture
  choose v hv using hC
  obtain ⟨κ, hκ, hlev⟩ := G.exists_isUnfolded htop.isFramed (fun j => (hE j).isFramed) (hinj hP)
    hends hX (fun l => ⟨v l, (hv l).isFramed⟩) hCE (fun i => hinj (hlower i).1.choose_spec)
    (fun i => (hlower i).2.2.1) (fun i => (hlower i).2.2.2.2.2.2) hη₁
  obtain ⟨t₁, ht₁, htwo⟩ := htwo κ hκ
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  obtain ⟨η₃, hη₃, hlev⟩ := hlev t₁ ht₁ t ht
  -- bounds for the equations
  obtain ⟨b, hb, hb₁, hb₂⟩ : ∃ b > 0, (∀ j, ∀ z ∈ (f j).support, b ≤ ‖f j z‖) ∧
      ∀ i j, ∀ z ∈ (f' i j).support, b ≤ ‖f' i j z‖ := by
    obtain ⟨b₁, hb₁⟩ := Finite.exists_ge fun x : Σ j, (f j).support =>
      (⟨‖f x.1 x.2‖, norm_pos_iff.2 (Finsupp.mem_support_iff.1 x.2.2)⟩ : Ioi (0 : ℝ))
    obtain ⟨b₂, hb₂⟩ := Finite.exists_ge fun x : Σ i, Σ j, (f' i j).support =>
      (⟨‖f' x.1 x.2.1 x.2.2‖, norm_pos_iff.2 (Finsupp.mem_support_iff.1 x.2.2.2)⟩ : Ioi (0 : ℝ))
    exact ⟨min b₁ b₂, lt_min b₁.2 b₂.2, fun j z hz => (min_le_left _ _).trans (hb₁ ⟨j, z, hz⟩),
      fun i j z hz => (min_le_right _ _).trans (hb₂ ⟨i, j, z, hz⟩)⟩
  obtain ⟨d, hd, hd₁, hd₂⟩ : ∃ d > 0, (∀ j, ∀ z ∈ (f j).support, ∀ l, d ≤ ‖z - P.puncture l‖) ∧
      ∀ i j, ∀ z ∈ (f' i j).support, ∀ l, d ≤ ‖z - (G.lower i).puncture l‖ := by
    obtain ⟨b₁, hb₁⟩ := Finite.exists_ge fun x : (Σ j, (f j).support) × Fin P.arity =>
      (⟨‖(x.1.2 : ℂ) - P.puncture x.2‖, norm_pos_iff.2 (sub_ne_zero.2 ((hf _ _ x.1.2.2).2 _))⟩ :
        Ioi (0 : ℝ))
    obtain ⟨b₂, hb₂⟩ := Finite.exists_ge
      fun x : Σ i, (Σ j, (f' i j).support) × Fin (G.lower i).arity =>
        (⟨‖(x.2.1.2 : ℂ) - (G.lower x.1).puncture x.2.2‖,
          norm_pos_iff.2 (sub_ne_zero.2 ((hf' _ _ _ x.2.1.2.2).2 _))⟩ : Ioi (0 : ℝ))
    exact ⟨min b₁ b₂, lt_min b₁.2 b₂.2,
      fun j z hz l => (min_le_left _ _).trans (hb₁ ⟨⟨j, z, hz⟩, l⟩),
      fun i j z hz l => (min_le_right _ _).trans (hb₂ ⟨i, ⟨j, z, hz⟩, l⟩)⟩
  obtain ⟨L, hL⟩ := Finite.exists_le fun x : Σ i, Σ j, (f' i j).support => ‖(x.2.2 : ℂ)‖
  obtain ⟨η₄, hη₄, hne⟩ := G.exists_forall_ne (hinj hP) L hd
  have hη0 : 0 < min (min η₁ (η₂ * b)) (min η₃ η₄) := by positivity
  refine ⟨_, hη0, fun q lam ρ a F B φ ψ hG => ?_⟩
  intro R hR hRends hreg Q Q' hQn hQn' S
  have hη₁' : min (min η₁ (η₂ * b)) (min η₃ η₄) ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂' : min (min η₁ (η₂ * b)) (min η₃ η₄) ≤ η₂ * b :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hη₃' : min (min η₁ (η₂ * b)) (min η₃ η₄) ≤ η₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄' : min (min η₁ (η₂ * b)) (min η₃ η₄) ≤ η₄ := (min_le_right _ _).trans (min_le_right _ _)
  generalize min (min η₁ (η₂ * b)) (min η₃ η₄) = η at hη0 hη₁' hη₂' hη₃' hη₄' hG hQn hQn'
  obtain ⟨hne₁, hne₂⟩ := hne η ⟨hη0, hη₄'⟩ hG
  have hS (x : Fin (n + ∑ i, n' i)) : ∃ g g' : ℂ →₀ (Vec →L[ℝ] ℝ),
      (∀ z, ‖g' z - g z‖ ≤ η₂ * ‖g z‖) ∧ (∀ ξ : ℂ → Vec, Fin.append
        (fun j (ξ : ℂ → Vec) => (f j).sum fun z ℓ => ℓ (ξ z))
        (fun j ξ => let x := finSigmaFinEquiv.symm j
          (f' x.1 x.2).sum fun z ℓ => ℓ (ξ (q (G.place x.1) + lam x.1 * z))) x ξ =
        g.sum fun z ℓ => ℓ (ξ z)) ∧ (∀ ξ, S x ξ = g'.sum fun z ℓ => ℓ (ξ z)) ∧
          ∀ w ∈ g'.support, w ∈ puncturedHalf a := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) x
    · obtain ⟨g, g', h1, h2, h3, h4⟩ := (hQn j).exists_sum one_ne_zero hη₂.le hη₂' (hb₁ j)
      refine ⟨g, g', h1, fun ξ => ?_, fun ξ => ?_, fun w hw => ?_⟩
      · rw [Fin.append_left, ← h2]
        simp
      · simp only [S, Fin.append_left, h3]
      · obtain ⟨z, hz, rfl⟩ := h4 w hw
        rw [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
        exact ⟨(hf j z hz).1, hne₁ z (hd₁ j z hz)⟩
    · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective j
      obtain ⟨g, g', h1, h2, h3, h4⟩ := (hQn' i j).exists_sum (hG.pos i).ne' hη₂.le hη₂' (hb₂ i j)
      refine ⟨g, g', h1, fun ξ => ?_, fun ξ => ?_, fun w hw => ?_⟩
      · rw [Fin.append_right, ← h2, Equiv.symm_apply_apply]
      · rw [← h3]
        simp only [S, Fin.append_right]
        rw [Equiv.symm_apply_apply]
      · obtain ⟨z, hz, rfl⟩ := h4 w hw
        refine ⟨?_, hne₂ i z (hL ⟨i, j, z, hz⟩) (hd₂ i j z hz)⟩
        show 0 ≤ (q (G.place i) + lam i * z : ℂ).im
        simpa using mul_nonneg (hG.pos i).le (hf' i j z hz).1
  choose g g' hgg' hg hg' hga using hS
  have hS' : S = fun x ξ => (g' x).sum fun z ℓ => ℓ (ξ z) := funext₂ hg'
  choose bφ hbφ hφ using hG.image
  choose bψ hbψ hψ using hG.image_lower
  have hRφ j : R.image (Fin.castAdd _ j) = φ j := by
    dsimp only [R, problem]
    exact Fin.append_left φ _ j
  have hRψ i j : R.image (Fin.natAdd _ (finSigmaFinEquiv ⟨i, j⟩)) = ψ i j := by
    dsimp only [R, problem]
    rw [Fin.append_right, Equiv.symm_apply_apply]
  have himage j : φ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) :=
    hRφ j ▸ hRends.image_mem (hR.choose_spec.2.1 _)
  have himage' i j : ψ i j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) :=
    hRψ i j ▸ hRends.image_mem (hR.choose_spec.2.1 _)
  obtain ⟨ε₀, hε₀, hlev⟩ := hlev q lam ρ a F B φ ψ (hG.mono hη0 hη₃') hR hRends S
  have key ε (hε : ε ∈ Ioo 0 ε₀) :
      (R.filled top S (fun l => (C l).toProblem) ε).IsPiece N A' M' δ ∧
      (R.filled top S (fun l => (C l).toProblem) ε).IsComparable top P.radial ∧
      (R.filled top S (fun l => (C l).toProblem) ε).HasSign top P.radial
        ((∏ i, (-1) ^ (n' i * ∑ l with G.source l < G.place i, (C l).index)) * (σ * ∏ i, τ i)) := by
    set D := R.filled top S (fun l => (C l).toProblem) ε
    obtain ⟨hover, himg, hunf⟩ := hlev ε hε
    obtain ⟨Z, lam', T, hZ, hZ', hcomp, hsign, hpiece⟩ := htwo q lam a (ε ^ 2)
      (fun j z => bφ j • φ j z) (fun i j z => bψ i j • ψ i j (q (G.place i) + lam i * z)) D hover
      hunf (fun j => (discTargetSpace _).smul_mem _ (himage j))
      (fun i j => (discTargetSpace _).smul_mem _
        (affine_mem_discTargets (himage' i j) (hG.pos i) _))
      (fun j z => ⟨(hφ j z).1.trans hη₁', fun h => smul_eq_zero_of_right _ ((hφ j z).2 h)⟩)
      fun i j z => ⟨(hψ i j z).1.trans hη₁', fun h => smul_eq_zero_of_right _ ((hψ i j z).2 h)⟩
    obtain ⟨hn, π, hπ, hπ₁, hπ₂, hπ₃⟩ := G.exists_perm_form (φ := fun j z => bφ j • φ j z)
      (T₀ := (D.frame, D.potential)) (fun i => (hG.pos i).ne') hZ
      fun l hl => ⟨hG.eq_puncture l hl, hZ' l hl⟩
    obtain ⟨hm, u, hu, hu₁, hu₂⟩ := G.exists_perm_image (φ := fun j z => bφ j • φ j z)
      (Q := fun j ξ => (f j).sum fun z ℓ => ℓ (ξ z)) (T₀ := (D.frame, D.potential)) hZ
      fun l hl => by
        obtain ⟨-, F, B, h1⟩ := hZ' l hl
        rw [h1]
        rfl
    have hsgn : Equiv.Perm.sign π * Equiv.Perm.sign u * (σ * ∏ i, τ i) =
        (∏ i, (-1) ^ (n' i * ∑ l with G.source l < G.place i, (C l).index)) * (σ * ∏ i, τ i) := by
      rw [hu, mul_one, hπ]
    rw [← hsgn]
    obtain ⟨-, -, X', fD, -, -, -, -, -, -, -, -, hfD, -⟩ := id hpiece
    have hDu (j : Fin R.unknowns) : D.image (Fin.castAdd _ j) = R.image j := by
      dsimp only [D, filled]
      exact Fin.append_left _ _ j
    have hDq (x : Fin (n + ∑ i, n' i)) : D.form (Fin.castAdd _ x) = S x := by
      dsimp only [D, filled]
      exact Fin.append_left _ _ x
    have hDc (l : Fin G.arity) (j : Fin (C l).index) (ξ : ℂ → Vec) :
        D.form (Fin.natAdd _ (finSigmaFinEquiv ⟨l, j⟩)) ξ =
          (C l).forms j fun z => ξ (a l + (ε ^ 2 : ℝ) * z) := by
      dsimp only [D, filled]
      rw [Fin.append_right, Equiv.symm_apply_apply]
      exact congrArg _ (funext fun z => by rw [insertedPoint, Complex.real_smul]; rfl)
    refine hnear _ D (σ * ∏ i, τ i) hcomp hcomp.isFramed.1 hpiece hsign rfl rfl hm hn u π
      (fun j => ?_) fun x => ?_
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · refine ⟨(bφ j)⁻¹, inv_pos.2 (hbφ j), (hDu _).trans ((hRφ j).trans ?_)⟩
          refine .trans ?_ (congrArg _ (hu₁ j).symm)
          exact (inv_smul_smul₀ (hbφ j).ne' (φ j)).symm
        · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective j
          refine ⟨lam i * (bψ i j)⁻¹, mul_pos (hG.pos i) (inv_pos.2 (hbψ i j)),
            (hDu _).trans ((hRψ i j).trans (funext fun z => ?_))⟩
          refine .trans ?_ (congrArg ((lam i * (bψ i j)⁻¹) • ·) (hu₂ i j z).symm)
          have h1 : (lam i : ℂ) ≠ 0 := by exact_mod_cast (hG.pos i).ne'
          have h2 := (hG.pos i).ne'
          have h3 := (hbψ i j).ne'
          rw [mul_div_cancel₀ _ h1, add_sub_cancel]
          simp only [smul_smul]
          rw [show lam i * (bψ i j)⁻¹ * ((lam i)⁻¹ * bψ i j) = 1 by field_simp, one_smul]
      · exact (finSigmaFinEquiv.symm j).2.elim0
    · refine Fin.addCases (fun x => ?_) (fun x => ?_) x
      · refine ⟨g x, g' x, hgg' x, fun ξ => .trans ?_ (hg x ξ),
          fun ξ => (congrFun (hDq x) ξ).trans (hg' x ξ)⟩
        refine Fin.addCases (fun j => ?_) (fun j => ?_) x
        · rw [Fin.append_left]
          exact congrFun (hπ₁ j) ξ
        · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective j
          rw [Fin.append_right, Equiv.symm_apply_apply]
          exact hπ₂ i j ξ
      · refine ⟨_, fD (π (Fin.cast hn (Fin.natAdd _ x))), fun z => (norm_eq_zero.2
          (sub_self _)).trans_le (mul_nonneg hη₂.le (norm_nonneg _)), hfD _, fun ξ => ?_⟩
        obtain ⟨⟨l, j⟩, rfl⟩ := finSigmaFinEquiv.surjective x
        exact (hDc l j ξ).trans ((hπ₃ l j ξ).symm.trans (hfD _ ξ))
  refine ⟨?_, (R.hasSign_iff_filled S _).2 ⟨ε₀, hε₀, fun ε hε => (key ε hε).2.2⟩⟩
  obtain ⟨k', hR⟩ := hR
  rw [hS'] at key ⊢
  exact .of_filled hR htop hv hRends hreg hga ⟨hδ0, hδ.2.2⟩
    ⟨ε₀, hε₀, fun ε hε => ⟨(key ε hε).2.1.isFramed, (key ε hε).1⟩⟩

end DiscProblem

end KnotContact

end
