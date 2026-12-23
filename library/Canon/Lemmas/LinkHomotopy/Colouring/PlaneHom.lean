/-
The values of the plane connection on meridians.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Planar
import Canon.Lemmas.LinkHomotopy.Colouring.PathValue
import Canon.Lemmas.LinkHomotopy.Plane.Meridian
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion
import Canon.Lemmas.GroupTheory.MilnorCongruence.Substitution

/-!
# The reduced free group read in the punctured disc

The connection that counts crossings of the rays below the punctures gives a homomorphism from
the fundamental group of the punctured disc.  It sends every meridian to a conjugate of the
generator of its puncture, and conjugating the generators is injective on the reduced free
group, so together with a meridian homomorphism it detects the reduced free group.

## Main results

* `ReducedFreeGroup.mk_eq_one_of_lift_conj`: conjugating the generators is injective.
* `LinkHomotopy.exists_planeHom`: the homomorphism and the detection.
-/

open Set Filter Metric unitInterval
open scoped Topology
open DiscStringLink (puncturedDisc meridianCurve IsArcSystem IsMeridianHom)

noncomputable section

namespace ReducedFreeGroup

open FreeGroup

/-- **Conjugating the generators is injective on the reduced free group.** -/
theorem mk_eq_one_of_lift_conj {X : Type*} [Fintype X] (h : X → FreeGroup X) {w : FreeGroup X}
    (hw : mk X (FreeGroup.lift (fun x => h x * of x * (h x)⁻¹) w) = 1) : mk X w = 1 := by
  rw [mk_eq_one_iff, normalClosure_reducedRelators_eq, mem_nodupTrivial_iff] at hw ⊢
  intro v
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    intro hv hv0
    have hd := dvd_magnusCoeff_lift_conj_sub (d := 0) (u := v) h w fun z hz hz0 hne =>
      zero_dvd_iff.2 (ih _ (hn ▸ lt_of_le_of_ne hz.length_le fun e => hne (hz.eq_of_length e)) z
        rfl (hv.sublist hz) hz0)
    rw [zero_dvd_iff, hw v hv hv0, zero_sub, neg_eq_zero] at hd
    exact hd

end ReducedFreeGroup

namespace LinkHomotopy

/-! ### Values along a map, and on a circle -/

/-- A connection composed with a map has the values of the mapped paths. -/
theorem pathValue_map {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] (c : F → F → G) {φ : E → F}
    (hφ : Continuous φ) {a b : E} (γ : Path a b) :
    pathValue (fun x y => c (φ x) (φ y)) a b γ = pathValue c _ _ (γ.map hφ) := by
  have h : ∀ N, ∀ n, chainValue (fun x y => c (φ x) (φ y)) (inscribed γ N) n =
      chainValue c (inscribed (γ.map hφ) N) n := by
    intro N n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [chainValue, chainValue, ih]
      congr 2
  simp only [pathValue, h]

variable {k : ℕ} {G : Type*} [Group G] {q : Fin k → ℂ} {l : List (Fin k)} {g : Fin k → G}

/-- The connection is flat on the complement of the punctures. -/
theorem isFlatOn_compl_punctures (hl : l.Pairwise fun i j => (q i).re ≤ (q j).re) :
    IsFlatOn (range q)ᶜ (planeValue q l g) :=
  isFlatOn_planeValue hl fun j _ h => absurd (mem_range_self j) h

/-- The complement of the punctures is open. -/
theorem isOpen_compl_punctures (q : Fin k → ℂ) : IsOpen (range q)ᶜ :=
  (finite_range q).isClosed.isOpen_compl

/-- The point of the circle of radius `ρ` about `c` at the angle `x`. -/
def circlePoint (c : ℂ) (ρ : ℝ) : C(ℝ, ℂ) :=
  ⟨fun x => c + (ρ : ℂ) * Circle.exp x, by fun_prop⟩

/-- The coordinates of a point of the circle. -/
theorem circlePoint_re_im (c : ℂ) (ρ x : ℝ) :
    (circlePoint c ρ x).re = c.re + ρ * Real.cos x ∧
      (circlePoint c ρ x).im = c.im + ρ * Real.sin x := by
  simp [circlePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The circle is periodic. -/
theorem circlePoint_add_two_pi (c : ℂ) (ρ x : ℝ) :
    circlePoint c ρ (x + 2 * Real.pi) = circlePoint c ρ x := by
  simp only [circlePoint, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The straight path of the real line. -/
def realPath (x y : ℝ) : Path x y := Path.segment x y

/-- The value on a turn of a small circle about a puncture is a conjugate of its element. -/
theorem exists_circle_value (hl : l.Pairwise fun i j => (q i).re ≤ (q j).re) (hnd : l.Nodup)
    {j : Fin k} (hj : j ∈ l) {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : ∀ i, i ≠ j → ((q i).re = (q j).re ∧ ρ < |(q i).im - (q j).im|) ∨
      ρ < |(q i).re - (q j).re|) (α : ℝ) :
    ∃ u : G, pathValue (planeValue q l g) _ _
      ((realPath α (α + 2 * Real.pi)).map (circlePoint (q j) ρ).continuous) = u * g j * u⁻¹ := by
  classical
  set c := planeValue q l g
  have hc := isFlatOn_compl_punctures (g := g) hl
  have hU := isOpen_compl_punctures q
  have hcoc := hc.isCocycleOn_pathValue hU
  set E := circlePoint (q j) ρ
  have hne : ∀ z, dist z (q j) ≤ ρ → ∀ i, i ≠ j → z ≠ q i := by
    rintro _ hz i hi rfl
    rw [Complex.dist_eq] at hz
    rcases hsmall i hi with ⟨-, h⟩ | h
    · rw [← Complex.sub_im] at h
      linarith [Complex.abs_im_le_norm (q i - q j)]
    · rw [← Complex.sub_re] at h
      linarith [Complex.abs_re_le_norm (q i - q j)]
  have hdist : ∀ x, dist (E x) (q j) = ρ := fun x => by
    simp [E, circlePoint, abs_of_pos hρ]
  have hE : ∀ x, E x ∈ (range q)ᶜ := by
    rintro x ⟨i, hi⟩
    rcases eq_or_ne i j with rfl | hij
    · have := hdist x
      rw [← hi, dist_self] at this
      exact hρ.ne this
    · exact hne _ (hdist x).le i hij hi.symm
  set Ψ : ℝ → ℝ → G := fun x y => pathValue c _ _ ((realPath x y).map E.continuous)
  have hmul : ∀ x y z, Ψ x z = Ψ x y * Ψ y z := fun x y z => by
    simp only [Ψ]
    rw [← hcoc.map_trans E hE]
    exact hcoc.map_eq E hE _ _
  have hper : ∀ x y, Ψ (x + 2 * Real.pi) (y + 2 * Real.pi) = Ψ x y := fun x y => by
    refine VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => ?_
    simp only [Path.map_coe, Function.comp_apply, realPath, Path.segment_apply,
      AffineMap.lineMap_apply_module, smul_eq_mul]
    rw [show (1 - (t : ℝ)) * (x + 2 * Real.pi) + t * (y + 2 * Real.pi) =
      (1 - (t : ℝ)) * x + t * y + 2 * Real.pi by ring]
    exact circlePoint_add_two_pi _ _ _
  -- a quarter turn has the value of its chord
  have hquarter : ∀ θ, Ψ θ (θ + Real.pi / 2) = c (E θ) (E (θ + Real.pi / 2)) := by
    intro θ
    let f : ℂ → ℝ := fun z => (z - q j).re * (Real.cos θ - Real.sin θ) +
      (z - q j).im * (Real.sin θ + Real.cos θ)
    let K : Set ℂ := closedBall (q j) ρ ∩ {z | ρ ≤ f z}
    have hK : Convex ℝ K := by
      refine (convex_closedBall _ _).inter fun x hx y hy a b ha hb hab => ?_
      have e : f (a • x + b • y) = a * f x + b * f y := by
        have e1 : (a • x + b • y - q j) = a • (x - q j) + b • (y - q j) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
        simp only [f, e1, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul]
        ring
      show ρ ≤ _
      rw [e]
      calc ρ = a * ρ + b * ρ := by rw [← add_mul, hab, one_mul]
        _ ≤ a * f x + b * f y :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have hKU : K ⊆ (range q)ᶜ := by
      rintro z ⟨hz, hf⟩ ⟨i, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · simp only [mem_ofPred_eq, f, sub_self, Complex.zero_re, Complex.zero_im, zero_mul,
          add_zero] at hf
        linarith
      · exact hne _ (mem_closedBall.1 hz) i hij rfl
    refine hc.pathValue_eq_of_convex hU hK hKU _ fun t => ?_
    set s : ℝ := (1 - (t : ℝ)) * θ + t * (θ + Real.pi / 2)
    have hs : ((realPath θ (θ + Real.pi / 2)).map E.continuous) t = E s := by
      simp [realPath, Path.segment_apply, AffineMap.lineMap_apply_module, s]
    rw [hs]
    refine ⟨mem_closedBall.2 (hdist s).le, ?_⟩
    obtain ⟨h1, h2⟩ := circlePoint_re_im (q j) ρ s
    have hy : s - θ = t * (Real.pi / 2) := by simp only [s]; ring
    have hy0 : 0 ≤ s - θ := hy ▸ mul_nonneg t.2.1 (by positivity)
    have hy1 : s - θ ≤ Real.pi / 2 := hy ▸ mul_le_of_le_one_left (by positivity) t.2.2
    have hcs : 1 ≤ Real.cos (s - θ) + Real.sin (s - θ) := by
      have hc0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := s - θ)
        (by linarith [Real.pi_pos]) hy1
      have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
      nlinarith [Real.sin_sq_add_cos_sq (s - θ), mul_nonneg hc0 hs0]
    have e : f (E s) = ρ * (Real.cos (s - θ) + Real.sin (s - θ)) := by
      simp only [f, E, Complex.sub_re, Complex.sub_im, h1, h2, Real.cos_sub, Real.sin_sub]
      ring
    show ρ ≤ f (E s)
    rw [e]
    exact le_mul_of_one_le_right hρ.le hcs
  -- the four chords
  have hlh : ∀ {x y : ℂ}, x.re ≠ y.re → lineHeight x y y.re = y.im := fun {x y} h => by
    rw [lineHeight, div_self (sub_ne_zero.2 h.symm), one_mul]
    ring
  have hval : ∀ {m : ℕ} {re im : ℝ}, Real.cos (m * (Real.pi / 2)) = re →
      Real.sin (m * (Real.pi / 2)) = im →
      (E (m * (Real.pi / 2))).re = (q j).re + ρ * re ∧
        (E (m * (Real.pi / 2))).im = (q j).im + ρ * im := fun h h' => by
    rw [← h, ← h']; exact circlePoint_re_im _ _ _
  obtain ⟨a0, b0⟩ := hval (m := 0) (re := 1) (im := 0) (by simp) (by simp)
  obtain ⟨a1, b1⟩ := hval (m := 1) (re := 0) (im := 1) (by simp) (by simp)
  obtain ⟨a2, b2⟩ := hval (m := 2) (re := -1) (im := 0)
    (by rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.cos_pi])
    (by rw [show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.sin_pi])
  have e3 : ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by push_cast; ring
  obtain ⟨a3, b3⟩ := hval (m := 3) (re := 0) (im := -1)
    (by rw [e3, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
    (by rw [e3, Real.sin_add_pi, Real.sin_pi_div_two])
  simp only [mul_one, mul_zero, add_zero, mul_neg, ← sub_eq_add_neg, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at a0 b0 a1 b1 a2 b2 a3 b3
  set x0 := E 0
  set x1 := E (Real.pi / 2)
  set x2 := E (2 * (Real.pi / 2))
  set x3 := E (3 * (Real.pi / 2))
  have hright : ∀ i : Fin k, ¬((q j).re < (q i).re ∧ (q i).re ≤ (q j).re + ρ) := by
    rintro i ⟨h1, h2⟩
    rcases eq_or_ne i j with rfl | hij
    · exact lt_irrefl _ h1
    rcases hsmall i hij with ⟨h, -⟩ | h
    · exact h1.ne h.symm
    · rw [abs_of_pos (sub_pos.2 h1)] at h
      linarith
  have hleft : ∀ i : Fin k, (q j).re - ρ < (q i).re → (q i).re ≤ (q j).re →
      (q i).re = (q j).re := by
    intro i h1 h2
    rcases eq_or_ne i j with rfl | hij
    · rfl
    rcases hsmall i hij with ⟨h, -⟩ | h
    · exact h
    · rw [abs_of_nonpos (by linarith)] at h
      linarith
  have hR : ∀ {x y : ℂ}, x.re = (q j).re - ρ → y.re = (q j).re → rightValue q l g x y =
      (l.map fun i => if (q i).re = (q j).re ∧ y.im < (q i).im then g i else 1).prod := by
    intro x y hx hy
    unfold rightValue
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    refine if_congr ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
    · have e := hleft i (hx ▸ h1) (hy ▸ h2)
      rw [e, ← hy, hlh (by rw [hx, hy]; linarith)] at h3
      exact ⟨e, h3⟩
    · exact ⟨by rw [hx, h1]; linarith, by rw [hy, h1],
        by rw [h1, ← hy, hlh (by rw [hx, hy]; linarith)]; exact h2⟩
  have hR1 : ∀ {x y : ℂ}, x.re = (q j).re → y.re = (q j).re + ρ → rightValue q l g x y = 1 := by
    intro x y hx hy
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    exact if_neg fun h => hright i ⟨hx ▸ h.1, hy ▸ h.2.1⟩
  have c01 : c x0 x1 = 1 := by
    simp only [c, planeValue, a0, a1]
    rw [if_neg (by linarith), hR1 a1 a0, inv_one]
  have c30 : c x3 x0 = 1 := by
    simp only [c, planeValue, a0, a3]
    rw [if_pos (by linarith), hR1 a3 a0]
  have c12 : c x1 x2 = (rightValue q l g x2 x1)⁻¹ := by
    simp only [c, planeValue, a1, a2]
    rw [if_neg (by linarith)]
  have c23 : c x2 x3 = rightValue q l g x2 x3 := by
    simp only [c, planeValue, a2, a3]
    rw [if_pos (by linarith)]
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hj
  have hj₁ : j ∉ l₁ := fun h => List.disjoint_of_nodup_append hnd h (by simp)
  have hj₂ : j ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  set F : Fin k → G := fun i => if (q i).re = (q j).re ∧ (q j).im < (q i).im then g i else 1
  have hF : ∀ y, y = x1 ∨ y = x3 → ∀ i, i ≠ j →
      (if (q i).re = (q j).re ∧ y.im < (q i).im then g i else 1) = F i := by
    intro y hy i hi
    refine if_congr (and_congr_right fun h => ?_) rfl rfl
    rcases hsmall i hi with ⟨-, h'⟩ | h'
    swap
    · rw [h, sub_self, abs_zero] at h'
      linarith
    rcases hy with rfl | rfl
    · rw [b1]
      rcases lt_abs.1 h' with h'' | h'' <;> constructor <;> intro <;> linarith
    · rw [b3]
      rcases lt_abs.1 h' with h'' | h'' <;> constructor <;> intro <;> linarith
  have hprod : ∀ y, y = x1 ∨ y = x3 → y.re = (q j).re →
      rightValue q (l₁ ++ j :: l₂) g x2 y = (l₁.map F).prod *
        ((if y.im < (q j).im then g j else 1) * (l₂.map F).prod) := by
    intro y hy hyre
    rw [hR a2 hyre, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      List.map_congr_left fun i hi => hF y hy i fun e => hj₁ (e ▸ hi),
      List.map_congr_left fun i hi => hF y hy i fun e => hj₂ (e ▸ hi)]
    simp
  have hfull : Ψ 0 (2 * Real.pi) = (l₂.map F).prod⁻¹ * g j * (l₂.map F).prod := by
    have q0 := hquarter 0
    have q1 := hquarter (Real.pi / 2)
    have q2 := hquarter (2 * (Real.pi / 2))
    have q3 := hquarter (3 * (Real.pi / 2))
    rw [zero_add] at q0
    rw [show Real.pi / 2 + Real.pi / 2 = 2 * (Real.pi / 2) by ring] at q1
    rw [show 2 * (Real.pi / 2) + Real.pi / 2 = 3 * (Real.pi / 2) by ring] at q2
    rw [show 3 * (Real.pi / 2) + Real.pi / 2 = 2 * Real.pi by ring] at q3
    have e4 : E (2 * Real.pi) = x0 := by
      simp only [x0]
      rw [← circlePoint_add_two_pi _ _ 0, zero_add]
    rw [hmul 0 (Real.pi / 2), hmul (Real.pi / 2) (2 * (Real.pi / 2)),
      hmul (2 * (Real.pi / 2)) (3 * (Real.pi / 2)), q0, q1, q2, q3, e4]
    change c x0 x1 * (c x1 x2 * (c x2 x3 * c x3 x0)) = _
    rw [c01, c30, c12, c23, hprod x1 (Or.inl rfl) a1, hprod x3 (Or.inr rfl) a3, b1, b3,
      if_neg (by linarith), if_pos (by linarith)]
    group
  refine ⟨Ψ α 0 * (l₂.map F).prod⁻¹, ?_⟩
  have hinv : Ψ (0 + 2 * Real.pi) (α + 2 * Real.pi) = (Ψ α 0)⁻¹ := by
    rw [hper, eq_inv_iff_mul_eq_one, ← hmul]
    exact hcoc.of_forall_eq_const (hE 0) _ fun t => by
      simp [realPath]
  rw [zero_add] at hinv
  show Ψ α (α + 2 * Real.pi) = _
  rw [hmul α 0, hmul 0 (2 * Real.pi), hfull, hinv]
  group

/-- **The reduced free group is read in the punctured disc.**  For a list of all punctures by
increasing abscissa, the plane connection with the generators gives a homomorphism of the
fundamental group, and a word whose meridian loop it sends to `1` is trivial in the reduced free
group. -/
theorem exists_planeHom {b : puncturedDisc q} (hl : l.Pairwise fun i j => (q i).re ≤ (q j).re)
    (hnd : l.Nodup) (hall : ∀ j, j ∈ l) :
    ∃ Φ : (FundamentalGroup (puncturedDisc q) b)ᵐᵒᵖ →* ReducedFreeGroup (Fin k),
      (∀ γ : Path b b, Φ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
        = pathValue (planeValue q l fun i => ReducedFreeGroup.mk _ (FreeGroup.of i)) _ _
          (γ.map continuous_subtype_val)) ∧
      ∀ (a : Fin k → C(I, ℂ)) (e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc q) b)ᵐᵒᵖ),
        IsArcSystem q b a → IsMeridianHom a e →
        ∀ w, Φ (e w) = 1 ↔ ReducedFreeGroup.mk _ w = 1 := by
  classical
  set g : Fin k → ReducedFreeGroup (Fin k) := fun i => ReducedFreeGroup.mk _ (FreeGroup.of i)
  set c := planeValue q l g
  have hU := isOpen_compl_punctures q
  have hcoc := (isFlatOn_compl_punctures (g := g) hl).isCocycleOn_pathValue hU
  have hmem : ∀ z : puncturedDisc q, (z : ℂ) ∈ (range q)ᶜ := fun z => z.2.2
  let f : Path.Homotopic.Quotient b b → ReducedFreeGroup (Fin k) :=
    Quotient.lift (fun γ : Path b b => pathValue c _ _ (γ.map continuous_subtype_val))
      fun γ γ' h => hcoc.2 _ _ (fun t => hmem (γ t)) (fun t => hmem (γ' t)) <|
        Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
          (h.map ⟨fun z : puncturedDisc q => (⟨z, hmem z⟩ : ((range q)ᶜ : Set ℂ)),
            continuous_subtype_val.subtype_mk _⟩)
  have htrans : ∀ γ γ' : Path b b, f (Path.Homotopic.Quotient.mk (γ.trans γ')) =
      f (Path.Homotopic.Quotient.mk γ) * f (Path.Homotopic.Quotient.mk γ') := fun γ γ' => by
    show pathValue c _ _ ((γ.trans γ').map continuous_subtype_val) = _
    rw [Path.map_trans]
    exact hcoc.1 _ _ (fun t => hmem (γ t)) fun t => hmem (γ' t)
  let Φ : (FundamentalGroup (puncturedDisc q) b)ᵐᵒᵖ →* ReducedFreeGroup (Fin k) :=
    MonoidHom.mk' (fun x => f (FundamentalGroup.toPath x.unop)) fun x y => by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x.unop)
      obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
      rw [← hγ, ← hγ', ← htrans, MulOpposite.unop_mul, Path.Homotopic.Quotient.mk_trans, hγ, hγ']
      rfl
  refine ⟨Φ, fun γ => rfl, fun a e ha he => ?_⟩
  have hconj : ∀ j, ∃ u, Φ (e (FreeGroup.of j)) = u * g j * u⁻¹ := by
    intro j
    have hqj : ‖q j‖ < 1 := (ha.2.1 j).2 ▸ ha.2.2.2.1 j 1 one_ne_zero
    have hne : ∀ i, i ≠ j → q i ≠ q j := fun i hi e' =>
      hi (ha.2.2.2.2.2 j i 1 ((ha.2.1 j).2.trans e'.symm))
    have hbj : 0 < ‖(b : ℂ) - q j‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun e' => b.2.2 ⟨j, e'.symm⟩)
    obtain ⟨ρ, ⟨h1, h2, h3⟩, hρ⟩ : ∃ ρ : ℝ, (ρ < 1 - ‖q j‖ ∧ ρ < ‖(b : ℂ) - q j‖ ∧
        ∀ i, i ≠ j → (((q i).re = (q j).re ∧ ρ < |(q i).im - (q j).im|) ∨
          ρ < |(q i).re - (q j).re|)) ∧ ρ ∈ Ioi 0 := by
      refine ((((eventually_lt_nhds (sub_pos.2 hqj)).filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds hbj).filter_mono nhdsWithin_le_nhds).and
          (eventually_all.2 fun i => ?_))).and eventually_mem_nhdsWithin).exists
      by_cases hi : i = j
      · exact Eventually.of_forall fun _ h => absurd hi h
      by_cases hre : (q i).re = (q j).re
      · have : 0 < |(q i).im - (q j).im| := abs_pos.2 (sub_ne_zero.2 fun h =>
          hne i hi (Complex.ext hre h))
        exact ((eventually_lt_nhds this).filter_mono nhdsWithin_le_nhds).mono
          fun ρ h _ => Or.inl ⟨hre, h⟩
      · have : 0 < |(q i).re - (q j).re| := abs_pos.2 (sub_ne_zero.2 hre)
        exact ((eventually_lt_nhds this).filter_mono nhdsWithin_le_nhds).mono
          fun ρ h _ => Or.inr h
    have hρ' : (0 : ℝ) < ρ := hρ
    obtain ⟨τ, hτ, hτρ⟩ := Plane.exists_isMeridianAt_norm ha j hρ'
      (closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith))
      (fun i hi h => by
        rw [mem_closedBall, Complex.dist_eq] at h
        rcases h3 i hi with ⟨-, h'⟩ | h'
        · rw [← Complex.sub_im] at h'
          linarith [Complex.abs_im_le_norm (q i - q j)]
        · rw [← Complex.sub_re] at h'
          linarith [Complex.abs_re_le_norm (q i - q j)]) h2.le
    choose τ' hτ' using Plane.exists_isMeridianAt ha
    set τs := Function.update τ' j τ
    have hτs : ∀ i, Plane.IsMeridianAt q (a i) i (τs i) := fun i => by
      by_cases hi : i = j
      · subst hi; simpa [τs] using hτ
      · simpa [τs, hi] using hτ' i
    set γ := Plane.meridianPath (a j) (q j) τ (ha.2.1 j).1
    have hγ : ∀ t, γ t ∈ (range q)ᶜ := fun t => (hτ.mem ha t).2
    have hval : Φ (e (FreeGroup.of j)) = pathValue c _ _ γ := by
      rw [(Plane.isMeridianHom_iff ha hτs).1 he j]
      refine (VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => ?_)
      show (Plane.meridianPath (a j) (q j) (τs j) (ha.2.1 j).1 t : ℂ) = γ t
      simp [τs, γ]
    obtain ⟨u, hu⟩ := exists_circle_value (g := g) hl hnd (hall j) hρ' h3
      (a j τ - q j).arg
    let t₁ : I := ⟨1 / 3, by norm_num, by norm_num⟩
    let t₂ : I := ⟨2 / 3, by norm_num, by norm_num⟩
    have h12 : t₁ ≤ t₂ := Subtype.coe_le_coe.1 (by norm_num [t₁, t₂])
    -- the arc there and back
    set u₁ := pathValue c _ _ (γ.subpath 0 t₁)
    have hback : pathValue c _ _ (γ.subpath t₂ 1) = u₁⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      let A : C(I, ℂ) := ⟨γ.subpath 0 t₁, (γ.subpath 0 t₁).continuous⟩
      have hA : ∀ z, A z ∈ (range q)ᶜ := fun z => hγ _
      have e1 : pathValue c _ _ (γ.subpath t₂ 1) =
          pathValue c _ _ ((straightPath 1 0).map A.continuous) := by
        refine VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => ?_
        show meridianCurve (a j) (q j) τ (Icc.convexComb t₂ 1 t : I) =
          meridianCurve (a j) (q j) τ (Icc.convexComb 0 t₁ (Icc.convexComb 1 0 t) : I)
        simp only [Icc.coe_convexComb, t₁, t₂, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero,
          add_zero, zero_add]
        have := t.2.1
        have := t.2.2
        rcases t.2.1.eq_or_lt with ht0 | ht0
        · rw [← ht0]
          norm_num [meridianCurve, projIcc_of_mem, τ.2]
        · rw [meridianCurve, if_neg (show ¬(1 - (t : ℝ)) * (2 / 3) + t ≤ 1 / 3 by linarith),
            if_neg (show ¬(1 - (t : ℝ)) * (2 / 3) + t ≤ 2 / 3 by linarith),
            meridianCurve, if_pos (show (1 - (t : ℝ)) * (1 / 3) ≤ 1 / 3 by linarith)]
          congr 2
          ring
      have e2 : u₁ = pathValue c _ _ ((straightPath 0 1).map A.continuous) := by
        refine VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => ?_
        show γ _ = γ (Icc.convexComb 0 t₁ (Icc.convexComb 0 1 t))
        rw [Icc.convexComb_zero_one]
      have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
      rw [e1, e2, ← hcoc.map_trans A hA]
      exact (hcoc.map_eq A hA _ (straightPath 1 1)).trans
        (hcoc.of_forall_eq_const (hA 1) _ fun t => by simp)
    have hmid : pathValue c _ _ (γ.subpath t₁ t₂) = u * g j * u⁻¹ := by
      rw [← hu]
      refine VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => ?_
      show meridianCurve (a j) (q j) τ (Icc.convexComb t₁ t₂ t : I) = _
      simp only [Icc.coe_convexComb, t₁, t₂]
      have h0 := t.2.1
      have h1' := t.2.2
      have epolar := Complex.norm_mul_exp_arg_mul_I (a j τ - q j)
      rw [hτρ] at epolar
      have main : q j + (a j τ - q j) * Circle.exp (2 * Real.pi * t) =
          circlePoint (q j) ρ ((1 - (t : ℝ)) * (a j τ - q j).arg +
            t * ((a j τ - q j).arg + 2 * Real.pi)) := by
        rw [show (1 - (t : ℝ)) * (a j τ - q j).arg + t * ((a j τ - q j).arg + 2 * Real.pi) =
          (a j τ - q j).arg + 2 * Real.pi * t by ring]
        conv_lhs => rw [← epolar]
        simp [circlePoint, Circle.coe_exp, mul_assoc, ← Complex.exp_add, add_mul]
      have hrhs : ((realPath (a j τ - q j).arg ((a j τ - q j).arg + 2 * Real.pi)).map
          (circlePoint (q j) ρ).continuous) t = circlePoint (q j) ρ
            ((1 - (t : ℝ)) * (a j τ - q j).arg + t * ((a j τ - q j).arg + 2 * Real.pi)) := by
        simp [realPath, Path.segment_apply, AffineMap.lineMap_apply_module]
      rw [hrhs, ← main, meridianCurve]
      split_ifs with ha' hb'
      · have ht0 : (t : ℝ) = 0 := by linarith
        rw [ht0]
        norm_num [projIcc_of_mem, τ.2]
      · rw [show 2 * Real.pi * (3 * ((1 - (t : ℝ)) * (1 / 3) + t * (2 / 3)) - 1) =
          2 * Real.pi * t by ring]
      · exact absurd (by linarith) hb'
    refine ⟨u₁ * u, ?_⟩
    rw [hval]
    have e0 : pathValue c _ _ γ = pathValue c _ _ (γ.subpath 0 1) :=
      VanKampen.congr_of_forall_eq (pathValue c) _ _ fun t => by
        show γ t = γ (Icc.convexComb 0 1 t)
        rw [Icc.convexComb_zero_one]
    rw [e0, hcoc.subpath_mul γ nonneg' le_one' (fun x _ => hγ x) (r := t₁),
      hcoc.subpath_mul γ h12 le_one' (fun x _ => hγ x), hback, hmid]
    simp only [u₁, c]
    group
  choose u hu using hconj
  choose h hh using fun j => ReducedFreeGroup.exists_mk_eq (u j)
  have hmem : ∀ j, Φ (e (FreeGroup.of j)) ∈ FreeGroup.reducedNormal j := fun j =>
    hu j ▸ (FreeGroup.reducedNormal_normal j).conj_mem _ (FreeGroup.mk_of_mem_reducedNormal j) (u j)
  intro w
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  swap
  · have hlift : Φ (e w) = ReducedFreeGroup.lift (fun j => Φ (e (FreeGroup.of j)))
        (fun j x => FreeGroup.reducedNormal_commute (hmem j)
          ((FreeGroup.reducedNormal_normal j).conj_mem _ (hmem j) _)) (ReducedFreeGroup.mk _ w) := by
      rw [ReducedFreeGroup.lift_mk]
      exact DFunLike.congr_fun (FreeGroup.ext_hom (Φ.comp e) (FreeGroup.lift _)
        fun j => FreeGroup.lift_apply_of.symm) w
    rw [hlift, hw, map_one]
  refine ReducedFreeGroup.mk_eq_one_of_lift_conj h ?_
  have hcomp : Φ.comp e = (ReducedFreeGroup.mk _).comp
      (FreeGroup.lift fun x => h x * FreeGroup.of x * (h x)⁻¹) :=
    FreeGroup.ext_hom _ _ fun j => by
      simp [hu j, hh j, g]
  exact (DFunLike.congr_fun hcomp w).symm.trans hw

end LinkHomotopy

end
