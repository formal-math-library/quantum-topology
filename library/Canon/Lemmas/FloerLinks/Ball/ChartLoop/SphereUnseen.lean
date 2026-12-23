/-
Values that forget loops of poles do not see the point at infinity.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.PoleLoops
import Canon.Lemmas.FloerLinks.Ball.TrackInverse

/-!
# Blindness to the point at infinity

An isotopy of isotopies in the sphere is cut by a fine grid into cells, each with a pole off the
links over it.  Seen from these poles the cells give commutative squares, and changes of pole on
the common sides commute with the motions, so two opposite sides of the whole square have one
value.  Hence values that forget loops of poles do not see the point at infinity.

## Main results

* `FloerLinks.Ball.segTo_comp_of_grid`: the boundary of a square of links of the sphere;
* `FloerLinks.Ball.sphereBlind_of_forgetsPoleLoops`.
-/

open scoped Manifold ContDiff Topology
open Knot Metric Set CategoryTheory Filter

noncomputable section

namespace FloerLinks.Ball

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}

/-- The view from the pole itself is the link of space of a link of the sphere. -/
theorem isView_zero_iff {L : Link (𝓡 3) S₃ n} {M : Link (𝓡 3) E₃ n} :
    Lasagna.IsView L 0 M ↔ M.toSphere = L := by
  have h : L.rotate (Lasagna.poleTurn 0).symm = L := Link.ext fun i t => Subtype.ext <| by
    rw [Link.coe_rotate_apply, Lasagna.poleTurn_zero]
    rfl
  rw [Lasagna.IsView, h]

/-- An isotopy has the value of the segment of its family followed by rest. -/
theorem map_eq_segTo_comp_atRest {M M' : Link (𝓡 3) E₃ n} (f : Link.Isotopy M M')
    (hQ : Link.IsLinkFamily f.toFun) (h₀ : f.toFun 0 = M) :
    Ψ.map f = Ψ.segTo hQ 0 1 h₀ rfl ≫
      Ψ.map (Link.Isotopy.atRest f.isReparametrization') := by
  rw [Link.IsotopyFunctor.segTo_eq_map, ← Ψ.map_trans]
  obtain ⟨ε, θ, hε, hε2, hθ, hθ0, hθ1, hθf⟩ := exists_stopped f
  refine Ψ.map_eq (Link.Isotopy.isIsotopic_of_paths hQ (a := 0) (b := 1)
    (η := min (ε / 3) (1 / 6)) (by positivity) (w := θ)
    (w' := fun t => 0 + Link.Isotopy.profile (2 * t) • ((1 : ℝ) - 0)) hθ
    (contDiff_const.add ((Link.Isotopy.contDiff_profile.comp
      (contDiff_const.mul contDiff_id)).smul contDiff_const))
    (fun t ht => hθ0 t (ht.trans (min_le_left _ _)))
    (fun t ht => by
      have := min_le_right (ε / 3) (1 / 6 : ℝ)
      simp [Link.Isotopy.profile_of_le (t := 2 * t) (by linarith)])
    (fun t ht => hθ1 t ((sub_le_sub (by norm_num) (min_le_left (ε / 3) (1 / 6 : ℝ))).trans ht))
    (fun t ht => by
      have := min_le_right (ε / 3) (1 / 6 : ℝ)
      simp [Link.Isotopy.profile_of_ge (t := 2 * t) (by linarith)])
    (fun t => (hθf t).symm) ?_)
  exact Link.Isotopy.trans_toFun_eq (Link.Isotopy.alongTo_apply_one _ _ _) (fun t _ => rfl)
    fun t ht => by simp [Link.Isotopy.profile_of_ge (t := 2 * t) (by linarith)]

/-- Moving a link through reparametrisations of one link is not seen. -/
theorem segTo_comp_atRest {A : ℝ → Link (𝓡 3) E₃ n} (hA : Link.IsLinkFamily A)
    {M' : Link (𝓡 3) E₃ n} (h : ∀ u, M'.IsReparametrization (A u)) :
    Ψ.segTo hA 0 1 rfl rfl ≫ Ψ.map (Link.Isotopy.atRest (h 1)) =
      Ψ.map (Link.Isotopy.atRest (h 0)) := by
  rw [Link.IsotopyFunctor.segTo_eq_map, ← Ψ.map_trans]
  have h0 : ∀ t : ℝ, t < 1 / 6 → Link.Isotopy.profile (2 * t) = 0 := fun t ht =>
    Link.Isotopy.profile_of_le (by linarith)
  have h1 : ∀ t : ℝ, 1 / 2 ≤ t → Link.Isotopy.profile (2 * t) = 1 := fun t ht =>
    Link.Isotopy.profile_of_ge (by linarith)
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * Link.Isotopy.profile (2 * q.2) :=
    (contDiff_const.sub contDiff_fst).mul
      (Link.Isotopy.contDiff_profile.comp (contDiff_const.mul contDiff_snd))
  refine Ψ.map_eq ⟨fun u => ⟨fun t => A ((1 - u) * Link.Isotopy.profile (2 * t)),
    fun i => (hA.comp (hc.comp (contDiff_const.prodMk contDiff_id))) i,
    ⟨1 / 6, by norm_num, fun t ht => by simp [h0 t ht]⟩,
    ⟨1 / 2, by norm_num, fun t ht => by rw [h1 t (le_trans (by norm_num) ht.le), h1 1
        (by norm_num)]⟩,
    h _⟩, Link.Isotopy.eq_of_toFun_eq ?_, Link.Isotopy.eq_of_toFun_eq ?_, fun i => ?_⟩
  · funext t
    exact (Link.Isotopy.trans_toFun_eq (Link.Isotopy.alongTo_apply_one _ _ _)
      (W := fun t => (1 - 0) * Link.Isotopy.profile (2 * t))
      (fun t _ => by simp [Link.Isotopy.alongTo_apply])
      (fun t ht => by simp [h1 t ht.le]) t).symm
  · funext t
    simp
  · exact (hA i).comp ((hc.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- A segment with renamed ends has the same value. -/
theorem segTo_ends {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : P → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q) {a a' b b' : P} (ea : a = a')
    (eb : b = b') {M M' : Link (𝓡 3) E₃ n} (ha : Q a = M) (hb : Q b = M') (ha' : Q a' = M)
    (hb' : Q b' = M') : Ψ.segTo hQ a b ha hb = Ψ.segTo hQ a' b' ha' hb' := by
  subst ea eb
  rfl

/-- Two commuting squares side by side. -/
theorem comp_beside {X X' Y Y' Z Z' : C} {u : X ⟶ X'} {a : X ⟶ Y} {a' : X' ⟶ Y'} {v : Y ⟶ Y'}
    {b : Y ⟶ Z} {b' : Y' ⟶ Z'} {w : Z ⟶ Z'} (h : u ≫ a' = a ≫ v) (h' : v ≫ b' = b ≫ w) :
    u ≫ a' ≫ b' = (a ≫ b) ≫ w := by
  rw [reassoc_of% h, h', Category.assoc]

/-- A commuting square between a triangle and a second square. -/
theorem comp_glue {X P P' Q Q' Y Y' : C} {a : X ⟶ P} {a' : X ⟶ P'} {r : P ⟶ Q} {r' : P' ⟶ Q'}
    {b : Q ⟶ Y} {b' : Q' ⟶ Y'} {s : Y ⟶ Y'} {u : P ⟶ P'} {v : Q ⟶ Q'} (h : u ≫ r' = r ≫ v)
    (h' : v ≫ b' = b ≫ s) (h'' : a ≫ u = a') : (a ≫ r ≫ b) ≫ s = a' ≫ r' ≫ b' := by
  subst h''
  simp only [Category.assoc]
  rw [← h', ← reassoc_of% h]

variable (hΨ : ForgetsPoleLoops Ψ)

include hΨ

/-- A change of pole, a motion and a change of pole are the motion seen from the first pole and
one change of pole. -/
theorem ForgetsPoleLoops.changeView_corner {U : ℝ → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U)
    {a b c : E₃} {A B : ℝ → Link (𝓡 3) E₃ n} (hA : Link.IsLinkFamily A)
    (hB : Link.IsLinkFamily B) (va : ∀ u, Lasagna.IsView (U u) a (A u))
    (vb : ∀ u, Lasagna.IsView (U u) b (B u)) {M M' N N' N'' : Link (𝓡 3) E₃ n} (hM : A 0 = M)
    (hM' : A 1 = M') (hN : B 0 = N) (hN' : B 1 = N') {L₀ L₁ : Link (𝓡 3) S₃ n} (e₀ : U 0 = L₀)
    (e₁ : U 1 = L₁) (h : Lasagna.IsView L₀ a M) (h' : Lasagna.IsView L₁ a M')
    (k : Lasagna.IsView L₀ b N) (k' : Lasagna.IsView L₁ b N') (l : Lasagna.IsView L₁ c N'') :
    Lasagna.changeView Ψ h k ≫ Ψ.segTo hB 0 1 hN hN' ≫ Lasagna.changeView Ψ k' l =
      Ψ.segTo hA 0 1 hM hM' ≫ Lasagna.changeView Ψ h' l := by
  rw [← Category.assoc, hΨ.changeView_comp_segTo hU hA hB va vb hM hM' hN hN' e₀ e₁ h h' k k',
    Category.assoc, hΨ.changeView_comp]

/-- A segment followed by the change to a view from the same pole is that segment. -/
theorem ForgetsPoleLoops.segTo_comp_changeView {L : Link (𝓡 3) S₃ n} {c : E₃}
    {Q : ℝ → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q) {a b : ℝ} {M N : Link (𝓡 3) E₃ n}
    (ha : Q a = M) (h : Lasagna.IsView L c (Q b)) (h' : Lasagna.IsView L c N) :
    Ψ.segTo hQ a b ha rfl ≫ Lasagna.changeView Ψ h h' = Ψ.segTo hQ a b ha (h.unique h') := by
  obtain rfl := h.unique h'
  rw [hΨ.changeView_self, Category.comp_id]

/-- **The boundary of a square of links of the sphere.**  One side does not move, and the other
three have views from the pole itself. -/
theorem ForgetsPoleLoops.segTo_comp_of_grid {U : ℝ × ℝ → Link (𝓡 3) S₃ n}
    (hU : Link.IsLinkFamily U) (m : ℕ) (c : ℕ → ℕ → E₃)
    (hoff : ∀ j k : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ i t,
      U (((j : ℝ) + x) / (m + 1), ((k : ℝ) + y) / (m + 1)) i t ≠ Lasagna.turnedPole (c j k))
    {F₀ F₁ A : ℝ → Link (𝓡 3) E₃ n} (hF₀ : Link.IsLinkFamily F₀) (hF₁ : Link.IsLinkFamily F₁)
    (hA : Link.IsLinkFamily A) (vF₀ : ∀ t, Lasagna.IsView (U (0, t)) 0 (F₀ t))
    (vF₁ : ∀ t, Lasagna.IsView (U (1, t)) 0 (F₁ t))
    (vA : ∀ s, Lasagna.IsView (U (s, 1)) 0 (A s)) {M : Link (𝓡 3) E₃ n}
    (vM : ∀ s, Lasagna.IsView (U (s, 0)) 0 M) {A₀ A₁ : Link (𝓡 3) E₃ n} (a₀ : F₀ 0 = M)
    (a₁ : F₁ 0 = M) (b₀ : F₀ 1 = A₀) (b₁ : F₁ 1 = A₁) (c₀ : A 0 = A₀) (c₁ : A 1 = A₁) :
    Ψ.segTo hF₀ 0 1 a₀ b₀ ≫ Ψ.segTo hA 0 1 c₀ c₁ = Ψ.segTo hF₁ 0 1 a₁ b₁ := by
  subst b₀ b₁
  set ρ : ℝ → ℝ := Real.smoothTransition with hρ
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hρ0 : ρ 0 = 0 := Real.smoothTransition.zero
  have hρ1 : ρ 1 = 1 := Real.smoothTransition.one
  set w : ℝ := (m : ℝ) + 1 with hw
  have hw0 : w ≠ 0 := by positivity
  let T : ℕ → ℝ := fun j => j / w
  have hTN : T (m + 1) = 1 := by simp only [T]; push_cast; rw [← hw, div_self hw0]
  have hT0 : T 0 = 0 := by simp [T]
  let ψ : ℕ → ℝ → ℝ := fun j x => ((j : ℝ) + ρ x) / w
  have hψ : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j => (contDiff_const.add hρs).div_const w
  have hψ0 : ∀ j, ψ j 0 = T j := fun j => by simp [ψ, T, hρ0]
  have hψ1 : ∀ j, ψ j 1 = T (j + 1) := fun j => by simp [ψ, T, hρ1]
  -- the cells seen from their poles
  choose Q hQ vQ using fun j k : ℕ => Lasagna.exists_view_family
    (U := fun p : ℝ × ℝ => U (ψ j p.1, ψ k p.2))
    (hU.comp (φ := fun p : ℝ × ℝ => (ψ j p.1, ψ k p.2))
      (((hψ j).comp contDiff_fst).prodMk ((hψ k).comp contDiff_snd)))
    (γ := fun _ => c j k) contDiff_const fun p i t =>
      hoff j k _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ i t
  let V : ℕ → ℕ → Link (𝓡 3) E₃ n := fun j k => Q j k (0, 0)
  have vV : ∀ j k, Lasagna.IsView (U (T j, T k)) (c j k) (V j k) := fun j k => by
    simpa only [hψ0] using vQ j k (0, 0)
  have v01 : ∀ j k, Lasagna.IsView (U (T j, T (k + 1))) (c j k) (Q j k (0, 1)) := fun j k => by
    simpa only [hψ0, hψ1] using vQ j k (0, 1)
  have v10 : ∀ j k, Lasagna.IsView (U (T (j + 1), T k)) (c j k) (Q j k (1, 0)) := fun j k => by
    simpa only [hψ0, hψ1] using vQ j k (1, 0)
  have v11 : ∀ j k, Lasagna.IsView (U (T (j + 1), T (k + 1))) (c j k) (Q j k (1, 1)) :=
    fun j k => by simpa only [hψ1] using vQ j k (1, 1)
  have hx : ∀ y : ℝ, ContDiff ℝ ∞ fun x : ℝ => (x, y) := fun y =>
    contDiff_id.prodMk contDiff_const
  have hy : ∀ x : ℝ, ContDiff ℝ ∞ fun y : ℝ => (x, y) := fun x =>
    contDiff_const.prodMk contDiff_id
  have hUx : ∀ j (s : ℝ), Link.IsLinkFamily fun x => U (ψ j x, s) := fun j s =>
    hU.comp (φ := fun x => (ψ j x, s)) ((hψ j).prodMk contDiff_const)
  have hUy : ∀ (s : ℝ) k, Link.IsLinkFamily fun y => U (s, ψ k y) := fun s k =>
    hU.comp (φ := fun y => (s, ψ k y)) (contDiff_const.prodMk (hψ k))
  let hh : ∀ j k, Ψ.obj (V j k) ⟶ Ψ.obj (V j (k + 1)) := fun j k =>
    Ψ.segTo ((hQ j k).comp (hy 0)) 0 1 rfl rfl ≫ Lasagna.changeView Ψ (v01 j k) (vV j (k + 1))
  let vv : ∀ j k, Ψ.obj (V j k) ⟶ Ψ.obj (V (j + 1) k) := fun j k =>
    Ψ.segTo ((hQ j k).comp (hx 0)) 0 1 rfl rfl ≫ Lasagna.changeView Ψ (v10 j k) (vV (j + 1) k)
  have square : ∀ j k, vv j k ≫ hh (j + 1) k = hh j k ≫ vv j (k + 1) := fun j k => by
    simp only [vv, hh, Category.assoc]
    rw [hΨ.changeView_corner (L₀ := U (T (j + 1), T k)) (L₁ := U (T (j + 1), T (k + 1)))
        (hUy (T (j + 1)) k) ((hQ j k).comp (hy 1))
        ((hQ (j + 1) k).comp (hy 0)) (fun y => by simpa only [hψ1] using vQ j k (1, y))
        (fun y => by simpa only [hψ0] using vQ (j + 1) k (0, y)) rfl rfl rfl rfl
        (by rw [hψ0]) (by rw [hψ1]) (v10 j k) (v11 j k) (vV (j + 1) k) (v01 (j + 1) k)
        (vV (j + 1) (k + 1)),
      hΨ.changeView_corner (L₀ := U (T j, T (k + 1))) (L₁ := U (T (j + 1), T (k + 1)))
        (hUx j (T (k + 1))) ((hQ j k).comp (hx 1))
        ((hQ j (k + 1)).comp (hx 0)) (fun x => by simpa only [hψ1] using vQ j k (x, 1))
        (fun x => by simpa only [hψ0] using vQ j (k + 1) (x, 0)) rfl rfl rfl rfl
        (by rw [hψ0]) (by rw [hψ1]) (v01 j k) (v11 j k) (vV j (k + 1)) (v10 j (k + 1))
        (vV (j + 1) (k + 1)),
      segTo_reparam (Ψ := Ψ) (hQ j k) ((hQ j k).comp (hx 0)) (hx 0) (fun _ => rfl) rfl rfl rfl rfl,
      segTo_reparam (Ψ := Ψ) (hQ j k) ((hQ j k).comp (hy 1)) (hy 1) (fun _ => rfl) rfl rfl rfl rfl,
      segTo_reparam (Ψ := Ψ) (hQ j k) ((hQ j k).comp (hy 0)) (hy 0) (fun _ => rfl) rfl rfl rfl rfl,
      segTo_reparam (Ψ := Ψ) (hQ j k) ((hQ j k).comp (hx 1)) (hx 1) (fun _ => rfl) rfl rfl rfl rfl,
      ← Category.assoc, Ψ.segTo_comp, ← Category.assoc, Ψ.segTo_comp]
  let R : ∀ j k, Ψ.obj (V j 0) ⟶ Ψ.obj (V j k) := fun j k =>
    Nat.rec (motive := fun k => Ψ.obj (V j 0) ⟶ Ψ.obj (V j k)) (𝟙 _) (fun k r => r ≫ hh j k) k
  have rows : ∀ j k, vv j 0 ≫ R (j + 1) k = R j k ≫ vv j k := by
    intro j k
    induction k with
    | zero => simp [R]
    | succ k ih => exact comp_beside ih (square j k)
  -- a row along which the pole itself is off
  have zero : ∀ (j : ℕ) (F : ℝ → Link (𝓡 3) E₃ n) (hF : Link.IsLinkFamily F)
      (vF : ∀ t, Lasagna.IsView (U (T j, t)) 0 (F t)) (k : ℕ),
      Lasagna.changeView Ψ (vF (T 0)) (vV j 0) ≫ R j k =
        Ψ.segTo hF (T 0) (T k) rfl rfl ≫ Lasagna.changeView Ψ (vF (T k)) (vV j k) := by
    intro j F hF vF k
    induction k with
    | zero =>
      show _ ≫ 𝟙 (Ψ.obj (V j 0)) = _
      rw [Category.comp_id, Ψ.segTo_self, Category.id_comp]
    | succ k ih =>
      show _ ≫ R j k ≫ hh j k = _
      rw [← Category.assoc, ih,
        ← Ψ.segTo_comp hF (a := T 0) (b := T k) (c := T (k + 1)) rfl rfl rfl,
        Category.assoc, Category.assoc,
        ← segTo_reparam (Ψ := Ψ) hF (hF.comp (hψ k)) (hψ k) (fun _ => rfl) (hψ0 k) (hψ1 k)
          rfl rfl (congrArg F (hψ0 k)) (congrArg F (hψ1 k))]
      congr 1
      exact hΨ.changeView_corner (hUy (T j) k) (hF.comp (hψ k)) ((hQ j k).comp (hy 0))
        (fun y => vF (ψ k y)) (fun y => by simpa only [hψ0] using vQ j k (0, y)) _ _ rfl rfl
        (by rw [hψ0]) (by rw [hψ1]) (vF (T k)) (vF (T (k + 1))) (vV j k) (v01 j k)
        (vV j (k + 1))
  -- the two outer columns
  have vM' : ∀ j, Lasagna.IsView (U (T j, T 0)) 0 M := fun j => hT0.symm ▸ vM _
  have vA' : ∀ j, Lasagna.IsView (U (T j, T (m + 1))) 0 (A (T j)) := fun j => hTN.symm ▸ vA _
  have left : ∀ j, Lasagna.changeView Ψ (vM' j) (vV j 0) ≫ vv j 0 =
      Lasagna.changeView Ψ (vM' (j + 1)) (vV (j + 1) 0) := fun j => by
    have hc : Link.IsLinkFamily fun _ : ℝ => M := fun i => (M.contMDiff i).comp contMDiff_snd
    refine (hΨ.changeView_corner (hUx j (T 0)) hc ((hQ j 0).comp (hx 0))
      (fun x => hT0.symm ▸ vM _) (fun x => by simpa only [hψ0] using vQ j 0 (x, 0)) rfl rfl rfl rfl
      (by rw [hψ0]) (by rw [hψ1]) (vM' j) (vM' (j + 1)) (vV j 0) (v10 j 0)
      (vV (j + 1) 0)).trans ?_
    rw [Ψ.segTo_const hc fun _ => rfl, Category.id_comp]
  have right : ∀ j, vv j (m + 1) ≫ Lasagna.changeView Ψ (vV (j + 1) (m + 1)) (vA' (j + 1)) =
      Lasagna.changeView Ψ (vV j (m + 1)) (vA' j) ≫ Ψ.segTo hA (T j) (T (j + 1)) rfl rfl :=
    fun j => by
      rw [← segTo_reparam (Ψ := Ψ) hA (hA.comp (hψ j)) (hψ j) (fun _ => rfl) (hψ0 j) (hψ1 j)
          rfl rfl (congrArg A (hψ0 j)) (congrArg A (hψ1 j))]
      simp only [vv, Category.assoc]
      rw [hΨ.changeView_comp]
      exact (hΨ.changeView_comp_segTo (hUx j (T (m + 1))) ((hQ j (m + 1)).comp (hx 0))
        (hA.comp (hψ j)) (fun x => by simpa only [hψ0] using vQ j (m + 1) (x, 0))
        (fun x => hTN.symm ▸ vA (ψ j x)) rfl rfl _ _
        (by rw [hψ0]) (by rw [hψ1]) (vV j (m + 1)) (v10 j (m + 1)) (vA' j) (vA' (j + 1))).symm
  let W : ∀ j, Ψ.obj M ⟶ Ψ.obj (A (T j)) := fun j =>
    Lasagna.changeView Ψ (vM' j) (vV j 0) ≫ R j (m + 1) ≫
      Lasagna.changeView Ψ (vV j (m + 1)) (vA' j)
  have step : ∀ j, W j ≫ Ψ.segTo hA (T j) (T (j + 1)) rfl rfl = W (j + 1) := fun j =>
    comp_glue (rows j (m + 1)) (right j) (left j)
  have total : ∀ j, W 0 ≫ Ψ.segTo hA (T 0) (T j) rfl rfl = W j := by
    intro j
    induction j with
    | zero => rw [Ψ.segTo_self, Category.comp_id]
    | succ j ih =>
      rw [← step j, ← ih]
      exact (congrArg (W 0 ≫ ·) (Ψ.segTo_comp hA (b := T j) rfl rfl rfl).symm).trans
        (Category.assoc _ _ _).symm
  -- the values of the first and the last row
  have row : ∀ (j : ℕ) (F : ℝ → Link (𝓡 3) E₃ n) (hF : Link.IsLinkFamily F)
      (vF : ∀ t, Lasagna.IsView (U (T j, t)) 0 (F t)) (a : F 0 = M) (b : F 1 = A (T j)),
      W j = Ψ.segTo hF 0 1 a b := by
    intro j F hF vF a b
    have e : F (T 0) = M := by rw [hT0]; exact a
    subst e
    simp only [W]
    rw [← Category.assoc, zero j F hF vF (m + 1), Category.assoc, hΨ.changeView_comp,
      hΨ.segTo_comp_changeView]
    exact segTo_ends hF hT0 hTN _ _ _ _
  have hW0 := row 0 F₀ hF₀ (fun t => hT0.symm ▸ vF₀ t) a₀ (by rw [hT0]; exact c₀.symm)
  have hW1 := row (m + 1) F₁ hF₁ (fun t => hTN.symm ▸ vF₁ t) a₁ (by rw [hTN]; exact c₁.symm)
  have h := total (m + 1)
  rw [hW0, hW1] at h
  have names : ∀ (x y : ℝ), x = 0 → y = 1 → ∀ (X Y : Link (𝓡 3) E₃ n) (e : A 0 = X) (e' : A 1 = Y)
      (p : F₀ 1 = A x) (q : F₁ 1 = A y) (p' : F₀ 1 = X) (q' : F₁ 1 = Y),
      Ψ.segTo hF₀ 0 1 a₀ p ≫ Ψ.segTo hA x y rfl rfl = Ψ.segTo hF₁ 0 1 a₁ q →
      Ψ.segTo hF₀ 0 1 a₀ p' ≫ Ψ.segTo hA 0 1 e e' = Ψ.segTo hF₁ 0 1 a₁ q' := by
    rintro _ _ rfl rfl _ _ rfl rfl p q p' q' h
    exact h
  exact names _ _ hT0 hTN _ _ c₀ c₁ _ _ rfl rfl h

/-- **Values that forget loops of poles do not see the point at infinity.** -/
theorem sphereBlind_of_forgetsPoleLoops : Lasagna.SphereBlind Ψ := by
  rintro M M' f g ⟨F, hF0, hF1, hF⟩
  set ρ : ℝ → ℝ := Real.smoothTransition with hρ
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hρ0 : ρ 0 = 0 := Real.smoothTransition.zero
  have hρ1 : ρ 1 = 1 := Real.smoothTransition.one
  have hU₀ : Link.IsLinkFamily fun p : ℝ × ℝ => (F p.1).toFun p.2 := fun i =>
    (hF i).comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  let U : ℝ × ℝ → Link (𝓡 3) S₃ n := fun p => (F (ρ p.1)).toFun (ρ p.2)
  have hU : Link.IsLinkFamily U :=
    hU₀.comp (φ := fun p : ℝ × ℝ => (ρ p.1, ρ p.2))
      ((hρs.comp contDiff_fst).prodMk (hρs.comp contDiff_snd))
  have hsph : ∀ (h : Link.Isotopy M M') t, h.toSphere.toFun t = (h.toFun t).toSphere := fun h t =>
    Lasagna.associatedSphereLink_eq _
  have start : ∀ (h : Link.Isotopy M M'), h.toFun 0 = M := fun h => by
    obtain ⟨ε, hε, he⟩ := h.start'
    exact he 0 hε
  have hUM : ∀ s, U (s, 0) = M.toSphere := fun s => by
    obtain ⟨ε, hε, he⟩ := (F (ρ s)).start'
    show (F (ρ s)).toFun (ρ 0) = _
    rw [hρ0, he 0 hε, Lasagna.associatedSphereLink_eq]
  -- the side of arrivals, in space
  have hend : ∀ s, M'.associatedSphereLink.IsReparametrization (U (s, 1)) := fun s => by
    show M'.associatedSphereLink.IsReparametrization ((F (ρ s)).toFun (ρ 1))
    rw [hρ1]
    exact (F (ρ s)).isReparametrization'
  obtain ⟨A, hA, hAe⟩ := Lasagna.exists_family_toSphere_eq
    (U := fun s => U (s, 1)) (hU.comp (φ := fun s => (s, (1 : ℝ)))
      (contDiff_id.prodMk contDiff_const)) fun s i t => by
      obtain ⟨σ, θ, hσ⟩ := hend s
      rw [(hσ i).2.2.2 t, Link.Isotopy.associatedSphereLink_coe]
      exact stereoInv_ne_spherePole _
  have hArep : ∀ s, M'.IsReparametrization (A s) := fun s => by
    obtain ⟨σ, θ, hσ⟩ := hend s
    refine ⟨σ, θ, fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.1, fun t => stereoInv_injective ?_⟩⟩
    rw [← Link.Isotopy.associatedSphereLink_coe M' (σ i), ← (hσ i).2.2.2 t, ← hAe s,
      Link.toSphere_apply]
  -- the grid
  have hcov : ∀ p : ℝ × ℝ, ∃ c, ∀ᶠ q in 𝓝 p, ∀ x ∈ ({c} : Set E₃), ∀ i t,
      U q i t ≠ Lasagna.turnedPole x := fun p => by
    obtain ⟨c, hc⟩ := Lasagna.exists_poleOff (U p) finite_empty
    exact ⟨c, eventually_poleOff hU isCompact_singleton (by rintro _ rfl; exact hc.1)⟩
  let O : E₃ → Set (ℝ × ℝ) := fun c =>
    {p | ∀ᶠ q in 𝓝 p, ∀ x ∈ ({c} : Set E₃), ∀ i t, U q i t ≠ Lasagna.turnedPole x}
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    (c := O) (fun _ => isOpen_setOfPred_eventually_nhds)
    fun p _ => mem_iUnion.2 (hcov p)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let q : ℕ → ℝ := fun j => min ((j : ℝ) / (m + 1)) 1
  choose c hc using fun j k : ℕ => hball (q j, q k)
    ⟨⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩,
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  have hclamp : ∀ x : ℝ, ρ (min x 1) = ρ x := fun x => by
    rcases le_total x 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hρ1, hρ, Real.smoothTransition.one_of_one_le h]
  have hnear : ∀ (j : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      dist (min (((j : ℝ) + x) / (m + 1)) 1) (q j) < δ := fun j x hx => by
    have h1 : (0 : ℝ) < m + 1 := by positivity
    have h2 : x / (m + 1 : ℝ) ≤ 1 / (m + 1) := by gcongr; exact hx.2
    have h3 : 0 ≤ x / (m + 1 : ℝ) := div_nonneg hx.1 h1.le
    rw [Real.dist_eq, add_div]
    refine lt_of_le_of_lt (le_trans ?_ h2) hm
    rcases le_total ((j : ℝ) / (m + 1) + x / (m + 1)) 1 with h | h
    · simp only [q, min_eq_left h, min_eq_left (le_trans (le_add_of_nonneg_right h3) h),
        add_sub_cancel_left, abs_of_nonneg h3, le_refl]
    · rcases le_total ((j : ℝ) / (m + 1)) 1 with h' | h'
      · simp only [q, min_eq_right h, min_eq_left h']
        rw [abs_of_nonneg (sub_nonneg.2 h')]
        exact sub_le_iff_le_add'.2 h
      · simp only [q, min_eq_right h, min_eq_right h', sub_self, abs_zero, h3]
  have hoff : ∀ j k : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ i t,
      U (((j : ℝ) + x) / (m + 1), ((k : ℝ) + y) / (m + 1)) i t ≠ Lasagna.turnedPole (c j k) :=
    fun j k x hx y hy i t => by
      show (F (ρ _)).toFun (ρ _) i t ≠ _
      rw [← hclamp (((j : ℝ) + x) / (m + 1)), ← hclamp (((k : ℝ) + y) / (m + 1))]
      exact (hc j k (a := (min (((j : ℝ) + x) / (m + 1)) 1, min (((k : ℝ) + y) / (m + 1)) 1)) (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt (hnear j x hx) (hnear k y hy))).self_of_nhds _ rfl i t
  have hrow : ∀ (s : ℝ) (h : Link.Isotopy M M'), F (ρ s) = h.toSphere →
      ∀ t, Lasagna.IsView (U (s, t)) 0 (h.toFun (ρ t)) := fun s h e t => isView_zero_iff.2 (by
    show _ = (F (ρ s)).toFun (ρ t)
    rw [e, hsph])
  have v₀ := hrow 0 f (by rw [hρ0, hF0])
  have v₁ := hrow 1 g (by rw [hρ1, hF1])
  have vA : ∀ s, Lasagna.IsView (U (s, 1)) 0 (A s) := fun s => isView_zero_iff.2 (hAe s)
  have ef : A 0 = f.toFun 1 := (vA 0).unique (by simpa only [hρ1] using v₀ 1)
  have eg : A 1 = g.toFun 1 := (vA 1).unique (by simpa only [hρ1] using v₁ 1)
  have key := hΨ.segTo_comp_of_grid hU m c hoff
    (Link.IsLinkFamily.comp (Q := f.toFun) f.contMDiff' hρs)
    (Link.IsLinkFamily.comp (Q := g.toFun) g.contMDiff' hρs) hA v₀ v₁ vA
    (fun s => isView_zero_iff.2 (hUM s).symm) (A₀ := f.toFun 1) (A₁ := g.toFun 1)
    (by rw [hρ0]; exact start f) (by rw [hρ0]; exact start g) (by rw [hρ1]) (by rw [hρ1]) ef eg
  rw [segTo_reparam (Ψ := Ψ) (Q := f.toFun) f.contMDiff' _ hρs (fun _ => rfl) hρ0 hρ1 (start f) rfl,
    segTo_reparam (Ψ := Ψ) (Q := g.toFun) g.contMDiff' _ hρs (fun _ => rfl) hρ0 hρ1 (start g) rfl]
    at key
  rw [map_eq_segTo_comp_atRest f f.contMDiff' (start f),
    map_eq_segTo_comp_atRest g g.contMDiff' (start g), ← key, Category.assoc]
  congr 1
  have hfin : ∀ (X Y : Link (𝓡 3) E₃ n) (e : A 0 = X) (e' : A 1 = Y)
      (hX : M'.IsReparametrization X) (hY : M'.IsReparametrization Y),
      Ψ.segTo hA 0 1 e e' ≫ Ψ.map (Link.Isotopy.atRest hY) =
        Ψ.map (Link.Isotopy.atRest hX) := by
    rintro _ _ rfl rfl hX hY
    exact segTo_comp_atRest hA hArep
  exact (hfin _ _ ef eg _ _).symm

end FloerLinks.Ball

end
