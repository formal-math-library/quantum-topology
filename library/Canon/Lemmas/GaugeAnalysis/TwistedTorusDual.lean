/-
The dual of a torus identifies the two classes of the twisted three-torus.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusClasses
import Canon.Lemmas.GaugeAnalysis.TwistedTorusPair

/-!
# The dual of a torus identifies the two twisted classes

The lift with the sign changed along the third period differs from the lift of the circle by the
class of the torus where the third coordinate is an integer: over an open set the identity of the
bundle lifts exactly when that coordinate winds evenly along the loops of the set.  So the gauge
group enlarged by the dual of this torus identifies two critical non-degenerate marked connections
which are different classes for the gauge group of determinant one.

## Main results

* `GaugeAnalysis.TwistedTorus.isTwistedIso_flipped`: the identification.
* `GaugeAnalysis.TwistedTorus.exists_pair_identified`: the summary.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible.TorusModel
open FarTopology.Excision
open FarTopology.Excision.CircleModel (winding winding_eq winding_eq_zero hasWinding_winding
  exists_lift eq_or_neg_of_lifts)
open FarTopology.Excision.TorusModel (windingClass)
open Manifold.FlatTorus (proj proj_eq_proj_iff continuous_proj)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The angle of the coordinate `k` of a point of the torus. -/
def coordAngle (k : Fin 3) : C(Torus, Circle) :=
  ⟨fun m => AddCircle.toCircle (T := (1 : ℝ)) (m k),
    AddCircle.continuous_toCircle.comp (continuous_apply k)⟩

/-- In the charts it is the exponential of the coordinate. -/
theorem coordAngle_proj (k : Fin 3) (x : Coord 3) :
    coordAngle k (proj x) = Circle.exp (2 * Real.pi * x k) := by
  show AddCircle.toCircle ((x k : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- The torus where the third coordinate is an integer. -/
def thirdTorus : Set Torus := {m | coordAngle 2 m = 1}

/-- The class dual to that torus. -/
def thirdClass : signClasses Torus := windingClass (coordAngle 2)

/-- It is dual to the torus. -/
theorem thirdClass_mem : thirdClass ∈ dualClasses thirdTorus := fun m γ hγ => by
  show (winding (γ.map (coordAngle 2).continuous) : ZMod 2) = 0
  rw [winding_eq_zero _ (a := 0), Int.cast_zero]
  rintro ⟨t, ht⟩
  exact hγ ⟨t, rfl⟩ (ht.trans Circle.exp_zero)

/-- Along a loop covered by a path the winding of a coordinate is the parity of its change. -/
theorem coordClass_eq (k : Fin 3) {m : Torus} (γ : Path m m) {x y : Coord 3} (P : Path x y)
    (hP : ∀ t, proj (P t) = γ t) {n : ℤ} (hn : (y - x) k = n) :
    (windingClass (coordAngle k)).1 m γ = (n : ZMod 2) := by
  show (winding (γ.map (coordAngle k).continuous) : ZMod 2) = _
  refine congrArg Int.cast (winding_eq ⟨2 * Real.pi * x k, 2 * Real.pi * y k,
    P.map (f := fun z : Coord 3 => 2 * Real.pi * z k) (by fun_prop), fun t => ?_, ?_⟩)
  · show Circle.exp (2 * Real.pi * P t k) = coordAngle k (γ t)
    rw [← hP, coordAngle_proj]
  · rw [← hn]
    simp
    ring

/-- A loop is covered by a path of space. -/
theorem exists_path_lift {m : Torus} (γ : Path m m) :
    ∃ (x y : Coord 3) (P : Path x y), ∀ t, proj (P t) = γ t := by
  choose a ha using fun k => Circle.exp_surjective (coordAngle k m)
  choose b Γ hb hΓ using fun k => exists_lift (γ.map (coordAngle k).continuous) (a k) (ha k)
  refine ⟨_, _, ⟨⟨fun t => WithLp.toLp 2 fun k => Γ k t / (2 * Real.pi),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ((Γ k).continuous.div_const _))⟩,
    rfl, rfl⟩, fun t => ?_⟩
  refine funext fun k => AddCircle.injective_toCircle one_ne_zero ?_
  have e := hΓ k t
  have hc := coordAngle_proj k (WithLp.toLp 2 fun k => Γ k t / (2 * Real.pi))
  refine hc.trans (Eq.trans ?_ e)
  congr 1
  show 2 * Real.pi * (Γ k t / (2 * Real.pi)) = Γ k t
  field_simp

/-- The points of space over a set. -/
def covered (N : Set Torus) : Set (Coord 3) := proj ⁻¹' N

/-- A translation by periods carries joined points over a set to joined points. -/
theorem joinedIn_add {N : Set Torus} {x y v : Coord 3} (hv : ∀ k, ∃ n : ℤ, v k = n)
    (h : JoinedIn (covered N) x y) : JoinedIn (covered N) (x + v) (y + v) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P.map (f := fun z => z + v) (by fun_prop), fun t => ?_⟩
  show proj (P t + v) ∈ N
  rw [show proj (P t + v) = proj (P t) from
    (proj_eq_proj_iff.2 fun k => by simpa using hv k).symm]
  exact hP t

/-- The points joined to a translate of `x` over a set. -/
def reaches (N : Set Torus) (x z : Coord 3) : Prop :=
  ∃ v : Coord 3, (∀ k, ∃ n : ℤ, v k = n) ∧ JoinedIn (covered N) z (x + v)

/-- Translating by periods does not change what reaches a point. -/
theorem reaches_add {N : Set Torus} {x z w : Coord 3} (hw : ∀ k, ∃ n : ℤ, w k = n) :
    reaches N (x + w) z ↔ reaches N x z := by
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨w + v, fun k => ?_, by rwa [← add_assoc]⟩
    obtain ⟨a, ha⟩ := hw k
    obtain ⟨b, hb⟩ := hv k
    exact ⟨a + b, by simp [ha, hb]⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v - w, fun k => ?_, by rwa [add_assoc, add_sub_cancel]⟩
    obtain ⟨a, ha⟩ := hw k
    obtain ⟨b, hb⟩ := hv k
    exact ⟨b - a, by simp [ha, hb]⟩

/-- Joining to a point does not change what reaches it. -/
theorem reaches_of_joinedIn {N : Set Torus} {x y z : Coord 3} (h : JoinedIn (covered N) x y) :
    reaches N x z ↔ reaches N y z :=
  ⟨fun ⟨v, hv, hz⟩ => ⟨v, hv, hz.trans (joinedIn_add hv h)⟩,
    fun ⟨v, hv, hz⟩ => ⟨v, hv, hz.trans (joinedIn_add hv h.symm)⟩⟩

open Classical in
/-- A sign over a set that changes with the period `k`: the parity in the coordinate `k` of the
translation by which the chosen point of the component reaches a point. -/
def componentParity (k : Fin 3) (N : Set Torus) (x : Coord 3) : ℝ :=
  if h : reaches N x (Classical.epsilon (reaches N x)) then parity (h.choose k) else 1

/-- Where the class vanishes, every translation that reaches a point has the same parity. -/
theorem componentParity_eq (k : Fin 3) {N : Set Torus}
    (hN : VanishesOn (windingClass (coordAngle k)) N) {x v : Coord 3}
    (hv : ∀ l, ∃ n : ℤ, v l = n)
    (h : JoinedIn (covered N) (Classical.epsilon (reaches N x)) (x + v)) :
    componentParity k N x = parity (v k) := by
  have hr : reaches N x (Classical.epsilon (reaches N x)) := ⟨v, hv, h⟩
  rw [componentParity, dif_pos hr]
  obtain ⟨hw, hj⟩ := hr.choose_spec
  obtain ⟨P, hP⟩ := hj.symm.trans h
  have e1 : proj (x + hr.choose) = proj x :=
    (proj_eq_proj_iff.2 fun l => by simpa using hw l).symm
  have e2 : proj (x + v) = proj x := (proj_eq_proj_iff.2 fun l => by simpa using hv l).symm
  obtain ⟨a, ha⟩ := hw k
  obtain ⟨b, hb⟩ := hv k
  have h0 := hN _ ((P.map continuous_proj).cast e1.symm e2.symm) (by
    rintro _ ⟨t, rfl⟩
    exact hP t)
  rw [coordClass_eq k _ P (fun t => rfl) (n := b - a) (by simp [ha, hb]),
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have he : Even (b - a) := even_iff_two_dvd.2 h0
  rw [ha, hb, parity_intCast, parity_intCast, show b = a + (b - a) by ring,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), he.neg_one_zpow, mul_one]

/-- The chosen point reaches. -/
theorem epsilon_reaches {N : Set Torus} {x : Coord 3} (hx : proj x ∈ N) :
    reaches N x (Classical.epsilon (reaches N x)) :=
  Classical.epsilon_spec (p := reaches N x) ⟨x, 0, fun l => ⟨0, by simp⟩, by
    rw [add_zero]; exact JoinedIn.refl hx⟩

/-- The sign changes with the period `k`. -/
theorem componentParity_add (k : Fin 3) {N : Set Torus}
    (hN : VanishesOn (windingClass (coordAngle k)) N) {x w : Coord 3}
    (hx : proj x ∈ N) (hw : ∀ l, ∃ n : ℤ, w l = n) :
    componentParity k N (x + w) = parity (w k) * componentParity k N x := by
  have hxw : proj (x + w) ∈ N := by
    rw [show proj (x + w) = proj x from
      (proj_eq_proj_iff.2 fun l => by simpa using hw l).symm]
    exact hx
  have e : reaches N (x + w) = reaches N x := funext fun z => propext (reaches_add hw)
  obtain ⟨v, hv, h⟩ := epsilon_reaches hxw
  have hwv : ∀ l, ∃ n : ℤ, (w + v) l = n := fun l => by
    obtain ⟨a, ha⟩ := hw l
    obtain ⟨b, hb⟩ := hv l
    exact ⟨a + b, by simp [ha, hb]⟩
  have h' := h
  rw [e, add_assoc] at h'
  rw [componentParity_eq k hN hv h, componentParity_eq k hN hwv h', PiLp.add_apply,
    parity_add (hw k) (hv k), ← mul_assoc, parity_sq, one_mul]

/-- Where the class vanishes the sign is locally constant. -/
theorem eventually_componentParity_eq (k : Fin 3) {N : Set Torus} (hNo : IsOpen N)
    (hN : VanishesOn (windingClass (coordAngle k)) N) {x : Coord 3} (hx : proj x ∈ N) :
    ∀ᶠ y in 𝓝 x, componentParity k N y = componentParity k N x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hNo.preimage continuous_proj) x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hj : JoinedIn (covered N) x y :=
    (((convex_ball x ε).isPathConnected ⟨x, Metric.mem_ball_self hε⟩).joinedIn x
      (Metric.mem_ball_self hε) y hy).mono hball
  have e : reaches N y = reaches N x := funext fun z => propext (reaches_of_joinedIn hj).symm
  obtain ⟨v, hv, h⟩ := epsilon_reaches hx
  have h' : JoinedIn (covered N) (Classical.epsilon (reaches N y)) (y + v) := by
    rw [e]
    exact h.trans (joinedIn_add hv hj)
  rw [componentParity_eq k hN hv h, componentParity_eq k hN hv h']

/-- Where the class vanishes, the identity lifts between the two lifts. -/
theorem isCompatible_of_vanishesOn {N : Set Torus} (hNo : IsOpen N)
    (hN : VanishesOn thirdClass N) :
    circleLift.IsCompatible (parityTwist circleLift) N fun _ _ => 1 := by
  refine ⟨fun p q x y => componentParity 2 N y • circleLift.lift p q x y, ?_, ?_, ?_⟩
  · intro p hp q hq x hx y hy e hT
    have h := circleLift.liftsRotation p hp q hq x hx y hy e
    rw [mul_one]
    have hc : componentParity 2 N y = 1 ∨ componentParity 2 N y = -1 := by
      unfold componentParity
      split_ifs
      · exact mul_self_eq_one_iff.1 (parity_sq _)
      · exact Or.inl rfl
    rcases hc with c | c
    · simpa [c] using h
    · exact ⟨by simp [c, h.1], fun v => by simpa [c] using h.2 v⟩
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT
    have eyy : atlas.chart q.1 y = atlas.chart q'.1 y' := e'.symm.trans e''
    have hyN : proj y ∈ N := by
      rw [← show proj x = proj y from e']
      exact hT
    have hf : componentParity 2 N y' = periodSign y y' * componentParity 2 N y := by
      conv_lhs => rw [← add_sub_cancel y y']
      exact componentParity_add 2 hN hyN (int_sub eyy)
    show componentParity 2 N y' • circleLift.lift p' q' x' y' * circleLift.lift p p' x x' =
      periodSign y y' • circleLift.lift q q' y y' *
        componentParity 2 N y • circleLift.lift p q x y
    rw [smul_mul_assoc, smul_mul_smul_comm, hf,
      circleLift.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
      circleLift.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' eyy]
  · intro p hp q hq U ψ hl r hr
    have hψ : proj (ψ r) ∈ N := by
      rw [show proj (ψ r) = proj r from hl.2.2.2.2 r hr.1.1]
      exact hr.2.2
    have hc : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr.1.1)
    have h1 : ContinuousAt (fun t => componentParity 2 N (ψ t)) r :=
      (continuousAt_const (y := componentParity 2 N (ψ r))).congr
        ((hc.eventually (eventually_componentParity_eq 2 hNo hN hψ)).mono fun _ h => h.symm)
    exact h1.continuousWithinAt.smul ((circleLift.continuousOn_lift p hp q hq U ψ hl r
      ⟨hr.1, hr.2.1⟩).mono fun t ht => ⟨ht.1, ht.2.1⟩)

/-- A point over a point off the circle lies in a piece. -/
theorem exists_mem_piece {x : Coord 3} (h : proj x ∉ dualCircle) :
    ∃ p ∈ circleLift.pieces, x ∈ p.2 := by
  by_cases h1 : x ∈ offInteger 1
  · exact ⟨_, Or.inl (Or.inl ⟨x, rfl⟩), Metric.mem_ball_self (by norm_num), h1⟩
  · by_cases h0 : x ∈ offInteger 0
    · exact ⟨_, Or.inl (Or.inr ⟨x, rfl⟩), Metric.mem_ball_self (by norm_num), h0⟩
    · exact absurd ⟨x, ⟨h0, h1⟩, rfl⟩ h

/-- Along a path over a set, values of a comparison on the diagonal that do not depend on the
piece are continuous. -/
theorem continuous_diagonalValue {N : Set Torus} {x y : Coord 3} {P : Path x y}
    (hP : ∀ t, proj (P t) ∈ N) (hN : N ⊆ univ \ (∅ ∪ dualCircle))
    {u : atlas.Index × Set (Coord 3) → atlas.Index × Set (Coord 3) → Coord 3 → Coord 3 → ℍ[ℝ]}
    (hu : ∀ p ∈ circleLift.pieces, ∀ q ∈ circleLift.pieces, ∀ U ψ, atlas.IsLift p.1 q.1 U ψ →
      ContinuousOn (fun r => u p q r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ atlas.chart p.1 r ∈ N})
    {g : unitInterval → ℍ[ℝ]}
    (hg : ∀ t, ∀ p ∈ circleLift.pieces, P t ∈ p.2 → u p p (P t) (P t) = g t) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨p, hp, hm⟩ := exists_mem_piece fun h => (hN (hP t₀)).2 (Or.inr h)
  have hcw := hu p hp p hp _ id ⟨atlas.isOpen_domain p.1, subset_rfl, fun _ h => h, contDiffOn_id,
    fun _ _ => rfl⟩ (P t₀) ⟨⟨((circleLift.isOpen_piece p hp).2 _ hm).1.1, hm⟩, hm, hP t₀⟩
  have hmaps : ∀ᶠ t in 𝓝 t₀, P t ∈ p.2 := P.continuous.continuousAt.eventually
    ((circleLift.isOpen_piece p hp).1.mem_nhds hm)
  show Tendsto g (𝓝 t₀) (𝓝 (g t₀))
  rw [← hg t₀ p hp hm]
  refine ((hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨P.continuous.continuousAt,
    hmaps.mono fun t ht => ⟨⟨((circleLift.isOpen_piece p hp).2 _ ht).1.1, ht⟩, ht,
      hP t⟩⟩)).congr' ?_)
  filter_upwards [hmaps] with t ht
  exact hg t p hp ht

/-- If the identity lifts between the two lifts over a set off the circle, the third coordinate
winds evenly along its loops. -/
theorem vanishesOn_of_isCompatible {N : Set Torus} (hN : N ⊆ univ \ (∅ ∪ dualCircle))
    (h : circleLift.IsCompatible (parityTwist circleLift) N fun _ _ => 1) :
    VanishesOn thirdClass N := by
  intro m γ hγ
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  obtain ⟨x, y, P, hP⟩ := exists_path_lift γ
  have hxy : atlas.chart x x = atlas.chart y y := by
    show proj x = proj y
    calc proj x = proj (P 0) := by rw [P.source]
      _ = γ 0 := hP 0
      _ = γ 1 := γ.source.trans γ.target.symm
      _ = proj (P 1) := (hP 1).symm
      _ = proj y := by rw [P.target]
  obtain ⟨n, hn⟩ := int_sub hxy 2
  rw [thirdClass, coordClass_eq 2 γ P hP hn]
  have piece : ∀ t, ∃ p ∈ circleLift.pieces, P t ∈ p.2 := fun t =>
    exists_mem_piece fun h => (hN (hP t ▸ hγ ⟨t, rfl⟩ : proj (P t) ∈ N)).2 (Or.inr h)
  choose pc hpc hmem using piece
  let g : unitInterval → ℍ[ℝ] := fun t => u (pc t) (pc t) (P t) (P t)
  have hN' : ∀ t (p : atlas.Index × Set (Coord 3)), atlas.chart p.1 (P t) ∈ N := fun t p => by
    show proj (P t) ∈ N
    rw [hP]
    exact hγ ⟨t, rfl⟩
  have hval : ∀ t, g t = 1 ∨ g t = -1 := fun t => by
    have h1 := hu1 _ (hpc t) _ (hpc t) _ (hmem t) _ (hmem t) rfl (hN' t _)
    rw [mul_one] at h1
    change LiftsRotation _ (twist (P t - P t)) at h1
    rw [sub_self, twist_zero] at h1
    exact eq_or_neg_of_lifts h1 liftsRotation_one
  have hself : ∀ p ∈ circleLift.pieces, ∀ z ∈ p.2, circleLift.lift p p z z = 1 := fun p _ z _ =>
    mul_inv_cancel₀ (circleFrame_ne_zero p z)
  have hscal : ∀ t (q : ℍ[ℝ]), g t * q = q * g t := fun t q => by
    rcases hval t with e | e <;> simp [e]
  have hlift : ∀ (p q : atlas.Index × Set (Coord 3)) (a b : Coord 3),
      circleLift.lift p q a b ≠ 0 := fun p q a b =>
    mul_ne_zero (circleFrame_ne_zero q b) (inv_ne_zero (circleFrame_ne_zero p a))
  have hsame : ∀ t, ∀ p ∈ circleLift.pieces, P t ∈ p.2 → u p p (P t) (P t) = g t := by
    intro t p hp hz
    have h2 := hu2 _ (hpc t) p hp _ (hpc t) p hp _ (hmem t) _ hz _ (hmem t) _ hz rfl rfl rfl
      (hN' t _)
    change u p p (P t) (P t) * _ = periodSign (P t) (P t) • _ * g t at h2
    rw [periodSign_self, one_smul, ← hscal] at h2
    exact mul_right_cancel₀ (hlift _ _ _ _) h2
  have hg : Continuous g :=
    continuous_diagonalValue (fun t => hP t ▸ hγ ⟨t, rfl⟩) hN hu3 hsame
  have hone : g 1 = g 0 := isPreconnected_univ.constant_of_mapsTo (T := ({1, -1} : Set ℍ[ℝ]))
    (Set.toFinite _).isDiscrete hg.continuousOn (fun t _ => hval t) (mem_univ _) (mem_univ _)
  have hP01 : atlas.chart (pc 0).1 (P 0) = atlas.chart (pc 1).1 (P 1) := by
    show proj (P 0) = proj (P 1)
    rw [hP, hP, γ.source, γ.target]
  have h2 := hu2 _ (hpc 0) _ (hpc 1) _ (hpc 0) _ (hpc 1) _ (hmem 0) _ (hmem 1) _ (hmem 0) _
    (hmem 1) hP01 rfl hP01 (hN' 0 _)
  change g 1 * _ = periodSign (P 0) (P 1) • _ * g 0 at h2
  have hs : periodSign (P 0) (P 1) = (-1 : ℝ) ^ n := by
    rw [periodSign, P.source, P.target, hn, parity_intCast]
  rcases Int.even_or_odd n with he | ho
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.1 he
  · exfalso
    rw [hs, ho.neg_one_zpow, hscal, hone, smul_mul_assoc, neg_smul, one_smul] at h2
    have h3 : (2 : ℝ) • (circleLift.lift (pc 0) (pc 1) (P 0) (P 1) * g 0) = 0 :=
      (two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 h2)
    simp only [smul_eq_zero, OfNat.ofNat_ne_zero, false_or, mul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact hlift _ _ _ _ h3
    · rcases hval 0 with e | e <;> simp [e] at h3

/-- The dual of the torus identifies the two marked connections. -/
theorem isTwistedIso_flipped :
    IsTwistedIso (dualClasses thirdTorus) circleConnection flippedConnection fun _ _ => 1 := by
  refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_one, fun i j x y _ _ _ => ?_⟩,
    fun i x _ μ => ?_, thirdClass, thirdClass_mem, fun N hNo hN =>
      ⟨vanishesOn_of_isCompatible hN, isCompatible_of_vanishesOn hNo⟩⟩
  · exact (mul_one _).trans (one_mul _).symm
  · show (0 : End3) * 1 = 1 * 0 - pderiv μ (fun _ => (1 : End3)) x
    simp [pderiv]

/-- Two critical non-degenerate marked connections which the dual of a torus identifies and no
isomorphism of determinant one does. -/
theorem exists_pair_identified :
    ∃ c c' : MarkedConnection atlas (univ : Set Torus) dualCircle,
      (c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin ∧
        IsNondegenerate metric ([] : Perturbation atlas univ dualCircle) c.spin c.form) ∧
      (c'.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c'.spin ∧
        IsNondegenerate metric ([] : Perturbation atlas univ dualCircle) c'.spin c'.form) ∧
      (∃ τ, IsTwistedIso (dualClasses thirdTorus) c c' τ) ∧ ∀ τ, ¬ c.IsIso c' τ :=
  ⟨circleConnection, flippedConnection, circleConnection_nondegenerate,
    ⟨zero_mem_criticalSet _, isNondegenerate_zero _⟩, ⟨_, isTwistedIso_flipped⟩,
    flippedConnection_not_isIso⟩

end GaugeAnalysis.TwistedTorus

end
