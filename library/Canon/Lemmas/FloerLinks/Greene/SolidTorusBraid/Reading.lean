/-
Words of curves in the plane without two points from their crossings of the real line.
-/
import Canon.Lemmas.Surface.PointPush.Centre
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Reading words in the plane without `0` and `1`

The closed upper half plane without `0` and `1` is star shaped, so a path in the plane without
these points has a word in the free group on `x = of 0` and `y = of 1`: pieces above the real line
read `1`, and pieces below read the quotient of `sideWord` at the ends.  The word of the loop
around `0` is `x` and that of the loop around both points is `y`.

## Main results

* `reading_trans`, `reading_congr`: the word is multiplicative along paths and up to homotopy.
* `reading_upper`, `reading_lower`: the words of the pieces.
* `reading_turns`: the word of a curve winding around `0`, from where it crosses the positive axis.
-/

open Set Surface Surface.PointPush
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

/-- The piece of a curve between two parameters. -/
def pathOn {X : Type*} [TopologicalSpace X] (z : C(ℝ, X)) (s t : ℝ) : Path (z s) (z t) :=
  (Path.segment s t).map z.continuous

/-- The path along an interval at a parameter. -/
theorem pathOn_apply {X : Type*} [TopologicalSpace X] (z : C(ℝ, X)) (s t : ℝ) (u : I) :
    pathOn z s t u = z ((1 - (u : ℝ)) * s + u * t) := by
  show z (Path.segment s t u) = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]

/-- Adjacent intervals compose up to homotopy. -/
theorem pathOn_trans {X : Type*} [TopologicalSpace X] (z : C(ℝ, X)) (s t v : ℝ) :
    ((pathOn z s t).trans (pathOn z t v)).Homotopic (pathOn z s v) := by
  rw [pathOn, pathOn, pathOn, ← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map z

/-- The image of a path along an interval. -/
theorem map_pathOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (z : C(ℝ, X)) (s t : ℝ) : (pathOn z s t).map f.continuous = pathOn (f.comp z) s t := by
  ext u
  rfl

/-- Two paths in a simply connected part are homotopic. -/
theorem homotopic_of_mem {X : Type*} [TopologicalSpace X] {S : Set X} [SimplyConnectedSpace S]
    {a b : X} (p q : Path a b) (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : p.Homotopic q := by
  have ha : a ∈ S := p.source ▸ hp 0
  have hb : b ∈ S := p.target ▸ hp 1
  let lift : ∀ r : Path a b, (∀ t, r t ∈ S) → Path (⟨a, ha⟩ : S) ⟨b, hb⟩ := fun r hr =>
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  have h := (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))
  have e : ∀ r hr, (lift r hr).map continuous_subtype_val = r := fun r hr => by ext t; rfl
  simpa [e] using h

/-- A closed half plane without `0` and `1`, as a part of the plane without them. -/
def halfPants (s₀ : ℝ) : Set ↥twicePuncturedPlane := {z | 0 ≤ s₀ * (z : ℂ).im}

/-- A closed half of the pants is simply connected. -/
theorem simplyConnectedSpace_halfPants {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    SimplyConnectedSpace (halfPants s₀) := by
  set S : Set ℂ := {z | 0 ≤ s₀ * z.im} ∩ twicePuncturedPlane
  have hs₀2 : 0 < s₀ * s₀ := mul_self_pos.2 hs₀
  have hI : s₀ • Complex.I ∈ S := by
    refine ⟨by simpa using hs₀2.le, mem_twicePuncturedPlane.2 ⟨?_, ?_⟩⟩
    · simp [hs₀]
    · intro h
      simpa using congrArg Complex.re h
  have hstar : StarConvex ℝ (s₀ • Complex.I) S := by
    rintro z ⟨hz, hzm⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      rw [zero_smul, zero_add, one_smul]
      exact ⟨hz, hzm⟩
    have him : 0 < s₀ * (a • s₀ • Complex.I + b • z).im := by
      simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
      have := mul_pos ha' hs₀2
      have := mul_nonneg hb (show (0 : ℝ) ≤ s₀ * z.im from hz)
      linarith
    refine ⟨him.le, mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      · rw [h] at him
        simp at him
  have : ContractibleSpace S := hstar.contractibleSpace ⟨_, hI⟩
  have hS : IsSimplyConnected S := (inferInstance : SimplyConnectedSpace S)
  have e : Subtype.val '' halfPants s₀ = S := by
    ext z
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨hy, y.2⟩, fun hz => ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩
  exact Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.1 (e ▸ hS)

/-- A closed half of the pants is path connected. -/
theorem isPathConnected_halfPants {s₀ : ℝ} (hs₀ : s₀ ≠ 0) : IsPathConnected (halfPants s₀) := by
  have := simplyConnectedSpace_halfPants hs₀
  exact isPathConnected_iff_pathConnectedSpace.2 inferInstance

instance : PathConnectedSpace ↥twicePuncturedPlane :=
  isPathConnected_iff_pathConnectedSpace.1
    ((Set.toFinite {(0 : ℂ), 1}).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num))

/-- The base point is in both halves. -/
theorem pantsBase_mem_halfPants (s₀ : ℝ) : pantsBase ∈ halfPants s₀ := by
  simp [halfPants, pantsBase]

open Classical in
/-- A path from `1/2`, above the real line when the end is. -/
def spine (z : ↥twicePuncturedPlane) : Path pantsBase z :=
  if h : z ∈ halfPants 1 then
    ((isPathConnected_halfPants one_ne_zero).joinedIn _ (pantsBase_mem_halfPants 1) _ h).somePath
  else PathConnectedSpace.somePath pantsBase z

/-- The spine to a point of the upper half stays there. -/
theorem spine_mem {z : ↥twicePuncturedPlane} (h : z ∈ halfPants 1) (t : I) :
    spine z t ∈ halfPants 1 := by
  rw [spine, dif_pos h]
  exact JoinedIn.somePath_mem _ t

/-- The homomorphism with the words `x`, `x⁻¹ y` of the two standard loops, in path order. -/
def pantsWord : FundamentalGroup ↥twicePuncturedPlane pantsBase →* (FreeGroup (Fin 2))ᵐᵒᵖ :=
  (exists_monoidHom_pantsLoop (MulOpposite.op (FreeGroup.of (0 : Fin 2)))
    (MulOpposite.op ((FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1))).choose

/-- The words of the two standard loops. -/
theorem pantsWord_spec :
    pantsWord (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)) =
        MulOpposite.op (FreeGroup.of (0 : Fin 2)) ∧
      pantsWord (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)) =
        MulOpposite.op ((FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1) :=
  (exists_monoidHom_pantsLoop _ _).choose_spec

/-- The word of a path. -/
def reading {z z' : ↥twicePuncturedPlane} (γ : Path z z') : FreeGroup (Fin 2) :=
  MulOpposite.unop (pantsWord (FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk (spine z)).trans (Path.Homotopic.Quotient.mk γ)).trans
      (Path.Homotopic.Quotient.mk (spine z')).symm)))

/-- Homotopic paths have the same reading. -/
theorem reading_congr {z z' : ↥twicePuncturedPlane} {γ δ : Path z z'} (h : γ.Homotopic δ) :
    reading γ = reading δ := by
  rw [reading, reading, show Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk δ from
    Quotient.sound h]

/-- Renaming the ends does not change the reading. -/
theorem reading_cast {z z' y y' : ↥twicePuncturedPlane} (γ : Path z z') (h : y = z) (h' : y' = z') :
    reading (γ.cast h h') = reading γ := by
  subst h h'
  rfl

/-- The reading of a composite is the product. -/
theorem reading_trans {z z' z'' : ↥twicePuncturedPlane} (γ : Path z z') (δ : Path z' z'') :
    reading (γ.trans δ) = reading γ * reading δ := by
  rw [reading, reading, reading, ← MulOpposite.unop_mul, ← map_mul, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.mk_trans]
  congr 3
  simp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A constant path has trivial reading. -/
theorem reading_refl (z : ↥twicePuncturedPlane) : reading (Path.refl z) = 1 := by
  have h := reading_trans (Path.refl z) (Path.refl z)
  rw [show (Path.refl z).trans (Path.refl z) = Path.refl z from Path.refl_trans_refl] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- A reversed path has the inverse reading. -/
theorem reading_symm {z z' : ↥twicePuncturedPlane} (γ : Path z z') :
    reading γ.symm = (reading γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← reading_trans, reading_congr ⟨(Path.Homotopy.reflTransSymm γ).symm⟩, reading_refl]

/-- A piece above the real line reads `1`. -/
theorem reading_upper {z z' : ↥twicePuncturedPlane} (γ : Path z z')
    (h : ∀ t, 0 ≤ (γ t : ℂ).im) : reading γ = 1 := by
  have := simplyConnectedSpace_halfPants one_ne_zero
  have hγ : ∀ t, γ t ∈ halfPants 1 := fun t => by simpa [halfPants] using h t
  have hs := spine_mem (γ.source ▸ hγ 0)
  have hs' := spine_mem (γ.target ▸ hγ 1)
  have e : (((spine z).trans γ).trans (spine z').symm).Homotopic (Path.refl pantsBase) := by
    refine homotopic_of_mem (S := halfPants 1) _ _ (fun t => ?_)
      (fun _ => pantsBase_mem_halfPants 1)
    have hr : Set.range ((((spine z).trans γ).trans (spine z').symm)) ⊆ halfPants 1 := by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      rintro _ ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
      exacts [hs u, hγ u, hs' u]
    exact hr ⟨t, rfl⟩
  rw [reading, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans,
    show Path.Homotopic.Quotient.mk (((spine z).trans γ).trans (spine z').symm) =
      Path.Homotopic.Quotient.mk (Path.refl pantsBase) from Quotient.sound e]
  exact congrArg MulOpposite.unop (map_one pantsWord)

/-- The word from a real point to `1/2` below the real line. -/
def lowerWord (z : ↥twicePuncturedPlane) (h : (z : ℂ).im = 0) : FreeGroup (Fin 2) :=
  reading ((isPathConnected_halfPants (neg_ne_zero.2 one_ne_zero)).joinedIn z
    (by simp [halfPants, h]) _ (pantsBase_mem_halfPants (-1))).somePath

/-- A path in the lower half between real points reads the words of its ends. -/
theorem reading_lower_aux {z z' : ↥twicePuncturedPlane} (γ : Path z z')
    (h : ∀ t, (γ t : ℂ).im ≤ 0) (hz : (z : ℂ).im = 0) (hz' : (z' : ℂ).im = 0) :
    reading γ = lowerWord z hz * (lowerWord z' hz')⁻¹ := by
  have := simplyConnectedSpace_halfPants (show (-1 : ℝ) ≠ 0 by norm_num)
  set p := ((isPathConnected_halfPants (neg_ne_zero.2 one_ne_zero)).joinedIn z
    (by simp [halfPants, hz]) _ (pantsBase_mem_halfPants (-1))).somePath with hp
  set q := ((isPathConnected_halfPants (neg_ne_zero.2 one_ne_zero)).joinedIn z'
    (by simp [halfPants, hz']) _ (pantsBase_mem_halfPants (-1))).somePath with hq
  have e : (γ.trans q).Homotopic p := by
    refine homotopic_of_mem (S := halfPants (-1)) _ _ (fun t => ?_)
      (fun t => JoinedIn.somePath_mem _ t)
    have hr : Set.range (γ.trans q) ⊆ halfPants (-1) := by
      rw [Path.trans_range]
      rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
      exacts [by simpa [halfPants] using h u, JoinedIn.somePath_mem _ u]
    exact hr ⟨t, rfl⟩
  rw [eq_mul_inv_iff_mul_eq, lowerWord, lowerWord, ← hp, ← hq, ← reading_trans, reading_congr e]

/-- The word of the part of the axis where a point lies. -/
def sideWord (r : ℝ) : FreeGroup (Fin 2) :=
  if r < 0 then FreeGroup.of 0
  else if r < 1 then 1 else (FreeGroup.of 1)⁻¹ * FreeGroup.of 0

/-- Half of the standard loops. -/
def standardCircle (c e : ℝ) (he : |e| = 1 / 2) (hc : c = 0 ∨ c = 1) :
    C(ℝ, ↥twicePuncturedPlane) where
  toFun θ := ⟨(c : ℂ) + (e : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I), by
    have hn : ‖(e : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
    refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩ <;>
      rcases hc with rfl | rfl <;>
      · rw [← eq_sub_iff_add_eq'] at h
        rw [h] at hn
        norm_num at hn⟩
  continuous_toFun := (by fun_prop : Continuous fun θ : ℝ =>
    (c : ℂ) + (e : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)).subtype_mk _

/-- The imaginary part along a standard circle. -/
theorem standardCircle_im (c e : ℝ) (he hc) (θ : ℝ) :
    (standardCircle c e he hc θ : ℂ).im = e * Real.sin (2 * Real.pi * θ) := by
  show ((c : ℂ) + (e : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)).im = _
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-- The real part along a standard circle. -/
theorem standardCircle_re (c e : ℝ) (he hc) (θ : ℝ) :
    (standardCircle c e he hc θ : ℂ).re = c + e * Real.cos (2 * Real.pi * θ) := by
  show ((c : ℂ) + (e : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)).re = _
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The sine is nonnegative on the first half of a turn. -/
theorem sin_two_pi_mul_nonneg {θ : ℝ} {j : ℤ} (h0 : (j : ℝ) ≤ θ) (h1 : θ ≤ j + 1 / 2) :
    0 ≤ Real.sin (2 * Real.pi * θ) := by
  rw [show 2 * Real.pi * θ = 2 * Real.pi * (θ - j) + j * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]
  refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.two_pi_pos.le (by linarith)) ?_
  have := mul_le_mul_of_nonneg_left (show θ - j ≤ 1 / 2 by linarith) Real.two_pi_pos.le
  linarith

/-- The sine is nonpositive on the second half of a turn. -/
theorem sin_two_pi_mul_nonpos {θ : ℝ} {j : ℤ} (h0 : (j : ℝ) + 1 / 2 ≤ θ) (h1 : θ ≤ j + 1) :
    Real.sin (2 * Real.pi * θ) ≤ 0 := by
  rw [show θ = (θ - 1 / 2) + 1 / 2 by ring, mul_add,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_add_pi, neg_nonpos]
  exact sin_two_pi_mul_nonneg (j := j) (by linarith) (by linarith)

/-- The word of a real point depends on its real part alone. -/
theorem lowerWord_eq {z : ↥twicePuncturedPlane} (hz : (z : ℂ).im = 0) :
    lowerWord z hz = sideWord (z : ℂ).re := by
  -- On each of the three intervals the word is constant.
  have hconst : ∀ (y : ↥twicePuncturedPlane) (hy : (y : ℂ).im = 0),
      0 < (y : ℂ).re * (z : ℂ).re → 0 < ((y : ℂ).re - 1) * ((z : ℂ).re - 1) →
      lowerWord z hz = lowerWord y hy := by
    intro y hy h0 h1
    have hpos : ∀ (s : I) (a b : ℝ), 0 < a * b → (1 - (s : ℝ)) * a + s * b ≠ 0 := by
      intro s a b hab e
      have h := congrArg (a * ·) e
      simp only [mul_zero] at h
      have : 0 ≤ (1 - (s : ℝ)) * a ^ 2 := mul_nonneg (by linarith [s.2.2]) (sq_nonneg a)
      rcases s.2.1.eq_or_lt with hs | hs
      · rw [← hs] at e
        have : a = 0 := by linarith
        rw [this, zero_mul] at hab
        exact lt_irrefl _ hab
      · linarith [mul_pos hs hab]
    have hm : ∀ s : I, (((1 - (s : ℝ)) * (y : ℂ).re + s * (z : ℂ).re : ℝ) : ℂ) ∈
        twicePuncturedPlane := fun s => by
      refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩
      · exact hpos s _ _ h0 (by simpa using congrArg Complex.re h)
      · refine hpos s _ _ h1 ?_
        have e := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re] at e
        linarith
    let p : Path y z :=
      { toFun := fun s => ⟨_, hm s⟩
        continuous_toFun := (by fun_prop : Continuous fun s : I =>
          (((1 - (s : ℝ)) * (y : ℂ).re + s * (z : ℂ).re : ℝ) : ℂ)).subtype_mk hm
        source' := Subtype.ext (Complex.ext (by simp) (by simp [hy]))
        target' := Subtype.ext (Complex.ext (by simp) (by simp [hz])) }
    have h := reading_lower_aux p (fun _ => le_of_eq (Complex.ofReal_im _)) hy hz
    rw [reading_upper p (fun _ => le_of_eq (Complex.ofReal_im _).symm)] at h
    exact (mul_inv_eq_one.1 h.symm).symm
  have hbase : lowerWord pantsBase (by simp [pantsBase]) = 1 := by
    refine (reading_congr ?_).trans (reading_refl _)
    have := simplyConnectedSpace_halfPants (show (-1 : ℝ) ≠ 0 by norm_num)
    exact homotopic_of_mem (S := halfPants (-1)) _ _ (fun t => JoinedIn.somePath_mem _ t)
      (fun _ => pantsBase_mem_halfPants _)
  -- The two standard loops give the other two values.
  have hloop : ∀ (P : Path pantsBase pantsBase) (C : C(ℝ, ↥twicePuncturedPlane))
      (hP : ∀ u : I, P u = C u), reading (pathOn C 0 (1 / 2)) * reading (pathOn C (1 / 2) 1) =
        MulOpposite.unop (pantsWord
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))) := by
    intro P C hP
    rw [← reading_trans, reading_congr (pathOn_trans C 0 (1 / 2) 1)]
    have h0 : C 0 = pantsBase := by simpa using (hP 0).symm
    have h1 : C 1 = pantsBase := by simpa using (hP 1).symm
    rw [← reading_cast (pathOn C 0 1) h0.symm h1.symm,
      show (pathOn C 0 1).cast h0.symm h1.symm = P from Path.ext (funext fun u => by
        rw [Path.cast_coe, pathOn_apply, hP, mul_zero, zero_add, mul_one])]
    have := simplyConnectedSpace_halfPants one_ne_zero
    have hs : Path.Homotopic.Quotient.mk (spine pantsBase) =
        Path.Homotopic.Quotient.refl pantsBase := by
      rw [← Path.Homotopic.Quotient.mk_refl]
      exact Quotient.sound (homotopic_of_mem (S := halfPants 1) _ _
        (spine_mem (pantsBase_mem_halfPants 1)) fun _ => pantsBase_mem_halfPants 1)
    have hs' : (Path.Homotopic.Quotient.refl pantsBase).symm =
        Path.Homotopic.Quotient.refl pantsBase := by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
    rw [reading, hs, hs', Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  rw [sideWord]
  obtain ⟨hz0, hz1⟩ := mem_twicePuncturedPlane.1 z.2
  have hr0 : (z : ℂ).re ≠ 0 := fun h => hz0 (Complex.ext h hz)
  have hr1 : (z : ℂ).re ≠ 1 := fun h => hz1 (Complex.ext h hz)
  split_ifs with hneg hlt
  · set C := standardCircle 0 (1 / 2) (by norm_num) (Or.inl rfl)
    have h := hloop pantsLoopZero C (fun u => Subtype.ext (by
      simp [C, standardCircle, pantsLoopZero, Circle.loop, Circle.coe_exp]
      ring_nf))
    have him : (C (1 / 2) : ℂ).im = 0 := by
      rw [standardCircle_im, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, mul_zero]
    have him1 : (C 1 : ℂ).im = 0 := by
      rw [standardCircle_im, mul_one, Real.sin_two_pi, mul_zero]
    have hre : (C (1 / 2) : ℂ).re = -(1 / 2) := by
      rw [standardCircle_re, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]; ring
    rw [reading_upper, one_mul, reading_lower_aux _ (fun u => ?_) him him1, pantsWord_spec.1,
      MulOpposite.unop_op] at h
    · have hC1 : C 1 = pantsBase := Subtype.ext (Complex.ext
        (by rw [standardCircle_re, mul_one, Real.cos_two_pi]; simp [pantsBase])
        (by rw [him1]; simp [pantsBase]))
      have h1 : lowerWord (C 1) him1 = 1 := by
        simpa only [hC1] using hbase
      rw [h1, inv_one, mul_one] at h
      rw [hconst _ him (by rw [hre]; linarith) (by rw [hre]; linarith), h]
    · rw [pathOn_apply, standardCircle_im]
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sin_two_pi_mul_nonpos (j := 0) ?_ ?_) <;> simp <;> linarith [u.2.1, u.2.2]
    · intro u
      rw [pathOn_apply, standardCircle_im]
      refine mul_nonneg (by norm_num)
        (sin_two_pi_mul_nonneg (j := 0) ?_ ?_) <;> simp <;> linarith [u.2.1, u.2.2]
  · exact (hconst pantsBase (by simp [pantsBase])
      (by simp [pantsBase]; exact lt_of_le_of_ne (not_lt.1 hneg) hr0.symm)
      (by simp [pantsBase]; nlinarith)).trans hbase
  · set C := standardCircle 1 (-(1 / 2)) (by norm_num) (Or.inr rfl)
    have h := hloop pantsLoopOne C (fun u => Subtype.ext (by
      simp [C, standardCircle, pantsLoopOne, Circle.loop, Circle.coe_exp,
        Complex.exp_pi_mul_I]
      ring_nf))
    have him : (C (1 / 2) : ℂ).im = 0 := by
      rw [standardCircle_im, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, mul_zero]
    have him0 : (C 0 : ℂ).im = 0 := by
      rw [standardCircle_im, mul_zero, Real.sin_zero, mul_zero]
    have hre : (C (1 / 2) : ℂ).re = 3 / 2 := by
      rw [standardCircle_re, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]; ring
    have hC0 : C 0 = pantsBase := Subtype.ext (Complex.ext
      (by rw [standardCircle_re, mul_zero, Real.cos_zero]; simp [pantsBase]; norm_num)
      (by rw [him0]; simp [pantsBase]))
    rw [reading_lower_aux _ (fun u => ?_) him0 him, reading_upper _ (fun u => ?_), mul_one,
      pantsWord_spec.2, MulOpposite.unop_op] at h
    · have h1 : lowerWord (C 0) him0 = 1 := by
        simpa only [hC0] using hbase
      rw [h1, one_mul, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv] at h
      have : 1 < (z : ℂ).re := lt_of_le_of_ne (not_lt.1 hlt) hr1.symm
      rw [hconst _ him (by rw [hre]; linarith) (by rw [hre]; linarith), h]
    · rw [pathOn_apply, standardCircle_im]
      refine mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (sin_two_pi_mul_nonpos (j := 0) ?_ ?_) <;> simp <;> linarith [u.2.1, u.2.2]
    · rw [pathOn_apply, standardCircle_im]
      refine mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (sin_two_pi_mul_nonneg (j := 0) ?_ ?_) <;> simp <;> linarith [u.2.1, u.2.2]

/-- **A piece below the real line** reads the quotient of the words at its ends. -/
theorem reading_lower {z z' : ↥twicePuncturedPlane} (γ : Path z z')
    (h : ∀ t, (γ t : ℂ).im ≤ 0) (hz : (z : ℂ).im = 0) (hz' : (z' : ℂ).im = 0) :
    reading γ = sideWord (z : ℂ).re * (sideWord (z' : ℂ).re)⁻¹ := by
  rw [reading_lower_aux γ h hz hz', lowerWord_eq, lowerWord_eq]

/-- The pass of a crossing of the positive axis: inner before `1`, outer after it. -/
def passWord (r : ℝ) : FreeGroup (Fin 2) :=
  if r < 1 then FreeGroup.of 0 else FreeGroup.of 1

/-- **The word of a curve winding around `0`** is the product of its passes. -/
theorem reading_turns (z : C(ℝ, ↥twicePuncturedPlane)) (ρ : ℝ → ℝ) :
    ∀ m : ℕ, (∀ T ∈ Icc (0 : ℝ) m, 0 < ρ T ∧
      (z T : ℂ) = (ρ T : ℂ) * Complex.exp ((2 * Real.pi * T : ℝ) * Complex.I)) →
    reading (pathOn z 0 m) =
      ((List.range m).map fun k => passWord (ρ (k + 1 : ℕ))).prod := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [List.range_zero, List.map_nil, List.prod_nil, Nat.cast_zero]
    have e : pathOn z 0 0 = Path.refl (z 0) := Path.ext (funext fun u => by
      rw [pathOn_apply, mul_zero, mul_zero, add_zero]; rfl)
    rw [e, reading_refl]
  | succ m ih =>
    intro h
    rw [Nat.cast_succ] at h
    rw [Nat.cast_succ, ← reading_congr (pathOn_trans z 0 m (m + 1)), reading_trans,
      ih fun T hT => h T ⟨hT.1, by linarith [hT.2]⟩, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    congr 1
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have him : ∀ T ∈ Icc (m : ℝ) (m + 1), (z T : ℂ).im = ρ T * Real.sin (2 * Real.pi * T) :=
      fun T hT => by
        rw [(h T ⟨hm.trans hT.1, hT.2⟩).2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hre : ∀ T ∈ Icc (m : ℝ) (m + 1), (z T : ℂ).re = ρ T * Real.cos (2 * Real.pi * T) :=
      fun T hT => by
        rw [(h T ⟨hm.trans hT.1, hT.2⟩).2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hρ : ∀ T ∈ Icc (m : ℝ) (m + 1), 0 < ρ T := fun T hT => (h T ⟨hm.trans hT.1, hT.2⟩).1
    have hmid : (m : ℝ) + 1 / 2 ∈ Icc (m : ℝ) (m + 1) := ⟨by linarith, by linarith⟩
    have hend : (m : ℝ) + 1 ∈ Icc (m : ℝ) (m + 1) := ⟨by linarith, le_rfl⟩
    have hs : Real.sin (2 * Real.pi * ((m : ℝ) + 1 / 2)) = 0 := by
      rw [show 2 * Real.pi * ((m : ℝ) + 1 / 2) = Real.pi + m * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    have hc : Real.cos (2 * Real.pi * ((m : ℝ) + 1 / 2)) = -1 := by
      rw [show 2 * Real.pi * ((m : ℝ) + 1 / 2) = Real.pi + m * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hs1 : Real.sin (2 * Real.pi * ((m : ℝ) + 1)) = 0 := by
      rw [show 2 * Real.pi * ((m : ℝ) + 1) = 0 + (m + 1 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hc1 : Real.cos (2 * Real.pi * ((m : ℝ) + 1)) = 1 := by
      rw [show 2 * Real.pi * ((m : ℝ) + 1) = 0 + (m + 1 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    rw [← reading_congr (pathOn_trans z m (m + 1 / 2) (m + 1)), reading_trans,
      reading_upper _ (fun u => ?_), one_mul, reading_lower _ (fun u => ?_)
        (by rw [him _ hmid, hs, mul_zero]) (by rw [him _ hend, hs1, mul_zero]),
      hre _ hmid, hc, hre _ hend, hc1, mul_one, sideWord,
      if_pos (by linarith [hρ _ hmid]), sideWord, if_neg (not_lt.2 (hρ _ hend).le), passWord,
      Nat.cast_succ]
    · split_ifs with h1
      · rw [inv_one, mul_one]
      · rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · have hu : (1 - (u : ℝ)) * (m + 1 / 2) + u * (m + 1) ∈ Icc ((m : ℝ) + 1 / 2) (m + 1) :=
        ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      rw [pathOn_apply, him _ ⟨by linarith [hu.1], hu.2⟩]
      exact mul_nonpos_of_nonneg_of_nonpos (hρ _ ⟨by linarith [hu.1], hu.2⟩).le
        (sin_two_pi_mul_nonpos (j := m) (by exact_mod_cast hu.1) (by exact_mod_cast hu.2))
    · have hu : (1 - (u : ℝ)) * m + u * (m + 1 / 2) ∈ Icc (m : ℝ) (m + 1 / 2) :=
        ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      rw [pathOn_apply, him _ ⟨hu.1, by linarith [hu.2]⟩]
      exact mul_nonneg (hρ _ ⟨hu.1, by linarith [hu.2]⟩).le
        (sin_two_pi_mul_nonneg (j := m) (by exact_mod_cast hu.1) (by exact_mod_cast hu.2))

end FloerLinks.Greene.SolidTorusBraid

end
