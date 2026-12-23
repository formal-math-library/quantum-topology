/-
The orientation of a disk with a small sphere spliced in.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoFramings
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Comparison
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Convergence
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereOperator
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereSum
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SumFraming

/-!
# The orientation of a disk with a sphere spliced in

Splicing a sphere `S` into a disk `u` identifies the determinant lines, `det(u) ∧ det(S) ≅
det(u ∗ S)`, and the complex structure orients the operator of the sphere.  When the scale of the
splicing is small, a framing of the operator of the disk and a complex framing of that of the sphere
are together a framing of the operator of the spliced disk, which gives the orientation of this
identification.  It is the one that the sphere sum gives: the two framings have the relative sign
one.  So a coherent system of orientations gives `u ∗ S` the orientation of `u`.  Here the first
Chern number of the sphere is `n ≥ 0`.

## Main definitions

* `HeegaardFloer.SphereSplicing.carryIn`, `HeegaardFloer.SphereSplicing.carryOut`: from the sphere
  to the strip and back.

## Main results

* `HeegaardFloer.SphereSplicing.exists_relSign_spliceBorder`: the framings of the spliced disk.
* `HeegaardFloer.SphereSplicing.exists_isSphereSum_relSign_eq_one`: a sphere spliced in is a sphere
  sum, with the spliced orientation.
* `HeegaardFloer.SphereSplicing.exists_sign_spliceBorder`: coherent orientations of spliced disks.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (carryBorder)

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

/-- A right-hand side over the sphere, read in the disc of radius `ρ` about `c`. -/
def carryIn (c : ℝ × ℝ) (ρ ε : ℝ) (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (f : ℂ → Fin d → ℂ) (q : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if StripRep.distFrom c q < ρ then ε⁻¹ • N q (f (zoom c ε q)) else 0

/-- A section over the disk, read over the sphere. -/
def carryOut (c : ℝ × ℝ) (ε : ℝ) (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) (z : ℂ) : Fin d → ℂ :=
  Ring.inverse (N (unzoom c ε z)) (ξ (unzoom c ε z))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {c : ℝ × ℝ} {ρ R ε : ℝ}
  {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b : StripBorder d}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The two framings together, as the one followed by the other carried to the strip. -/
theorem spliceBorder_eq (e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)) :
    spliceBorder r r' c ρ ε N b e = Border.append (⟨b.m, b.n, fun j => r.reframe r' 0 (b.ψ j),
      fun u => b.Q (r'.reframe r 0 u), b.M⟩ : StripBorder d)
        (carryBorder (carryIn c ρ ε N) (carryOut c ε N) e) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  rfl

variable [NeZero d] {S : C(OnePoint ℂ, X)} {n : ℕ} {a : Fin n → ℂ}

/-- The field changes the frame of a map that vanishes in the disc. -/
theorem IsSplice.fieldMul_sumField {P : ℂ → ℂ} (h : IsSplice J r r' S P c ρ R ε N) (hR : R * ε < ρ)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : ∀ q, StripRep.distFrom c q ≤ ρ → f q = 0) :
    fieldMul (sumField r r' P c ρ ε N) f = r.reframe r' 0 f := by
  funext q
  rw [fieldMul_apply]
  rcases le_or_gt (StripRep.distFrom c q) ρ with hq | hq
  · simp [StripRep.reframe, hf q hq]
  · rw [h.sumField_of_le (hR.trans hq).le]
    simp [StripRep.reframe, frameChange]

/-- The border of the sphere sum is the framing by the values at the points, after `b`. -/
theorem IsSplice.sphereSumBorder_eq (h : IsSplice J r r' S (fun z => ∏ k, (z - a k)) c ρ R ε N)
    (hR : R * ε < ρ) (hb : IsOff b c ρ) :
    StripRep.sphereSumBorder b (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N)
      (fun ξ => b.Q (r'.reframe r 0 ξ)) (fun k => unzoom c ε (a k))
      (fun k => firstCoordinate N (unzoom c ε (a k))) =
      spliceBorder r r' c ρ ε N b (valueBorder a) := by
  have h1 : (fun j q => sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N q (b.ψ j q)) =
      fun j => r.reframe r' 0 (b.ψ j) := funext fun j => h.fieldMul_sumField hR (hb.1 j)
  have h2 : (Border.ofComplex id 0 n Fin.elim0
      (fun ξ k => firstCoordinate N (unzoom c ε (a k)) (ξ (unzoom c ε (a k)))) 0 : StripBorder d) =
      carryBorder (carryIn c ρ ε N) (carryOut c ε N) (valueBorder a) := by
    have h3 : ∀ f g : Fin (0 * 2) → ℝ × ℝ → Fin d → ℂ, f = g := fun f g =>
      funext fun j => absurd j.2 (by simp)
    exact congrArg (fun f => (⟨0 * 2, n * 2, f, _, _⟩ : StripBorder d)) (h3 _ _)
  rw [spliceBorder_eq]
  exact congrArg₂ Border.append (congrArg (fun f =>
    (⟨b.m, b.n, f, fun ξ => b.Q (r'.reframe r 0 ξ), b.M⟩ : StripBorder d)) h1) h2

/-- Carrying a section back and forth, outside the disc. -/
theorem reframe_eq_of_le {P : ℂ → ℂ} (h : IsSplice J r r' S P c ρ R ε N) (hR : R * ε < ρ)
    (hi : ∀ q ∈ strip, r'.frame q * r'.coframe q = 1 ∧ r.coframe q * r.frame q = 1)
    {ξ u : ℝ × ℝ → Fin d → ℂ} (hξ : ∀ q ∉ strip, ξ q = 0) {q : ℝ × ℝ}
    (hq : ρ ≤ StripRep.distFrom c q) (hu : u q = sumField r r' P c ρ ε N q (ξ q)) :
    r'.reframe r 0 u q = ξ q := by
  rw [StripRep.reframe, show ((q.1, q.2 - 0) : ℝ × ℝ) = q by simp, hu,
    h.sumField_of_le (hR.le.trans hq)]
  by_cases hs : q ∈ strip
  · obtain ⟨h1, h2⟩ := hi q hs
    have e1 := DFunLike.congr_fun h1 (r.frame q (ξ q))
    have e2 := DFunLike.congr_fun h2 (ξ q)
    simp only [frameChange, ContinuousLinearMap.comp_apply, sub_zero] at e1 e2 ⊢
    exact (congrArg (r.coframe q) e1).trans e2
  · rw [hξ q hs, map_zero, map_zero, map_zero]

/-- A section over the disk near one over the sphere. -/
theorem carryOut_eq {P : ℂ → ℂ}
    (h : IsSplice J r r' S P c ρ R ε N) (hε : 0 < ε) {u : ℝ × ℝ → Fin d → ℂ} {z : ℂ}
    (hz : ε * ‖z‖ < ρ) {w : Fin d → ℂ} (hu : u (unzoom c ε z) = N (unzoom c ε z) w) :
    carryOut c ε N u z = w := by
  rw [carryOut, hu]
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (ContinuousLinearMap.isUnit_iff_bijective.2
    (h.bijective _ ((distFrom_unzoom c hε z).trans_lt hz)))) w

/-- A right-hand side over the sphere is one over the disk, when its support is in the disc. -/
theorem carryIn_mem_stripTargets {P : ℂ → ℂ}
    (h : IsSplice J r r' S P c ρ R ε N) (hc : IsNode J r c ρ) (hε : 0 < ε) {f : ℂ → Fin d → ℂ}
    (hf : ContDiff ℝ ∞ f) {R₁ : ℝ} (hR : R₁ * ε < ρ) (h0 : ∀ z, R₁ < ‖z‖ → f z = 0) :
    carryIn c ρ ε N f ∈ stripTargets d := by
  have hz : ∀ q, R₁ * ε < StripRep.distFrom c q → carryIn c ρ ε N f q = 0 := fun q hq => by
    have h1 : f (zoom c ε q) = 0 := h0 _ (by rwa [norm_zoom c q hε, lt_div_iff₀ hε])
    simp [carryIn, h1]
  refine (mem_stripSections_of_support (contDiff_iff_contDiffAt.2 fun q => ?_)
    (isCompact_disc c (R₁ * ε)) (fun q hq => hc.interior q (le_trans hq hR.le))
    fun q hq => hz q (not_le.1 hq)).1
  rcases lt_or_ge (StripRep.distFrom c q) ρ with hq | hq
  · have hopen := (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds hq
    refine (((h.contDiffOn.contDiffAt hopen).clm_apply
      (hf.comp (contDiff_zoom c ε)).contDiffAt).const_smul ε⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with y hy using if_pos hy
  · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds (hR.trans_le hq)]
      with y hy using hz y hy

/-- The sections over the sphere as a real vector space. -/
def sphereSectionSpace (d : ℕ) [NeZero d] (P : ℂ → ℂ) : Submodule ℝ (ℂ → Fin d → ℂ) where
  carrier := sphereSections d P
  add_mem' hξ hη := by simpa using add_smul_mem_sphereSections hξ hη 1
  zero_mem' := ⟨contDiff_const, by simp⟩
  smul_mem' t ξ hξ := by
    have h0 : (0 : ℂ → Fin d → ℂ) ∈ sphereSections d P := ⟨contDiff_const, by simp⟩
    have h := add_smul_mem_sphereSections h0 hξ (t : ℂ)
    rwa [zero_add, Complex.coe_smul] at h

omit [NeZero d] in
/-- The right-hand sides over the sphere as a real vector space. -/
def sphereTargetSpace (d : ℕ) : Submodule ℝ (ℂ → Fin d → ℂ) where
  carrier := sphereTargets d
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' t _ h := ⟨h.1.const_smul t, h.2.smul_left⟩

/-- The operator of the sphere is linear. -/
theorem isLinearMap_sphereOperator (P : ℂ → ℂ) :
    IsLinearMap ℝ fun ξ : sphereSectionSpace d P => sphereOperator (ξ : ℂ → Fin d → ℂ) := by
  refine ⟨fun ξ η => sphereOperator_add (ξ.2.1.differentiable (by simp))
    (η.2.1.differentiable (by simp)), fun t ξ => ?_⟩
  have h := sphereOperator_const_smul (ξ.2.1.differentiable (by simp)) (t : ℂ)
  simp only [Complex.coe_smul] at h
  exact h

/-- Any two complex framings of the operator of the sphere have the relative sign one. -/
theorem relSign_valueBorder (ha : Function.Injective a)
    {e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)}
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => ∏ k, (z - a k)) (sphereTargets d) (sphereForms d)) :
    relSign sphereOperator (sphereSections d fun z => ∏ k, (z - a k)) (sphereTargets d)
      (sphereForms d) e (valueBorder a) = 1 := by
  have hD := isLinearMap_sphereOperator (d := d) fun z => ∏ k, (z - a k)
  have hg := isComplexFraming_valueBorder (d := d) ha
  have h1 : e.IsFraming sphereOperator (sphereSectionSpace d fun z => ∏ k, (z - a k))
      (sphereTargetSpace d) (sphereForms d) := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := he
    exact h
  have h2 : (valueBorder (d := d) a).IsFraming sphereOperator
      (sphereSectionSpace d fun z => ∏ k, (z - a k)) (sphereTargetSpace d) (sphereForms d) := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := hg
    exact h
  refine relSign_complexFramings (U0 := sphereSectionSpace d fun z => ∏ k, (z - a k))
    (T0 := sphereTargetSpace d) hD (K := Complex.I • (LinearMap.id : (ℂ → Fin d → ℂ) →ₗ[ℝ] _))
    (fun u hu => ?_) (fun x _ => rfl) (fun u hu => ?_) (fun x => ?_) he hg (h1.index_eq hD h2)
  · have h := add_smul_mem_sphereSections (Submodule.zero_mem (sphereSectionSpace d _)) hu Complex.I
    rwa [zero_add] at h
  · exact sphereOperator_const_smul (hu.1.differentiable (by simp)) _
  · show Complex.I • Complex.I • x = -x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {L : StripW d →L[ℝ] StripE d} {e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)}

/-- **The framings of a sphere spliced in.**  Let a framing `b` of the operator of `r` not see the
disc about `c`, and let `e` be a complex framing of the operator of the sphere, of first Chern
number `n`.  When the scale is small, `b` and `e` together frame the operator of the spliced disk,
and their orientation does not depend on `e`. -/
theorem exists_relSign_spliceBorder (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm)
    (hc : IsNode J r c ρ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hbc : IsOff b c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R)
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => ∏ k, (z - a k)) (sphereTargets d) (sphereForms d)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, R * ε < ρ ∧ ∀ {φ' : WhitneyClass Tα Tβ x y} {r' : StripRep d X}
      {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, r'.IsOver φ' →
      IsSplice J r r' S (fun z => ∏ k, (z - a k)) c ρ R ε N →
      (spliceBorder r r' c ρ ε N b e).IsFraming (r'.operator J) (stripSections d)
          (stripTargets d) (stripForms d) ∧
        relSign (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)
          (spliceBorder r r' c ρ ε N b e) (spliceBorder r r' c ρ ε N b (valueBorder a)) = 1 := by
  have hD := isLinearMap_sphereOperator (d := d) fun z => ∏ k, (z - a k)
  have hef : e.IsFraming sphereOperator (sphereSectionSpace d fun z => ∏ k, (z - a k))
      (sphereTargetSpace d) (sphereForms d) := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := he
    exact h
  have hgf : (valueBorder (d := d) a).IsFraming sphereOperator
      (sphereSectionSpace d fun z => ∏ k, (z - a k)) (sphereTargetSpace d) (sphereForms d) := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := isComplexFraming_valueBorder (d := d) ha
    exact h
  obtain ⟨δ, hδ, hcomp⟩ := exists_pos_relSign_append (U := ℝ × ℝ → Fin d → ℂ)
    (T := ℝ × ℝ → Fin d → ℂ) hD hef hgf (Nat.zero_mul 2)
  -- the equations of the sphere evaluate at finitely many points
  choose z ℓ hz using hef.2.1
  obtain ⟨R₁, hR₁⟩ := Finite.exists_le fun i => ‖z i‖
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => ‖ℓ i‖
  choose R₂' hR₂' using fun j => (hef.1 j).2.isCompact.isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := Finite.exists_le R₂'
  set R₃ : ℝ := max (max R 0) (max R₁ R₂) with hR₃
  have hδ' : 0 < δ / (|B| + 1) := by positivity
  -- the solutions over the sphere
  choose ζ hζ hζe hζa using fun j => exists_sphereSolution ha (hef.1 j) (0 : Fin n → ℂ)
  choose η hη hηe hηa using fun l : Fin (valueBorder (d := d) a).n => exists_sphereSolution ha
    (Submodule.zero_mem (sphereTargetSpace d)) ((realCoordinates n).symm (Pi.single l 1))
  choose ε₁ hε₁ h₁ using fun j => exists_near_solution (r := r) (J := J) (b := b) hL hL' hb hc.pos
    hc.interior haR (hζ j) (hζe j ▸ (hef.1 j).2) R₃ hδ'
  choose ε₂ hε₂ h₂ using fun l => exists_near_solution (r := r) (J := J) (b := b) hL hL' hb hc.pos
    hc.interior haR (hη l) (hηe l ▸ HasCompactSupport.zero) R₃ hδ'
  obtain ⟨ε₃, hε₃, h₃⟩ := Pi.exists_forall_pos_add_lt hε₁
  obtain ⟨ε₄, hε₄, h₄⟩ := Pi.exists_forall_pos_add_lt hε₂
  have hR0 : 0 ≤ R₃ := (le_max_right R 0).trans (le_max_left _ _)
  refine ⟨min (min ε₃ ε₄) (ρ / (R₃ + 1)), lt_min (lt_min hε₃ hε₄) (div_pos hc.pos (by positivity)),
    fun ε hε => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  simp only [lt_min_iff] at hε1
  obtain ⟨⟨hε3, hε4⟩, hερ⟩ := hε1
  have hRε : R₃ * ε < ρ := by
    rw [lt_div_iff₀ (by positivity)] at hερ
    linarith
  have hle : ∀ t ≤ R₃, t * ε < ρ := fun t ht =>
    (mul_le_mul_of_nonneg_right ht hε0.le).trans_lt hRε
  have hRε' : R * ε < ρ := hle R ((le_max_left R 0).trans (le_max_left _ _))
  refine ⟨hRε', fun {φ' r' S N} hr' h => ?_⟩
  have haR₃ : ∀ k, ‖a k‖ ≤ R₃ := fun k =>
    (haR k).le.trans ((le_max_left R 0).trans (le_max_left _ _))
  have hzR₃ : ∀ i, ‖z i‖ ≤ R₃ := fun i =>
    (hR₁ i).trans ((le_max_left R₁ R₂).trans (le_max_right _ _))
  have hS := h.isSphereSum hJ hr hr' hc ha haR hε0 hRε'
  have hZ := isZeroMap_of_isSphereSum hr hr' hS
  set M := sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N with hM
  have hi : ∀ q ∈ strip, r'.frame q * r'.coframe q = 1 ∧ r.coframe q * r.frame q = 1 := fun q hq =>
    ⟨(hr'.2.1 q hq).1, (hr.2.1 q hq).2⟩
  rw [spliceBorder_eq, spliceBorder_eq]
  have hF : (Border.append (⟨b.m, b.n, fun j => r.reframe r' 0 (b.ψ j),
      fun u => b.Q (r'.reframe r 0 u), b.M⟩ : StripBorder d)
      (carryBorder (carryIn c ρ ε N) (carryOut c ε N) (valueBorder a))).IsFraming (r'.operator J)
      (sectionSubmodule d) (targetSubmodule d) (stripForms d) := by
    rw [← spliceBorder_eq, ← h.sphereSumBorder_eq hRε' hbc]
    refine h.isFraming_sphereSumBorder hJ hr hr' hc ha haR hε0 hRε' hb (fun i => ?_)
      fun ξ hξ => hbc.2 _ _ fun q hq => reframe_eq_of_le h hRε' hi hξ.1.1 hq.le rfl
    obtain ⟨q, ℓ', hq, hQ⟩ := hb.2.1 i
    refine ⟨q, ℓ'.comp (frameChange r' r 0 q), hq, funext fun u => ?_⟩
    refine (congrFun hQ _).trans ?_
    simp [StripRep.reframe, frameChange]
  have hsum : ∀ ξ ∈ stripSections d, fieldMul M ξ ∈ stripSections d ∧
      r'.operator J (fieldMul M ξ) = fieldMul M (r.operator J ξ) := fun ξ hξ =>
    ⟨hZ.mapsTo_sections ξ hξ, hZ.operator_comp ξ hξ⟩
  have hQ : ∀ u i, e.Q u i = ℓ i (u (z i)) := fun u i => congrFun (hz i) u
  -- a solution over the sphere and one near it over the disk
  have key : ∀ ζ : ℂ → Fin d → ℂ, (∃ u ∈ stripSections d, ∃ κ ∈ stripSections d,
      ∃ x : Fin b.m → ℝ, r'.operator J u + ∑ j, x j • fieldMul M (b.ψ j) = (fun q =>
          if StripRep.distFrom c q < ρ then ε⁻¹ • N q (sphereOperator ζ (zoom c ε q)) else 0) ∧
        b.Q κ + b.M.mulVec x = 0 ∧ (∀ q, ρ ≤ StripRep.distFrom c q → u q = M q (κ q)) ∧
        ∀ z, ‖z‖ ≤ R₃ → ‖firstScale d (∏ k, (z - a k)) (κ (unzoom c ε z))‖ < δ / (|B| + 1) ∧
          u (unzoom c ε z) = N (unzoom c ε z)
            (ζ z + firstScale d (∏ k, (z - a k)) (κ (unzoom c ε z)))) →
      ∃ u ∈ sectionSubmodule d, ∃ x : Fin b.m → ℝ,
        r'.operator J u + ∑ j, x j • r.reframe r' 0 (b.ψ j) = carryIn c ρ ε N (sphereOperator ζ) ∧
        b.Q (r'.reframe r 0 u) + b.M.mulVec x = 0 ∧
        (valueBorder a).Q (carryOut c ε N u) = (valueBorder a).Q ζ ∧
        ∀ i, |e.Q (carryOut c ε N u) i - e.Q ζ i| < δ := by
    rintro ζ ⟨u, hu, κ, hκ, x, h1, h2, h3, h4⟩
    have h5 : ∀ z, ‖z‖ ≤ R₃ → carryOut c ε N u z =
        ζ z + firstScale d (∏ k, (z - a k)) (κ (unzoom c ε z)) := fun z hz =>
      carryOut_eq h hε0 ((mul_comm _ _).trans_lt (hle _ hz)) (h4 z hz).2
    refine ⟨u, hu, x, ?_, ?_, ?_, fun i => ?_⟩
    · simp only [← h.fieldMul_sumField hRε' (hbc.1 _)]
      exact h1.trans (funext fun q => by simp only [carryIn])
    · rw [← h2]
      exact congrArg (· + _) (hbc.2 _ _ fun q hq =>
        reframe_eq_of_le h hRε' hi hκ.1.1 hq.le (h3 q hq.le))
    · show realCoordinates n (fun k => carryOut c ε N u (a k) 0) =
        realCoordinates n fun k => ζ (a k) 0
      refine congrArg (realCoordinates n) (funext fun k => ?_)
      rw [h5 _ (haR₃ k), Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (a k))]
      simp [firstScale_apply]
    · rw [hQ, hQ, h5 _ (hzR₃ i), map_add, add_sub_cancel_left]
      calc |ℓ i _| ≤ ‖ℓ i‖ * _ := (ℓ i).le_opNorm _
        _ ≤ |B| * (δ / (|B| + 1)) := mul_le_mul ((hB i).trans (le_abs_self B)) (h4 _ (hzR₃ i)).1.le
            (norm_nonneg _) (abs_nonneg B)
        _ = |B| / (|B| + 1) * δ := by ring
        _ < δ := mul_lt_of_lt_one_left hδ ((div_lt_one (by positivity)).2 (lt_add_one _))
  have hMN : ∀ q, StripRep.distFrom c q < ρ → ∀ w,
      M q w = N q (firstScale d (∏ k, (zoom c ε q - a k)) w) := fun q hq w => by
    rw [hM, sumField_of_lt hq]
    rfl
  refine (hcomp (isLinearMap_operator r' J) (fun j => ?_) (fun i => ?_) ?_ hF (fun j => ?_)
    fun l => ?_).imp_right fun h => h.trans (relSign_valueBorder ha he)
  · refine carryIn_mem_stripTargets h hc hε0 (hef.1 j).1 hRε fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hmem => hz.not_ge ?_
    exact (hR₂' j z hmem).trans ((hR₂ j).trans ((le_max_right R₁ R₂).trans (le_max_right _ _)))
  · refine ⟨unzoom c ε (z i), (ℓ i).comp (Ring.inverse (N (unzoom c ε (z i)))), ?_,
      funext fun u => hQ _ i⟩
    have hz' := hc.interior (unzoom c ε (z i)) (by
      rw [distFrom_unzoom c hε0, mul_comm]
      exact (hle _ (hzR₃ i)).le)
    exact ⟨Ioo_subset_Icc_self hz'.1, mem_univ _⟩
  · exact ⟨fun u v => funext fun i => by simp [hQ, carryOut], fun t u => funext fun i => by
      simp [hQ, carryOut]⟩
  · obtain ⟨u, hu, x, h1, h2, h3, h4⟩ := key (ζ j) (h₁ j ε ⟨hε0, by linarith [h₃ j]⟩ r' M N
      h.contDiffOn h.operator_near hMN hsum)
    have h5 : (valueBorder a).Q (ζ j) = 0 :=
      (congrArg (realCoordinates n) (funext (hζa j))).trans (map_zero _)
    exact ⟨u, hu, x, h1.trans (by rw [hζe]), h2, h3.trans h5, ζ j, hζ j, hζe j, h5, h4⟩
  · obtain ⟨u, hu, x, h1, h2, h3, h4⟩ := key (η l) (h₂ l ε ⟨hε0, by linarith [h₄ l]⟩ r' M N
      h.contDiffOn h.operator_near hMN hsum)
    have h5 : (valueBorder a).Q (η l) = Pi.single l 1 :=
      (congrArg (realCoordinates n) (funext (hηa l))).trans
        ((realCoordinates n).apply_symm_apply _)
    refine ⟨u, hu, x, h1.trans ?_, h2, h3.trans h5, η l, hη l, hηe l, h5, h4⟩
    funext q
    simp [carryIn, hηe]

/-- **A sphere spliced in is a sphere sum, with the spliced orientation.**  Let a framing `b` of the
operator of `r` not see the disc about `c`, and let `e` be a complex framing of the operator of the
sphere, of first Chern number `n`.  Whenever `r'` is `r` with the sphere spliced in at a small
scale, it is a sphere sum of `r`, and the framing that the sphere sum makes of `b` gives the same
orientation as `b` and `e` together. -/
theorem exists_isSphereSum_relSign_eq_one (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm)
    (hc : IsNode J r c ρ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hbc : IsOff b c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R)
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => ∏ k, (z - a k)) (sphereTargets d) (sphereForms d)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {φ' : WhitneyClass Tα Tβ x y} {r' : StripRep d X}
      {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, r'.IsOver φ' →
      IsSplice J r r' S (fun z => ∏ k, (z - a k)) c ρ R ε N →
      ∃ (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
        (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ),
        r.IsSphereSum J r' M p v ∧ (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ) ∧
        relSign (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)
          (spliceBorder r r' c ρ ε N b e) (StripRep.sphereSumBorder b M Q p v) = 1 := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_relSign_spliceBorder hJ hr hL hL' hc hb hbc ha haR he
  refine ⟨ε₀, hε₀, fun ε hε φ' r' S N hr' h => ?_⟩
  obtain ⟨hR, H⟩ := H ε hε
  refine ⟨_, _, _, fun ξ => b.Q (r'.reframe r 0 ξ), h.isSphereSum hJ hr hr' hc ha haR hε.1 hR,
    fun ξ hξ => hbc.2 _ _ fun q hq => reframe_eq_of_le h hR
      (fun q hq => ⟨(hr'.2.1 q hq).1, (hr.2.1 q hq).2⟩) hξ.1.1 hq.le rfl, ?_⟩
  rw [h.sphereSumBorder_eq hR hbc]
  exact (H hr' h).2

/-- **Coherent orientations of spliced disks.**  A coherent system of orientations gives the disk
with the sphere spliced in the orientation of the disk, followed by the complex orientation of the
sphere. -/
theorem exists_sign_spliceBorder {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} (o : CoherentOrientation 𝒥 Tα Tβ) (hJ𝒥 : J ∈ 𝒥)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm) (hc : IsNode J r c ρ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hbc : IsOff b c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R)
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => ∏ k, (z - a k)) (sphereTargets d) (sphereForms d)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {φ' : WhitneyClass Tα Tβ (x : X) y} {r' : StripRep d X}
      {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, r'.IsOver φ' →
      IsSplice J r r' S (fun z => ∏ k, (z - a k)) c ρ R ε N →
      (spliceBorder r r' c ρ ε N b e).IsFraming (r'.operator J) (stripSections d)
          (stripTargets d) (stripForms d) ∧
        o.sign φ' J r' (spliceBorder r r' c ρ ε N b e) = o.sign φ J r b := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_isSphereSum_relSign_eq_one hJ hr hL hL' hc hb hbc ha haR he
  refine ⟨ε₀, hε₀, fun ε hε φ' r' S N hr' h => ?_⟩
  obtain ⟨M, p, v, Q, hS, hQ, h1⟩ := H ε hε hr' h
  have h2 := isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)
  have h3 := o.sign_mul_relSign φ' J r' _ _ hJ𝒥 hr' h2.1 h2.2.1
  rw [h1, mul_one] at h3
  exact ⟨h2.1, h3.symm.trans (o.sign_sphereSum φ φ' J r r' b n M p v Q hJ𝒥 hr hr' hS hQ hb h2.2.1)⟩

end HeegaardFloer.SphereSplicing
