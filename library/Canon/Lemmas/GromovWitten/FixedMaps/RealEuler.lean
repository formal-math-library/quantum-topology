/-
The Euler class of a torus bundle is determined by its real fibres.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.ConjugateBundle
import Canon.Lemmas.GromovWitten.FixedMaps.FibreUniqueness
import Canon.Lemmas.GromovWitten.FixedMaps.RealFibres

/-!
# Euler classes and real fibres

The fibres of a torus bundle are complex vector spaces.  If the weights of the torus are real and it
fixes no vector but `0`, then the action of the circle determines the complex structure, up to
conjugation in the planes that the circle turns in the negative sense.  So the Euler class of the
bundle depends on its fibres as real representations of the circle alone, up to a sign, which is the
choice of an orientation.

## Main definition

* `GromovWitten.FixedMaps.TorusBundle.negativeRank`: the number of planes that the circle turns in
  the negative sense.

## Main results

* `GromovWitten.CurveBundle.eulerAt_conj`: the Euler class of the conjugate bundle.
* `GromovWitten.FixedMaps.TorusBundle.HasRealFibres.eulerClass_eq`,
  `GromovWitten.FixedMaps.TorusBundle.HasRealFibres.eulerClass_moving_eq`
-/

open Finset Function GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli (IsNodalIso)

noncomputable section

namespace GromovWitten

/-- The Euler class of the conjugate bundle, for the opposite weight. -/
theorem CurveBundle.eulerAt_conj {g n : ℕ} {ι : Type} [Fintype ι]
    (V : CurveBundle g n fun _ : ι => 1) (hg : 2 < 2 * g + n) (a : ℂ) :
    V.conj.eulerAt hg (-a) = (-1 : ℂ) ^ Fintype.card ι • V.eulerAt hg a := by
  rw [eulerAt, eulerAt, smul_sum]
  refine sum_congr rfl fun j _ => Subtype.ext ?_
  change (-a) ^ j • (V.conj.eulerPolynomial (fun _ => one_pos) hg).coeff j =
    (-1 : ℂ) ^ Fintype.card ι • a ^ j • (V.eulerPolynomial (fun _ => one_pos) hg).coeff j
  rw [V.eulerPolynomial_conj, V.coeff_eulerPolynomial_dual hg, smul_smul, smul_smul, mul_comm,
    pow_add, mul_assoc, ← mul_pow, neg_mul_neg, one_mul]

/-- A curve bundle with a real weight has an orientation in which the circle turns no plane in the
negative sense: where the weight is negative, it is the bundle with the conjugate fibres. -/
theorem CurveBundle.exists_nonneg {g n : ℕ} {ι : Type} [Fintype ι]
    (V : CurveBundle g n fun _ : ι => 1) {a : ℂ} (ha : a.im = 0) :
    ∃ (V' : CurveBundle g n fun _ : ι => 1) (a' : ℂ) (δ : ∀ C, V.fibre C ≃ₗ[ℝ] V'.fibre C),
      (0 ≤ a'.re ∧ a'.im = 0) ∧
      (∀ C x, δ C (Complex.I • a • x) = Complex.I • a' • δ C x) ∧
      (∀ {C C'} (e : RiemannSurface.Biholomorph C.carrier C'.carrier) (he : IsNodalIso C C' e) x,
        δ C' (V.map e he x) = V'.map e he (δ C x)) ∧
      (∀ {C} {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier} (x) (x₀),
        V'.TendsToVector h (fun k => δ (D k) (x k)) (δ C x₀) ↔ V.TendsToVector h x x₀) ∧
      ∀ hg, V'.eulerAt hg a' = (-1 : ℂ) ^ (if a.re < 0 then Fintype.card ι else 0) •
        V.eulerAt hg a := by
  by_cases h : a.re < 0
  · refine ⟨V.conj, -a, fun C =>
      { (V.toConj C).toAddEquiv with
        map_smul' := fun r x => ?_ }, ⟨?_, ?_⟩, fun C x => ?_, fun e he x => ?_, fun x x₀ => ?_,
      fun hg => ?_⟩
    · refine ((V.toConj C).map_smulₛₗ (r : ℂ) x).trans ?_
      rw [Complex.conj_ofReal]
      rfl
    · simpa using h.le
    · simpa using ha
    · refine ((V.toConj C).map_smulₛₗ _ _).trans ?_
      rw [(V.toConj C).map_smulₛₗ, Complex.conj_I, Complex.conj_eq_iff_im.2 ha, neg_smul,
        neg_smul, smul_neg]
      rfl
    · exact (conj_map_toConj e he x).symm
    · exact tendsToVector_conj_iff
    · rw [if_pos h, V.eulerAt_conj]
  · exact ⟨V, a, fun _ => .refl ℝ _, ⟨not_lt.1 h, ha⟩, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => .rfl, fun hg => by rw [if_neg h, pow_zero, one_smul]⟩

namespace FixedMaps.TorusBundle

section

variable {V : Type} {g n : V → ℕ} (B : TorusBundle g n)

/-- The number of complex planes in a fibre that the circle turns in the **negative** sense. -/
def negativeRank : ℕ :=
  ∑ i, if (B.weight i).re < 0 then Fintype.card (B.coord i) else 0

theorem negativeRank_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) :
    (pi B).negativeRank = ∑ k, (B k).negativeRank :=
  Fintype.sum_sigma _

theorem negativeRank_sum (B B' : TorusBundle g n) :
    (B.sum B').negativeRank = B.negativeRank + B'.negativeRank := by
  rw [sum, negativeRank_pi, Fintype.sum_bool, add_comm]
  rfl

theorem negativeRank_moving : B.moving.negativeRank = B.negativeRank := by
  classical
  refine (sum_subtype {i | B.weight i ≠ 0} (p := fun i => B.weight i ≠ 0) (by simp)
    fun i => if (B.weight i).re < 0 then Fintype.card (B.coord i) else 0).symm.trans
      (sum_filter_of_ne fun i _ h h0 => h ?_)
  rw [h0, Complex.zero_re, if_neg (lt_irrefl 0)]

/-- Real linear maps that respect rotations of positive speed are complex linear. -/
private theorem map_smul_of_generator {ι κ : Type*} [Finite ι] {W : ι → Type*} {W' : κ → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, AddCommGroup (W' i)]
    [∀ i, Module ℂ (W' i)] {k : ι → ℝ} {k' : κ → ℝ} (hk : ∀ i, 0 ≤ k i) (hk' : ∀ i, 0 ≤ k' i)
    (h0 : ∀ i, k i = 0 → Subsingleton (W i)) (δ : (∀ i, W i) →ₗ[ℝ] ∀ i, W' i)
    (hδ : ∀ x, δ (fun i => Complex.I • (k i : ℂ) • x i) =
      fun j => Complex.I • (k' j : ℂ) • δ x j) (c : ℂ) (x : ∀ i, W i) : δ (c • x) = c • δ x := by
  classical
  have := Fintype.ofFinite ι
  have h1 (i : ι) (v : W i) (j : κ) : (k i : ℂ) • δ (Pi.single i (Complex.I • v)) j =
      Complex.I • (k' j : ℂ) • δ (Pi.single i v) j := by
    rw [← congrFun (hδ (Pi.single i v)) j]
    have h2 : (fun l => Complex.I • (k l : ℂ) • (Pi.single i v : ∀ i, W i) l) =
        k i • Pi.single i (Complex.I • v) := by
      funext l
      obtain rfl | hl := eq_or_ne l i
      · rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, smul_comm]
        rfl
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, smul_zero, smul_zero,
          smul_zero]
    rw [h2, map_smul]
    rfl
  have h2 (i : ι) (v : W i) : δ (Pi.single i (Complex.I • v)) = Complex.I • δ (Pi.single i v) := by
    obtain h | h := (hk i).eq_or_lt
    · have := h0 i h.symm
      rw [Subsingleton.elim v 0, smul_zero, Pi.single_zero, map_zero, smul_zero]
    have h' : (k i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
    funext j
    have h3 := h1 i v j
    have h4 := h1 i (Complex.I • v) j
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, Pi.single_neg, map_neg, Pi.neg_apply] at h4
    obtain hj | hj := eq_or_ne (k i) (k' j)
    · rw [← hj, smul_comm] at h3
      exact smul_right_injective _ h' h3
    · have h5 : ((k i : ℂ) ^ 2 - (k' j : ℂ) ^ 2) • δ (Pi.single i v) j = 0 := by
        have h6 := congrArg ((k i : ℂ) • ·) h4
        simp only [smul_comm (k i : ℂ) Complex.I, smul_comm (k i : ℂ) (k' j : ℂ), h3] at h6
        rw [smul_comm (k' j : ℂ) Complex.I, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul,
          smul_neg, smul_neg, neg_inj, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h6
        rw [sq, sq, h6]
      have h6 : δ (Pi.single i v) j = 0 := (smul_eq_zero.1 h5).resolve_left fun h5 => hj <| by
        rw [sub_eq_zero, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h5
        exact (sq_eq_sq₀ (hk i) (hk' j)).1 h5
      rw [Pi.smul_apply, h6, smul_zero]
      rw [h6, smul_zero, smul_zero] at h3
      exact (smul_eq_zero.1 h3).resolve_left h'
  have h3 (x : ∀ i, W i) : δ (Complex.I • x) = Complex.I • δ x := by
    rw [← univ_sum_single x, smul_sum, map_sum, map_sum, smul_sum]
    exact sum_congr rfl fun i _ => by rw [← Pi.single_smul, h2]
  have h4 (x : ∀ i, W i) : c • x = c.re • x + c.im • Complex.I • x := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have h5 (x : ∀ i, W' i) : c • x = c.re • x + c.im • Complex.I • x := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [h4, h5, map_add, map_smul, map_smul, h3]

end

namespace HasRealFibres

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {E : NaturalRealRepresentation Γ m}
  {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}

/-- The real bundle underlies a torus bundle without negative weights. -/
theorem exists_nonneg (hB : B.HasRealFibres E) :
    ∃ B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m),
      (∀ i, 0 ≤ (B'.weight i).re) ∧ B'.HasRealFibres E ∧
        ∀ hg, B'.eulerClass hg = (-1 : ℂ) ^ B.negativeRank • B.eulerClass hg := by
  obtain ⟨hw, ε, h1, h2, h3⟩ := hB
  choose V' a' δ ha' hδ hδ' hδ'' hV using fun i => (B.bundle i).exists_nonneg (hw i)
  refine ⟨{ index := B.index, vertex := B.vertex, coord := B.coord, bundle := V', weight := a' },
    fun i => (ha' i).1, ⟨fun i => (ha' i).2, fun A => ε A ≪≫ₗ .piCongrRight fun i => δ i _,
      fun A x => funext fun i => ?_, fun I x => funext fun i => ?_, fun H x x₀ => ?_⟩, fun hg => ?_⟩
  · exact (congrArg (δ i _) (congrFun (h1 A x) i)).trans (hδ i _ _)
  · exact (congrArg (δ i _) (congrFun (h2 I x) i)).trans (hδ' i _ _ _)
  · exact (h3 H x x₀).trans (forall_congr' fun i => (hδ'' i _ _).symm)
  · rw [negativeRank, ← prod_pow_eq_pow_sum, eulerClass, eulerClass, ← prod_smul]
    exact prod_congr rfl fun i _ => (congrArg _ (hV i _)).trans (map_smul _ _ _)

/-- The circle fixes no vector of its moving part but `0`. -/
theorem injective_generator_moving (hB : B.HasRealFibres E) (A : AssembledMap Γ m) :
    Injective (E.moving.generator A) := by
  obtain ⟨-, ε, h1, -, -⟩ := hB.moving
  refine (injective_iff_map_eq_zero _).2 fun x hx => (ε A).map_eq_zero_iff.1 (funext fun i => ?_)
  have h2 := congrFun (h1 A x) i
  rw [hx, map_zero] at h2
  exact (smul_eq_zero.1 ((smul_eq_zero.1 h2.symm).resolve_left Complex.I_ne_zero)).resolve_left i.2

variable [Nonempty (AssembledMap Γ m)] (hE : ∀ A, Injective (E.generator A))
  (hg : ∀ v, 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ m v)
include hE

/-- Torus bundles without negative weights and with the same real fibres have the same Euler
class. -/
private theorem eulerClass_eq_of_nonneg (hB : B.HasRealFibres E) (hB' : B'.HasRealFibres E)
    (h0 : ∀ i, 0 ≤ (B.weight i).re) (h0' : ∀ i, 0 ≤ (B'.weight i).re) :
    B.eulerClass hg = B'.eulerClass hg := by
  classical
  obtain ⟨hw, ε, h1, h2, h3⟩ := hB
  obtain ⟨hw', ε', h1', h2', h3'⟩ := hB'
  let F : NaturalRepresentation Γ m :=
    { space := fun A => B.fibre A.part
      action := fun A => B.torusAction A.part
      map := fun I => (B.map I.part I.isNodalIso).toLinearMap
      map_action := fun I x => funext fun i => map_smul ((B.bundle i).map _ _) _ _
      TendsTo := fun h x x₀ => B.TendsToVector h x x₀ }
  have hF : B.HasFibres F := ⟨fun _ => .refl ℂ _, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => .rfl⟩
  have h4 (A x) : ((ε A).symm ≪≫ₗ ε' A) (Complex.I • B.torusAction A.part x) =
      Complex.I • B'.torusAction A.part (((ε A).symm ≪≫ₗ ε' A) x) := by
    obtain ⟨y, rfl⟩ := (ε A).surjective x
    rw [← h1, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, h1']
  have hr {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  have h5 (A) (c : ℂ) (x : B.fibre A.part) :
      ((ε A).symm ≪≫ₗ ε' A) (c • x) = c • ((ε A).symm ≪≫ₗ ε' A) x := by
    refine map_smul_of_generator (k := fun i => (B.weight i).re) (k' := fun i => (B'.weight i).re)
      h0 h0' (fun i hi => subsingleton_of_forall_eq 0 fun v => ?_)
      ((ε A).symm ≪≫ₗ ε' A).toLinearMap (fun x => ?_) c x
    · have h6 : B.torusAction A.part (Pi.single i v) = 0 := funext fun j => by
        obtain rfl | hj := eq_or_ne j i
        · exact (congrArg (· • _) (Complex.ext hi (hw j) : B.weight j = 0)).trans (zero_smul ℂ _)
        · exact (congrArg (B.weight j • ·) (Pi.single_eq_of_ne (M := fun i => (B.bundle i).fibre
            (A.part (B.vertex i))) hj v)).trans (smul_zero _)
      have h7 : (ε A).symm (Pi.single i v) = 0 := hE A ((ε A).injective (by
        rw [h1, LinearEquiv.apply_symm_apply, h6, smul_zero, map_zero, map_zero]))
      exact (Pi.single_eq_same (M := fun i => (B.bundle i).fibre (A.part (B.vertex i))) i
        v).symm.trans (congrFun ((ε A).symm.map_eq_zero_iff.1 h7) i)
    · refine Eq.trans (congrArg _ (funext fun i => ?_)) ((h4 A x).trans (funext fun j => ?_))
      · exact congrArg (fun w : ℂ => Complex.I • w • x i) (hr (hw i))
      · exact congrArg (fun w : ℂ => Complex.I • w • ((ε A).symm ≪≫ₗ ε' A) x j)
          (hr (hw' j)).symm
  refine hF.eulerClass_eq ⟨fun A => { ((ε A).symm ≪≫ₗ ε' A) with map_smul' := h5 A },
    fun A x => ?_, fun I x => ?_, fun H x x₀ => ?_⟩ hg
  · exact smul_right_injective _ Complex.I_ne_zero ((h5 A _ _).symm.trans (h4 A x))
  · obtain ⟨y, rfl⟩ := (ε _).surjective x
    refine Eq.trans ?_ ((h2' I y).trans (congrArg _ (congrArg (ε' _) ?_)))
    · exact congrArg (ε' _) (((ε _).symm_apply_eq).2 (h2 I y).symm)
    · exact ((ε _).symm_apply_apply y).symm
  · refine Iff.trans ?_ (h3' H (fun k => (ε _).symm (x k)) ((ε _).symm x₀))
    rw [h3 H]
    simp only [LinearEquiv.apply_symm_apply]
    rfl

/-- **The Euler class of a torus bundle is determined by its real fibres**, if the circle fixes no
vector but `0`, up to the orientation: if the planes that the circle turns in the negative sense
change their orientation, it is the same for all bundles with these real fibres. -/
theorem eulerClass_eq (hB : B.HasRealFibres E) (hB' : B'.HasRealFibres E) :
    (-1 : ℂ) ^ B.negativeRank • B.eulerClass hg =
      (-1 : ℂ) ^ B'.negativeRank • B'.eulerClass hg := by
  obtain ⟨B₁, h1, h2, h3⟩ := hB.exists_nonneg
  obtain ⟨B₁', h1', h2', h3'⟩ := hB'.exists_nonneg
  rw [← h3, ← h3', eulerClass_eq_of_nonneg hE hg h2 h2' h1 h1']

omit hE in
/-- **The Euler class of the moving part** is determined by the real fibres in the same way. -/
theorem eulerClass_moving_eq (hB : B.HasRealFibres E.moving) (hB' : B'.HasRealFibres E) :
    (-1 : ℂ) ^ B.negativeRank • B.eulerClass hg =
      (-1 : ℂ) ^ B'.negativeRank • B'.moving.eulerClass hg := by
  rw [← B'.negativeRank_moving]
  exact eulerClass_eq hB'.injective_generator_moving hg hB hB'.moving

end HasRealFibres

end FixedMaps.TorusBundle

end GromovWitten
