import Canon.Lemmas.BandInsulator.GradedModel
import Canon.Lemmas.BandInsulator.KHom
import Canon.Lemmas.KTheory.KaroubiInverse

/-!
# Even and odd parts of graded twisted bundles

If no element is odd, a twisted bundle has the two constant gradations, and over a compact space a
graded twisted bundle is the direct sum of an even and an odd one.

## Main definitions

* `KTheory.GradedTwistedBundle.even`, `KTheory.GradedTwistedBundle.odd`: the constant gradations.

## Main results

* `KTheory.GradedTwistedBundle.exists_even_odd`: the two parts.
* `KTheory.GradedTwistedBundle.IsDirectSum.even_part`: the even part of a direct sum.
-/

noncomputable section

open Bundle Matrix

namespace KTheory

variable {τ : EquivariantTwist}

/-- The zero section is continuous. -/
theorem continuous_zeroVector {X : Type} [TopologicalSpace X] (ξ : ComplexVectorBundle X) :
    Continuous fun x => (⟨x, 0⟩ : TotalSpace ℂ ξ.E) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, -, -, -, hψ⟩ := ξ.locallyTrivial x₀
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hx)
  exact (hψ.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : F))))
    fun y hy => ⟨hy, Set.mem_univ _⟩).congr fun y _ => by simp

namespace TwistedBundle

section Parity

variable (hc : τ.paritySign = 1) (E : TwistedBundle τ)

/-- The gradation by one sign, when no element is odd. -/
def constGradation (s : ℤˣ) : E.Gradation where
  toFun _ := ((s : ℤ) : ℂ) • LinearMap.id
  toFun_toFun x v := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  continuous_toFun := (continuous_total_lincomb E.bundle E.bundle.continuous_proj
    (continuous_const (y := ((s : ℤ) : ℂ))) (continuous_const (y := (0 : ℂ))) continuous_id
      continuous_id).congr fun p => by simp
  op_toFun e {x y} h v := by
    rw [hc]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp

end Parity

/-- A sum map carries the action backwards. -/
theorem IsSumMap.symm_op {E F F' : TwistedBundle τ}
    {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x × F'.bundle.E x} (hf : E.IsSumMap F F' f)
    (e : τ.extension.carrier) {x y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) x)
    (w : F.bundle.E x × F'.bundle.E x) :
    (f y).symm (F.op e h w.1, F'.op e h w.2) = E.op e h ((f x).symm w) := by
  rw [LinearEquiv.symm_apply_eq, hf.2.2, LinearEquiv.apply_symm_apply]

end TwistedBundle

namespace GradedTwistedBundle

open TwistedBundle

variable (hc : τ.paritySign = 1)

/-- The even graded bundle of a twisted bundle, when no element is odd. -/
abbrev even (E : TwistedBundle τ) : GradedTwistedBundle τ (.trivial τ) :=
  .ofGradation (E.constGradation hc 1)

/-- The odd one. -/
abbrev odd (E : TwistedBundle τ) : GradedTwistedBundle τ (.trivial τ) :=
  .ofGradation (E.constGradation hc (-1))

variable {hc}

/-- The even vectors of a bundle with an even and an odd part. -/
theorem grading_eq_self_iff {P : GradedTwistedBundle τ (.trivial τ)} {Q R : TwistedBundle τ}
    {s : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ] Q.bundle.E x × R.bundle.E x}
    (hs : ∀ x v, s x (P.grading.toFun x v) =
      ((even hc Q).grading.toFun x (s x v).1, (odd hc R).grading.toFun x (s x v).2))
    {x : τ.space} {v : P.toTwistedBundle.bundle.E x} :
    P.grading.toFun x v = v ↔ (s x v).2 = 0 := by
  have h : s x (P.grading.toFun x v) = ((s x v).1, -(s x v).2) := by
    rw [hs]
    simp [constGradation]
  have : IsAddTorsionFree (R.bundle.E x) := .of_isTorsionFree ℂ _
  rw [← (s x).injective.eq_iff, h, Prod.ext_iff]
  exact ⟨fun h => self_eq_neg.1 h.2.symm, fun h => ⟨rfl, by simp [h]⟩⟩

/-- **The even part of a direct sum**: the even parts of the summands. -/
theorem IsDirectSum.even_part {P P₁ P₂ : GradedTwistedBundle τ (.trivial τ)}
    (h : P.IsDirectSum P₁ P₂) {Q R Q₁ R₁ Q₂ R₂ : TwistedBundle τ}
    (hs : P.IsDirectSum (even hc Q) (odd hc R))
    (h₁ : P₁.IsDirectSum (even hc Q₁) (odd hc R₁)) (h₂ : P₂.IsDirectSum (even hc Q₂) (odd hc R₂)) :
    (even hc Q).IsDirectSum (even hc Q₁) (even hc Q₂) := by
  obtain ⟨f, hf, hfg, -⟩ := h
  obtain ⟨s, hs, hsg, -⟩ := hs
  obtain ⟨s₁, hs₁, hsg₁, -⟩ := h₁
  obtain ⟨s₂, hs₂, hsg₂, -⟩ := h₂
  let A := fun x => ((LinearMap.fst ℂ _ _ ∘ₗ (s₁ x).toLinearMap).prodMap
    (LinearMap.fst ℂ _ _ ∘ₗ (s₂ x).toLinearMap)) ∘ₗ (f x).toLinearMap ∘ₗ
      (s x).symm.toLinearMap ∘ₗ LinearMap.inl ℂ _ _
  let B := fun x => LinearMap.fst ℂ _ _ ∘ₗ (s x).toLinearMap ∘ₗ (f x).symm.toLinearMap ∘ₗ
    ((s₁ x).symm.toLinearMap ∘ₗ LinearMap.inl ℂ _ _).prodMap
      ((s₂ x).symm.toLinearMap ∘ₗ LinearMap.inl ℂ _ _)
  have hA : ∀ x v, A x v = ((s₁ x (f x ((s x).symm (v, 0))).1).1,
    (s₂ x (f x ((s x).symm (v, 0))).2).1) := fun _ _ => rfl
  have hB : ∀ x w, B x w = (s x ((f x).symm ((s₁ x).symm (w.1, 0), (s₂ x).symm (w.2, 0)))).1 :=
    fun _ _ => rfl
  have hη : ∀ x u, P.grading.toFun x u = u ↔ P₁.grading.toFun x (f x u).1 = (f x u).1 ∧
      P₂.grading.toFun x (f x u).2 = (f x u).2 := fun x u => by
    rw [← (f x).injective.eq_iff, hfg, Prod.ext_iff]
  have h0 : ∀ x (v : Q.bundle.E x), (s x ((s x).symm (v, 0))).2 = 0 := fun x v => by
    rw [LinearEquiv.apply_symm_apply]
  have h1 : ∀ x (v : Q₁.bundle.E x), (s₁ x ((s₁ x).symm (v, 0))).2 = 0 := fun x v => by
    rw [LinearEquiv.apply_symm_apply]
  have h2 : ∀ x (v : Q₂.bundle.E x), (s₂ x ((s₂ x).symm (v, 0))).2 = 0 := fun x v => by
    rw [LinearEquiv.apply_symm_apply]
  have hAB : ∀ x v, B x (A x v) = v := fun x v => by
    obtain ⟨k₁, k₂⟩ := (hη x _).1 ((grading_eq_self_iff hsg).2 (h0 x v))
    rw [grading_eq_self_iff hsg₁] at k₁
    rw [grading_eq_self_iff hsg₂] at k₂
    have e₁ := ((s₁ x).symm_apply_eq (x := ((s₁ x _).1, 0))).2 (Prod.ext rfl k₁.symm)
    have e₂ := ((s₂ x).symm_apply_eq (x := ((s₂ x _).1, 0))).2 (Prod.ext rfl k₂.symm)
    rw [hB, hA, e₁, e₂, Prod.mk.eta, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have hBA : ∀ x w, A x (B x w) = w := fun x w => by
    have k := (grading_eq_self_iff hsg).1 ((hη x ((f x).symm ((s₁ x).symm (w.1, 0),
      (s₂ x).symm (w.2, 0)))).2 (by
        rw [LinearEquiv.apply_symm_apply]
        exact ⟨(grading_eq_self_iff hsg₁).2 (h1 x _), (grading_eq_self_iff hsg₂).2 (h2 x _)⟩))
    have e := ((s x).symm_apply_eq (x := ((s x _).1, 0))).2 (Prod.ext rfl k.symm)
    rw [hB, hA, e, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  let L : ∀ x, Q.bundle.E x ≃ₗ[ℂ] Q₁.bundle.E x × Q₂.bundle.E x := fun x =>
    .ofLinearMap (A x) (B x) (LinearMap.ext (hBA x)) (LinearMap.ext (hAB x))
  have hd := fun E F : TwistedBundle τ => RealBundle.sum_isInducing E.bundle F.bundle
  have hi : ∀ E F : TwistedBundle τ, Continuous fun p : TotalSpace ℂ E.bundle.E =>
      (⟨p.proj, (p.snd, 0)⟩ : TotalSpace ℂ (E.bundle.whitneySum F.bundle).E) := fun E F =>
    (hd E F).continuous_iff.2
      (continuous_id.prodMk ((continuous_zeroVector F.bundle).comp E.bundle.continuous_proj))
  refine Supplements.isDirectSum_iff.2 ⟨L, ⟨?_, ?_, fun e {x y} h v => ?_⟩, fun x v => ?_⟩
  · have h := (hd _ _).continuous.comp (hf.1.comp (hs.2.1.comp (hi Q R)))
    exact (hd _ _).continuous_iff.2
      ((continuous_fst.comp ((hd _ _).continuous.comp (hs₁.1.comp (continuous_fst.comp h)))).prodMk
        (continuous_fst.comp ((hd _ _).continuous.comp (hs₂.1.comp (continuous_snd.comp h)))))
  · have h := (hd Q₁ Q₂).continuous
    have hg : Continuous fun p : TotalSpace ℂ (Q₁.bundle.whitneySum Q₂.bundle).E =>
        (⟨p.proj, ((s₁ p.proj).symm (p.snd.1, 0), (s₂ p.proj).symm (p.snd.2, 0))⟩ :
          TotalSpace ℂ (P₁.toTwistedBundle.bundle.whitneySum P₂.toTwistedBundle.bundle).E) :=
      (hd _ _).continuous_iff.2 ((hs₁.2.1.comp ((hi Q₁ R₁).comp (continuous_fst.comp h))).prodMk
        (hs₂.2.1.comp ((hi Q₂ R₂).comp (continuous_snd.comp h))))
    exact continuous_fst.comp ((hd _ _).continuous.comp (hs.1.comp (hf.2.1.comp hg)))
  · change A y (Q.op e h v) = (Q₁.op e h (A x v).1, Q₂.op e h (A x v).2)
    rw [hA, hA, ← map_zero (R.op e h), hs.symm_op e h (v, 0), hf.2.2, hs₁.2.2, hs₂.2.2]
  · simp [constGradation]

end GradedTwistedBundle

open FreeFermion (cj cjVec sgn)

section Halves

variable {n : Type} [Fintype n] [DecidableEq n] {G P : Matrix n n ℂ}

/-- The projection to the part of `P` on which `G` is a sign. -/
def halfProj (s : ℤˣ) (G P : Matrix n n ℂ) : Matrix n n ℂ := ((2⁻¹ : ℝ) : ℂ) • (P + sgn s • (G * P))

omit [DecidableEq n] in
/-- The two parts add up. -/
theorem halfProj_add (G P : Matrix n n ℂ) : halfProj 1 G P + halfProj (-1) G P = P := by
  simp only [halfProj, FreeFermion.sgn_one, FreeFermion.sgn_neg_one]
  module

/-- They are complementary projections. -/
theorem halfProj_mul (hG : G * G = 1) (hP : P * P = P) (h : G * P = P * G) (s t : ℤˣ) :
    halfProj s G P * halfProj t G P = if s = t then halfProj s G P else 0 := by
  have h1 : P * (G * P) = G * P := by rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hP]
  have h2 : G * P * P = G * P := by rw [Matrix.mul_assoc, hP]
  have h3 : G * P * (G * P) = P := by
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  simp only [halfProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hP, h1, h2,
    h3]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp <;> module

omit [DecidableEq n] in
/-- They are Hermitian. -/
theorem isHermitian_halfProj (hG : G.IsHermitian) (hP : P.IsHermitian) (h : G * P = P * G)
    (s : ℤˣ) : (halfProj s G P).IsHermitian := by
  rw [halfProj, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
    conjTranspose_mul, hG.eq, hP.eq, h]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

omit [DecidableEq n] in
/-- They are parts of `P`. -/
theorem mul_halfProj (hP : P * P = P) (h : G * P = P * G) (s : ℤˣ) :
    P * halfProj s G P = halfProj s G P := by
  rw [halfProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, hP, ← Matrix.mul_assoc, ← h,
    Matrix.mul_assoc, hP]

/-- On each part `G` is the sign. -/
theorem halfProj_mul_right (hG : G * G = 1) (h : G * P = P * G) (s : ℤˣ) :
    halfProj s G P * G = sgn s • halfProj s G P := by
  have h3 : G * P * G = P := by rw [h, Matrix.mul_assoc, hG, Matrix.mul_one]
  rw [halfProj, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, h3, ← h]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> module

end Halves

/-- If no element is odd, the parts of an invariant projection are invariant. -/
theorem TwistFrame.isEven_halfProj {n : Type} [Fintype n] [DecidableEq n] (M : TwistFrame τ n)
    (hc : τ.paritySign = 1) {G : Matrix n n ℂ} {P : τ.space → Matrix n n ℂ}
    (hG : M.IsOdd fun _ => G) (hP : M.IsEven P) (s : ℤˣ) :
    M.IsEven fun x => halfProj s G (P x) := by
  refine ⟨(hP.1.add (((continuous_const (y := G)).matrix_mul hP.1).const_smul (sgn s))).const_smul
    ((2⁻¹ : ℝ) : ℂ), fun e x => ?_⟩
  have h := hG.2 e x
  rw [EquivariantTwist.parity, hc, MonoidHom.one_apply, FreeFermion.sgn_one, one_smul] at h
  simp only [halfProj, FreeFermion.cj_real_smul, FreeFermion.cj_add, FreeFermion.cj_sgn_smul,
    FreeFermion.cj_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hP.2 e x]
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hP.2 e x, Matrix.mul_assoc]

namespace GradedTwistedBundle

open TwistedBundle

variable (hc : τ.paritySign = 1)

/-- **The even and the odd part** of a graded twisted bundle. -/
theorem exists_even_odd [CompactSpace τ.space] [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)]
    (P : GradedTwistedBundle τ (.trivial τ)) :
    ∃ Q R : TwistedBundle τ, P.IsDirectSum (even hc Q) (odd hc R) := by
  classical
  obtain ⟨n, _, _, M, G, e, hG, hG2, hGo, he, heη, hP, hcomm⟩ :=
    exists_graded_embedding (E := P.toTwistedBundle) P.grading
  have hp := e.isProjTo_proj
  let B : ℤˣ → BandFrame τ n := fun s => M.band (M.isEven_halfProj hc hGo hP s)
    (fun x => isHermitian_halfProj hG (hp x).herm (hcomm x) s)
    fun x => (halfProj_mul hG2 (hp x).idem (hcomm x) s s).trans (if_pos rfl)
  let K : ℤˣ → τ.space → Matrix n n ℂ := fun s x => halfProj s G (e.proj x)
  have hK : ∀ s t x, K s x * K t x = if s = t then K s x else 0 := fun s t x =>
    halfProj_mul hG2 (hp x).idem (hcomm x) s t
  have hfix : ∀ s x (a : (B s).twisted.bundle.E x), K s x *ᵥ a.1 = a.1 := fun s x a =>
    (FreeFermion.mem_range_mulVecLin_iff ((B s).idem x)).1 a.2
  have h0 : ∀ s x (a : (B s).twisted.bundle.E x), K (-s) x *ᵥ a.1 = 0 := fun s x a => by
    rw [← hfix, mulVec_mulVec, hK, if_neg (by simp), zero_mulVec]
  have hproj : ∀ s x (a : (B s).twisted.bundle.E x), e.proj x *ᵥ a.1 = a.1 := fun s x a => by
    rw [← hfix, mulVec_mulVec, mul_halfProj (hp x).idem (hcomm x)]
  have hsum : ∀ x (v : P.toTwistedBundle.bundle.E x),
      K 1 x *ᵥ e.map x v + K (-1) x *ᵥ e.map x v = e.map x v := fun x v => by
    rw [← add_mulVec, halfProj_add]
    exact ((hp x).fixed _).2 ⟨v, rfl⟩
  let T : ∀ s x, P.toTwistedBundle.bundle.E x →ₗ[ℂ] (B s).twisted.bundle.E x := fun s x =>
    LinearMap.codRestrict _ ((K s x).mulVecLin ∘ₗ e.map x) fun v => ⟨e.map x v, rfl⟩
  have hT : ∀ s x v, (T s x v).1 = K s x *ᵥ e.map x v := fun _ _ _ => rfl
  have hb : ∀ x, Function.Bijective ((T 1 x).prod (T (-1) x)) := fun x => by
    refine ⟨fun v w h => e.inj x ((hsum x v).symm.trans
      ((congrArg (fun p => p.1.1 + p.2.1) h).trans (hsum x w))), fun w => ?_⟩
    obtain ⟨v, hv⟩ := ((hp x).fixed _).1 (show e.proj x *ᵥ (w.1.1 + w.2.1) = w.1.1 + w.2.1 by
      rw [mulVec_add, hproj, hproj])
    refine ⟨v, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · refine (congrArg (K 1 x *ᵥ ·) hv).trans ?_
      have h := h0 (-1) x w.2
      rw [neg_neg] at h
      rw [mulVec_add, hfix, h, add_zero]
    · refine (congrArg (K (-1) x *ᵥ ·) hv).trans ?_
      rw [mulVec_add, hfix, h0 1 x w.1, zero_add]
  let f : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ]
    (B 1).twisted.bundle.E x × (B (-1)).twisted.bundle.E x := fun x => .ofBijective _ (hb x)
  have hd := fun s => FreeFermion.rangeBundle_isInducing (P := (B s).P)
    (hc := (B s).P.continuous) (hP := (B s).idem)
  have hS := RealBundle.sum_isInducing (B 1).twisted.bundle (B (-1)).twisted.bundle
  have hTc : ∀ s, Continuous fun p : TotalSpace ℂ P.toTwistedBundle.bundle.E =>
      (⟨p.proj, T s p.proj p.snd⟩ : TotalSpace ℂ (B s).twisted.bundle.E) := fun s =>
    (hd s).continuous_iff.2 (P.toTwistedBundle.bundle.continuous_proj.prodMk
      (((B s).P.continuous.comp P.toTwistedBundle.bundle.continuous_proj).matrix_mulVec
        e.continuous))
  refine ⟨(B 1).twisted, (B (-1)).twisted, Supplements.isDirectSum_iff.2 ⟨f,
    ⟨hS.continuous_iff.2 ((hTc 1).prodMk (hTc (-1))), ?_, fun g {x y} h v => ?_⟩,
    fun x v => ?_⟩⟩
  · have h : ∀ x w, e.map x ((f x).symm w) = w.1.1 + w.2.1 := fun x w =>
      (hsum x _).symm.trans (congrArg (fun p => p.1.1 + p.2.1) ((f x).apply_symm_apply w))
    refine e.isInducing.continuous_iff.2 (Continuous.congr (f := fun p => (p.proj, p.snd.1.1 +
      p.snd.2.1)) ?_ fun p => Prod.ext rfl (h _ _).symm)
    have h₁ := (hd 1).continuous.comp (continuous_fst.comp hS.continuous)
    have h₂ := (hd (-1)).continuous.comp (continuous_snd.comp hS.continuous)
    exact (continuous_fst.comp h₁).prodMk ((continuous_snd.comp h₁).add (continuous_snd.comp h₂))
  · have key : ∀ s, T s y (P.toTwistedBundle.op g h v) = (B s).twisted.op g h (T s x v) :=
        fun s => by
      refine Subtype.ext ?_
      change K s y *ᵥ e.map y _ = (M.U g x * cj _ (K s x)) *ᵥ cjVec _ (K s x *ᵥ e.map x v)
      rw [he g h v, ← FreeFermion.cj_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
        ← FreeFermion.cj_mul, hK, if_pos rfl, (M.isEven_halfProj hc hGo hP s).2 g x, h]
    exact Prod.ext (key 1) (key (-1))
  · have key : ∀ s, T s x (P.grading.toFun x v) =
        ((B s).twisted.constGradation hc s).toFun x (T s x v) := fun s => Subtype.ext (by
      change K s x *ᵥ e.map x _ = sgn s • (K s x *ᵥ e.map x v)
      rw [heη, mulVec_mulVec, halfProj_mul_right hG2 (hcomm x), smul_mulVec])
    exact Prod.ext (key 1) (key (-1))

end GradedTwistedBundle

end KTheory

end
