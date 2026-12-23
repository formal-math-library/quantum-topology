import Canon.Lemmas.FurtherNotions.FredholmK.Chain
import Canon.Lemmas.FurtherNotions.FredholmK.Isomorphism

/-!
# Kernels of Fredholm families

Every graded twisted bundle over a compact Hausdorff space is the kernel of a family of odd Fredholm
operators.  Its class in Karoubi's group is that of each such family.

## Main definitions

* `FurtherNotions.TwistedFredholm.HasKernel`: a graded twisted bundle is the kernel of a family.

## Main results

* `KTheory.KaroubiK.exists_addEquiv_ofGraded`: the class of a graded twisted bundle is that of the
  families with this kernel.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace

namespace FurtherNotions

variable {τ : EquivariantTwist}

/-- The graded twisted bundle `T` is the kernel of a family of odd Fredholm operators: it embeds in
the Hilbert bundle, equivariantly and with its gradation, the operators are zero on it and
involutions on the orthogonal complement. -/
def TwistedFredholm.HasKernel (P : TwistedFredholm τ) (T : GradedTwistedBundle τ (.trivial τ)) :
    Prop :=
  ∃ ψ : ∀ x, T.bundle.E x →ₗ[ℂ] P.bundle.fiber,
    (∀ x, Function.Injective (ψ x)) ∧
    Continuous (fun p : TotalSpace ℂ T.bundle.E => ψ p.proj p.snd) ∧
    (∀ e x v, ψ _ (T.op e rfl v) = P.bundle.op e x (ψ x v)) ∧
    (∀ x v, ψ x (T.grading.toFun x v) = P.bundle.grading x (ψ x v)) ∧
    (∀ x v, P.operator.toFun x (ψ x v) = 0) ∧
    ∀ x w, (∀ v, ⟪ψ x v, w⟫_ℂ = 0) → P.operator.toFun x (P.operator.toFun x w) = w

namespace TwistedHilbertBundle.OddFredholm

variable {H : TwistedHilbertBundle τ} (F : H.OddFredholm) {x : τ.space} {r : ℝ} {v : H.fiber}

/-- A function of an operator on an eigenvector. -/
lemma cfc_apply_of_eigen {f : ℝ → ℝ} (hf : Continuous f) (h : F.toFun x v = (r : ℂ) • v) :
    cfc f (F.toFun x) v = (f r : ℂ) • v := by
  have h₁ := map_cfc_of_intertwine (A := algebraMap ℝ (ℂ →L[ℂ] ℂ) r)
    (.algebraMap _ (.all r)) (F.isSelfAdjoint x)
    (W := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ) (fun z => ?_) hf 1
  · rw [cfc_algebraMap] at h₁
    simpa [Algebra.algebraMap_eq_smul_one] using h₁.symm
  · show (r • z) • v = F.toFun x (z • v)
    rw [map_smul, h, smul_smul, mul_comm, Complex.real_smul]

/-- The second gradation on an eigenvector. -/
lemma rotated_of_eigen (h : F.toFun x v = (r : ℂ) • v) : F.rotated x v =
    -((Real.cos (Real.pi * r) : ℂ) • H.grading x v + (Real.sin (Real.pi * r) : ℂ) • v) := by
  rw [← F.turned_id]
  show -(H.grading x (cfc (fun t => Real.cos (Real.pi * t)) (F.toFun x) v) +
    cfc (fun t => Real.sin (Real.pi * t)) (F.toFun x) v) = _
  rw [F.cfc_apply_of_eigen (by fun_prop) h, F.cfc_apply_of_eigen (by fun_prop) h, map_smul]

end TwistedHilbertBundle.OddFredholm

namespace TwistedFredholm

/-- A graded twisted bundle that is the kernel, with its gradation and the opposite one, is the
difference of the two gradations of the family. -/
lemma HasKernel.hasDifference {P : TwistedFredholm τ} {T : GradedTwistedBundle τ (.trivial τ)}
    (h : P.HasKernel T) : P.HasDifference ⟨T.toTwistedBundle, T.grading, -T.grading⟩ := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨ψ, h₁, h₂, h₃, h₄, fun x v => ?_, fun x w hw => ?_⟩
  · refine (map_neg (ψ x) _).trans ?_
    rw [h₄, P.operator.rotated_of_eigen (r := 0) (by simp [h₅])]
    simp
  · have h := h₆ x w hw
    have e₁ := P.operator.rotated_of_eigen (x := x) (r := 1) (v := w + P.operator.toFun x w)
      (by simp [h, add_comm])
    have e₂ := P.operator.rotated_of_eigen (x := x) (r := -1) (v := w - P.operator.toFun x w)
      (by simp [h])
    simp only [map_add, map_sub, mul_one, mul_neg, Real.cos_neg, Real.sin_neg, Real.cos_pi,
      Real.sin_pi, neg_zero, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero] at e₁ e₂
    linear_combination (norm := module) (1 / 2 : ℂ) • e₁ + (1 / 2 : ℂ) • e₂

end TwistedFredholm

namespace TwistedHilbertBundle.Hopping

variable {H : TwistedHilbertBundle τ} (D : H.Hopping) {x : τ.space}

/-- Vectors at the first site without a partner are in the kernel. -/
lemma chainOperator_single {v : H.fiber} (h : D.onsite x v = 0) (h' : D.intra x v = 0) :
    D.chainOperator x (Copies.single (0, false) v) = 0 := by
  refine Copies.ext fun i => (D.chainOperator_apply x _ i).trans ?_
  obtain ⟨_ | n, _ | _⟩ := i <;> simp [Copies.single_apply, Site.link, Site.mate, h, h'] <;> rfl

/-- Away from these vectors the operator is an involution. -/
lemma chainOperator_chainOperator {f : Copies Site H.fiber}
    (h : D.inter x (D.inter x (f (0, false))) = 0) :
    D.chainOperator x (D.chainOperator x f) = f := by
  have e : D.chainOperator x (D.chainOperator x f) - f =
      -Copies.single (0, false) (D.inter x (D.inter x (f (0, false)))) :=
    DFunLike.congr_fun (D.chainOperator_sq x) f
  rwa [h, map_zero, neg_zero, sub_eq_zero] at e

end TwistedHilbertBundle.Hopping

section Band

open FreeFermion (cj cjVec sgn)

variable {n : Type} [Fintype n] [DecidableEq n] {M : TwistFrame τ n} {s p : τ.space → Matrix n n ℂ}

lemma isOdd_mul (hs : M.IsOdd s) (hp : M.IsEven p) : M.IsOdd fun x => s x * p x :=
  ⟨hs.1.matrix_mul hp.1, fun e x => by
    rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, hs.2, smul_mul, Matrix.mul_assoc, hp.2,
      ← Matrix.mul_assoc]⟩

lemma isEven_one_sub (hp : M.IsEven p) : M.IsEven fun x => 1 - p x :=
  ⟨continuous_const.sub hp.1, fun e x => by
    rw [FreeFermion.cj_sub, FreeFermion.cj_one, Matrix.mul_sub, Matrix.sub_mul, hp.2,
      Matrix.mul_one, Matrix.one_mul]⟩

lemma euclid_euclid_eq_zero {A B : Matrix n n ℂ} (h : A * B = 0)
    (v : EuclideanSpace ℂ n) : euclid A (euclid B v) = 0 := by
  rw [← euclid_mul, h]
  simp [euclid_apply]

lemma euclid_sq_add_sq {A B : Matrix n n ℂ} (h : A * A + B * B = 1) (v : EuclideanSpace ℂ n) :
    0 + euclid A (euclid A v) + euclid B (euclid B v) = v := by
  rw [zero_add, ← euclid_mul, ← euclid_mul, eq_sub_of_add_eq' h]
  simp [euclid_apply, sub_mulVec]

/-- The coefficients of a chain with the kernel `p`. -/
def bandHopping (hs : M.IsSign s) (hp : M.IsEven p) (hh : ∀ x, (p x).IsHermitian)
    (hi : ∀ x, p x * p x = p x) (hc : ∀ x, Commute (p x) (s x)) : (frameBundle M hs).Hopping :=
  have hq x : Commute (1 - p x) (s x) := (Commute.one_left _).sub_left (hc x)
  have h {x} {a : Matrix n n ℂ} (ha : Commute a (s x)) (b : Matrix n n ℂ) :
      (s x * a) * (s x * b) = a * b := by rw [ha.mul_mul_mul_comm, hs.sq, one_mul]
  { onsite := 0
    intra := ⟨fun x => euclid (s x * (1 - p x)),
      continuous_euclid.comp (isOdd_mul hs.odd (isEven_one_sub hp)).1⟩
    inter := ⟨fun x => euclid (s x * p x), continuous_euclid.comp (isOdd_mul hs.odd hp).1⟩
    onsite_isField := ⟨fun _ => .zero _, fun _ _ _ => by simp⟩
    intra_isField := ⟨fun x => isSelfAdjoint_euclid
        (((hs.herm x).commute_iff (isHermitian_one.sub (hh x))).1 (hq x).symm),
      frameOp_euclid (isOdd_mul hs.odd (isEven_one_sub hp))⟩
    inter_isField := ⟨fun x => isSelfAdjoint_euclid
      (((hs.herm x).commute_iff (hh x)).1 (hc x).symm), frameOp_euclid (isOdd_mul hs.odd hp)⟩
    onsite_grading := fun _ _ => by simp
    intra_grading := fun x v => by
      refine (euclid_mul _ _ _).symm.trans (Eq.trans ?_ (euclid_mul _ _ _))
      rw [Matrix.mul_assoc, (hq x).eq]
    inter_grading := fun x v => by
      refine (euclid_mul _ _ _).symm.trans (Eq.trans ?_ (euclid_mul _ _ _))
      rw [Matrix.mul_assoc, (hc x).eq]
    onsite_intra := fun _ _ => by simp
    onsite_inter := fun _ _ => by simp
    intra_inter := fun x => euclid_euclid_eq_zero (by rw [h (hq x), sub_mul, hi, one_mul, sub_self])
    inter_intra := fun x => euclid_euclid_eq_zero (by rw [h (hc x), mul_sub, hi, mul_one, sub_self])
    sum_sq := fun x => euclid_sq_add_sq (by
      rw [h (hq x), h (hc x), hi, IsIdempotentElem.one_sub (hi x), sub_add_cancel])
    isCompactOperator := fun _ => isCompactOperator_frameBundle hs _ }

end Band

/-- Every graded twisted bundle over a compact Hausdorff space is the kernel of a family. -/
theorem TwistedFredholm.exists_hasKernel [CompactSpace τ.space] [T2Space τ.space]
    [τ.kernel.FiniteIndex] (T : GradedTwistedBundle τ (.trivial τ)) :
    ∃ P : TwistedFredholm τ, P.HasKernel T := by
  classical
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  obtain ⟨n, _, _, M, G, e, hG, hG2, hGo, he, heη, hP, hc⟩ :=
    exists_graded_embedding (E := T.toTwistedBundle) T.grading
  have hs : M.IsSign fun _ => G := ⟨hGo, fun _ => hG, fun _ => hG2⟩
  let D := bandHopping hs hP (fun x => (e.isProjTo_proj x).herm) (fun x => (e.isProjTo_proj x).idem)
    fun x => (hc x).symm
  refine ⟨⟨_, D.operator⟩, fun x => (Copies.single (0, false)).toLinearMap.comp
    ((WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.toLinearMap.comp (e.map x)), fun x => ?_, ?_,
    fun g x v => ?_, fun x v => ?_, fun x v => ?_, fun x w hw => ?_⟩
  · refine fun v w h => e.inj x ((WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.injective ?_)
    have h' := congrArg (fun f : Copies Site (EuclideanSpace ℂ n) => f (0, false)) h
    exact (Copies.single_apply _ _ _).symm.trans (h'.trans (Copies.single_apply _ _ _))
  · exact (Copies.single (0, false)).continuous.comp ((PiLp.continuous_toLp 2 _).comp e.continuous)
  · refine Copies.ext fun i => ?_
    show Copies.single (0, false) (WithLp.toLp 2 (e.map _ (T.op g rfl v))) i =
      frameOp M g x (Copies.single (0, false) (WithLp.toLp 2 (e.map x v)) i)
    rw [Copies.single_apply, Copies.single_apply, he]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  · refine Copies.ext fun i => ?_
    refine Eq.trans ?_ ((frameBundle M hs).chainGrading_apply x _ i).symm
    show Copies.single (0, false) (WithLp.toLp 2 (e.map x (T.grading.toFun x v))) i =
      bif i.2 then -euclid G (Copies.single (0, false) (WithLp.toLp 2 (e.map x v)) i) else
        euclid G (Copies.single (0, false) (WithLp.toLp 2 (e.map x v)) i)
    rw [Copies.single_apply, Copies.single_apply, heη]
    obtain ⟨_ | m, _ | _⟩ := i <;> simp [euclid_apply]
  · refine D.chainOperator_single rfl ?_
    show euclid (G * (1 - e.proj x)) (WithLp.toLp 2 (e.map x v)) = 0
    simp [euclid_apply, ← mulVec_mulVec, sub_mulVec,
      ((e.isProjTo_proj x).fixed (e.map x v)).2 ⟨v, rfl⟩]
  · refine D.chainOperator_chainOperator ?_
    let u : EuclideanSpace ℂ n := (show Copies Site (EuclideanSpace ℂ n) from w) (0, false)
    have hu : euclid (e.proj x) u = 0 := by
      obtain ⟨v, hv⟩ := ((e.isProjTo_proj x).fixed (e.proj x *ᵥ u.ofLp)).1
        (by rw [mulVec_mulVec, (e.isProjTo_proj x).idem])
      have h : ⟪WithLp.toLp 2 (e.map x v), u⟫_ℂ = 0 :=
        (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : Site => EuclideanSpace ℂ n) (0, false)
          _ _).symm.trans (hw v)
      rw [hv] at h
      have h' := inner_euclid_left (e.proj x) (euclid (e.proj x) u) u
      rw [← euclid_mul, (e.isProjTo_proj x).idem, (e.isProjTo_proj x).herm.eq] at h'
      exact inner_self_eq_zero.1 (h'.symm.trans h)
    have h : euclid (G * e.proj x) u = 0 := by rw [euclid_mul, hu, map_zero]
    exact (congrArg (D.inter x) h).trans (map_zero (D.inter x))

end FurtherNotions

namespace KTheory.KaroubiK

open FurtherNotions

/-- **The class of a graded twisted bundle is that of the Fredholm families with this kernel.**
Karoubi's group is isomorphic to the group of Fredholm families, every triple having the class of
the families of which it is the difference.  Every graded twisted bundle is the kernel of a family,
and it has the class of each of these. -/
theorem exists_addEquiv_ofGraded (τ : EquivariantTwist) [CompactSpace τ.space] [T2Space τ.space]
    [τ.kernel.FiniteIndex] : ∃ Ψ : KaroubiK τ ≃+ FredholmK τ,
      (∀ (P : TwistedFredholm τ) (T : GradationTriple τ), P.HasDifference T → Ψ (mk T) = .mk P) ∧
      ∀ T : GradedTwistedBundle τ (.trivial τ), (∃ P : TwistedFredholm τ, P.HasKernel T) ∧
        ∀ P : TwistedFredholm τ, P.HasKernel T → Ψ (ofGraded T) = .mk P := by
  obtain ⟨Ψ, hΨ, -⟩ := FredholmK.existsUnique_addEquiv τ
  exact ⟨Ψ, hΨ, fun T => ⟨TwistedFredholm.exists_hasKernel T, fun P hP => hΨ P _ hP.hasDifference⟩⟩

end KTheory.KaroubiK

end
