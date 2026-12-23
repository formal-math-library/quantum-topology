import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Charts
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Product
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Universal
import Canon.Lemmas.FurtherNotions.FredholmK.Rotation
import Canon.Lemmas.FurtherNotions.FredholmK.Subbundle

/-!
# Families on locally trivial bundles come from product bundles

A family on a subbundle of a product bundle becomes a norm continuous family on a product bundle
when a family of involutions is added.

## Main definitions

* `FurtherNotions.LocalHilbertBundle.Embedding.absorbed`: the family on a product bundle.
* `FurtherNotions.LocalHilbertBundle.Embedding.graph`: the graph of a family as a subbundle.

## Main results

* `FurtherNotions.LocalHilbertBundle.Embedding.exists_toLocal_eq`: the class of a family on a subbundle
  comes from a family on a product bundle.
-/

noncomputable section

open KTheory Topology
open scoped InnerProductSpace

namespace FurtherNotions

open HilbertSum

variable {τ : EquivariantTwist}

/-- The exchange of the summands of a bundle and its opposite. -/
def TwistedHilbertBundle.exchange (H : TwistedHilbertBundle τ) :
    (H.prod H.opposite).OddFredholm where
  toFun := .const _ (turn 0 1 0)
  isSelfAdjoint _ := isSelfAdjoint_turn _ _ (.zero _)
  odd x v := sum_ext (by simp) (by simp)
  isCompactOperator x := by
    have h : turn 0 1 0 * turn 0 1 0 - 1 = (0 : WithLp 2 (H.fiber × H.fiber) →L[ℂ] _) :=
      ContinuousLinearMap.ext fun v => sum_ext (by simp) (by simp)
    exact (congrArg (fun A : _ →L[ℂ] _ => IsCompactOperator A) h).mpr isCompactOperator_zero
  op_toFun e x v := by
    rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with hc | hc
    · exact sum_ext (by simp [hc]) (by simp [hc])
    · exact sum_ext (by simp [hc]) (by simp [hc])

namespace TwistedHilbertBundle

variable (H : TwistedHilbertBundle τ) (x : τ.space) (w : WithLp 2 (H.fiber × H.fiber))

@[simp]
lemma fst_exchange : (H.exchange.toFun x w).fst = w.snd := (fst_turn _ _ _ _).trans (by simp)

@[simp]
lemma snd_exchange : (H.exchange.toFun x w).snd = w.fst := (snd_turn _ _ _ _).trans (by simp)

end TwistedHilbertBundle

namespace LocalHilbertBundle

/-- Sums of continuous sections are continuous. -/
lemma continuous_add {E : LocalHilbertBundle τ} {Z : Type} [TopologicalSpace Z] {f : Z → τ.space}
    {s t : Z → E.fiber} (hs : Continuous fun z => (⟨f z, s z⟩ : Total τ.space E.fiber))
    (ht : Continuous fun z => (⟨f z, t z⟩ : Total τ.space E.fiber)) :
    Continuous fun z => (⟨f z, s z + t z⟩ : Total τ.space E.fiber) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨U, φ, hx, h⟩ := E.exists_chart (f z)
  have h₁ := (h.continuousAt_iff hx).1 hs.continuousAt
  refine (h.continuousAt_iff hx).2 ⟨h₁.1, ?_⟩
  simp only [map_add]
  exact h₁.2.add ((h.continuousAt_iff hx).1 ht.continuousAt).2

end LocalHilbertBundle

section Slope

/-- The cosine of the angle of a slope. -/
def slopeCos (t : ℝ) : ℝ := (√(1 + t ^ 2))⁻¹

@[fun_prop]
lemma continuous_slopeCos : Continuous slopeCos :=
  (by fun_prop : Continuous fun t : ℝ => √(1 + t ^ 2)).inv₀ fun t => by positivity

lemma slopeCos_mul_self (t : ℝ) : slopeCos t * slopeCos t * (1 + t ^ 2) = 1 := by
  have h : 0 ≤ 1 + t ^ 2 := by positivity
  rw [slopeCos, ← mul_inv, Real.mul_self_sqrt h, inv_mul_cancel₀ (by positivity)]

lemma slopeCos_neg (t : ℝ) : slopeCos (-t) = slopeCos t := by simp [slopeCos]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {A : V →L[ℂ] V} (hA : IsSelfAdjoint A)

include hA

lemma cfc_slope_sq : cfc slopeCos A * cfc slopeCos A +
    cfc (fun t => t * slopeCos t) A * cfc (fun t => t * slopeCos t) A = 1 := by
  rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop), ← cfc_mul _ _ _ (by fun_prop) (by fun_prop),
    ← cfc_add _ _ _ (by fun_prop) (by fun_prop), ← cfc_const_one ℝ A]
  congr 1
  ext t
  linear_combination slopeCos_mul_self t

lemma cfc_slopeCos_mul : cfc slopeCos A * A = cfc (fun t => t * slopeCos t) A := by
  nth_rw 2 [← cfc_id' ℝ A]
  rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  simp only [mul_comm]

lemma cfc_slopeCos_sub : cfc slopeCos A - cfc (fun t => t * slopeCos t) A * A =
    cfc (fun t => -slopeCos t * (t * t - 1)) A := by
  nth_rw 3 [← cfc_id' ℝ A]
  rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop), ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
  congr 1
  ext t
  ring

lemma sub_cfc_slope : A - (cfc slopeCos A * cfc (fun t => t * slopeCos t) A +
      cfc (fun t => t * slopeCos t) A * cfc slopeCos A) =
    cfc (fun t => t * slopeCos t ^ 2 * (t * t - 1)) A := by
  nth_rw 1 [← cfc_id' ℝ A]
  rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop), ← cfc_mul _ _ _ (by fun_prop) (by fun_prop),
    ← cfc_add _ _ _ (by fun_prop) (by fun_prop), ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
  congr 1
  ext t
  linear_combination -t * slopeCos_mul_self t

end Slope

namespace LocalHilbertBundle.Embedding

open TwistedHilbertBundle (subSplitting fst_exchange snd_exchange mapC_mul_self
  continuous_toLocal_iff continuous_toLocal_proj)

variable {E : LocalHilbertBundle τ}

section Absorb

variable {D : TwistedHilbertBundle τ} (η : E.Embedding D) (F : E.OddFredholm) (J : D.OddFredholm)
  (hJ : ∀ x, J.toFun x * J.toFun x = 1)

/-- The family on a subbundle with a family of involutions on infinitely many copies, as a family on
infinitely many copies. -/
def absorbed : D.discrete.copies.OddFredholm :=
  (subSplitting η.isEven η.norm_map).iso.pull
    (F.toOddFredholm.prod
      (TwistedHilbertBundle.OddFredholm.copies (W := D.discrete) J.toLocal.toOddFredholm hJ))

/-- The part of an involution that leaves a subbundle. -/
def leave (x : τ.space) : D.fiber →L[ℂ] D.fiber :=
  J.toFun x ∘L η.toFun x ∘L (η.toFun x).adjoint -
    η.toFun x ∘L (η.toFun x).adjoint ∘L J.toFun x ∘L η.toFun x ∘L (η.toFun x).adjoint

/-- The difference of a family and the part of an involution on the subbundle. -/
def change (x : τ.space) : D.fiber →L[ℂ] D.fiber :=
  η.toFun x ∘L F.toFun x ∘L (η.toFun x).adjoint -
    η.toFun x ∘L (η.toFun x).adjoint ∘L J.toFun x ∘L η.toFun x ∘L (η.toFun x).adjoint

lemma adjoint_apply (x : τ.space) (v : E.fiber) : (η.toFun x).adjoint (η.toFun x v) = v :=
  DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (η.norm_map x)) v

lemma adjoint_leave (x : τ.space) : (η.leave J x).adjoint =
    η.toFun x ∘L (η.toFun x).adjoint ∘L J.toFun x -
      η.toFun x ∘L (η.toFun x).adjoint ∘L J.toFun x ∘L η.toFun x ∘L (η.toFun x).adjoint := by
  have h : (J.toFun x).adjoint = J.toFun x := J.isSelfAdjoint x
  simp only [leave, map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    h, ContinuousLinearMap.comp_assoc]

lemma absorbed_eq (x : τ.space) : (η.absorbed F J hJ).toFun x =
    Copies.band (J.toFun x - η.leave J x - (η.leave J x).adjoint) (η.leave J x)
      (η.change F J x) := by
  let S := subSplitting η.isEven η.norm_map
  have h (v) := η.adjoint_apply x v
  let a := (η.toFun x).adjoint
  let k := η.toFun x
  let j := J.toFun x
  refine ContinuousLinearMap.ext fun f : Copies ℕ D.fiber =>
    S.iso.injective x ((S.iso.toFun_pull _ x f).trans (sum_ext ?_ (Copies.ext fun i => ?_)))
  · show F.toFun x (a (f 0)) = a (Copies.band _ _ _ f 0)
    rw [Copies.band_zero, adjoint_leave]
    simp [leave, change, h, a]
  · show j (f i - k (a (f i)) + k (a (f (i + 1)))) = Copies.band _ _ _ f i -
      k (a (Copies.band _ _ _ f i)) + k (a (Copies.band _ _ _ f (i + 1)))
    rw [Copies.band_succ, adjoint_leave]
    cases i with
    | zero =>
      rw [Copies.band_zero]
      simp [leave, change, h, a, k, j]
      abel
    | succ i =>
      rw [Copies.band_succ, adjoint_leave]
      simp [leave, h, a, k, j]
      abel

include hJ in
/-- The class of a family on a subbundle comes from a product bundle if an involution of the product
bundle differs from it by norm continuous operators. -/
theorem exists_toLocal_eq_of_continuous (hη : Continuous fun p : τ.space × D.fiber =>
      (⟨p.1, (η.toFun p.1).adjoint p.2⟩ : Total τ.space E.fiber)) (h₁ : Continuous (η.leave J))
    (h₂ : Continuous (η.change F J)) :
    ∃ a, FredholmK.toLocal τ a = LocalFredholmK.mk ⟨E, F⟩ := by
  let S := subSplitting η.isEven η.norm_map
  let G := η.absorbed F J hJ
  let O : D.copies.OddFredholm :=
    { toFun := ⟨G.toFun, by
        rw [funext (η.absorbed_eq F J hJ)]
        exact Copies.continuous_band ((J.toFun.continuous.sub h₁).sub
          ((ContinuousLinearMap.adjoint (𝕜 := ℂ)).continuous.comp h₁)) h₁ h₂⟩
      isSelfAdjoint := G.isSelfAdjoint
      odd := G.odd
      isCompactOperator := G.isCompactOperator
      op_toFun := G.op_toFun }
  have h := continuous_toLocal_proj (H := D.copies)
  have h₃ : LocalFredholm.IsDirectSum (TwistedFredholm.toLocal ⟨D.copies, O⟩) ⟨E, F⟩
      ⟨D.copies.toLocal, (J.copies hJ).toLocal⟩ := by
    refine ⟨S.iso.toFun, fun x => ⟨S.iso.surjective x, S.iso.norm_map x⟩,
      hη.comp (h.1.prodMk ((Copies.eval 0).continuous.comp h.2)), ?_, S.iso.map_op,
      S.iso.map_grading, S.iso.toFun_pull _⟩
    · have hp (x : τ.space) : StrongAt (fun x => η.toFun x ∘L (η.toFun x).adjoint) x := fun _ =>
        (η.continuous.comp hη).continuousAt
      have hn (x : τ.space) := ((((continuousAt_const (y := 1)).strongAt.sub (hp x)).mapC
        (ι := ℕ)).add ((hp x).mapC.comp
          (continuousAt_const (y := Copies.pull Nat.succ Nat.succ_injective)).strongAt))
      refine continuous_toLocal_iff.2 ⟨h.1, continuous_iff_continuousAt.2 fun q => ?_⟩
      exact (hn q.proj).apply h.1.continuousAt h.2.continuousAt
  exact ⟨FredholmK.mk ⟨D.copies, O⟩, (FredholmK.toLocal_mk _).trans
    ((LocalFredholmK.mk_eq_add h₃).trans ((congrArg _ (LocalFredholmK.mk_eq_zero
      (P := ⟨D.copies.toLocal, (J.copies hJ).toLocal⟩) fun x => mapC_mul_self (hJ x))).trans
      (add_zero _)))⟩

end Absorb

variable {H : TwistedHilbertBundle τ} (κ : E.Embedding H) (F : E.OddFredholm)

/-- The graph of a family on a subbundle, as a subbundle. -/
def graph : E.Embedding (H.prod H.opposite) where
  toFun x := pair (κ.toFun x ∘L cfc slopeCos (F.toFun x))
    (κ.toFun x ∘L cfc (fun t => t * slopeCos t) (F.toFun x))
  isEven :=
    { map_op := fun e x v => by
        have h₁ := F.op_cfc_of_even continuous_slopeCos slopeCos_neg e x v
        have h₂ := F.op_cfc_of_odd (f := fun t => t * slopeCos t) (by fun_prop)
          (fun t => by rw [slopeCos_neg, neg_mul]) e x v
        have h₃ (v) := κ.isEven.map_op e x v
        refine sum_ext ((congrArg (κ.toFun _) h₁.symm).trans (h₃ _)) ?_
        let c := τ.discrete.paritySign (τ.discrete.extension.ext.rightHom e)
        refine .trans ?_ (congrArg (((c : ℤ) : ℝ) • ·)
          ((congrArg (κ.toFun _) h₂.symm).trans (h₃ _)))
        rcases Int.units_eq_one_or c with hc | hc <;> simp [c] at hc <;> simp [c, hc] <;> rfl
      map_grading := fun x v => by
        have h₁ := DFunLike.congr_fun (F.commute_cfc_grading continuous_slopeCos slopeCos_neg x) v
        have h₂ := DFunLike.congr_fun (F.cfc_mul_grading (f := fun t => t * slopeCos t)
          (by fun_prop) (fun t => by rw [slopeCos_neg, neg_mul]) x) v
        have h₃ (v) := κ.isEven.map_grading x v
        exact sum_ext ((congrArg (κ.toFun _) h₁).trans (h₃ _))
          ((congrArg (κ.toFun _) h₂).trans ((map_neg _ _).trans (congrArg _ (h₃ _)))) }
  norm_map x v := by
    have hA := F.isSelfAdjoint x
    have h₁ {f : ℝ → ℝ} (v : E.fiber) : ‖cfc f (F.toFun x) v‖ ^ 2 =
        RCLike.re ⟪(cfc f (F.toFun x) * cfc f (F.toFun x)) v, v⟫_ℂ := by
      have h : IsSelfAdjoint (cfc f (F.toFun x)) := cfc_predicate _ _
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact congrArg _ (h.isSymmetric _ _).symm
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    refine (norm_sq_pair _ _ _).trans ?_
    show ‖κ.toFun x (cfc slopeCos (F.toFun x) v)‖ ^ 2 +
      ‖κ.toFun x (cfc (fun t => t * slopeCos t) (F.toFun x) v)‖ ^ 2 = ‖v‖ ^ 2
    rw [κ.norm_map, κ.norm_map, h₁, h₁, ← map_add, ← inner_add_left, ← add_apply,
      cfc_slope_sq hA]
    exact inner_self_eq_norm_sq v
  continuous := by
    have h {f : ℝ → ℝ} (hf : Continuous f) := κ.continuous.comp
      ((F.isContinuous.continuous_cfc (fun _ => F.isSelfAdjoint) hf).comp (.prodMk_right ()))
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ H.fiber H.fiber).symm.continuous.comp
      ((h continuous_slopeCos).prodMk (h (f := fun t => t * slopeCos t) (by fun_prop)))

/-- The adjoint of the graph. -/
lemma adjoint_graph (x : τ.space) (w : WithLp 2 (H.fiber × H.fiber)) :
    ((κ.graph F).toFun x).adjoint w = cfc slopeCos (F.toFun x) ((κ.toFun x).adjoint w.fst) +
      cfc (fun t => t * slopeCos t) (F.toFun x) ((κ.toFun x).adjoint w.snd) := by
  have h (f : ℝ → ℝ) : (cfc f (F.toFun x)).adjoint = cfc f (F.toFun x) :=
    (cfc_predicate f (F.toFun x) : IsSelfAdjoint _)
  refine (adjoint_pair_apply _ _ w).trans ?_
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, h, h]
  rfl

/-- The exchange carries the graph to itself up to a function of the family. -/
lemma adjoint_exchange_graph (x : τ.space) (v : E.fiber) :
    ((κ.graph F).toFun x).adjoint (H.exchange.toFun x ((κ.graph F).toFun x v)) =
      F.toFun x v - cfc (fun t => t * slopeCos t ^ 2 * (t * t - 1)) (F.toFun x) v := by
  rw [adjoint_graph, ← sub_cfc_slope (F.isSelfAdjoint x), fst_exchange, snd_exchange]
  have h₁ : ((κ.graph F).toFun x v).fst = κ.toFun x (cfc slopeCos (F.toFun x) v) := fst_pair _ _ _
  have h₂ : ((κ.graph F).toFun x v).snd =
    κ.toFun x (cfc (fun t => t * slopeCos t) (F.toFun x) v) := snd_pair _ _ _
  rw [h₁, h₂, κ.adjoint_apply, κ.adjoint_apply]
  exact (sub_sub_cancel _ _).symm

/-- The exchange of the graph. -/
lemma exchange_graph (x : τ.space) (v : E.fiber) :
    H.exchange.toFun x ((κ.graph F).toFun x v) = (κ.graph F).toFun x (F.toFun x v) +
      inr H.fiber H.fiber (κ.toFun x (cfc (fun t => -slopeCos t * (t * t - 1)) (F.toFun x) v)) := by
  have h := DFunLike.congr_fun (cfc_slopeCos_mul (F.isSelfAdjoint x)) v
  rw [← cfc_slopeCos_sub (F.isSelfAdjoint x)]
  refine sum_ext ((fst_exchange _ _ _).trans ((snd_pair _ _ _).trans ?_))
    ((snd_exchange _ _ _).trans ((fst_pair _ _ _).trans ?_))
  · refine .trans ?_ ((add_zero _).trans (fst_pair _ _ _)).symm
    exact congrArg (κ.toFun x) h.symm
  · refine .trans ?_ (congrArg (· + _) (snd_pair _ _ _)).symm
    exact (congrArg (κ.toFun x) (add_sub_cancel _ _).symm).trans (map_add _ _ _)

/-- **The class of a family on a subbundle comes from a product bundle.** -/
theorem exists_toLocal_eq (hκ : Continuous fun p : τ.space × H.fiber =>
      (⟨p.1, (κ.toFun p.1).adjoint p.2⟩ : Total τ.space E.fiber)) :
    ∃ a, FredholmK.toLocal τ a = LocalFredholmK.mk ⟨E, F⟩ := by
  have hF {A : τ.space → E.fiber →L[ℂ] WithLp 2 (H.fiber × H.fiber)}
      (hA : Continuous fun p : Total τ.space E.fiber => A p.proj p.snd) {f : ℝ → ℝ}
      (hf : Continuous f) := (F.isContinuous.continuous_sandwich (fun _ => F.isSelfAdjoint)
        (fun _ => F.isCompactOperator) (A := fun _ => A) (B := fun _ => (κ.graph F).toFun)
        (hA.comp continuous_snd) ((κ.graph F).continuous.comp continuous_snd) hf).comp
        (.prodMk_right ())
  have h₂ : Continuous ((κ.graph F).change F H.exchange) := by
    refine (hF (κ.graph F).continuous (f := fun t => t * slopeCos t ^ 2) (by fun_prop)).congr
      fun x => ContinuousLinearMap.ext fun w => ?_
    let u := ((κ.graph F).toFun x).adjoint w
    show _ = (κ.graph F).toFun x (F.toFun x u) - (κ.graph F).toFun x
      (((κ.graph F).toFun x).adjoint (H.exchange.toFun x ((κ.graph F).toFun x u)))
    rw [adjoint_exchange_graph, ← map_sub, sub_sub_cancel]
    rfl
  have h₁ := hF (A := fun x => inr H.fiber H.fiber ∘L κ.toFun x)
    ((inr H.fiber H.fiber).continuous.comp κ.continuous) (f := fun t => -slopeCos t) (by fun_prop)
  refine (κ.graph F).exists_toLocal_eq_of_continuous F H.exchange (fun x => ?_) ?_
    ((h₁.add h₂).congr fun x => ContinuousLinearMap.ext fun w => ?_) h₂
  · exact ContinuousLinearMap.ext fun v => sum_ext
      ((H.fst_exchange x _).trans (H.snd_exchange x v))
      ((H.snd_exchange x _).trans (H.fst_exchange x v))
  · have h {f : ℝ → ℝ} (hf : Continuous f) {p : WithLp 2 (H.fiber × H.fiber) → H.fiber}
        (hp : Continuous p) : Continuous fun q : τ.space × WithLp 2 (H.fiber × H.fiber) =>
          (⟨q.1, cfc f (F.toFun q.1) ((κ.toFun q.1).adjoint (p q.2))⟩ : Total τ.space E.fiber) :=
        ((F.isContinuous.continuous_cfc (fun _ => F.isSelfAdjoint) hf).comp
          (.prodMk_right ())).comp (hκ.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
    exact (continuous_add (h continuous_slopeCos (WithLp.fstL 2 ℂ _ _).continuous)
      (h (f := fun t => t * slopeCos t) (by fun_prop) (WithLp.sndL 2 ℂ _ _).continuous)).congr
      fun p => congrArg (Bundle.TotalSpace.mk p.1) (κ.adjoint_graph F p.1 p.2).symm
  · let u := ((κ.graph F).toFun x).adjoint w
    let b := (κ.graph F).toFun x
      (((κ.graph F).toFun x).adjoint (H.exchange.toFun x ((κ.graph F).toFun x u)))
    refine .trans ?_ (congrArg (· - b) (κ.exchange_graph F x u)).symm
    exact (add_sub_assoc _ _ _).symm.trans (congrArg (· - b) (add_comm _ _))

end LocalHilbertBundle.Embedding

end FurtherNotions
