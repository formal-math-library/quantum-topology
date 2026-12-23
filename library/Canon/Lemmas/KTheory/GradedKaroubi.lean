import Canon.Lemmas.KTheory.EvenPart
import Canon.Lemmas.KTheory.OddAutomorphism

/-!
# The two presentations of twisted K-theory without odd elements

The Grothendieck group of graded twisted bundles modulo those with an odd automorphism of square one
maps to Karoubi's group of pairs of gradations.  If no element of the group is odd, this is an
isomorphism over a compact Hausdorff space.

## Main definitions

* `KTheory.TwistedBundle.Gradation.turned`: a gradation turned towards one anticommuting with it.
* `KTheory.ModuleClasses.toKaroubiK`: the homomorphism from classes of graded bundles to Karoubi's
  group.
* `KTheory.GradedTwistedBundle.evenClass`: the class of the even part.

## Main results

* `KTheory.ModuleClasses.mk_neg`: the opposite gradation has the negative class.
* `KTheory.GradedTwistedBundle.exists_addEquiv_karoubiK`: the isomorphism.
-/

noncomputable section

open Bundle

namespace KTheory

open TwistedBundle Supplements

variable {τ : EquivariantTwist}

namespace TwistedBundle.Gradation

variable {E : TwistedBundle τ}

/-- The value of the opposite gradation. -/
theorem neg_toFun (η : E.Gradation) (x : τ.space) (v : E.bundle.E x) :
    (-η).toFun x v = -η.toFun x v :=
  rfl

/-- A gradation turned towards one that anticommutes with it. -/
def turned (η θ : E.Gradation) (h : ∀ x v, η.toFun x (θ.toFun x v) = -θ.toFun x (η.toFun x v))
    (t : ℝ) : E.Gradation where
  toFun x := (Real.cos t : ℂ) • η.toFun x + (Real.sin t : ℂ) • θ.toFun x
  toFun_toFun x v := by
    have h1 : (Real.cos t : ℂ) * Real.cos t + (Real.sin t : ℂ) * Real.sin t = 1 := by
      have := Real.cos_sq_add_sin_sq t
      exact_mod_cast show Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 by
        rw [← this]; ring
    generalize (Real.cos t : ℂ) = c, (Real.sin t : ℂ) = s at h1 ⊢
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, η.toFun_toFun,
      θ.toFun_toFun, h]
    match_scalars <;> first | linear_combination h1 | ring
  continuous_toFun := continuous_total_lincomb E.bundle E.bundle.continuous_proj continuous_const
    continuous_const η.continuous_toFun θ.continuous_toFun
  op_toFun e {x y} hx v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, LinearMap.map_smulₛₗ,
      signConj_ofReal, η.op_toFun, θ.op_toFun, smul_add, smul_smul, mul_comm]

end TwistedBundle.Gradation

namespace KaroubiK

/-- A gradation that anticommutes with `η` joins `η` to the opposite one. -/
theorem mk_neg_eq_zero {E : TwistedBundle τ} {η θ : E.Gradation}
    (h : ∀ x v, η.toFun x (θ.toFun x v) = -θ.toFun x (η.toFun x v)) : mk ⟨E, η, -η⟩ = 0 := by
  have ht : Continuous fun p : unitInterval × TotalSpace ℂ E.bundle.E => (p.1 : ℝ) * Real.pi :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_const
  exact mk_eq_zero ⟨fun t => η.turned θ h (t * Real.pi), continuous_total_lincomb E.bundle
    (E.bundle.continuous_proj.comp continuous_snd)
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp ht))
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp ht))
    (η.continuous_toFun.comp continuous_snd) (θ.continuous_toFun.comp continuous_snd),
    Gradation.ext_toFun fun x v => by simp [Gradation.turned],
    Gradation.ext_toFun fun x v => by simp [Gradation.turned, Gradation.neg_toFun]⟩

end KaroubiK

namespace ModuleClasses

/-- **The opposite gradation has the negative class.** -/
theorem mk_neg (P : GradedTwistedBundle τ (.trivial τ)) :
    mk (.ofGradation (-P.grading)) = -mk P := by
  obtain ⟨E, η, M, hM⟩ := P
  let S : GradedTwistedBundle τ (.trivial τ) := .ofGradation (η.sum (-η))
  have hS : S.IsDirectSum ⟨E, η, M, hM⟩ (.ofGradation (-η)) := isDirectSum_iff.2
    ⟨fun _ => LinearEquiv.refl ℂ _, ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩,
      fun _ _ => rfl⟩
  have ho : S.HasOddInvolution := by
    have hd := RealBundle.sum_isInducing E.bundle E.bundle
    exact hasOddInvolution_of_gradation
      { toFun := fun x =>
          (η.toFun x ∘ₗ LinearMap.snd ℂ _ _).prod (η.toFun x ∘ₗ LinearMap.fst ℂ _ _)
        toFun_toFun := fun x v => Prod.ext (η.toFun_toFun x _) (η.toFun_toFun x _)
        continuous_toFun := hd.continuous_iff.2
          ((η.continuous_toFun.comp (continuous_snd.comp hd.continuous)).prodMk
            (η.continuous_toFun.comp (continuous_fst.comp hd.continuous)))
        op_toFun := fun e {x y} h v => Prod.ext (η.op_toFun e h v.2) (η.op_toFun e h v.1) }
      fun x v => Prod.ext (map_neg (η.toFun x) _) (neg_neg _).symm
  have h := mk_of_isDirectSum hS
  rw [mk_of_hasOddInvolution ho] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

end ModuleClasses

variable (τ) in
/-- The class of a graded bundle in Karoubi's group depends on its class only: an odd automorphism
of square one turns the gradation into its opposite. -/
def ModuleClasses.toKaroubiK : ModuleClasses τ →+ KaroubiK τ :=
  liftHom KaroubiK.ofGraded
    (fun _ _ _ ⟨f, hf, hg, _⟩ => KaroubiK.mk_of_isDirectSum ⟨f, hf, hg, fun x v => by
      simp only [Gradation.neg_toFun, map_neg, hg]; rfl⟩)
    fun _ h => by
      obtain ⟨q, hq⟩ := hasOddInvolution_iff.1 h
      exact KaroubiK.mk_neg_eq_zero (θ := q) fun x v => by rw [hq, neg_neg]

/-- The homomorphism on the class of a graded bundle. -/
@[simp]
theorem ModuleClasses.toKaroubiK_mk (P : GradedTwistedBundle τ (.trivial τ)) :
    toKaroubiK τ (mk P) = .ofGraded P :=
  liftHom_mk _ _ _ P

namespace GradedTwistedBundle

/-- A bundle with trivial fibres has class zero. -/
theorem mk_of_subsingleton {P : GradedTwistedBundle τ (.trivial τ)}
    (h : ∀ x, Subsingleton (P.toTwistedBundle.bundle.E x)) : ModuleClasses.mk P = 0 :=
  ModuleClasses.mk_of_hasOddInvolution
    (hasOddInvolution_of_gradation P.grading fun _ _ => Subsingleton.elim _ _)

variable (hc : τ.paritySign = 1) [CompactSpace τ.space] [T2Space τ.space]
  [Fintype (τ.sym ⧸ τ.kernel)]

/-- The class of the even part. -/
def evenClass (P : GradedTwistedBundle τ (.trivial τ)) : ModuleClasses τ :=
  ModuleClasses.mk (even hc (exists_even_odd hc P).choose)

/-- It is additive. -/
theorem IsDirectSum.evenClass_eq {P P₁ P₂ : GradedTwistedBundle τ (.trivial τ)}
    (h : P.IsDirectSum P₁ P₂) :
    P.evenClass hc = P₁.evenClass hc + P₂.evenClass hc :=
  ModuleClasses.mk_of_isDirectSum (h.even_part (exists_even_odd hc P).choose_spec.choose_spec
    (exists_even_odd hc P₁).choose_spec.choose_spec (exists_even_odd hc P₂).choose_spec.choose_spec)

/-- An odd bundle has no even part. -/
theorem evenClass_odd (E : TwistedBundle τ) : (odd hc E).evenClass hc = 0 := by
  obtain ⟨s, -, hs, -⟩ := (exists_even_odd hc (odd hc E)).choose_spec.choose_spec
  refine mk_of_subsingleton fun x => subsingleton_of_forall_eq 0 fun v => ?_
  have h := (grading_eq_self_iff hs).2 (show (s x ((s x).symm (v, 0))).2 = 0 by
    rw [LinearEquiv.apply_symm_apply])
  have : IsAddTorsionFree (E.bundle.E x) := .of_isTorsionFree ℂ _
  have h0 : (s x).symm (v, 0) = 0 := self_eq_neg.1 (h.symm.trans (by simp [constGradation]))
  exact congrArg Prod.fst ((LinearEquiv.map_eq_zero_iff _).1 h0)

/-- An even bundle is its even part. -/
theorem evenClass_even (E : TwistedBundle τ) :
    (even hc E).evenClass hc = ModuleClasses.mk (even hc E) := by
  have h := (exists_even_odd hc (even hc E)).choose_spec.choose_spec
  rw [ModuleClasses.mk_of_isDirectSum h, mk_of_subsingleton (P := odd hc _), add_zero, evenClass]
  obtain ⟨s, -, hs, -⟩ := h
  refine fun x => subsingleton_of_forall_eq 0 fun v => ?_
  have h := (grading_eq_self_iff hs (v := (s x).symm (0, v))).1 (by simp [constGradation])
  rwa [LinearEquiv.apply_symm_apply] at h

omit [CompactSpace τ.space] [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)] in
/-- The opposite of a constant gradation. -/
theorem neg_constGradation (E : TwistedBundle τ) (s : ℤˣ) :
    -E.constGradation hc s = E.constGradation hc (-s) :=
  Gradation.ext_toFun fun x v => by simp [constGradation, Gradation.neg_toFun]

omit [CompactSpace τ.space] [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)] in
/-- An isomorphic bundle is a summand with complement zero. -/
theorem Iso.isDirectSum_zero {P Q : GradedTwistedBundle τ (.trivial τ)} (h : P.Iso Q) :
    P.IsDirectSum Q (BandFrame.zeroGraded τ) := by
  obtain ⟨f, hf, hg⟩ := h
  obtain ⟨s, hs, hsv⟩ := hf.exists_sumMap_zero
  refine isDirectSum_iff.2 ⟨s, hs, fun x v => ?_⟩
  simp only [hsv]
  exact Prod.ext (hg x v) (Subsingleton.elim (α := (BandFrame.zero τ).twisted.bundle.E x) _ _)

/-- Isomorphic bundles have isomorphic even parts. -/
theorem Iso.evenClass_eq {P Q : GradedTwistedBundle τ (.trivial τ)} (h : P.Iso Q) :
    P.evenClass hc = Q.evenClass hc := by
  have h0 := (Iso.isDirectSum_zero (P := BandFrame.zeroGraded τ)
    ⟨_, IsIsoMap.refl _, fun _ _ => rfl⟩).evenClass_eq hc
  rw [h.isDirectSum_zero.evenClass_eq hc, left_eq_add.1 h0, add_zero]

/-- The even part may be taken in any decomposition. -/
theorem evenClass_of_even_odd {P : GradedTwistedBundle τ (.trivial τ)} {Q R : TwistedBundle τ}
    (h : P.IsDirectSum (even hc Q) (odd hc R)) : P.evenClass hc = .mk (even hc Q) := by
  rw [h.evenClass_eq, evenClass_even, evenClass_odd, add_zero]

include hc in
/-- **Two presentations of twisted K-theory agree** if no element is odd. -/
theorem exists_addEquiv_karoubiK :
    ∃ e : ModuleClasses τ ≃+ KaroubiK τ, ∀ P, e (.mk P) = .ofGraded P := by
  let g : KaroubiK τ →+ ModuleClasses τ := KaroubiK.liftHom
    (fun T => evenClass hc (.ofGradation T.first) - evenClass hc (.ofGradation T.second))
    (fun P Q R ⟨f, hf, h₁, h₂⟩ =>
      (congrArg₂ _ (IsDirectSum.evenClass_eq hc (isDirectSum_iff.2 ⟨f, hf, h₁⟩))
        (IsDirectSum.evenClass_eq hc (isDirectSum_iff.2 ⟨f, hf, h₂⟩))).trans
          (add_sub_add_comm _ _ _ _))
    fun P ⟨a, ha, h₀, h₁⟩ => by
      rw [← h₀, ← h₁, (iso_of_path _ a ha).evenClass_eq hc, sub_self]
  let f : ModuleClasses τ →+ KaroubiK τ := ModuleClasses.toKaroubiK τ
  have hf : ∀ P, f (.mk P) = KaroubiK.mk ⟨P.toTwistedBundle, P.grading, -P.grading⟩ :=
    ModuleClasses.toKaroubiK_mk
  have hg : ∀ T, g (.mk T) = evenClass hc (.ofGradation T.first) -
    evenClass hc (.ofGradation T.second) := KaroubiK.liftHom_mk _ _ _
  have h₁ : g.comp f = .id _ := ModuleClasses.hom_ext fun P => by
    obtain ⟨Q, R, h⟩ := exists_even_odd hc P
    have hP : IsDirectSum (.ofGradation P.grading) (even hc Q) (odd hc R) :=
      let ⟨s, hs, hsg, _⟩ := h
      isDirectSum_iff.2 ⟨s, hs, hsg⟩
    have h' : IsDirectSum (.ofGradation (-P.grading)) (odd hc Q) (even hc R) := by
      obtain ⟨s, hs, hsg, -⟩ := h
      refine isDirectSum_iff.2 ⟨s, hs, fun x v => ?_⟩
      simp only [Gradation.neg_toFun, map_neg, hsg]
      simp [constGradation]
    have hR := ModuleClasses.mk_neg (even hc R)
    rw [neg_constGradation] at hR
    rw [AddMonoidHom.comp_apply, hf, hg, AddMonoidHom.id_apply, ModuleClasses.mk_of_isDirectSum h,
      hR, ← sub_eq_add_neg]
    refine congrArg₂ _ (evenClass_of_even_odd hc hP) ((h'.evenClass_eq hc).trans ?_)
    rw [evenClass_odd, evenClass_even, zero_add]
  have h₂ : f.comp g = .id _ := KaroubiK.hom_ext fun T => by
    obtain ⟨E, a, b⟩ := T
    have key : ∀ a : E.Gradation, f (evenClass hc (.ofGradation a)) =
        KaroubiK.mk ⟨E, a, E.constGradation hc (-1)⟩ := fun a => by
      obtain ⟨Q, R, h⟩ := exists_even_odd hc (.ofGradation a)
      have h' : GradationTriple.IsDirectSum ⟨E, a, E.constGradation hc (-1)⟩
          ⟨Q, Q.constGradation hc 1, Q.constGradation hc (-1)⟩
          ⟨R, R.constGradation hc (-1), R.constGradation hc (-1)⟩ := by
        obtain ⟨s, hs, hsg, -⟩ := h
        exact ⟨s, hs, hsg, fun x v => by simp [constGradation, Prod.ext_iff]⟩
      rw [evenClass_of_even_odd hc h, hf, neg_constGradation, KaroubiK.mk_of_isDirectSum h',
        KaroubiK.mk_of_eq (P := ⟨R, _, _⟩) rfl, add_zero]
    rw [AddMonoidHom.comp_apply, hg, map_sub, key, key,
      ← KaroubiK.mk_add_mk E a b (E.constGradation hc (-1)), add_sub_cancel_right]
    rfl
  exact ⟨f.toAddEquiv g h₁ h₂, hf⟩

end GradedTwistedBundle

end KTheory

end
