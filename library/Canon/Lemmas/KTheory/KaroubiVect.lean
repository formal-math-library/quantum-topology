import Canon.Lemmas.KTheory.GradedKaroubi

/-!
# Karoubi's group and vector bundles

If no element of the group is odd, Karoubi's group of pairs of gradations is the Grothendieck group
of twisted bundles under direct sum.  The class of a bundle is that of its gradations `1` and `-1`.
For the trivial group this is complex K-theory.

## Main results

* `KTheory.KaroubiK.existsUnique_hom`: the universal property.
* `KTheory.KaroubiK.exists_addEquiv_complexKTheory`: the comparison with complex K-theory.
-/

noncomputable section

open Bundle

namespace KTheory

open TwistedBundle GradedTwistedBundle

variable {τ : EquivariantTwist}

/-- An additive function vanishes on a bundle with trivial fibres. -/
theorem TwistedBundle.eq_zero_of_subsingleton {G : Type*} [AddCommGroup G] {f : TwistedBundle τ → G}
    (hf : ∀ {E F F' : TwistedBundle τ} {s}, E.IsSumMap F F' s → f E = f F + f F')
    {E : TwistedBundle τ} (h : ∀ x, Subsingleton (E.bundle.E x)) : f E = 0 := by
  have d := RealBundle.sum_isInducing E.bundle E.bundle
  let s : ∀ x, E.bundle.E x ≃ₗ[ℂ] E.bundle.E x × E.bundle.E x := fun x =>
    .ofLinearMap (.prod .id .id) (.fst ℂ _ _) (LinearMap.ext fun _ => Subsingleton.elim _ _) rfl
  exact left_eq_add.1 (hf (s := s) ⟨d.continuous_iff.2 (continuous_id.prodMk continuous_id),
    continuous_fst.comp d.continuous, fun _ _ _ _ _ => rfl⟩)

namespace KaroubiK

/-- Homomorphisms agree if they agree on the classes of twisted bundles. -/
theorem hom_ext_constGradation (hc : τ.paritySign = 1) [CompactSpace τ.space] [T2Space τ.space]
    [Fintype (τ.sym ⧸ τ.kernel)] {G : Type*} [AddCommGroup G] {φ ψ : KaroubiK τ →+ G}
    (h : ∀ E : TwistedBundle τ, φ (.mk ⟨E, E.constGradation hc 1, E.constGradation hc (-1)⟩) =
      ψ (.mk ⟨E, E.constGradation hc 1, E.constGradation hc (-1)⟩)) : φ = ψ := by
  obtain ⟨e, he⟩ := exists_addEquiv_karoubiK hc
  have hQ (E : TwistedBundle τ) : e (.mk (even hc E)) =
      .mk ⟨E, E.constGradation hc 1, E.constGradation hc (-1)⟩ :=
    (he _).trans (congrArg (fun b => KaroubiK.mk ⟨E, _, b⟩) (neg_constGradation hc E 1))
  have key : φ.comp e.toAddMonoidHom = ψ.comp e.toAddMonoidHom := ModuleClasses.hom_ext fun P => by
    obtain ⟨Q, R, hP⟩ := exists_even_odd hc P
    have hR := ModuleClasses.mk_neg (even hc R)
    rw [neg_constGradation] at hR
    change φ (e _) = ψ (e _)
    rw [ModuleClasses.mk_of_isDirectSum hP, hR, map_add, map_neg, hQ, hQ, map_add, map_neg, h, h,
      map_add, map_neg]
  refine AddMonoidHom.ext fun k => ?_
  obtain ⟨m, rfl⟩ := e.surjective k
  exact DFunLike.congr_fun key m

/-- **Karoubi's group is the Grothendieck group of twisted bundles** if no element is odd: every
additive function of twisted bundles extends in one way, the class of a bundle being that of its
gradations `1` and `-1`. -/
theorem existsUnique_hom (hc : τ.paritySign = 1) [CompactSpace τ.space] [T2Space τ.space]
    [τ.kernel.FiniteIndex] {G : Type*} [AddCommGroup G] (f : TwistedBundle τ → G)
    (hf : ∀ {E F F' : TwistedBundle τ} {s}, E.IsSumMap F F' s → f E = f F + f F') :
    ∃! φ : KaroubiK τ →+ G, ∀ T : GradationTriple τ, (∀ x v, T.first.toFun x v = v) →
      (∀ x v, T.second.toFun x v = -v) → φ (.mk T) = f T.toTwistedBundle := by
  have := Fintype.ofFinite (τ.sym ⧸ τ.kernel)
  let c (E : TwistedBundle τ) : GradationTriple τ :=
    ⟨E, E.constGradation hc 1, E.constGradation hc (-1)⟩
  have hcT : ∀ T : GradationTriple τ, (∀ x v, T.first.toFun x v = v) →
      (∀ x v, T.second.toFun x v = -v) → T = c T.toTwistedBundle := fun ⟨E, a, b⟩ ha hb =>
    congrArg₂ (GradationTriple.mk E) (Gradation.ext_toFun fun x v => by simp [constGradation, ha])
      (Gradation.ext_toFun fun x v => by simp [constGradation, hb])
  let v (P : GradedTwistedBundle τ (.trivial τ)) : G := f (exists_even_odd hc P).choose
  have hv {P P₁ P₂ : GradedTwistedBundle τ (.trivial τ)} (h : P.IsDirectSum P₁ P₂) :
      v P = v P₁ + v P₂ :=
    let ⟨_, hs, _⟩ := h.even_part (exists_even_odd hc P).choose_spec.choose_spec
      (exists_even_odd hc P₁).choose_spec.choose_spec
      (exists_even_odd hc P₂).choose_spec.choose_spec
    hf hs
  have hv' {P Q : GradedTwistedBundle τ (.trivial τ)} (h : P.Iso Q) : v P = v Q := by
    have h0 := hv (Iso.isDirectSum_zero (P := BandFrame.zeroGraded τ)
      ⟨_, IsIsoMap.refl _, fun _ _ => rfl⟩)
    rw [hv h.isDirectSum_zero, left_eq_add.1 h0, add_zero]
  have hE (E : TwistedBundle τ) : v (even hc E) = f E := by
    obtain ⟨s, h, hs, -⟩ := (exists_even_odd hc (even hc E)).choose_spec.choose_spec
    refine ((hf h).trans (add_eq_left.2 (eq_zero_of_subsingleton hf fun x =>
      subsingleton_of_forall_eq 0 fun v => ?_))).symm
    have h := (grading_eq_self_iff hs (v := (s x).symm (0, v))).1 (by simp [constGradation])
    rwa [LinearEquiv.apply_symm_apply] at h
  have hO (E : TwistedBundle τ) : v (odd hc E) = 0 := by
    obtain ⟨s, -, hs, -⟩ := (exists_even_odd hc (odd hc E)).choose_spec.choose_spec
    refine eq_zero_of_subsingleton hf fun x => subsingleton_of_forall_eq 0 fun v => ?_
    have h := (grading_eq_self_iff hs).2 (show (s x ((s x).symm (v, 0))).2 = 0 by
      rw [LinearEquiv.apply_symm_apply])
    have : IsAddTorsionFree (E.bundle.E x) := .of_isTorsionFree ℂ _
    have h0 : (s x).symm (v, 0) = 0 := self_eq_neg.1 (h.symm.trans (by simp [constGradation]))
    exact congrArg Prod.fst ((LinearEquiv.map_eq_zero_iff _).1 h0)
  refine ⟨liftHom (fun T => v (.ofGradation T.first) - v (.ofGradation T.second))
    (fun P Q R ⟨s, hs, h₁, h₂⟩ => (congrArg₂ _ (hv (Supplements.isDirectSum_iff.2 ⟨s, hs, h₁⟩))
      (hv (Supplements.isDirectSum_iff.2 ⟨s, hs, h₂⟩))).trans (add_sub_add_comm _ _ _ _))
    fun P ⟨a, ha, h₀, h₁⟩ => by rw [← h₀, ← h₁, hv' (iso_of_path _ a ha), sub_self], ?_, ?_⟩
  · intro T h₁ h₂
    rw [hcT T h₁ h₂, liftHom_mk]
    exact (congrArg₂ _ (hE _) (hO _)).trans (sub_zero _)
  · intro φ hφ
    refine hom_ext_constGradation hc fun E => ?_
    rw [hφ (c E) (fun x v => by simp [c, constGradation]) (fun x v => by simp [c, constGradation]),
      liftHom_mk]
    exact ((congrArg₂ _ (hE _) (hO _)).trans (sub_zero _)).symm

end KaroubiK

/-! ### The trivial group -/

section TrivialGroup

variable [Subsingleton τ.sym]

/-- For the trivial group linear maps between the fibres keep the action. -/
theorem TwistedBundle.map_op_of_subsingleton {E F : TwistedBundle τ}
    (L : ∀ x, E.bundle.E x →ₗ[ℂ] F.bundle.E x) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x) :
    L y (E.op e h v) = F.op e h (L x v) := by
  obtain ⟨z, rfl⟩ : e ∈ τ.extension.ext.inl.range :=
    τ.extension.ext.range_inl_eq_ker_rightHom ▸ Subsingleton.elim _ _
  obtain rfl : x = y := by rw [h, Subsingleton.elim (τ.extension.ext.rightHom _) 1, τ.act_one]
  rw [E.op_inl z h, F.op_inl z h, map_smul]

/-- A vector bundle as a twisted bundle for the trivial group. -/
def TwistedBundle.ofVectorBundle (ξ : ComplexVectorBundle τ.space) : TwistedBundle τ :=
  have h1 (g : τ.sym) : g = 1 := Subsingleton.elim _ _
  have hz (e : τ.extension.carrier) : ∃ z, τ.extension.ext.inl z = e :=
    (τ.extension.ext.range_inl_eq_ker_rightHom ▸ h1 _ : e ∈ τ.extension.ext.inl.range)
  have hy {e : τ.extension.carrier} {x y : τ.space}
      (h : y = τ.act (τ.extension.ext.rightHom e) x) : x = y := by
    rw [h, h1 (τ.extension.ext.rightHom e), τ.act_one]
  have hinl (z : Circle) : (hz (τ.extension.ext.inl z)).choose = z :=
    τ.extension.ext.inl_injective (hz _).choose_spec
  { bundle := ξ
    op e x y h :=
      { toFun v := ((hz e).choose : ℂ) • (hy h ▸ v)
        map_add' v w := by
          obtain rfl := hy h
          exact smul_add _ _ _
        map_smul' a v := by
          obtain rfl := hy h
          rw [h1 (τ.extension.ext.rightHom e), map_one]
          exact smul_comm _ _ _ }
    op_mul e e' x y z h h' h'' v := by
      obtain rfl := hy h
      obtain rfl := hy h'
      have hm : (hz (e * e')).choose = (hz e).choose * (hz e').choose :=
        τ.extension.ext.inl_injective (by
          rw [map_mul, (hz _).choose_spec, (hz _).choose_spec, (hz _).choose_spec])
      exact (congrArg (fun c : Circle => (c : ℂ) • v) hm).trans (mul_smul _ _ _)
    op_inl z x h v := congrArg (fun c : Circle => (c : ℂ) • v) (hinl z)
    op_lift n x h v := by
      obtain rfl : n = 1 := Subsingleton.elim _ _
      have hs := τ.scalar_mul 1 1 x
      rw [mul_one, left_eq_mul] at hs
      have hl : (hz (τ.lift 1)).choose = 1 :=
        τ.extension.ext.inl_injective (by rw [(hz _).choose_spec, map_one, map_one])
      exact congrArg (fun c : Circle => (c : ℂ) • v) (hl.trans hs.symm)
    continuous_op e := by
      refine (continuous_total_lincomb ξ ξ.continuous_proj
        (continuous_const (y := ((hz e).choose : ℂ))) (continuous_const (y := (0 : ℂ)))
        continuous_id continuous_id).congr fun p => ?_
      have key {y : τ.space} (h : y = τ.act (τ.extension.ext.rightHom e) p.proj) :
          (⟨y, ((hz e).choose : ℂ) • (hy h ▸ p.snd)⟩ : TotalSpace ℂ ξ.E) =
            ⟨p.proj, ((hz e).choose : ℂ) • p.snd⟩ := by
        obtain rfl := hy h
        rfl
      refine Eq.trans ?_ (key rfl).symm
      simp }

end TrivialGroup

namespace KaroubiK

/-- **For the trivial group Karoubi's group is complex K-theory**: the class of a vector bundle is
that of its gradations `1` and `-1`. -/
theorem exists_addEquiv_complexKTheory [Subsingleton τ.sym] [CompactSpace τ.space]
    [T2Space τ.space] :
    ∃ e : KaroubiK τ ≃+ ComplexKTheory τ.space, ∀ T : GradationTriple τ,
      (∀ x v, T.first.toFun x v = v) → (∀ x v, T.second.toFun x v = -v) →
        e (.mk T) = .of (Vect.mk T.toTwistedBundle.bundle) := by
  have hc : τ.paritySign = 1 := MonoidHom.ext fun g => by rw [Subsingleton.elim g 1, map_one]; rfl
  let c (E : TwistedBundle τ) : GradationTriple τ :=
    ⟨E, E.constGradation hc 1, E.constGradation hc (-1)⟩
  have hcT (E : TwistedBundle τ) : (∀ x v, (c E).first.toFun x v = v) ∧
      ∀ x v, (c E).second.toFun x v = -v :=
    ⟨fun x v => by simp [c, constGradation], fun x v => by simp [c, constGradation]⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom hc
    (fun E => (.of (Vect.mk E.bundle) : ComplexKTheory τ.space)) fun {E F F' s} h =>
      have hs : Vect.mk E.bundle = .mk F.bundle + .mk F'.bundle := Quotient.sound ⟨s, h.1, h.2.1⟩
      (congrArg _ hs).trans (map_add Algebra.GrothendieckAddGroup.of (Vect.mk F.bundle) _)
  have hiso {E F : TwistedBundle τ} (h : E.bundle.Isomorphic F.bundle) :
      KaroubiK.mk (c E) = .mk (c F) := by
    obtain ⟨f, h₁, h₂⟩ := h
    exact mk_iso ⟨f, ⟨h₁, h₂, map_op_of_subsingleton fun x => (f x).toLinearMap⟩,
      fun x v => by simp [c, constGradation], fun x v => by simp [c, constGradation]⟩
  let g : Vect τ.space →+ KaroubiK τ := AddMonoidHom.mk' (Quotient.lift
    (fun ξ => KaroubiK.mk (c (.ofVectorBundle ξ))) fun ξ η h => hiso h) fun a b =>
      Quotient.inductionOn₂ a b fun ξ η => mk_of_isDirectSum ⟨fun x => .refl ℂ _,
        ⟨continuous_id, continuous_id, fun e x y h v => Prod.ext
          (map_op_of_subsingleton (E := .ofVectorBundle (ξ.whitneySum η)) (F := .ofVectorBundle ξ)
            (fun x => .fst ℂ (ξ.E x) (η.E x)) e h v)
          (map_op_of_subsingleton (E := .ofVectorBundle (ξ.whitneySum η)) (F := .ofVectorBundle η)
            (fun x => .snd ℂ (ξ.E x) (η.E x)) e h v)⟩,
        fun x v => Prod.ext rfl rfl, fun x v => Prod.ext rfl rfl⟩
  let ψ : ComplexKTheory τ.space →+ KaroubiK τ := Algebra.GrothendieckAddGroup.lift g
  have hψ (a : Vect τ.space) : ψ (.of a) = g a :=
    DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply g) a
  have h₁ : ψ.comp φ = .id _ := by
    have := Fintype.ofFinite (τ.sym ⧸ τ.kernel)
    refine hom_ext_constGradation hc fun E => ?_
    change ψ (φ (.mk (c E))) = .mk (c E)
    rw [hφ _ (hcT E).1 (hcT E).2, hψ]
    exact hiso ((ComplexVectorBundle.isoSetoid _).refl _)
  have h₂ : φ.comp ψ = .id _ := Algebra.GrothendieckAddGroup.lift.symm.injective <|
    AddMonoidHom.ext fun a => Quotient.inductionOn a fun ξ =>
      (congrArg φ (hψ _)).trans (hφ _ (hcT _).1 (hcT _).2)
  exact ⟨φ.toAddEquiv ψ h₁ h₂, hφ⟩

end KaroubiK

end KTheory
