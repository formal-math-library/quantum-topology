import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Composite
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Ranked

/-!
# Relative determinants along a change of parameters

Along a change of parameters every common lattice has an image, the one that the images of its pairs
generate.  So an element of the relative determinant has exactly one pullback, and this is read off
at any one common lattice, in particular at the lattices whose quotients have one rank.

## Main results

* `LanglandsStatement.RelativeDet.exists_isImage`: images of common lattices.
* `LanglandsStatement.RelativeDet.isPushedBy_iff_carriesImages`
* `LanglandsStatement.RelativeDet.isPushedBy_iff_ranked`
* `LanglandsStatement.RelativeDet.exists_pushMap`
-/

noncomputable section

universe u

open scoped TensorProduct ExteriorAlgebra

open LanglandsTheory

namespace LanglandsStatement.RelativeDet

open RankedDet (Stage Relates)

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ : R →+* R'} {A A' : Type u} [CommRing A]
  [Algebra R A] [CommRing A'] [Algebra R' A'] {N₀ N₁ N₀' N₁' : Type u}
    [AddCommGroup N₀] [Module A N₀]
  [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀']
    [IsScalarTower R' A' N₀']
  [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁'] {J J₀ : Ideal A}
  {J' J₀' : Ideal A'} {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A' (N₀' × N₁')}
  {f₀ : N₀ →ₛₗ[σ] N₀'} {f₁ : N₁ →ₛₗ[σ] N₁'}

/-- A change of base that extends scalars modulo a power of an ideal extends the scalars of the
quotient by a lattice. -/
theorem isExtendedQuotient_span {φ : A →+* A'} (hφ : ∀ r, φ (algebraMap R A r) =
    algebraMap R' A' (σ r))
    {e : ℕ} (hθ : letI := σ.toAlgebra
      ∃ θ : R' ⊗[R] (A ⧸ J ^ e) →+ A' ⧸ J.map φ ^ e, Function.Bijective θ ∧
        ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap R' A' b * φ s))
    (hf : φ.IsBaseChangeMap f₀.toAddMonoidHom) {L : Submodule A N₀}
    (hL : J ^ e • (⊤ : Submodule A N₀) ≤ L) [Module.Finite R (N₀ ⧸ L)]
      [Module.Projective R (N₀ ⧸ L)] :
    IsExtendedQuotient f₀ L (Submodule.span A' (f₀ '' L)) ∧
      Module.Finite R' (N₀' ⧸ Submodule.span A' (f₀ '' (L : Set N₀))) ∧
        Module.Projective R' (N₀' ⧸ Submodule.span A' (f₀ '' (L : Set N₀))) := by
  let _ := σ.toAlgebra
  obtain ⟨θ, hθ, hθe⟩ := hθ
  obtain ⟨g, Λ, hg, hΛ, hΛg⟩ := exists_quotientMap hφ θ hθ hθe f₀ hf hL rfl
  let _ : Module R (N₀' ⧸ Submodule.span A' (f₀ '' (L : Set N₀))) := Module.compHom _ σ
  have _ : IsScalarTower R R' (N₀' ⧸ Submodule.span A' (f₀ '' (L : Set N₀))) :=
    ⟨fun r s v => mul_smul (σ r) s v⟩
  exact ⟨⟨{ toFun := g, map_add' := map_add g, map_smul' := map_smulₛₗ g }, hg,
    IsBaseChange.of_equiv (LinearEquiv.ofBijective Λ hΛ) hΛg⟩,
    Module.Finite.equiv (LinearEquiv.ofBijective Λ hΛ),
    Module.Projective.of_equiv (LinearEquiv.ofBijective Λ hΛ)⟩

/-- **Along a change of parameters every common lattice has an image.** -/
theorem exists_isImage {φ : A →+* A'}
    (h : letI := σ.toAlgebra; IsParamChange φ f₀ f₁ J₀ J₀' Γ Γ') (hJ : J₀ ≤ J)
    (hJ' : ∃ a, J' ^ a ≤ J₀') (L : CommonLattice R J Γ) :
    ∃ L' : CommonLattice R' J' Γ', L'.pairs = imageStage f₀ f₁ L.pairs ∧ L.IsImage f₀ f₁ L' := by
  let _ := σ.toAlgebra
  obtain ⟨a, ha⟩ := hJ'
  obtain ⟨c, hc⟩ := h.exists_pow_le
  obtain ⟨hle, ⟨_, _, n₀, hn₀⟩, ⟨_, _, n₁, hn₁⟩⟩ := L.2
  have hn₀' := (Submodule.smul_mono_left (Ideal.pow_right_mono hJ n₀)).trans hn₀
  have hn₁' := (Submodule.smul_mono_left (Ideal.pow_right_mono hJ n₁)).trans hn₁
  have hac : J' ^ (a * c) ≤ J₀.map φ :=
    (pow_mul J' a c).le.trans ((Ideal.pow_right_mono ha c).trans hc)
  obtain ⟨he₀, hf₀, hp₀⟩ := isExtendedQuotient_span h.map_algebraMap (h.exists_quotient_change n₀)
    h.isBaseChangeMap₀ hn₀'
  obtain ⟨he₁, hf₁, hp₁⟩ := isExtendedQuotient_span h.map_algebraMap (h.exists_quotient_change n₁)
    h.isBaseChangeMap₁ hn₁'
  have e₀ := map_fst_imageStage (A' := A') (f₀ := f₀) (f₁ := f₁) L.pairs
  have e₁ := map_snd_imageStage (A' := A') (f₀ := f₀) (f₁ := f₁) L.pairs
  refine ⟨⟨imageStage f₀ f₁ L.pairs, Submodule.span_le.2 fun _ ⟨p, hp, hpe⟩ =>
    hpe ▸ h.mem p (hle hp),
    ?_, ?_⟩, rfl, fun p hp => Submodule.subset_span ⟨p, hp, rfl⟩, ?_, ?_⟩
  · rw [e₀]
    exact ⟨hf₀, hp₀, a * c * n₀, by
      rw [pow_mul]
      exact (Submodule.smul_mono_left (Ideal.pow_right_mono hac n₀)).trans
        (smul_top_le_span_image h.isBaseChangeMap₀ hn₀')⟩
  · rw [e₁]
    exact ⟨hf₁, hp₁, a * c * n₁, by
      rw [pow_mul]
      exact (Submodule.smul_mono_left (Ideal.pow_right_mono hac n₁)).trans
        (smul_top_le_span_image h.isBaseChangeMap₁ hn₁')⟩
  · exact Eq.mpr (congrArg (IsExtendedQuotient f₀ L.left) e₀) he₀
  · exact Eq.mpr (congrArg (IsExtendedQuotient f₁ L.right) e₁) he₁

section Carries

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0) (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0)
  (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
    K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
  (him : ∀ L : CommonLattice R J Γ, ∃ L' : CommonLattice R' J' Γ',
    L'.pairs = imageStage f₀ f₁ L.pairs ∧ L.IsImage f₀ f₁ L')

include h₀ h₁ h₀' h₁' hdir him in
/-- **Pullback is read off at one common lattice.** -/
theorem isPushedBy_iff_carriesImages {ω : Family R J Γ} (hω : IsCompatible ω) {ω' : Family R' J' Γ'}
    (hω' : IsCompatible ω') {L : CommonLattice R J Γ} {L' : CommonLattice R' J' Γ'}
    (hL' : L'.pairs = imageStage f₀ f₁ L.pairs) (hL : L.IsImage f₀ f₁ L') :
    IsPushedBy f₀ f₁ ω ω' ↔ CarriesImages f₀ f₁ ω L ω' L' := by
  refine ⟨fun h => ?_, fun h M => ?_⟩
  · obtain ⟨L'', hL'', h⟩ := h L
    obtain rfl : L' = L'' := eq_of_isImage_of_le h₀' hL'' hL
      (hL'.le.trans (Submodule.span_le.2 fun _ ⟨p, hp, e⟩ => e ▸ hL''.1 p hp))
    exact h
  · obtain ⟨M', hM', hM⟩ := him M
    obtain ⟨K, hKL, hKM⟩ := hdir L M
    obtain ⟨K', hK', hK⟩ := him K
    exact ⟨M', hM, (carriesImages_iff_of_le h₀ h₁ h₀' h₁' hω hω' hM hK hKM
      (hK'.le.trans ((Submodule.span_mono (Set.image_mono hKM)).trans hM'.ge))).2
      ((carriesImages_iff_of_le h₀ h₁ h₀' h₁' hω hω' hL hK hKL
        (hK'.le.trans ((Submodule.span_mono (Set.image_mono hKL)).trans hL'.ge))).1 h)⟩

end Carries

theorem coe_semilinearMap {M : Type u} [AddCommGroup M] [Module R M] {M' : Type u} [AddCommGroup M']
    [Module R' M'] (f : M →ₛₗ[σ] M') {n : ℕ} (x : ⋀[R]^n M) :
    (RankedDet.semilinearMap σ n f x : ExteriorAlgebra R' M') = exteriorMap f x := by
  induction (exteriorPower.ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [RankedDet.semilinearMap_ιMulti, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
      map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i => (exteriorMap_ι f (v i)).symm))
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx =>
    rw [map_smulₛₗ, Submodule.coe_smul, Submodule.coe_smul, hx, Algebra.smul_def, Algebra.smul_def,
      map_mul, exteriorMap_algebraMap]

/-- At a stage what a family relates determines what it carries. -/
theorem carriesImages_iff_relates {hJ : ∃ a, J ^ a ≤ J₀} {hJ' : ∃ a, J' ^ a ≤ J₀'}
    {ω : Family R J Γ}
    {ω' : Family R' J' Γ'} {s : Stage R J₀ Γ} {K' : Submodule A' (N₀' × N₁')}
    (hK' : RankedDet.IsStage R' J₀' Γ' K' s.1.2)
    (h : (ofStage hJ s).IsImage f₀ f₁ (ofStage hJ' ⟨(K', s.1.2), hK'⟩)) :
    CarriesImages f₀ f₁ ω (ofStage hJ s) ω' (ofStage hJ' ⟨(K', s.1.2), hK'⟩) ↔
      ∀ x y, Relates (ranked hJ ω) s x y → Relates (ranked hJ' ω') ⟨(K', s.1.2), hK'⟩
        (RankedDet.semilinearMap σ _ f₀ x) (RankedDet.semilinearMap σ _ f₁ y) := by
  refine ⟨fun H x y hxy => ?_, fun H x y hxy => ?_⟩
  · rw [relates_ranked_iff, coe_semilinearMap, coe_semilinearMap]
    exact H _ _ ((relates_ranked_iff hJ).1 hxy)
  · obtain ⟨g₀, -, hg₀, -⟩ := h.2.1.exists_map
    obtain ⟨g₁, -, hg₁, -⟩ := h.2.2.exists_map
    obtain ⟨x', hx'⟩ := exteriorPower.map_surjective (n := s.1.2)
      (f := (s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _) ⟨_, (determinant_left s).le hxy.1⟩
    obtain ⟨y', hy'⟩ := exteriorPower.map_surjective (n := s.1.2)
      (f := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _) ⟨_, (determinant_right s).le hxy.right_mem⟩
    have ex : classOf (ofStage hJ s).left (x' : ExteriorAlgebra R N₀) =
      classOf (ofStage hJ s).left x :=
      (coe_map _ x').symm.trans (congrArg Subtype.val hx')
    have ey : classOf (ofStage hJ s).right (y' : ExteriorAlgebra R N₁) =
      classOf (ofStage hJ s).right y :=
      (coe_map _ y').symm.trans (congrArg Subtype.val hy')
    have := (relates_ranked_iff hJ').1 (H x' y' ((relates_ranked_iff hJ).2
      ((hxy.congr_left ex.symm).congr_right ey.symm)))
    rw [coe_semilinearMap, coe_semilinearMap] at this
    refine (this.congr_left ?_).congr_right ?_
    · exact (exteriorMap_map (i := (ofStage hJ s).left.mkQ.restrictScalars R)
        (i' := (ofStage hJ' ⟨(K', s.1.2), hK'⟩).left.mkQ.restrictScalars R') hg₀ x').symm.trans
        ((congrArg (exteriorMap g₀) ex).trans
          (exteriorMap_map (i := (ofStage hJ s).left.mkQ.restrictScalars R)
            (i' := (ofStage hJ' ⟨(K', s.1.2), hK'⟩).left.mkQ.restrictScalars R') hg₀ x))
    · exact (exteriorMap_map (i := (ofStage hJ s).right.mkQ.restrictScalars R)
        (i' := (ofStage hJ' ⟨(K', s.1.2), hK'⟩).right.mkQ.restrictScalars R') hg₁ y').symm.trans
        ((congrArg (exteriorMap g₁) ey).trans
          (exteriorMap_map (i := (ofStage hJ s).right.mkQ.restrictScalars R)
            (i' := (ofStage hJ' ⟨(K', s.1.2), hK'⟩).right.mkQ.restrictScalars R') hg₁ y))

section ParamChange

variable {φ : A →+* A'} (h : letI := σ.toAlgebra; IsParamChange φ f₀ f₁ J₀ J₀' Γ Γ') (hJ₀ : J₀ ≤ J)
  (hJ : ∃ a, J ^ a ≤ J₀) (hJ' : ∃ a, J' ^ a ≤ J₀')
  (hcof : ∀ L : CommonLattice R J Γ, ∃ s : Stage R J₀ Γ, s.1.1 ≤ L.pairs) (s : Stage R J₀ Γ)

include h hJ₀ hcof s in
/-- **Pullback along a change of parameters is read off at the lattices of one rank.** -/
theorem isPushedBy_iff_ranked (ω : relativeDetLine R J Γ) (ω' : relativeDetLine R' J' Γ') :
    IsPushedBy f₀ f₁ ω.1 ω'.1 ↔
      RankedDet.IsPushedBy f₀ f₁ (ranked hJ ω.1) (ranked hJ' ω'.1) := by
  obtain ⟨L', hL', hL⟩ := exists_isImage h hJ₀ hJ' (ofStage hJ s)
  let _ := σ.toAlgebra
  have hs := h.isStage_imageStage s
  obtain rfl : L' = ofStage hJ' ⟨(_, s.1.2), hs⟩ := Subtype.ext hL'
  exact ((isPushedBy_iff_carriesImages h.injective₀ h.injective₁ h.injective₀' h.injective₁'
    (exists_lattice_le hJ h.directed hcof) (exists_isImage h hJ₀ hJ') ω.2 ω'.2 hL' hL).trans
    (carriesImages_iff_relates hs hL)).trans
    (h.isPushedBy_iff_pushedAt (ω := ⟨_, isCompatible_ranked hJ h.injective₀ h.injective₁ ω.2⟩)
      (z := ⟨_, isCompatible_ranked hJ' h.injective₀' h.injective₁' ω'.2⟩) s).symm

include h hJ₀ hJ hJ' hcof in
/-- **Pullback along a change of parameters is a semilinear map whose values span.** -/
theorem exists_pushMap (hcof' : ∀ L : CommonLattice R' J' Γ', ∃ s : Stage R' J₀' Γ',
    s.1.1 ≤ L.pairs)
    (hne : Nonempty (Stage R J₀ Γ)) : ∃ p : relativeDetLine R J Γ →ₛₗ[σ] relativeDetLine R' J' Γ',
      Submodule.span R' (Set.range p) = ⊤ ∧ ∀ ω ω', IsPushedBy f₀ f₁ ω.1 ω'.1 ↔ ω' = p ω := by
  obtain ⟨s⟩ := hne
  obtain ⟨L', hL', hL⟩ := exists_isImage h hJ₀ hJ' (ofStage hJ s)
  let _ := σ.toAlgebra
  exact (exists_lineMap h.injective₀ h.injective₁ h.injective₀' h.injective₁'
    (exists_lattice_le hJ h.directed hcof) (exists_lattice_le hJ' h.directed' hcof') hL).imp
      fun _ hp => ⟨hp.1, fun ω ω' =>
      (isPushedBy_iff_carriesImages h.injective₀ h.injective₁ h.injective₀' h.injective₁'
        (exists_lattice_le hJ h.directed hcof) (exists_isImage h hJ₀ hJ') ω.2 ω'.2 hL'
          hL).trans (hp.2 ω ω')⟩

end ParamChange

end LanglandsStatement.RelativeDet
