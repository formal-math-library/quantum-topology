import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedFock
import Canon.Lemmas.FurtherTheory.StolzTeichner.FockExists

/-!
# The Fock module as a quotient of the Clifford algebra

The Fock module of a bordism with empty incoming collar and without closed spinors is the completion
of the quotient of the Clifford algebra of the outgoing collar by the left ideal that the boundary
values of harmonic spinors generate.  For a bordism with any incoming collar this ideal is taken for
the harmonic spinors that vanish there.

## Main results

* `FurtherTheory.ModuleSheaf.exists_quotientModule`: the completed quotient of an algebra over the
  point by a graded left ideal.
* `FurtherTheory.Bordism.IsFockModule.exists_isDenseInducing`: the Fock module.
* `FurtherTheory.Bordism.IsFockModule.app_eq_zero_iff`: the elements of the Clifford algebra that
  annihilate the vacuum.
-/

open TopologicalSpace Set Topology Module

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}} {A₀ A₁ V : ModuleSheaf S}

/-- The quotient of a locally convex space by a subspace is locally convex. -/
theorem locallyConvexSpace_of_isOpenQuotientMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (f : E →ₗ[ℝ] F) (hf : IsOpenQuotientMap f) :
    LocallyConvexSpace ℝ F := by
  have h := (LocallyConvexSpace.convex_basis_zero ℝ E).map f
  rw [hf.map_nhds_eq, map_zero] at h
  exact .ofBasisZero ℝ F _ _ h fun s hs => hs.2.linear_image f

/-- If a vector space `E` acts on a graded locally convex space, then it acts on the completion of
each graded quotient, a family over the point. -/
theorem ModuleSheaf.exists_quotientAction (hS : S.IsPoint) {E X : Type} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
    {φ : E →ₗ[ℂ] X →ₗ[ℂ] X} (hφ : Continuous fun p : E × X => φ p.1 p.2) {P : X →ₗ[ℂ] X}
    (hPc : Continuous P) (hP : ∀ x, P (P x) = x) {J : Submodule ℂ X}
    (hJ : ∀ a, ∀ x ∈ J, φ a x ∈ J) (hPJ : ∀ x ∈ J, P x ∈ J) :
    ∃ (W : ModuleSheaf S) (l : E →ₗ[ℂ] W.sections ⊤ →ₗ[ℂ] W.sections ⊤)
      (q : X ⧸ J →ₗ[ℂ] W.sections ⊤), IsDenseInducing q ∧
        (Continuous fun p : E × W.sections ⊤ => l p.1 p.2) ∧
        (∀ a x, l a (q (J.mkQ x)) = q (J.mkQ (φ a x))) ∧
          ∀ x, W.parity ⊤ (q (J.mkQ x)) = q (J.mkQ (P x)) := by
  let Q := X ⧸ J
  have : LocallyConvexSpace ℝ Q :=
    locallyConvexSpace_of_isOpenQuotientMap (J.mkQ.restrictScalars ℝ) J.isOpenQuotientMap_mkQ
  let U : UniformSpace Q := IsTopologicalAddGroup.rightUniformSpace Q
  have : IsUniformAddGroup Q := isUniformAddGroup_of_addCommGroup
  let ψ : E × ℂ →ₗ[ℂ] Q →ₗ[ℂ] Q :=
    (J.liftQ (φ.compr₂ J.mkQ).flip fun x hx => LinearMap.ext fun a =>
      (Submodule.Quotient.mk_eq_zero J).2 (hJ a x hx)).flip.coprod
        (LinearMap.toSpanSingleton ℂ _ (J.mapQ J P hPJ))
  have hψ (a c x) : ψ (a, c) (J.mkQ x) = J.mkQ (φ a x + c • P x) := rfl
  have hψc : Continuous fun p : (E × ℂ) × Q => ψ p.1 p.2 :=
    (IsOpenQuotientMap.id.prodMap J.isOpenQuotientMap_mkQ).continuous_comp_iff.1
      (J.continuous_mkQ.comp ((hφ.comp (continuous_fst.fst.prodMk continuous_snd)).add
        (continuous_fst.snd.smul (hPc.comp continuous_snd))))
  obtain ⟨N, _, _, _, _, _, _, _, _, i, l, hi, hl, h⟩ := exists_moduleCompletion hψc
  have hlc (a) : Continuous (l a) := hl.comp (.prodMk_right a)
  have hlP (x) : l (0, 1) (i (J.mkQ x)) = i (J.mkQ (P x)) := by
    rw [h, hψ, map_zero, LinearMap.zero_apply, zero_add, one_smul]
  obtain ⟨W, j, hj⟩ := exists_pointModule hS (P := l (0, 1)) (hlc _) fun y =>
    (hi.dense.comp J.mkQ_surjective.denseRange i.continuous).induction_on y
      (isClosed_eq ((hlc _).comp (hlc _)) continuous_id) fun x => by
        rw [Function.comp_apply, hlP, hlP, hP]
  refine ⟨W, ((l ∘ₗ LinearMap.inl ℂ _ _).compl₂ j.symm.toLinearMap).compr₂ j.toLinearMap,
    j.toLinearMap ∘ₗ i, ⟨j.toHomeomorph.isInducing.comp hi.isInducing,
      j.surjective.denseRange.comp hi.dense j.continuous⟩, j.continuous.comp (hl.comp
        (.prodMk (.prodMk continuous_fst continuous_const) (j.symm.continuous.comp
          continuous_snd))), fun a x => congrArg j ?_, fun x => (hj _).trans (congrArg j (hlP x))⟩
  refine (congrArg (l _) (j.symm_apply_apply _)).trans ((h _ _).trans (congrArg i ?_))
  rw [LinearMap.inl_apply, hψ, zero_smul, add_zero]

/-- An algebra over the point acts on the completion of its quotient by a graded left ideal. -/
theorem ModuleSheaf.exists_quotientModule (hS : S.IsPoint) {m : Bilinear A₁ A₁ A₁}
    {I : Submodule ℂ (A₁.sections ⊤)} (hm : ∀ a, ∀ x ∈ I, m.app ⊤ a x ∈ I)
    (hp : ∀ x ∈ I, A₁.parity ⊤ x ∈ I) :
    ∃ (W : ModuleSheaf S) (l : Bilinear A₁ W W) (q : A₁.sections ⊤ ⧸ I →ₗ[ℂ] W.sections ⊤),
      IsDenseInducing q ∧ (∀ a x, l.app ⊤ a (q (I.mkQ x)) = q (I.mkQ (m.app ⊤ a x))) ∧
        ∀ x, W.parity ⊤ (q (I.mkQ x)) = q (I.mkQ (A₁.parity ⊤ x)) := by
  obtain ⟨W, l, q, hq, hlc, hl, hP⟩ := exists_quotientAction hS (m.continuous ⊤)
    (A₁.continuous_parity ⊤) (A₁.parity_parity ⊤) hm hp
  have hc (a) : Continuous (l a) := hlc.comp (.prodMk_right a)
  obtain ⟨l', rfl⟩ := exists_bilinear_point hS hlc fun a y =>
    (hq.dense.comp I.mkQ_surjective.denseRange hq.continuous).induction_on y
      (isClosed_eq ((W.continuous_parity ⊤).comp (hc _)) ((hc _).comp (W.continuous_parity ⊤)))
      fun x => by rw [Function.comp_apply, hl, hP, hP, hl, m.app_parity]
  exact ⟨W, l', q, hq, hl, hP⟩

namespace Bordism

variable {Y₀ Y₁ : Collar S} {B : Bordism Y₀ Y₁} {m₀ : Bilinear A₀ A₀ A₀} {e₀ : A₀.sections ⊤}
  {j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤} {m₁ : Bilinear A₁ A₁ A₁} {e₁ : A₁.sections ⊤}
  {j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤} {l : Bilinear A₁ V V} {r : Bilinear V A₀ V}
  {v : (B.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}

variable (B m₁ j₁) in
/-- The left ideal of the Clifford algebra of the outgoing collar that is generated by the boundary
values of the harmonic spinors on a bordism with boundary value zero on the incoming collar. -/
def boundaryIdeal : Submodule ℂ (A₁.sections ⊤) :=
  Submodule.span ℂ {x | ∃ b a₁, B.IsBoundaryValue a₁ 0 ∧ m₁.app ⊤ b (j₁ a₁) = x}

/-- If the incoming collar is empty, then all boundary values lie in the ideal. -/
theorem boundaryIdeal_eq [IsEmpty Y₀.core.space] : B.boundaryIdeal m₁ j₁ =
    .span ℂ {x | ∃ b a₁ a₀, B.IsBoundaryValue a₁ a₀ ∧ m₁.app ⊤ b (j₁ a₁) = x} := by
  have : Subsingleton (Y₀.core.oddFunctions ⊤) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  exact congrArg _ (Set.ext fun _ => exists₂_congr fun _ a₁ =>
    ⟨fun h => ⟨0, h⟩, fun ⟨a₀, h⟩ => Subsingleton.elim a₀ 0 ▸ h⟩)

/-- The left ideal of the boundary values is graded. -/
theorem app_mem_boundaryIdeal (h : Y₁.IsCliffordAlgebra m₁ e₁ j₁) {x : A₁.sections ⊤}
    (hx : x ∈ B.boundaryIdeal m₁ j₁) :
    (∀ a, m₁.app ⊤ a x ∈ B.boundaryIdeal m₁ j₁) ∧ A₁.parity ⊤ x ∈ B.boundaryIdeal m₁ j₁ := by
  refine ⟨fun a => (Submodule.map_span_le (m₁.app ⊤ a) _ _).2 ?_ ⟨x, hx, rfl⟩,
    (Submodule.map_span_le (A₁.parity ⊤) _ _).2 ?_ ⟨x, hx, rfl⟩⟩
  · rintro _ ⟨b, a₁, ha, rfl⟩
    exact Submodule.subset_span ⟨m₁.app ⊤ a b, a₁, ha, h.2.1.1 _ _ _⟩
  · rintro _ ⟨b, a₁, ha, rfl⟩
    rw [m₁.app_parity, h.2.1.2.2.2.1, map_neg]
    exact neg_mem (Submodule.subset_span ⟨_, a₁, ha, rfl⟩)

variable [IsEmpty Y₀.core.space] (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v)

include h

/-- **The Fock module of a bordism with empty incoming collar and without closed spinors is the
completion of the quotient of the Clifford algebra by the left ideal of the boundary values.** -/
theorem IsFockModule.exists_isDenseInducing :
    ∃ q : A₁.sections ⊤ ⧸ B.boundaryIdeal m₁ j₁ →ₗ[ℂ] V.sections ⊤, IsDenseInducing q ∧
      ∀ a, q (Submodule.mkQ _ a) = l.app ⊤ a (v (.constOfIsEmpty ℂ _ _ 1)) := by
  obtain ⟨hA₀, hA₁, -, hV, hv, huniv⟩ := id h
  let I := B.boundaryIdeal m₁ j₁
  let f := (l.app ⊤).flip (v (.constOfIsEmpty ℂ _ _ 1))
  have hf : I ≤ LinearMap.ker f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, a₁, ha, rfl⟩
    refine (hV.2.1 _ _ _).trans ?_
    rw [(hv _).2 a₁ 0 ha, map_zero, map_zero, smul_zero, map_zero]
  obtain ⟨W, l', q, hq, hql, hqP⟩ := exists_quotientModule hA₁.1 (m := m₁) (I := I)
    (fun a x hx => (app_mem_boundaryIdeal hA₁ hx).1 a) fun x hx => (app_mem_boundaryIdeal hA₁ hx).2
  obtain ⟨_, r', h₁, -, h₂, -⟩ := exists_isBimodule hA₀ hA₀ W
  have hr (c : S.functions ⊤) (y : W.sections ⊤) : r'.app ⊤ y (c • e₀) = c • y := by
    rw [r'.app_smul_right_even _ _ _ _ (hA₀.1.parity_eq _), (h₁ y).2]
  have hd : DenseRange fun a => q (I.mkQ a) :=
    hq.dense.comp I.mkQ_surjective.denseRange hq.continuous
  have hc (a) : Continuous (l'.app ⊤ a) := (l'.continuous ⊤).comp (.prodMk_right a)
  have hW : IsBimodule m₀ e₀ m₁ e₁ l' r' := by
    refine ⟨fun x => ⟨?_, (h₁ x).2⟩, fun a b x => ?_, h₂, fun a x b => ?_⟩
    · exact hd.induction_on x (isClosed_eq (hc _) continuous_id) fun x => by
        rw [hql, (hA₁.2.1.2.1 x).1]
    · exact hd.induction_on x (isClosed_eq (hc _) ((hc _).comp (hc _))) fun x => by
        rw [hql, hql, hql, hA₁.2.1.1]
    · obtain ⟨c, rfl⟩ := hA₀.exists_smul_unit b
      rw [hr, hr, l'.app_smul_right_even _ _ _ _ (hA₀.1.parity_eq _)]
  obtain ⟨L, ⟨hLl, -, hLv⟩, -⟩ := huniv l' r' hW (vacua ![] (q (I.mkQ e₁))) fun d => by
    refine ⟨?_, fun a₁ a₀ ha => ?_⟩
    · change W.parity ⊤ (d ![] • q (I.mkQ e₁)) = (-1 : ℤ) ^ 0 • d ![] • q (I.mkQ e₁)
      rw [map_smul, hqP, Bilinear.parity_one hA₁.2.1.2.1, pow_zero, one_smul]
    · obtain rfl : a₀ = 0 := Subtype.ext (Subsingleton.elim _ _)
      change l'.app ⊤ (j₁ a₁) (d ![] • q (I.mkQ e₁)) = _
      have h₀ : I.mkQ (j₁ a₁) = 0 := (Submodule.Quotient.mk_eq_zero I).2
        (Submodule.subset_span ⟨e₁, a₁, ha, (hA₁.2.1.2.1 _).1⟩)
      rw [map_smul, hql, (hA₁.2.1.2.1 _).2, h₀, map_zero, smul_zero, map_zero, map_zero, smul_zero]
  have hL (y) : L.app ⊤ (I.liftQ f hf y) = q y := by
    obtain ⟨a, rfl⟩ := I.mkQ_surjective y
    refine (hLl a _).trans ((congrArg (l'.app ⊤ a) ((hLv _).trans (one_smul ℂ _))).trans ?_)
    rw [hql, (hA₁.2.1.2.1 a).2]
  refine ⟨I.liftQ f hf, ⟨.of_comp ?_ (L.continuous ⊤)
    ((congrArg IsInducing (funext hL)).mpr hq.isInducing), ?_⟩, fun a => rfl⟩
  · exact I.isQuotientMap_mkQ.continuous_iff.2 ((l.continuous ⊤).comp (.prodMk_left _))
  · refine Dense.mono (Submodule.span_le (p := LinearMap.range (I.liftQ f hf)).2 ?_) h.dense
    rintro _ ⟨a, d, b, rfl⟩
    obtain ⟨c, rfl⟩ := hA₀.exists_smul_unit b
    have hd : d = d ![] • .constOfIsEmpty ℂ _ _ 1 := AlternatingMap.ext fun x => by
      rw [Subsingleton.elim x ![]]
      exact (mul_one _).symm
    refine ⟨I.mkQ (d ![] • c • a), (map_smul f _ _).trans ?_⟩
    rw [r.app_smul_right_even _ _ _ _ (hA₀.1.parity_eq _), (hV.1 _).2,
      l.app_smul_right_even _ _ _ _ (hA₀.1.parity_eq _), ← l.app_smul_left]
    exact (map_smul (l.app ⊤ (c • a)) _ _).symm.trans
      (congrArg _ ((congrArg v hd).trans (map_smul v _ _)).symm)

/-- The products of the vacuum with the elements of the Clifford algebra are dense. -/
theorem IsFockModule.denseRange :
    DenseRange fun a => l.app ⊤ a (v (.constOfIsEmpty ℂ _ _ 1)) := by
  obtain ⟨q, hq, hqv⟩ := h.exists_isDenseInducing
  rw [← funext hqv]
  exact hq.dense.comp (Submodule.mkQ_surjective _).denseRange hq.continuous

/-- The elements of the Clifford algebra that annihilate the vacuum are those of the closed left
ideal of the boundary values. -/
theorem IsFockModule.app_eq_zero_iff (a : A₁.sections ⊤) :
    l.app ⊤ a (v (.constOfIsEmpty ℂ _ _ 1)) = 0 ↔
      a ∈ closure (B.boundaryIdeal m₁ j₁ : Set (A₁.sections ⊤)) := by
  obtain ⟨q, hq, hqv⟩ := h.exists_isDenseInducing
  let I := B.boundaryIdeal m₁ j₁
  have h₁ : closure {0} = q ⁻¹' {0} := by
    rw [hq.isInducing.closure_eq_preimage_closure_image, image_singleton, map_zero]
    exact congrArg _ closure_singleton
  have h₂ : I.mkQ ⁻¹' {0} = I := congrArg SetLike.coe I.ker_mkQ
  rw [← h₂, ← I.isOpenQuotientMap_mkQ.isOpenMap.preimage_closure_eq_closure_preimage
    I.continuous_mkQ, h₁, ← hqv]
  rfl

end Bordism

end FurtherTheory

end
