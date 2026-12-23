/-
Flat bundles are determined by their representation.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Families

/-!
# Flat bundles are determined by their representation

Two torsors over a chart with flat frames for one representation are isomorphic: a function on the
scheme of their isomorphisms has an invariant value at the pair of frames, with poles over the
complement of the chart, so the value is a function on the chart.

## Main definitions

* `UnitaryBundles.Cover.IsFrame`: the frames over the two charts.

## Main results

* `UnitaryBundles.IsFlatFrame.exists_hom`: the isomorphism over a chart.
* `UnitaryBundles.Cover.IsFlatAt.nonempty_hom`: the isomorphism on the curve.
-/

noncomputable section

open TensorProduct UpperHalfPlane RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B E : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing E] [Algebra k E] {P Q : AffineTorsor k H B}

/-- Composition with a pairing. -/
theorem comp_pairing {E' : Type u} [CommRing E'] [Algebra k E'] (s : E →ₐ[k] E') {p : P →ₐ[k] E}
    {q : Q →ₐ[k] E} (h : ∀ b, p (algebraMap B P b) = q (algebraMap B Q b))
    (h' : ∀ b, s.comp p (algebraMap B P b) = s.comp q (algebraMap B Q b)) :
    s.comp (pairing p q h) = pairing (s.comp p) (s.comp q) h' :=
  IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ by simp) fun a ↦ by simp

/-- The value of a function on isomorphisms at a pair of points does not change when both move. -/
theorem pairing_act {p : P →ₐ[k] E} {q : Q →ₐ[k] E}
    (h : ∀ b, p (algebraMap B P b) = q (algebraMap B Q b)) (g : WithConv (H →ₐ[k] E))
    (h' : ∀ b, P.isAlgebraCoaction.act p g (algebraMap B P b) =
      Q.isAlgebraCoaction.act q g (algebraMap B Q b)) (w : isom P Q) :
    pairing (P.isAlgebraCoaction.act p g) (Q.isAlgebraCoaction.act q g) h' w =
      pairing p q h w := by
  let hW := P.isAlgebraCoaction.isAlgebraCoaction_relTensor P.isTorsor.isInvariantOver
    Q.isAlgebraCoaction Q.isTorsor.isInvariantOver
  have e : hW.act (pairing p q h) g =
      pairing (P.isAlgebraCoaction.act p g) (Q.isAlgebraCoaction.act q g) h' := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun b ↦ ?_
    · have h1 := DFunLike.congr_fun (P.isAlgebraCoaction.act_comp_of_isEquivariant hW
        (P.isAlgebraCoaction.isEquivariant_relIncludeLeft P.isTorsor.isInvariantOver
          Q.isAlgebraCoaction Q.isTorsor.isInvariantOver) (pairing p q h) g) a
      rw [show (pairing p q h).comp _ = p from AlgHom.ext fun a ↦ by simp] at h1
      rw [pairing_tmul, map_one, mul_one]
      exact h1
    · have h1 := DFunLike.congr_fun (Q.isAlgebraCoaction.act_comp_of_isEquivariant hW
        (P.isAlgebraCoaction.isEquivariant_relIncludeRight P.isTorsor.isInvariantOver
          Q.isAlgebraCoaction Q.isTorsor.isInvariantOver) (pairing p q h) g) b
      rw [show (pairing p q h).comp _ = q from AlgHom.ext fun b ↦ by simp] at h1
      rw [pairing_tmul, map_one, one_mul]
      exact h1
  rw [← e]
  exact hW.act_apply_of_mem_invariants _ _ w.2

/-- A point of the second torsor is determined by the values of the functions on isomorphisms. -/
theorem eq_of_pairing_eq {p : P →ₐ[k] E} {q q' : Q →ₐ[k] E}
    {h : ∀ b, p (algebraMap B P b) = q (algebraMap B Q b)}
    {h' : ∀ b, p (algebraMap B P b) = q' (algebraMap B Q b)}
    (hw : ∀ w : isom P Q, pairing p q h w = pairing p q' h' w) : q = q' := by
  let Λ := P.isTorsor.isomTrivialization Q.isTorsor
  have heq : (pairing p q h).comp (Λ.toAlgHom.restrictScalars k) =
      (pairing p q' h').comp (Λ.toAlgHom.restrictScalars k) := by
    refine IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun b ↦ ?_
    · simp [Λ]
    · simpa [Λ, ← Algebra.TensorProduct.one_def] using hw b
  refine AlgHom.ext fun x ↦ ?_
  have := DFunLike.congr_fun heq (Λ.symm (1 ⊗ₜ x))
  simpa using this

end HopfAlgebra.AffineTorsor

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ} {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K}
  {B E : Type} [CommRing B] [Algebra ℂ B] [CommRing E] [Algebra ℂ E]
  {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}

/-- A function on a chart is determined by its values. -/
theorem IsChart.eq_of_forall (h : IsChart j D v) {a b : E} (hab : ∀ z, v z a = v z b) : a = b := by
  obtain ⟨n, hn⟩ := h.exists_hasPoles b
  exact (h.existsUnique n _ hn fun γ z z' hz => by rw [h.apply_smul γ z z' hz]).unique hab
    fun _ => rfl

/-- The complement of a chart is stable under the group. -/
theorem IsChart.smul_mem_iff (h : IsChart j D v) (γ : Γ) (z : ℍ) : j γ • z ∈ D ↔ z ∈ D := by
  obtain ⟨S, -, -, hS⟩ := h.exists_finite
  rw [hS, hS]
  simp only [smul_smul, ← map_mul]
  exact ⟨fun ⟨δ, hδ⟩ => ⟨_, hδ⟩, fun ⟨δ, hδ⟩ => ⟨δ * γ⁻¹, by simpa using hδ⟩⟩

/-- A chart with another name for its functions. -/
theorem IsChart.of_algEquiv (h : IsChart j D v) (e : B ≃ₐ[ℂ] E) :
    IsChart j D fun z => (v z).comp e.toAlgHom where
  exists_finite := h.exists_finite
  apply_smul γ z z' hz := by rw [h.apply_smul γ z z' hz]
  exists_hasPoles a := h.exists_hasPoles (e a)
  existsUnique n u hu hu' := by
    obtain ⟨a, ha, ha'⟩ := h.existsUnique n u hu hu'
    refine ⟨e.symm a, fun z => ?_, fun b hb => ?_⟩
    · rw [← ha z]
      exact congrArg (v z) (e.apply_symm_apply a)
    · rw [← ha' (e b) hb, e.symm_apply_apply]

variable {X : AffineTorsor ℂ A E} {σ : {z // z ∉ D} → X →ₐ[ℂ] ℂ} {f : B →ₐ[ℂ] E}
  {Q : AffineTorsor ℂ A B}

/-- A map to a flat torsor is determined by the values at the frame. -/
theorem IsFlatFrame.hom_ext (hX : IsFlatFrame j ι ρ v X σ) (hv : IsChart j D v)
    {h h' : AffineTorsor.Hom f Q X} (hh : ∀ z x, σ z (h.toAlgHom x) = σ z (h'.toAlgHom x)) :
    h = h' := by
  refine AffineTorsor.Hom.eq_of_point_eq (P := Q) (h := h) fun w => ?_
  obtain ⟨φ, hφ, -⟩ := AffineTorsor.existsUnique_point h h
  obtain ⟨φ', hφ', -⟩ := AffineTorsor.existsUnique_point h h'
  rw [← hφ, ← hφ']
  refine congrArg _ (hv.eq_of_forall fun z => ?_)
  rw [← hX.apply_algebraMap, ← hX.apply_algebraMap, hφ, hφ']
  have e : (σ z).comp (AffineTorsor.pairing h.toAlgHom h.toAlgHom (h.algebraMap_eq h)) =
      (σ z).comp (AffineTorsor.pairing h.toAlgHom h'.toAlgHom (h.algebraMap_eq h')) :=
    IsAlgebraCoaction.algHom_relTensor_ext (fun a => by simp) fun a => by simp [hh]
  exact DFunLike.congr_fun e w.1

/-- **Flat torsors with one representation are isomorphic**, over any map of bases with a
section. -/
theorem IsFlatFrame.exists_hom (hX : IsFlatFrame j ι ρ v X σ) (hv : IsChart j D v)
    {g : E →ₐ[ℂ] B} (hfg : ∀ b, f (g b) = b) {τ : {z // z ∉ D} → Q →ₐ[ℂ] ℂ}
    (hQ : IsFlatFrame j ι ρ (fun z => (v z).comp f) Q τ) :
    ∃ h : AffineTorsor.Hom f Q X, ∀ z x, σ z (h.toAlgHom x) = τ z x := by
  let P := X.baseChange g
  obtain ⟨h, -, -⟩ := (X.baseChangeHom g).existsUnique_extend (χ := f) (χ' := AlgHom.id ℂ E)
    (fun b => (hfg b).symm) (AffineTorsor.Hom.id X)
  let p : {z // z ∉ D} → P →ₐ[ℂ] ℂ := fun z => (σ z).comp h.toAlgHom
  have hpq : ∀ z b, p z (algebraMap B P b) = τ z (algebraMap B Q b) := fun z b => by
    rw [hQ.apply_algebraMap]
    exact (congrArg (σ z) (h.map_algebraMap b)).trans (hX.apply_algebraMap z _)
  let u : P.A ⊗[B] Q.A → {z // z ∉ D} → ℂ := fun w z => AffineTorsor.pairing (p z) (τ z) (hpq z) w
  have hu : ∀ w, ∃ n, HasPoles n (u w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simpa [u] using hasPoles_const 0⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨max n m, ?_⟩
      simp only [u, map_add]
      exact (hn.mono (le_max_left n m)).add (hm.mono (le_max_right n m))
    | tmul a b =>
      obtain ⟨n, hn⟩ := hX.exists_hasPoles (h.toAlgHom a)
      obtain ⟨m, hm⟩ := hQ.exists_hasPoles b
      refine ⟨n + m, ?_⟩
      simp only [u, AffineTorsor.pairing_tmul]
      exact hn.mul hm
  have hinv : ∀ (w : AffineTorsor.isom P Q) γ (z z' : {z // z ∉ D}), j γ • z.1 = z' →
      u w z' = u w z := fun w γ z z' hz => by
    have e1 : P.isAlgebraCoaction.act (p z') (ι (ρ γ)) = p z :=
      (P.isAlgebraCoaction.act_comp_of_isEquivariant X.isAlgebraCoaction h.isEquivariant
        (σ z') (ι (ρ γ))).symm.trans (congrArg (·.comp h.toAlgHom) (hX.apply_smul γ z z' hz))
    have e2 : Q.isAlgebraCoaction.act (τ z') (ι (ρ γ)) = τ z := hQ.apply_smul γ z z' hz
    have key : ∀ {p₁ p₂ : P →ₐ[ℂ] ℂ} {q₁ q₂ : Q →ₐ[ℂ] ℂ}
        (h₁ : ∀ b, p₁ (algebraMap B P b) = q₁ (algebraMap B Q b))
        (h₂ : ∀ b, p₂ (algebraMap B P b) = q₂ (algebraMap B Q b)), p₁ = p₂ → q₁ = q₂ →
        AffineTorsor.pairing p₁ q₁ h₁ w = AffineTorsor.pairing p₂ q₂ h₂ w := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    exact (AffineTorsor.pairing_act (hpq z') (ι (ρ γ)) (fun b => by rw [e1, e2, hpq]) w).symm.trans
      (key _ _ e1 e2)
  have hφ : ∀ w : AffineTorsor.isom P Q, ∃ a, ∀ z, v z a = u w z := fun w => by
    obtain ⟨n, hn⟩ := hu w
    exact (hv.existsUnique n _ hn (hinv w)).exists
  choose φ hφ using hφ
  let Φ : AffineTorsor.isom P Q →ₐ[ℂ] E :=
    { toFun := φ
      map_one' := hv.eq_of_forall fun z => by simp [hφ, u]
      map_zero' := hv.eq_of_forall fun z => by simp [hφ, u]
      map_add' := fun x y => hv.eq_of_forall fun z => by simp [hφ, u]
      map_mul' := fun x y => hv.eq_of_forall fun z => by simp [hφ, u]
      commutes' := fun c => hv.eq_of_forall fun z => by
        rw [hφ, AlgHom.commutes]
        exact AlgHom.commutes _ c }
  obtain ⟨h', hh'⟩ := AffineTorsor.exists_hom_of_point h Φ fun b => hv.eq_of_forall fun z => by
    refine (hφ _ z).trans ?_
    simp only [u]
    rw [Subalgebra.coe_algebraMap, Algebra.TensorProduct.algebraMap_apply,
      AffineTorsor.pairing_tmul, map_one, mul_one, hpq, hQ.apply_algebraMap]
    rfl
  refine ⟨h', fun z => DFunLike.congr_fun (f := (σ z).comp h'.toAlgHom) ?_⟩
  refine AffineTorsor.eq_of_pairing_eq (p := p z) (h := fun b => ?_) (h' := hpq z) fun w => ?_
  · exact congrArg (σ z) (h.algebraMap_eq h' b)
  · have e := AffineTorsor.comp_pairing (σ z) (h.algebraMap_eq h') fun b =>
      congrArg (σ z) (h.algebraMap_eq h' b)
    refine (DFunLike.congr_fun e w.1).symm.trans ?_
    rw [AlgHom.comp_apply, ← hh', hX.apply_algebraMap]
    exact hφ w z

/-- The points of a chart with constants. -/
theorem IsChart.tensor (h : IsChart j D v) : IsChart j D fun z =>
    Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (v z) fun _ _ => .all _ _ := by
  have e : (fun z => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (v z) fun _ _ => .all _ _) =
      fun z => (v z).comp (Algebra.TensorProduct.lid ℂ E).toAlgHom :=
    funext fun z => Algebra.TensorProduct.ext' fun a b => by simp
  rw [e]
  exact h.of_algEquiv _

/-- Flat torsors with one representation are isomorphic, over a point of the parameters. -/
theorem IsFlatFrame.exists_hom_map {R : Type} [CommRing R] [Algebra ℂ R] {χ : R →ₐ[ℂ] ℂ}
    (hv : IsChart j D v) {X : AffineTorsor ℂ A (ℂ ⊗[ℂ] E)} {σ : {z // z ∉ D} → X →ₐ[ℂ] ℂ}
    (hX : IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (v z)
      fun _ _ => .all _ _) X σ) {Q : AffineTorsor ℂ A (R ⊗[ℂ] E)} {τ : {z // z ∉ D} → Q →ₐ[ℂ] ℂ}
    (hQ : IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift χ (v z) fun _ _ => .all _ _) Q τ) :
    ∃ h : AffineTorsor.Hom (Algebra.TensorProduct.map χ (AlgHom.id ℂ E)) Q X,
      ∀ z x, σ z (h.toAlgHom x) = τ z x := by
  refine hX.exists_hom hv.tensor (g := Algebra.TensorProduct.map (Algebra.ofId ℂ R) (AlgHom.id ℂ E))
    (fun b => ?_) ?_
  · induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [Algebra.ofId_apply]
  · convert hQ using 2 with z
    exact Algebra.TensorProduct.ext' fun a b => by simp

variable {C : TwoChartCurve ℂ} {U : Cover j C} {R : Type} [CommRing R] [Algebra ℂ R]
  {T : TwoChartTorsor A C R} {χ : R →ₐ[ℂ] ℂ}

/-- The frames of a flat bundle over the two charts. -/
@[mk_iff]
structure Cover.IsFrame (U : Cover j C) (ι : K →* WithConv (A →ₐ[ℂ] ℂ)) (ρ : Γ →* K)
    (T : TwoChartTorsor A C R) (χ : R →ₐ[ℂ] ℂ) (σ₀ : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ)
    (σ₁ : {z // z ∉ U.D₁} → T.P₁ →ₐ[ℂ] ℂ) : Prop where
  isFlatFrame₀ : IsFlatFrame j ι ρ
    (fun z => Algebra.TensorProduct.lift χ (U.v₀ z) fun _ _ => .all _ _) T.P₀ σ₀
  isFlatFrame₁ : IsFlatFrame j ι ρ
    (fun z => Algebra.TensorProduct.lift χ (U.v₁ z) fun _ _ => .all _ _) T.P₁ σ₁
  exists_overlap : ∃ σ, IsFlatFrame j ι ρ
    (fun z => Algebra.TensorProduct.lift χ (U.v z) fun _ _ => .all _ _) T.P σ ∧
      (∀ z x, σ z (T.ι₀.toAlgHom x) = σ₀ ⟨z, fun h => z.2 (.inl h)⟩ x) ∧
      ∀ z x, σ z (T.ι₁.toAlgHom x) = σ₁ ⟨z, fun h => z.2 (.inr h)⟩ x

/-- A bundle is flat if it has frames. -/
theorem Cover.isFlatAt_iff_exists_isFrame :
    U.IsFlatAt ι ρ T χ ↔ ∃ σ₀ σ₁, U.IsFrame ι ρ T χ σ₀ σ₁ := by
  constructor
  · rintro ⟨σ₀, σ₁, σ, h₀, h₁, h⟩
    exact ⟨σ₀, σ₁, h₀, h₁, σ, h⟩
  · rintro ⟨σ₀, σ₁, h₀, h₁, σ, h⟩
    exact ⟨σ₀, σ₁, σ, h₀, h₁, h⟩

/-- The frames of two flat bundles with one representation belong to a map. -/
theorem Cover.IsFrame.exists_hom {σ₀ : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ}
    {σ₁ : {z // z ∉ U.D₁} → T.P₁ →ₐ[ℂ] ℂ} (hT : U.IsFrame ι ρ T χ σ₀ σ₁) {T' : TwoChartTorsor A C ℂ}
    {σ₀' : {z // z ∉ U.D₀} → T'.P₀ →ₐ[ℂ] ℂ} {σ₁' : {z // z ∉ U.D₁} → T'.P₁ →ₐ[ℂ] ℂ}
    (hT' : U.IsFrame ι ρ T' (AlgHom.id ℂ ℂ) σ₀' σ₁') : ∃ f : TwoChartTorsor.Hom χ T T',
      (∀ z x, σ₀' z (f.map₀ x) = σ₀ z x) ∧ ∀ z x, σ₁' z (f.map₁ x) = σ₁ z x := by
  obtain ⟨h₀, h₁, σ, h, hc₀, hc₁⟩ := hT
  obtain ⟨h₀', h₁', σ', h', hc₀', hc₁'⟩ := hT'
  obtain ⟨f₀, hf₀⟩ := h₀'.exists_hom_map U.isChart₀ h₀
  obtain ⟨f₁, hf₁⟩ := h₁'.exists_hom_map U.isChart₁ h₁
  obtain ⟨f, hf⟩ := h'.exists_hom_map U.isChart h
  refine ⟨⟨f₀.toAlgHom, f₁.toAlgHom, f.toAlgHom, f₀.map_algebraMap, f₁.map_algebraMap,
    f.map_algebraMap, f₀.isEquivariant, f₁.isEquivariant, f.isEquivariant, ?_, ?_⟩, hf₀, hf₁⟩
  · refine congrArg AffineTorsor.Hom.toAlgHom (h'.hom_ext U.isChart.tensor
      (f := (Algebra.TensorProduct.map χ (AlgHom.id ℂ C.A)).comp ((C.res₀ R).restrictScalars ℂ))
      (h := f.comp T.ι₀ fun _ => rfl) (h' := T'.ι₀.comp f₀ fun b => ?_) fun z x => ?_)
    · induction b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp
    · exact (hf z _).trans ((hc₀ z x).trans ((hf₀ _ x).symm.trans (hc₀' z _).symm))
  · refine congrArg AffineTorsor.Hom.toAlgHom (h'.hom_ext U.isChart.tensor
      (f := (Algebra.TensorProduct.map χ (AlgHom.id ℂ C.A)).comp ((C.res₁ R).restrictScalars ℂ))
      (h := f.comp T.ι₁ fun _ => rfl) (h' := T'.ι₁.comp f₁ fun b => ?_) fun z x => ?_)
    · induction b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp
    · exact (hf z _).trans ((hc₁ z x).trans ((hf₁ _ x).symm.trans (hc₁' z _).symm))

/-- **Flat bundles are determined by their representation.** -/
theorem Cover.IsFlatAt.nonempty_hom (hT : U.IsFlatAt ι ρ T χ) {T' : TwoChartTorsor A C ℂ}
    (hT' : U.IsFlatAt ι ρ T' (AlgHom.id ℂ ℂ)) : Nonempty (TwoChartTorsor.Hom χ T T') := by
  obtain ⟨σ₀, σ₁, h⟩ := Cover.isFlatAt_iff_exists_isFrame.1 hT
  obtain ⟨σ₀', σ₁', h'⟩ := Cover.isFlatAt_iff_exists_isFrame.1 hT'
  exact ⟨(h.exists_hom h').choose⟩

end UnitaryBundles
