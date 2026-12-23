/-
Isomorphisms between flat bundles.
-/
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.AffineGroup.TorsorLifting.SplitForms
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Conjugation
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MaximumPrinciple
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Orbits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PolarRows
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# Isomorphisms of flat bundles

The frames of a flat bundle for two representations differ by a holomorphic function on the
half-plane with values in the complexification of the group.  Its norm in a faithful unitary
representation has a maximum, since the quotient is compact, so it is constant, and the
representations are conjugate.

## Main results

* `UnitaryBundles.Cover.isFlatAt_comp_iff`: flat members of a change of base.
* `UnitaryBundles.Cover.IsFrame.exists_act_eq`: the function between two frames.
* `UnitaryBundles.eq_of_forall_mul_eq`: the maximum principle.
* `UnitaryBundles.Cover.IsFlatAt.exists_conj_eq`: isomorphic flat bundles have conjugate
  representations.
-/

noncomputable section

open Filter Topology TensorProduct UpperHalfPlane RightComodule WithConv FlatConnection LaszloTheta
open LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection QuantumRep.SUn
open HopfAlgebra (AffineTorsor IsComplexification)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups

universe u

/-- The element of the group between two points of a torsor is a function of the pair. -/
theorem HopfAlgebra.AffineTorsor.exists_pairing_eq {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] (P : AffineTorsor k H B) (a : H) :
    ∃ t : P.A ⊗[B] P.A, ∀ {E : Type u} [CommRing E] [Algebra k E] (p q : P →ₐ[k] E)
      (h : ∀ b, p (algebraMap B P b) = q (algebraMap B P b)) (g : WithConv (H →ₐ[k] E)),
      P.isAlgebraCoaction.act p g = q → g.ofConv a = AffineTorsor.pairing p q h t := by
  refine ⟨P.isTorsor.shearInv (1 ⊗ₜ a), fun {E} _ _ p q h g hg => ?_⟩
  have h1 : ∀ z : P.A ⊗[B] P.A, Algebra.TensorProduct.lift p g.ofConv (fun _ _ => .all _ _)
      (P.isAlgebraCoaction.relShear P.isTorsor.isInvariantOver z) = AffineTorsor.pairing p q h z :=
    fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b b' =>
        rw [IsAlgebraCoaction.relShear_tmul, map_mul, ← P.isAlgebraCoaction.act_apply, hg]
        simp
  rw [← h1, P.isTorsor.relShear_shearInv]
  simp

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ} {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ ρ' : Γ →* K}

/-- Poles of functions on a tensor product. -/
theorem exists_hasPoles_of_tmul {R X Y : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] {F : {z // z ∉ D} → X ⊗[R] Y →+ ℂ}
    (h : ∀ x y, ∃ n, HasPoles n fun z => F z (x ⊗ₜ y)) (t : X ⊗[R] Y) :
    ∃ n, HasPoles n fun z => F z t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simpa using hasPoles_const 0⟩
  | tmul x y => exact h x y
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    simp only [map_add]
    exact ⟨max n m, (hn.mono (le_max_left n m)).add (hm.mono (le_max_right n m))⟩

/-! ### Frames over a chart -/

section Frames

variable {B E : Type} [CommRing B] [Algebra ℂ B] [CommRing E] [Algebra ℂ E]
  {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} {P : AffineTorsor ℂ A B} {Q : AffineTorsor ℂ A E} {f : B →ₐ[ℂ] E}

/-- The group acts freely on the points of a torsor. -/
theorem eq_of_translatePoint_eq {p : P →ₐ[ℂ] ℂ} {g g' : WithConv (A →ₐ[ℂ] ℂ)}
    (h : translatePoint p g = translatePoint p g') : g = g' :=
  (P.isTorsor.existsUnique_act_eq p (translatePoint p g') fun b =>
    (P.isAlgebraCoaction.act_algebraMap P.isTorsor.isInvariantOver p g' b).symm).unique h rfl

/-- The action of the group and maps of torsors. -/
theorem translatePoint_comp (h : AffineTorsor.Hom f P Q) (p : Q →ₐ[ℂ] ℂ)
    (g : WithConv (A →ₐ[ℂ] ℂ)) :
    translatePoint (P := P) (p.comp h.toAlgHom) g = (translatePoint p g).comp h.toAlgHom :=
  (P.isAlgebraCoaction.act_comp_of_isEquivariant Q.isAlgebraCoaction h.isEquivariant p g).symm

/-- A frame of a torsor gives one of each torsor that maps to it. -/
theorem IsFlatFrame.comp {σ : {z // z ∉ D} → Q →ₐ[ℂ] ℂ} (hσ : IsFlatFrame j ι ρ v Q σ)
    (h : AffineTorsor.Hom f P Q) :
    IsFlatFrame j ι ρ (fun z => (v z).comp f) P fun z => (σ z).comp h.toAlgHom where
  apply_algebraMap z b := (congrArg (σ z) (h.map_algebraMap b)).trans (hσ.apply_algebraMap z _)
  exists_hasPoles x := hσ.exists_hasPoles _
  apply_smul γ z z' hz := by rw [translatePoint_comp, hσ.apply_smul γ z z' hz]

/-- A frame of a torsor gives one of its change of base. -/
theorem IsFlatFrame.exists_comp_eq {σ : {z // z ∉ D} → P →ₐ[ℂ] ℂ}
    (hσ : IsFlatFrame j ι ρ (fun z => (v z).comp f) P σ) (h : AffineTorsor.Hom f P Q)
    (hv : ∀ b, ∃ n, HasPoles n fun z => v z b)
    (hv' : ∀ γ (z z' : {z // z ∉ D}), j γ • z.1 = z' → v z' = v z) :
    ∃ σ', IsFlatFrame j ι ρ v Q σ' ∧ ∀ z, (σ' z).comp h.toAlgHom = σ z := by
  choose σ' hσ' hb using fun z => (h.existsUnique_algHom (σ z) (v z) (hσ.apply_algebraMap z)).exists
  refine ⟨σ', ⟨fun z => DFunLike.congr_fun (hb z), fun x => ?_, fun γ z z' hz => ?_⟩, hσ'⟩
  · induction x using h.induction_on with
    | zero => exact ⟨0, by simpa using hasPoles_const 0⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      simp only [map_add]
      exact ⟨max n m, (hn.mono (le_max_left n m)).add (hm.mono (le_max_right n m))⟩
    | mul b a =>
      obtain ⟨n, hn⟩ := hv b
      obtain ⟨m, hm⟩ := hσ.exists_hasPoles a
      refine ⟨n + m, ?_⟩
      convert hn.mul hm using 2 with z
      rw [map_mul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun (hb z) b) (DFunLike.congr_fun (hσ' z) a)
  · refine h.algHom_ext (fun a => ?_) fun b => ?_
    · refine (DFunLike.congr_fun (translatePoint_comp h (σ' z') (ι (ρ γ))) a).symm.trans ?_
      rw [hσ' z', hσ.apply_smul γ z z' hz, ← hσ' z]
      rfl
    · refine (Q.isAlgebraCoaction.act_algebraMap Q.isTorsor.isInvariantOver _ _ b).trans ?_
      exact (DFunLike.congr_fun (hb z') b).trans ((DFunLike.congr_fun (hv' γ z z' hz) b).trans
        (DFunLike.congr_fun (hb z) b).symm)

variable {σ σ' : {z // z ∉ D} → Q →ₐ[ℂ] ℂ}

/-- A translate of a frame is one for the conjugate representation. -/
theorem IsFlatFrame.conj (hσ : IsFlatFrame j ι ρ v Q σ) (k : K) :
    IsFlatFrame j ι ((MulAut.conj k).toMonoidHom.comp ρ) v Q fun z =>
      translatePoint (σ z) (ι k⁻¹) where
  apply_algebraMap z b :=
    (Q.isAlgebraCoaction.act_algebraMap Q.isTorsor.isInvariantOver _ _ b).trans
      (hσ.apply_algebraMap z b)
  exists_hasPoles x := exists_hasPoles_of_tmul
    (F := fun z => (Algebra.TensorProduct.lift (σ z) (ι k⁻¹).ofConv fun _ _ => .all _ _ :
      Q.A ⊗[ℂ] A →+ ℂ)) (fun x a => by
        obtain ⟨n, hn⟩ := hσ.exists_hasPoles x
        exact ⟨n + 0, by simpa [Pi.mul_def] using hn.mul (hasPoles_const _)⟩) _
  apply_smul γ z z' hz := by
    have h1 := Q.isAlgebraCoaction.act_act (σ z') (ι k⁻¹) (ι (k * ρ γ * k⁻¹))
    refine h1.trans ?_
    rw [← map_mul, mul_assoc k, inv_mul_cancel_left, map_mul, ← Q.isAlgebraCoaction.act_act]
    exact congrArg (Q.isAlgebraCoaction.act · (ι k⁻¹)) (hσ.apply_smul γ z z' hz)

/-- Two flat frames differ by a meromorphic function with values in the group. -/
theorem IsFlatFrame.exists_act_eq (hσ : IsFlatFrame j ι ρ v Q σ) (hσ' : IsFlatFrame j ι ρ' v Q σ') :
    ∃ g : {z // z ∉ D} → WithConv (A →ₐ[ℂ] ℂ), (∀ z, translatePoint (σ z) (g z) = σ' z) ∧
      (∀ a, ∃ n, HasPoles n fun z => (g z).ofConv a) ∧
      ∀ γ (z z' : {z // z ∉ D}), j γ • z.1 = z' → ι (ρ γ) * g z = g z' * ι (ρ' γ) := by
  have h1 : ∀ z b, σ z (algebraMap E Q b) = σ' z (algebraMap E Q b) := fun z b => by
    rw [hσ.apply_algebraMap, hσ'.apply_algebraMap]
  choose g hg hg' using fun z => Q.isTorsor.existsUnique_act_eq (σ z) (σ' z) (h1 z)
  refine ⟨g, hg, fun a => ?_, fun γ z z' hz => eq_of_translatePoint_eq (p := σ z') ?_⟩
  · obtain ⟨t, ht⟩ := Q.exists_pairing_eq a
    simp only [ht (σ _) (σ' _) (h1 _) (g _) (hg _)]
    refine exists_hasPoles_of_tmul (F := fun z => (AffineTorsor.pairing (σ z) (σ' z) (h1 z) :
      Q.A ⊗[E] Q.A →+ ℂ)) (fun x y => ?_) t
    obtain ⟨n, hn⟩ := hσ.exists_hasPoles x
    obtain ⟨m, hm⟩ := hσ'.exists_hasPoles y
    exact ⟨n + m, by simpa [Pi.mul_def] using hn.mul hm⟩
  · refine (Q.isAlgebraCoaction.act_act (σ z') _ _).symm.trans
      (Eq.trans ?_ (Q.isAlgebraCoaction.act_act (σ z') _ _))
    exact (congrArg (Q.isAlgebraCoaction.act · (g z)) (hσ.apply_smul γ z z' hz)).trans
      ((hg z).trans ((hσ'.apply_smul γ z z' hz).symm.trans
        (congrArg (Q.isAlgebraCoaction.act · (ι (ρ' γ))) (hg z').symm)))

/-- A function with poles over the complement of a chart is holomorphic over the chart. -/
theorem IsChart.differentiableAt (hj : IsProperCocompact j) (h : IsChart j D v) {f : ℍ → ℂ} {n : ℕ}
    (hf : HasPoles n fun z : {z // z ∉ D} => f z) {z : ℍ} (hz : z ∉ D) :
    DifferentiableAt ℂ (f ∘ ofComplex) z := by
  obtain ⟨S, hS, -, hD⟩ := h.exists_finite
  obtain ⟨F, hF, ha, -⟩ := hf
  refine (ha z hz).differentiableAt.congr_of_eventuallyEq ?_
  have h1 : ∀ z : ℍ, z ∉ D → (f ∘ ofComplex) z = F z := fun z hz => by
    rw [Function.comp_apply, ofComplex_apply]
    exact hF ⟨z, hz⟩
  rw [EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
  refine ⟨(eventually_notMem hj hS hD z).mono ?_, h1 z hz⟩
  rintro _ ⟨w, hw, rfl⟩
  exact h1 w hw

/-- Functions on a chart and on the parameters have poles at a parameter. -/
theorem IsChart.exists_hasPoles_lift {R : Type} [CommRing R] [Algebra ℂ R] (hv : IsChart j D v)
    (χ : R →ₐ[ℂ] ℂ) (b : R ⊗[ℂ] E) :
    ∃ n, HasPoles n fun z => Algebra.TensorProduct.lift χ (v z) (fun _ _ => .all _ _) b :=
  exists_hasPoles_of_tmul (F := fun z => (Algebra.TensorProduct.lift χ (v z) fun _ _ => .all _ _ :
    R ⊗[ℂ] E →+ ℂ)) (fun r b => by
      obtain ⟨n, hn⟩ := hv.exists_hasPoles b
      exact ⟨0 + n, by simpa [Pi.mul_def] using (hasPoles_const _).mul hn⟩) b

end Frames

/-! ### Frames over the curve -/

variable {C : TwoChartCurve ℂ} {U : Cover j C} {R R' : Type} [CommRing R] [Algebra ℂ R]
  [CommRing R'] [Algebra ℂ R'] {ψ : R →ₐ[ℂ] R'} {T : TwoChartTorsor A C R}
  {T' : TwoChartTorsor A C R'} {χ : R →ₐ[ℂ] ℂ}

/-- The base of a change of parameters. -/
theorem lift_comp_eq {B : Type} [CommRing B] [Algebra ℂ B] (ψ : R →ₐ[ℂ] R') (χ : R' →ₐ[ℂ] ℂ)
    (v : B →ₐ[ℂ] ℂ) : Algebra.TensorProduct.lift (χ.comp ψ) v (fun _ _ => .all _ _) =
      (Algebra.TensorProduct.lift χ v fun _ _ => .all _ _).comp
        (Algebra.TensorProduct.map ψ (AlgHom.id ℂ B)) :=
  Algebra.TensorProduct.ext' fun a b => by simp

/-- Frames and maps of families. -/
theorem Cover.IsFrame.comp {χ : R' →ₐ[ℂ] ℂ} {σ₀ : {z // z ∉ U.D₀} → T'.P₀ →ₐ[ℂ] ℂ}
    {σ₁ : {z // z ∉ U.D₁} → T'.P₁ →ₐ[ℂ] ℂ} (h : U.IsFrame ι ρ T' χ σ₀ σ₁)
    (f : TwoChartTorsor.Hom ψ T T') : U.IsFrame ι ρ T (χ.comp ψ) (fun z => (σ₀ z).comp f.map₀)
      fun z => (σ₁ z).comp f.map₁ := by
  obtain ⟨h₀, h₁, σ, h, hσ₀, hσ₁⟩ := h
  simp only [Cover.isFrame_iff, lift_comp_eq]
  refine ⟨h₀.comp f.hom₀, h₁.comp f.hom₁, _, h.comp f.homOverlap, fun z x => ?_, fun z x => ?_⟩
  · exact (congrArg (σ z) (DFunLike.congr_fun f.comm₀ x)).trans (hσ₀ z _)
  · exact (congrArg (σ z) (DFunLike.congr_fun f.comm₁ x)).trans (hσ₁ z _)

/-- Flat members and maps of families. -/
theorem Cover.isFlatAt_comp_iff (f : TwoChartTorsor.Hom ψ T T') (χ : R' →ₐ[ℂ] ℂ) :
    U.IsFlatAt ι ρ T (χ.comp ψ) ↔ U.IsFlatAt ι ρ T' χ := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [Cover.IsFlatAt, lift_comp_eq]
    rintro ⟨σ₀, σ₁, σ, h₀, h₁, h, hσ₀, hσ₁⟩
    obtain ⟨σ₀', h₀', e₀⟩ := h₀.exists_comp_eq f.hom₀ (U.isChart₀.exists_hasPoles_lift χ)
      fun γ z z' hz => by rw [U.isChart₀.apply_smul γ z z' hz]
    obtain ⟨σ₁', h₁', e₁⟩ := h₁.exists_comp_eq f.hom₁ (U.isChart₁.exists_hasPoles_lift χ)
      fun γ z z' hz => by rw [U.isChart₁.apply_smul γ z z' hz]
    obtain ⟨σ', h', e⟩ := h.exists_comp_eq f.homOverlap (U.isChart.exists_hasPoles_lift χ)
      fun γ z z' hz => by rw [U.isChart.apply_smul γ z z' hz]
    refine ⟨σ₀', σ₁', σ', h₀', h₁', h', fun z => DFunLike.congr_fun
      (f := (σ' z).comp T'.ι₀.toAlgHom) (f.hom₀.algHom_ext (fun a => ?_) fun b => ?_),
      fun z => DFunLike.congr_fun
      (f := (σ' z).comp T'.ι₁.toAlgHom) (f.hom₁.algHom_ext (fun a => ?_) fun b => ?_)⟩
    · exact (congrArg (σ' z) (DFunLike.congr_fun f.comm₀ a)).symm.trans
        ((DFunLike.congr_fun (e z) _).trans ((hσ₀ z a).trans (DFunLike.congr_fun (e₀ _) a).symm))
    · rw [h₀'.apply_algebraMap]
      refine (congrArg (σ' z) (T'.ι₀.map_algebraMap b)).trans ((h'.apply_algebraMap z _).trans ?_)
      induction b using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r b => simp [U.apply_i₀]
    · exact (congrArg (σ' z) (DFunLike.congr_fun f.comm₁ a)).symm.trans
        ((DFunLike.congr_fun (e z) _).trans ((hσ₁ z a).trans (DFunLike.congr_fun (e₁ _) a).symm))
    · rw [h₁'.apply_algebraMap]
      refine (congrArg (σ' z) (T'.ι₁.map_algebraMap b)).trans ((h'.apply_algebraMap z _).trans ?_)
      induction b using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r b => simp [U.apply_i₁]
  · obtain ⟨σ₀, σ₁, h⟩ := Cover.isFlatAt_iff_exists_isFrame.1 h
    exact Cover.isFlatAt_iff_exists_isFrame.2 ⟨_, _, h.comp f⟩

/-- The translates of the frames of a flat bundle are frames for the conjugate representation. -/
theorem Cover.IsFrame.conj {σ₀ : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ} {σ₁ : {z // z ∉ U.D₁} → T.P₁ →ₐ[ℂ] ℂ}
    (h : U.IsFrame ι ρ T χ σ₀ σ₁) (k : K) :
    U.IsFrame ι ((MulAut.conj k).toMonoidHom.comp ρ) T χ (fun z => translatePoint (σ₀ z) (ι k⁻¹))
      fun z => translatePoint (σ₁ z) (ι k⁻¹) := by
  obtain ⟨h₀, h₁, σ, h, hσ₀, hσ₁⟩ := h
  refine ⟨h₀.conj k, h₁.conj k, _, h.conj k, fun z x => ?_, fun z x => ?_⟩
  · rw [← show (σ z).comp T.ι₀.toAlgHom = σ₀ _ from AlgHom.ext (hσ₀ z)]
    exact (DFunLike.congr_fun (translatePoint_comp T.ι₀ (σ z) (ι k⁻¹)) x).symm
  · rw [← show (σ z).comp T.ι₁.toAlgHom = σ₁ _ from AlgHom.ext (hσ₁ z)]
    exact (DFunLike.congr_fun (translatePoint_comp T.ι₁ (σ z) (ι k⁻¹)) x).symm

/-- A representation may be replaced by a conjugate one. -/
theorem Cover.IsFlatAt.conj (hT : U.IsFlatAt ι ρ T χ) (k : K) :
    U.IsFlatAt ι ((MulAut.conj k).toMonoidHom.comp ρ) T χ := by
  obtain ⟨σ₀, σ₁, h⟩ := Cover.isFlatAt_iff_exists_isFrame.1 hT
  exact Cover.isFlatAt_iff_exists_isFrame.2 ⟨_, _, h.conj k⟩

variable {σ₀ σ₀' : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ} {σ₁ σ₁' : {z // z ∉ U.D₁} → T.P₁ →ₐ[ℂ] ℂ}

/-- The frames of a flat bundle for two representations differ by a holomorphic function with values
in the group. -/
theorem Cover.IsFrame.exists_act_eq (hj : IsProperCocompact j) (h : U.IsFrame ι ρ T χ σ₀ σ₁)
    (h' : U.IsFrame ι ρ' T χ σ₀' σ₁') : ∃ g : ℍ → WithConv (A →ₐ[ℂ] ℂ),
      (∀ z, translatePoint (σ₀ z) (g z) = σ₀' z) ∧ (∀ z, translatePoint (σ₁ z) (g z) = σ₁' z) ∧
      (∀ a, DifferentiableOn ℂ ((fun z => (g z).ofConv a) ∘ ofComplex) upperHalfPlaneSet) ∧
      ∀ γ z, ι (ρ γ) * g z = g (j γ • z) * ι (ρ' γ) := by
  classical
  obtain ⟨g₀, h₀, hm₀, hc₀⟩ := h.isFlatFrame₀.exists_act_eq h'.isFlatFrame₀
  obtain ⟨g₁, h₁, hm₁, hc₁⟩ := h.isFlatFrame₁.exists_act_eq h'.isFlatFrame₁
  obtain ⟨σ, hσ, hσ₀, hσ₁⟩ := h.exists_overlap
  obtain ⟨σ', hσ', hσ₀', hσ₁'⟩ := h'.exists_overlap
  obtain ⟨g', hg', -, -⟩ := hσ.exists_act_eq hσ'
  have h2 : ∀ z (hz₀ : z ∉ U.D₀) (hz₁ : z ∉ U.D₁), g₀ ⟨z, hz₀⟩ = g₁ ⟨z, hz₁⟩ := fun z hz₀ hz₁ => by
    let w : {z // z ∉ U.D₀ ∪ U.D₁} := ⟨z, fun hz => hz.elim hz₀ hz₁⟩
    have e₀ := translatePoint_comp T.ι₀ (σ w) (g' w)
    have e₁ := translatePoint_comp T.ι₁ (σ w) (g' w)
    rw [show (σ w).comp T.ι₀.toAlgHom = σ₀ ⟨z, hz₀⟩ from AlgHom.ext (hσ₀ w), hg',
      show (σ' w).comp T.ι₀.toAlgHom = σ₀' ⟨z, hz₀⟩ from AlgHom.ext (hσ₀' w), ← h₀] at e₀
    rw [show (σ w).comp T.ι₁.toAlgHom = σ₁ ⟨z, hz₁⟩ from AlgHom.ext (hσ₁ w), hg',
      show (σ' w).comp T.ι₁.toAlgHom = σ₁' ⟨z, hz₁⟩ from AlgHom.ext (hσ₁' w), ← h₁] at e₁
    exact (eq_of_translatePoint_eq e₀).symm.trans (eq_of_translatePoint_eq e₁)
  have h3 : ∀ z, z ∈ U.D₀ → z ∉ U.D₁ := fun z hz => U.disjoint.notMem_of_mem_left hz
  let g : ℍ → WithConv (A →ₐ[ℂ] ℂ) := fun z =>
    if hz : z ∈ U.D₀ then g₁ ⟨z, h3 z hz⟩ else g₀ ⟨z, hz⟩
  have hg₀ : ∀ z : {z // z ∉ U.D₀}, g z = g₀ z := fun z => dif_neg z.2
  have hg₁ : ∀ z : {z // z ∉ U.D₁}, g z = g₁ z := fun z => by
    by_cases hz : z.1 ∈ U.D₀
    · exact dif_pos hz
    · rw [← h2 z hz z.2]
      exact dif_neg hz
  refine ⟨g, fun z => (hg₀ z).symm ▸ h₀ z, fun z => (hg₁ z).symm ▸ h₁ z, fun a => ?_,
    fun γ z => ?_⟩
  · intro z hz
    lift z to ℍ using hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hz : z ∈ U.D₀
    · obtain ⟨n, hn⟩ := hm₁ a
      simp only [← hg₁] at hn
      exact U.isChart₁.differentiableAt hj hn (h3 z hz)
    · obtain ⟨n, hn⟩ := hm₀ a
      simp only [← hg₀] at hn
      exact U.isChart₀.differentiableAt hj hn hz
  · by_cases hz : z ∈ U.D₀
    · have := hc₁ γ ⟨z, h3 z hz⟩ ⟨j γ • z, fun h => h3 z hz ((U.isChart₁.smul_mem_iff γ z).1 h)⟩ rfl
      rw [← hg₁, ← hg₁] at this
      exact this
    · have := hc₀ γ ⟨z, hz⟩ ⟨j γ • z, fun h => hz ((U.isChart₀.smul_mem_iff γ z).1 h)⟩ rfl
      rw [← hg₀, ← hg₀] at this
      exact this

/-! ### The maximum principle -/

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Algebra.FiniteType ℂ A]

/-- **The maximum principle.** A holomorphic function on the half-plane with values in the
complexification of a compact group is constant if it joins two representations of a cocompact
group. -/
theorem eq_of_forall_mul_eq (hj : IsProperCocompact j) (hι : IsComplexification ι)
    {g : ℍ → WithConv (A →ₐ[ℂ] ℂ)}
    (hd : ∀ a, DifferentiableOn ℂ ((fun z => (g z).ofConv a) ∘ ofComplex) upperHalfPlaneSet)
    (hg : ∀ γ z, ι (ρ γ) * g z = g (j γ • z) * ι (ρ' γ)) (z w : ℍ) : g z = g w := by
  obtain ⟨n, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top ℂ A
  let M := pointMatrix hc
  obtain ⟨S, T, hST, hTS, hu⟩ := WittenVolume.exists_conj_mem_unitaryGroup (M.comp ι)
    (continuous_matrix fun i k => hι.continuous_apply (c i k))
  have h3 : S * M (g z) * T = S * M (g w) * T := by
    refine eq_of_forall_mem_unitaryGroup hj (f := fun z => S * M (g z) * T) (fun i k => ?_)
      Subgroup.closure_univ (fun γ _ z => ⟨_, hu (ρ γ), _, hu (ρ' γ)⁻¹, ?_⟩) z w
    · simp only [Function.comp_def, Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul_const
        (DifferentiableOn.fun_sum fun l _ => (hd (c l k)).const_mul _) _
    · have h1 : M (g (j γ • z)) = M (ι (ρ γ)) * M (g z) * M (ι (ρ' γ)⁻¹) := by
        rw [← map_mul, hg, ← map_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      rw [h1]
      simp only [MonoidHom.comp_apply, mul_assoc]
      rw [← mul_assoc T S, hTS, one_mul, ← mul_assoc T S, hTS, one_mul]
  have h4 : M (g z) = M (g w) := by
    have := congrArg (T * · * S) h3
    simp only [mul_assoc, hTS, mul_one] at this
    simpa only [← mul_assoc, hTS, one_mul] using this
  refine WithConv.ext (AlgHom.ext_of_adjoin_eq_top htop ?_)
  rintro _ ⟨p, rfl⟩
  exact congrFun (congrFun h4 p.1) p.2

/-- The frames of a flat bundle for two representations differ by an element of the group. -/
theorem Cover.IsFrame.exists_forall_act_eq (hj : IsProperCocompact j) (hι : IsComplexification ι)
    (h : U.IsFrame ι ρ T χ σ₀ σ₁) (h' : U.IsFrame ι ρ' T χ σ₀' σ₁') : ∃ g : WithConv (A →ₐ[ℂ] ℂ),
      (∀ z, translatePoint (σ₀ z) g = σ₀' z) ∧ (∀ z, translatePoint (σ₁ z) g = σ₁' z) ∧
      ∀ γ, ι (ρ γ) * g = g * ι (ρ' γ) := by
  obtain ⟨g, h₀, h₁, hd, hg⟩ := h.exists_act_eq hj h'
  have hc := eq_of_forall_mul_eq hj hι hd hg
  exact ⟨g I, fun z => by rw [hc I z, h₀], fun z => by rw [hc I z, h₁], fun γ => by
    rw [hg, hc (j γ • I) I]⟩

variable [T2Space K] {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {ρ ρ' : RelatorGroup g →* K}

/-- **Isomorphic flat bundles have conjugate representations.** -/
theorem Cover.IsFlatAt.exists_conj_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hi : Function.Injective ι) {T : TwoChartTorsor A C ℂ}
    (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) (hT' : U.IsFlatAt ι ρ' T (AlgHom.id ℂ ℂ)) :
    ∃ k : K, (MulAut.conj k).toMonoidHom.comp ρ = ρ' := by
  obtain ⟨σ₀, σ₁, hσ⟩ := Cover.isFlatAt_iff_exists_isFrame.1 hT
  obtain ⟨σ₀', σ₁', hσ'⟩ := Cover.isFlatAt_iff_exists_isFrame.1 hT'
  obtain ⟨f, -, -, hf⟩ := hσ.exists_forall_act_eq (isProperCocompact_mirrorHom hg hh) hι hσ'
  obtain ⟨k, hk⟩ := hι.exists_mul_eq_mul hi (g := f⁻¹) fun γ =>
    inv_mul_eq_of_eq_mul (by rw [← mul_assoc, ← hf, mul_inv_cancel_right])
  exact ⟨k, MonoidHom.ext fun γ => mul_inv_eq_of_eq_mul (hk γ)⟩

end UnitaryBundles
