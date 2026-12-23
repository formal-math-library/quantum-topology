/-
Sections of flat bundles as functions on the upper half-plane.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.DualRows
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Pointed

/-!
# Sections of flat bundles

The sections over a chart of a bundle associated with a flat torsor are the vectors of functions on
the half-plane with poles over the complement that change by the representation.  If the first chart
is the complement of one point, the sections on the curve with a pole of bounded order at this point
are therefore the sections with a pole on the half-plane.

## Main definitions

* `UnitaryBundles.multipliers`: the multipliers of the flat bundle of a representation.

## Main results

* `UnitaryBundles.IsFlatFrame.exists_row`: sections over a chart.
* `UnitaryBundles.Cover.IsFlatAt.exists_sections`: sections on the curve.
-/

noncomputable section

open TensorProduct UpperHalfPlane RightComodule FlatConnection LaszloTheta QuantumRep.SUn
open FurtherProofs.LaszloSection LowDimensionalTopology.TwistedHodge
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups

namespace UnitaryBundles

section Chart

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ} {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K}
  {E : Type} [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} {X : AffineTorsor ℂ A E}
  {s : {z // z ∉ D} → X →ₐ[ℂ] ℂ} {n : ℕ} {c : Fin n → Fin n → A} {σ : Equiv.Perm (Fin n)}

/-- The values of a section at the frame change by the representation. -/
theorem IsFlatFrame.apply_row (hX : IsFlatFrame j ι ρ v X s) (x : X.rows c) {γ : Γ}
    {z z' : {z // z ∉ D}} (hz : j γ • z.1 = z') (l : Fin n) :
    s z (x.1 l) = ∑ i, s z' (x.1 i) * (ι (ρ γ)).ofConv (c i l) := by
  rw [← hX.apply_smul γ z z' hz]
  have h : X.isAlgebraCoaction.algHom (x.1 l) = ∑ i, x.1 i ⊗ₜ[ℂ] c i l :=
    (IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2 l
  rw [translatePoint, AlgHom.comp_apply, h, map_sum]
  simp

/-- A section over a chart is determined by its values at the frame over a set of points that
detects the functions on the chart. -/
theorem IsFlatFrame.row_ext (hX : IsFlatFrame j ι ρ v X s) {Z : Set {z // z ∉ D}}
    (hv : ∀ {a b}, (∀ z ∈ Z, v z a = v z b) → a = b) (hc : FDComod.IsComatrix (k := ℂ) c)
    (hσ : HopfAlgebra.IsSelfPairing c σ) {x y : X.rows c}
    (h : ∀ z ∈ Z, ∀ l, s z (x.1 l) = s z (y.1 l)) : x = y := by
  obtain ⟨a, b, w, hw⟩ := X.exists_dual_rows hc hσ
  choose p hp using fun (x : X.rows c) q => X.exists_algebraMap_eq_pairing hσ x (w q)
  have key : ∀ x : X.rows c, x = ∑ q, p x q • b q := fun x => Subtype.ext <| funext fun l => by
    calc x.1 l = ∑ i, x.1 i * if i = l then 1 else 0 := by simp
      _ = ∑ q, (∑ i, x.1 i * (w q).1 (σ i)) * (b q).1 l := by
        simp only [← hw, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by simp [← hp, Algebra.smul_def]
  rw [key x, key y]
  refine Finset.sum_congr rfl fun q _ => congrArg (· • b q) (hv fun z hz => ?_)
  rw [← hX.apply_algebraMap, ← hX.apply_algebraMap, hp, hp, map_sum, map_sum]
  simp [h z hz]

/-- **Sections over a chart.**  The vectors of functions with poles that change by the
representation are the values of sections. -/
theorem IsFlatFrame.exists_row (hX : IsFlatFrame j ι ρ v X s) (hv : IsChart j D v)
    (hc : FDComod.IsComatrix (k := ℂ) c) (hσ : HopfAlgebra.IsSelfPairing c σ)
    {u : {z // z ∉ D} → Fin n → ℂ} (hu : ∀ i, ∃ m, HasPoles m fun z => u z i)
    (hu' : ∀ γ (z z' : {z // z ∉ D}), j γ • z.1 = z' → ∀ l,
      u z l = ∑ i, u z' i * (ι (ρ γ)).ofConv (c i l)) :
    ∃ x : X.rows c, ∀ z l, s z (x.1 l) = u z l := by
  obtain ⟨a, b, w, hw⟩ := X.exists_dual_rows hc hσ
  have hpoles : ∀ q, ∃ m, HasPoles m fun z => ∑ i, u z i * s z ((w q).1 (σ i)) := fun q => by
    have h1 := Finset.sum_induction (s := Finset.univ)
      (fun i (z : {z // z ∉ D}) => u z i * s z ((w q).1 (σ i))) (fun f => ∃ m, HasPoles m f)
      (fun f f' ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨max m m', (hm.mono (le_max_left _ _)).add
        (hm'.mono (le_max_right _ _))⟩) ⟨0, hasPoles_const 0⟩ fun i _ => by
          obtain ⟨⟨m, hm⟩, m', hm'⟩ := hu i, hX.exists_hasPoles ((w q).1 (σ i))
          exact ⟨m + m', hm.mul hm'⟩
    simpa only [Finset.sum_fn] using h1
  have hinv : ∀ q γ (z z' : {z // z ∉ D}), j γ • z.1 = z' →
      ∑ i, u z' i * s z' ((w q).1 (σ i)) = ∑ i, u z i * s z ((w q).1 (σ i)) := by
    intro q γ z z' hz
    have h1 : ∀ i k, ∑ l, (ι (ρ γ)).ofConv (c i l) * (ι (ρ γ)).ofConv (c k (σ l)) =
        if k = σ i then 1 else 0 := fun i k => by
      simpa [apply_ite (ι (ρ γ)).ofConv] using congrArg (ι (ρ γ)).ofConv (hσ i k)
    symm
    calc ∑ l, u z l * s z ((w q).1 (σ l))
        = ∑ l, ∑ i, ∑ k, u z' i * s z' ((w q).1 k) *
            ((ι (ρ γ)).ofConv (c i l) * (ι (ρ γ)).ofConv (c k (σ l))) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hu' γ z z' hz, hX.apply_row (w q) hz, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            mul_mul_mul_comm _ _ _ _
      _ = ∑ i, ∑ k, u z' i * s z' ((w q).1 k) * if k = σ i then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, h1]
      _ = _ := by simp
  choose m hm using hpoles
  choose p hp _ using fun q => hv.existsUnique (m q) _ (hm q) (hinv q)
  refine ⟨∑ q, p q • b q, fun z l => ?_⟩
  have h1 : ∀ i, ∑ q, s z ((w q).1 (σ i)) * s z ((b q).1 l) =
      if i = l then 1 else 0 := fun i => by
    simpa [apply_ite (s z)] using congrArg (s z) (hw i l)
  calc s z ((∑ q, p q • b q : X.rows c).1 l)
      = ∑ q, v z (p q) * s z ((b q).1 l) := by
        simp [Algebra.smul_def, hX.apply_algebraMap]
    _ = ∑ i, u z i * if i = l then 1 else 0 := by
        simp only [hp, Finset.sum_mul, ← h1, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by simp

end Chart

section Matrix

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] {n : ℕ} {c : Fin n → Fin n → A}

/-- The matrices of the points of a group in the representation with matrix coefficients `c`. -/
def pointMatrix (hc : FDComod.IsComatrix (k := ℂ) c) :
    WithConv (A →ₐ[ℂ] ℂ) →* Matrix (Fin n) (Fin n) ℂ where
  toFun g := Matrix.of fun i k => g.ofConv (c i k)
  map_one' := Matrix.ext fun i k => by
    simp [AlgHom.convOne_apply, hc.2, Matrix.one_apply]
  map_mul' g g' := Matrix.ext fun i k => by
    simp [AlgHom.convMul_apply, hc.1, Matrix.mul_apply]

/-- Values at a frame in the dual basis. -/
theorem eq_mulVec_iff (hc : FDComod.IsComatrix (k := ℂ) c) {σ : Equiv.Perm (Fin n)}
    (hσ : HopfAlgebra.IsSelfPairing c σ) (g : WithConv (A →ₐ[ℂ] ℂ)) (u u' : Fin n → ℂ) :
    u' = (pointMatrix hc g).mulVec u ↔ ∀ l, u (σ l) = ∑ i, u' (σ i) * g.ofConv (c i l) := by
  set B := pointMatrix hc g
  have h1 : B * (B.submatrix σ σ).transpose = 1 := Matrix.ext fun i k => by
    have h := congrArg g.ofConv (hσ i (σ k))
    simp only [map_sum, map_mul, σ.injective.eq_iff, apply_ite g.ofConv, map_one, map_zero] at h
    rw [Matrix.one_apply, if_congr (eq_comm (a := i)) rfl rfl]
    exact h
  have h2 := mul_eq_one_comm.1 h1
  have h3 : u' = B.mulVec u ↔ u' ∘ σ = (B.submatrix σ σ).mulVec (u ∘ σ) := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, σ.self_comp_symm, Function.comp_id]
    exact σ.surjective.injective_comp_right.eq_iff.symm
  have h4 : (∀ l, u (σ l) = ∑ i, u' (σ i) * g.ofConv (c i l)) ↔ u ∘ σ = B.vecMul (u' ∘ σ) :=
    funext_iff.symm
  rw [h3, h4, ← Matrix.vecMul_transpose]
  constructor
  · intro h
    rw [h, Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  · intro h
    rw [h, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]

end Matrix

section Curve

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K} {C : TwoChartCurve ℂ}
  {U : Cover j C} {T : TwoChartTorsor A C ℂ} {s₀ : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ}
  {s₁ : {z // z ∉ U.D₁} → T.P₁ →ₐ[ℂ] ℂ} {s : {z // z ∉ U.D₀ ∪ U.D₁} → T.P →ₐ[ℂ] ℂ} {n : ℕ}
  {c : Fin n → Fin n → A} {σ : Equiv.Perm (Fin n)}

/-- The values of the two components of a section on the curve. -/
theorem IsFlatFrame.mem_sections_iff
    (hs : IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z)
      fun _ _ => .all _ _) T.P s)
    (h₀ : ∀ z x, s z (T.ι₀.toAlgHom x) = s₀ ⟨z, fun h => z.2 (.inl h)⟩ x)
    (h₁ : ∀ z x, s z (T.ι₁.toAlgHom x) = s₁ ⟨z, fun h => z.2 (.inr h)⟩ x)
    (hc : FDComod.IsComatrix (k := ℂ) c) (hσ : HopfAlgebra.IsSelfPairing c σ) {m : ℕ}
    {x : T.P₀.rows c × T.P₁.rows c} : x ∈ T.sections c m ↔ ∀ (z : {z // z ∉ U.D₀ ∪ U.D₁}) l,
      s₀ ⟨z, fun h => z.2 (.inl h)⟩ (x.1.1 l) = U.v z (C.i₀ C.t) ^ m *
        s₁ ⟨z, fun h => z.2 (.inr h)⟩ (x.2.1 l) := by
  have h2 : ∀ z l, s z (((C.coord ℂ ^ (m : ℤ)).1 • T.ι₁.mapRows x.2 : T.P.rows c).1 l) =
      U.v z (C.i₀ C.t) ^ m * s₁ ⟨z, fun h => z.2 (.inr h)⟩ (x.2.1 l) := fun z l => by
    have h3 : Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v z) (fun _ _ => .all _ _)
        (C.coord ℂ).1 = U.v z (C.i₀ C.t) :=
      (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (one_mul _)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def,
      map_mul, hs.apply_algebraMap, map_pow, h3, ← h₁]
    rfl
  refine LinearMap.mem_ker.trans (sub_eq_zero.trans ⟨fun h z l => ?_, fun h => ?_⟩)
  · rw [← h2, ← h, ← h₀]
    rfl
  · refine hs.row_ext (Z := Set.univ) (fun h => U.isChart.tensor.eq_of_forall fun z => h z trivial)
      hc hσ fun z _ l => ?_
    rw [h2, ← h, ← h₀]
    rfl

end Curve

section Mirror

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {T : TwoChartTorsor A C ℂ} {ρ : RelatorGroup g →* K}

/-- The multipliers of the flat bundle of a representation with matrix coefficients `c`. -/
def multipliers (ι : K →* WithConv (A →ₐ[ℂ] ℂ)) {n : ℕ} (c : Fin n → Fin n → A)
    (ρ : RelatorGroup g →* K) (x : Fin g × Fin 2) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => (ι (ρ (PresentedGroup.of x))).ofConv (c i k)

variable {s₀ : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ} {s₁ : {z // z ∉ U.D₁} → T.P₁ →ₐ[ℂ] ℂ} {n : ℕ}
  {c : Fin n → Fin n → A} {σ : Equiv.Perm (Fin n)}

/-- The values of sections on the first chart. -/
theorem exists_section_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ℕ} (hU : U.IsPointed d)
    (h₀ : IsFlatFrame (mirrorHom h) ι ρ (fun z => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ)
      (U.v₀ z) fun _ _ => .all _ _) T.P₀ s₀)
    (h₁ : IsFlatFrame (mirrorHom h) ι ρ (fun z => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ)
      (U.v₁ z) fun _ _ => .all _ _) T.P₁ s₁)
    (hc : FDComod.IsComatrix (k := ℂ) c) (hσ : HopfAlgebra.IsSelfPairing c σ) {m : ℕ}
    {f : {z // z ∉ U.D₀} → Fin n → ℂ} :
    (∃ x : T.P₀.rows c × T.P₁.rows c, (∀ (z : {z // z ∉ U.D₀ ∪ U.D₁}) l,
      s₀ ⟨z, fun h => z.2 (.inl h)⟩ (x.1.1 l) = U.v z (C.i₀ C.t) ^ m *
        s₁ ⟨z, fun h => z.2 (.inr h)⟩ (x.2.1 l)) ∧
      ∀ z l, s₀ z (x.1.1 l) = f z (σ l)) ↔
    Function.extend (fun z : {z // z ∉ U.D₀} => (z.1 : ℂ)) f 0 ∈
      polarSections (mirrorMarking h) (multipliers ι c ρ) (m * d) := by
  have hj := isProperCocompact_mirrorHom hg hh
  let R := ((pointMatrix hc).comp ι).comp ρ
  have ht : ∀ z, U.v z (C.i₀ C.t) ^ m ≠ 0 := fun z =>
    pow_ne_zero m (C.overlapUnit.isUnit.map (U.v z)).ne_zero
  refine Iff.trans ?_ (extend_mem_polarSections_iff hg hh hU.mem_iff (R := multipliers ι c ρ)
    fun x => (Group.isUnit (PresentedGroup.of x)).map R).symm
  constructor
  · rintro ⟨x, hx, hf⟩
    refine ⟨fun i => ?_, fun y z z' hz => (eq_mulVec_iff hc hσ _ _ _).2 fun l => ?_⟩
    · obtain ⟨i, rfl⟩ := σ.surjective i
      simp only [← hf]
      refine (hU.hasPoles_iff hj (h₀.exists_hasPoles _) m).2 ?_
      obtain ⟨N, hN⟩ := h₁.exists_hasPoles (x.2.1 i)
      exact ⟨N, _, hN, fun z => hx z i⟩
    · simpa only [← hf] using h₀.apply_row x.1 hz l
  · rintro ⟨h1, h2⟩
    have h3 : ∀ γ (z z' : {z // z ∉ U.D₀}), mirrorHom h γ • z.1 = z' →
        f z' = (R γ).mulVec (f z) := fun γ z z' hz => by
      obtain ⟨B, hB, h3⟩ := exists_mem_mulVec (T := R.toHomUnits.graph) (u := f)
        (PresentedGroup.closure_range_of _) hU.smul_mem_iff (fun x =>
          ⟨R.toHomUnits (PresentedGroup.of x), MonoidHom.mem_graph.2 rfl, h2 x⟩) γ
      rw [h3 z z' hz, ← congrArg Units.val hB]
      rfl
    obtain ⟨x₀, hx₀⟩ := h₀.exists_row U.isChart₀.tensor hc hσ (u := fun z l => f z (σ l))
      (fun i => ⟨_, h1 (σ i)⟩) fun γ z z' hz => (eq_mulVec_iff hc hσ _ _ _).1 (h3 γ z z' hz)
    choose N w hw hwe using fun i => (hU.hasPoles_iff hj ⟨_, h1 i⟩ m).1 (h1 i)
    obtain ⟨S, hS, -, hD⟩ := U.isChart.exists_finite
    have h4 : ∀ γ (z z' : {z // z ∉ U.D₁}), z.1 ∉ U.D₀ ∪ U.D₁ → mirrorHom h γ • z.1 = z' →
        (fun i => w i z') = (R γ).mulVec fun i => w i z := fun γ z z' hn hz => by
      have hn' : z'.1 ∉ U.D₀ ∪ U.D₁ := fun h => hn (by
        obtain ⟨δ, hδ⟩ := (hD _).1 h
        exact (hD _).2 ⟨δ * γ, by rwa [map_mul, mul_smul, hz]⟩)
      have h5 := h3 γ ⟨z, fun h => hn (.inl h)⟩ ⟨z', fun h => hn' (.inl h)⟩ hz
      have h6 : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, f ⟨z, fun h => z.2 (.inl h)⟩ =
          U.v z (C.i₀ C.t) ^ m • fun i => w i ⟨z, fun h => z.2 (.inr h)⟩ := fun z =>
        funext fun i => hwe i z
      rw [h6 ⟨z, hn⟩, h6 ⟨z', hn'⟩, U.isChart.apply_smul γ ⟨z, hn⟩ ⟨z', hn'⟩ hz,
        Matrix.mulVec_smul] at h5
      exact smul_right_injective _ (ht ⟨z, hn⟩) h5
    obtain ⟨x₁, hx₁⟩ := h₁.exists_row U.isChart₁.tensor hc hσ (u := fun z l => w (σ l) z)
      (fun i => ⟨_, hw (σ i)⟩) fun γ z z' hz => (eq_mulVec_iff hc hσ _ (fun i => w i z)
        fun i => w i z').1 (mulVec_of_forall_notMem hj hS hD Set.subset_union_right
          (u := fun z i => w i z) (fun i => (hw i).mono (Finset.le_sup (Finset.mem_univ i)))
          (h4 γ) hz)
    exact ⟨(x₀, x₁), fun z l => by rw [hx₀, hx₁, hwe], hx₀⟩

/-- A section with a pole is zero on the orbit of the marked point. -/
theorem extend_eq_of_mem_polarSections (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {D : Set ℍ}
    (hD : ∀ z, z ∈ D ↔ ∃ γ, mirrorHom h γ • I = z) {R : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    {N : ℕ} {f : ℂ → Fin n → ℂ} (hf : f ∈ polarSections (mirrorMarking h) R N) :
    Function.extend (fun z : {z // z ∉ D} => (z.1 : ℂ)) (fun z => f z.1) 0 = f := funext fun w => by
  by_cases hw : ∃ z : {z // z ∉ D}, (z.1 : ℂ) = w
  · obtain ⟨z, rfl⟩ := hw
    exact Function.Injective.extend_apply (fun z z' h => Subtype.ext (UpperHalfPlane.ext h)) _ _ z
  · rw [Function.extend_apply' _ _ _ hw]
    refine (hf.2.2.1 w ?_).symm
    by_contra! hn
    lift w to ℍ using hn.1
    exact hw ⟨⟨w, fun h => hn.2 ((mem_markedOrbit_iff hg hh hD w).2 h)⟩, rfl⟩

/-- **Sections of a flat bundle** on the curve are sections on the half-plane. -/
theorem Cover.IsFlatAt.exists_sections (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ℕ}
    (hU : U.IsPointed d) (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) {n : ℕ} {c : Fin n → Fin n → A}
    (hc : FDComod.IsComatrix (k := ℂ) c) {σ : Equiv.Perm (Fin n)}
    (hσ : HopfAlgebra.IsSelfPairing c σ) (m : ℕ) :
    ∃ (s : {z // z ∉ U.D₀} → T.P₀ →ₐ[ℂ] ℂ)
      (e : T.sections c m ≃ₗ[ℂ] polarSections (mirrorMarking h) (multipliers ι c ρ) (m * d)),
      (∀ z a, s z (algebraMap _ T.P₀ ((1 : ℂ) ⊗ₜ[ℂ] a)) = U.v₀ z a) ∧
        ∀ x z i, (e x).1 z.1 (σ i) = s z ((x.1.1 : Fin n → T.P₀) i) := by
  obtain ⟨s₀, s₁, s, h₀, h₁, hs, hs₀, hs₁⟩ := hT
  have hmem : ∀ {x}, x ∈ T.sections c m ↔ _ := hs.mem_sections_iff hs₀ hs₁ hc hσ
  let L : T.sections c m →ₗ[ℂ] {z // z ∉ U.D₀} → Fin n → ℂ :=
    { toFun := fun x z i => s₀ z (x.1.1.1 (σ.symm i))
      map_add' := fun x y => funext fun z => funext fun i => map_add (s₀ z) _ _
      map_smul' := fun a x => funext fun z => funext fun i => map_smul (s₀ z) _ _ }
  let M : polarSections (mirrorMarking h) (multipliers ι c ρ) (m * d) →ₗ[ℂ]
      {z // z ∉ U.D₀} → Fin n → ℂ :=
    { toFun := fun f z => f.1 z.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hLσ : ∀ x z i, L x z (σ i) = s₀ z (x.1.1.1 i) := fun x z i => by simp [L]
  have hL : Function.Injective L := fun x y hxy => by
    have h1 : x.1.1 = y.1.1 := h₀.row_ext (Z := Set.univ) (fun h => U.isChart₀.tensor.eq_of_forall
      fun z => h z trivial) hc hσ fun z _ l => by rw [← hLσ, hxy, hLσ]
    refine Subtype.ext (Prod.ext h1 (h₁.row_ext (Z := {z | z.1 ∉ U.D₀}) (fun {a b} h => ?_) hc hσ
      fun z hz l => ?_))
    · refine (Algebra.TensorProduct.lid ℂ C.A₁).injective (C.injective₁ (U.isChart.eq_of_forall
        fun z => ?_))
      have h2 : ∀ a, Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (U.v₁ ⟨z, fun h => z.2 (.inr h)⟩)
          (fun _ _ => .all _ _) a = U.v z (C.i₁ (Algebra.TensorProduct.lid ℂ C.A₁ a)) := fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a b => simp [U.apply_i₁]
      rw [← h2, ← h2]
      exact h _ fun h => z.2 (.inl h)
    · let z' : {z // z ∉ U.D₀ ∪ U.D₁} := ⟨z, fun h => h.elim hz z.2⟩
      exact mul_left_cancel₀ (pow_ne_zero m (C.overlapUnit.isUnit.map (U.v z')).ne_zero)
        ((hmem.1 x.2 z' l).symm.trans ((congrArg (fun x : T.P₀.rows c => s₀ _ (x.1 l)) h1).trans
          (hmem.1 y.2 z' l)))
  have hext := fun (f : polarSections (mirrorMarking h) (multipliers ι c ρ) (m * d)) =>
    extend_eq_of_mem_polarSections hg hh hU.mem_iff f.2
  have hM : Function.Injective M := fun f f' hf => Subtype.ext <| by
    rw [← hext f, ← hext f']
    exact congrArg (fun u => Function.extend (fun z : {z // z ∉ U.D₀} => (z.1 : ℂ)) u 0) hf
  have hLM : LinearMap.range L = LinearMap.range M := by
    ext f
    have h1 := exists_section_iff hg hh hU h₀ h₁ hc hσ (m := m) (f := f)
    refine Iff.trans ⟨fun ⟨x, hx⟩ => ⟨x.1, hmem.1 x.2, fun z l => by rw [← hLσ, hx]⟩,
      fun ⟨x, hx, hf⟩ => ⟨⟨x, hmem.2 hx⟩, funext fun z => funext fun i => ?_⟩⟩
      (h1.trans ⟨fun hf => ⟨⟨_, hf⟩, funext fun z => ?_⟩, ?_⟩)
    · exact Function.Injective.extend_apply (fun z z' h => Subtype.ext (UpperHalfPlane.ext h)) _ _ z
    · rintro ⟨F, rfl⟩
      exact (hext F).symm ▸ F.2
    · obtain ⟨i, rfl⟩ := σ.surjective i
      exact (hLσ _ z i).trans (hf z i)
  refine ⟨s₀, LinearEquiv.ofInjective L hL ≪≫ₗ LinearEquiv.ofEq _ _ hLM ≪≫ₗ
    (LinearEquiv.ofInjective M hM).symm, fun z a => ?_, fun x z i => ?_⟩
  · rw [h₀.apply_algebraMap]
    simp
  · exact (congrFun (congrFun (LinearEquiv.ofInjective_symm_apply M (h := hM) _) z) _).trans
      (hLσ x z i)

end Mirror

end UnitaryBundles
