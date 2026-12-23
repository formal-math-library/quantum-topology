/-
Holomorphic charts of a nonsingular set of pairs of subspaces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.DualRows
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Holomorphic charts of a smooth projective variety

A nonsingular set `S` of pairs of subspaces of `ℂ^n` has around each point a chart in some `ℂ^d`
in which coframes of the points are holomorphic, and which is itself a holomorphic function of the
coframes.

## Main definitions

* `FurtherNotions.WeightFiltration.IsRows W A`: the two blocks of rows of `A` are coframes of `W`.
* `FurtherNotions.WeightFiltration.IsHolomorphicChart e`: the chart `e` is holomorphic.

## Main results

* `FurtherNotions.WeightFiltration.exists_isHolomorphicChart`.
-/

open Module Module.Grassmannian Set Topology Filter

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- **The holomorphic implicit function theorem**: near a point at which its derivative is onto, a
holomorphic map is a part of the coordinates. -/
theorem exists_submersion_chart {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) (hf : ContDiffOn ℂ 1 f U)
    (hs : Function.Surjective (fderiv ℂ f x)) :
    ∃ (d : ℕ) (P : E →L[ℂ] (Fin d → ℂ)) (T : OpenPartialHomeomorph E (F × (Fin d → ℂ))),
      x ∈ T.source ∧ T.source ⊆ U ∧ (∀ y, T y = (f y, P y)) ∧
        DifferentiableOn ℂ T.symm T.target := by
  have := FiniteDimensional.complete ℂ E
  have hfx : ContDiffAt ℂ 1 f x := hf.contDiffAt (hU.mem_nhds hx)
  obtain ⟨K, P₀, e₀, he₀⟩ := exists_equiv_prod_ker (fderiv ℂ f x) hs
  let k : K ≃L[ℂ] (Fin (finrank ℂ K) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let P : E →L[ℂ] (Fin (finrank ℂ K) → ℂ) := (k : K →L[ℂ] _).comp P₀
  let e : E ≃L[ℂ] F × (Fin (finrank ℂ K) → ℂ) :=
    e₀.trans ((ContinuousLinearEquiv.refl ℂ F).prodCongr k)
  have he : (e : E →L[ℂ] _) = (fderiv ℂ f x).prod P := by
    ext1 y
    have : e₀ y = (fderiv ℂ f x y, P₀ y) := DFunLike.congr_fun he₀ y
    show (ContinuousLinearEquiv.refl ℂ F).prodCongr k (e₀ y) = _
    rw [this]
    rfl
  let Φ : E → F × (Fin (finrank ℂ K) → ℂ) := fun y => (f y, P y)
  have hΦ : ContDiffAt ℂ 1 Φ x := hfx.prodMk P.contDiff.contDiffAt
  have hΦ' : HasFDerivAt Φ (e : E →L[ℂ] F × (Fin (finrank ℂ K) → ℂ)) x := by
    rw [he]
    exact ((hfx.differentiableAt one_ne_zero).hasFDerivAt).prodMk P.hasFDerivAt
  let T := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hxT : x ∈ T.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hsymm : ∀ᶠ y in 𝓝 (Φ x), ContDiffAt ℂ 1 T.symm y :=
    (hΦ.to_localInverse hΦ' one_ne_zero).eventually (by simp)
  obtain ⟨Y, hY, hYo, hxY⟩ := eventually_nhds_iff.1 hsymm
  have hOo : IsOpen (T.source ∩ T ⁻¹' Y ∩ U) := (T.isOpen_inter_preimage hYo).inter hU
  refine ⟨finrank ℂ K, P, T.restrOpen _ hOo, ⟨hxT, ⟨hxT, hxY⟩, hx⟩, fun y hy => hy.2.2,
    fun y => rfl, fun y hy => ?_⟩
  have hy' : T.symm y ∈ T.source ∩ T ⁻¹' Y ∩ U := hy.2
  have hyY : y ∈ Y := by
    have := hy'.1.2
    rwa [mem_preimage, T.right_inv hy.1] at this
  exact ((hY y hyY).differentiableAt one_ne_zero).differentiableWithinAt

variable {n a b : ℕ}

/-- The two blocks of rows of `A` are coframes of the two members of `W`. -/
def IsRows (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)
    (A : Fin a ⊕ Fin b → Fin n → ℂ) : Prop :=
  W.1.IsCoframe (rowForm (A ∘ Sum.inl)) ∧ W.2.IsCoframe (rowForm (A ∘ Sum.inr))

/-- The two blocks of rows dual to the two blocks of `w`. -/
noncomputable def pairDualRows (w A : Fin a ⊕ Fin b → Fin n → ℂ) : Fin a ⊕ Fin b → Fin n → ℂ :=
  Sum.elim (dualRows (w ∘ Sum.inl) (A ∘ Sum.inl)) (dualRows (w ∘ Sum.inr) (A ∘ Sum.inr))

/-- The Plücker coordinates of `A` at the two blocks of `w` do not vanish. -/
def IsTransverse (w A : Fin a ⊕ Fin b → Fin n → ℂ) : Prop :=
  pluckerCoord (rowForm (A ∘ Sum.inl)) (w ∘ Sum.inl) ≠ 0 ∧
    pluckerCoord (rowForm (A ∘ Sum.inr)) (w ∘ Sum.inr) ≠ 0

/-- The values of the linear forms of the rows of `X` at the vectors `w`, block by block. -/
noncomputable def rowValues (w : Fin a ⊕ Fin b → Fin n → ℂ) :
    (Fin a ⊕ Fin b → Fin n → ℂ) →L[ℂ] (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (fun i k => rowForm X (Sum.inl i) (w (Sum.inl k)),
        fun i k => rowForm X (Sum.inr i) (w (Sum.inr k)))
      map_add' := fun X Y => by
        ext <;> simp [rowForm_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        ext <;> simp [rowForm_apply, Finset.mul_sum, mul_assoc] }

variable {W W' : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
  {w A A' : Fin a ⊕ Fin b → Fin n → ℂ}

/-- A pair of subspaces is determined by its rows. -/
theorem IsRows.eq (h : IsRows W A) (h' : IsRows W' A) : W = W' :=
  Prod.ext (Grassmannian.ext (h.1.symm.trans h'.1)) (Grassmannian.ext (h.2.symm.trans h'.2))

/-- Every pair of subspaces has rows. -/
theorem exists_isRows (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :
    ∃ A, IsRows W A := by
  obtain ⟨_, σ₁, -, h₁, -, hσ₁⟩ := exists_section_coframe W.1
  obtain ⟨_, σ₂, -, h₂, -, hσ₂⟩ := exists_section_coframe W.2
  exact ⟨Sum.elim (σ₁ W.1) (σ₂ W.2), (rowForm_eq_rowForms (σ₁ W.1)).symm ▸ hσ₁ _ h₁,
    (rowForm_eq_rowForms (σ₂ W.2)).symm ▸ hσ₂ _ h₂⟩

/-- Nearby points have nearby rows. -/
theorem eventually_exists_isRows
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} (s : S)
    {p : (Fin a ⊕ Fin b → Fin n → ℂ) → Prop} (h : ∀ A, IsRows s.1 A → ∀ᶠ A' in 𝓝 A, p A') :
    ∀ᶠ y : S in 𝓝 s, ∃ A, IsRows y.1 A ∧ p A := by
  obtain ⟨N₁, σ₁, hN₁, hs₁, hσ₁, hco₁⟩ := exists_section_coframe s.1.1
  obtain ⟨N₂, σ₂, hN₂, hs₂, hσ₂, hco₂⟩ := exists_section_coframe s.1.2
  have hfst : Continuous fun y : S => y.1.1 := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun y : S => y.1.2 := continuous_snd.comp continuous_subtype_val
  let σ : S → Fin a ⊕ Fin b → Fin n → ℂ := fun y => Sum.elim (σ₁ y.1.1) (σ₂ y.1.2)
  have hσ : Continuous σ := continuous_pi fun i => by
    rcases i with i | i
    · exact (continuous_apply i).comp (hσ₁.comp hfst)
    · exact (continuous_apply i).comp (hσ₂.comp hsnd)
  have hrows : ∀ y : S, y.1.1 ∈ N₁ → y.1.2 ∈ N₂ → IsRows y.1 (σ y) := fun y h₁ h₂ =>
    ⟨(rowForm_eq_rowForms (σ₁ y.1.1)).symm ▸ hco₁ _ h₁,
      (rowForm_eq_rowForms (σ₂ y.1.2)).symm ▸ hco₂ _ h₂⟩
  filter_upwards [(hN₁.preimage hfst).mem_nhds hs₁, (hN₂.preimage hsnd).mem_nhds hs₂,
    hσ.continuousAt.eventually (h _ (hrows s hs₁ hs₂))] with y h₁ h₂ h₃
  exact ⟨σ y, hrows y h₁ h₂, h₃⟩

/-- A point depends continuously on its rows. -/
theorem continuous_of_isRows {X : Type*} [TopologicalSpace X]
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} {π : X → S}
    {A : X → Fin a ⊕ Fin b → Fin n → ℂ} (hA : Continuous A) (h : ∀ x, IsRows (π x).1 (A x)) :
    Continuous π :=
  continuous_induced_rng.2 <|
    (continuous_of_isCoframe (A := fun x => Matrix.of (A x ∘ Sum.inl))
      (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp hA)
      fun x => rowForm_eq_rowForms (A x ∘ Sum.inl) ▸ (h x).1).prodMk
    (continuous_of_isCoframe (A := fun x => Matrix.of (A x ∘ Sum.inr))
      (continuous_pi fun i => (continuous_apply (Sum.inr i)).comp hA)
      fun x => rowForm_eq_rowForms (A x ∘ Sum.inr) ▸ (h x).2)

/-- Whether the Plücker coordinate at given vectors vanishes does not depend on the coframe. -/
theorem pluckerCoord_ne_zero_iff {c : ℕ} {W : Grassmannian ℂ (Fin n → ℂ) c}
    {φ ψ : Fin c → Dual ℂ (Fin n → ℂ)} (h : W.IsCoframe φ) (h' : W.IsCoframe ψ)
    (v : Fin c → Fin n → ℂ) : pluckerCoord φ v ≠ 0 ↔ pluckerCoord ψ v ≠ 0 := by
  obtain ⟨k, hk⟩ := h.pluckerCoord_proportional h'
  have hk0 : k ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := h'.exists_pluckerCoord_ne_zero
    exact hv (by rw [hk, h0, zero_mul])
  rw [hk, mul_ne_zero_iff]
  exact ⟨fun h => ⟨hk0, h⟩, fun h => h.2⟩

/-- Whether the rows of a pair of subspaces are transverse to `w` depends only on the pair. -/
theorem isTransverse_congr (h : IsRows W A) (h' : IsRows W A') :
    IsTransverse w A ↔ IsTransverse w A' :=
  and_congr (pluckerCoord_ne_zero_iff h.1 h'.1 _) (pluckerCoord_ne_zero_iff h.2 h'.2 _)

/-- The rows dual to `w` depend only on the pair of subspaces. -/
theorem pairDualRows_congr (h : IsRows W A) (h' : IsRows W A') :
    pairDualRows w A = pairDualRows w A' := by
  rw [pairDualRows, pairDualRows, dualRows_eq_dualRows _ h.1 h'.1, dualRows_eq_dualRows _ h.2 h'.2]

/-- The rows dual to `w` are rows of the same pair of subspaces. -/
theorem IsRows.pairDualRows (h : IsRows W A) (hw : IsTransverse w A) :
    IsRows W (pairDualRows w A) :=
  ⟨by simpa [WeightFiltration.pairDualRows] using isCoframe_dualRows h.1 hw.1,
    by simpa [WeightFiltration.pairDualRows] using isCoframe_dualRows h.2 hw.2⟩

/-- The values of rows dual to the vectors. -/
def dualValues (a b : ℕ) : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ) :=
  (fun i k => if i = k then 1 else 0, fun i k => if i = k then 1 else 0)

/-- Rows that are dual to `w` already are the rows dual to `w`. -/
theorem pairDualRows_eq_self (h : rowValues w A = dualValues a b) : pairDualRows w A = A := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  rw [pairDualRows,
    dualRows_eq_self (w := w ∘ Sum.inl) (A := A ∘ Sum.inl) fun i k => congrFun (congrFun h₁ i) k,
    dualRows_eq_self (w := w ∘ Sum.inr) (A := A ∘ Sum.inr) fun i k => congrFun (congrFun h₂ i) k]
  exact Sum.elim_comp_inl_inr A

/-- The rows dual to `w` take the values of dual rows at `w`. -/
theorem rowValues_pairDualRows (hw : IsTransverse w A) :
    rowValues w (pairDualRows w A) = dualValues a b :=
  Prod.ext (funext₂ fun i k => rowForm_dualRows hw.1 i k)
    (funext₂ fun i k => rowForm_dualRows hw.2 i k)

/-- Rows that are dual to `w` are transverse to `w`. -/
theorem isTransverse_of_rowValues (h : rowValues w A = dualValues a b) : IsTransverse w A := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  constructor
  · rw [pluckerCoord, show (Matrix.of fun i k => rowForm (A ∘ Sum.inl) i ((w ∘ Sum.inl) k)) = 1
      from Matrix.ext fun i k => (congrFun (congrFun h₁ i) k).trans (Matrix.one_apply).symm,
      Matrix.det_one]
    exact one_ne_zero
  · rw [pluckerCoord, show (Matrix.of fun i k => rowForm (A ∘ Sum.inr) i ((w ∘ Sum.inr) k)) = 1
      from Matrix.ext fun i k => (congrFun (congrFun h₂ i) k).trans (Matrix.one_apply).symm,
      Matrix.det_one]
    exact one_ne_zero

/-- The first block of rows depends holomorphically on the rows. -/
theorem differentiable_comp_inl : Differentiable ℂ fun A : Fin a ⊕ Fin b → Fin n → ℂ =>
    A ∘ Sum.inl :=
  differentiable_pi.2 fun i => differentiable_apply (Sum.inl i)

/-- The second block of rows depends holomorphically on the rows. -/
theorem differentiable_comp_inr : Differentiable ℂ fun A : Fin a ⊕ Fin b → Fin n → ℂ =>
    A ∘ Sum.inr :=
  differentiable_pi.2 fun i => differentiable_apply (Sum.inr i)

/-- The rows dual to `w` depend holomorphically on the rows that are transverse to `w`. -/
theorem differentiableAt_pairDualRows (hw : IsTransverse w A) :
    DifferentiableAt ℂ (pairDualRows w) A := by
  refine differentiableAt_pi.2 fun i => ?_
  rcases i with i | i
  · exact differentiableAt_pi.1 (DifferentiableAt.comp (g := dualRows (w ∘ Sum.inl))
      (f := fun A' : Fin a ⊕ Fin b → Fin n → ℂ => A' ∘ Sum.inl) A
      (differentiableAt_dualRows hw.1) (differentiable_comp_inl A)) i
  · exact differentiableAt_pi.1 (DifferentiableAt.comp (g := dualRows (w ∘ Sum.inr))
      (f := fun A' : Fin a ⊕ Fin b → Fin n → ℂ => A' ∘ Sum.inr) A
      (differentiableAt_dualRows hw.2) (differentiable_comp_inr A)) i

/-- Rows near transverse rows are transverse. -/
theorem eventually_isTransverse (hw : IsTransverse w A) : ∀ᶠ A' in 𝓝 A, IsTransverse w A' :=
  (((differentiable_pluckerCoord_rowForm (w ∘ Sum.inl)).comp
    differentiable_comp_inl).continuous.continuousAt.eventually_ne hw.1).and
  (((differentiable_pluckerCoord_rowForm (w ∘ Sum.inr)).comp
    differentiable_comp_inr).continuous.continuousAt.eventually_ne hw.2)

/-- Moving the rows by linear combinations of themselves does not change the point. -/
theorem eventually_isRows_add_smul (hA : IsRows W A) (hw : IsTransverse w A)
    (M : (Fin a → Fin a → ℂ) × (Fin b → Fin b → ℂ)) :
    ∀ᶠ t : ℂ in 𝓝 0, IsRows W (A + t • Sum.elim (fun i j => ∑ k, M.1 i k * A (Sum.inl k) j)
      fun i j => ∑ k, M.2 i k * A (Sum.inr k) j) := by
  set B : Fin a ⊕ Fin b → Fin n → ℂ := Sum.elim (fun i j => ∑ k, M.1 i k * A (Sum.inl k) j)
    fun i j => ∑ k, M.2 i k * A (Sum.inr k) j with hB
  have hc : Tendsto (fun t : ℂ => A + t • B) (𝓝 0) (𝓝 A) := by
    have : Continuous fun t : ℂ => A + t • B := by fun_prop
    simpa using this.tendsto 0
  have h₁ : ∀ i, ∀ x ∈ W.1.toSubmodule, rowForm (B ∘ Sum.inl) i x = 0 := fun i x hx => by
    have : rowForm (B ∘ Sum.inl) i x = ∑ k, M.1 i k * rowForm (A ∘ Sum.inl) k x := by
      simp only [rowForm_apply, hB, Function.comp_apply, Sum.elim_inl, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [this]
    exact Finset.sum_eq_zero fun k _ => by rw [hA.1.mem_iff.1 hx k, mul_zero]
  have h₂ : ∀ i, ∀ x ∈ W.2.toSubmodule, rowForm (B ∘ Sum.inr) i x = 0 := fun i x hx => by
    have : rowForm (B ∘ Sum.inr) i x = ∑ k, M.2 i k * rowForm (A ∘ Sum.inr) k x := by
      simp only [rowForm_apply, hB, Function.comp_apply, Sum.elim_inr, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [this]
    exact Finset.sum_eq_zero fun k _ => by rw [hA.2.mem_iff.1 hx k, mul_zero]
  have hadd : ∀ {ι : Type} (X Y : ι → Fin n → ℂ) (t : ℂ) (i : ι) (x : Fin n → ℂ),
      rowForm (X + t • Y) i x = rowForm X i x + t * rowForm Y i x := fun X Y t i x => by
    simp only [rowForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  filter_upwards [hc.eventually (eventually_isTransverse hw)] with t ht
  refine ⟨isCoframe_of_pluckerCoord_ne_zero (fun i x hx => ?_) ht.1,
    isCoframe_of_pluckerCoord_ne_zero (fun i x hx => ?_) ht.2⟩
  · exact (hadd (A ∘ Sum.inl) (B ∘ Sum.inl) t i x).trans (by
      rw [hA.1.mem_iff.1 hx i, h₁ i x hx, mul_zero, add_zero])
  · exact (hadd (A ∘ Sum.inr) (B ∘ Sum.inr) t i x).trans (by
      rw [hA.2.mem_iff.1 hx i, h₂ i x hx, mul_zero, add_zero])

/-- The equations of the coframes of a nonsingular variety have independent differentials on the
rows dual to given vectors. -/
theorem exists_rowValues_eq_zero
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} (hWS : W ∈ S)
    (hA : IsRows W A) (hw : rowValues w A = dualValues a b)
    {U : Set (Fin a ⊕ Fin b → Fin n → ℂ)} {r : ℕ} {g : (Fin a ⊕ Fin b → Fin n → ℂ) → Fin r → ℂ}
    (hU : IsOpen U) (hAU : A ∈ U) (hg : ContDiffOn ℂ 1 g U)
    (hs : Function.Surjective (fderiv ℂ g A)) (hSU : coframeSpace S ∩ U = {B ∈ U | g B = 0})
    (y : Fin r → ℂ) : ∃ X, rowValues w X = 0 ∧ fderiv ℂ g A X = y := by
  obtain ⟨X, hX⟩ := hs y
  set M := rowValues w X with hM
  set B : Fin a ⊕ Fin b → Fin n → ℂ := Sum.elim (fun i j => ∑ k, M.1 i k * A (Sum.inl k) j)
    fun i j => ∑ k, M.2 i k * A (Sum.inr k) j with hB
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hw
  have hBM : rowValues w B = M := by
    refine Prod.ext (funext₂ fun i k => ?_) (funext₂ fun i k => ?_)
    · have : rowForm B (Sum.inl i) (w (Sum.inl k)) =
          ∑ l, M.1 i l * rowForm A (Sum.inl l) (w (Sum.inl k)) := by
        simp only [rowForm_apply, hB, Sum.elim_inl, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      refine this.trans ((Finset.sum_congr rfl fun l _ => congrArg (M.1 i l * ·)
        (congrFun (congrFun h₁ l) k)).trans ?_)
      simp [dualValues]
    · have : rowForm B (Sum.inr i) (w (Sum.inr k)) =
          ∑ l, M.2 i l * rowForm A (Sum.inr l) (w (Sum.inr k)) := by
        simp only [rowForm_apply, hB, Sum.elim_inr, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      refine this.trans ((Finset.sum_congr rfl fun l _ => congrArg (M.2 i l * ·)
        (congrFun (congrFun h₂ l) k)).trans ?_)
      simp [dualValues]
  have hgB : fderiv ℂ g A B = 0 := by
    have hl : HasDerivAt (fun t : ℂ => A + t • B) B 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
    have hgA : HasFDerivAt g (fderiv ℂ g A) (A + (0 : ℂ) • B) := by
      simpa using ((hg.contDiffAt (hU.mem_nhds hAU)).differentiableAt one_ne_zero).hasFDerivAt
    have hc : Tendsto (fun t : ℂ => A + t • B) (𝓝 0) (𝓝 A) := by
      simpa using hl.continuousAt.tendsto
    refine (hgA.comp_hasDerivAt (0 : ℂ) hl).unique
      ((hasDerivAt_const (0 : ℂ) (0 : Fin r → ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_isRows_add_smul hA (isTransverse_of_rowValues hw) M,
      hc.eventually (hU.mem_nhds hAU)] with t ht htU
    exact ((Set.ext_iff.1 hSU _).1 ⟨⟨W, hWS, ht⟩, htU⟩).2
  exact ⟨X - B, by rw [map_sub, hBM, hM, sub_self], by rw [map_sub, hX, hgB, sub_zero]⟩

variable {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- The chart `e` of `S` is **holomorphic**: in the chart there are holomorphic coframes of the
points, and the coordinates of a point are a holomorphic function of its coframes. -/
structure IsHolomorphicChart {d : ℕ} (e : OpenPartialHomeomorph S (Fin d → ℂ)) : Prop where
  exists_rows : ∃ σ : (Fin d → ℂ) → Fin a ⊕ Fin b → Fin n → ℂ,
    DifferentiableOn ℂ σ e.target ∧ ∀ z ∈ e.target, IsRows (e.symm z).1 (σ z)
  exists_coord : ∃ Q : (Fin a ⊕ Fin b → Fin n → ℂ) → Fin d → ℂ,
    ∀ s ∈ e.source, ∀ A, IsRows s.1 A → DifferentiableAt ℂ Q A ∧ Q A = e s

/-- A smooth projective variety has a holomorphic chart around each of its points. -/
theorem exists_isHolomorphicChart (hS : IsNonsingularPair S) (s : S) :
    ∃ (d : ℕ) (e : OpenPartialHomeomorph S (Fin d → ℂ)), s ∈ e.source ∧ IsHolomorphicChart e := by
  -- coframes dual to fixed vectors
  obtain ⟨A₁, hA₁⟩ := exists_isRows s.1
  obtain ⟨w₁, hw₁⟩ := hA₁.1.exists_pluckerCoord_ne_zero
  obtain ⟨w₂, hw₂⟩ := hA₁.2.exists_pluckerCoord_ne_zero
  set w : Fin a ⊕ Fin b → Fin n → ℂ := Sum.elim w₁ w₂ with hwdef
  have hw : IsTransverse w A₁ := ⟨hw₁, hw₂⟩
  set A := pairDualRows w A₁ with hAdef
  have hA : IsRows s.1 A := hA₁.pairDualRows hw
  have hAw : rowValues w A = dualValues a b := rowValues_pairDualRows hw
  obtain ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩ := hS A ⟨s.1, s.2, hA⟩
  -- the equations on the rows dual to `w`
  let E := LinearMap.ker (rowValues w).toLinearMap
  obtain ⟨R, hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional E
  let l : E → Fin a ⊕ Fin b → Fin n → ℂ := fun v => A + v
  have hl : ∀ v, HasFDerivAt l E.subtypeL v := fun v => E.subtypeL.hasFDerivAt.const_add A
  have hlc : ContDiff ℂ 1 l := contDiff_const.add E.subtypeL.contDiff
  have hU' : IsOpen (l ⁻¹' U) := hU.preimage hlc.continuous
  have h0 : (0 : E) ∈ l ⁻¹' U := by simpa [l] using hAU
  have hl0 : l 0 = A := by simp [l]
  have hs' : Function.Surjective (fderiv ℂ (g ∘ l) 0) := fun y => by
    obtain ⟨X, hX, hXy⟩ := exists_rowValues_eq_zero s.2 hA hAw hU hAU hg (hsurj A hAU) hSU y
    refine ⟨⟨X, hX⟩, ?_⟩
    have hgA : HasFDerivAt g (fderiv ℂ g A) (l 0) := by
      rw [hl0]
      exact ((hg.contDiffAt (hU.mem_nhds hAU)).differentiableAt one_ne_zero).hasFDerivAt
    rw [(hgA.comp 0 (hl 0)).fderiv]
    exact hXy
  obtain ⟨d, P, T, h0T, hTU, hT, hTd⟩ :=
    exists_submersion_chart hU' h0 (hg.comp hlc.contDiffOn fun _ h => h) hs'
  -- the coordinates of the rows of a point
  choose ρ hρ using fun y : S => exists_isRows y.1
  let ν : S → Fin a ⊕ Fin b → Fin n → ℂ := fun y => pairDualRows w (ρ y)
  have hν : ∀ (y : S) B, IsRows y.1 B → pairDualRows w B = ν y := fun y B hB =>
    pairDualRows_congr hB (hρ y)
  have hνE : ∀ y, IsTransverse w (ρ y) → l (R (ν y - A)) = ν y := fun y hy => by
    have hm : ν y - A ∈ E := by
      show rowValues w (ν y - A) = 0
      rw [map_sub, rowValues_pairDualRows hy, hAw, sub_self]
    show A + (R (ν y - A) : Fin a ⊕ Fin b → Fin n → ℂ) = ν y
    rw [hR ⟨ν y - A, hm⟩, add_sub_cancel]
  have hνS : ∀ y, IsTransverse w (ρ y) → ν y ∈ coframeSpace S := fun y hy =>
    ⟨y.1, y.2, (hρ y).pairDualRows hy⟩
  let N : Set S := {y | IsTransverse w (ρ y) ∧ R (ν y - A) ∈ T.source}
  have hTN : ∀ y ∈ N, T (R (ν y - A)) = (0, P (R (ν y - A))) := fun y hy => by
    rw [hT]
    refine Prod.ext ?_ rfl
    have : l (R (ν y - A)) ∈ U := hTU hy.2
    show g (l (R (ν y - A))) = 0
    rw [hνE y hy.1] at this ⊢
    exact ((Set.ext_iff.1 hSU _).1 ⟨hνS y hy.1, this⟩).2
  -- the point with given coordinates
  let D : Set (Fin d → ℂ) := {z | ((0 : Fin r → ℂ), z) ∈ T.target}
  let σ : (Fin d → ℂ) → Fin a ⊕ Fin b → Fin n → ℂ := fun z => l (T.symm (0, z))
  have hσ : ∀ z ∈ D, σ z ∈ coframeSpace S := fun z hz => by
    refine ((Set.ext_iff.1 hSU _).2 ⟨hTU (T.map_target hz), ?_⟩).1
    have := (hT _).symm.trans (T.right_inv hz)
    exact congrArg Prod.fst this
  have hex : ∀ z, ∃ y : S, z ∈ D → IsRows y.1 (σ z) := fun z => by
    by_cases hz : z ∈ D
    · obtain ⟨V, hV, h⟩ := hσ z hz
      exact ⟨⟨V, hV⟩, fun _ => h⟩
    · exact ⟨s, fun h => absurd h hz⟩
  choose π hπ using hex
  have hσw : ∀ z, rowValues w (σ z) = dualValues a b := fun z => by
    show rowValues w (A + (T.symm (0, z) : Fin a ⊕ Fin b → Fin n → ℂ)) = _
    rw [map_add, hAw, show rowValues w (T.symm (0, z) : Fin a ⊕ Fin b → Fin n → ℂ) = 0 from
      (T.symm (0, z)).2, add_zero]
  have hνπ : ∀ z ∈ D, ν (π z) = σ z := fun z hz => by
    rw [← hν _ _ (hπ z hz), pairDualRows_eq_self (hσw z)]
  have hRπ : ∀ z ∈ D, R (ν (π z) - A) = T.symm (0, z) := fun z hz => by
    rw [hνπ z hz, show σ z - A = (T.symm (0, z) : Fin a ⊕ Fin b → Fin n → ℂ) from
      add_sub_cancel_left A _, hR]
  have hπN : ∀ z ∈ D, π z ∈ N := fun z hz =>
    ⟨(isTransverse_congr (hρ _) (hπ z hz)).2 (isTransverse_of_rowValues (hσw z)), by
      rw [hRπ z hz]; exact T.map_target hz⟩
  -- continuity of the coordinates
  let Q : (Fin a ⊕ Fin b → Fin n → ℂ) → Fin d → ℂ := fun B => P (R (pairDualRows w B - A))
  have hQ : ∀ y ∈ N, ∀ B, IsRows y.1 B → IsTransverse w B ∧ DifferentiableAt ℂ Q B ∧
      Q B = P (R (ν y - A)) := fun y hy B hB => by
    have hB' := (isTransverse_congr (hρ y) hB).1 hy.1
    refine ⟨hB', ?_, by rw [← hν y B hB]⟩
    exact (P.comp R).differentiableAt.comp B ((differentiableAt_pairDualRows hB').sub_const A)
  have hNo : IsOpen N := isOpen_iff_mem_nhds.2 fun y hy => by
    have hev : ∀ B, IsRows y.1 B → ∀ᶠ B' in 𝓝 B,
        IsTransverse w B' ∧ R (pairDualRows w B' - A) ∈ T.source := fun B hB => by
      have hB' := (hQ y hy B hB).1
      refine (eventually_isTransverse hB').and ?_
      have hc : ContinuousAt (fun B' => R (pairDualRows w B' - A)) B :=
        R.continuous.continuousAt.comp
          ((differentiableAt_pairDualRows hB').continuousAt.sub continuousAt_const)
      refine hc.eventually (T.open_source.mem_nhds ?_)
      show R (pairDualRows w B - A) ∈ T.source
      rw [hν y B hB]
      exact hy.2
    filter_upwards [eventually_exists_isRows y hev] with y' ⟨B, hB, hB', hBT⟩
    exact ⟨(isTransverse_congr (hρ y') hB).2 hB', by rwa [← hν y' B hB]⟩
  let e : OpenPartialHomeomorph S (Fin d → ℂ) :=
    { toFun := fun y => P (R (ν y - A))
      invFun := π
      source := N
      target := D
      map_source' := fun y hy => by
        show (0, P (R (ν y - A))) ∈ T.target
        rw [← hTN y hy]
        exact T.map_source hy.2
      map_target' := hπN
      left_inv' := fun y hy => by
        have hz : P (R (ν y - A)) ∈ D := by
          show (0, P (R (ν y - A))) ∈ T.target
          rw [← hTN y hy]
          exact T.map_source hy.2
        refine Subtype.ext ((hπ _ hz).eq ?_)
        have : σ (P (R (ν y - A))) = ν y := by
          show l (T.symm (0, P (R (ν y - A)))) = _
          rw [← hTN y hy, T.left_inv hy.2, hνE y hy.1]
        rw [this]
        exact (hρ y).pairDualRows hy.1
      right_inv' := fun z hz => by
        show P (R (ν (π z) - A)) = z
        rw [hRπ z hz]
        exact congrArg Prod.snd ((hT _).symm.trans (T.right_inv hz))
      open_source := hNo
      open_target := T.open_target.preimage (by fun_prop)
      continuousOn_toFun := fun y hy => by
        refine ContinuousAt.continuousWithinAt (Filter.tendsto_def.2 fun O hO => ?_)
        have hev : ∀ B, IsRows y.1 B → ∀ᶠ B' in 𝓝 B, Q B' ∈ O := fun B hB => by
          obtain ⟨-, hd, hB'⟩ := hQ y hy B hB
          exact hd.continuousAt (by rw [hB']; exact hO)
        filter_upwards [eventually_exists_isRows y hev] with y' ⟨B, hB, hB'⟩
        show P (R (ν y' - A)) ∈ O
        rwa [← hν y' B hB]
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_of_isRows (A := fun z : D => σ z) ?_ fun z => hπ z z.2
        refine hlc.continuous.comp ?_
        exact (continuousOn_iff_continuous_domRestrict.1 T.continuousOn_symm).comp
          (f := fun z : D => (⟨(0, z.1), z.2⟩ : T.target)) (by fun_prop) }
  refine ⟨d, e, ⟨?_, ?_⟩, ⟨σ, ?_, fun z hz => hπ z hz⟩, Q, fun y hy B hB => (hQ y hy B hB).2⟩
  · exact (isTransverse_congr (hρ s) hA₁).2 hw
  · rw [← hν s A hA, pairDualRows_eq_self hAw, sub_self, map_zero]
    exact h0T
  · intro z hz
    have h1 : DifferentiableAt ℂ T.symm ((0 : Fin r → ℂ), z) :=
      (hTd _ hz).differentiableAt (T.open_target.mem_nhds hz)
    have h2 : DifferentiableAt ℂ (fun z : Fin d → ℂ => ((0 : Fin r → ℂ), z)) z := by fun_prop
    exact ((hlc.differentiable one_ne_zero _).comp z
      (h1.comp z h2)).differentiableWithinAt

end FurtherNotions.WeightFiltration
