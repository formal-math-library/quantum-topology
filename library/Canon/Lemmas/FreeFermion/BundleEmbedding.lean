import Canon.AlgebraicTopology.KTheory.Basic
import Canon.Lemmas.FreeFermion.ProjectionGroup
import Mathlib.Topology.PartitionOfUnity

/-!
# Bundles as fields of projections

A complex vector bundle over a compact Hausdorff space embeds into a trivial bundle, and so gives
a field of projections.  If it carries the action of symmetry data and the embedding is equivariant
the field is symmetric, and the phase of the field does not depend on the embedding.

## Main definitions

* `FreeFermion.Embedding`: an embedding of a bundle into a trivial bundle, with its projection.
* `FreeFermion.Embedding.IsEquivariant`: compatibility with an action on the bundle.
* `FreeFermion.Embedding.sum`: the embedding of a Whitney sum.
-/

namespace FreeFermion

open Matrix Bundle Topology Filter
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {ξ η : ComplexVectorBundle X}
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Complex conjugation of a vector if the flag is set. -/
noncomputable def cjVec {n : Type} (b : Bool) (v : n → ℂ) : n → ℂ := bif b then star v else v

theorem cjVec_elim {n m : Type} (b : Bool) (v : n → ℂ) (w : m → ℂ) :
    cjVec b (Sum.elim v w) = Sum.elim (cjVec b v) (cjVec b w) := by
  cases b
  · rfl
  · ext (i | i) <;> rfl

theorem cjVec_cjVec {n : Type} (b : Bool) (v : n → ℂ) : cjVec b (cjVec b v) = v := by
  cases b <;> simp [cjVec]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem cj_mulVec (b : Bool) (A : Matrix m n ℂ) (v : n → ℂ) :
    cj b A *ᵥ cjVec b v = cjVec b (A *ᵥ v) := by
  cases b
  · rfl
  · ext i; simp [cj, cjVec, mulVec, dotProduct]

/-- A local frame: linear maps from `ℂ^k`, bijective over an open set and continuous there with
continuous inverse. -/
theorem exists_frame (ξ : ComplexVectorBundle X) (x : X) :
    ∃ (k : ℕ) (U : Set X) (f : ∀ y, (Fin k → ℂ) →ₗ[ℂ] ξ.E y) (g : ∀ y, ξ.E y →ₗ[ℂ] (Fin k → ℂ)),
      IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, ∀ v, f y (g y v) = v) ∧ (∀ y ∈ U, ∀ w, g y (f y w) = w) ∧
      (∀ w, ContinuousOn (fun y => (⟨y, f y w⟩ : TotalSpace ℂ ξ.E)) U) ∧
      ContinuousOn (fun p : TotalSpace ℂ ξ.E => g p.proj p.snd) (TotalSpace.proj ⁻¹' U) ∧
      ContinuousOn (fun q : X × (Fin k → ℂ) => (⟨q.1, f q.1 q.2⟩ : TotalSpace ℂ ξ.E))
        (U ×ˢ Set.univ) := by
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, h₁, h₂, c₁, c₂⟩ := ξ.locallyTrivial x
  let b := (Module.finBasis ℂ F).equivFun
  refine ⟨_, U, fun y => (ψ y).comp b.symm.toLinearMap, fun y => b.toLinearMap.comp (φ y), hU, hx,
    fun y hy v => ?_, fun y hy w => ?_, fun w => ?_, ?_, ?_⟩
  · simpa using h₁ y hy v
  · simp [h₂ y hy]
  · exact c₂.comp (f := fun y => (y, b.symm w)) (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, trivial⟩
  · exact b.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
      (continuous_snd.comp_continuousOn c₁)
  · exact c₂.comp (f := fun q : X × (Fin _ → ℂ) => (q.1, b.symm q.2))
      (continuous_fst.prodMk (b.symm.toLinearMap.continuous_of_finiteDimensional.comp
        continuous_snd)).continuousOn fun q hq => ⟨hq.1, trivial⟩

/-- The projection onto the range of a continuous family of injective maps is continuous. -/
theorem continuous_projTo_range {Z : Type*} [TopologicalSpace Z] (q : C(Z, X))
    (f : ∀ z, ξ.E (q z) →ₗ[ℂ] (n → ℂ)) (inj : ∀ z, Function.Injective (f z))
    (hf : ∀ (U : Set X) (s : ∀ y, ξ.E y), IsOpen U →
      ContinuousOn (fun y => (⟨y, s y⟩ : TotalSpace ℂ ξ.E)) U →
        ContinuousOn (fun z => f z (s (q z))) (q ⁻¹' U)) :
    Continuous fun z => projTo (LinearMap.range (f z)) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨k, U, fr, g, hU, hx, hfg, hgf, hs, -, -⟩ := exists_frame ξ (q z₀)
  set A : Z → Matrix n (Fin k) ℂ := fun z => LinearMap.toMatrix' ((f z).comp (fr (q z)))
  have hA : ∀ z v, A z *ᵥ v = f z (fr (q z) v) := fun z v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hinj : ∀ z ∈ q ⁻¹' U, ∀ v, A z *ᵥ v = 0 → v = 0 := fun z hz v hv => by
    rw [hA, ← map_zero (f z)] at hv
    rw [← hgf _ hz v, inj z hv, map_zero]
  have hc : ContinuousOn A (q ⁻¹' U) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact ((continuous_apply i).comp_continuousOn
      (hf U (fun y => fr y (Pi.single j 1)) hU (hs _))).congr fun z _ => by
      simp [A, LinearMap.toMatrix'_apply]
  refine ((continuousOn_gramProj hc hinj).congr fun z hz => ?_).continuousAt
    ((hU.preimage q.continuous).mem_nhds hx)
  refine (isProjTo_projTo _).unique ?_
  have e : LinearMap.range (f z) = LinearMap.range (A z).mulVecLin := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨g (q z) w, by rw [mulVecLin_apply, hA, hfg _ hz]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨fr (q z) w, (hA z w).symm⟩
  exact e ▸ isProjTo_gramProj (hinj z hz)

/-- A fibrewise injective continuous linear map into the trivial bundle `X × ℂ^n`. -/
structure Embedding (ξ : ComplexVectorBundle X) (n : Type) [Fintype n] where
  /-- The maps on the fibres. -/
  map : ∀ x, ξ.E x →ₗ[ℂ] (n → ℂ)
  /-- They are injective. -/
  inj : ∀ x, Function.Injective (map x)
  /-- They vary continuously. -/
  continuous : Continuous fun p : TotalSpace ℂ ξ.E => map p.proj p.snd

namespace Embedding

/-- The field of projections onto the fibres. -/
noncomputable def proj (e : Embedding ξ n) (x : X) : Matrix n n ℂ :=
  projTo (LinearMap.range (e.map x))

theorem isProjTo_proj (e : Embedding ξ n) (x : X) :
    IsProjTo (e.proj x) (LinearMap.range (e.map x)) :=
  isProjTo_projTo _

theorem continuous_proj (e : Embedding ξ n) : Continuous e.proj :=
  continuous_projTo_range (ContinuousMap.id X) e.map e.inj fun _ _ _ hs =>
    e.continuous.comp_continuousOn hs

/-- The embedding of a Whitney sum. -/
noncomputable def sum (e : Embedding ξ n) (f : Embedding η m) :
    Embedding (ξ.whitneySum η) (n ⊕ m) where
  map x :=
    (LinearEquiv.sumArrowLequivProdArrow n m ℂ ℂ).symm.toLinearMap.comp
      ((e.map x).prodMap (f.map x))
  inj x := (LinearEquiv.sumArrowLequivProdArrow n m ℂ ℂ).symm.injective.comp
    ((e.inj x).prodMap (f.inj x))
  continuous := by
    have d : IsInducing fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
        ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E)) :=
      IsInducing.induced _
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp (e.continuous.comp (continuous_fst.comp d.continuous))
    · exact (continuous_apply i).comp (f.continuous.comp (continuous_snd.comp d.continuous))

theorem proj_sum (e : Embedding ξ n) (f : Embedding η m) (x : X) :
    (e.sum f).proj x = fromBlocks (e.proj x) 0 0 (f.proj x) := by
  refine ((e.sum f).isProjTo_proj x).unique ⟨(e.isProjTo_proj x).herm.fromBlocks (by simp)
    (f.isProjTo_proj x).herm, ?_, fun v => ?_⟩
  · simp [fromBlocks_multiply, (e.isProjTo_proj x).idem, (f.isProjTo_proj x).idem]
  · have hv : fromBlocks (e.proj x) 0 0 (f.proj x) *ᵥ v =
        Sum.elim (e.proj x *ᵥ (v ∘ Sum.inl)) (f.proj x *ᵥ (v ∘ Sum.inr)) := by
      rw [fromBlocks_mulVec]; simp
    have hiff : fromBlocks (e.proj x) 0 0 (f.proj x) *ᵥ v = v ↔
        e.proj x *ᵥ (v ∘ Sum.inl) = v ∘ Sum.inl ∧ f.proj x *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr := by
      rw [hv]
      constructor
      · intro h
        exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
      · rintro ⟨h, h'⟩
        rw [h, h', Sum.elim_comp_inl_inr]
    rw [hiff, (e.isProjTo_proj x).fixed, (f.isProjTo_proj x).fixed]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), funext fun i => Sum.rec (fun i => congrFun ha i) (fun i => congrFun hb i) i⟩
    · rintro ⟨⟨a, b⟩, hab⟩
      exact ⟨⟨a, funext fun i => congrFun hab (Sum.inl i)⟩,
        ⟨b, funext fun i => congrFun hab (Sum.inr i)⟩⟩

/-! ### Equivariance -/

variable {G : Symm} {τ : G.ι → C(X, X)}

/-- An embedding is equivariant for an action of the generators on a bundle. -/
def IsEquivariant (e : Embedding ξ n) (R : Rep G n)
    (act : ∀ i x, ξ.E x → ξ.E (τ i x)) : Prop :=
  ∀ i x v, e.map (τ i x) (act i x v) = R.U i *ᵥ cjVec (G.anti i) (e.map x v)

/-- The projection of an equivariant family of injective maps is symmetric. -/
theorem equiv_projTo_range {R : Rep G n} {i : G.ι} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] (n → ℂ)) (f' : W →ₗ[ℂ] (n → ℂ)) (a : V → W)
    (ha : Function.Surjective a) (h : ∀ v, f' (a v) = R.U i *ᵥ cjVec (G.anti i) (f v)) :
    R.U i * cj (G.anti i) (projTo (LinearMap.range f)) =
      projTo (LinearMap.range f') * R.U i := by
  have hp := isProjTo_projTo (LinearMap.range f)
  set P := projTo (LinearMap.range f)
  suffices key : R.U i * cj (G.anti i) P * (R.U i)ᴴ = projTo (LinearMap.range f') by
    rw [← key, Matrix.mul_assoc, R.unitary, Matrix.mul_one]
  refine IsProjTo.unique ⟨isHermitian_mul_mul_conjTranspose _ (isHermitian_cj _ hp.herm), ?_,
    fun v => ?_⟩ (isProjTo_projTo _)
  · calc R.U i * cj (G.anti i) P * (R.U i)ᴴ * (R.U i * cj (G.anti i) P * (R.U i)ᴴ)
        = R.U i * cj (G.anti i) P * ((R.U i)ᴴ * R.U i) * (cj (G.anti i) P * (R.U i)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [R.unitary, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (cj _ P), ← cj_mul,
            hp.idem, Matrix.mul_assoc]
  · have hu : ∀ u w, R.U i *ᵥ u = w ↔ u = (R.U i)ᴴ *ᵥ w := fun u w =>
      ⟨fun e => by rw [← e, mulVec_mulVec, R.unitary, one_mulVec],
        fun e => by rw [e, mulVec_mulVec, R.unitary', one_mulVec]⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, hu]
    constructor
    · intro hv
      have hfix : P *ᵥ cjVec (G.anti i) ((R.U i)ᴴ *ᵥ v) = cjVec (G.anti i) ((R.U i)ᴴ *ᵥ v) := by
        have := congrArg (cjVec (G.anti i)) hv
        rwa [← cj_mulVec, cj_cj] at this
      obtain ⟨w, hw⟩ := (hp.fixed _).1 hfix
      exact ⟨a w, by rw [h, hw, cjVec_cjVec, (hu _ _).2 rfl]⟩
    · rintro ⟨w', rfl⟩
      obtain ⟨w, rfl⟩ := ha w'
      rw [h, ← (hu _ _).1 rfl, cj_mulVec]
      exact congrArg _ ((hp.fixed _).2 ⟨w, rfl⟩)

/-- The field of an equivariant embedding. -/
theorem projField {e : Embedding ξ n} {R : Rep G n} {act : ∀ i x, ξ.E x → ξ.E (τ i x)}
    (hact : ∀ i x, Function.Surjective (act i x)) (he : e.IsEquivariant R act) :
    ProjField R τ e.proj :=
  ⟨e.continuous_proj, fun x => (e.isProjTo_proj x).herm, fun x => (e.isProjTo_proj x).idem,
    fun i x => equiv_projTo_range _ _ _ (hact i x) (he i x)⟩

/-- The phase of an equivariantly embedded bundle does not depend on the embedding. -/
theorem cls_data_eq (hc : ∀ i, G.c i = 1) {e : Embedding ξ n} {f : Embedding ξ m} {R : Rep G n}
    {S : Rep G m} {act : ∀ i x, ξ.E x → ξ.E (τ i x)} (hact : ∀ i x, Function.Surjective (act i x))
    (he : e.IsEquivariant R act) (hf : f.IsEquivariant S act) :
    Phases.cls ((projField hact he).data hc) = Phases.cls ((projField hact hf).data hc) := by
  set κ : ∀ p : X × I, ξ.E p.1 →ₗ[ℂ] (n ⊕ m → ℂ) := fun p =>
    (LinearEquiv.sumArrowLequivProdArrow n m ℂ ℂ).symm.toLinearMap.comp
      ((((1 - p.2 : ℝ) : ℂ) • e.map p.1).prod (((p.2 : ℝ) : ℂ) • f.map p.1))
  have hκ : ∀ p, Function.Injective (κ p) := fun p v w hvw => by
    have hl := funext fun i => congrFun hvw (Sum.inl i)
    have hr := funext fun i => congrFun hvw (Sum.inr i)
    rcases eq_or_ne (p.2 : ℝ) 0 with h0 | h0
    · exact e.inj _ (by simpa [κ, h0, funext_iff] using hl)
    · exact f.inj _ (smul_right_injective (m → ℂ) (Complex.ofReal_ne_zero.2 h0)
        (by simpa [κ, funext_iff] using hr))
  have hκc : Continuous fun p : X × I => projTo (LinearMap.range (κ p)) := by
    refine continuous_projTo_range (⟨Prod.fst, continuous_fst⟩ : C(X × I, X)) κ hκ
      fun U s hU hs => continuousOn_pi.2 fun j => ?_
    have he' := (e.continuous.comp_continuousOn hs).comp (f := Prod.fst (α := X) (β := I))
      continuous_fst.continuousOn fun p hp => hp
    have hf' := (f.continuous.comp_continuousOn hs).comp (f := Prod.fst (α := X) (β := I))
      continuous_fst.continuousOn fun p hp => hp
    rcases j with j | j
    · exact (Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_snd))).continuousOn.mul
        ((continuous_apply j).comp_continuousOn he')
    · exact (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn.mul
        ((continuous_apply j).comp_continuousOn hf')
  have hP : ProjField (R.sum S) (cylinderAct τ) fun p => projTo (LinearMap.range (κ p)) := by
    refine ⟨hκc, fun p => (isProjTo_projTo _).herm, fun p => (isProjTo_projTo _).idem,
      fun i p => equiv_projTo_range _ _ _ (hact i p.1) fun v => ?_⟩
    have hκ_apply : ∀ (q : X × I) w, κ q w =
        Sum.elim (((1 - q.2 : ℝ) : ℂ) • e.map q.1 w) (((q.2 : ℝ) : ℂ) • f.map q.1 w) := fun q w => by
      ext (j | j) <;> simp [κ]
    have hcj : ∀ (r : ℝ) {l : Type} (u : l → ℂ),
        cjVec (G.anti i) ((r : ℂ) • u) = (r : ℂ) • cjVec (G.anti i) u := fun r {l} u => by
      cases G.anti i <;> ext <;> simp [cjVec]
    show κ (τ i p.1, p.2) (act i p.1 v) = _
    rw [hκ_apply, hκ_apply, he i p.1 v, hf i p.1 v]
    simp only [Rep.sum, fromBlocks_mulVec, cjVec_elim, hcj, mulVec_smul, Sum.elim_comp_inl,
      Sum.elim_comp_inr, zero_mulVec, smul_zero, add_zero, zero_add]
  have h0 : ∀ x, projTo (LinearMap.range (κ (x, 0))) = fromBlocks (e.proj x) 0 0 0 := fun x => by
    refine (isProjTo_projTo _).unique ⟨(e.isProjTo_proj x).herm.fromBlocks (by simp)
      isHermitian_zero, by simp [fromBlocks_multiply, (e.isProjTo_proj x).idem], fun v => ?_⟩
    rw [fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, LinearMap.mem_range]
    constructor
    · intro hv
      have hl : e.proj x *ᵥ (v ∘ Sum.inl) = v ∘ Sum.inl := funext fun j => congrFun hv (Sum.inl j)
      obtain ⟨w, hw⟩ := ((e.isProjTo_proj x).fixed _).1 hl
      refine ⟨w, funext fun j => ?_⟩
      rcases j with j | j
      · simpa [κ] using congrFun hw j
      · simpa [κ] using congrFun hv (Sum.inr j)
    · rintro ⟨w, rfl⟩
      ext (j | j)
      · simp only [Sum.elim_inl]
        have := congrFun (((e.isProjTo_proj x).fixed (e.map x w)).2 ⟨w, rfl⟩) j
        simpa [κ, Function.comp_def] using this
      · simp [κ]
  have h1 : ∀ x, projTo (LinearMap.range (κ (x, 1))) = fromBlocks 0 0 0 (f.proj x) := fun x => by
    refine (isProjTo_projTo _).unique ⟨isHermitian_zero.fromBlocks (by simp)
      (f.isProjTo_proj x).herm, by simp [fromBlocks_multiply, (f.isProjTo_proj x).idem],
      fun v => ?_⟩
    rw [fromBlocks_mulVec]
    simp only [zero_mulVec, zero_add, LinearMap.mem_range]
    constructor
    · intro hv
      have hl : f.proj x *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr := funext fun j => congrFun hv (Sum.inr j)
      obtain ⟨w, hw⟩ := ((f.isProjTo_proj x).fixed _).1 hl
      refine ⟨w, funext fun j => ?_⟩
      rcases j with j | j
      · simpa [κ] using congrFun hv (Sum.inl j)
      · simpa [κ] using congrFun hw j
    · rintro ⟨w, rfl⟩
      ext (j | j)
      · simp [κ]
      · simp only [Sum.elim_inr]
        have := congrFun (((f.isProjTo_proj x).fixed (f.map x w)).2 ⟨w, rfl⟩) j
        simpa [κ, Function.comp_def] using this
  have hzero : ∀ {l : Type} [Fintype l] [DecidableEq l] (T : Rep G l),
      ProjField T τ fun _ => (0 : Matrix l l ℂ) := fun T =>
    ⟨continuous_const, fun _ => isHermitian_zero, fun _ => by simp, fun i x => by simp⟩
  have hz : ∀ {l : Type} [Fintype l] [DecidableEq l] (T : Rep G l),
      Phases.cls ((hzero T).data hc) = 0 := fun T =>
    Phases.cls_eq_zero _ (funext fun x => by simp [ProjField.data])
  let Pd : Data G (cylinderAct τ) ((∅ : Set X) ×ˢ Set.univ) (n ⊕ m) :=
    { rep := (hP.data hc).rep
      H := (hP.data hc).H
      H₀ := (hP.data hc).H₀
      ham := (hP.data hc).ham
      ham₀ := (hP.data hc).ham₀
      eqOn := fun _ hx => hx.1.elim }
  have key := Phases.cls_homotopy Pd
  have e0 : Phases.cls (Pd.comap (cylinderSection 0) (isMap_cylinderSection 0)) =
      Phases.cls (((projField hact he).data hc).sum ((hzero S).data hc)) := by
    congr 1
    simp only [Data.comap, Data.sum, Pd, ProjField.data, cylinderSection, Data.mk.injEq]
    refine ⟨trivial, funext fun x => ?_, funext fun x => ?_⟩
    · show (2 : ℂ) • projTo (LinearMap.range (κ (x, 0))) - 1 = _
      rw [h0]
      simp [fromBlocks_smul, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    · simp [fromBlocks_neg, ← fromBlocks_one]
  have e1 : Phases.cls (Pd.comap (cylinderSection 1) (isMap_cylinderSection 1)) =
      Phases.cls (((hzero R).data hc).sum ((projField hact hf).data hc)) := by
    congr 1
    simp only [Data.comap, Data.sum, Pd, ProjField.data, cylinderSection, Data.mk.injEq]
    refine ⟨trivial, funext fun x => ?_, funext fun x => ?_⟩
    · show (2 : ℂ) • projTo (LinearMap.range (κ (x, 1))) - 1 = _
      rw [h1]
      simp [fromBlocks_smul, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    · simp [fromBlocks_neg, ← fromBlocks_one]
  rw [e0, e1, Phases.cls_sum, Phases.cls_sum, hz, hz, add_zero, zero_add] at key
  exact key

end Embedding

/-- Over a compact Hausdorff space every bundle embeds into a trivial one. -/
theorem exists_embedding [CompactSpace X] [T2Space X] (ξ : ComplexVectorBundle X) :
    ∃ (k : ℕ), Nonempty (Embedding ξ (Fin k)) := by
  classical
  choose k U f g hU hx hfg hgf hs hg hf using exists_frame ξ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ =>
    Set.mem_iUnion.2 ⟨x, hx x⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun a : t => U a)
    (fun a => hU a) (fun x hx => by simpa [Set.mem_iUnion] using ht hx)
  set N := Σ a : t, Fin (k a)
  have hcont : ∀ a : t, Continuous fun p : TotalSpace ℂ ξ.E =>
      (ρ a p.proj : ℂ) • g (a : X) p.proj p.snd := fun a => by
    refine continuous_of_continuousOn_iUnion_of_isOpen (s := fun b : Bool =>
      bif b then TotalSpace.proj ⁻¹' U a else TotalSpace.proj ⁻¹' (tsupport (ρ a))ᶜ) ?_ ?_ ?_
    rotate_left
    · rintro (_ | _)
      · exact ((isClosed_tsupport _).isOpen_compl).preimage ξ.continuous_proj
      · exact (hU a).preimage ξ.continuous_proj
    · exact Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 <| by
        by_cases h : p.proj ∈ tsupport (ρ a)
        · exact ⟨true, hρ a h⟩
        · exact ⟨false, h⟩
    · rintro (_ | _)
      · refine (continuousOn_const (c := (0 : Fin (k a) → ℂ))).congr fun p hp => ?_
        show (ρ a p.proj : ℂ) • g (a : X) p.proj p.snd = 0
        rw [image_eq_zero_of_notMem_tsupport hp, Complex.ofReal_zero, zero_smul]
      · exact (Complex.continuous_ofReal.comp
          ((ρ a).continuous.comp ξ.continuous_proj)).continuousOn.smul (hg a)
  refine ⟨Fintype.card N, ⟨{
    map := fun x => (LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin N).symm).toLinearMap.comp
      (LinearMap.pi fun p : N => (LinearMap.proj p.2).comp ((ρ p.1 x : ℂ) • g (p.1 : X) x))
    inj := fun x v w hvw => ?_
    continuous := continuous_pi fun j => ?_ }⟩⟩
  · obtain ⟨a, ha⟩ := ρ.exists_pos (Set.mem_univ x)
    have hxa : x ∈ U a := hρ a (subset_tsupport _ ha.ne')
    have e : (ρ a x : ℂ) • g (a : X) x v = (ρ a x : ℂ) • g (a : X) x w := funext fun j => by
      have := congrFun hvw (Fintype.equivFin N ⟨a, j⟩)
      simpa using this
    rw [← hfg a x hxa v, ← hfg a x hxa w,
      smul_right_injective (Fin (k a) → ℂ) (Complex.ofReal_ne_zero.2 ha.ne') e]
  · exact (continuous_apply ((Fintype.equivFin N).symm j).2).comp
      (hcont ((Fintype.equivFin N).symm j).1)

end FreeFermion
