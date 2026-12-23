import Canon.Lemmas.FreeFermion.RangeBundle
import Canon.Lemmas.FreeFermion.Relative
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.UrysohnsLemma

/-!
# Flattening an embedded bundle over a closed subspace

A bundle embedded in a trivial bundle and framed over a closed subspace has an embedding whose
field of projections is constant on that subspace, equivariantly for equivariant data.

## Main definitions

* `FurtherTheory.KPair.Flattening`: the data, a field of frames and a cut-off.
* `FurtherTheory.KPair.Flattening.embedding`: the flattened embedding.
-/

noncomputable section

namespace FurtherTheory.KPair

open FreeFermion KTheory Matrix Bundle Topology

variable {X : Type} [TopologicalSpace X] {ξ : ComplexVectorBundle X}
  {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [Fintype n] [DecidableEq n] in
/-- Conjugation commutes with the inverse of a square matrix, zero for a singular one. -/
theorem cj_inv (b : Bool) (A : Matrix k k ℂ) : cj b A⁻¹ = (cj b A)⁻¹ := by
  cases b
  · rfl
  · ext i j
    have hd := (starRingEnd ℂ).map_det A
    have ha := congrFun (congrFun ((starRingEnd ℂ).map_adjugate A) i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hd ha
    simp [cj, inv_def, ← hd, ← ha]

/-- The rank of a bundle is constant near each point. -/
theorem eventually_finrank (ξ : ComplexVectorBundle X) (x : X) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℂ (ξ.E y) = Module.finrank ℂ (ξ.E x) := by
  obtain ⟨l, U, f, g, hU, hx, hfg, hgf, -⟩ := exists_frame ξ x
  have h : ∀ y ∈ U, Module.finrank ℂ (ξ.E y) = l := fun y hy =>
    (LinearEquiv.ofLinearMap (g y) (f y) (LinearMap.ext (hgf y hy))
      (LinearMap.ext (hfg y hy))).finrank_eq.trans (Module.finrank_fin_fun ℂ)
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [h y hy, h x hx]

/-- The fibres embedded by `e` cut a family of vectors down to the bundle. -/
def cutFrames (e : Embedding ξ n) (S : X → Matrix n k ℂ) (x : X) : Matrix n k ℂ :=
  e.proj x * S x

/-- The coordinates of a vector in the cut family, by least squares. -/
def frameCoord (e : Embedding ξ n) (S : X → Matrix n k ℂ) (x : X) : Matrix k n ℂ :=
  ((cutFrames e S x)ᴴ * cutFrames e S x)⁻¹ * (cutFrames e S x)ᴴ

/-- Where the cut family is a frame of the bundle. -/
def frameSet (e : Embedding ξ n) (S : X → Matrix n k ℂ) : Set X :=
  {x | ((cutFrames e S x)ᴴ * cutFrames e S x).det ≠ 0} ∩
    {x | Module.finrank ℂ (ξ.E x) = Fintype.card k}

/-- The set where the cut family is a frame is open. -/
theorem isOpen_frameSet (e : Embedding ξ n) {S : X → Matrix n k ℂ} (hS : Continuous S) :
    IsOpen (frameSet e S) := by
  have hc : Continuous (cutFrames e S) := e.continuous_proj.matrix_mul hS
  refine (isOpen_ne.preimage (hc.matrix_conjTranspose.matrix_mul hc).matrix_det).inter
    (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  filter_upwards [eventually_finrank ξ x] with y hy
  exact hy.trans hx

omit [DecidableEq n] in
/-- A family with values in the bundle that is independent at a point is a frame there. -/
theorem mem_frameSet (e : Embedding ξ n) {S : X → Matrix n k ℂ} {x : X}
    (hx : e.proj x * S x = S x) (hi : ∀ c, S x *ᵥ c = 0 → c = 0)
    (hr : Module.finrank ℂ (ξ.E x) = Fintype.card k) : x ∈ frameSet e S := by
  refine ⟨?_, hr⟩
  show ((cutFrames e S x)ᴴ * cutFrames e S x).det ≠ 0
  rw [cutFrames, hx]
  exact ((isUnit_iff_isUnit_det _).1 (isUnit_gram hi)).ne_zero

/-- A family of vectors and a cut-off that is supported where the family is a frame. -/
structure Flattening (e : Embedding ξ n) (k : Type) [Fintype k] [DecidableEq k] where
  /-- The family. -/
  S : X → Matrix n k ℂ
  /-- It is continuous. -/
  continuous_S : Continuous S
  /-- The cut-off. -/
  ρ : C(X, ℝ)
  /-- It vanishes near the points where the family is no frame. -/
  tsupport_subset : tsupport ρ ⊆ frameSet e S

namespace Flattening

variable {e : Embedding ξ n} (D : Flattening e k)

/-- The coordinates weighted by the cut-off vary continuously over the total space. -/
theorem continuous_coord : Continuous fun p : TotalSpace ℂ ξ.E =>
    (D.ρ p.proj : ℂ) • (frameCoord e D.S p.proj *ᵥ e.map p.proj p.snd) := by
  have hc : Continuous (cutFrames e D.S) := e.continuous_proj.matrix_mul D.continuous_S
  have hG : Continuous fun x => (cutFrames e D.S x)ᴴ * cutFrames e D.S x :=
    hc.matrix_conjTranspose.matrix_mul hc
  have hi : ContinuousOn (fun x => frameCoord e D.S x) (frameSet e D.S) := by
    refine continuousOn_matrix_mul (fun y hy => ?_) hc.matrix_conjTranspose.continuousOn
    exact ((continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hy.1)).comp hG.continuousAt).continuousWithinAt
  refine continuous_of_continuousOn_iUnion_of_isOpen (s := fun b : Bool =>
    bif b then TotalSpace.proj ⁻¹' frameSet e D.S else TotalSpace.proj ⁻¹' (tsupport D.ρ)ᶜ) ?_ ?_ ?_
  rotate_left
  · rintro (_ | _)
    · exact (isClosed_tsupport _).isOpen_compl.preimage ξ.continuous_proj
    · exact (isOpen_frameSet e D.continuous_S).preimage ξ.continuous_proj
  · exact Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 <| by
      by_cases h : p.proj ∈ tsupport D.ρ
      · exact ⟨true, D.tsupport_subset h⟩
      · exact ⟨false, h⟩
  · rintro (_ | _)
    · refine (continuousOn_const (c := (0 : k → ℂ))).congr fun p hp => ?_
      show (D.ρ p.proj : ℂ) • _ = 0
      rw [image_eq_zero_of_notMem_tsupport hp, Complex.ofReal_zero, zero_smul]
    · exact (Complex.continuous_ofReal.comp (D.ρ.continuous.comp
        ξ.continuous_proj)).continuousOn.smul (continuousOn_matrix_mulVec
          (hi.comp ξ.continuous_proj.continuousOn fun p hp => hp) e.continuous.continuousOn)

/-- The flattened map: weighted coordinates beside the weighted old embedding. -/
def map (x : X) : ξ.E x →ₗ[ℂ] (k ⊕ n → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow k n ℂ ℂ).symm.toLinearMap.comp
    (((D.ρ x : ℂ) • (frameCoord e D.S x).mulVecLin.comp (e.map x)).prod
      (((1 - D.ρ x : ℝ) : ℂ) • e.map x))

omit [DecidableEq n] in
/-- The value of the flattened map. -/
theorem map_apply (x : X) (v : ξ.E x) : D.map x v =
    Sum.elim ((D.ρ x : ℂ) • (frameCoord e D.S x *ᵥ e.map x v))
      (((1 - D.ρ x : ℝ) : ℂ) • e.map x v) := by
  ext (i | i) <;> simp [map]

/-- Where the family is a frame, every embedded vector is a combination of it. -/
theorem exists_combination {x : X} (hx : x ∈ frameSet e D.S) (v : ξ.E x) :
    ∃ c, cutFrames e D.S x *ᵥ c = e.map x v := by
  have hinj : Function.Injective (cutFrames e D.S x).mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have hc' : ((cutFrames e D.S x)ᴴ * cutFrames e D.S x) *ᵥ c = 0 := by
      rw [← mulVec_mulVec, show cutFrames e D.S x *ᵥ c = 0 from hc, mulVec_zero]
    rw [← one_mulVec c, ← nonsing_inv_mul _ (Ne.isUnit hx.1), ← mulVec_mulVec, hc', mulVec_zero]
  have hle : LinearMap.range (cutFrames e D.S x).mulVecLin ≤ LinearMap.range (e.map x) := by
    rintro w ⟨c, rfl⟩
    refine ((e.isProjTo_proj x).fixed _).1 ?_
    rw [mulVecLin_apply, cutFrames, mulVec_mulVec, ← Matrix.mul_assoc, (e.isProjTo_proj x).idem]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj hinj, LinearMap.finrank_range_of_inj (e.inj x), hx.2,
      Module.finrank_fintype_fun_eq_card])
  obtain ⟨c, hc⟩ : e.map x v ∈ LinearMap.range (cutFrames e D.S x).mulVecLin := heq ▸ ⟨v, rfl⟩
  exact ⟨c, hc⟩

omit [DecidableEq n] in
/-- The coordinates of a combination are its coefficients. -/
theorem frameCoord_mulVec {x : X} (hx : x ∈ frameSet e D.S) (c : k → ℂ) :
    frameCoord e D.S x *ᵥ (cutFrames e D.S x *ᵥ c) = c := by
  rw [frameCoord, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hx.1), one_mulVec]

/-- The flattened embedding. -/
def embedding : Embedding ξ (k ⊕ n) where
  map := D.map
  inj x := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [D.map_apply] at hv
    have hl := funext fun i => congrFun hv (Sum.inl i)
    have hr := funext fun i => congrFun hv (Sum.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at hl hr
    refine e.inj x ?_
    rw [map_zero]
    rcases eq_or_ne (D.ρ x) 1 with h1 | h1
    · have hx : x ∈ frameSet e D.S :=
        D.tsupport_subset (subset_tsupport _ (by simp [Function.mem_support, h1]))
      obtain ⟨c, hc⟩ := D.exists_combination hx v
      have hc0 : c = 0 := by
        rw [← hc, D.frameCoord_mulVec hx] at hl
        simpa [h1, funext_iff] using hl
      rw [← hc, hc0, mulVec_zero]
    · exact smul_right_injective (n → ℂ)
        (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm h1)))
        ((funext fun i => congrFun hr i).trans (smul_zero _).symm)
  continuous := by
    simp only [D.map_apply]
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp D.continuous_coord
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub
        (D.ρ.continuous.comp ξ.continuous_proj))).mul ((continuous_apply i).comp e.continuous))

/-- Where the cut-off is one the field of the flattened embedding is that of the first block. -/
theorem proj_embedding {x : X} (hρ : D.ρ x = 1) :
    D.embedding.proj x = fromBlocks 1 0 0 0 := by
  have hx : x ∈ frameSet e D.S :=
    D.tsupport_subset (subset_tsupport _ (by simp [Function.mem_support, hρ]))
  refine (D.embedding.isProjTo_proj x).unique ⟨Matrix.IsHermitian.fromBlocks isHermitian_one
    (by simp) isHermitian_zero, by simp [fromBlocks_multiply], fun w => ⟨fun hw => ?_, ?_⟩⟩
  · have hcut : cutFrames e D.S x *ᵥ (w ∘ Sum.inl) ∈ LinearMap.range (e.map x) := by
      refine ((e.isProjTo_proj x).fixed _).1 ?_
      rw [cutFrames, mulVec_mulVec, ← Matrix.mul_assoc, (e.isProjTo_proj x).idem]
    obtain ⟨v, hv⟩ := hcut
    refine ⟨v, ?_⟩
    show D.map x v = w
    rw [D.map_apply, hρ, hv, D.frameCoord_mulVec hx]
    rw [← hw, fromBlocks_mulVec]
    ext (i | i) <;> simp [Function.comp_def]
  · rintro ⟨v, rfl⟩
    show _ *ᵥ D.map x v = D.map x v
    rw [D.map_apply, hρ, fromBlocks_mulVec]
    ext (i | i) <;> simp [Function.comp_def]

section Equivariant

variable {G : Symm} {τ : G.ι → C(X, X)} {R : Rep G n} {R₁ : Rep G k}
  {act : ∀ i x, ξ.E x → ξ.E (τ i x)}

/-- Equivariant data give an equivariant flattened embedding. -/
theorem isEquivariant_embedding (hact : ∀ i x, Function.Surjective (act i x))
    (he : e.IsEquivariant R act)
    (hρ : ∀ i x, D.ρ (τ i x) = D.ρ x)
    (hS : ∀ i x, D.S (τ i x) * R₁.U i = R.U i * cj (G.anti i) (D.S x)) :
    D.embedding.IsEquivariant (R₁.sum R) act := by
  intro i x v
  have hP : R.U i * cj (G.anti i) (e.proj x) = e.proj (τ i x) * R.U i :=
    Embedding.equiv_projTo_range _ _ _ (hact i x) (he i x)
  set U := R.U i
  set V := R₁.U i
  set b := G.anti i
  have hV : Vᴴ * V = 1 := R₁.unitary i
  have hV' : V * Vᴴ = 1 := R₁.unitary' i
  have hU : Uᴴ * U = 1 := R.unitary i
  have hC : cutFrames e D.S (τ i x) = U * cj b (cutFrames e D.S x) * Vᴴ := by
    rw [cutFrames, cutFrames, cj_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc _ U, ← hS,
      Matrix.mul_assoc (e.proj (τ i x)), Matrix.mul_assoc (D.S (τ i x)), hV', Matrix.mul_one]
  have hL : frameCoord e D.S (τ i x) * U = V * cj b (frameCoord e D.S x) := by
    rw [frameCoord, frameCoord, hC, cj_mul, cj_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    have hgram : V * ((cj b (cutFrames e D.S x))ᴴ * Uᴴ) * (U * cj b (cutFrames e D.S x) * Vᴴ) =
        V * cj b ((cutFrames e D.S x)ᴴ * cutFrames e D.S x) * Vᴴ := by
      rw [cj_mul, cj_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
    rw [hgram, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hV,
      inv_eq_left_inv hV', cj_inv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, hU, Matrix.mul_one]
  show D.map (τ i x) (act i x v) = _
  rw [show D.embedding.map x v = D.map x v from rfl, D.map_apply, D.map_apply, hρ, he i x v,
    mulVec_mulVec, hL, cjVec_elim]
  have hcs : ∀ (r : ℝ) {l : Type} (u : l → ℂ),
      cjVec b ((r : ℂ) • u) = (r : ℂ) • cjVec b u := fun r {l} u => by
    cases b <;> ext <;> simp [cjVec]
  simp only [Rep.sum, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    hcs, mulVec_smul, smul_zero, add_zero, zero_add, V, b]
  rw [← mulVec_mulVec, cj_mulVec]

end Equivariant

end Flattening

/-- Phases on a space with an added fixed point are determined by their restrictions to the
space and to the point. -/
theorem phases_eq_zero_of_restrict [CompactSpace X] [T2Space X] {G : Symm} {τ : G.ι → C(X, X)}
    {τZ : G.ι → C(Collapse X ∅, Collapse X ∅)}
    (hq : ∀ i x, τZ i (collapseIncl ∅ x) = collapseIncl ∅ (τ i x))
    (hb : ∀ i, τZ i (collapsePoint ∅) = collapsePoint ∅) (w : Phases G τZ ∅)
    (hi : Phases.map (collapseIncl ∅)
      (⟨fun i x => (hq i x).symm, fun _ h => h.elim⟩ : Data.IsMap τ ∅ τZ ∅ (collapseIncl ∅)) w = 0)
    (hr : Relative.restrictHom (z₀ := collapsePoint ∅) hb w = 0) : w = 0 := by
  set z := (Relative.pointedEquiv hb).symm ⟨w, hr⟩
  have hw : Relative.forgetHom {collapsePoint ∅} z = w :=
    congrArg Subtype.val ((Relative.pointedEquiv hb).apply_symm_apply ⟨w, hr⟩)
  have hcomp : (Phases.map (collapseIncl ∅)
      (⟨fun i x => (hq i x).symm, fun _ h => h.elim⟩ : Data.IsMap τ ∅ τZ ∅ (collapseIncl ∅))).comp
        (Relative.forgetHom {collapsePoint ∅}) =
      Phases.map (collapseIncl ∅) (Relative.isMap_collapseIncl hq) :=
    Phases.hom_ext fun {k} d => by
      simp only [AddMonoidHom.comp_apply, Relative.forgetHom, Phases.map_cls]
      exact congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun _ => rfl)
  have hz : z = 0 := (Relative.collapseEquiv isClosed_empty hq hb).injective <| by
    rw [map_zero]
    exact (DFunLike.congr_fun hcomp z).symm.trans ((congrArg _ hw).trans hi)
  rw [← hw, hz, map_zero]

end FurtherTheory.KPair

end
