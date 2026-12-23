/-
A knot is carried by data of the spine in normal position.
-/
import Canon.Lemmas.Knot.RectSurface.VertexMoves
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.RectSurface.Proofs.Start

/-!
# Data of the spine in normal position

Data along the spine are in *normal position* if at every vertex the mixed term vanishes and the
two circles run along the first two axes, the projection to the first two coordinates is regular
on every circle, and the vertices have distinct first and distinct second coordinates.

* `Knot.SpineModel.exists_normal_data`: every knot of positive genus is carried by such data.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex MeasureTheory
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.SpineModel

open _root_.Knot _root_.Knot.SpineModel
open FurtherProofs.RationalSurgery

variable {g : ℕ} {a : ℕ → ℝ} {k j : ℕ} {O : Set (ℂ × ℂ)}

/-- The parameters of a circle near a vertex give points near the vertex. -/
theorem exists_window_mem (hr : IsRoots g a) (hk : k + 1 < 2 * g) {U : Set (ℂ × ℂ)}
    (hU : U ∈ 𝓝 (vertex a k)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ spine g a, |q.1.re - a (k + 1)| ≤ δ → q ∈ U := by
  obtain ⟨V, hVU, hVo, hvV⟩ := mem_nhds_iff.1 hU
  rcases (spine g a \ V).eq_empty_or_nonempty with h | h
  · exact Eventually.of_forall fun δ q hq _ => hVU (by
      by_contra hV
      exact notMem_empty q (h ▸ mem_sdiff_of_mem hq hV))
  obtain ⟨q₀, hq₀, hmin⟩ := ((isCompact_spine hr).diff hVo).exists_isMinOn h
    (f := fun q : ℂ × ℂ => |q.1.re - a (k + 1)|) (by fun_prop)
  have hpos : 0 < |q₀.1.re - a (k + 1)| := abs_pos.2 (sub_ne_zero.2 fun he =>
    hq₀.2 (eq_vertex_of_re hk.le hq₀.1 he ▸ hvV))
  filter_upwards [eventually_lt_nhds hpos] with δ hδ q hq hqδ
  refine hVU (by_contra fun hV => ?_)
  exact (lt_irrefl _) ((hmin ⟨hq, hV⟩ : _ ≤ _).trans hqδ |>.trans_lt hδ)

/-- The data of a map along the spine. -/
def dataOf (g : ℕ) (a : ℕ → ℝ) (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3))
    (A B : ℕ → EuclideanSpace ℝ (Fin 3)) : SpineData where
  c k θ := if k < 2 * g then f (loop g a k θ) else 0
  ν k θ := if k < 2 * g then fderiv ℝ (f ∘ loop g a k) θ I else 0
  p k := f (vertex a k)
  A := A
  B := B
  D _ := 0

theorem contDiffAt_comp_loop (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f O) (hk : k < 2 * g) (θ : ℝ) :
    ContDiffAt ℝ ∞ (f ∘ loop g a k) (θ : ℂ) :=
  (hf.contDiffAt (hO.mem_nhds (hsO (loop_mem_spine hr hk θ)))).comp (θ : ℂ)
    (((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).restrict_scalars ℝ).of_le (by simp))

theorem deriv_dataOf_c (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f O)
      (A B : ℕ → EuclideanSpace ℝ (Fin 3)) (hk : k < 2 * g) (θ : ℝ) :
    deriv ((dataOf g a f A B).c k) θ = fderiv ℝ (f ∘ loop g a k) θ 1 := by
  refine HasDerivAt.deriv ?_
  simp only [dataOf, if_pos hk]
  exact ((contDiffAt_comp_loop hr hO hsO hf hk θ).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt θ ofRealCLM.hasDerivAt

theorem periodic_dataOf (g : ℕ) (a : ℕ → ℝ) (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3))
    (A B : ℕ → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    Periodic ((dataOf g a f A B).c k) (2 * π) ∧ Periodic ((dataOf g a f A B).ν k) (2 * π) := by
  refine ⟨fun θ => ?_, fun θ => ?_⟩
  · have h : loop g a k ((θ + 2 * π : ℝ) : ℂ) = loop g a k θ := by
      push_cast
      exact loop_add_two_pi g a k θ
    simp only [dataOf, h]
  · simp only [dataOf]
    split_ifs
    · push_cast
      rw [← fderiv_comp_add_right]
      congr 2
      exact funext fun ζ => congrArg f (loop_add_two_pi g a k ζ)
    · rfl

theorem contDiff_dataOf (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f O)
      (A B : ℕ → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    ContDiff ℝ ∞ ((dataOf g a f A B).c k) ∧ ContDiff ℝ ∞ ((dataOf g a f A B).ν k) := by
  by_cases hk : k < 2 * g
  · simp only [dataOf, if_pos hk]
    exact ⟨contDiff_iff_contDiffAt.2 fun θ =>
        (contDiffAt_comp_loop hr hO hsO hf hk θ).comp θ ofRealCLM.contDiff.contDiffAt,
      contDiff_iff_contDiffAt.2 fun θ => ((((contDiffAt_comp_loop hr hO hsO hf hk θ).fderiv_right
        (m := ∞) le_rfl).comp θ ofRealCLM.contDiff.contDiffAt).clm_apply contDiffAt_const)⟩
  · simp only [dataOf, if_neg hk]
    exact ⟨contDiff_const, contDiff_const⟩

theorem fderiv_comp_loop_eq_tangentMap (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f O)
      (A B : ℕ → EuclideanSpace ℝ (Fin 3)) (hk : k < 2 * g) (θ : ℝ) :
    fderiv ℝ (f ∘ loop g a k) θ =
      SpineModel.tangentMap (deriv ((dataOf g a f A B).c k) θ) ((dataOf g a f A B).ν k θ) :=
  tangentMap_eq (deriv_dataOf_c hr hO hsO hf A B hk θ).symm (by simp only [dataOf, if_pos hk])

theorem dataOf_c_of_lt {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {A B : ℕ → EuclideanSpace ℝ (Fin 3)}
    (hk : k < 2 * g) (θ : ℝ) :
    (dataOf g a f A B).c k θ = f (loop g a k θ) := by
  simp only [dataOf, if_pos hk]

theorem IsVertexLinear.exists_isData (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {A B : ℕ → EuclideanSpace ℝ (Fin 3)}
      (h : IsVertexLinear g a O f A B) :
    ∃ δ, IsWindow g a δ ∧ IsData g a δ (dataOf g a f A B) ∧
      IsEmbedded g a (dataOf g a f A B) ∧
      SpineIsotopic g a f (realise g a δ (dataOf g a f A B)) := by
  have hwin : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ k ∈ Finset.range (2 * g - 1), ∀ q ∈ spine g a,
      |q.1.re - a (k + 1)| ≤ δ → q ∈ interior {q | q ∈ curve g a →
        f q = vertexMap (f (vertex a k)) (A k) (B k) 0 k q} :=
    (Finset.range (2 * g - 1)).eventually_all.2 fun k hk =>
      exists_window_mem hr (by simp at hk; omega)
        (interior_mem_nhds.2 (h.linear k (by simp at hk; omega)))
  have hwin' : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ k ∈ Finset.range (2 * g), 2 * δ < a (k + 1) - a k :=
    (Finset.range (2 * g)).eventually_all.2 fun k hk =>
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by
          have := hr.lt k.lt_succ_self (by simp at hk; omega)
          simpa using this)
  obtain ⟨δ, ⟨hδU, hδw⟩, hδ⟩ := (((hwin.and hwin').filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hW : IsWindow g a δ := ⟨hδ, fun k hk => hδw k (Finset.mem_range.2 hk)⟩
  have hcompat : ∀ k, k + 1 < 2 * g → ∀ i < 2 * g, ∀ θ : ℝ,
      |(loopX a i θ).re - a (k + 1)| ≤ δ →
      vertexMap (f (vertex a k)) (A k) (B k) 0 k (loop g a i θ) = (dataOf g a f A B).c i θ ∧
        fderiv ℝ (vertexMap (f (vertex a k)) (A k) (B k) 0 k ∘ loop g a i) θ =
          SpineModel.tangentMap (deriv ((dataOf g a f A B).c i) θ) ((dataOf g a f A B).ν i θ) := by
    intro k hk i hi θ hθ
    have hmem := hδU k (Finset.mem_range.2 (by omega)) _ (loop_mem_spine hr hi θ) hθ
    have hζ := ofReal_mem_loopDomain hr hi θ
    have heq : vertexMap (f (vertex a k)) (A k) (B k) 0 k ∘ loop g a i =ᶠ[𝓝 (θ : ℂ)]
        f ∘ loop g a i := by
      filter_upwards [(differentiableAt_loop hr hi θ).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hmem), (isOpen_loopDomain g a i).mem_nhds hζ] with z hz hz'
      exact (interior_subset hz (loop_mem_curve hi hz')).symm
    exact ⟨heq.self_of_nhds.trans (dataOf_c_of_lt hi θ).symm, heq.fderiv_eq.trans
      (fderiv_comp_loop_eq_tangentMap hr hO hsO h.smooth A B hi θ)⟩
  have hdata : IsData g a δ (dataOf g a f A B) :=
    ⟨fun k => (contDiff_dataOf hr hO hsO h.smooth A B k).1,
      fun k => (contDiff_dataOf hr hO hsO h.smooth A B k).2,
      fun k => (periodic_dataOf g a f A B k).1, fun k => (periodic_dataOf g a f A B k).2,
      fun k hk => hcompat k hk k (by omega), fun k hk => hcompat k hk (k + 1) hk⟩
  have hemb : IsEmbedded g a (dataOf g a f A B) := by
    refine ⟨fun k hk j hj θ φ he => h.emb.inj k hk j hj θ φ ?_, fun k hk θ => ?_⟩
    · rwa [dataOf_c_of_lt hk, dataOf_c_of_lt hj] at he
    · rw [← fderiv_comp_loop_eq_tangentMap hr hO hsO h.smooth A B hk θ]
      exact h.emb.immersive k hk θ
  have hsm : ContDiffOn ℝ ∞ (realise g a δ (dataOf g a f A B)) (realiseDomain g a δ) := by
    have hds : IsSmoothData fun _ => dataOf g a f A B :=
      ⟨fun k => (hdata.smooth_c k).comp contDiff_snd,
        fun k => (hdata.smooth_ν k).comp contDiff_snd,
        fun k _ => hdata.periodic_c k, fun k _ => hdata.periodic_ν k, fun _ => contDiff_const,
        fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const⟩
    have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => ((0 : ℝ), q) := contDiff_const.prodMk contDiff_id
    have h3 := (contDiffOn_realise hr hW hds).comp h2.contDiffOn (s := realiseDomain g a δ)
      fun q hq => ⟨trivial, hq⟩
    simpa only [Function.comp_def, Function.uncurry_def] using h3
  refine ⟨δ, hW, hdata, hemb, spineIsotopic_of_jets hr (hO.inter (isOpen_realiseDomain hr))
    (subset_inter hsO (spine_subset_realiseDomain hr hW)) (h.smooth.mono inter_subset_left)
    (hsm.mono inter_subset_right) h.emb fun k hk θ => ?_⟩
  obtain ⟨h1, h2⟩ := hasFDerivAt_realise_comp_loop hr hW hdata hk θ
  exact ⟨h1.trans (dataOf_c_of_lt hk θ),
    h2.fderiv.trans (fderiv_comp_loop_eq_tangentMap hr hO hsO h.smooth A B hk θ).symm⟩

/-- A family of injective linear maps moves a map that is linear at the vertices. -/
theorem IsVertexLinear.exists_linear_move (hr : IsRoots g a) (hO : IsOpen O)
    (hsO : spine g a ⊆ O) {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
      {A B : ℕ → EuclideanSpace ℝ (Fin 3)} (h : IsVertexLinear g a O f A B)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 3), v + t • L v = 0 → v = 0) :
    IsVertexLinear g a O (fun q => f q + L (f q)) (fun k => A k + L (A k))
      (fun k => B k + L (B k)) ∧ SpineIsotopic g a f fun q => f q + L (f q) := by
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (fun x => x + t • L x) := fun t ht x y hxy => by
    refine sub_eq_zero.1 (hL t ht _ ?_)
    rw [map_sub, smul_sub]
    linear_combination (norm := module) hxy
  obtain ⟨hsm, hemb, hiso⟩ := spineIsotopic_comp hr hO hsO h.smooth h.emb
    (Φ := fun t x => x + t • L x) (contDiff_snd.add (contDiff_fst.smul (L.contDiff.comp
      contDiff_snd))) (fun x => by simp) fun t ht => ⟨hinj t ht, fun x => by
        have e : (fun x => x + t • L x) =
          ⇑(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + t • L) := by ext; simp
        rw [e, ContinuousLinearMap.fderiv, ← e]
        exact hinj t ht⟩
  simp only [one_smul] at hsm hemb hiso
  refine ⟨⟨hsm, hemb, fun k hk => ?_⟩, hiso⟩
  filter_upwards [h.linear k hk] with q hq hc
  rw [hq hc]
  simp only [vertexMap, smul_zero, add_zero, map_add, map_smul]
  module

/-- Outside finitely many numbers a nonzero triple is the coefficient of no root. -/
theorem finite_setOf_quadratic (x y z : ℝ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    {s : ℝ | x + s * y + s ^ 2 * z = 0}.Finite := by
  open Polynomial in
  have hne : C x + C y * X + C z * X ^ 2 ≠ 0 := by
    intro he
    rcases h with h | h | h
    · exact h (by simpa using congrArg (fun p : ℝ[X] => p.coeff 0) he)
    · exact h (by simpa [coeff_X, coeff_X_pow] using congrArg (fun p : ℝ[X] => p.coeff 1) he)
    · exact h (by simpa [coeff_X, coeff_X_pow] using congrArg (fun p : ℝ[X] => p.coeff 2) he)
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun s hs => ?_
  show Polynomial.IsRoot _ s
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  rw [← hs]
  ring

/-- A linear map makes the vertices distinct in the first two coordinates. -/
theorem IsVertexLinear.exists_separated (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {A B : ℕ → EuclideanSpace ℝ (Fin 3)}
      (h : IsVertexLinear g a O f A B) :
    ∃ f' A' B', IsVertexLinear g a O f' A' B' ∧ SpineIsotopic g a f f' ∧
      ∀ k j, k + 1 < 2 * g → j + 1 < 2 * g → k ≠ j →
        f' (vertex a k) 0 ≠ f' (vertex a j) 0 ∧ f' (vertex a k) 1 ≠ f' (vertex a j) 1 := by
  set bad : Set ℝ := ⋃ k ∈ Finset.range (2 * g - 1), ⋃ j ∈ Finset.range (2 * g - 1),
    {s | k ≠ j ∧ ((f (vertex a k) - f (vertex a j)) 0 + s * (f (vertex a k) - f (vertex a j)) 1 +
        s ^ 2 * (f (vertex a k) - f (vertex a j)) 2 = 0 ∨
      (f (vertex a k) - f (vertex a j)) 1 + s * (f (vertex a k) - f (vertex a j)) 2 +
        s ^ 2 * (f (vertex a k) - f (vertex a j)) 0 = 0)}
  have hfin : bad.Finite := by
    refine (Finset.finite_toSet _).biUnion fun k hk => (Finset.finite_toSet _).biUnion fun j hj =>
      ?_
    by_cases hkj : k = j
    · exact Set.Finite.subset finite_empty fun s hs => absurd hkj hs.1
    have hne : f (vertex a k) - f (vertex a j) ≠ 0 := sub_ne_zero.2
      (h.map_vertex_ne hr (by simp at hk; omega) (by simp at hj; omega) hkj)
    have h3 : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := fun v hv => by
      by_contra hh
      simp only [ne_eq, not_or, not_not] at hh
      exact hv (by ext i; fin_cases i <;> simp [hh])
    have h4 := h3 _ hne
    exact ((finite_setOf_quadratic _ _ _ h4).union
      (finite_setOf_quadratic ((f (vertex a k) - f (vertex a j)) 1) _ _
        (h4.elim (fun e => Or.inr (Or.inr e)) (Or.imp_right Or.inl)))).subset fun s hs => hs.2
  obtain ⟨s, hs, hsb⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff hfin).nonempty
  let π' : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := EuclideanSpace.proj
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (s • π' 1 + s ^ 2 • π' 2).smulRight (EuclideanSpace.single 0 1) +
    (s • π' 2 + s ^ 2 • π' 0).smulRight (EuclideanSpace.single 1 1)
  have hL0 : ∀ v : EuclideanSpace ℝ (Fin 3), L v 0 = s * v 1 + s ^ 2 * v 2 := fun v => by simp
    [L, π']
  have hL1 : ∀ v : EuclideanSpace ℝ (Fin 3), L v 1 = s * v 2 + s ^ 2 * v 0 := fun v => by simp
    [L, π']
  have hL2 : ∀ v : EuclideanSpace ℝ (Fin 3), L v 2 = 0 := fun v => by simp [L, π']
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 3), v + t • L v = 0 → v = 0 := by
    intro t ht v hv
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hL0, hL1, hL2,
      mul_zero, add_zero] at e0 e1 e2
    rw [e2] at e0 e1
    have hs3 : s ^ 3 < 1 := pow_lt_one₀ hs.1.le hs.2 (by norm_num)
    have hts : t ^ 2 * s ^ 3 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (by positivity [hs.1]) (pow_le_one₀ ht.1 ht.2)) hs3
    have h0 : v 0 * (1 - t ^ 2 * s ^ 3) = 0 := by linear_combination e0 - t * s * e1
    have hv0 : v 0 = 0 := (mul_eq_zero.1 h0).resolve_right (by linarith)
    rw [hv0] at e1
    ext i
    fin_cases i <;> simp [hv0, e2] at e1 ⊢
    exact e1
  obtain ⟨h', hiso⟩ := h.exists_linear_move hr hO hsO L hL
  refine ⟨_, _, _, h', hiso, fun k j hk hj hkj => ?_⟩
  have hgood : ¬ (k ≠ j ∧ _) := fun hb => hsb (mem_biUnion (Finset.mem_range.2 (by omega : k < _))
    (mem_biUnion (Finset.mem_range.2 (by omega : j < _)) hb))
  simp only [not_and, not_or] at hgood
  obtain ⟨g0, g1⟩ := hgood hkj
  refine ⟨fun he => g0 ?_, fun he => g1 ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, hL0, hL1] at he ⊢ <;> linear_combination he

/-- A small shear makes the projection regular on all circles. -/
theorem IsVertexLinear.exists_regular (hr : IsRoots g a) (hO : IsOpen O) (hsO : spine g a ⊆ O)
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : IsVertexLinear g a O f (fun _ => EuclideanSpace.single 0 1)
      (fun _ => EuclideanSpace.single 1 1))
    (hsep : ∀ k j, k + 1 < 2 * g → j + 1 < 2 * g → k ≠ j →
      f (vertex a k) 0 ≠ f (vertex a j) 0 ∧ f (vertex a k) 1 ≠ f (vertex a j) 1) :
    ∃ f', IsVertexLinear g a O f' (fun _ => EuclideanSpace.single 0 1)
        (fun _ => EuclideanSpace.single 1 1) ∧ SpineIsotopic g a f f' ∧
      (∀ k < 2 * g, ∀ θ : ℝ, fderiv ℝ (f' ∘ loop g a k) θ 1 0 ≠ 0 ∨
        fderiv ℝ (f' ∘ loop g a k) θ 1 1 ≠ 0) ∧
      ∀ k j, k + 1 < 2 * g → j + 1 < 2 * g → k ≠ j →
        f' (vertex a k) 0 ≠ f' (vertex a j) 0 ∧ f' (vertex a k) 1 ≠ f' (vertex a j) 1 := by
  set c : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun k θ => fderiv ℝ (f ∘ loop g a k) θ 1
  -- the bad shears
  set bad : Set (ℝ × ℝ) := ⋃ k ∈ Finset.range (2 * g),
    (fun p : ℝ × ℝ => (-(c k p.1 0) / c k p.1 2, -(c k p.1 1) / c k p.1 2)) ''
      ({θ | c k θ 2 ≠ 0} ×ˢ ({0} : Set ℝ))
  have hnull : (volume : Measure (ℝ × ℝ)) bad = 0 := by
    refine (measure_biUnion_null_iff (Finset.range (2 * g)).countable_toSet).2 fun k hk => ?_
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ ?_
    · have hc : ∀ i : Fin 3, Differentiable ℝ fun θ : ℝ => c k θ i := fun i θ => by
        have h1 : DifferentiableAt ℝ (fun θ : ℝ => c k θ) θ :=
          ((((contDiffAt_comp_loop hr hO hsO h.smooth (Finset.mem_range.1 hk) θ).fderiv_right
            (m := ∞) le_rfl).comp θ ofRealCLM.contDiff.contDiffAt).clm_apply
              contDiffAt_const).differentiableAt (by simp)
        exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp θ h1
      intro p hp
      have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun p : ℝ × ℝ => c k p.1 i) p := fun i =>
        (hc i _).comp p differentiableAt_fst
      simp only [div_eq_mul_inv]
      exact (((hd 0).fun_neg.fun_mul ((hd 2).fun_inv hp.1)).prodMk
        ((hd 1).fun_neg.fun_mul ((hd 2).fun_inv hp.1))).differentiableWithinAt
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hev : ∀ᶠ s : ℝ × ℝ in 𝓝 0, ∀ k ∈ Finset.range (2 * g - 1),
      ∀ j ∈ Finset.range (2 * g - 1), k ≠ j →
        f (vertex a k) 0 + s.1 * f (vertex a k) 2 ≠ f (vertex a j) 0 + s.1 * f (vertex a j) 2 ∧
          f (vertex a k) 1 + s.2 * f (vertex a k) 2 ≠
            f (vertex a j) 1 + s.2 * f (vertex a j) 2 := by
    refine (Finset.range _).eventually_all.2 fun k hk => (Finset.range _).eventually_all.2
      fun j hj => ?_
    by_cases hkj : k = j
    · exact Eventually.of_forall fun _ h => absurd hkj h
    simp only [Finset.mem_range] at hk hj
    obtain ⟨e0, e1⟩ := hsep k j (by omega) (by omega) hkj
    filter_upwards [(ContinuousAt.eventually_ne (g := fun s : ℝ × ℝ =>
        f (vertex a k) 0 + s.1 * f (vertex a k) 2 - (f (vertex a j) 0 + s.1 * f (vertex a j) 2))
        (x := 0) (y := 0) (by fun_prop) (by simpa [sub_eq_zero] using e0)),
      (ContinuousAt.eventually_ne (g := fun s : ℝ × ℝ =>
        f (vertex a k) 1 + s.2 * f (vertex a k) 2 - (f (vertex a j) 1 + s.2 * f (vertex a j) 2))
        (x := 0) (y := 0) (by fun_prop) (by simpa [sub_eq_zero] using e1))] with s h0 h1 _
    exact ⟨sub_ne_zero.1 h0, sub_ne_zero.1 h1⟩
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨s, hs, hsb⟩ : ∃ s ∈ Metric.ball (0 : ℝ × ℝ) r, s ∉ bad := by
    by_contra hh
    push Not at hh
    exact (Metric.measure_ball_pos volume (0 : ℝ × ℝ) hr0).ne' (measure_mono_null hh hnull)
  let π' : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := EuclideanSpace.proj
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (s.1 • π' 2).smulRight (EuclideanSpace.single 0 1) +
      (s.2 • π' 2).smulRight (EuclideanSpace.single 1 1)
  have hLv : ∀ v : EuclideanSpace ℝ (Fin 3), L v 0 = s.1 * v 2 ∧ L v 1 = s.2 * v 2 ∧ L v 2 = 0 :=
    fun v => by simp [L, π']
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin 3), v + t • L v = 0 → v = 0 := by
    intro t _ v hv
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hLv, mul_zero,
      add_zero] at e0 e1 e2
    simp only [e2, mul_zero, add_zero] at e0 e1
    ext i
    fin_cases i <;> simp [e0, e1, e2]
  obtain ⟨h', hiso⟩ := h.exists_linear_move hr hO hsO L hL
  have hA : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + L (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 := by simp [L, π']
  have hB : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + L (EuclideanSpace.single 1 1) =
      EuclideanSpace.single 1 1 := by simp [L, π']
  simp only [hA, hB] at h'
  refine ⟨_, h', hiso, fun k hk θ => ?_, fun k j hk hj hkj => ?_⟩
  · have hd : fderiv ℝ ((fun q => f q + L (f q)) ∘ loop g a k) θ 1 = c k θ + L (c k θ) := by
      have hF := ((contDiffAt_comp_loop hr hO hsO h.smooth hk θ).differentiableAt
        (by simp)).hasFDerivAt
      have hG : HasFDerivAt ((fun q => f q + L (f q)) ∘ loop g a k) _ (θ : ℂ) :=
        hF.add (L.hasFDerivAt.comp (θ : ℂ) hF)
      rw [hG.fderiv]
      rfl
    rw [hd, PiLp.add_apply, PiLp.add_apply,
      (hLv _).1, (hLv _).2.1]
    by_contra hh
    simp only [not_or, ne_eq, not_not] at hh
    obtain ⟨e0, e1⟩ := hh
    have hne : c k θ ≠ 0 := fun h0 => one_ne_zero
      ((injective_iff_map_eq_zero _).1 (h.emb.immersive k hk θ) 1 h0)
    have h2 : c k θ 2 ≠ 0 := fun h2 => by
      rw [h2, mul_zero, add_zero] at e0 e1
      exact hne (by ext i; fin_cases i <;> simp [e0, e1, h2])
    refine hsb (mem_biUnion (Finset.mem_range.2 hk) ⟨(θ, 0), ⟨h2, rfl⟩, Prod.ext ?_ ?_⟩) <;>
      rw [div_eq_iff h2] <;> linarith
  · obtain ⟨g0, g1⟩ := hball s hs k (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2
      (by omega)) hkj
    show (f (vertex a k) + L (f (vertex a k))) 0 ≠ (f (vertex a j) + L (f (vertex a j))) 0 ∧
      (f (vertex a k) + L (f (vertex a k))) 1 ≠ (f (vertex a j) + L (f (vertex a j))) 1
    simpa [hLv] using And.intro g0 g1

/-- **Every knot of positive genus is carried by data of the spine in normal position.** -/
theorem exists_normal_data
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hg : 0 < genus K) :
    ∃ (a : ℕ → ℝ) (δ : ℝ) (d : SpineData), IsRoots (genus K) a ∧ IsWindow (genus K) a δ ∧
      IsData (genus K) a δ d ∧ IsEmbedded (genus K) a d ∧
      (∀ k, k + 1 < 2 * genus K → d.A k 0 ≠ 0 ∧ d.A k 1 = 0 ∧ d.A k 2 = 0 ∧ d.B k 0 = 0 ∧
        d.B k 1 ≠ 0 ∧ d.B k 2 = 0 ∧ d.D k = 0) ∧
      (∀ k j, k + 1 < 2 * genus K → j + 1 < 2 * genus K → k ≠ j →
        d.p k 0 ≠ d.p j 0 ∧ d.p k 1 ≠ d.p j 1) ∧
      (∀ k < 2 * genus K, ∀ θ, deriv (d.c k) θ 0 ≠ 0 ∨ deriv (d.c k) θ 1 ≠ 0) ∧
      ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀, ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        (∀ θ, L 0 θ = realise (genus K) a δ d (level (genus K) a u θ)) ∧
          L.toSphere.IsotopicB K := by
  obtain ⟨a, f, O, hr, hO, hsO, hf, he, u₀, hu₀, hK⟩ := exists_spineEmbedding_of_knot K hg
  obtain ⟨f₁, A₁, B₁, h₁, i₁⟩ := exists_isVertexLinear hr hO hsO hf he
  obtain ⟨f₂, A₂, B₂, h₂, i₂, s₂⟩ := h₁.exists_separated hr hO hsO
  obtain ⟨f₃, h₃, i₃, p₃⟩ := h₂.exists_aligned hr hO hsO
  obtain ⟨f₄, h₄, i₄, r₄, s₄⟩ := h₃.exists_regular hr hO hsO fun k j hk hj hkj => by
    rw [p₃ k hk, p₃ j hj]
    exact s₂ k j hk hj hkj
  obtain ⟨δ, hW, hd, hde, i₅⟩ := h₄.exists_isData hr hO hsO
  obtain ⟨u₁, hu₁, hI⟩ := (((i₁.trans i₂).trans i₃).trans i₄).trans i₅
  refine ⟨a, δ, _, hr, hW, hd, hde, fun k _ => ?_, s₄, fun k hk θ => ?_,
    min u₀ u₁, lt_min hu₀ hu₁, fun u hu => ?_⟩
  · simp [dataOf]
  · rw [deriv_dataOf_c hr hO hsO h₄.smooth _ _ hk θ]
    exact r₄ k hk θ
  obtain ⟨L, hL, hLK⟩ := hK u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  obtain ⟨K₀, K₁, hK₀, hK₁, e⟩ := hI u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  obtain rfl : K₀ = L := link_eq_of_forall fun θ => (hK₀ θ).trans (hL θ).symm
  exact ⟨K₁, hK₁, ((Link.isotopic_toSphere_iff.2 e).symm).trans hLK⟩

end FurtherProofs.RationalSurgery.Knot.SpineModel

end
