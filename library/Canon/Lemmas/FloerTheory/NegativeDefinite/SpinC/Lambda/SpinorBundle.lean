/-
Cocycles of a bundle of spinors that vanish on the fibres.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Relation
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Lifts
import Canon.Lemmas.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Cocycles of the spinors over a map

The non-zero spinors of a map without zeros to `ℝ × ℂ` form a bundle of punctured lines.  A
one-cocycle of the bundle that is zero on the circles of the fibres has, after the coboundary of
a potential of the fibres, one value on all lifts of a simplex, so it comes from a cocycle of the
base; it is zero on all loops when those of the base are.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinorSpace n`: the bundle.

## Main results

* `FloerTheory.NegativeDefinite.loopValue_eq_zero_of_fibre`: the vanishing.
-/

open CategoryTheory Simplicial Opposite Set Function Metric AlgebraicTopology FloerAnalysis
  FloerAnalysis.SpinClass EulerVect PoleDegree SingularSimplex
open scoped Topology Real

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M : Type} [TopologicalSpace M]

/-- The non-zero spinors of a map. -/
abbrev SpinorSpace (n : M → ℝ × ℂ) : Type :=
  {p : M × (ℂ × ℂ) // IsSpinor (n p.1) p.2 ∧ p.2 ≠ 0}

/-- The projection. -/
def spinorBase (n : M → ℝ × ℂ) : C(SpinorSpace n, M) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- A multiple of a spinor which is not zero. -/
theorem smul_spinor_mem {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s ∧ s ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    IsSpinor v (c * s.1, c * s.2) ∧ (c * s.1, c * s.2) ≠ 0 :=
  ⟨h.1.mul c, fun e => h.2 (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left hc)
    ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hc))⟩

/-- The circle in the fibre through a spinor. -/
def fibreLoop {n : M → ℝ × ℂ} (p : SpinorSpace n) : C(Circle, SpinorSpace n) :=
  ⟨fun z => ⟨(p.1.1, ((z : ℂ) * p.1.2.1, (z : ℂ) * p.1.2.2)),
    smul_spinor_mem p.2 (Circle.coe_ne_zero z)⟩, by fun_prop⟩

/-- The exponential chart of a fibre. -/
def fibreChart {n : M → ℝ × ℂ} (p : SpinorSpace n) : C(ℂ, SpinorSpace n) :=
  ⟨fun c => ⟨(p.1.1, (Complex.exp c * p.1.2.1, Complex.exp c * p.1.2.2)),
    smul_spinor_mem p.2 (Complex.exp_ne_zero c)⟩, by fun_prop⟩

/-- A simplex of the base lifts to the spinors. -/
theorem exists_lift_simplex {n : M → ℝ × ℂ} (hn : Continuous n) (h0 : ∀ y, n y ≠ 0) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) :
    ∃ τ : (TopCat.toSSet.obj (TopCat.of (SpinorSpace n))) _⦋k⦌,
      singularSimplexMap k (spinorBase n) τ = σ := by
  classical
  set K : Set (Fin (k + 1) → ℝ) := stdSimplex ℝ (Fin (k + 1)) with hK
  set f : (Fin (k + 1) → ℝ) → ℝ × ℂ := fun x =>
    if h : x ∈ K then n (toMap σ ⟨x, h⟩) else 0 with hf
  have hfx : ∀ x : stdSimplex ℝ (Fin (k + 1)), f x.1 = n (toMap σ x) := fun x => by
    rw [hf]
    exact dif_pos x.2
  set x₀ : stdSimplex ℝ (Fin (k + 1)) := stdSimplex.vertex 0
  obtain ⟨s, hs, hsn⟩ := exists_lift_starConvex (X := Fin (k + 1) → ℝ) (E := Fin (k + 1) → ℝ)
    (C := K) (isCompact_stdSimplex ℝ _) ((convex_stdSimplex ℝ _).starConvex x₀.2) x₀.2
    (j := id) continuousOn_id (injOn_id _) (n := f) (by
      rw [image_id, continuousOn_iff_continuous_domRestrict]
      exact (hn.comp (toMap σ).continuous).congr fun x => (hfx x).symm)
    (by
      rw [image_id]
      exact fun x hx => (hfx ⟨x, hx⟩).trans_ne (h0 _))
  rw [image_id] at hs hsn
  let L : C(stdSimplex ℝ (Fin (k + 1)), SpinorSpace n) :=
    ⟨fun x => ⟨(toMap σ x, s x.1), by rw [← hfx]; exact hsn _ x.2⟩,
      Continuous.subtype_mk ((toMap σ).continuous.prodMk
        (hs.comp_continuous continuous_subtype_val fun x => x.2)) fun x => by
          show IsSpinor (n (toMap σ x)) (s x.1) ∧ s x.1 ≠ 0
          rw [← hfx]
          exact hsn _ x.2⟩
  refine ⟨ofMap L, ext_toMap fun x => ?_⟩
  rw [singularSimplexMap_eq_ofMap, toMap_ofMap, ContinuousMap.comp_apply, toMap_ofMap]
  rfl

/-- **A cocycle zero on the fibres is zero on loops over an acyclic base.** -/
theorem loopValue_eq_zero_of_fibre {n : M → ℝ × ℂ} (hn : Continuous n) (h0 : ∀ y, n y ≠ 0)
    (hM : ∀ g : singularCochain M ℚ 1, singularCoboundary ℚ M ℚ 1 g = 0 →
      ∀ f : C(Circle, M), loopValue g f = 0)
    {D : singularCochain (SpinorSpace n) ℚ 1}
    (hD : singularCoboundary ℚ (SpinorSpace n) ℚ 1 D = 0)
    (hfib : ∀ p, loopValue D (fibreLoop p) = 0) (γ : C(Circle, SpinorSpace n)) :
    loopValue D γ = 0 := by
  classical
  have hΘ := isPathInvariant_ofPath hD
  have he : ∀ y, ∃ p : SpinorSpace n, p.1.1 = y := fun y => by
    obtain ⟨σ, -, hσ⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => n y) continuousOn_const
      fun _ _ => h0 y
    exact ⟨⟨(y, σ 0), hσ 0 (mem_closedBall_self zero_le_one)⟩, rfl⟩
  choose e hey using he
  -- the potential of a fibre
  set H : M → ℂ → ℚ := fun y c =>
    D (ofPath ((Path.segment (0 : ℂ) c).map (fibreChart (e y)).continuous))
  have hH : ∀ (y : M) {a b : ℂ} (q : Path a b),
      D (ofPath (q.map (fibreChart (e y)).continuous)) = H y b - H y a := fun y a b q => by
    have hom : (Path.segment (0 : ℂ) b).Homotopic ((Path.segment (0 : ℂ) a).trans q) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have h1 := hΘ.homotopic (hom.map (fibreChart (e y)))
    have h2 : ((Path.segment (0 : ℂ) a).trans q).map (fibreChart (e y)).continuous =
        ((Path.segment (0 : ℂ) a).map (fibreChart (e y)).continuous).trans
          (q.map (fibreChart (e y)).continuous) := Path.map_trans _ _ _
    rw [h2] at h1
    have h3 : _ = D (ofPath _) + D (ofPath _) := h1.trans (hΘ.trans _ _)
    linarith
  have hH2 : ∀ y, H y (2 * π * Complex.I) = 0 := fun y => by
    rw [← hfib (e y)]
    refine IsPathInvariant.congr (fun ⦃x y⦄ (p : Path x y) => D (ofPath p)) _
      (loopPath (fibreLoop (e y))) fun t => Subtype.ext (Prod.ext rfl ?_)
    show (Complex.exp _ * _, Complex.exp _ * _) = ((_ : ℂ) * _, (_ : ℂ) * _)
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add, Complex.real_smul,
      mul_zero, zero_add]
    push_cast
    ring_nf
  have hper : ∀ y, Periodic (H y) (2 * π * Complex.I) := fun y c => by
    have hexp : ∀ w : ℂ, fibreChart (e y) (w + 2 * π * Complex.I) = fibreChart (e y) w := 
      fun w => by
      refine Subtype.ext (Prod.ext rfl ?_)
      show (Complex.exp _ * _, Complex.exp _ * _) = _
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rfl
    have h1 := hH y (Path.segment (2 * π * Complex.I : ℂ) (c + 2 * π * Complex.I))
    have h2 := IsPathInvariant.congr (fun ⦃x y⦄ (p : Path x y) => D (ofPath p))
      ((Path.segment (2 * π * Complex.I : ℂ) (c + 2 * π * Complex.I)).map
        (fibreChart (e y)).continuous)
      ((Path.segment (0 : ℂ) c).map (fibreChart (e y)).continuous) fun t => by
        simp only [Path.map_coe, Function.comp_apply, Path.segment_apply]
        rw [show AffineMap.lineMap (2 * π * Complex.I : ℂ) (c + 2 * π * Complex.I) (t : ℝ) =
          AffineMap.lineMap (0 : ℂ) c (t : ℝ) + 2 * π * Complex.I by
            simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
            push_cast
            ring]
        exact hexp _
    replace h2 : D (ofPath _) = D (ofPath _) := h2
    rw [h1] at h2
    rw [hH2] at h2
    simpa using h2
  set h : SpinorSpace n → ℚ := fun p => H p.1.1 (Complex.log (spinorFactor (e p.1.1).1.2 p.1.2))
  have hspin : ∀ p : SpinorSpace n, IsSpinor (n p.1.1) (e p.1.1).1.2 ∧ (e p.1.1).1.2 ≠ 0 :=
    fun p => by
      have := (e p.1.1).2
      rwa [hey] at this
  have hh : ∀ (p : SpinorSpace n) (c : ℂ), Complex.exp c = spinorFactor (e p.1.1).1.2 p.1.2 →
      h p = H p.1.1 c := fun p c hc => by
    have hne : spinorFactor (e p.1.1).1.2 p.1.2 ≠ 0 := hc ▸ Complex.exp_ne_zero c
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((Complex.exp_log hne).trans hc.symm)
    show H _ (Complex.log _) = _
    rw [hm]
    exact (hper _).int_mul m c
  -- two paths over one path
  have hlift : ∀ {a b a' b' : SpinorSpace n} (p : Path a b) (p' : Path a' b'),
      (∀ t, (p t).1.1 = (p' t).1.1) →
        D (ofPath p) - (h b - h a) = D (ofPath p') - (h b' - h a') := by
    intro a b a' b' p p' hpp
    set u : ℝ → SpinorSpace n := fun t => p.extend t with hudef
    set u' : ℝ → SpinorSpace n := fun t => p'.extend t with hu'def
    have huu : ∀ t, (u t).1.1 = (u' t).1.1 := fun t => hpp _
    have hu'n : ∀ t, IsSpinor (n (u t).1.1) (u' t).1.2 := fun t => huu t ▸ (u' t).2.1
    set lam : ℝ → ℂ := fun t => spinorFactor (u t).1.2 (u' t).1.2
    have hlc : Continuous lam := continuousOn_univ.1 (continuousOn_spinorFactor
      ((continuous_snd.comp (continuous_subtype_val.comp p.continuous_extend)).continuousOn)
      ((continuous_snd.comp (continuous_subtype_val.comp p'.continuous_extend)).continuousOn)
      fun t _ => (u t).2.2)
    have hl0 : ∀ t, lam t ≠ 0 := fun t =>
      spinorFactor_ne_zero (h0 _) (u t).2.1 (u t).2.2 (hu'n t) (u' t).2.2
    obtain ⟨L, hL, hLe⟩ := CircleLog.exists_continuous_log lam hlc hl0
    have hu : ∀ t : ℝ, IsSpinor (n (u t).1.1) (u t).1.2 ∧ (u t).1.2 ≠ 0 := fun t => (u t).2
    let G : C(ℝ × ℝ, SpinorSpace n) :=
      ⟨fun q => ⟨((u q.2).1.1, (Complex.exp (q.1 * L q.2) * (u q.2).1.2.1,
        Complex.exp (q.1 * L q.2) * (u q.2).1.2.2)),
          smul_spinor_mem (hu q.2) (Complex.exp_ne_zero _)⟩, by
        have hc : Continuous fun q : ℝ × ℝ => (u q.2).1 :=
          continuous_subtype_val.comp (p.continuous_extend.comp continuous_snd)
        have he : Continuous fun q : ℝ × ℝ => Complex.exp (q.1 * L q.2) := by fun_prop
        exact ((hc.fst).prodMk ((he.mul hc.snd.fst).prodMk (he.mul hc.snd.snd))).subtype_mk _⟩
    have hG1 : ∀ t, G (1, t) = u' t := fun t => by
      refine Subtype.ext (Prod.ext (huu t) ?_)
      show (Complex.exp (((1 : ℝ) : ℂ) * L t) * _, Complex.exp (((1 : ℝ) : ℂ) * L t) * _) = _
      rw [Complex.ofReal_one, one_mul, hLe]
      exact (eq_spinorFactor (h0 _) (hu t).1 (hu t).2 (hu'n t)).symm
    have hG0 : ∀ t, G (0, t) = u t := fun t => by
      refine Subtype.ext (Prod.ext rfl ?_)
      show (Complex.exp (((0 : ℝ) : ℂ) * L t) * _, Complex.exp (((0 : ℝ) : ℂ) * L t) * _) = _
      simp
    -- the sides of the square
    have hside : ∀ t : ℝ, D (ofPath ((Path.segment ((0 : ℝ), t) (1, t)).map G.continuous)) =
        h (u' t) - h (u t) := fun t => by
      set y := (u t).1.1
      set c := Complex.log (spinorFactor (e y).1.2 (u t).1.2)
      have hey' := hspin (u t)
      have hne : spinorFactor (e y).1.2 (u t).1.2 ≠ 0 :=
        spinorFactor_ne_zero (h0 _) hey'.1 hey'.2 (u t).2.1 (u t).2.2
      have hut := eq_spinorFactor (h0 _) hey'.1 hey'.2 (u t).2.1
      have hpt := IsPathInvariant.congr (fun ⦃x y⦄ (p : Path x y) => D (ofPath p))
        ((Path.segment ((0 : ℝ), t) (1, t)).map G.continuous)
        ((Path.segment c (c + L t)).map (fibreChart (e y)).continuous) fun τ => by
          refine Subtype.ext (Prod.ext ?_ ?_)
          · refine Eq.trans ?_ (hey y).symm
            show (u _).1.1 = (u t).1.1
            refine congrArg (fun q => (u q).1.1) ?_
            simp [AffineMap.lineMap_apply_module]
            ring
          · simp only [Path.map_coe, Function.comp_apply, Path.segment_apply]
            rw [show AffineMap.lineMap ((0 : ℝ), t) (1, t) (τ : ℝ) = ((τ : ℝ), t) by
              simp [AffineMap.lineMap_apply_module, Prod.ext_iff]; ring]
            rw [show AffineMap.lineMap c (c + L t) (τ : ℝ) = c + ((τ : ℝ) : ℂ) * L t by
              simp [AffineMap.lineMap_apply_module, Complex.real_smul]; ring]
            show (Complex.exp _ * _, Complex.exp _ * _) = (Complex.exp _ * _, Complex.exp _ * _)
            rw [Complex.exp_add, Complex.exp_log hne]
            refine Prod.ext ?_ ?_
            · exact (congrArg (Complex.exp _ * ·) (congrArg Prod.fst hut)).trans (by ring)
            · exact (congrArg (Complex.exp _ * ·) (congrArg Prod.snd hut)).trans (by ring)
      replace hpt : D (ofPath _) = D (ofPath _) := hpt
      rw [hpt, hH, hh (u t) c (Complex.exp_log hne), hh (u' t) (c + L t) ?_, ← huu t]
      rw [← huu t, Complex.exp_add, Complex.exp_log hne, hLe]
      exact spinorFactor_trans (h0 _) hey'.1 hey'.2 (u t).2.1 (u t).2.2 (hu'n t)
    have hsq : ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)).trans
        (Path.segment ((0 : ℝ), (1 : ℝ)) (1, 1))).Homotopic
        ((Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0)).trans
          (Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1))) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have h1 := hΘ.homotopic (hsq.map G)
    rw [Path.map_trans, Path.map_trans] at h1
    have h2 := ((hΘ.trans _ _).symm.trans h1).trans (hΘ.trans _ _)
    have hp : D (ofPath ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)).map G.continuous)) =
        D (ofPath p) :=
      IsPathInvariant.congr (fun ⦃x y⦄ (p : Path x y) => D (ofPath p)) _ p fun t => by
        simp only [Path.map_coe, Function.comp_apply, Path.segment_apply]
        rw [show AffineMap.lineMap ((0 : ℝ), (0 : ℝ)) (0, 1) (t : ℝ) = ((0 : ℝ), (t : ℝ)) by
          simp [AffineMap.lineMap_apply_module], hG0]
        exact p.extend_apply t.2
    have hp' : D (ofPath ((Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1)).map G.continuous)) =
        D (ofPath p') :=
      IsPathInvariant.congr (fun ⦃x y⦄ (p : Path x y) => D (ofPath p)) _ p' fun t => by
        simp only [Path.map_coe, Function.comp_apply, Path.segment_apply]
        rw [show AffineMap.lineMap ((1 : ℝ), (0 : ℝ)) (1, 1) (t : ℝ) = ((1 : ℝ), (t : ℝ)) by
          simp [AffineMap.lineMap_apply_module], hG1]
        exact p'.extend_apply t.2
    replace h2 : D (ofPath _) + D (ofPath _) = D (ofPath _) + D (ofPath _) := h2
    rw [hp, hp', hside, hside] at h2
    simp only [hudef, hu'def, Path.extend_zero, Path.extend_one] at h2
    linarith
  -- the cocycle of the base
  set h₀ : singularCochain (SpinorSpace n) ℚ 0 := fun v => h (toMap v default)
  set D' : singularCochain (SpinorSpace n) ℚ 1 := D - singularCoboundary ℚ _ ℚ 0 h₀ with hD'
  have hD'0 : singularCoboundary ℚ (SpinorSpace n) ℚ 1 D' = 0 := by
    rw [hD', map_sub, hD, ← LinearMap.comp_apply, singularCoboundary_comp_singularCoboundary]
    simp
  have hD'p : ∀ {a b : SpinorSpace n} (p : Path a b),
      D' (ofPath p) = D (ofPath p) - (h b - h a) := fun p => by
    show D (ofPath p) - singularCoboundary ℚ _ ℚ 0 h₀ (ofPath p) = _
    congr 1
    simp [singularCoboundary, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath, h₀, vertexAt]
    ring
  have hone : ∀ τ τ' : (TopCat.toSSet.obj (TopCat.of (SpinorSpace n))) _⦋1⦌,
      singularSimplexMap 1 (spinorBase n) τ = singularSimplexMap 1 (spinorBase n) τ' →
        D' τ = D' τ' := fun τ τ' he => by
    rw [← ofPath_edgePath τ, ← ofPath_edgePath τ', hD'p, hD'p]
    refine hlift _ _ fun t => ?_
    have := congrArg (fun σ => toMap σ (stdSimplexHomeomorphUnitInterval.symm t)) he
    simpa [singularSimplexMap_eq_ofMap, toMap_ofMap, edgePath, spinorBase] using this
  choose lift1 hlift1 using fun σ => exists_lift_simplex hn h0 (k := 1) σ
  set g : singularCochain M ℚ 1 := fun σ => D' (lift1 σ)
  have hg : singularCoboundary ℚ M ℚ 1 g = 0 := funext fun σ => by
    obtain ⟨τ, hτ⟩ := exists_lift_simplex hn h0 (k := 2) σ
    have h1 := congrFun hD'0 τ
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1 ⊢
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    congr 1
    refine hone _ _ ((hlift1 _).trans ?_)
    rw [← hτ]
    exact (SSet.δ_naturality_apply (TopCat.toSSet.map (TopCat.ofHom (spinorBase n))) i τ).symm
  have key := hM g hg ((spinorBase n).comp γ)
  rw [loopValue] at key
  have h2 : D' (ofPath (loopPath γ)) = 0 := by
    rw [← key]
    refine hone _ _ ?_
    rw [hlift1]
    refine ext_toMap fun x => ?_
    simp only [singularSimplexMap_eq_ofMap, toMap_ofMap, ContinuousMap.comp_apply, toMap_ofPath]
    rfl
  have hclose : h (γ (Circle.exp (2 * π))) = h (γ (Circle.exp 0)) := by
    rw [Circle.exp_two_pi, Circle.exp_zero]
  rw [hD'p, hclose, sub_self, sub_zero] at h2
  exact h2

end FloerTheory.NegativeDefinite

end
