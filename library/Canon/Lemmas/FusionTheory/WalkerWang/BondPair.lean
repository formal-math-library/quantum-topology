/-
Pairs of junctions on one edge and the gauges between them.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingSwing
import Canon.Lemmas.FusionTheory.WalkerWang.FusionVertexSwing

/-!
# Pairs of junctions on one edge

Two strings with labels `x` and `y` end on one edge with the labels `D` after and `U` before
them, the one of `x` outer. The pair is a morphism from the simple object of `U` to
`x ⊗ (y ⊗ D)` (`BondPair.pairVec`); the same space has the basis in which the strings are first
fused (`BondPair.fuseVec`). The gauges are the changes of basis: against the edge an adjoint
F-symbol, along it followed by the pass of the two strings, and for two loops the pass itself.

Bending carries a pair on an edge to a pair of the dual strings on the reversed edge, the other
string outer. It carries the gauge against the edge to itself, the pass to the pass and the gauge
along the edge to itself times a monodromy.

## Main definitions

* `FusionTheory.BondPair.gaugeAgainst`, `gaugeAlong`, `exchangeGauge`: the gauges.
* `FusionTheory.BondPair.pairBend`, `fusionsBend`: the bending of pairs and of fused pairs.

## Main results

* `FusionTheory.BondPair.pairVec_eq_against`, `pairVec_eq_along`, `pairVec_comp_pass`.
* `FusionTheory.BondPair.gaugeAgainst_transpose_mul_pairBend`,
  `exchangeGauge_map_star_mul_pairBend`, `gaugeAlong_transpose_mul_pairBend`.
-/

open CategoryTheory MonoidalCategory BraidSlide Matrix
open scoped Kronecker

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace Braiding

variable (B : T.Braiding)

/-- An exchange matrix times that of the other sense and the other order is the identity. -/
theorem exchangeMatrix_mul_not (o : Bool) (a b c : M) :
    B.exchangeMatrix o a b c * B.exchangeMatrix (!o) b a c = 1 := by
  cases o
  · exact B.conjTranspose_mul_R b a c
  · exact B.R_mul_conjTranspose a b c

/-- The adjoint of an exchange matrix is that of the other sense and the other order. -/
theorem conjTranspose_exchangeMatrix (o : Bool) (a b c : M) :
    (B.exchangeMatrix o a b c)ᴴ = B.exchangeMatrix (!o) b a c := by
  cases o
  · exact conjTranspose_conjTranspose _
  · rfl

/-- The monodromy of two labels on a channel, counted with the sense of the exchange. -/
noncomputable def monodromy (o : Bool) (a b c : M) : ℂ :=
  bif o then T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)
  else star (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b))

/-- An exchange is the monodromy times the exchange of the other sense. -/
theorem exchangeMatrix_eq_monodromy_smul (o : Bool) (a b c : M) :
    B.exchangeMatrix o a b c = B.monodromy o a b c • B.exchangeMatrix (!o) a b c := by
  cases o
  · have h := B.conjTranspose_R b a c
    rw [mul_comm (T.topologicalSpin B b)] at h
    exact h
  · have h := congrArg (·ᴴ) (B.conjTranspose_R a b c)
    simp only [conjTranspose_conjTranspose, conjTranspose_smul, star_star] at h
    exact h

/-- A crossing is unitary. -/
theorem isUnitaryIso_crossing (o : Bool) (X Y : T.Obj) :
    letI := B.braidedCategory
    IsUnitaryIso (crossing o X Y) := by
  cases o
  · exact (B.isUnitaryIso_braidIso Y X).symm
  · exact B.isUnitaryIso_braidIso X Y

end Braiding

namespace BondPair

variable (T) in
/-- A pair of junctions, the string `x` outer: the label between them and the two vectors. -/
abbrev Pairs (x y D U : M) : Type u := Σ X : M, T.V x X U × T.V y D X

variable (T) in
/-- A fused pair: the label of the fused string and the two vectors. -/
abbrev Fusions (x y D U : M) : Type u := Σ w : M, T.V x y w × T.V w D U

variable {x y D U : M}

/-- The morphism of a pair of junctions. -/
noncomputable def pairVec (r : Pairs T x y D U) :
    simpleObj T U ⟶ simpleObj T x ⊗ (simpleObj T y ⊗ simpleObj T D) :=
  splitting r.2.1 ≫ simpleObj T x ◁ splitting r.2.2

/-- The morphism of a fused pair. -/
noncomputable def fuseVec (l : Fusions T x y D U) :
    simpleObj T U ⟶ simpleObj T x ⊗ (simpleObj T y ⊗ simpleObj T D) :=
  splitting l.2.2 ≫ splitting l.2.1 ▷ simpleObj T D ≫
    (α_ (simpleObj T x) (simpleObj T y) (simpleObj T D)).hom

variable (T) in
/-- The gauge of a fusion against the edge: fused pairs into pairs, adjoint F-symbols. -/
noncomputable def gaugeAgainst (x y D U : M) :
    Matrix (Pairs T x y D U) (Fusions T x y D U) ℂ :=
  of fun r l => star (T.F x y D U l r)

/-- The gauge against the edge times its adjoint is the identity. -/
theorem gaugeAgainst_mul_conjTranspose (x y D U : M) :
    gaugeAgainst T x y D U * (gaugeAgainst T x y D U)ᴴ = 1 := by
  ext r r'
  simp only [Matrix.mul_apply, gaugeAgainst, conjTranspose_apply, of_apply, star_star,
    Matrix.one_apply]
  exact T.star_F_mul x y D U r r'

/-- The adjoint of the gauge against the edge times the gauge is the identity. -/
theorem conjTranspose_mul_gaugeAgainst (x y D U : M) :
    (gaugeAgainst T x y D U)ᴴ * gaugeAgainst T x y D U = 1 := by
  ext l l'
  simp only [Matrix.mul_apply, gaugeAgainst, conjTranspose_apply, of_apply, star_star,
    Matrix.one_apply]
  exact T.F_mul_star x y D U l l'

/-- A fused pair in pairs. -/
theorem fuseVec_eq (l : Fusions T x y D U) :
    fuseVec l = ∑ r, (gaugeAgainst T x y D U)ᴴ l r • pairVec r := by
  simp only [gaugeAgainst, conjTranspose_apply, of_apply, star_star]
  exact SplittingVertex.splitting_assoc l.2.1 l.2.2

/-- A pair in fused pairs. -/
theorem pairVec_eq_against (r : Pairs T x y D U) :
    pairVec r = ∑ l, gaugeAgainst T x y D U r l • fuseVec l :=
  SplittingVertex.splitting_assoc_inv r.2.1 r.2.2

variable (B : T.Braiding)

/-- The exchange of the two strings of a fused pair. -/
noncomputable def crossBlock (o : Bool) (x y D U : M) :
    Matrix (Fusions T x y D U) (Fusions T y x D U) ℂ :=
  blockDiagonal' fun w => B.exchangeMatrix o x y w ⊗ₖ (1 : Matrix (T.V w D U) (T.V w D U) ℂ)

/-- Crossing in one sense and then in the other is the identity. -/
theorem crossBlock_mul_not (o : Bool) (x y D U : M) :
    crossBlock B o x y D U * crossBlock B (!o) y x D U = 1 := by
  rw [crossBlock, crossBlock, ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, B.exchangeMatrix_mul_not, Matrix.one_mul, one_kronecker_one]
  exact blockDiagonal'_one

/-- The adjoint of a crossing is the crossing in the other sense. -/
theorem conjTranspose_crossBlock (o : Bool) (x y D U : M) :
    (crossBlock B o x y D U)ᴴ = crossBlock B (!o) y x D U := by
  rw [crossBlock, crossBlock, blockDiagonal'_conjTranspose]
  simp [conjTranspose_kronecker, B.conjTranspose_exchangeMatrix]

/-- The exchange gauge: a pair passed, as pairs in the other order. -/
noncomputable def exchangeGauge (o : Bool) (t s D U : M) :
    Matrix (Pairs T t s D U) (Pairs T s t D U) ℂ :=
  gaugeAgainst T t s D U * crossBlock B o t s D U * (gaugeAgainst T s t D U)ᴴ

/-- The gauge of a fusion along the edge on the sheet `o`: fused pairs `t s`, passed, into pairs
`s t`. -/
noncomputable def gaugeAlong (o : Bool) (s t D U : M) :
    Matrix (Pairs T s t D U) (Fusions T t s D U) ℂ :=
  gaugeAgainst T s t D U * crossBlock B o s t D U

/-- The gauge along the edge times its adjoint is the identity. -/
theorem gaugeAlong_mul_conjTranspose (o : Bool) (s t D U : M) :
    gaugeAlong B o s t D U * (gaugeAlong B o s t D U)ᴴ = 1 := by
  rw [gaugeAlong, conjTranspose_mul, conjTranspose_crossBlock, Matrix.mul_assoc,
    ← Matrix.mul_assoc (crossBlock B o s t D U), crossBlock_mul_not, Matrix.one_mul,
    gaugeAgainst_mul_conjTranspose]

/-- The adjoint of the gauge along the edge times the gauge is the identity. -/
theorem conjTranspose_mul_gaugeAlong (o : Bool) (s t D U : M) :
    (gaugeAlong B o s t D U)ᴴ * gaugeAlong B o s t D U = 1 := by
  rw [gaugeAlong, conjTranspose_mul, conjTranspose_crossBlock, Matrix.mul_assoc,
    ← Matrix.mul_assoc (gaugeAgainst T s t D U)ᴴ, conjTranspose_mul_gaugeAgainst, Matrix.one_mul]
  simpa using crossBlock_mul_not B (!o) t s D U

/-- The exchange gauge times its adjoint is the identity. -/
theorem exchangeGauge_mul_conjTranspose (o : Bool) (t s D U : M) :
    exchangeGauge B o t s D U * (exchangeGauge B o t s D U)ᴴ = 1 := by
  simp only [exchangeGauge, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gaugeAgainst T s t D U)ᴴ, conjTranspose_mul_gaugeAgainst, Matrix.one_mul,
    conjTranspose_crossBlock, ← Matrix.mul_assoc (crossBlock B o t s D U), crossBlock_mul_not,
    Matrix.one_mul, gaugeAgainst_mul_conjTranspose]

/-- The adjoint exchange gauge is that of the other sense and the other order. -/
theorem conjTranspose_exchangeGauge (o : Bool) (t s D U : M) :
    (exchangeGauge B o t s D U)ᴴ = exchangeGauge B (!o) s t D U := by
  simp only [exchangeGauge, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_crossBlock, Matrix.mul_assoc]

/-- A fused pair, passed. -/
theorem fuseVec_comp_pass (o : Bool) (l : Fusions T x y D U) :
    letI := B.braidedCategory
    fuseVec l ≫ (pass o (simpleObj T x) (simpleObj T y) (simpleObj T D)).hom =
      ∑ l', crossBlock B o x y D U l l' • fuseVec l' := by
  let _ := B.braidedCategory
  obtain ⟨w, al, i⟩ := l
  simp only [fuseVec, pass, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, B.crossing_hom]
  refine (congrArg (fun f => splitting i ≫ f ▷ simpleObj T D ≫ (α_ _ _ _).hom)
    (Braiding.splitting_comp_exchange _ al)).trans ?_
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single w, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun al' _ => ?_
    rw [Fintype.sum_eq_single i]
    · simp [crossBlock]
    · intro i' hi
      simp [crossBlock, Matrix.one_apply_ne hi.symm]
  · intro w' hw
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hw.symm]

/-- A pair, passed: the exchange gauge. -/
theorem pairVec_comp_pass (o : Bool) (r : Pairs T x y D U) :
    letI := B.braidedCategory
    pairVec r ≫ (pass o (simpleObj T x) (simpleObj T y) (simpleObj T D)).hom =
      ∑ r', exchangeGauge B o x y D U r r' • pairVec r' := by
  let _ := B.braidedCategory
  rw [pairVec_eq_against r, Preadditive.sum_comp]
  refine (Finset.sum_congr rfl fun l _ => (Linear.smul_comp _ _ _ _ _ _).trans
    (congrArg (gaugeAgainst T x y D U r l • ·) (fuseVec_comp_pass B o l))).trans ?_
  simp only [fuseVec_eq, Finset.smul_sum, smul_smul, exchangeGauge, Matrix.mul_apply,
    Finset.sum_mul, Finset.sum_smul]
  refine ((Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- A pair in passed fused pairs: the gauge along the edge. -/
theorem pairVec_eq_along (o : Bool) {s t : M} (r : Pairs T s t D U) :
    letI := B.braidedCategory
    pairVec r = ∑ l : Fusions T t s D U, gaugeAlong B o s t D U r l •
      (fuseVec l ≫ (pass (!o) (simpleObj T t) (simpleObj T s) (simpleObj T D)).hom) := by
  let _ := B.braidedCategory
  simp only [fuseVec_comp_pass B (!o), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, gaugeAlong, Matrix.mul_assoc,
    crossBlock_mul_not, Matrix.mul_one]
  exact pairVec_eq_against r

/-! ### The vacuum component -/

variable {s t : M}

/-- The vacuum component of the gauge against the edge is a conjugate bend. -/
theorem gaugeAgainst_vacuum (q : T.V t s T.one) {X : M} (j : T.V t X U) (k : T.V s U X) :
    gaugeAgainst T t s U U ⟨X, j, k⟩ ⟨T.one, q, T.unitR U⟩ = star (T.bendLeft q U X k j) :=
  rfl

/-- Summed over the inner junction, the vacuum component is `d_X / (d_s d_U)` on the diagonal. -/
theorem sum_gaugeAgainst_vacuum_inner (q : T.V t s T.one) {X : M} (j j₀ : T.V t X U) :
    ∑ k : T.V s U X, gaugeAgainst T t s U U ⟨X, j, k⟩ ⟨T.one, q, T.unitR U⟩ *
        star (gaugeAgainst T t s U U ⟨X, j₀, k⟩ ⟨T.one, q, T.unitR U⟩) =
      if j = j₀ then ((T.qdim X / (T.qdim s * T.qdim U) : ℝ) : ℂ) else 0 := by
  have h := congrFun (congrFun (T.conjTranspose_mul_bendLeft q U X) j) j₀
  simpa [Matrix.mul_apply, gaugeAgainst_vacuum, Matrix.one_apply] using h

/-- Summed over the outer junction, the vacuum component is `d_X / (d_s d_U)` on the diagonal. -/
theorem sum_gaugeAgainst_vacuum_outer (q : T.V t s T.one) {X : M} (k k₀ : T.V s U X) :
    ∑ j : T.V t X U, gaugeAgainst T t s U U ⟨X, j, k⟩ ⟨T.one, q, T.unitR U⟩ *
        star (gaugeAgainst T t s U U ⟨X, j, k₀⟩ ⟨T.one, q, T.unitR U⟩) =
      if k = k₀ then ((T.qdim X / (T.qdim s * T.qdim U) : ℝ) : ℂ) else 0 := by
  have h := congrArg star (congrFun (congrFun (T.bendLeft_mul_conjTranspose q U X) k) k₀)
  simpa [Matrix.mul_apply, gaugeAgainst_vacuum, Matrix.one_apply, apply_ite, mul_comm] using h

/-- The vacuum component of the gauge along the edge is a phase times a conjugate bend. -/
theorem gaugeAlong_vacuum (o : Bool) (q : T.V t s T.one) (q' : T.V s t T.one) {X : M}
    (j : T.V s X U) (k : T.V t U X) :
    gaugeAlong B o s t U U ⟨X, j, k⟩ ⟨T.one, q, T.unitR U⟩ =
      B.exchangeMatrix o s t T.one q' q * star (T.bendLeft q' U X k j) := by
  have := T.subsingleton_V_one s t
  rw [gaugeAlong, Matrix.mul_apply, Fintype.sum_eq_single ⟨T.one, q', T.unitR U⟩,
    gaugeAgainst_vacuum, mul_comm]
  · simp [crossBlock]
  · rintro ⟨w, al, i⟩ hl
    by_cases hw : w = T.one
    · subst hw
      obtain rfl := Subsingleton.elim al q'
      exact absurd (by rw [T.unitR_unique U i]) hl
    · simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hw]

/-- The phase of the vacuum component along the edge has absolute value one. -/
theorem norm_exchangeMatrix_one (o : Bool) (q : T.V t s T.one) (q' : T.V s t T.one) :
    ‖B.exchangeMatrix o s t T.one q' q‖ = 1 := by
  cases o
  · exact (norm_star _).trans (B.norm_R_one q q')
  · exact B.norm_R_one q' q

/-! ### Bending -/

variable {s' t' : M} (qs : T.V s' s T.one) (qt : T.V t' t T.one)

/-- Bending the fusion of two strings: from `V t s w` to `V s' t' v`. -/
noncomputable def fusionBend {w v : M} (qw : T.V v w T.one) :
    Matrix (T.V t s w) (T.V s' t' v) ℂ :=
  T.junctionLeft qt s w * (T.vacuumMove (y := t') qw qs)ᴴ

/-- The bending of a fusion times its adjoint is the identity. -/
theorem fusionBend_mul_conjTranspose {w v : M} (qw : T.V v w T.one) :
    fusionBend qs qt qw * (fusionBend qs qt qw)ᴴ = 1 := by
  rw [fusionBend, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (T.vacuumMove (y := t') qw qs)ᴴ, T.conjTranspose_mul_vacuumMove,
    Matrix.one_mul, T.junctionLeft_mul_conjTranspose]

/-- Bending a fusion carries the exchange, conjugated, to the exchange of the other sense. -/
theorem map_star_R_mul_fusionBend {w v : M} (qw : T.V v w T.one) :
    (B.R t s w).map star * fusionBend qt qs qw = fusionBend qs qt qw * (B.R t' s' v)ᴴ := by
  obtain rfl := T.eq_dual_of_V_one_left qs
  set ps := T.cup s
  set θs := T.topologicalSpin B s
  set θt := T.topologicalSpin B t
  set θw := T.topologicalSpin B w
  set us := T.F s (T.dual s) s s ⟨T.one, ps, T.unitR s⟩ ⟨T.one, T.unitL s, qs⟩
  set κ := (T.qdim s : ℂ) * us
  set Jr := T.junctionRight qs t w
  set Vt := T.vacuumMove (y := T.dual s) qw qt
  set Vs := T.vacuumMove (y := t') qw qs
  set Vp := T.vacuumMove (y := w) ps qt
  set ρ := B.R (T.dual s) s T.one qs ps
  -- the left bend through the right bend of the other string
  have hJl : T.junctionLeft qt s w = κ • (Jr * Vpᴴ) := by
    have hs := T.qdim_pos s
    have ht := T.qdim_pos t
    have hw := T.qdim_pos w
    have h2 : ((T.qdim t / (T.qdim w * T.qdim s) : ℝ) : ℂ) • (T.bendRight ps t w).map star =
        us • (T.bendRight qs w t)ᴴ := by
      have h := congrArg (· * (T.bendRight qs w t)ᴴ)
        (T.map_star_bendRight_mul (a := t) (c := w) ps qs)
      simp only [Matrix.mul_assoc, T.bendRight_mul_conjTranspose, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul] at h
      rwa [qdim_dual] at h
    have hn : ((T.qdim t / (T.qdim w * T.qdim s) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    refine smul_right_injective _ hn ?_
    change ((T.qdim t / (T.qdim w * T.qdim s) : ℝ) : ℂ) • _ = _
    rw [junctionLeft, T.bendLeft_eq qt ps, smul_comm, ← Matrix.smul_mul, h2, Matrix.smul_mul,
      smul_smul, show Jr = T.junctionRight qs t w from rfl, junctionRight, Matrix.smul_mul,
      smul_smul]
    change _ = ((T.qdim t / (T.qdim w * T.qdim s) : ℝ) : ℂ) • _
    rw [smul_smul]
    refine congrArg (· • _) ?_
    have hsc : Real.sqrt (T.qdim t * T.qdim s / T.qdim w) = T.qdim t / (T.qdim w * T.qdim s) *
        T.qdim s * Real.sqrt (T.qdim s * T.qdim w / T.qdim t) := by
      rw [eq_comm, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
    rw [hsc]
    simp only [κ, Complex.ofReal_mul]
    ring
  -- the hexagon
  have hhex : B.R (T.dual s) t' v * Vt * B.R (T.dual s) w t = ρ • (Vs * Vp) :=
    B.R_mul_vacuumMove_mul_R qw qt qs ps
  have hρ : ρ * θs = star κ := by
    have h := B.topologicalSpin_mul_R qs ps
    rw [B.topologicalSpin_dual, T.qdim_dual, T.zigzag_star ps qs] at h
    simp only [κ, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm]
    exact h
  have hκ : κ * star κ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_mul, Complex.norm_real,
      T.norm_zigzag ps qs, Real.norm_of_nonneg (T.qdim_pos s).le,
      mul_inv_cancel₀ (T.qdim_pos s).ne']
    norm_num
  have hθs : θs ≠ 0 := B.topologicalSpin_ne_zero s
  have hθt : θt ≠ 0 := B.topologicalSpin_ne_zero t
  have hθw : θw ≠ 0 := B.topologicalSpin_ne_zero w
  have hθ' : T.topologicalSpin B (T.dual s) = θs := B.topologicalSpin_dual s
  have hθv : T.topologicalSpin B v = θw := topologicalSpin_eq_of_V_one B qw
  have hθt' : T.topologicalSpin B t' = θt := topologicalSpin_eq_of_V_one B qt
  -- left-hand side
  have hL : (B.R t s w).map star * fusionBend qt qs qw =
      (θs * (θt / (θw * θs))) • (Jr * ((B.R (T.dual s) w t)ᴴ * Vtᴴ)) := by
    have h := map_star_R_mul_junctionLeft B qs t w
    have h' : (B.R t s w).map star * T.junctionLeft qs t w =
        θs • (T.junctionRight qs t w * B.R w (T.dual s) t) := by
      rw [← h, smul_smul, mul_comm θs, B.star_topologicalSpin_mul, one_smul]
    have hR : B.R w (T.dual s) t = (θt / (θw * θs)) • (B.R (T.dual s) w t)ᴴ := by
      have h := B.exchangeMatrix_eq_monodromy_smul true w (T.dual s) t
      simp only [Braiding.monodromy, cond_true, Bool.not_true, hθ'] at h
      exact h
    rw [fusionBend, ← Matrix.mul_assoc, h', hR]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rfl
  -- right-hand side
  have hVV : Vs * Vp = ρ⁻¹ • (B.R (T.dual s) t' v * Vt * B.R (T.dual s) w t) := by
    rw [hhex, smul_smul, inv_mul_cancel₀ ?_, one_smul]
    exact norm_ne_zero_iff.mp (by rw [B.norm_R_one]; exact one_ne_zero)
  have hR2 : fusionBend qs qt qw * B.R (T.dual s) t' v =
      star θs • (Jr * ((B.R (T.dual s) w t)ᴴ * Vtᴴ)) := by
    have h1 : κ * star ρ⁻¹ = star θs := by
      have hρ0 : star ρ ≠ 0 :=
        star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [B.norm_R_one]; exact one_ne_zero))
      have h := congrArg star hρ
      rw [star_star, star_mul'] at h
      rw [star_inv₀, ← div_eq_mul_inv, div_eq_iff hρ0, mul_comm]
      exact h.symm
    calc fusionBend qs qt qw * B.R (T.dual s) t' v
        = κ • (Jr * (Vs * Vp)ᴴ * B.R (T.dual s) t' v) := by
          rw [fusionBend, hJl, conjTranspose_mul]
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
          rfl
      _ = _ := by
          rw [hVV, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
            B.conjTranspose_mul_R, Matrix.mul_one, h1]
  have hR3 : (B.R t' (T.dual s) v)ᴴ =
      star (θw / (θt * θs)) • B.R (T.dual s) t' v := by
    rw [B.conjTranspose_R, hθ', hθv, hθt']
  rw [hL, hR3, Matrix.mul_smul, hR2, smul_smul]
  refine congrArg (· • _) ?_
  rw [← star_mul', Complex.star_def, ← Complex.inv_eq_conj]
  · field_simp
  · rw [norm_mul, norm_div, norm_mul, B.norm_topologicalSpin, B.norm_topologicalSpin,
      B.norm_topologicalSpin]
    norm_num

/-- The same in either sense. -/
theorem exchangeMatrix_map_star_mul_fusionBend (o : Bool) {w v : M} (qw : T.V v w T.one) :
    (B.exchangeMatrix o t s w).map star * fusionBend qt qs qw =
      fusionBend qs qt qw * B.exchangeMatrix (!o) s' t' v := by
  cases o
  · obtain ⟨B', hR, -⟩ := B.exists_reversed
    have h := map_star_R_mul_fusionBend B' qs qt qw
    rw [hR, hR, conjTranspose_conjTranspose] at h
    exact h
  · exact map_star_R_mul_fusionBend B qs qt qw

/-- Bending a pair: to the dual strings on the reversed edge, the other one outer. -/
noncomputable def pairBend (D U : M) : Matrix (Pairs T t s D U) (Pairs T s' t' U D) ℂ :=
  blockDiagonal' fun X => of fun jk jk' : _ × _ =>
    T.junctionLeft qt X U jk.1 jk'.2 * T.junctionLeft qs D X jk.2 jk'.1

/-- Bending a fused pair. -/
noncomputable def fusionsBend (D U : M) : Matrix (Fusions T t s D U) (Fusions T s' t' U D) ℂ :=
  of fun l l' => ∑ q : T.V l'.1 l.1 T.one,
    fusionBend qs qt q l.2.1 l'.2.1 * T.junctionLeft q D U l.2.2 l'.2.2

/-- The F-symbols with both junctions bent. -/
theorem sum_star_F_mul_bendLeft_bendLeft {w v X : M} (qw : T.V v w T.one) (al : T.V t s w)
    (i : T.V w D U) (j' : T.V s' X D) (k' : T.V t' U X) :
    ∑ j, ∑ k, star (T.F t s D U ⟨w, al, i⟩ ⟨X, j, k⟩) *
        (T.bendLeft qt X U j k' * T.bendLeft qs D X k j') =
      ∑ a, ∑ g, (T.bendLeft qt s w * (T.vacuumMove (y := t') qw qs)ᴴ) al a *
        T.bendLeft qw D U i g * T.F s' t' U D ⟨v, a, g⟩ ⟨X, j', k'⟩ := by
  classical
  let S : T.V t' w s → ℂ := fun η =>
    ∑ k, T.bendLeft qs D X k j' * T.F t' w D X ⟨s, η, k⟩ ⟨U, k', i⟩
  let G : T.V s' t' v → ℂ := fun a =>
    ∑ g, T.bendLeft qw D U i g * T.F s' t' U D ⟨v, a, g⟩ ⟨X, j', k'⟩
  have hG : ∀ a, G a = ∑ η, T.vacuumMove (y := t') qw qs a η * S η := by
    intro a
    have key := T.pentagon s' t' w D D v T.one X U a qw (T.unitR D) j' k' i
    have := T.subsingleton_V_one s' s
    rw [Fintype.sum_eq_single s, Fintype.sum_subsingleton _ qs] at key
    · refine key.trans (Finset.sum_congr rfl fun η _ => ?_)
      simp only [S, Finset.mul_sum, vacuumMove, bendLeft, of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    · intro r hr
      have : IsEmpty (T.V s' r T.one) := ⟨fun h => hr (T.eq_of_V_one h qs)⟩
      exact Fintype.sum_empty _
  have hS : ∀ η, S η = ∑ a, star (T.vacuumMove (y := t') qw qs a η) * G a := by
    intro η
    simp only [hG, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have hu : ∀ η', ∑ a, star (T.vacuumMove (y := t') qw qs a η) *
        T.vacuumMove (y := t') qw qs a η' = if η = η' then (1 : ℂ) else 0 := fun η' => by
      have h := congrFun (congrFun (T.conjTranspose_mul_vacuumMove (y := t') qw qs) η) η'
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  calc ∑ j, ∑ k, star (T.F t s D U ⟨w, al, i⟩ ⟨X, j, k⟩) *
        (T.bendLeft qt X U j k' * T.bendLeft qs D X k j')
      = ∑ k, T.bendLeft qs D X k j' * ∑ η, T.bendLeft qt s w al η *
          T.F t' w D X ⟨s, η, k⟩ ⟨U, k', i⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← T.sum_star_F_mul_bendLeft qt k al i k', Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ η, T.bendLeft qt s w al η * S η := by
        simp only [S, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ a, (T.bendLeft qt s w * (T.vacuumMove (y := t') qw qs)ᴴ) al a * G a := by
        simp only [hS, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul,
          ← mul_assoc]
        exact Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [G, Finset.mul_sum, mul_assoc]

/-- Bending carries the gauge against the edge to itself. -/
theorem gaugeAgainst_transpose_mul_pairBend (D U : M) :
    (gaugeAgainst T t s D U)ᵀ * pairBend qs qt D U =
      fusionsBend qs qt D U * (gaugeAgainst T s' t' U D)ᴴ := by
  classical
  ext ⟨w, al, i⟩ ⟨X, j', k'⟩
  simp only [Matrix.mul_apply, transpose_apply, conjTranspose_apply, gaugeAgainst, of_apply,
    star_star]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single X, Fintype.sum_prod_type]
  swap
  · intro X' hX
    exact Finset.sum_eq_zero fun z _ => by simp [pairBend, blockDiagonal'_apply_ne _ _ _ hX]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (T.dual w)]
  swap
  · intro v hv
    have : IsEmpty (T.V v w T.one) := ⟨fun q => hv (T.eq_dual_of_V_one_left q)⟩
    exact Finset.sum_eq_zero fun z _ => by simp [fusionsBend]
  set qw := T.cupRev w
  have := T.subsingleton_V_one (T.dual w) w
  have hsc : (Real.sqrt (T.qdim t * T.qdim X / T.qdim U) : ℂ) *
      (Real.sqrt (T.qdim s * T.qdim D / T.qdim X) : ℂ) =
      (Real.sqrt (T.qdim t * T.qdim s / T.qdim w) : ℂ) *
        (Real.sqrt (T.qdim w * T.qdim D / T.qdim U) : ℂ) := by
    have := T.qdim_pos t
    have := T.qdim_pos s
    have := T.qdim_pos w
    have := T.qdim_pos D
    have := T.qdim_pos U
    have := T.qdim_pos X
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  rw [Fintype.sum_prod_type]
  have key := congrArg (((Real.sqrt (T.qdim t * T.qdim X / T.qdim U) : ℂ) *
      (Real.sqrt (T.qdim s * T.qdim D / T.qdim X) : ℂ)) * ·)
    (sum_star_F_mul_bendLeft_bendLeft qs qt qw al i j' k')
  simp only [Finset.mul_sum] at key
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [pairBend, blockDiagonal'_apply_eq, of_apply, junctionLeft, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => ?_
    rw [hsc]
    simp only [fusionsBend, of_apply, Fintype.sum_subsingleton _ qw, fusionBend, junctionLeft,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The bending of fused pairs and the exchange of their strings. -/
theorem crossBlock_map_star_mul_fusionsBend (o : Bool) (D U : M) :
    (crossBlock B o t s D U).map star * fusionsBend qt qs D U =
      fusionsBend qs qt D U * crossBlock B (!o) s' t' U D := by
  classical
  ext ⟨w, al, i⟩ ⟨v, a, g⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma,
    Fintype.sum_eq_single w, Fintype.sum_eq_single v]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases hq : Nonempty (T.V v w T.one)
    · obtain ⟨q⟩ := hq
      have := T.subsingleton_V_one v w
      simp only [crossBlock, map_apply, blockDiagonal'_apply_eq, kronecker_apply, fusionsBend,
        of_apply, Fintype.sum_subsingleton _ q, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have h := congrFun (congrFun (exchangeMatrix_map_star_mul_fusionBend B qs qt o q) al) a
      simp only [Matrix.mul_apply, map_apply] at h
      simp only [← mul_assoc, ← Finset.sum_mul, h]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a' _ => by ring
    · have : IsEmpty (T.V v w T.one) := not_nonempty_iff.mp hq
      simp [fusionsBend]
  · intro v' hv
    exact Finset.sum_eq_zero fun z _ => by simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hv]
  · intro w' hw
    exact Finset.sum_eq_zero fun z _ => by simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hw.symm]

/-- Bending of pairs through the gauges. -/
theorem pairBend_eq (D U : M) :
    pairBend qs qt D U = (gaugeAgainst T t s D U).map star * fusionsBend qs qt D U *
      (gaugeAgainst T s' t' U D)ᴴ := by
  rw [Matrix.mul_assoc, ← gaugeAgainst_transpose_mul_pairBend, ← Matrix.mul_assoc]
  have h : (gaugeAgainst T t s D U).map star * (gaugeAgainst T t s D U)ᵀ = 1 := by
    have h := congrArg (fun X => X.map star) (gaugeAgainst_mul_conjTranspose (T := T) t s D U)
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrFun (congrFun h i) j
  rw [h, Matrix.one_mul]

/-- Entrywise conjugation is multiplicative. -/
private theorem map_star_mul' {m n p : Type*} [Fintype n] (A : Matrix m n ℂ) (A' : Matrix n p ℂ) :
    (A * A').map star = A.map star * A'.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

/-- Bending carries the exchange gauge, conjugated, to that of the other sense. -/
theorem exchangeGauge_map_star_mul_pairBend (o : Bool) (D U : M) :
    (exchangeGauge B o t s D U).map star * pairBend qt qs D U =
      pairBend qs qt D U * exchangeGauge B (!o) s' t' U D := by
  rw [exchangeGauge, map_star_mul', map_star_mul', Matrix.mul_assoc,
    show ((gaugeAgainst T s t D U)ᴴ).map star = (gaugeAgainst T s t D U)ᵀ by ext; simp,
    gaugeAgainst_transpose_mul_pairBend, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((crossBlock B o t s D U).map star),
    crossBlock_map_star_mul_fusionsBend, pairBend_eq]
  simp only [exchangeGauge, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gaugeAgainst T s' t' U D)ᴴ, conjTranspose_mul_gaugeAgainst,
    Matrix.one_mul]

/-- Bending carries the gauge along the edge to itself times the monodromy of the fused string. -/
theorem gaugeAlong_transpose_mul_pairBend (o : Bool) (D U : M) :
    (gaugeAlong B o s t D U)ᵀ * pairBend qt qs D U =
      diagonal (fun l : Fusions T t s D U => B.monodromy o t s l.1) *
        (fusionsBend qs qt D U * (gaugeAlong B o t' s' U D)ᴴ) := by
  have hC : (crossBlock B o s t D U)ᵀ = (crossBlock B (!o) t s D U).map star := by
    rw [← conjTranspose_crossBlock]
    ext
    simp
  rw [gaugeAlong, transpose_mul, Matrix.mul_assoc, gaugeAgainst_transpose_mul_pairBend, hC,
    ← Matrix.mul_assoc, crossBlock_map_star_mul_fusionsBend, Bool.not_not, gaugeAlong,
    conjTranspose_mul, conjTranspose_crossBlock]
  simp only [← Matrix.mul_assoc]
  refine congrArg (· * _) ?_
  ext ⟨w, al, i⟩ ⟨v, a, g⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l' _ => ?_
  obtain ⟨v', a', g'⟩ := l'
  rw [diagonal_mul]
  by_cases hv : v' = v
  · subst hv
    by_cases hq : Nonempty (T.V v' w T.one)
    · obtain ⟨q⟩ := hq
      simp only [crossBlock, blockDiagonal'_apply_eq, kronecker_apply]
      rw [B.exchangeMatrix_eq_monodromy_smul o, Matrix.smul_apply, smul_eq_mul]
      have hm : B.monodromy o s' t' v' = B.monodromy o t s w := by
        simp only [Braiding.monodromy, topologicalSpin_eq_of_V_one B qs,
          topologicalSpin_eq_of_V_one B qt, topologicalSpin_eq_of_V_one B q,
          mul_comm (T.topologicalSpin B s)]
      rw [hm]
      ring
    · have : IsEmpty (T.V v' w T.one) := not_nonempty_iff.mp hq
      simp [fusionsBend]
  · simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hv]

end BondPair

end FusionTheory
