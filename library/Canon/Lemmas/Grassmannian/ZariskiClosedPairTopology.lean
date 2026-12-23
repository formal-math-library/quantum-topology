/-
The classical topology of Zariski closed sets in a product of two complex Grassmannians.
-/
import Canon.Lemmas.Grassmannian.Projector
import Canon.Lemmas.RealAlgebraic.Homology
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Zariski closed sets of pairs of subspaces as real algebraic sets

The classical topology of a complex Grassmannian is that of the compact set of orthogonal
projectors.  A Zariski closed set in a product of two Grassmannians goes over to the common zero
set of finitely many real polynomials, so it is compact and has homology of finite type.

## Main results

* `Module.Grassmannian.exists_homeomorph_projectors`.
* `Module.Grassmannian.IsZariskiClosedPair.compactSpace`.
* `Module.Grassmannian.IsZariskiClosedPair.exists_isHomologyFinite`.
-/

open Module Matrix Set Topology AlgebraicTopology
open scoped ComplexOrder

set_option maxSynthPendingDepth 3

attribute [local instance] Module.Grassmannian.classicalTopology

namespace Module.Grassmannian

variable {V : Type} [AddCommGroup V] [Module ℂ V] {D a b c : ℕ} (B : Basis (Fin D) ℂ V)

/-- The projectors of trace `c`. -/
abbrev projectorSet (D c : ℕ) : Set (Matrix (Fin D) (Fin D) ℂ) :=
  {p | p * p = p ∧ pᴴ = p ∧ p.trace = c}

theorem isCompact_projectorSet (D c : ℕ) : IsCompact (projectorSet D c) := by
  have hclosed : IsClosed (projectorSet D c) :=
    (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id).inter
      ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
        (isClosed_eq continuous_id.matrix_trace continuous_const))
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) 1) hclosed fun p hp => ?_
  intro i _ k _
  have hsum : (p i i).re = ∑ j, ‖p i j‖ ^ 2 := by
    conv_lhs => rw [← hp.1, Matrix.mul_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : p j i = star (p i j) := by
      conv_lhs => rw [← hp.2.1]
      rfl
    rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle : ∀ j, ‖p i j‖ ^ 2 ≤ (p i i).re := fun j =>
    hsum ▸ Finset.single_le_sum (f := fun j => ‖p i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)
  rw [mem_closedBall_zero_iff]
  have h1 := (hle i).trans (Complex.re_le_norm _)
  have h2 : ‖p i i‖ ≤ 1 := by nlinarith [norm_nonneg (p i i)]
  have h3 := (hle k).trans ((Complex.re_le_norm _).trans h2)
  nlinarith [norm_nonneg (p i k)]

/-- The classical topology of a Grassmannian is that of its set of projectors. -/
theorem exists_homeomorph_projectors (c : ℕ) :
    ∃ e : Grassmannian ℂ V c ≃ₜ projectorSet D c,
      ∀ W, IsProjector B W (e W : Matrix (Fin D) (Fin D) ℂ) := by
  let : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ (Dual ℂ V)
  have : IsModuleTopology ℂ (Dual ℂ V) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℂ (Dual ℂ V)
  choose f hf hft using fun W : Grassmannian ℂ V c => exists_isProjector B W
  choose g hg using fun p : projectorSet D c =>
    exists_isProjector_of_trace_eq B p.2.1 p.2.2.1 p.2.2.2
  classical
  let : TopologicalSpace (Submodule ℂ V) :=
    .coinduced (fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
  have hfcont : Continuous f := by
    let F : Submodule ℂ V → Matrix (Fin D) (Fin D) ℂ := fun U =>
      if h : ∃ W : Grassmannian ℂ V c, W.toSubmodule = U then f h.choose else 0
    have hF : ∀ W, F W.toSubmodule = f W := fun W => by
      have h : ∃ W' : Grassmannian ℂ V c, W'.toSubmodule = W.toSubmodule := ⟨W, rfl⟩
      simp only [F, dif_pos h, show h.choose = W from Grassmannian.ext h.choose_spec]
    rw [← show F ∘ (fun W : Grassmannian ℂ V c => W.toSubmodule) = f from funext hF]
    refine Continuous.comp ?_ continuous_induced_dom
    rw [continuous_coinduced_dom]
    have hA : Continuous fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
        formsMatrix B φ.1 :=
      continuous_matrix fun i k =>
        (IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (R := ℂ) (B k))).comp
          ((continuous_apply i).comp continuous_subtype_val)
    have hW : ∀ φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ},
        ∃ W : Grassmannian ℂ V c, W.IsCoframe φ.1 := fun φ => by
      have h := exists_isCoframe_rowForms (B := B) (A := formsMatrix B φ.1)
        (by rw [rowForms_formsMatrix]; exact φ.2)
      rwa [rowForms_formsMatrix] at h
    have hdet : ∀ φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ},
        (formsMatrix B φ.1 * (formsMatrix B φ.1)ᴴ).det ≠ 0 := fun φ => by
      obtain ⟨W, hW⟩ := hW φ
      exact det_mul_conjTranspose_ne_zero (B := B) (W := W) (by rwa [rowForms_formsMatrix])
    have heq : (fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
        F (⨅ i, LinearMap.ker (φ.1 i))) = fun φ => projector (formsMatrix B φ.1) := funext fun φ => by
      obtain ⟨W, hW⟩ := hW φ
      rw [show (⨅ i, LinearMap.ker (φ.1 i)) = W.toSubmodule from hW, hF]
      exact (hf W).unique (isProjector_projector (by rwa [rowForms_formsMatrix]))
    show Continuous fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
      F (⨅ i, LinearMap.ker (φ.1 i))
    rw [heq]
    simp only [projector, Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hA.matrix_conjTranspose.matrix_mul
      (((hA.matrix_mul hA.matrix_conjTranspose).matrix_det.inv₀ hdet).smul
        (hA.matrix_mul hA.matrix_conjTranspose).matrix_adjugate)).matrix_mul hA
  have hgcont : Continuous g := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p => ?_)
    obtain ⟨I, -, hI⟩ := (hg p).exists_rows
    let U : Set (projectorSet D c) := {q | ((q.1).submatrix I I).det ≠ 0}
    have hU : IsOpen U :=
      isOpen_ne_fun (continuous_subtype_val.matrix_submatrix I I).matrix_det continuous_const
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hI)
    rw [continuousOn_iff_continuous_domRestrict]
    have hco : ∀ q : U, (g q.1).IsCoframe (rowForms B (q.1.1.submatrix I id)) := fun q =>
      (hg q.1).isCoframe_rows q.2
    have hrows : Continuous fun q : U =>
        (⟨rowForms B (q.1.1.submatrix I id), (hco q).linearIndependent⟩ :
          {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ}) :=
      Continuous.subtype_mk (continuous_pi fun i =>
        (IsModuleTopology.continuous_of_linearMap (B.constr ℂ (M' := ℂ)).toLinearMap).comp
          ((continuous_apply i).comp
            ((continuous_subtype_val.comp (continuous_subtype_val (p := (· ∈ U)))).matrix_submatrix
              I id))) _
    rw [show (U.domRestrict ((fun W : Grassmannian ℂ V c => W.toSubmodule) ∘ g)) =
      fun q : U => ⨅ i, LinearMap.ker (rowForms B (q.1.1.submatrix I id) i) from
        funext fun q => (hco q).symm]
    have hπ : Continuous fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
        ⨅ i, LinearMap.ker (φ.1 i) := continuous_coinduced_rng
    have hcomp := Continuous.comp (g := fun φ : {φ : Fin c → Dual ℂ V //
      LinearIndependent ℂ φ} => ⨅ i, LinearMap.ker (φ.1 i)) hπ hrows
    exact hcomp
  exact ⟨{
    toFun := fun W => ⟨f W, (hf W).1, (hf W).2.1, hft W⟩
    invFun := g
    left_inv := fun W => (hg _).injective (hf W)
    right_inv := fun p => Subtype.ext ((hf _).unique (hg p))
    continuous_toFun := hfcont.subtype_mk _
    continuous_invFun := hgcont }, hf⟩

open MvPolynomial in
/-- The real zero set of complex polynomials is the zero set of finitely many real ones. -/
theorem exists_finset_zeroSet {n : ℕ} (K : Set (MvPolynomial (Fin n) ℂ)) :
    ∃ P : Finset (MvPolynomial (Fin n) ℝ),
      {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} =
        {x | ∀ Q ∈ K, eval (fun k => (x k : ℂ)) Q = 0} := by
  let part : (ℂ →+ ℝ) → MvPolynomial (Fin n) ℂ → MvPolynomial (Fin n) ℝ := fun π Q =>
    ∑ d ∈ Q.support, monomial d (π (Q.coeff d))
  have hpart : ∀ (Q : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ),
      eval x (part Complex.reAddGroupHom Q) = (eval (fun k => (x k : ℂ)) Q).re ∧
      eval x (part Complex.imAddGroupHom Q) = (eval (fun k => (x k : ℂ)) Q).im := by
    intro Q x
    have hsum : eval (fun k => (x k : ℂ)) Q = ∑ d ∈ Q.support,
        Q.coeff d * ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ) := by
      rw [eval_eq]
      exact Finset.sum_congr rfl fun d _ => by push_cast; rfl
    constructor
    · rw [hsum, Complex.re_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [eval_monomial, Complex.re_mul_ofReal]
      rfl
    · rw [hsum, Complex.im_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [eval_monomial, Complex.im_mul_ofReal]
      rfl
  let T := part Complex.reAddGroupHom '' K ∪ part Complex.imAddGroupHom '' K
  obtain ⟨P, hP⟩ := IsNoetherian.noetherian (Ideal.span T)
  refine ⟨P, Set.ext fun x => ?_⟩
  have hker : ∀ S : Set (MvPolynomial (Fin n) ℝ),
      (∀ p ∈ S, eval x p = 0) ↔ Ideal.span S ≤ RingHom.ker (eval x) := fun S =>
    (Ideal.span_le (I := RingHom.ker (eval x))).symm
  simp only [mem_ofPred_eq]
  rw [show (∀ p ∈ P, eval x p = 0) ↔ Ideal.span (P : Set _) ≤ RingHom.ker (eval x) from
    hker P, show Ideal.span (P : Set (MvPolynomial (Fin n) ℝ)) = Ideal.span T from hP, ← hker T]
  constructor
  · intro h Q hQ
    refine Complex.ext ?_ ?_
    · rw [← (hpart Q x).1, h _ (Or.inl ⟨Q, hQ, rfl⟩), Complex.zero_re]
    · rw [← (hpart Q x).2, h _ (Or.inr ⟨Q, hQ, rfl⟩), Complex.zero_im]
  · rintro h p (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩)
    · rw [(hpart Q x).1, h Q hQ, Complex.zero_re]
    · rw [(hpart Q x).2, h Q hQ, Complex.zero_im]

open MvPolynomial in
/-- A Zariski closed set of pairs is homeomorphic to a compact real algebraic set. -/
theorem IsZariskiClosedPair.exists_homeomorph_zeroSet
    {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hS : IsZariskiClosedPair S)
    (B : Basis (Fin D) ℂ V) :
    ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)),
      IsCompact {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} ∧
        Nonempty (S ≃ₜ {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0}) := by
  obtain ⟨ea, hea⟩ := exists_homeomorph_projectors B a
  obtain ⟨eb, heb⟩ := exists_homeomorph_projectors B b
  have := isCompact_iff_compactSpace.1 (isCompact_projectorSet D a)
  have := isCompact_iff_compactSpace.1 (isCompact_projectorSet D b)
  have : CompactSpace (Grassmannian ℂ V a) := ea.symm.compactSpace
  have : CompactSpace (Grassmannian ℂ V b) := eb.symm.compactSpace
  obtain ⟨K₀, hK₀⟩ := hS
  -- real coordinates of a pair of matrices
  let ι := (Fin D × Fin D × Bool) ⊕ (Fin D × Fin D × Bool)
  let n := Fintype.card ι
  let κ : ι ≃ Fin n := Fintype.equivFin ι
  let entry : Matrix (Fin D) (Fin D) ℂ → Fin D × Fin D × Bool → ℝ := fun p t =>
    if t.2.2 then (p t.1 t.2.1).im else (p t.1 t.2.1).re
  let F : Grassmannian ℂ V a × Grassmannian ℂ V b → Fin n → ℝ := fun W k =>
    Sum.elim (entry (ea W.1).1) (entry (eb W.2).1) (κ.symm k)
  have hentry : ∀ t, Continuous fun p : Matrix (Fin D) (Fin D) ℂ => entry p t := fun t => by
    rcases t with ⟨i, k, _ | _⟩
    · exact Complex.continuous_re.comp (continuous_id.matrix_elem i k)
    · exact Complex.continuous_im.comp (continuous_id.matrix_elem i k)
  have hF : Continuous F := continuous_pi fun k => by
    rcases hk : κ.symm k with t | t
    · simp only [F, hk, Sum.elim_inl]
      exact (hentry t).comp (continuous_subtype_val.comp (ea.continuous.comp continuous_fst))
    · simp only [F, hk, Sum.elim_inr]
      exact (hentry t).comp (continuous_subtype_val.comp (eb.continuous.comp continuous_snd))
  -- generic matrices
  let gen : (Fin D × Fin D × Bool → ι) → Matrix (Fin D) (Fin D) (MvPolynomial (Fin n) ℂ) := fun s =>
    Matrix.of fun i k => X (κ (s (i, k, false))) + C Complex.I * X (κ (s (i, k, true)))
  let genH : (Fin D × Fin D × Bool → ι) → Matrix (Fin D) (Fin D) (MvPolynomial (Fin n) ℂ) := fun s =>
    Matrix.of fun i k => X (κ (s (k, i, false))) - C Complex.I * X (κ (s (k, i, true)))
  let ev : (Fin n → ℝ) → MvPolynomial (Fin n) ℂ →+* ℂ := fun x => eval fun k => (x k : ℂ)
  let dec : (Fin n → ℝ) → (Fin D × Fin D × Bool → ι) → Matrix (Fin D) (Fin D) ℂ := fun x s =>
    Matrix.of fun i k => (x (κ (s (i, k, false))) : ℂ) + Complex.I * x (κ (s (i, k, true)))
  have hgen : ∀ x s i k, ev x (gen s i k) = dec x s i k := fun x s i k => by
    simp [ev, gen, dec]
  have hgenH : ∀ x s i k, ev x (genH s i k) = (dec x s)ᴴ i k := fun x s i k => by
    simp [ev, genH, dec, Matrix.conjTranspose_apply, sub_eq_add_neg]
  have hgenM : ∀ x s, (gen s).map (ev x) = dec x s := fun x s => Matrix.ext (hgen x s)
  have hdecF : ∀ W, dec (F W) Sum.inl = (ea W.1).1 ∧ dec (F W) Sum.inr = (eb W.2).1 := fun W => by
    constructor <;> ext i k <;> simp [dec, F, entry, Complex.ext_iff]
  -- Plücker coordinates of rows
  let minor : ∀ {c : ℕ}, (Fin D × Fin D × Bool → ι) → (Fin c → Fin D) → (Fin c → V) → MvPolynomial (Fin n) ℂ :=
    fun {c} s I v => (Matrix.of fun i j => ∑ k, gen s (I i) k * C (B.equivFun (v j) k)).det
  have hminor : ∀ x {c : ℕ} s (I : Fin c → Fin D) (v : Fin c → V), ev x (minor s I v) =
      pluckerCoord (rowForms B ((dec x s).submatrix I id)) v := fun x c s I v => by
    rw [RingHom.map_det, pluckerCoord]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
      rowForms_apply, map_sum]
    simp only [map_mul, hgen, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Finset.sum_congr rfl fun k _ => by simp [ev]
  let pull : (Fin a → Fin D) → (Fin b → Fin D) →
      MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ → MvPolynomial (Fin n) ℂ := fun I J π =>
    bind₁ (Sum.elim (minor Sum.inl I) (minor Sum.inr J)) π *
      ((gen Sum.inl).submatrix I I).det * ((gen Sum.inr).submatrix J J).det
  have hpull : ∀ x I J π, ev x (pull I J π) =
      eval (pairCoord (rowForms B ((dec x Sum.inl).submatrix I id))
        (rowForms B ((dec x Sum.inr).submatrix J id))) π *
      ((dec x Sum.inl).submatrix I I).det * ((dec x Sum.inr).submatrix J J).det := by
    intro x I J π
    simp only [pull, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
      hgenM]
    congr 2
    simp only [ev, MvPolynomial.eval, eval₂Hom_bind₁]
    rw [show (fun i => eval₂Hom (RingHom.id ℂ) (fun k => (x k : ℂ))
        (Sum.elim (minor Sum.inl I) (minor Sum.inr J) i)) = pairCoord
          (rowForms B ((dec x Sum.inl).submatrix I id))
          (rowForms B ((dec x Sum.inr).submatrix J id)) from funext fun t => ?_]
    rcases t with v | w
    · exact hminor x Sum.inl I v
    · exact hminor x Sum.inr J w
  let eqns : (Fin D × Fin D × Bool → ι) → ℕ → Set (MvPolynomial (Fin n) ℂ) := fun s c =>
    (range fun t : Fin D × Fin D => (gen s * gen s) t.1 t.2 - gen s t.1 t.2) ∪
      (range fun t : Fin D × Fin D => genH s t.1 t.2 - gen s t.1 t.2) ∪
      {(gen s).trace - C (c : ℂ)}
  have heqns : ∀ x s c, (∀ Q ∈ eqns s c, ev x Q = 0) ↔ dec x s ∈ projectorSet D c := by
    intro x s c
    simp only [eqns, mem_union, mem_range, mem_singleton_iff, or_imp, forall_and, forall_exists_index,
      forall_apply_eq_imp_iff, forall_eq, map_sub, sub_eq_zero, and_assoc, mem_ofPred_eq]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [← Matrix.ext_iff, Prod.forall]
      simp [Matrix.mul_apply, hgen]
    · rw [← Matrix.ext_iff, Prod.forall]
      simp only [hgen, hgenH]
    · simp [Matrix.trace, hgen, ev]
  let K : Set (MvPolynomial (Fin n) ℂ) := eqns Sum.inl a ∪ eqns Sum.inr b ∪
    {Q | ∃ I J, ∃ π ∈ K₀, Q = pull I J π}
  obtain ⟨P, hP⟩ := exists_finset_zeroSet K
  have hiff : ∀ W, F W ∈ {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} ↔ W ∈ S := by
    intro W
    rw [hP]
    change (∀ Q ∈ K, ev (F W) Q = 0) ↔ _
    constructor
    · intro h
      obtain ⟨I, hI, hI'⟩ := (hea W.1).exists_rows
      obtain ⟨J, hJ, hJ'⟩ := (heb W.2).exists_rows
      refine (hK₀ W _ _ hI hJ).2 fun π hπ => ?_
      have h1 := h _ (Or.inr ⟨I, J, π, hπ, rfl⟩)
      rw [hpull, (hdecF W).1, (hdecF W).2] at h1
      simpa [hI', hJ'] using h1
    · rintro hW Q ((hQ | hQ) | ⟨I, J, π, hπ, rfl⟩)
      · exact (heqns _ _ _).2 ((hdecF W).1 ▸ (ea W.1).2) Q hQ
      · exact (heqns _ _ _).2 ((hdecF W).2 ▸ (eb W.2).2) Q hQ
      · rw [hpull, (hdecF W).1, (hdecF W).2]
        by_cases hI : (((ea W.1).1).submatrix I I).det = 0
        · simp [hI]
        by_cases hJ : (((eb W.2).1).submatrix J J).det = 0
        · simp [hJ]
        rw [(hK₀ W _ _ ((hea W.1).isCoframe_rows hI) ((heb W.2).isCoframe_rows hJ)).1 hW π hπ]
        simp
  have hinj : Function.Injective F := fun W W' h => by
    have h1 := (hdecF W).1.symm.trans ((congrArg (fun x => dec x Sum.inl) h).trans (hdecF W').1)
    have h2 := (hdecF W).2.symm.trans ((congrArg (fun x => dec x Sum.inr) h).trans (hdecF W').2)
    exact Prod.ext (ea.injective (Subtype.ext h1)) (eb.injective (Subtype.ext h2))
  have hrange : {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} ⊆ range F := by
    intro x hx
    rw [hP] at hx
    have ha : dec x Sum.inl ∈ projectorSet D a :=
      (heqns x _ a).1 fun Q hQ => hx Q (Or.inl (Or.inl hQ))
    have hb : dec x Sum.inr ∈ projectorSet D b :=
      (heqns x _ b).1 fun Q hQ => hx Q (Or.inl (Or.inr hQ))
    refine ⟨(ea.symm ⟨_, ha⟩, eb.symm ⟨_, hb⟩), funext fun k => ?_⟩
    obtain ⟨t, rfl⟩ := κ.surjective k
    rcases t with ⟨i, j, _ | _⟩ | ⟨i, j, _ | _⟩ <;> simp [F, entry, dec]
  have hcl : IsClosed {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  have himage : F '' S = {x : Fin n → ℝ | ∀ p ∈ P, eval x p = 0} := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨W, hW, rfl⟩
      exact (hiff W).2 hW
    · obtain ⟨W, rfl⟩ := hrange hx
      exact ⟨W, (hiff W).1 hx, rfl⟩
  refine ⟨n, P, (isCompact_range hF).of_isClosed_subset hcl hrange, ⟨?_⟩⟩
  have hemb := (hF.isClosedEmbedding hinj).isEmbedding
  exact (hemb.homeomorphImage S).trans (Homeomorph.setCongr himage)

/-- A Zariski closed set of pairs of subspaces is compact in the classical topology. -/
theorem IsZariskiClosedPair.compactSpace [Module.Finite ℂ V]
    {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hS : IsZariskiClosedPair S) :
    CompactSpace S := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := hS.exists_homeomorph_zeroSet (Module.finBasis ℂ V)
  have := isCompact_iff_compactSpace.1 hP
  exact e.symm.compactSpace

/-- A Zariski closed set of pairs of subspaces has integral homology of finite type in the
classical topology. -/
theorem IsZariskiClosedPair.exists_isHomologyFinite [Module.Finite ℂ V]
    {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hS : IsZariskiClosedPair S) :
    ∃ N, IsHomologyFinite S N := by
  obtain ⟨n, P, hP, ⟨e⟩⟩ := hS.exists_homeomorph_zeroSet (Module.finBasis ℂ V)
  obtain ⟨N, hN⟩ := RealAlgebraic.exists_isHomologyFinite_zeroSet P hP
  exact ⟨N, hN.of_homeomorph e.symm⟩

end Module.Grassmannian
