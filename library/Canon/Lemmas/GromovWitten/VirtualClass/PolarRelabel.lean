/-
The labels of the marks and the roots of unity act on the polar bundle.
-/
import Canon.Lemmas.GromovWitten.Hodge.Relabel
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# Symmetries of the polar bundle

When the marks of the curves get new labels, the vectors of the polar bundle do so, too.  And for
roots of unity `ζ i` of the orders `μ i` the tangent vectors `u` at the marks can be multiplied by
`ζ i`, if the polynomials `Q` are changed so that the polar parts `Q (u / z)` stay the same.  Both
are homeomorphisms of the total spaces.

## Main definitions

* `GromovWitten.relabelPolarTotal`: new labels of the marks.
* `GromovWitten.turnPolarMap`: multiples of the tangent vectors.

## Main results

* `GromovWitten.relabelPolarTotal_mk_eq_iff`: what new labels do.
* `GromovWitten.polarParts_turnPolar`: roots of unity keep the polar parts.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon RiemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier}

/-! ### New labels of the marks -/

/-- Converging discs are such for the relabelled curves. -/
theorem IsDiscLimit.relabelMarks {ρ : ℝ} {P : ∀ k, ℂ → (D k).carrier} {Q : ℂ → C.carrier}
    (H : IsDiscLimit h ρ P Q) (σ : Equiv.Perm (Fin n)) :
    IsDiscLimit (C := relabelMarks σ C) (D := fun k => relabelMarks σ (D k)) h ρ P Q where
  pos := H.pos
  isDisc := H.isDisc
  isDisc_limit := H.isDisc_limit
  notMem_special z hz hzρ := by
    rw [special_relabelMarks]
    exact H.notMem_special z hz hzρ
  tendsto := H.tendsto

/-- Converging tangent vectors at a mark are such at the mark with the new label. -/
theorem tendsToVector_relabelMarks {i : Fin n} (H : IsNearLimit C D h) {x : ℕ → ℂ} {x₀ : ℂ}
    (hx : (tangentBundle i).TendsToVector h (fun k => x k) x₀) (σ : Equiv.Perm (Fin n)) :
    (tangentBundle (σ i)).TendsToVector (C := relabelMarks σ C) (D := fun k => relabelMarks σ (D k))
      h (fun k => x k) x₀ := by
  refine CurveBundle.tendsToVector_of_subseq fun φ hφ => ?_
  obtain ⟨ψ, P, Q, hψ, hP, hP0, hQ0⟩ := (H.comp hφ).exists_isDiscLimit i
  have h0 (E : StableNodalCurve g n) : (relabelMarks σ E).mark (σ i) = E.mark i :=
    congrArg E.mark (σ.symm_apply_apply i)
  exact ⟨ψ, hψ, (tendsToVector_tangentBundle_iff ((H.comp hφ).comp hψ).relabelMarks
    (hP.relabelMarks σ) (.of_forall fun k => (hP0 k).trans (h0 _).symm) (hQ0.trans (h0 C).symm)).2
      ((tendsToVector_tangentBundle_iff ((H.comp hφ).comp hψ) hP (.of_forall hP0) hQ0).1
        (hx.comp (hφ.comp hψ)))⟩

variable {μ μ' m m' : Fin n → ℕ} {σ : Equiv.Perm (Fin n)} (hμ : ∀ i, μ' (σ i) = μ i)

/-- The vector of the polar bundle with new labels. -/
def relabelPolar (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (i : Fin n) : ℂ × (Fin (μ' i - 1) → ℂ) :=
  ((x (σ.symm i)).1, fun j => (x (σ.symm i)).2 (j.cast (by rw [← hμ, σ.apply_symm_apply])))

/-- The tangent vectors and the polynomials have new labels. -/
theorem relabelPolar_apply (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (i : Fin n) :
    (relabelPolar hμ x (σ i)).1 = (x i).1 ∧
      polarPolynomial (μ' (σ i)) (relabelPolar hμ x (σ i)).2 = polarPolynomial (μ i) (x i).2 := by
  have key (l : Fin n) (hl : l = i) (d : ℕ) (hd : d = μ l) : (x l).1 = (x i).1 ∧
      polarPolynomial d (fun j => (x l).2 (j.cast (by rw [hd]))) =
        polarPolynomial (μ i) (x i).2 := by
    subst hl hd
    exact ⟨rfl, rfl⟩
  exact key _ (σ.symm_apply_apply i) _ (by rw [hμ, σ.symm_apply_apply])

/-- The tangent vectors and the polynomials determine the vector. -/
theorem eq_of_polarPolynomial_eq {x y : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} (h : ∀ i, (x i).1 = (y i).1 ∧
    polarPolynomial (μ i) (x i).2 = polarPolynomial (μ i) (y i).2) : x = y :=
  funext fun i => Prod.ext (h i).1 (polarPolynomial_injective (h i).2)

/-- New labels are a map of the total spaces of the polar bundles. -/
def relabelPolarMap (hμ : ∀ i, μ' (σ i) = μ i) :
    C((polarBundle g μ m).Total, (polarBundle g μ' m').Total) where
  toFun := Quotient.lift (fun x => .mk (C := relabelMarks σ x.1) (relabelPolar hμ x.2))
    fun x y ⟨e, he, h⟩ => CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, he.relabelMarks, by
      rw [← h]
      exact eq_of_polarPolynomial_eq fun i => ⟨rfl, rfl⟩⟩
  continuous_toFun := CurveBundle.Total.continuous_of_tendsToVector fun {C D h x x₀} H hx => by
    refine CurveBundle.TendsToVector.tendsto_mk H.relabelMarks
      ((tendsToVector_polarBundle_iff H.relabelMarks).2 fun i => ?_)
    have h₁ := (tendsToVector_polarBundle_iff H).1 hx (σ.symm i)
    refine ⟨?_, ?_⟩
    · have h₂ := tendsToVector_relabelMarks H h₁.1 σ
      rw [σ.apply_symm_apply] at h₂
      exact h₂
    · exact tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 h₁.2 _

/-- **What new labels do**: a vector is carried to another one if an isomorphism of the curves takes
the marks to those with the new labels, and the vector along. -/
theorem relabelPolarMap_mk_eq_iff {C' : StableNodalCurve g n} {x : (polarBundle g μ m).fibre C}
    {x' : (polarBundle g μ' m').fibre C'} : relabelPolarMap hμ (.mk x) = .mk x' ↔
      ∃ e : Biholomorph C.carrier C'.carrier, Sym2.map e.toEquiv '' C.nodePairs = C'.nodePairs ∧
        ∀ i, C'.mark (σ i) = e.toEquiv (C.mark i) ∧ (x' (σ i)).1 = markDeriv i e (x i).1 ∧
          polarPolynomial (μ' (σ i)) (x' (σ i)).2 = polarPolynomial (μ i) (x i).2 := by
  refine CurveBundle.Total.mk_eq_mk_iff.trans (exists_congr fun e => ?_)
  have hm (i : Fin n) : (relabelMarks σ C).mark (σ i) = C.mark i :=
    congrArg C.mark (σ.symm_apply_apply i)
  have hd (i : Fin n) : markDeriv (C := relabelMarks σ C) (σ i) e (relabelPolar hμ x (σ i)).1 =
      markDeriv (C := C) i e (x i).1 := by
    rw [(relabelPolar_apply hμ x i).1]
    exact congrArg (fun y => curveDeriv e.toEquiv y (x i).1) (hm i)
  constructor
  · rintro ⟨he, rfl⟩
    exact ⟨he.1, fun i => ⟨(he.2 (σ i)).trans (congrArg _ (hm i)), hd i,
      (relabelPolar_apply hμ x i).2⟩⟩
  · rintro ⟨h₁, h₂⟩
    have he : IsNodalIso (relabelMarks σ C) C' e := ⟨h₁, fun i => by
      have := (h₂ (σ.symm i)).1
      rwa [σ.apply_symm_apply] at this⟩
    refine ⟨he, eq_of_polarPolynomial_eq fun i => ?_⟩
    obtain ⟨i, rfl⟩ := σ.surjective i
    exact ⟨(hd i).trans (h₂ i).2.1.symm, (relabelPolar_apply hμ x i).2.trans (h₂ i).2.2.symm⟩

/-- New labels and the old ones again are the identity. -/
theorem relabelPolarMap_relabelPolarMap (hμ' : ∀ i, μ (σ.symm i) = μ' i)
    (X : (polarBundle g μ m).Total) :
    relabelPolarMap (m' := m) hμ' (relabelPolarMap (m' := m') hμ X) = X := by
  obtain ⟨C, x, rfl⟩ := X.exists_mk
  refine (relabelPolarMap_mk_eq_iff (C := relabelMarks σ C) hμ').2 ⟨biholRefl C.carrier, ?_,
    fun i => ⟨rfl, ?_, ?_⟩⟩
  · exact (isNodalIso_refl C).1
  · exact ((tangentBundle i).map_refl (relabelMarks σ C) _).symm
  · have h := (relabelPolar_apply hμ x (σ.symm i)).2
    rw [σ.apply_symm_apply] at h
    exact h.symm

/-- **New labels of the marks** are a homeomorphism of the total spaces of the polar bundles. -/
def relabelPolarTotal {g' n' : ℕ} (hg : g = g') (σ : Fin n ≃ Fin n') {μ' m' : Fin n' → ℕ}
    (hμ : ∀ i, μ' (σ i) = μ i) :
    (polarBundle g μ m).Total ≃ₜ (polarBundle g' μ' m').Total := by
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  have hμ' : ∀ i, μ (σ.symm i) = μ' i := fun i => by rw [← hμ, σ.apply_symm_apply]
  exact
    { toFun := relabelPolarMap hμ
      invFun := relabelPolarMap (σ := σ.symm) hμ'
      left_inv := relabelPolarMap_relabelPolarMap hμ hμ'
      right_inv := relabelPolarMap_relabelPolarMap hμ' hμ
      continuous_toFun := (relabelPolarMap hμ).continuous
      continuous_invFun := (relabelPolarMap hμ').continuous }

/-- **What new labels do**: a vector is carried to another one if an isomorphism of the curves takes
the marks to those with the new labels, and the vector along. -/
theorem relabelPolarTotal_mk_eq_iff {g' n' : ℕ} (hg : g = g') (σ : Fin n ≃ Fin n')
    {μ' m' : Fin n' → ℕ} (hμ : ∀ i, μ' (σ i) = μ i) {C' : StableNodalCurve g' n'}
    {x : (polarBundle g μ m).fibre C} {x' : (polarBundle g' μ' m').fibre C'} :
    relabelPolarTotal hg σ hμ (.mk x) = .mk x' ↔ ∃ e : Biholomorph C.carrier C'.carrier,
      Sym2.map e.toEquiv '' C.nodePairs = C'.nodePairs ∧ ∀ i, C'.mark (σ i) = e.toEquiv (C.mark i) ∧
        (x' (σ i)).1 = curveDeriv e.toEquiv (C.mark i) (x i).1 ∧
          polarPolynomial (μ' (σ i)) (x' (σ i)).2 = polarPolynomial (μ i) (x i).2 := by
  subst hg
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  exact relabelPolarMap_mk_eq_iff hμ

/-! ### Roots of unity -/

/-- The vector with the tangent vectors multiplied by the numbers `ζ i`, and the polynomials with
scaled roots. -/
def turnPolar (ζ : Fin n → ℂ) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (i : Fin n) :
    ℂ × (Fin (μ i - 1) → ℂ) :=
  (ζ i * (x i).1, fun j => ζ i ^ (μ i - (j.1 + 1)) * (x i).2 j)

/-- The polynomials of the turned vector. -/
theorem polarPolynomial_turnPolar (ζ : Fin n → ℂ) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (i : Fin n) :
    polarPolynomial (μ i) (turnPolar ζ x i).2 = (polarPolynomial (μ i) (x i).2).scaleRoots (ζ i) :=
  (scaleRoots_polarPolynomial _ _).symm

/-- **Roots of unity** keep the polar parts. -/
theorem polarParts_turnPolar {X : Type*} {ζ : Fin n → ℂ} (hζ : ∀ i, ζ i ^ μ i = 1)
    (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (z : Fin n → X → ℂ) (i : Fin n) (y : X) :
    polarParts (turnPolar ζ x) z i y = polarParts x z i y := by
  rw [polarParts, polarPolynomial_turnPolar, polarPart, turnPolar, mul_div_assoc,
    Polynomial.scaleRoots_eval_mul, natDegree_polarPolynomial, hζ, one_mul]
  rfl

/-- Multiples of converging vectors converge. -/
theorem CurveBundle.TendsToVector.const_smul {ι : Type} {w : ι → ℕ} {V : CurveBundle g n w}
    {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C} (hx : V.TendsToVector h x x₀) (c : ℂ) :
    V.TendsToVector h (fun k => c • x k) (c • x₀) := fun E F hN a ha p h' H φ hφ e he γ hγ hl => by
  simpa only [map_smul] using (hx E F hN a ha p h' H φ hφ e he γ hγ hl).const_smul c

/-- **The numbers `ζ i` act** on the total space of the polar bundle. -/
def turnPolarMap (μ m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    C((polarBundle g μ m).Total, (polarBundle g μ m).Total) where
  toFun := CurveBundle.Total.map (V := polarBundle g μ m) (V' := polarBundle g μ m)
    (fun _ => turnPolar ζ) fun _ _ e _ _ => funext fun i =>
      Prod.ext ((markDeriv i e).map_smul (ζ i) _).symm rfl
  continuous_toFun := CurveBundle.Total.continuous_of_tendsToVector fun H hx =>
    CurveBundle.TendsToVector.tendsto_mk H ((tendsToVector_polarBundle_iff H).2 fun i =>
      have h₁ := (tendsToVector_polarBundle_iff H).1 hx i
      ⟨h₁.1.const_smul _, tendsto_pi_nhds.2 fun j => (tendsto_pi_nhds.1 h₁.2 j).const_mul _⟩)

end GromovWitten
