/-
Kähler forms in the charts of an atlas and on the manifold glued from it.
-/
import Canon.Lemmas.Links3.Proofs.Complex.GluedManifold
import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerMiddle
import Canon.Published3.Complex.KahlerForm

/-!
# Kähler forms in charts

The proof of the Hodge–Riemann relations has a Kähler form as a family of fields of forms in the
charts of an atlas: a global closed family of degree two that is invariant under `i` and positive on
complex lines.  These families are the Kähler forms on the complex manifold glued from the charts.

## Main results

* `Published3.Links.GluedAtlas.isKahler_iff`: a global family of degree two is a Kähler form.
-/

open HodgeRiemann
open scoped Manifold ContDiff

namespace Published3.Links.GluedAtlas

open CoordinateForms KahlerHodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- The coefficient of a form of top degree on `ℂ` is its value on `1` and `i`. -/
theorem top_one (f : Form 1) :
    Form.top 1 f = alternating 2 f ![fun _ => 1, fun _ => Complex.I] := by
  have hs : StrictMono (![toLex (0, 0), toLex (0, 1)] : Fin 2 → Coord 1) := by decide
  have h := alternating_apply_coordVec f ⟨(Finset.univ : Finset (Coord 1)), (by decide : _ = 2)⟩
  have h1 : (![toLex (0, 0), toLex (0, 1)] : Fin 2 → Coord 1) =
      Set.powersetCard.ofFinEmbEquiv.symm ⟨(Finset.univ : Finset (Coord 1)), (by decide : _ = 2)⟩ :=
    Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) hs
  rw [← h1] at h
  refine h.symm.trans (congrArg _ ?_)
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Form.coordVec]

/-- The value of a form on a complex line. -/
theorem top_pullback_line (f : Form d) (v : Fin d → ℂ) :
    Form.top 1 (Form.pullback ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) f) =
      alternating 2 f ![v, Complex.I • v] := by
  rw [top_one, alternating_pullback]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp

/-- The value of a form pulled back by the multiplication by `i`. -/
theorem alternating_J {k : ℕ} (f : Form d) (v : Fin k → Fin d → ℂ) :
    alternating k (Form.J d f) v = alternating k f fun i => Complex.I • v i :=
  alternating_pullback _ _ _

/-- A global family of degree `k` is determined by its form. -/
theorem eq_of_form_eq {f g : ι → (Fin d → ℂ) → Form d} {k : ℕ} (hf : X.IsGlobal f)
    (hfk : f ∈ ChartAtlas.gr k) (hg : X.IsGlobal g) (hgk : g ∈ ChartAtlas.gr k)
    (h : form (X := X) f k = form g k) : f = g :=
  (existsUnique_global (isSmoothForm_form hg k)).unique ⟨⟨hf, hfk⟩, h⟩ ⟨⟨hg, hgk⟩, rfl⟩

/-- The exterior derivative of the form of a global family is the form of its exterior
derivative. -/
theorem extDeriv_form {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) (k : ℕ) :
    Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) (form (X := X) f k) = form (ChartAtlas.extD f) (k + 1) := by
  funext x
  refine (apply_eq_pullback (Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) (form (X := X) f k)) x).trans ?_
  rw [← Manifold.extDeriv_pullback (isSmoothForm_form hf k) contMDiff_param,
    show Manifold.pullback _ _ (param X (index x)) (form f k) =
      fun z => alternating k (f (index x) z) from funext fun z => pullback_form hf]
  exact (alternating_extD f _ _ ((hf.1 _).differentiable (by simp) _) k).symm

/-- **Kähler forms.**  A global family of forms of degree two in the charts is a Kähler form in the
sense of the proofs exactly when its form on the glued manifold is a Kähler form. -/
theorem isKahler_iff {w : ι → (Fin d → ℂ) → Form d} (hw : X.IsGlobal w) (h2 : w ∈ ChartAtlas.gr 2) :
    X.IsKahler w ↔ IsKahlerForm (form (X := X) w 2) := by
  have h0 : form (X := X) (0 : ι → (Fin d → ℂ) → Form d) 3 = 0 := funext fun x => map_zero _
  constructor
  · intro h
    refine ⟨isSmoothForm_form hw 2, ?_, fun x u v => ?_, fun x v hv => ?_⟩
    · rw [extDeriv_form hw, h.closed, h0]
    · have h1 := alternating_J (w (index x) (chart X (index x) x)) ![u, v]
      rw [h.invariant] at h1
      refine Eq.trans (congrArg _ (funext fun i => ?_)) h1.symm
      fin_cases i <;> rfl
    · exact (h.positive _ _ v hv).trans_eq (top_pullback_line _ v)
  · intro h
    refine ⟨hw, h2, ?_, fun σ z => ?_, fun σ z v hv => ?_⟩
    · refine eq_of_form_eq (X := X) (k := 3) (X.isGlobal_extD hw) (ChartAtlas.extD_mem_gr h2)
        X.globalForms.zero_mem (zero_mem _) ?_
      rw [← extDeriv_form hw, h.closed, h0]
    · have hJ := X.mapField_J_mem_globalGr ⟨hw, h2⟩
      refine congrFun (congrFun (eq_of_form_eq hJ.1 hJ.2 hw h2 (funext fun x => ?_)) σ) z
      refine ContinuousAlternatingMap.ext fun v => (alternating_J _ v).trans ?_
      have h1 := h.invariant x (v 0) (v 1)
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (h1.trans (congrArg _ (funext fun i => ?_)))
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
    · rw [top_pullback_line, ← pullback_form hw]
      let D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (X.trans σ (index (param X σ z))) z
      have hD : ∀ u, D (Complex.I • u) = Complex.I • D u := fun u => by
        simp only [D, X.fderiv_trans mem_dom_index, ContinuousLinearMap.coe_restrictScalars',
          map_smul]
      have hv' : D v ≠ 0 := fun h1 => hv <| by
        have h2 := congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => A v)
          (fderiv_trans_comp (X := X) (σ := σ) (z := z) mem_dom_index)
        refine h2.symm.trans ?_
        change fderiv ℝ _ _ (D v) = 0
        rw [h1, map_zero]
      refine (h.positive (param X σ z) _ hv').trans_eq (congrArg _ (funext fun i => ?_))
      fin_cases i
      · exact congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => A v) mfderiv_param.symm
      · exact (hD v).symm.trans (congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
          A (Complex.I • v)) mfderiv_param.symm)

end Published3.Links.GluedAtlas
