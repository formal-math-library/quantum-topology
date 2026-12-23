/-
Hilbert representations of the affine Temperley-Lieb category from positive forms on cell modules.
-/
import Canon.FurtherNotions.AffineHilbertRep
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.CellForm

/-!
# Representations of the affine category from cell modules with a positive form

## Main results

* `FurtherNotions.exists_quotient_of_form`: the quotient of the cell modules by the null vectors of a
  positive semidefinite invariant form is a Hilbert representation.
* `FurtherNotions.CarriesPositiveCellForm.exists_irreducible`: the quotient of the cell modules by the
  null vectors of a positive semidefinite invariant form is an irreducible Hilbert representation.
-/

open AnnularTL AnnularTL.CellModule

namespace FurtherNotions

open CellForm

variable {δ : ℝ} {k : ℕ+} {z : ℂˣ} {t n : ℕ}

/-- The cell modules on fewer points than curves are zero. -/
theorem CellForm.subsingleton_cellModule (z : ℂˣ) (h : n < t) :
    Subsingleton (CellModule t z n) := by
  have : IsEmpty (CellDiagram t n) :=
    ⟨fun D => h.not_ge (D.throughCount_eq.ge.trans D.diagram.throughCount_le)⟩
  infer_instance

/-- The cell modules are finite-dimensional. -/
theorem CellForm.finite_cellModule (z : ℂˣ) (t n : ℕ) : Module.Finite ℂ (CellModule t z n) := by
  by_cases h : IsEmpty (CellDiagram t n)
  · infer_instance
  obtain ⟨D⟩ := not_isEmpty_iff.1 h
  obtain ⟨i, hi⟩ := even_add_of_diagram D.diagram
  have hle := D.throughCount_eq.ge.trans D.diagram.throughCount_le
  obtain ⟨j, rfl⟩ : ∃ j, n = t + 2 * j := ⟨i - t, by omega⟩
  refine Module.finite_of_finrank_pos ?_
  rw [FurtherTheory.finrank_cellModule]
  exact Nat.choose_pos (by omega)

/-- **The Hilbert module of a positive form:** the quotients of the cell modules by the null vectors
of a positive semidefinite invariant form are a Hilbert representation, in which the form is the
inner product and the diagrams act as on the cell modules. -/
theorem exists_quotient_of_form {B : ∀ n, CellModule t z n →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ}
    (hB : ∀ (n p : ℕ) (a : Diagram n p) (v : CellModule t z n) (w : CellModule t z p),
      B p (act δ z a v) w = B n v (act δ z a.adjoint w))
    (hpos : ∀ n v, 0 ≤ (B n v v).re ∧ (B n v v).im = 0) :
    ∃ (V : AffineHilbertRep.{0} δ) (q : ∀ x : ShadedObj, CellModule t z x.size →ₗ[ℂ] V.space x),
      (∀ x, Function.Surjective (q x)) ∧
      (∀ x u v, inner ℂ (q x u) (q x v) = B x.size u v) ∧
      ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (u : CellModule t z x.size),
        V.map D (q x u) = q y (act δ z D.1 u) := by
  let M : ShadedObj → Type := fun x => CellModule t z x.size
  let core : ∀ x, PreInnerProductSpace.Core ℂ (M x) := fun x =>
    { inner := fun u v => B x.size u v
      conj_inner_symm := Invariant.conj_symm_of_im_eq_zero (B x.size) fun w => (hpos _ w).2
      re_inner_nonneg := fun u => (hpos _ u).1
      add_left := fun u v w => by simp
      smul_left := fun u v a => by simp }
  obtain ⟨V, instN, instI, q, op, hq, hinner, hop⟩ := StarFamily.exists_representation_of_form core
    (fun _ _ (T : ShadedDiagram _ _) => act (δ : ℂ) z T.1) (fun T => ⟨T.1.adjoint, T.2.adjoint⟩)
    (fun T => hB _ _ T.1)
  have hfin : ∀ x, FiniteDimensional ℂ (V x) := fun x =>
    haveI := finite_cellModule z t x.size
    Module.Finite.of_surjective (q x) (hq x)
  have hext : ∀ {x y} (f g : V x →L[ℂ] V y), (∀ u, f (q x u) = g (q x u)) → f = g := fun f g hfg =>
    ContinuousLinearMap.ext ((hq _).forall.2 hfg)
  let R : AffineHilbertRep.{0} δ :=
    { space := V
      normedAddCommGroup := instN
      innerProductSpace := instI
      completeSpace := fun x => haveI := hfin x; FiniteDimensional.complete ℂ (V x)
      map := fun {x y} T => haveI := hfin x; LinearMap.toContinuousLinearMap (op x y T)
      map_id := fun x => hext _ _ fun u => (hop x x _ u).trans (by rw [act_id]; rfl)
      map_comp := fun {x y w} E T => hext _ _ fun u => by
        show op y w E (op x y T (q x u)) = (δ : ℂ) ^ E.1.circles T.1 • op x w _ (q x u)
        rw [hop, hop, hop, ← map_smul]
        exact congrArg (q w) congr($(act_comp (δ : ℂ) E.1 T.1) u)
      inner_map := fun {x y} T v w => by
        obtain ⟨u, rfl⟩ := hq x v
        obtain ⟨u', rfl⟩ := hq y w
        show inner ℂ (op x y T (q x u)) (q y u') = inner ℂ (q x u) (op y x _ (q y u'))
        rw [hop, hop, hinner, hinner]
        exact hB _ _ T.1 u u' }
  exact ⟨R, q, hq, hinner, hop⟩

/-- **Cell modules with a positive form give an irreducible representation:** the quotient by the
null vectors. -/
theorem CarriesPositiveCellForm.exists_irreducible (h : CarriesPositiveCellForm (2 * k) z δ) :
    ∃ V : AffineHilbertRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant (.rotation k ((z : ℂ) ^ 2)) := by
  obtain ⟨B, hB, hpos, hone⟩ : CarriesPositiveCellForm (ShadedObj.marked k).size z δ := h
  have ht : 0 < (ShadedObj.marked k).size := Nat.mul_pos Nat.two_pos k.pos
  obtain ⟨R, q, hq, hinner, hop⟩ := exists_quotient_of_form hB hpos
  let v₀ : R.space (.marked k) := q _ (value z (Diagram.id _))
  have hv₀ : v₀ ≠ 0 := fun h0 => by
    have h1 := (hinner (.marked k) (value z (Diagram.id _)) (value z (Diagram.id _))).trans hone
    rw [show q (.marked k) (value z (Diagram.id _)) = 0 from h0, inner_zero_left] at h1
    exact zero_ne_one h1
  have hspan : ∀ {x : ShadedObj} {s : Set (CellModule (ShadedObj.marked k).size z x.size)},
      Submodule.span ℂ s = ⊤ → Submodule.span ℂ (q x '' s) = ⊤ :=
    fun {x s} h => by
      rw [Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top.2 (hq x)]
  have hline : ℂ ∙ v₀ = ⊤ := Set.image_singleton ▸ hspan (span_value_id z ht)
  have horbit : ∀ {y} (D : ShadedDiagram (.marked k) y), R.map D v₀ = q y (value z D.1) :=
    fun {y} D => (hop _ y D _).trans (congrArg _ (by
      rw [act_value, D.1.circles_id_right, pow_zero, one_smul, D.1.comp_id]))
  refine ⟨R, ⟨⟨.marked k, ⟨v₀, 0, hv₀⟩⟩, fun W hW hWinv => ?_⟩, fun x hx => ?_, ⟨v₀, 0, hv₀⟩,
    fun v => ?_⟩
  · have h := StarFamily.closedIrreducible_of_cyclic_line (H := ShadedDiagram) (V := R.space)
      (act := fun x y T => R.map T) (fun T => ⟨T.1.adjoint, T.2.adjoint⟩) R.inner_map hline
      (fun y => by
        refine eq_top_iff.2 ((hspan (span_value_shaded z k y)).ge.trans
          (le_trans (Submodule.span_mono ?_) (Submodule.le_topologicalClosure _)))
        rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
        exact ⟨D, horbit D⟩) W hW (fun {x y} T => hWinv x y T)
    exact h.imp congrFun congrFun
  · have : Subsingleton (CellModule (ShadedObj.marked k).size z x.size) :=
      subsingleton_cellModule z (Nat.mul_lt_mul_of_pos_left hx Nat.two_pos)
    exact (hq x).subsingleton
  · obtain ⟨u, rfl⟩ := hq (.marked k) v
    refine (hop _ _ (ShadedDiagram.rho k) u).trans ((congrArg _ (act_rotation _ ht 2 u)).trans ?_)
    rw [map_smul]
    rfl

end FurtherNotions
