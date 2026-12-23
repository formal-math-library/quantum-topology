/-
The lines of invariant sections as an extension of the Chern–Simons lines.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.ExtensionExists

/-!
# The lines of invariant sections are an extension of the Chern–Simons lines

For a compact simply connected group the lines `L_{η, r}` of invariant sections, with the isometries
that keep the values at sections of the bundle, are an extension of the Chern–Simons lines to
bordered fields.

## Main result

* `FurtherNotions.exists_line_eq_invariantLine`: there is an extension whose lines are these.
-/

open Bundle MulOpposite ChernSimons FurtherTheory FurtherTheory.BorderedField
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [IsTopologicalGroup G] [SimplyConnectedSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- The inner product of a normed space that is isometric to an inner product space. -/
@[reducible] def innerOfIsometry {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃ₗᵢ[ℂ] W) : InnerProductSpace ℂ W where
  inner x y := inner ℂ (e.symm x) (e.symm y)
  norm_sq_eq_re_inner x := by
    rw [← norm_sq_eq_re_inner, LinearIsometryEquiv.norm_map]
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]

/-- **The lines of invariant sections are an extension** of the Chern–Simons lines, for a simply
connected group. -/
theorem exists_line_eq_invariantLine (D : UniversalData I G ξ lam) :
    ∃ (L : LineExtension D) (h : ∀ W, L.Line W = InvariantLine W D.form),
      ∀ W x, L.invariant W x = cast (h W) x := by
  obtain ⟨L⟩ := D.nonempty_lineExtension
  let j := fun W => L.invariant W
  have hj : ∀ {W : BorderedField I G} (x : L.Line W), (j W).symm (j W x) = x := fun x =>
    (j _).symm_apply_apply x
  refine ⟨{
    Line := fun W => InvariantLine W D.form
    innerProductSpace := fun W => innerOfIsometry (j W)
    map := fun {W' W} h => (j W').symm.trans ((L.map h).trans (j W))
    map_id := fun {W} h hid x => ?_
    map_comp := fun {W'' W' W} g h k hk x => ?_
    finrank_eq_one := fun W => ?_
    closed := fun S => (j S.toBordered).symm.toLinearEquiv.trans (L.closed S)
    norm_closed := fun S x F y => ?_
    closed_map := fun {S' S} h Ψ hΨ x => ?_
    unit := fun W _ => (j W).symm.trans (L.unit W)
    unit_map := fun {W' W} _ _ h x => ?_
    product := fun {W₁ W₂ W} u => ((L.product u).compl₁₂ (j W₁).symm.toLinearEquiv.toLinearMap
      (j W₂).symm.toLinearEquiv.toLinearMap).compr₂ (j W).toLinearEquiv.toLinearMap
    norm_product := fun {W₁ W₂ W} u a b => ?_
    product_map := fun {W₁ W₂ W W₁' W₂' W'} u u' g g₁ g₂ e₁ e₂ a b => ?_
    product_assoc := fun {W₁ W₂ W₃ W₁₂ W₂₃ W} u v u' v' e₁ e₂ e₃ a b c => ?_
    product_comm := fun {W₁ W₂ W} u u' e₁ e₂ a b => ?_
    product_unit := fun {W₁ W₂ W} _ u g hg a b => ?_
    closed_product := fun {S₁ S₂ S} h₁ h₂ u e₁ e₂ => ?_
    reversal := fun W => (j W.reverse).symm.trans ((L.reversal W).trans (j W))
    reversal_map := fun {W' W} h x => ?_
    reversal_unit := fun W _ _ x => ?_
    reversal_product := fun {W₁ W₂ W} u u' e₁ e₂ a b => ?_
    closed_reversal := fun S => ?_
    gluing := fun {W} C => (j W).symm.trans ((L.gluing C).trans (j C.cut))
    gluing_map := fun {W' W} g C' C gc k hk e₁ e₂ x => ?_
    gluing_unit := fun {W} _ C _ x => ?_
    gluing_product := fun {W₁ W₂ W} u C₁ C₂ C v e₁ e₂ a b => ?_
    gluing_reversal := fun {W} C x => ?_
    invariant := fun W => LinearIsometryEquiv.refl ℂ _
    invariant_map := fun {_ W' W} h x q' q Γ' Γ eq eΓ => ?_
    invariant_product := fun {_ W₁ W₂ W} u a b q₁ q₂ q Γ₁ Γ₂ Γ e₁ e₂ e₃ e₄ => ?_
    invariant_reversal := fun {_} W x q' q Γ' Γ eq eΓ => ?_
    invariant_gluing := fun {_} W C x q' q Γ' Γ eq eΓ => ?_
    invariant_closed := fun {_} S x => ?_
    change := fun {_} W η r r' δ h => ((L.change W η r r' δ h).compl₂
      (j (withData W η r)).symm.toLinearEquiv.toLinearMap).compr₂
        (j (withData W η r')).toLinearEquiv.toLinearMap
    norm_change := fun {_} W η r r' δ h κ x => ?_
    invariant_change := fun {_} W η r r' δ h κ x q q' eq => ?_
    change_change := fun {_} W η r r' r'' δ δ' δ'' h h' h'' κ κ' κ'' x hκ => ?_
    smooth := fun {_} W {V} _ _ _ η r h => ?_ }, fun _ => rfl, fun _ _ => rfl⟩
  · show j W (L.map h ((j W).symm x)) = x
    rw [L.map_id h hid, LinearIsometryEquiv.apply_symm_apply]
  · show j W (L.map k ((j W'').symm x)) =
      j W (L.map g ((j W').symm (j W' (L.map h ((j W'').symm x)))))
    rw [hj, L.map_comp g h k hk]
  · exact (j W).toLinearEquiv.finrank_eq.symm.trans (L.finrank_eq_one W)
  · exact (L.norm_closed S _ F y).trans ((j _).symm.norm_map x)
  · show L.closed S ((j _).symm (j _ (L.map h.toBordered ((j _).symm x)))) = _
    rw [hj]
    exact L.closed_map h Ψ hΨ _
  · show L.unit W ((j W).symm (j W (L.map h ((j W').symm x)))) = _
    rw [hj]
    exact L.unit_map h _
  · show ‖j W (L.product u ((j W₁).symm a) ((j W₂).symm b))‖ = _
    rw [LinearIsometryEquiv.norm_map, L.norm_product, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  · show j W (L.product u ((j W₁).symm (j W₁ (L.map g₁ ((j W₁').symm a))))
      ((j W₂).symm (j W₂ (L.map g₂ ((j W₂').symm b))))) =
        j W (L.map g ((j W').symm (j W' (L.product u' ((j W₁').symm a) ((j W₂').symm b)))))
    rw [hj, hj, hj, L.product_map u u' g g₁ g₂ e₁ e₂]
  · show j W (L.product v ((j W₁₂).symm (j W₁₂ (L.product u ((j W₁).symm a) ((j W₂).symm b))))
      ((j W₃).symm c)) = j W (L.product v' ((j W₁).symm a)
        ((j W₂₃).symm (j W₂₃ (L.product u' ((j W₂).symm b) ((j W₃).symm c)))))
    rw [hj, hj, L.product_assoc u v u' v' e₁ e₂ e₃]
  · exact congrArg (j W) (L.product_comm u u' e₁ e₂ _ _)
  · refine (congrArg (j W) (L.product_unit u g hg _ _)).trans ?_
    exact map_smul _ _ _
  · convert L.closed_product h₁ h₂ u e₁ e₂ using 1
    refine LinearMap.ext₂ fun s t => ?_
    show L.closed S ((j _).symm (j _ (L.product u ((j _).symm (j _ ((L.closed S₁).symm s)))
      ((j _).symm (j _ ((L.closed S₂).symm t)))))) = _
    rw [hj, hj, hj]
    rfl
  · show j W (L.reversal W ((j W.reverse).symm (j W.reverse (L.map h.reverse
      ((j W'.reverse).symm x))))) =
        j W (L.map h ((j W').symm (j W' (L.reversal W' ((j W'.reverse).symm x)))))
    rw [hj, hj, L.reversal_map h]
  · show L.unit W ((j W).symm (j W (L.reversal W ((j W.reverse).symm x)))) = _
    rw [hj]
    exact L.reversal_unit W _
  · show j W (L.reversal W ((j W.reverse).symm (j W.reverse (L.product u'
      ((j W₁.reverse).symm a) ((j W₂.reverse).symm b))))) =
        j W (L.product u ((j W₁).symm (j W₁ (L.reversal W₁ ((j W₁.reverse).symm a))))
          ((j W₂).symm (j W₂ (L.reversal W₂ ((j W₂.reverse).symm b)))))
    rw [hj, hj, hj, L.reversal_product u u' e₁ e₂]
  · obtain ⟨h, Φ, hid, hΦ, hL⟩ := L.closed_reversal S
    exact ⟨h, Φ, hid, hΦ, fun x => (congrArg (L.closed S)
      ((hj _).trans (congrArg (L.reversal _) (hj _)))).trans (hL _)⟩
  · show j C.cut (L.gluing C ((j W).symm (j W (L.map g ((j W').symm x))))) =
      j C.cut (L.map gc ((j C'.cut).symm (j C'.cut (L.gluing C' ((j W').symm x)))))
    rw [hj, hj, L.gluing_map g C' C gc k hk e₁ e₂]
  · show L.unit C.cut ((j C.cut).symm (j C.cut (L.gluing C ((j W).symm x)))) = _
    rw [hj]
    exact L.gluing_unit C _
  · show j C.cut (L.gluing C ((j W).symm (j W (L.product u ((j W₁).symm a) ((j W₂).symm b))))) =
      j C.cut (L.product v ((j C₁.cut).symm (j C₁.cut (L.gluing C₁ ((j W₁).symm a))))
        ((j C₂.cut).symm (j C₂.cut (L.gluing C₂ ((j W₂).symm b)))))
    rw [hj, hj, hj, L.gluing_product u C₁ C₂ C v e₁ e₂]
  · show j C.cut (L.gluing C ((j W).symm (j W (L.reversal W ((j W.reverse).symm x))))) =
      j C.cut (L.reversal C.cut ((j C.cut.reverse).symm (j C.cut.reverse (L.gluing C.reverse
        ((j W.reverse).symm x)))))
    rw [hj, hj, L.gluing_reversal C]
  · refine (L.invariant_map h ((j W').symm x) q' q Γ' Γ eq eΓ).trans ?_
    exact congrArg (fun v => InvariantLine.value v q' Γ') ((j W').apply_symm_apply x)
  · refine (L.invariant_product u ((j W₁).symm a) ((j W₂).symm b) q₁ q₂ q Γ₁ Γ₂ Γ e₁ e₂ e₃ e₄).trans
      ?_
    exact congrArg₂ (fun v w => InvariantLine.value v q₁ Γ₁ * InvariantLine.value w q₂ Γ₂)
      ((j W₁).apply_symm_apply a) ((j W₂).apply_symm_apply b)
  · refine (L.invariant_reversal W ((j W.reverse).symm x) q' q Γ' Γ eq eΓ).trans ?_
    exact congrArg (fun v => conj (InvariantLine.value v q' Γ')) ((j W.reverse).apply_symm_apply x)
  · refine (L.invariant_gluing C ((j W).symm x) q' q Γ' Γ eq eΓ).trans ?_
    exact congrArg (fun v => InvariantLine.value v q Γ) ((j W).apply_symm_apply x)
  · have h := L.invariant_closed S ((j _).symm x)
    rwa [show L.invariant S.toBordered ((j _).symm x) = x from (j _).apply_symm_apply x] at h
  · show ‖j _ (L.change W η r r' δ h κ ((j _).symm x))‖ = _
    rw [LinearIsometryEquiv.norm_map, L.norm_change, LinearIsometryEquiv.norm_map]
  · have h1 := L.invariant_change W η r r' δ h κ ((j _).symm x) q q' eq
    rwa [show L.invariant _ ((j (withData W η r)).symm x) = x from (j _).apply_symm_apply x] at h1
  · show j _ (L.change W η r' r'' δ' h' κ' ((j _).symm (j _ (L.change W η r r' δ h κ
      ((j _).symm x))))) = _
    rw [hj, L.change_change W η r r' r'' δ δ' δ'' h h' h'' κ κ' κ'' _ hκ]
    rfl
  · obtain ⟨x, hx, hs⟩ := L.smooth W η r h
    exact ⟨fun v => j _ (x v), fun v => ((j _).norm_map _).trans (hx v), hs⟩

end FurtherNotions
