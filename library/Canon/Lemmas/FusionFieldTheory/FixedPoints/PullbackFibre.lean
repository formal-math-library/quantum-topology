/-
Homotopy fibres of maps of fibre products.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeLifts
import Canon.Lemmas.FusionFieldTheory.FixedPoints.RelativeLift
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex

/-!
# Homotopy fibres of maps of fibre products

A map into the homotopy fibre of a map of fibre products is a pair of maps into those of its two
factors which agree in that of the base, and over a fibration an edge moves along a triangle of
the base with degenerate last side.

## Main results

* `FusionFieldTheory.exists_lift_hoFibre_pullback`: **maps into the fibre of a fibre product.**
* `FusionFieldTheory.hom_ext_hoFibre_pullback`: they are determined by their two factors.
* `FusionFieldTheory.exists_edge_of_triangle`: edges moved along triangles of the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra HigherCat MonoidalClosed

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

/-- Over a fibration an edge moves along a triangle with degenerate last side to an edge with the
same ends over the middle side. -/
theorem exists_edge_of_triangle {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (a : E _⦋1⦌)
    (s : B _⦋2⦌) (h₂ : B.δ 2 s = p.app _ a) (h₀ : B.δ 0 s = B.σ 0 (B.δ 0 (p.app _ a))) :
    ∃ a', (∀ i, E.δ i a' = E.δ i a) ∧ p.app _ a' = B.δ 1 s := by
  obtain ⟨φ, hφ, hφp⟩ := SSet.horn.IsCompatible.exists_lift (n := 1) (i := (1 : Fin 3))
    (f := fun j _ => SSet.yonedaEquiv.symm (![E.σ 0 (E.δ 0 a), a, a] j))
    (fun j k hj hk hjk => by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      exact congrArg SSet.yonedaEquiv.symm (SSet.δ_comp_σ_succ_apply 0 (E.δ 0 a)))
    p (SSet.yonedaEquiv.symm s) fun j hj => by
      rw [SSet.yonedaEquiv_symm_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      refine congrArg SSet.yonedaEquiv.symm ?_
      fin_cases j
      · exact (SSet.σ_naturality_apply p 0 (E.δ 0 a)).trans
          ((congrArg (B.σ 0) (SSet.δ_naturality_apply p 0 a)).trans h₀.symm)
      · exact absurd rfl hj
      · exact h₂.symm
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : E _⦋2⦌,
      (∀ j, j ≠ 1 → E.δ j σ = ![E.σ 0 (E.δ 0 a), a, a] j) ∧ p.app _ σ = s :=
    ⟨SSet.yonedaEquiv φ, fun j hj => by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ j hj, Equiv.apply_symm_apply],
      (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hφp).trans (Equiv.apply_symm_apply _ _))⟩
  refine ⟨E.δ 1 σ, fun i => ?_, (SSet.δ_naturality_apply p 1 σ).trans (congrArg _ hσp)⟩
  fin_cases i
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ).trans
      ((congrArg (E.δ 0) (hσ 0 (by decide))).trans (SSet.δ_comp_σ_self_apply 0 _))
  · exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).symm.trans
      (congrArg (E.δ 1) (hσ 2 (by decide)))

variable {K S B U S' B' U' : SSet.{u}} {f : S ⟶ B} {g : U ⟶ B} {f' : S' ⟶ B'} {g' : U' ⟶ B'}
  {s : S ⟶ S'} {b : B ⟶ B'} {v : U ⟶ U'} (hf : f ≫ b = s ≫ f') (hg : g ≫ b = v ≫ g')

/-- The map of homotopy fibres over a commutative square, at a named image. -/
abbrev hoFibreMapTo (hf : f ≫ b = s ≫ f') {x : S' _⦋0⦌} {w : B' _⦋0⦌}
    (h : f'.app (op ⦋0⦌) x = w) :
    hoPullback s (SSet.const x : Δ[0] ⟶ S') ⟶ hoPullback b (SSet.const w : Δ[0] ⟶ B') :=
  hoPullback.map f (𝟙 _) f' hf.symm (by rw [Category.id_comp, SSet.const_comp, h])

omit hg in
/-- Maps of homotopy fibres take strict vertices to strict vertices. -/
theorem hoFibreMapTo_strictVertex {x : S' _⦋0⦌} {w : B' _⦋0⦌} (h : f'.app (op ⦋0⦌) x = w)
    (y : S _⦋0⦌) (hy : s.app (op ⦋0⦌) y = x) :
    (hoFibreMapTo hf h).app (op ⦋0⦌) (strictVertex s y hy) =
      strictVertex b (f.app (op ⦋0⦌) y) (by
        rw [← NatTrans.comp_app_apply, hf, NatTrans.comp_app_apply, hy, h]) :=
  map_strictVertex _ _ _ _ y hy _

omit hf hg in
/-- Equal vertices give equal strict vertices. -/
theorem strictVertex_congr {x : S' _⦋0⦌} {y y' : S _⦋0⦌} {hy : s.app (op ⦋0⦌) y = x}
    {hy' : s.app (op ⦋0⦌) y' = x} (e : y = y') : strictVertex s y hy = strictVertex s y' hy' := by
  subst e
  rfl

/-- **Maps into the fibre of a fibre product.** Two maps into the homotopy fibres of the factors
with one image in that of the base come from a map into the homotopy fibre of the fibre
product. -/
theorem exists_lift_hoFibre_pullback (q : (pullback f' g') _⦋0⦌) {x : S' _⦋0⦌} {y : U' _⦋0⦌}
    (hx : (pullback.fst f' g').app (op ⦋0⦌) q = x) (hy : (pullback.snd f' g').app (op ⦋0⦌) q = y)
    {w : B' _⦋0⦌} (hxw : f'.app (op ⦋0⦌) x = w) (hyw : g'.app (op ⦋0⦌) y = w)
    (a : K ⟶ hoPullback s (SSet.const x : Δ[0] ⟶ S'))
    (c : K ⟶ hoPullback v (SSet.const y : Δ[0] ⟶ U'))
    (h : a ≫ hoFibreMapTo hf hxw = c ≫ hoFibreMapTo hg hyw) :
    ∃ r : K ⟶ hoPullback (pullback.map f g f' g' s v b hf hg)
        (SSet.const q : Δ[0] ⟶ pullback f' g'),
      r ≫ hoFibreMapTo (pullback.lift_fst _ _ _).symm hx = a ∧
        r ≫ hoFibreMapTo (pullback.lift_snd _ _ _).symm hy = c := by
  have e₀ : (a ≫ hoPullback.fst _ _) ≫ f = (c ≫ hoPullback.fst _ _) ≫ g := by
    simpa using congrArg (· ≫ hoPullback.fst _ _) h
  have e₁ : (a ≫ hoPullback.path _ _) ≫ (ihom Δ[1]).map f' =
      (c ≫ hoPullback.path _ _) ≫ (ihom Δ[1]).map g' := by
    simpa using congrArg (· ≫ hoPullback.path _ _) h
  let π := pullback.lift (uncurry (a ≫ hoPullback.path _ _)) (uncurry (c ≫ hoPullback.path _ _))
    (by rw [← uncurry_natural_right, ← uncurry_natural_right, e₁])
  have hπ₁ : curry π ≫ (ihom Δ[1]).map (pullback.fst f' g') = a ≫ hoPullback.path _ _ := by
    rw [← curry_natural_right, pullback.lift_fst, curry_uncurry]
  have hπ₂ : curry π ≫ (ihom Δ[1]).map (pullback.snd f' g') = c ≫ hoPullback.path _ _ := by
    rw [← curry_natural_right, pullback.lift_snd, curry_uncurry]
  refine ⟨hoPullback.mk (pullback.lift (a ≫ hoPullback.fst _ _) (c ≫ hoPullback.fst _ _) e₀)
    (SSet.stdSimplex.isTerminalObj₀.from _) (curry π) ?_ ?_, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, ← pathSpace.map_ev, reassoc_of% hπ₁, pullback.lift_fst,
        pullback.lift_fst_assoc, hoPullback.condition₀]
    · simp only [Category.assoc, ← pathSpace.map_ev, reassoc_of% hπ₂, pullback.lift_snd,
        pullback.lift_snd_assoc, hoPullback.condition₀]
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, ← pathSpace.map_ev, reassoc_of% hπ₁, ← hoPullback.condition₁,
        SSet.comp_const, SSet.const_comp, hx]
    · simp only [Category.assoc, ← pathSpace.map_ev, reassoc_of% hπ₂, ← hoPullback.condition₁,
        SSet.comp_const, SSet.const_comp, hy]
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · simpa using pullback.lift_fst _ _ _
    · simp [hπ₁]
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · simpa using pullback.lift_snd _ _ _
    · simp [hπ₂]

/-- Maps into the fibre of a fibre product agree when their factors do. -/
theorem hom_ext_hoFibre_pullback {q : (pullback f' g') _⦋0⦌} {x : S' _⦋0⦌} {y : U' _⦋0⦌}
    (hx : (pullback.fst f' g').app (op ⦋0⦌) q = x) (hy : (pullback.snd f' g').app (op ⦋0⦌) q = y)
    {r r' : K ⟶ hoPullback (pullback.map f g f' g' s v b hf hg)
      (SSet.const q : Δ[0] ⟶ pullback f' g')}
    (h₁ : r ≫ hoFibreMapTo (pullback.lift_fst _ _ _).symm hx =
      r' ≫ hoFibreMapTo (pullback.lift_fst _ _ _).symm hx)
    (h₂ : r ≫ hoFibreMapTo (pullback.lift_snd _ _ _).symm hy =
      r' ≫ hoFibreMapTo (pullback.lift_snd _ _ _).symm hy) : r = r' := by
  refine hoPullback.hom_ext (pullback.hom_ext ?_ ?_)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective (pullback.hom_ext ?_ ?_))
  · simpa using congrArg (· ≫ hoPullback.fst _ _) h₁
  · simpa using congrArg (· ≫ hoPullback.fst _ _) h₂
  · rw [← uncurry_natural_right, ← uncurry_natural_right]
    exact congrArg uncurry (by simpa using congrArg (· ≫ hoPullback.path _ _) h₁)
  · rw [← uncurry_natural_right, ← uncurry_natural_right]
    exact congrArg uncurry (by simpa using congrArg (· ≫ hoPullback.path _ _) h₂)

omit hf hg in
/-- Maps of homotopy fibres at named images compose. -/
theorem hoFibreMapTo_comp {A A' : SSet.{u}} {c : A ⟶ A'} {r : B ⟶ A} {r' : B' ⟶ A'}
    {t : S ⟶ A} {t' : S' ⟶ A'} (hf : f ≫ b = s ≫ f') (hr : r ≫ c = b ≫ r')
    (ht : t ≫ c = s ≫ t') (e : f ≫ r = t) (e' : f' ≫ r' = t') {x : S' _⦋0⦌} {w : B' _⦋0⦌}
    {z : A' _⦋0⦌} (hw : f'.app (op ⦋0⦌) x = w) (hz : r'.app (op ⦋0⦌) w = z)
    (hz' : t'.app (op ⦋0⦌) x = z) :
    hoFibreMapTo hf hw ≫ hoFibreMapTo hr hz = hoFibreMapTo ht hz' := by
  subst e e'
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp
  · simp
  · simp [← Functor.map_comp]

end FusionFieldTheory

end
