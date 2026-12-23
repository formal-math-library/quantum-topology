/-
Loops at one vertex over those of the base of a fibration.
-/
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Loops at one vertex over those of the base

For the projection of a homotopy fibre product, a loop of the base lifts to a loop at a point of
the fibre as soon as the correspondence of components along it fixes the component of that point.

## Main results

* `FusionFieldTheory.exists_edge_comp_fibre`: an edge composed with one of the fibre.
* `FusionFieldTheory.exists_edge_of_pathEquiv`: **loops over those of the base.**
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]

/-- An edge followed by an edge over a degenerate one lifts the image of the first. -/
theorem exists_edge_comp_fibre (a c : E _⦋1⦌) (h : E.δ 0 a = E.δ 1 c)
    (hc : p.app _ c = B.σ 0 (B.δ 0 (p.app _ a))) :
    ∃ b, E.δ 1 b = E.δ 1 a ∧ E.δ 0 b = E.δ 0 c ∧ p.app _ b = p.app _ a := by
  obtain ⟨φ, hφ, hφp⟩ := SSet.horn.IsCompatible.exists_lift (n := 1) (i := (1 : Fin 3))
    (f := fun j _ => SSet.yonedaEquiv.symm (![c, c, a] j))
    (fun j k hj hk hjk => by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      exact congrArg SSet.yonedaEquiv.symm h.symm)
    p (SSet.yonedaEquiv.symm (B.σ 1 (p.app _ a))) fun j hj => by
      rw [SSet.yonedaEquiv_symm_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      refine congrArg SSet.yonedaEquiv.symm ?_
      fin_cases j
      · exact hc.trans (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).symm
      · exact absurd rfl hj
      · exact (SSet.δ_comp_σ_succ_apply 1 _).symm
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : E _⦋2⦌, (∀ j, j ≠ 1 → E.δ j σ = ![c, c, a] j) ∧
      p.app _ σ = B.σ 1 (p.app _ a) :=
    ⟨SSet.yonedaEquiv φ, fun j hj => by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ j hj, Equiv.apply_symm_apply],
      (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hφp).trans (Equiv.apply_symm_apply _ _))⟩
  refine ⟨E.δ 1 σ, ?_, ?_, ?_⟩
  · exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).symm.trans
      (congrArg (E.δ 1) (hσ 2 (by decide)))
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ).trans
      (congrArg (E.δ 0) (hσ 0 (by decide)))
  · rw [SSet.δ_naturality_apply, hσp]
    exact SSet.δ_comp_σ_self_apply 1 _

variable {X Z T : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Z]

/-- **Loops over those of the base.** A loop in the base of the projection of a homotopy fibre
product lifts to a loop at a point of the fibre whose component the correspondence along the
loop fixes. -/
theorem exists_edge_of_pathEquiv (f : X ⟶ Z) (k : T ⟶ Z) {u : T _⦋0⦌} (e : T _⦋1⦌)
    (hu : ∀ i, T.δ i e = u)
    (v : (hoPullback f (SSet.const (k.app (op ⦋0⦌) u) : Δ[0] ⟶ Z)) _⦋0⦌)
    (h₀ : SSet.const (k.app (op ⦋0⦌) u) ≫ 𝟙 Z = intervalVertex 0 ≫ SSet.yonedaEquiv.symm e ≫ k)
    (h₁ : SSet.const (k.app (op ⦋0⦌) u) ≫ 𝟙 Z = intervalVertex 1 ≫ SSet.yonedaEquiv.symm e ≫ k)
    (hv : hoPullback.pathEquiv f (SSet.yonedaEquiv.symm e ≫ k) h₀ h₁ (SSet.π₀.mk v) =
      SSet.π₀.mk v) :
    ∃ a : (hoPullback f k) _⦋1⦌,
      (∀ i, (hoPullback f k).δ i a = (hoPullback.map (f := f) (𝟙 X) (SSet.const u) (𝟙 Z)
        (by simp) (by rw [Category.comp_id, SSet.const_comp])).app (op ⦋0⦌) v) ∧
      (hoPullback.snd f k).app (op ⦋1⦌) a = e := by
  have := fibration_hoPullback_snd f k
  let q := hoPullback.snd f k
  let ι := hoPullback.map (f := f) (g := (SSet.const (k.app (op ⦋0⦌) u) : Δ[0] ⟶ Z)) (f' := f)
    (g' := k) (𝟙 X) (SSet.const u) (𝟙 Z) (by simp) (by rw [Category.comp_id, SSet.const_comp])
  have hι : ι ≫ q = SSet.const u := (hoPullback.map_snd _ _ _ _ _).trans (SSet.comp_const _ _)
  -- lift the loop from the point
  obtain ⟨φ, hφ, hφp⟩ := SSet.horn.IsCompatible.exists_lift (n := 0) (i := (0 : Fin 2))
    (f := fun _ _ => SSet.const (ι.app _ v)) (by simp) q (SSet.yonedaEquiv.symm e) fun j hj => by
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hu, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp, ← NatTrans.comp_app_apply, hι, const_app_vertex]
  let w : (Δ[0] : SSet.{u}) ⟶ hoPullback f k := SSet.stdSimplex.δ 0 ≫ φ
  have sq := isPullback_hoPullback_map_snd_of_eq (SSet.const u : Δ[0] ⟶ T) f k
    (g' := (SSet.const (k.app (op ⦋0⦌) u) : Δ[0] ⟶ Z)) (by rw [Category.comp_id, SSet.const_comp])
  let v' : (Δ[0] : SSet.{u}) ⟶ hoPullback f (SSet.const (k.app (op ⦋0⦌) u) : Δ[0] ⟶ Z) :=
    sq.lift w (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, hφp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hu,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const])
  have hv' : v' ≫ ι = w := sq.lift_fst _ _ _
  -- it joins the point to the end in the fibre product with the loop
  have sq' := isPullback_hoPullback_map_snd (SSet.yonedaEquiv.symm e) f k
  let α := sq'.lift φ (𝟙 _) (hφp.trans (Category.id_comp _).symm)
  have hα : ∀ (i : Fin 2) (j : Fin 2) (c : (Δ[0] : SSet.{u}) ⟶ hoPullback f
      (SSet.const (k.app (op ⦋0⦌) u) : Δ[0] ⟶ Z))
      (hc : c ≫ ι = SSet.stdSimplex.δ j ≫ φ) (hj : SSet.stdSimplex.δ j = intervalVertex i)
      (h : SSet.const (k.app (op ⦋0⦌) u) ≫ 𝟙 Z =
        intervalVertex i ≫ SSet.yonedaEquiv.symm e ≫ k),
      c ≫ hoPullback.map (f := f) (f' := f) (𝟙 X) (intervalVertex i) (𝟙 Z) (by simp) h =
        SSet.stdSimplex.δ j ≫ α := fun i j c hc hj h => by
    refine sq'.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (SSet.stdSimplex.δ j ≫ ·) (sq'.lift_fst _ _ _))).symm)
      refine Eq.trans ?_ hc
      refine congrArg (c ≫ ·) (hoPullback.hom_ext (by simp [ι]) ?_ (by simp [ι]))
      rw [Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc, hι, ← hj,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hu, SSet.yonedaEquiv_symm_zero]
      rw [SSet.comp_const]
    · rw [Category.assoc, hoPullback.map_snd, Category.assoc, sq'.lift_snd, Category.comp_id,
        ← Category.assoc, hj, ← SSet.stdSimplex.isTerminalObj₀.hom_ext (𝟙 _) (c ≫ _),
        Category.id_comp]
  have hjoin : hoPullback.pathEquiv f (SSet.yonedaEquiv.symm e ≫ k) h₀ h₁ (SSet.π₀.mk v) =
      SSet.π₀.mk (SSet.yonedaEquiv v') := by
    rw [hoPullback.pathEquiv_eq_iff, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp,
      hα 1 0 v' hv' SSet.stdSimplex.δ_zero_eq_const h₁]
    conv_lhs => rw [← SSet.yonedaEquiv_const v, ← SSet.yonedaEquiv_comp,
      hα 0 1 (SSet.const v) (by rw [hφ 1 (by decide), SSet.const_comp])
        SSet.stdSimplex.δ_one_eq_const h₀, SSet.stdSimplex.yonedaEquiv_δ_comp]
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact SSet.π₀.sound (SSet.Edge.mk' _)
  -- so the end is joined to the point in the fibre
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback f (SSet.const (k.app (op ⦋0⦌) u) : Δ[0] ⟶ Z)) :=
    kanComplex_hoPullback _ _
  obtain ⟨c⟩ := nonempty_edge_of_π₀_mk_eq _ (hjoin.symm.trans hv)
  obtain ⟨a, ha₁, ha₀, hap⟩ := exists_edge_comp_fibre q (SSet.yonedaEquiv φ)
    (ι.app _ c.edge) (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.δ_naturality_apply, c.src_eq,
        ← SSet.yonedaEquiv_comp, hv'])
    (by
      rw [← NatTrans.comp_app_apply, hι, ← SSet.yonedaEquiv_comp, hφp, Equiv.apply_symm_apply,
        hu]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => T.map g.op u) (Subsingleton.elim _ _))
  refine ⟨a, fun i => ?_, ?_⟩
  · fin_cases i
    · exact ha₀.trans ((SSet.δ_naturality_apply ι 0 _).symm.trans (congrArg _ c.tgt_eq))
    · refine ha₁.trans ?_
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ 1 (by decide), SSet.yonedaEquiv_const]
  · exact hap.trans ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hφp).trans (Equiv.apply_symm_apply _ _)))

end FusionFieldTheory

end
