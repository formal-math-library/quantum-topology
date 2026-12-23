/-
Edges moved along fibrations.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeLift
import Canon.Lemmas.FusionFieldTheory.FixedPoints.PullbackFibre
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Edges moved along fibrations

Two lifts of one edge whose starts are joined over the start have ends joined over the end, also
relative to a finer projection when the coarser one is obtained from it by a map filling
triangles; and a point over a base is joined over it to the image of a point as soon as it is
joined to one at all.

## Main results

* `FusionFieldTheory.exists_edge_between_ends`: **the ends of two lifts.**
* `FusionFieldTheory.exists_point_over`: **points joined over the base.**
* `FusionFieldTheory.exists_loop_moved`: loops moved to a point joined over the base.
* `FusionFieldTheory.exists_hoFibreMap_π₀_eq`: **components of homotopy fibres met by a square.**
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {E E' B R : SSet.{u}}

/-- **The ends of two lifts.** Let `p ≫ θ` take two edges to one, their starts being joined over
the start, and let `p` take their ends to one point. When `θ` fills triangles, the ends are joined
over that point. -/
theorem exists_edge_between_ends (p : E ⟶ B) [Fibration p] (θ : B ⟶ R) [Fibration θ]
    (hθ : HasLiftingProperty (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι θ) {l₀ l₁ P : E _⦋1⦌}
    (hl : (p ≫ θ).app _ l₀ = (p ≫ θ).app _ l₁)
    (hP : (p ≫ θ).app _ P = R.σ 0 (R.δ 1 ((p ≫ θ).app _ l₀)))
    (hP₁ : E.δ 1 P = E.δ 1 l₀) (hP₀ : E.δ 0 P = E.δ 1 l₁) {b : B _⦋0⦌}
    (hb₀ : p.app _ (E.δ 0 l₀) = b) (hb₁ : p.app _ (E.δ 0 l₁) = b) :
    ∃ Q : E _⦋1⦌, p.app _ Q = B.σ 0 b ∧ E.δ 1 Q = E.δ 0 l₀ ∧ E.δ 0 Q = E.δ 0 l₁ := by
  let h := (p ≫ θ).app _ l₀
  -- the composite of the first edge and the second lift
  obtain ⟨x, hx, hxh⟩ := exists_horn_filler_over (n := 0) (p ≫ θ) 1 (R.σ 0 h) ![l₁, l₁, P]
    (fun j hj => by
      fin_cases j
      · exact hl.symm.trans (SSet.δ_comp_σ_self_apply 0 h).symm
      · exact absurd rfl hj
      · exact hP.trans (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) h).symm)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      exact hP₀.symm)
  -- moved along the first lift
  obtain ⟨y, hy, hyh⟩ := exists_horn_filler_over (n := 0) (p ≫ θ) 0 (R.σ 1 h)
    ![E.δ 1 x, E.δ 1 x, l₀]
    (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · refine Eq.trans ?_ (SSet.δ_comp_σ_self_apply 1 h).symm
        exact (SSet.δ_naturality_apply (p ≫ θ) 1 x).trans
          ((congrArg (R.δ 1) hxh).trans (SSet.δ_comp_σ_succ_apply 0 h))
      · exact (SSet.δ_comp_σ_succ_apply 1 h).symm)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      exact ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl x).symm.trans
        (congrArg (E.δ 1) (hx 2 (by decide)))).trans hP₁)
  let Q := E.δ 0 y
  have hQ₁ : E.δ 1 Q = E.δ 0 l₀ :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) y).symm.trans
      (congrArg (E.δ 0) (hy 2 (by decide)))
  have hQ₀ : E.δ 0 Q = E.δ 0 l₁ :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl y).symm.trans
      ((congrArg (E.δ 0) (hy 1 (by decide))).trans
        ((SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl x).trans
          (congrArg (E.δ 0) (hx 0 (by decide)))))
  have hQh : θ.app _ (p.app _ Q) = R.σ 0 (θ.app _ b) := by
    refine ((SSet.δ_naturality_apply (p ≫ θ) 0 y).trans (congrArg (R.δ 0) hyh)).trans ?_
    refine (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl h).trans (congrArg (R.σ 0) ?_)
    exact (SSet.δ_naturality_apply (p ≫ θ) 0 l₀).symm.trans (congrArg (θ.app _) hb₀)
  -- the triangle over the base
  obtain ⟨f, hf⟩ := SSet.boundary.exists_desc (n := 0)
    (fun j => SSet.yonedaEquiv.symm (![B.σ 0 b, B.σ 0 b, p.app _ Q] j))
    (fun j k hjk => by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      refine congrArg SSet.yonedaEquiv.symm ?_
      have e₀ := SSet.δ_comp_σ_self_apply 0 b
      have e₁ := SSet.δ_comp_σ_succ_apply 0 b
      have q₁ := (SSet.δ_naturality_apply p 1 Q).symm.trans ((congrArg (p.app _) hQ₁).trans hb₀)
      have q₀ := (SSet.δ_naturality_apply p 0 Q).symm.trans ((congrArg (p.app _) hQ₀).trans hb₁)
      fin_cases j <;> fin_cases k <;> simp at hjk
      · exact e₀.trans e₀.symm
      · exact e₁.trans q₀.symm
      · exact e₁.trans q₁.symm)
  have sq : CommSq f (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι θ (SSet.const (θ.app _ b)) := by
    refine ⟨SSet.boundary.hom_ext fun j => ?_⟩
    rw [SSet.boundary.ι_ι_assoc, SSet.comp_const, reassoc_of% (hf j), SSet.yonedaEquiv_symm_comp,
      ← yonedaEquiv_symm_σ]
    refine congrArg SSet.yonedaEquiv.symm ?_
    fin_cases j
    · exact SSet.σ_naturality_apply θ 0 b
    · exact SSet.σ_naturality_apply θ 0 b
    · exact hQh
  let s := SSet.yonedaEquiv sq.lift
  have hs : ∀ j, B.δ j s = ![B.σ 0 b, B.σ 0 b, p.app _ Q] j := fun j => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι_assoc, sq.fac_left, hf j,
      Equiv.apply_symm_apply]
  obtain ⟨Q', hQ', hQ'p⟩ := exists_edge_of_triangle p Q s (hs 2) ((hs 0).trans
    (congrArg (B.σ 0) ((SSet.δ_naturality_apply p 0 Q).symm.trans
      ((congrArg (p.app _) hQ₀).trans hb₁)).symm))
  exact ⟨Q', hQ'p.trans (hs 1), (hQ' 1).trans hQ₁, (hQ' 0).trans hQ₀⟩

/-- **Points joined over the base.** For a map `θ` over a base between fibrations, a point joined
by an edge to the image of a point is joined over the base to the image of a point of the component
of that point over its own image. -/
theorem exists_point_over {p : E ⟶ R} [Fibration p] {p' : E' ⟶ R} [Fibration p'] {θ : E ⟶ E'}
    (w : θ ≫ p' = p) (z₀ : E _⦋0⦌) {y : E' _⦋0⦌} (a : E' _⦋1⦌)
    (ha₁ : E'.δ 1 a = θ.app _ z₀) (ha₀ : E'.δ 0 a = y) :
    ∃ (z : E _⦋0⦌) (P : E' _⦋1⦌), SSet.π₀.mk z = SSet.π₀.mk z₀ ∧ p.app _ z = p'.app _ y ∧
      E'.δ 1 P = θ.app _ z ∧ E'.δ 0 P = y ∧ p'.app _ P = R.σ 0 (p'.app _ y) := by
  let g := p'.app _ a
  obtain ⟨A, hA₁, hA⟩ := exists_edge_lift p g z₀ (by
    rw [← w, NatTrans.comp_app_apply, ← ha₁]
    exact SSet.δ_naturality_apply p' 1 a)
  have hθA : p'.app _ (θ.app _ A) = g := by
    rw [← NatTrans.comp_app_apply, w, hA]
  obtain ⟨x, hx, hxg⟩ := exists_horn_filler_over (n := 0) p' 0 (R.σ 1 g) ![a, a, θ.app _ A]
    (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact (SSet.δ_comp_σ_self_apply 1 g).symm
      · exact hθA.trans (SSet.δ_comp_σ_succ_apply 1 g).symm)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      exact ha₁.trans ((congrArg (θ.app _) hA₁).symm.trans (SSet.δ_naturality_apply θ 1 A)))
  refine ⟨E.δ 0 A, E'.δ 0 x, (SSet.π₀.sound (SSet.Edge.mk A hA₁ rfl)).symm, ?_, ?_, ?_, ?_⟩
  · rw [← ha₀]
    exact (SSet.δ_naturality_apply p 0 A).trans
      ((congrArg (R.δ 0) hA).trans (SSet.δ_naturality_apply p' 0 a).symm)
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) x).symm.trans
      ((congrArg (E'.δ 0) (hx 2 (by decide))).trans (SSet.δ_naturality_apply θ 0 A).symm)
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl x).symm.trans
      ((congrArg (E'.δ 0) (hx 1 (by decide))).trans ha₀)
  · refine ((SSet.δ_naturality_apply p' 0 x).trans (congrArg (R.δ 0) hxg)).trans ?_
    refine (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl g).trans (congrArg (R.σ 0) ?_)
    exact (SSet.δ_naturality_apply p' 0 a).symm.trans (congrArg (p'.app _) ha₀)

/-- A loop at the end of an edge over a degenerate one gives a loop at its start over the same
edge of the base. -/
theorem exists_loop_moved (p : E ⟶ B) [Fibration p] (P l : E _⦋1⦌) (hl : ∀ i, E.δ i l = E.δ 0 P)
    (hP : p.app _ P = B.σ 0 (p.app _ (E.δ 0 P))) :
    ∃ c : E _⦋1⦌, (∀ i, E.δ i c = E.δ 1 P) ∧ p.app _ c = p.app _ l := by
  let g := p.app _ l
  have hg : ∀ i, B.δ i g = p.app _ (E.δ 0 P) := fun i =>
    (SSet.δ_naturality_apply p i l).symm.trans (congrArg (p.app _) (hl i))
  obtain ⟨x, hx, hxg⟩ := exists_horn_filler_over (n := 0) p 1 (B.σ 0 g) ![l, l, P]
    (fun j hj => by
      fin_cases j
      · exact (SSet.δ_comp_σ_self_apply 0 g).symm
      · exact absurd rfl hj
      · refine hP.trans (Eq.trans ?_
          (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) g).symm)
        exact congrArg (B.σ 0) (hg 1).symm)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      exact hl 1)
  have hc : p.app _ (E.δ 1 x) = g := (SSet.δ_naturality_apply p 1 x).trans
    ((congrArg (B.δ 1) hxg).trans (SSet.δ_comp_σ_succ_apply 0 g))
  have hx₀ : E.δ 0 (E.δ 1 x) = E.δ 0 P :=
    (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl x).trans
      ((congrArg (E.δ 0) (hx 0 (by decide))).trans (hl 0))
  have hx₁ : E.δ 1 (E.δ 1 x) = E.δ 1 P :=
    (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl x).symm.trans
      (congrArg (E.δ 1) (hx 2 (by decide)))
  obtain ⟨y, hy, hyg⟩ := exists_horn_filler_over (n := 0) p 2 (B.σ 1 g) ![P, E.δ 1 x, P]
    (fun j hj => by
      fin_cases j
      · refine hP.trans (Eq.trans ?_
          (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl g).symm)
        exact congrArg (B.σ 0) (hg 0).symm
      · exact hc.trans (SSet.δ_comp_σ_self_apply 1 g).symm
      · exact absurd rfl hj)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      exact hx₀.symm)
  refine ⟨E.δ 2 y, fun i => ?_, ?_⟩
  · fin_cases i
    · exact (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) y).trans
        (congrArg (E.δ 1) (hy 0 (by decide)))
    · exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl y).trans
        ((congrArg (E.δ 1) (hy 1 (by decide))).trans hx₁)
  · exact (SSet.δ_naturality_apply p 2 y).trans
      ((congrArg (B.δ 2) hyg).trans (SSet.δ_comp_σ_succ_apply 1 g))

/-- **Components of homotopy fibres met by a square.** Let the homotopy fibres of `p₁` fill
boundaries of positive dimension. A point of the homotopy fibre of `Q` whose point is joined to
the image of a point of `E₂` is in the component of the image of a point of that of `P` over that
point. -/
theorem exists_hoFibreMap_π₀_eq {E₂ B₂ E₁ B₁ : SSet.{u}} [SSet.KanComplex B₂] [SSet.KanComplex B₁]
    {p₂ : E₂ ⟶ B₂} {p₁ : E₁ ⟶ B₁} {P : E₂ ⟶ E₁} {Q : B₂ ⟶ B₁} (hsq : P ≫ p₁ = p₂ ≫ Q)
    (h₁ : LiftsFrom (hoPullback.snd p₁ (𝟙 B₁)) 1) (v₁ : E₁ _⦋0⦌) (x : E₂ _⦋0⦌)
    (y : (hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁)) _⦋0⦌)
    (hx : SSet.π₀.mk ((hoPullback.fst Q _).app (op ⦋0⦌) y) = SSet.π₀.mk (p₂.app (op ⦋0⦌) x)) :
    ∃ z : (hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁)) _⦋0⦌,
      (hoPullback.fst P _).app (op ⦋0⦌) z = x ∧
        SSet.π₀.mk ((hoFibreMap hsq v₁).app (op ⦋0⦌) z) = SSet.π₀.mk y := by
  have := kanComplex_stdSimplex_zero.{u}
  -- move the point to the image
  let F := hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁)
  have : Fibration (hoPullback.fst Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁)) :=
    fibration_hoPullback_fst _ _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq B₂ hx
  obtain ⟨a, ha₁, ha⟩ := exists_edge_lift (hoPullback.fst Q _) e.edge y e.src_eq.symm
  let y₀ : Δ[0] ⟶ F := SSet.yonedaEquiv.symm (F.δ 0 a)
  have hy₀ : y₀ ≫ hoPullback.fst _ _ = SSet.const (p₂.app (op ⦋0⦌) x) := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm ?_).trans (SSet.yonedaEquiv_symm_zero _))
    exact (SSet.δ_naturality_apply (hoPullback.fst Q _) 0 a).trans
      ((congrArg (B₂.δ 0) ha).trans e.tgt_eq)
  obtain ⟨β, hβ⟩ := pathSpace.exists_ofHom_eq (y₀ ≫ hoPullback.path _ _)
  have hβ₀ : intervalVertex 0 ≫ β = SSet.const (p₁.app (op ⦋0⦌) (P.app (op ⦋0⦌) x)) := by
    rw [intervalVertex, ← pathSpace.ofHom_ev, hβ, Category.assoc, ← hoPullback.condition₀,
      reassoc_of% hy₀, SSet.const_comp, ← NatTrans.comp_app_apply p₂, ← hsq,
      NatTrans.comp_app_apply]
  have hβ₁ : intervalVertex 1 ≫ β = SSet.const (p₁.app (op ⦋0⦌) v₁) := by
    rw [intervalVertex, ← pathSpace.ofHom_ev, hβ, Category.assoc, ← hoPullback.condition₁,
      SSet.comp_const, SSet.comp_const]
  -- lift its path
  let l : E₁ ⟶ hoPullback p₁ (𝟙 B₁) := hoPullback.lift (a := 𝟙 E₁) (b := p₁) (by simp)
  let ends : Fin 2 → E₁ _⦋0⦌ := ![v₁, P.app (op ⦋0⦌) x]
  obtain ⟨c, hc⟩ := SSet.boundary.exists_desc₁
    fun j => (SSet.const (ends j) : Δ[0] ⟶ E₁) ≫ l
  have := h₁ 1 le_rfl
  have sq : CommSq c (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (hoPullback.snd p₁ (𝟙 B₁)) β := by
    refine ⟨SSet.boundary.hom_ext fun j => ?_⟩
    rw [reassoc_of% (hc j), SSet.boundary.ι_ι_assoc, hoPullback.lift_snd, SSet.const_comp]
    fin_cases j
    · exact hβ₁.symm.trans (congrArg (· ≫ β) SSet.stdSimplex.δ_zero_eq_const.symm)
    · exact hβ₀.symm.trans (congrArg (· ≫ β) SSet.stdSimplex.δ_one_eq_const.symm)
  have hend : ∀ j : Fin 2, SSet.stdSimplex.δ j ≫ sq.lift = SSet.const (ends j) ≫ l := fun j => by
    rw [← SSet.boundary.ι_ι_assoc, sq.fac_left, hc]
  let γ := sq.lift ≫ hoPullback.fst _ _
  have hγ₀ : intervalVertex 0 ≫ γ = SSet.const (P.app (op ⦋0⦌) x) := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, ← Category.assoc, hend, Category.assoc,
      hoPullback.lift_fst, Category.comp_id]
    rfl
  have hγ₁ : intervalVertex 1 ≫ γ = SSet.const v₁ := by
    rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, ← Category.assoc, hend, Category.assoc,
      hoPullback.lift_fst, Category.comp_id]
    rfl
  let z : Δ[0] ⟶ hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁) :=
    hoPullback.mk (SSet.const x) (𝟙 _) (pathSpace.ofHom γ)
      (by rw [pathSpace.ofHom_ev, SSet.const_comp]; exact hγ₀.symm)
      (by rw [pathSpace.ofHom_ev, Category.id_comp]; exact hγ₁.symm)
  -- the square is the edge between the two points
  let S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B₁ :=
    (β_ _ _).hom ≫ uncurry (sq.lift ≫ hoPullback.path p₁ (𝟙 B₁))
  have hS : ∀ (j : Fin 2) (v : Fin 2), SSet.stdSimplex.δ j = intervalVertex v →
      pathSpace.incl (Δ[1] : SSet.{u}) v ≫ (β_ _ _).hom ≫
        uncurry (sq.lift ≫ hoPullback.path p₁ (𝟙 B₁)) =
      SSet.const (p₁.app (op ⦋0⦌) (ends j)) := by
    intro j v hjv
    have h : pathSpace.incl (Δ[1] : SSet.{u}) v ≫ (β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          (Δ[1] : SSet.{u}) ◁ intervalVertex v := by
      ext n t <;> rfl
    rw [reassoc_of% h, ← uncurry_natural_left, ← hjv, ← Category.assoc (SSet.stdSimplex.δ j),
      hend, Category.assoc, hoPullback.lift_path, Category.id_comp, ← Category.assoc,
      SSet.const_comp, uncurry_natural_left, pathSpace.const, uncurry_curry,
      whiskerLeft_snd, lift_snd_assoc, SSet.comp_const]
  let L : Δ[1] ⟶ F := hoPullback.mk (SSet.const (p₂.app (op ⦋0⦌) x))
    (SSet.stdSimplex.isTerminalObj₀.from _) (curry S)
    (by
      rw [pathSpace.comp_ev, uncurry_curry, SSet.const_comp]
      refine Eq.trans ?_ (hS 1 0 SSet.stdSimplex.δ_one_eq_const).symm
      refine congrArg SSet.const ?_
      change Q.app _ (p₂.app _ x) = p₁.app _ (P.app _ x)
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hsq])
    (by
      rw [pathSpace.comp_ev, uncurry_curry, SSet.comp_const]
      exact (hS 0 1 SSet.stdSimplex.δ_zero_eq_const).symm)
  have hL₀ : intervalVertex 0 ≫ L = z ≫ hoFibreMap hsq v₁ := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst, SSet.comp_const, Category.assoc, hoPullback.map_fst,
        hoPullback.mk_fst_assoc, SSet.const_comp]
    · rw [Category.assoc, hoPullback.mk_path, Category.assoc, hoPullback.map_path,
        hoPullback.mk_path_assoc, ← curry_natural_left, pathSpace.ofHom, ← curry_natural_right]
      refine congrArg curry ?_
      have h : (Δ[1] : SSet.{u}) ◁ intervalVertex 0 ≫ (β_ _ _).hom =
          fst _ Δ[0] ≫ pathSpace.incl (Δ[1] : SSet.{u}) 0 := by
        ext n t <;> rfl
      rw [reassoc_of% h, ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀,
        Category.assoc]
      rfl
  have hL₁ : intervalVertex 1 ≫ L = y₀ := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst, SSet.comp_const, hy₀]
    · rw [Category.assoc, hoPullback.mk_path, ← hβ, ← curry_natural_left, pathSpace.ofHom]
      refine congrArg curry ?_
      have h : (Δ[1] : SSet.{u}) ◁ intervalVertex 1 ≫ (β_ _ _).hom =
          fst _ Δ[0] ≫ pathSpace.incl (Δ[1] : SSet.{u}) 1 := by
        ext n t <;> rfl
      rw [reassoc_of% h, ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁,
        Category.comp_id, sq.fac_right]
  refine ⟨SSet.yonedaEquiv z, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, ← hL₀, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    refine (SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv L) ?_ ?_)).trans
      (SSet.π₀.sound (SSet.Edge.mk a ha₁ rfl)).symm
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
      exact ((SSet.yonedaEquiv_comp _ _).trans (by rw [SSet.yonedaEquiv_const]))
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const, hL₁,
        Equiv.apply_symm_apply]

end FusionFieldTheory

end
