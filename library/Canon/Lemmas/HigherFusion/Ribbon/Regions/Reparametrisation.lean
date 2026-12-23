import Canon.Lemmas.HigherFusion.Ribbon.Regions.Simplices

/-!
# Changes of the further parameters of framed maps

A smooth map of the spaces of further parameters acts on the spaces of framed maps of regions, and a
smooth homotopy of such maps is a homotopy over the simplex.  Spaces of parameters contract, so that
framed maps are, up to homotopy, constant in the further parameters.

## Main definitions

* `HigherFusion.Region.reparam`: the action.

## Main results

* `HigherFusion.Region.isFibreHomotopy_reparam`
* `HigherFusion.Region.isFibreHomotopy_reparam_const`
-/

open CategoryTheory Simplicial Opposite HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion

namespace ParameterSpace

variable {P Q S : ParameterSpace}

/-- Smooth maps compose. -/
theorem IsSmooth.comp {g : Q.Point → S.Point} {f : P.Point → Q.Point} (hg : IsSmooth g)
    (hf : IsSmooth f) : IsSmooth fun s => g (f s) := by
  have h := ContDiff.comp (g := fun v => S.vec (g (Q.retract v))) hg hf
  simp only [Function.comp_def, Q.retract_vec] at h
  exact h

/-- The first projection is smooth. -/
theorem isSmooth_fst : IsSmooth (P := P.prod Q) (Q := P) Prod.fst :=
  P.contDiff_vec_retract.comp contDiff_fst

/-- The second projection is smooth. -/
theorem isSmooth_snd : IsSmooth (P := P.prod Q) (Q := Q) Prod.snd :=
  Q.contDiff_vec_retract.comp contDiff_snd

/-- Constant maps are smooth. -/
theorem isSmooth_const (s : Q.Point) : IsSmooth (P := P) fun _ => s :=
  contDiff_const

end ParameterSpace

namespace Region

open ParameterSpace (IsSmooth isSmooth_const isSmooth_snd simplex line)

variable {p l : ℕ} {R : Region (simplex l)} {K : Region (simplex 0)} {E E' : ParameterSpace}

namespace MapSimplex

/-- A simplex of framed maps with the further parameters `g`. -/
def reparam (a : MapSimplex R K E' p) (g : ((simplex p).prod E).Point → E'.Point)
    (hg : IsSmooth g) : MapSimplex R K E p where
  param := a.param
  U := {x | (x.1, x.2.1, g x.2) ∈ a.U}
  ψ x := a.ψ (x.1, x.2.1, g x.2)
  frame x := a.frame (x.1, x.2.1, g x.2)
  isFramedMap := Map.isFramedMap_pull (P := (simplex p).prod E) a.toMap (g := fun s => (s.1, g s))
    (((contDiff_retractToSimplex p).comp contDiff_fst).prodMk hg)

/-- Framed maps with the same further parameters are equal. -/
theorem reparam_congr (a : MapSimplex R K E' p) {g g' : ((simplex p).prod E).Point → E'.Point}
    (hg : IsSmooth g) (hg' : IsSmooth g') (h : ∀ s, g s = g' s) :
    a.reparam g hg = a.reparam g' hg' := by
  obtain rfl := funext h
  rfl

end MapSimplex

/-- A smooth map of the further parameters acts on framed maps. -/
def reparam (κ : E.Point → E'.Point) (hκ : IsSmooth κ) : mapSSet R K E' ⟶ mapSSet R K E where
  app _ := TypeCat.ofHom fun a => a.reparam (fun s => κ s.2) (hκ.comp isSmooth_snd)
  naturality _ _ _ := rfl

/-- **Smoothly homotopic maps of the further parameters act by maps that are homotopic over the
simplex.** -/
theorem isFibreHomotopy_reparam {κ : (E.prod line).Point → E'.Point} (hκ : IsSmooth κ)
    {κ₀ κ₁ : E.Point → E'.Point} (hκ₀ : IsSmooth κ₀) (hκ₁ : IsSmooth κ₁)
    (h₀ : ∀ t, κ (t, 0) = κ₀ t) (h₁ : ∀ t, κ (t, 1) = κ₁ t) :
    IsFibreHomotopy (mapProj R K E') (mapProj R K E) (reparam κ₀ hκ₀) (reparam κ₁ hκ₁) := by
  have h (L : SimplexCategoryᵒᵖ) (β : (Δ[1] : SSet.{0}).obj L) :
      IsSmooth (P := (simplex L.unop.len).prod E) fun s => κ (s.2, clock β s.1) := by
    refine hκ.comp (Q := E.prod line) (?_ : ContDiff ℝ ∞ _)
    exact (E.contDiff_vec_retract.comp contDiff_snd).prodMk ((contDiff_clock β).comp contDiff_fst)
  refine ⟨{
    app L := TypeCat.ofHom fun z => MapSimplex.reparam z.1 _ (h L z.2)
    naturality L L' f := ?_ }, rfl, ?_, ?_⟩
  · ext z : 3
    let α := f.unop.toOrderHom
    exact (z.1.restrict α).reparam_congr (h L' _) ((h L z.2).comp (isSmooth_mapParam E α))
      fun s => congrArg (fun u => κ (s.2, u)) (clock_map α z.2 s.1)
  · ext L a : 4
    exact a.reparam_congr (h L _) (hκ₀.comp isSmooth_snd) fun s =>
      (congrArg (fun u => κ (s.2, u)) (clock_const_zero s.1)).trans (h₀ s.2)
  · ext L a : 4
    exact a.reparam_congr (h L _) (hκ₁.comp isSmooth_snd) fun s =>
      (congrArg (fun u => κ (s.2, u)) (clock_const_one s.1)).trans (h₁ s.2)

/-- **Framed maps are homotopic over the simplex to those that are constant in the further
parameters.** -/
theorem isFibreHomotopy_reparam_const (t₀ : E.Point) :
    IsFibreHomotopy (mapProj R K E) (mapProj R K E) (𝟙 _)
      (reparam (fun _ => t₀) (isSmooth_const t₀)) := by
  refine isFibreHomotopy_reparam (κ₀ := id)
    (κ := fun s => E.retract (E.vec s.1 + s.2 • (E.vec t₀ - E.vec s.1)))
    ?_ E.contDiff_vec_retract (isSmooth_const t₀) (fun t => ?_) fun t => ?_
  · have h := E.contDiff_vec_retract
    have h' : ContDiff ℝ ∞ fun v : E.Vec × ℝ => E.vec (E.retract v.1) := h.comp contDiff_fst
    exact h.comp (h'.add (contDiff_snd.smul (contDiff_const.sub h')))
  · simp [E.retract_vec]
  · simp [E.retract_vec]

end Region

end HigherFusion

end
