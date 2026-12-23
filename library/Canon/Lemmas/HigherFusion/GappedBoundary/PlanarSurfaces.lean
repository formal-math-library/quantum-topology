/-
Planar surfaces as families of planar bordisms.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Surfaces

/-!
# Planar surfaces as families of planar bordisms

The bordism of a planar surface is that of a family of functions, and so it is determined by the
heights.

* `AdditionalLemmas.Discs.toTuple_eq_framedGraph`: the bordism of a family of functions is its framed
  graph.
* `AdditionalLemmas.Discs.SurfaceFamily.ofHeights`: the surfaces with given heights.
* `AdditionalLemmas.Discs.SurfaceFamily.bordism_ext`: surfaces with the same heights.
* `AdditionalLemmas.Discs.SurfaceFamily.restrict`: faces of a simplex of surfaces.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

namespace Discs

/-- The framed graph of a family of planar bordisms. -/
theorem toTuple_eq_framedGraph {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (P : PlanarFamily m k l)
    (β : Fin m) : P.toTuple.1.2 β = framedGraph P.I fun p q => P.h β (p, q) := by
  ext z
  refine P.mem_graphInf.trans ⟨?_, ?_⟩
  · rintro ⟨x, u, ⟨hx, hu⟩, hz⟩
    exact ⟨x, u, hx.2, hx.1, (P.fderiv_slice β (x.2.2.1, x.1 0, x.2.1 0) _).trans
      ((P.mem_verticalSpace hx u).1 hu), hz⟩
  · rintro ⟨x, u, hx, hx', hu, hz⟩
    exact ⟨x, u, ⟨⟨hx', hx⟩, (P.mem_verticalSpace ⟨hx', hx⟩ u).2
      ((P.fderiv_slice β (x.2.2.1, x.1 0, x.2.1 0) _).symm.trans hu)⟩, hz⟩

/-- A cut at circles round discs. -/
theorem hasCircles_iff {D : Set ((ℝ × ℝ) × ℝ × ℝ)} {c : ℝ} {h : ℝ × ℝ → ℝ} :
    HasCircles D c h ↔ IsCut (fun d : D => discHeight d.1) c h :=
  ⟨fun H => ⟨fun {d q} h0 h1 => H.1 d.1 d.2 q h0 h1, fun {d q} h0 => H.2.1 d.1 d.2 q h0,
      fun {q} h0 => H.2.2 q fun d hd => h0 ⟨d, hd⟩⟩,
    fun H => ⟨fun d hd _ => H.near (i := ⟨d, hd⟩), fun d hd _ => H.below (i := ⟨d, hd⟩),
      fun _ h0 => H.above fun d => h0 d.1 d.2⟩⟩

/-- A cut at the bounding circle. -/
theorem hasCircles_boundingDisc_iff {h : ℝ × ℝ → ℝ} :
    HasCircles {((64, 64), 0, 1 / 2)} 0 h ↔ IsCut (fun _ : Unit => circleHeight) 0 h := by
  rw [hasCircles_iff, circleHeight_eq_discHeight]
  let D : Set ((ℝ × ℝ) × ℝ × ℝ) := {((64, 64), 0, 1 / 2)}
  refine ⟨fun H => IsCut.of_surjective (φ := fun _ : D => ()) (fun _ => ⟨⟨_, rfl⟩, rfl⟩) ?_,
    fun H => IsCut.of_surjective (φ := fun _ : Unit => ⟨_, rfl⟩) (fun ⟨_, rfl⟩ => ⟨(), rfl⟩) H⟩
  convert H using 1
  funext ⟨d, hd⟩
  obtain rfl := hd
  rfl

namespace SurfaceFamily

variable {l l' : ℕ}

section OfHeights

variable {D : Set ((ℝ × ℝ) × ℝ × ℝ)} {a : ℝ} {h : Fin (l + 1) → ℝ × ℝ → ℝ}
  {I : ∀ i : Fin 3,
    IntSimplex ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) i).len l}
  (hI₀ : ∀ j p, (I 0).a j p = ![0, 3 / 4] j ∧ (I 0).b j p = ![1 / 4, 1] j)
  (hI₁ : ∀ j p, (I 1).a j p = ![a, 0] j ∧ (I 1).b j p = ![a, 0] j + 1)
  (hh : ∀ i, ContDiff ℝ ∞ (h i)) (h₁ : ∀ i, IsCut (fun d : D => discHeight d.1) a (h i))
  (h₂ : ∀ i, IsCut (fun _ : Unit => circleHeight) 0 (h i))

include h₁ in
/-- The lower end of the surface over a point of the simplex. -/
theorem isCut_sum (s : ExtSimplex l) : IsCut (fun d : D => discHeight d.1) a fun q =>
    ∑ i, ExtSimplex.mixWeight i s.1 * h i q := by
  have H := IsCut.sum (c := fun _ => a) h₁ (fun i => ExtSimplex.mixWeight_nonneg i s.1)
    (ExtSimplex.sum_mixWeight s)
  rwa [← Finset.sum_mul, ExtSimplex.sum_mixWeight, one_mul] at H

include h₂ in
/-- The upper end of the surface over a point of the simplex. -/
theorem isCut_zero_sum (s : ExtSimplex l) : IsCut (fun _ : Unit => circleHeight) 0 fun q =>
    ∑ i, ExtSimplex.mixWeight i s.1 * h i q := by
  have H := IsCut.sum (c := fun _ => (0 : ℝ)) h₂ (fun i => ExtSimplex.mixWeight_nonneg i s.1)
    (ExtSimplex.sum_mixWeight s)
  rwa [← Finset.sum_mul, mul_zero] at H

include hI₁ h₂ in
/-- In its box the surface lies over the bounding disc. -/
theorem circleHeight_lt_of_mem {s : ExtSimplex l} {x : ℝ} {t : Fin 3 → ℝ}
    (ht : (t, s) ∈ boxFamily I) (h₃ : ∑ i, ExtSimplex.mixWeight i s.1 * h i (x, t 0) = t 1) :
    64 * (x ^ 2 + (t 0 - 1 / 2) ^ 2) - 1 / 2 < 9 / 8 := by
  by_contra! H
  have h₄ : t 1 < ![a, 0] (1 : Fin 2) + 1 := (ht 1).2.trans_eq (hI₁ (1 : Fin 2) s).2
  have h₅ : t 1 < 0 + 1 := h₄
  linarith [(isCut_zero_sum h₂ s).above (q := (x, t 0)) fun _ => H]

/-- The surfaces with given heights and cuts as a family of functions. -/
def heightFamily : PlanarFamily 1 (fun i => ((consFunctor 2).obj
    (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) i).len) l where
  I := I
  h _ y := ∑ i, ExtSimplex.mixWeight i y.1 * h i y.2
  contDiff _ := ContDiff.sum fun i _ => ((ExtSimplex.contDiff_mixWeight i).comp contDiff_fst).mul
    ((hh i).comp contDiff_snd)
  bounded := ⟨1, fun _ s x t ht h₃ => abs_le_of_sq_le_sq (by
    nlinarith [circleHeight_lt_of_mem hI₁ h₂ ht h₃]) one_pos.le⟩
  disjoint _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  cut_zero β j s x t ht h₃ h₄ := by
    have h₅ := circleHeight_lt_of_mem hI₁ h₂ ht h₃
    have h₆ := hI₀ j s
    exfalso
    change Fin 2 at j
    fin_cases j
    · have h₇ : t 0 ≤ 1 / 4 := h₄.2.trans_eq h₆.2
      nlinarith
    · have h₇ : 3 / 4 ≤ t 0 := h₆.1.symm.trans_le h₄.1
      nlinarith
  cut_one β j s x t ht h₃ h₄ := by
    have h₅ := hI₁ j s
    change Fin 2 at j
    fin_cases j
    · exact (isCut_sum h₁ s).exists_fderiv_ne_zero (fun d => (contDiff_discHeight d.1).continuous)
        (fun d q hq => exists_fderiv_discHeight_ne_zero (by linarith [hq.1]))
        (h₅.1.symm.trans_le (h₄.1.trans_eq h₃.symm)) (h₃.trans_le (h₄.2.trans_eq h₅.2))
    · exact (isCut_zero_sum h₂ s).exists_fderiv_ne_zero
        (fun _ => contDiff_circleHeight.continuous)
        (fun _ q hq => exists_fderiv_circleHeight_ne_zero (by linarith [hq.1]))
        (h₅.1.symm.trans_le (h₄.1.trans_eq h₃.symm)) (h₃.trans_le (h₄.2.trans_eq h₅.2))

/-- **Surfaces with given heights**, with their convex combinations. -/
@[simps discs level height]
def ofHeights (ha : a ≤ 0) : SurfaceFamily l :=
  let I : ∀ i : Fin 3,
      IntSimplex ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) i).len l
    | 0 => IntSimplex.constPair l 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | 1 => IntSimplex.constPair l a (a + 1) 0 1 (lt_add_one a) one_pos ha (by linarith)
    | 2 => IntSimplex.const 0 l 0 1 one_pos
  have hI₀ (j : Fin 2) (p) : (I 0).a j p = ![0, 3 / 4] j ∧ (I 0).b j p = ![1 / 4, 1] j := by
    fin_cases j <;> exact ⟨rfl, rfl⟩
  have hI₁ (j : Fin 2) (p) : (I 1).a j p = ![a, 0] j ∧ (I 1).b j p = ![a, 0] j + 1 := by
    fin_cases j
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, (zero_add 1).symm⟩
  { discs := D
    level := a
    height := h
    contDiff := hh
    lower i := hasCircles_iff.2 (h₁ i)
    upper i := hasCircles_boundingDisc_iff.2 (h₂ i)
    bordism := (heightFamily hI₀ hI₁ hh h₁ h₂).toTuple
    cut_zero := hI₀
    cut_one := hI₁
    cut_two j _ := by
      change Fin 1 at j
      fin_cases j
      exact ⟨rfl, rfl⟩
    graph := toTuple_eq_framedGraph _ 0 }

end OfHeights

variable (Z : SurfaceFamily l)

/-- The lower end consists of the circles round the small discs. -/
theorem isCut (i : Fin (l + 1)) :
    IsCut (fun d : Z.discs => discHeight d.1) Z.level (Z.height i) :=
  hasCircles_iff.1 (Z.lower i)

/-- The upper end is the bounding circle. -/
theorem isCut_zero (i : Fin (l + 1)) : IsCut (fun _ : Unit => circleHeight) 0 (Z.height i) :=
  hasCircles_boundingDisc_iff.1 (Z.upper i)

/-- The lower end does not lie above the upper end. -/
theorem level_nonpos : Z.level ≤ 0 := by
  have h := (Z.bordism.1.1 1).a_mono (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) (ExtSimplex.vertex 0)
  exact (Z.cut_one (0 : Fin 2) _).1.symm.trans_le (h.trans_eq (Z.cut_one (1 : Fin 2) _).1)

/-- The surfaces as a family of functions. -/
def family : PlanarFamily 1 (fun i => ((consFunctor 2).obj
    (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) i).len) l :=
  heightFamily Z.cut_zero Z.cut_one Z.contDiff Z.isCut Z.isCut_zero

/-- The bordism of the surfaces is that of the family of functions. -/
theorem toTuple_family : Z.family.toTuple = Z.bordism := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  obtain rfl := Fin.fin_one_eq_zero β
  exact (toTuple_eq_framedGraph Z.family 0).trans Z.graph.symm

variable {Z} in
/-- **Surfaces with the same heights are the same bordism.** -/
theorem bordism_ext {Z' : SurfaceFamily l} (hl : Z.level = Z'.level) (hh : Z.height = Z'.height) :
    Z.bordism = Z'.bordism := by
  have hI : Z.bordism.1.1 = Z'.bordism.1.1 := by
    funext i
    have key {i} (H : ∀ j p, (Z.bordism.1.1 i).a j p = (Z'.bordism.1.1 i).a j p ∧
        (Z.bordism.1.1 i).b j p = (Z'.bordism.1.1 i).b j p) :
        Z.bordism.1.1 i = Z'.bordism.1.1 i :=
      IntSimplex.ext (funext fun j => funext fun p => (H j p).1)
        (funext fun j => funext fun p => (H j p).2)
    match i with
    | 0 => exact key fun j p => ⟨(Z.cut_zero j p).1.trans (Z'.cut_zero j p).1.symm,
        (Z.cut_zero j p).2.trans (Z'.cut_zero j p).2.symm⟩
    | 1 => exact key fun j p => ⟨(Z.cut_one j p).1.trans (hl ▸ (Z'.cut_one j p).1.symm),
        (Z.cut_one j p).2.trans (hl ▸ (Z'.cut_one j p).2.symm)⟩
    | 2 => exact key fun j p => ⟨(Z.cut_two j p).1.trans (Z'.cut_two j p).1.symm,
        (Z.cut_two j p).2.trans (Z'.cut_two j p).2.symm⟩
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  obtain rfl := Fin.fin_one_eq_zero β
  exact Z.graph.trans (by rw [hI, hh, Z'.graph])

/-- **A face of a simplex of surfaces**, and in particular its vertices. -/
@[simps]
def restrict (θ : ⦋l'⦌ ⟶ ⦋l⦌) [Mono θ] : SurfaceFamily l' where
  discs := Z.discs
  level := Z.level
  height := Z.height ∘ θ
  contDiff i := Z.contDiff (θ i)
  lower i := Z.lower (θ i)
  upper i := Z.upper (θ i)
  bordism := ((Bord 1 1).obj (op (zeroIndex 1))).map θ.op Z.bordism
  cut_zero j _ := Z.cut_zero j _
  cut_one j _ := Z.cut_one j _
  cut_two j _ := Z.cut_two j _
  graph := by
    have h₁ : ((Bord 1 1).obj (op (zeroIndex 1))).map θ.op Z.bordism =
        (Z.family.spatial θ).toTuple :=
      (congrArg (((Bord 1 1).obj (op (zeroIndex 1))).map θ.op) Z.toTuple_family.symm).trans
        (PlanarFamily.toTuple_spatial Z.family θ)
    have h₂ : (fun p q => (Z.family.spatial θ).h 0 (p, q)) =
        fun p q => ∑ i, ExtSimplex.mixWeight i p * (Z.height ∘ θ) i q :=
      funext fun p => funext fun q => ExtSimplex.sum_mixWeight_pushforward
        (SimplexCategory.mono_iff_injective.1 inferInstance) p fun i => Z.height i q
    rw [h₁]
    exact (toTuple_eq_framedGraph _ 0).trans (congrArg (framedGraph _) h₂)

end SurfaceFamily

end Discs

end AdditionalLemmas

end
