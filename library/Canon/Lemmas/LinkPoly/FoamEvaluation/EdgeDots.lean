/-
Dots on the segments of a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorRows
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebColourings
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsCongr

/-!
# Dots

A dot on a segment of a web is the sum of the variables of its pigments.  Foams into the web take
it on the facet that ends on the segment, so multiplication by it carries rows to rows and raises
degrees by two.  At a level of the drawn closure of a braid word it is the variable of the colour
of that level and position.

* `GlFoam.FoamBetween.withTopDot`: a foam with one more dot.
* `GlFoam.isMatrixOfDegree_dotMatrix`: the diagonal matrix of a dot has degree two.
* `GlFoam.BraidDrawing.exists_edge_level`: the segment of a level and a position.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween Triangulation MvPolynomial

variable {N : ℕ} {Γ Γ₀ : PlaneWeb}

/-- The sum of the variables. -/
noncomputable def variableSum (n : ℕ) : symmetricSubalgebra (Fin n) ℤ :=
  ⟨∑ i, X i, fun e => by
    rw [map_sum]
    simp only [rename_X]
    exact Equiv.sum_comp e fun i => X i⟩

open Classical in
/-- A foam with the sum of the variables times the decoration at the facet on top of a segment. -/
noncomputable abbrev FoamBetween.withTopDot (F : FoamBetween Γ₀ Γ) (e : Fin Γ.numEdges) :
    FoamBetween Γ₀ Γ where
  toFoam := F.toFoam
  decoration f := if f = F.toFoam.facet (F.topSide e).1 then F.decoration f * variableSum (F.thickness f)
    else F.decoration f
  embedded := F.embedded
  mem_slab := F.mem_slab
  lower_collar := F.lower_collar
  upper_collar := F.upper_collar
  boundary_mem_planes := F.boundary_mem_planes

/-- The dot multiplies numerators by the sum of the variables of the pigments at the segment. -/
theorem FoamBetween.numerator_withTopDot (F : FoamBetween Γ₀ Γ) (e : Fin Γ.numEdges)
    (c : Colouring N F.toFoam) :
    (F.withTopDot e).numerator c = F.numerator c * ∑ i ∈ F.topPigments c e, X i := by
  classical
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  set f₀ := F.toFoam.facet (F.topSide e).1
  have h₀ : rename ((c.1 f₀).orderEmbOfFin (c.2.1 f₀)) (variableSum (F.thickness f₀)).1 =
      (∑ i ∈ c.1 f₀, X i : MvPolynomial (Fin N) ℤ) := by
    simp only [variableSum, map_sum, rename_X]
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ (c.1 f₀) (c.2.1 f₀)]
    rw [Finset.sum_image fun a _ b _ h => (RelEmbedding.injective _) h]
  show (F.withTopDot e).numerator c = F.numerator c * ∑ i ∈ c.1 f₀, X i
  rw [← h₀]
  unfold DecoratedFoam.numerator
  rw [← Finset.mul_prod_erase Finset.univ (fun f => rename ((c.1 f).orderEmbOfFin (c.2.1 f))
      (F.decoration f).1) (Finset.mem_univ f₀),
    ← Finset.mul_prod_erase Finset.univ (fun f => rename ((c.1 f).orderEmbOfFin (c.2.1 f))
      ((F.withTopDot e).decoration f).1) (Finset.mem_univ f₀)]
  have he : ∏ f ∈ Finset.univ.erase f₀, rename ((c.1 f).orderEmbOfFin (c.2.1 f))
      ((F.withTopDot e).decoration f).1 = ∏ f ∈ Finset.univ.erase f₀,
        rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.decoration f).1 :=
    Finset.prod_congr rfl fun f hf => by
      simp [FoamBetween.withTopDot, f₀, (Finset.mem_erase.1 hf).1]
  rw [he]
  simp [FoamBetween.withTopDot, f₀]
  ring

/-- The dot multiplies colour vectors. -/
theorem FoamBetween.colourVector_withTopDot (F : FoamBetween PlaneWeb.empty Γ) (e : Fin Γ.numEdges)
    (γ : Fin Γ.numEdges → Finset (Fin N)) :
    colourVector N (F.withTopDot e) γ =
      colourVector N F γ * algebraMap _ _ (∑ i ∈ γ e, (X i : MvPolynomial (Fin N) ℤ)) := by
  classical
  rw [colourVector, colourVector, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [numerator_withTopDot, map_mul, show F.topPigments c e = γ e from
    congrFun (Finset.mem_filter.1 hc).2 e]
  have hc : SamePigments (F := (F.withTopDot e).toFoam) (F' := F.toFoam) c c := fun t t' ht => by
    obtain rfl : t = t' := Fin.ext ht
    rfl
  rw [lowerWeight_congr (F := F.withTopDot e) (F' := F) rfl hc]
  exact mul_right_comm _ _ _

/-- The dot keeps homogeneous decorations and raises the degree by two. -/
theorem FoamBetween.withTopDot_degree (F : FoamBetween Γ₀ Γ) {e : Fin Γ.numEdges}
    (he : Γ.thickness e ≠ 0) (hF : F.toDecoratedFoam.IsHomogeneous)
    (h0 : ∀ f, (F.decoration f).1 ≠ 0) :
    (F.withTopDot e).toDecoratedFoam.IsHomogeneous ∧
      (F.withTopDot e).toDecoratedFoam.degree N = F.toDecoratedFoam.degree N + 2 := by
  classical
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  set f₀ := F.toFoam.facet (F.topSide e).1
  have hn : F.thickness f₀ ≠ 0 := (F.topSide_spec e).2.2.trans_ne he
  have hom : (variableSum (F.thickness f₀)).1.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℤ i
  have hne : (variableSum (F.thickness f₀)).1 ≠ 0 := fun h => by
    have := congrArg (coeff (Finsupp.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1)) h
    simp [variableSum, coeff_sum, coeff_X, Finsupp.single_left_inj] at this
  refine ⟨fun f => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hF f
    show ∃ d, ((F.withTopDot e).decoration f).1.IsHomogeneous d
    by_cases hf : f = f₀
    · subst hf
      exact ⟨d + 1, by simpa [FoamBetween.withTopDot, f₀] using hd.mul hom⟩
    · exact ⟨d, by simpa [FoamBetween.withTopDot, f₀, hf] using hd⟩
  · simp only [DecoratedFoam.degree, finsum_eq_sum_of_fintype]
    rw [← Finset.add_sum_erase Finset.univ (fun f => 2 * ((F.decoration f).1.totalDegree : ℤ))
        (Finset.mem_univ f₀),
      ← Finset.add_sum_erase Finset.univ
        (fun f => 2 * (((F.withTopDot e).decoration f).1.totalDegree : ℤ)) (Finset.mem_univ f₀)]
    have hE : ∑ f ∈ Finset.univ.erase f₀,
        2 * (((F.withTopDot e).decoration f).1.totalDegree : ℤ) =
          ∑ f ∈ Finset.univ.erase f₀, 2 * ((F.decoration f).1.totalDegree : ℤ) :=
      Finset.sum_congr rfl fun f hf => by
        simp [FoamBetween.withTopDot, f₀, (Finset.mem_erase.1 hf).1]
    rw [hE]
    have h1 : ((F.withTopDot e).decoration f₀).1.totalDegree =
        (F.decoration f₀).1.totalDegree + 1 := by
      simp only [FoamBetween.withTopDot, f₀, if_pos]
      rw [show ((F.decoration f₀ * variableSum _ :) : MvPolynomial _ ℤ) =
        (F.decoration f₀).1 * (variableSum _).1 from rfl,
        totalDegree_mul_of_isDomain (h0 f₀) hne, hom.totalDegree hne]
    rw [h1]
    push_cast
    ring

/-- The diagonal matrix of the sum of the variables of the pigments at a segment. -/
noncomputable def dotMatrix (N : ℕ) (e : Fin Γ.numEdges) :
    Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ)) :=
  Matrix.diagonal fun γ => algebraMap _ _ (∑ i ∈ γ.1 e, (X i : MvPolynomial (Fin N) ℚ))

/-- A dot carries rows of foams to rows of foams of two degrees more. -/
theorem exists_row_dot {j : ℤ} {u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ}
    (hu : u ∈ foamSpanPart N PlaneWeb.empty Γ j) (e : Fin Γ.numEdges) :
    ∃ w ∈ foamSpanPart N PlaneWeb.empty Γ (j + 2),
      colourRow N w = Matrix.vecMul (colourRow N u) (dotMatrix N e) := by
  classical
  refine foamSpanPart_induction (P := fun u => ∃ w ∈ foamSpanPart N PlaneWeb.empty Γ (j + 2),
    colourRow N w = Matrix.vecMul (colourRow N u) (dotMatrix N e)) ?_ ?_ ?_ hu
  · exact ⟨0, zero_mem _, by rw [colourRow_zero, Matrix.zero_vecMul]⟩
  · rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, add_mem ha hb, by rw [colourRow_add, colourRow_add, Matrix.add_vecMul, ea, eb]⟩
  intro p n F hp hF hd
  by_cases h : (∀ f, (F.decoration f).1 ≠ 0) ∧ Γ.thickness e ≠ 0
  · obtain ⟨hom, hdeg⟩ := F.withTopDot_degree (N := N) h.2 hF h.1
    refine ⟨Finsupp.single (F.withTopDot e) p,
      Submodule.subset_span ⟨p, n, _, hp, hom, by rw [hdeg, ← hd]; ring, rfl⟩, ?_⟩
    funext γ
    rw [colourRow_single, colourRow_single, dotMatrix, Matrix.vecMul_diagonal]
    beta_reduce
    rw [F.colourVector_withTopDot, map_mul, ← mul_assoc, ratFunMap, IsLocalization.map_eq]
    simp
  · refine ⟨0, zero_mem _, ?_⟩
    rw [colourRow_zero]
    funext γ
    rw [dotMatrix, Matrix.vecMul_diagonal, colourRow_single]
    rcases not_and_or.1 h with h | h
    · simp [colourVector_eq_zero_of_decoration F h]
    · have hγ := ((Finset.mem_filter.1 γ.2).2).1 e
      rw [not_not.1 h, Finset.card_eq_zero] at hγ
      simp [hγ]

/-- **The dot.**  Its diagonal matrix has degree two. -/
theorem isMatrixOfDegree_dotMatrix (e : Fin Γ.numEdges) :
    IsMatrixOfDegree 2 (dotMatrix N e) := fun j u hu d v hv => by
  obtain ⟨w, hw, hwe⟩ := exists_row_dot hu e
  rw [← hwe]
  exact exists_dotProduct_eq ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State)

/-- **Levels.**  Each position at each level is a segment of the resolution that every colouring
gives the colour of that level and position. -/
theorem exists_edge_level (l : Fin (w.length + 1)) (p : Fin m) :
    ∃ e, ∀ a : LevelColouring w N r, (levelColouringEquiv w N r a).1 e = {a.1 l p} := by
  have hl : 2 * l.1 < turn w := by have := l.isLt; simp only [turn]; omega
  obtain ⟨x, ⟨hx, hn⟩, -⟩ := existsUnique_tail w r (⟨2 * l.1, hl⟩, p)
  obtain ⟨i, rfl⟩ := exists_pieceAt hn
  refine ⟨i, fun a => ?_⟩
  show pieceColour w N r a.1 _ = _
  rw [pieceColour_tail hx hn]
  have hlev : levelIndex w ⟨2 * l.1, hl⟩ = l :=
    Fin.ext (by have := l.isLt; simp only [levelIndex]; omega)
  simp only [pointColour, hlev]

/-- The dot of a level and a position multiplies rows by the variable of that colour. -/
theorem exists_levelDot (l : Fin (w.length + 1)) (p : Fin m) :
    ∃ e, IsMatrixOfDegree 2 (dotMatrix (Γ := (diagram w).resolution r) N e) ∧
      ∀ (u : ColouringFunction N ((diagram w).resolution r)) (a : LevelColouring w N r),
        Matrix.vecMul u (dotMatrix N e) (levelColouringEquiv w N r a) =
          u (levelColouringEquiv w N r a) *
            algebraMap (MvPolynomial (Fin N) ℚ) _ (X (a.1 l p)) := by
  obtain ⟨e, he⟩ := exists_edge_level w N r l p
  refine ⟨e, isMatrixOfDegree_dotMatrix e, fun u a => ?_⟩
  rw [dotMatrix, Matrix.vecMul_diagonal, he, Finset.sum_singleton]

end BraidDrawing

end GlFoam
