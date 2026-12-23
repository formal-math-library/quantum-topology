/-
Charts on regular pictures.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.Triangulation
import Canon.Lemmas.DefectTQFT.Gray.Realise.StratumDimension
import Canon.Lemmas.DefectTQFT.Gray.Realise.DrawingSemilinear
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Charts on regular pictures

A semilinear regular picture on the unit cube is the picture of some complex.

## Main results

* `FurtherTheory.exists_chart_of_regular`: regular semilinear pictures on the cube have charts.
-/

open Set Filter Topology DefectTQFT

noncomputable section

namespace FurtherTheory

universe u

variable {L : Fin 4 → Type u} {μ : (Fin 3 → ℝ) → Mark L}

/-- A multiple of the last vector of a frame orients nothing if the vector does not. -/
theorem orientValue_smul_last (m : Mark L) (v : List (Fin 3 → ℝ)) {w : Fin 3 → ℝ} (r : ℝ)
    (h : m.orientValue (v ++ [w]) = 0) : m.orientValue (v ++ [r • w]) = 0 := by
  rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> cases m <;>
    simp [Mark.orientValue, Matrix.det_fin_three] at h ⊢ <;>
    first
      | linear_combination r * h
      | tauto

/-- The tuples that list a simplex of a triangulation with constant marks on its open simplices
are independent and see one mark in their open hulls. -/
theorem tuple_of_simplex {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (T : Geometry.SimplicialComplex ℝ E) (μ : E → α) {C : Set E} (hspace : T.space = C)
    (hconst : ∀ σ ∈ T.faces, ∀ w w' : E → ℝ, (∀ v ∈ σ, 0 < w v) → (∀ v ∈ σ, 0 < w' v) →
      ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 →
      μ (∑ v ∈ σ, w v • v) = μ (∑ v ∈ σ, w' v • v)) {σ : Finset E} (hσ : σ ∈ T.faces) (k : ℕ)
    (q : Fin k → E) (hq : Function.Injective q) (himg : Finset.univ.image q = σ) :
    (∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) → ∑ a, w a • q a ∈ C ∧
      μ (∑ a, w a • q a) = μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)) ∧
    ∀ b : Fin k → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0 := by
  subst himg
  refine ⟨fun w hw hw0 => ?_, fun b hb hbq => ?_⟩
  · have hcomb : ∑ a, w a • q a ∈ convexHull ℝ (↑(Finset.univ.image q) : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun a _ => hw.1 a) hw.2
        fun a _ => subset_convexHull ℝ _ (by simp)
    refine ⟨hspace ▸ T.convexHull_subset_space hσ hcomb, ?_⟩
    have : Nonempty (Fin k) := by
      obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hσ
      obtain ⟨a, -, -⟩ := Finset.mem_image.1 hv
      exact ⟨a⟩
    have hinv : ∀ a, Function.invFun q (q a) = a := Function.leftInverse_invFun hq
    have hcard : 0 < ((Finset.univ.image q).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (T.nonempty_of_mem_faces hσ)
    have h := hconst _ hσ (fun v => w (Function.invFun q v))
      (fun _ => ((Finset.univ.image q).card : ℝ)⁻¹) (fun v _ => hw0 _)
      (fun _ _ => inv_pos.2 hcard)
      (by rw [Finset.sum_image fun a _ c _ h => hq h]; simpa only [hinv] using hw.2)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
    rw [Finset.sum_image fun a _ c _ h => hq h] at h
    simp only [hinv] at h
    exact h
  · have hindep : AffineIndependent ℝ q :=
      (affineIndependent_equiv (Equiv.ofBijective (fun a => (⟨q a, by simp⟩ :
        ↥(↑(Finset.univ.image q) : Set E)))
        ⟨fun x y h => hq (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
          exact ⟨a, rfl⟩⟩)).2 (T.indep hσ)
    exact funext fun a =>
      affineIndependent_iff.1 hindep Finset.univ b hb hbq a (Finset.mem_univ a)

/-- Every finite set is listed by an injective tuple. -/
theorem exists_listing {E : Type*} [DecidableEq E] (σ : Finset E) :
    ∃ q : Fin σ.card → E, Function.Injective q ∧ Finset.univ.image q = σ := by
  refine ⟨fun a => (σ.equivFin.symm a).1,
    fun x y h => σ.equivFin.symm.injective (Subtype.ext h), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ (σ.equivFin.symm a).2, fun hx => ⟨σ.equivFin ⟨x, hx⟩, by simp⟩⟩

/-- A regular semilinear picture on the unit cube is charted by a complex. -/
theorem exists_chart_of_regular (hreg : IsRegularPicture μ (boxWithHoles ![1, 1, 1] []))
    (hμ : IsSemilinear μ) :
    ∃ P : StratifiedComplex L 0,
      Nonempty (P.PictureIso (boxWithHoles ![1, 1, 1] []) μ fun _ => []) := by
  classical
  set C := boxWithHoles ![1, 1, 1] [] with hC
  have hCeq : C = Icc (0 : Fin 3 → ℝ) 1 := by
    ext q
    simp [hC, boxWithHoles, Pi.le_def, Fin.forall_fin_succ]
    tauto
  have hmem : IsSemilinear fun r => r ∈ C := by
    have hcoord : ∀ i, IsSemilinear fun r : Fin 3 → ℝ => 0 ≤ r i ∧ r i ≤ 1 := fun i =>
      ((IsPiecewiseAffine.const 0).isSemilinear_le (IsPiecewiseAffine.id.apply i)).and
        ((IsPiecewiseAffine.id.apply i).isSemilinear_le (IsPiecewiseAffine.const 1))
    have h3 := (hcoord 0).and ((hcoord 1).and (hcoord 2))
    simpa [hC, boxWithHoles, Fin.forall_fin_succ] using h3
  obtain ⟨K, hK, hKS⟩ := Geometry.SimplicialComplex.exists_simplex_superset_box 3 1
  obtain ⟨T, hfin, hspace, hconst⟩ := exists_subcomplex_of_isSemilinear hμ hmem
    (hCeq ▸ isClosed_Icc) K hK fun q hq => hKS ⟨fun i => by
      simpa using le_trans (by norm_num) ((hCeq ▸ hq : q ∈ Icc 0 1).1 i), fun i => by
      simpa using (hCeq ▸ hq : q ∈ Icc (0 : Fin 3 → ℝ) 1).2 i⟩
  have hull := fun σ hσ => tuple_of_simplex T μ hspace hconst (σ := σ) hσ
  obtain ⟨P, -, φ, -⟩ := exists_chart_of_triangulation (c := 0) T hfin μ (fun _ => [])
    (fun σ hσ w w' hw hw' h1 h1' => ⟨hconst σ hσ w w' hw hw' h1 h1', rfl⟩)
    (fun σ hσ => by
      obtain ⟨q, hq, himg⟩ := exists_listing σ
      obtain ⟨h2, h3⟩ := hull σ hσ _ _ hq himg
      have := hreg.card_le_of_hull _
        (fun w hw hw0 => ⟨(h2 w hw hw0).1, congrArg Mark.stratum (h2 w hw hw0).2⟩) h3
      omega)
    (fun σ hσ k q hq himg hc => by
      obtain ⟨h2, h3⟩ := hull σ hσ k q hq himg
      refine hreg.isTame.ne_zero _ k q ?_ hc
        (fun w hw hw0 => ⟨(h2 w hw hw0).1, congrArg Mark.stratum (h2 w hw hw0).2⟩) h3
      obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hσ
      rw [← himg] at hv
      obtain ⟨a, -, -⟩ := Finset.mem_image.1 hv
      exact a.pos)
  revert φ
  rw [hspace]
  exact fun φ => ⟨P, ⟨φ⟩⟩

end FurtherTheory

end
