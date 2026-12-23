/-
Two drawings of one link have one code, hence equivalent complexes.
-/
import Canon.FoamCategories.Lasagna.LinkHomology
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Orientation
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedHomotopyComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.SameCode

/-!
# Two drawings of one link

Diagrams drawn on one link have the same code: their crossings are over the same double points
with the same signs, their arcs join the same double points and their components without
crossings are the same components of the link.  So their complexes are homotopy equivalent and
their homologies isomorphic in every bidegree: the choice of drawing is harmless.

## Main results

* `FoamCat.DrawingCode.nonempty_codeMatch`: two drawings of one link have one code.
* `FoamCat.Draws.gradedHomotopyEquivalent`: their complexes are equivalent.
* `FoamCat.Draws.nonempty_specialHomology_equiv`: their homologies are isomorphic.
-/

open GlFoam Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

namespace DrawingCode

variable {n : ℕ} {D D' : DrawnDiagram}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
  {comp' : Fin D'.numEdges → Fin n} {u' : Fin D'.numEdges → ℝ → ℝ}

/-- Segments of two drawings through one point of the link run the same way near it. -/
theorem eventually_partner (H : IsTracing D L h comp u) (H' : IsTracing D' L h' comp' u')
    {e : Fin D.numEdges} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {e' : Fin D'.numEdges} {s₁ : ℝ}
    (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (heq : L (comp e) (u e s₀) = L (comp' e') (u' e' s₁)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∃ c : ℝ, h (AffineMap.lineMap (D.tail e) (D.head e) (s₀ + a)) =
      h' (AffineMap.lineMap (D'.tail e') (D'.head e') (s₁ + c)) ∧ 0 ≤ c * a := by
  obtain ⟨hcomp, k, hk⟩ := L.injective heq
  have hcont : ContinuousAt (fun a => u e (s₀ + a) - k * (2 * Real.pi)) 0 := by
    have h1 : ContinuousAt (u e) (s₀ + 0) := by
      rw [add_zero]
      exact (H.continuousOn e).continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
    exact (h1.comp (f := fun a => s₀ + a) (continuousAt_const.add continuousAt_id)).sub
      continuousAt_const
  have hIoo : u e (s₀ + 0) - k * (2 * Real.pi) ∈ Ioo (u' e' 0) (u' e' 1) := by
    have h1 := H'.strictMonoOn e' (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs₁) hs₁.1
    have h2 := H'.strictMonoOn e' (Ioo_subset_Icc_self hs₁) (right_mem_Icc.2 zero_le_one) hs₁.2
    rw [add_zero]
    constructor <;> linarith
  have hnear : ∀ᶠ a in 𝓝 (0 : ℝ), s₀ + a ∈ Icc (0 : ℝ) 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually_mem
      (by simpa using Icc_mem_nhds hs₀.1 hs₀.2)
  filter_upwards [hnear, hcont.eventually_mem (isOpen_Ioo.mem_nhds hIoo)] with a ha har
  obtain ⟨t, ht, hta⟩ := H'.exists_param e' (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_le_one (Ioo_subset_Icc_self har)
  refine ⟨t - s₁, ?_, ?_⟩
  · rw [add_sub_cancel, ← H.proj e _ ha, ← H'.proj e' t ht, hta, hcomp]
    exact congrArg planeProj (((L.periodic _).sub_int_mul_eq k).symm)
  · have h1 := (H.strictMonoOn e).le_iff_le (Ioo_subset_Icc_self hs₀) ha
    have h2 := (H'.strictMonoOn e').le_iff_le (Ioo_subset_Icc_self hs₁) ht
    rcases le_total 0 a with h0 | h0
    · exact mul_nonneg (sub_nonneg.2 (h2.1 (by rw [hta]; linarith [h1.2 (by linarith)]))) h0
    · have h1' := (H.strictMonoOn e).le_iff_le ha (Ioo_subset_Icc_self hs₀)
      have h2' := (H'.strictMonoOn e').le_iff_le ht (Ioo_subset_Icc_self hs₁)
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (h2'.1 (by rw [hta]; linarith [h1'.2 (by linarith)]))) h0

/-- The homeomorphism between two drawings carries the line of a segment onto that of the
segment of the other drawing through the same point of the link. -/
theorem carriesLine (H : IsTracing D L h comp u) (H' : IsTracing D' L h' comp' u')
    {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hg : ∀ x, h' (g x) = h x)
    {e : Fin D.numEdges} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {e' : Fin D'.numEdges} {s₁ : ℝ}
    (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (heq : L (comp e) (u e s₀) = L (comp' e') (u' e' s₁)) :
    CarriesLine g (AffineMap.lineMap (D.tail e) (D.head e) s₀) (D.head e - D.tail e)
      (D'.head e' - D'.tail e') := by
  have line : ∀ (p q : ℝ × ℝ) (s a : ℝ),
      AffineMap.lineMap p q (s + a) = AffineMap.lineMap p q s + a • (q - p) := fun p q s a => by
    simp only [AffineMap.lineMap_apply_module', add_smul]
    abel
  have hgp : g (AffineMap.lineMap (D.tail e) (D.head e) s₀) =
      AffineMap.lineMap (D'.tail e') (D'.head e') s₁ := h'.injective (by
    rw [hg, ← H.proj e _ (Ioo_subset_Icc_self hs₀), ← H'.proj e' _ (Ioo_subset_Icc_self hs₁),
      heq])
  constructor
  · filter_upwards [eventually_partner H H' hs₀ hs₁ heq] with a ⟨c, hc, hca⟩
    refine ⟨c, ?_, hca⟩
    rw [hgp, ← line, ← line]
    exact h'.injective (by rw [hg, hc])
  · filter_upwards [eventually_partner H' H hs₁ hs₀ heq.symm] with c ⟨a, ha, _⟩
    refine ⟨a, g.symm_apply_eq.2 ?_⟩
    rw [hgp, ← line, ← line]
    exact h'.injective (by rw [hg, ← ha])

/-- The strands over and under at a crossing. -/
theorem exists_over_under (D : DrawnDiagram) (c : Fin D.numCrossings) :
    ∃ l : Bool, (D.IsPositive c ↔ l = true) ∧ D.strand (c, l) = D.overEdge c ∧
      D.strand (c, !l) = D.underEdge c := by
  rcases D.strands c with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩
  · exact ⟨true, by simp [hp], by simp [DrawnDiagram.strand, hl],
      by simp [DrawnDiagram.strand, hr]⟩
  · exact ⟨false, by simp [hp], by simp [DrawnDiagram.strand, hr],
      by simp [DrawnDiagram.strand, hl]⟩

/-- **Two drawings of one link have one code.** -/
theorem nonempty_codeMatch (hD : Draws D L h) (hD' : Draws D' L h') :
    Nonempty (DrawnDiagram.CodeMatch D D') := by
  obtain ⟨comp, u, H⟩ := exists_isTracing hD
  obtain ⟨comp', u', H'⟩ := exists_isTracing hD'
  obtain ⟨ψ, σ, hψ, -, hσ⟩ := Placement.exists_renumbering hD hD'
  set g := ψ.toFun 1 with hg
  -- the over strands have one point and the under strands one, and the signs agree
  have key : ∀ (c : Fin D.numCrossings), (D'.IsPositive (σ c) ↔ D.IsPositive c) ∧
      ∀ l, H'.strandPoint (σ c, l) = H.strandPoint (c, l) := by
    intro c
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
    have hp' := hσ c p hp
    obtain ⟨o, ho, hoe, hue⟩ := exists_over_under D c
    obtain ⟨o', ho', hoe', hue'⟩ := exists_over_under D' (σ c)
    have e : ∀ l, planeProj (H.strandPoint (c, l)) = h p := fun l =>
      H.planeProj_strandPoint (c, l) hp
    have e' : ∀ l, planeProj (H'.strandPoint (σ c, l)) = h p := fun l => by
      rw [H'.planeProj_strandPoint (σ c, l) hp', ← hψ p]
    have hlt := H.strandPoint_lt c hoe hue
    have hlt' := H'.strandPoint_lt (σ c) hoe' hue'
    have hne : H.strandPoint (c, o) ≠ H.strandPoint (c, !o) := fun h => by
      rw [h] at hlt; exact lt_irrefl _ hlt
    have two : ∀ l, H'.strandPoint (σ c, l) = H.strandPoint (c, o) ∨
        H'.strandPoint (σ c, l) = H.strandPoint (c, !o) := fun l =>
      eq_or_eq_of_double hD.2.1 (H.isDouble_strandPoint _).1 (H.isDouble_strandPoint _).1
        (H'.isDouble_strandPoint _).1 hne ((e o).trans (e (!o)).symm) ((e o).trans (e' l).symm)
    have hover : H'.strandPoint (σ c, o') = H.strandPoint (c, o) ∧
        H'.strandPoint (σ c, !o') = H.strandPoint (c, !o) := by
      rcases two o' with a | a <;> rcases two (!o') with b | b <;> rw [a, b] at hlt'
      · exact absurd hlt' (lt_irrefl _)
      · exact ⟨a, b⟩
      · exact absurd hlt' (not_lt.2 hlt.le)
      · exact absurd hlt' (lt_irrefl _)
    -- the frames of the two crossings have one orientation
    have lines : ∀ (l : Bool) (l' : Bool), H'.strandPoint (σ c, l') = H.strandPoint (c, l) →
        CarriesLine g p (D.head (D.strand (c, l)) - D.tail (D.strand (c, l)))
          (D'.head (D'.strand (σ c, l')) - D'.tail (D'.strand (σ c, l'))) := by
      intro l l' hll
      have := carriesLine H H' hψ (H.crossParam_mem (c, l)) (H'.crossParam_mem (σ c, l')) hll.symm
      rwa [show AffineMap.lineMap (D.tail (D.strand (c, l))) (D.head (D.strand (c, l)))
        (H.crossParam (c, l)) = p from h.injective (by
          rw [← H.proj _ _ (Ioo_subset_Icc_self (H.crossParam_mem (c, l)))]
          exact e l)] at this
    have l1 := lines o o' hover.1
    have l2 := lines (!o) (!o') hover.2
    rw [hoe, hoe'] at l1
    rw [hue, hue'] at l2
    have hsign : D'.IsPositive (σ c) ↔ D.IsPositive c :=
      (det2_pos_iff_of_isotopy ψ (fun _ => rfl) (D.crosses c).1 (D'.crosses (σ c)).1 l1 l2).symm
    obtain rfl : o' = o := Bool.eq_iff_iff.2 ((ho'.symm.trans hsign).trans ho)
    refine ⟨hsign, fun l => ?_⟩
    rcases Bool.eq_or_eq_not l o' with rfl | rfl
    exacts [hover.1, hover.2]
  have hmap : ∀ x, H'.strandPoint (Prod.map σ id x) = H.strandPoint x := fun x => (key x.1).2 x.2
  obtain ⟨e⟩ := H.nonempty_plainLoop_equiv
  obtain ⟨e'⟩ := H'.nonempty_plainLoop_equiv
  exact ⟨⟨σ, fun c => (key c).1, fun x => H'.strandPoint_injective
    ((H'.isNextDouble_arcEnd _).unique (by rw [hmap, hmap]; exact H.isNextDouble_arcEnd x)),
    e.trans e'.symm⟩⟩

end DrawingCode

/-- **The drawing is harmless:** uncoloured diagrams drawn on one link have homotopy equivalent
complexes. -/
theorem Draws.gradedHomotopyEquivalent {n : ℕ} {D D' : DrawnDiagram}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h) (hd' : Draws D' L h') (hu : D.IsUncoloured)
    (hu' : D'.IsUncoloured) (N : ℕ) : DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨m⟩ := DrawingCode.nonempty_codeMatch hd hd'
  exact m.gradedHomotopyEquivalent_of_one hu hu' N

/-- **The drawing is harmless for the homology:** in every bidegree the homologies at zero of two
drawn diagrams of one link are isomorphic. -/
theorem Draws.nonempty_specialHomology_equiv {n : ℕ} {D D' : DrawnDiagram}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h) (hd' : Draws D' L h') (hu : D.IsUncoloured)
    (hu' : D'.IsUncoloured) (N : ℕ) (k : Type) [CommRing k] (i j : ℤ) :
    Nonempty (D.specialHomology N ℤ k i j ≃ₗ[k] D'.specialHomology N ℤ k i j) :=
  DrawnDiagram.GradedHomotopyEquivalent.nonempty_specialHomology_equiv k
    (hd.gradedHomotopyEquivalent hd' hu hu' N) i j

end FoamCat
