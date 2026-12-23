/-
Surgery along the solid tori of disjoint claspers in a closed oriented 3-manifold exists.
-/
import Canon.Lemmas.Clasper.FramedDehnExists
import Canon.Lemmas.Clasper.FramedSurgeryReindex
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Surgery on disjoint claspers exists

Let `G i` be claspers of a closed oriented 3-manifold with solid tori in disjoint neighbourhoods.
Together the solid tori belong to a tube of a link, so there is a closed oriented 3-manifold which
is the result of the surgery along all of them.

## Main results

* `FurtherTheory.NullMove.exists_tube`: the tube.
* `FurtherTheory.NullMove.exists_isFramedSurgery`: the surgery.
-/

open scoped Manifold ContDiff Topology
open Set Clasper

namespace FurtherTheory.NullMove

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N}

/-- A surgery along solid tori depends only on their values on the closed solid tori. -/
theorem isFramedSurgery_congr {ι : Type*} {κ κ' : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N}
    (h : IsFramedSurgery o κ oN f ν)
    (hκ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → κ' x (t, w) = κ x (t, w)) : IsFramedSurgery o κ' oN f ν := by
  have hc : GraphClasper.tubeCores κ' = GraphClasper.tubeCores κ :=
    iUnion_congr fun x => congrArg range (funext fun t => hκ x t 0 (by simp))
  have heq : ∀ x, EqOn (κ' x) (κ x) (univ ×ˢ Metric.closedBall (0 : ℂ) 1) := fun x q hq =>
    hκ x q.1 q.2 (by simpa using hq.2)
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨h1, fun x => (h2 x).congr (heq x), fun x q hq => (h3 x q hq).congr_of_eventuallyEq ?_,
    fun x x' q hq q' hq' => ?_⟩, ?_⟩
  · filter_upwards [hball.mem_nhds hq] with q' hq'
    exact (heq x ⟨hq'.1, Metric.ball_subset_closedBall hq'.2⟩).symm
  · rw [heq x hq, heq x' hq']
    exact h4 x x' q hq q' hq'
  · unfold IsTubeRegluing at h5 ⊢
    rw [hc]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h5
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun x t φ r hr => ?_⟩
    rw [hκ x t _ (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2.le)]
    exact a9 x t φ r hr

variable {ι : Type*} [Finite ι] {U : ι → Set M}

/-- The solid tori of claspers with disjoint neighbourhoods belong to a tube of a link, which
preserves orientation. -/
theorem exists_tube [T2Space M] {G : ι → GraphClasper o γ}
    {κ : (i : ι) → Fin (G i).numEdges × Bool → ℝ × ℂ → M}
    (h : ∀ i, (G i).IsSurgeryTube (U i) (κ i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ (c : ℕ) (e : Fin c ≃ Σ i, Fin (G i).numEdges × Bool) (L : Knot.Link (𝓡 3) M c)
      (T : Knot.Tube L),
      (∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = κ (e j).1 (e j).2 (t, w)) ∧ T.PreservesOrientation o := by
  choose ends twist χ hχ hU hκ using h
  let κ' : (i : ι) → Fin (G i).numEdges × Bool → ℝ × ℂ → M := fun i y =>
    placeTube (χ i) discCompress ((ends i).symm y)
  have hρ := isDiscCompression_discCompress
  have hκU : ∀ i y q, κ' i y q ∈ U i := fun i y q => by
    rw [hU i]
    exact mem_iUnion.2 ⟨endConstituent ((ends i).symm y), _,
      slotRot_stdTube_discMap_mem hρ _ q, rfl⟩
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (G i).numEdges × Bool)
  let g : Fin c → ℝ × ℂ → M := fun j => κ' (e.symm j).1 (e.symm j).2
  have hs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g j) := by
    intro j
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hχ _).contMDiff_placeTube hρ _
  have hinj : ∀ j x, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g j) x) := by
    intro j x
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      ((hχ _).preserves_placeTube hρ _ x)).1
  have heq : ∀ i j t t' w w', g i (t, w) = g j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    intro i j t t' w w' hij
    have hi : (e.symm i).1 = (e.symm j).1 := by
      by_contra hne
      exact disjoint_left.1 (hd hne) (hκU _ (e.symm i).2 (t, w))
        ((show κ' _ (e.symm i).2 (t, w) = κ' _ (e.symm j).2 (t', w') from hij) ▸ hκU _ _ _)
    suffices h : ∀ x y : Σ i, Fin (G i).numEdges × Bool, x.1 = y.1 →
        κ' x.1 x.2 (t, w) = κ' y.1 y.2 (t', w') →
        x = y ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) from
      let ⟨h1, h2⟩ := h _ _ hi hij
      ⟨e.symm.injective h1, h2⟩
    rintro ⟨a, y⟩ ⟨_, y'⟩ rfl hy
    obtain ⟨h1, h2, h3⟩ := (hχ a).eq_of_placeTube_eq hρ hy
    exact ⟨congrArg (Sigma.mk a) ((ends a).symm.injective h1), h2, h3⟩
  refine ⟨c, e.symm, _, Manifold3.SurgeryData.coreTube g hs
    (fun j t w => placeTube_add_two_pi _ _ _ t w) hinj heq, fun j t w hw => ?_,
    fun j => (hχ _).preserves_placeTube hρ _⟩
  have h1 := hκ (e.symm j).1 ((ends (e.symm j).1).symm (e.symm j).2) t w hw
  rw [Equiv.apply_symm_apply] at h1
  exact (placeTube_of_norm_le_one _ hρ _ t hw).trans h1.symm

/-- **Surgery on claspers with disjoint neighbourhoods exists** in a closed oriented 3-manifold, and
its result is one too. -/
theorem exists_isFramedSurgery (Y : BordismB.ClosedOrientedManifold 3) {γ : Set Y.carrier}
    {U : ι → Set Y.carrier} {G : ι → GraphClasper Y.orientation γ}
    {κ : (i : ι) → Fin (G i).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (h : ∀ i, (G i).IsSurgeryTube (U i) (κ i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (f : Y.carrier → N.carrier)
      (ν : (Σ i, Fin (G i).numEdges × Bool) → ℝ × ℂ → N.carrier),
      IsFramedSurgery Y.orientation (fun x : Σ i, Fin (G i).numEdges × Bool => κ x.1 x.2)
        N.orientation f ν := by
  obtain ⟨c, e, L, T, hT, hTo⟩ := exists_tube h hd
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery Y T hTo (p := fun _ => 0)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨f, ν, hf⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hN
  refine ⟨N, f, fun y => ν (e.symm y), isFramedSurgery_congr (hf.reindex e.symm) fun x t w hw => ?_⟩
  rw [hT _ t w hw, Equiv.apply_symm_apply]

end FurtherTheory.NullMove
