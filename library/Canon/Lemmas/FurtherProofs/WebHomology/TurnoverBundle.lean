/-
Twisted bundles over the product of the line and the two-sphere with three cone points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFrames

/-!
# Twisted bundles round a vertex

On the two-sphere with three cone points of order two there is only one bundle of quaternion
algebras on which the isotropy acts at all cone points.  The same is true for the product with the
line.

## Main results

* `FurtherProofs.WebHomology.Turnover.isLocallyDouble`,
  `FurtherProofs.WebHomology.Turnover.isSlight_compl_regular`: the singular points.
* `FurtherProofs.WebHomology.Turnover.exists_isCovered`: the isomorphism.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open TightWeb Orbifold Orbifold.OrbifoldSpace

/-- The points which a half turn keeps lie on its axis. -/
private theorem eq_single_of_halfTurn_eq {k : Fin 3} {y : Space} (h : halfTurn k y = y) :
    y = EuclideanSpace.single k (y k) := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.single_apply]
  split_ifs with hi
  · rw [hi]
  · have h1 := congrArg (fun y : Space => y i) h
    beta_reduce at h1
    rw [halfTurn_apply, if_neg hi] at h1
    linarith

/-- The cone points have order two. -/
theorem isLocallyDouble : IsLocallyDouble (𝓡 2) Turnover := by
  let _ := action
  refine isFiniteQuotient_map.isLocallyDouble fun y => ?_
  by_contra! hc
  have h1 := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer (ℤˣ × ℤˣ) y)
  have h2 : Nat.card (ℤˣ × ℤˣ) = 4 := Nat.card_eq_fintype_card.trans rfl
  have h3 : Nat.card (MulAction.stabilizer (ℤˣ × ℤˣ) y) = 4 := by
    rw [h2] at h1
    have h4 := Nat.le_of_dvd (by norm_num) h1
    interval_cases Nat.card (MulAction.stabilizer (ℤˣ × ℤˣ) y) <;> omega
  have h4 := Subgroup.eq_top_of_card_eq _ (h3.trans h2.symm)
  have h5 (k : Fin 3) : (y : Space) = EuclideanSpace.single k ((y : Space) k) := by
    obtain ⟨g, -, hg⟩ := exists_evenFlip_eq k
    have h6 : g ∈ MulAction.stabilizer (ℤˣ × ℤˣ) y := h4 ▸ Subgroup.mem_top g
    exact eq_single_of_halfTurn_eq ((hg y).symm.trans
      (congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 h6)))
  refine ne_zero_of_mem_unit_sphere y (PiLp.ext fun i => ?_)
  rw [h5 (i + 1), PiLp.single_apply, if_neg (by simp)]
  rfl

private theorem finite_compl_regular : (regular : Set (Cover (𝓡 2) Turnover))ᶜ.Finite := by
  have h1 (p : Fin 3 × ℤˣ) : EuclideanSpace.single p.1 ((p.2 : ℤ) : ℝ) ∈ sphere (0 : Space) 1 := by
    obtain h | h := Int.units_eq_one_or p.2 <;> simp [h]
  refine (finite_range fun p => (⟨_, h1 p⟩ : sphere (0 : Space) 1)).subset
    fun (y : sphere (0 : Space) 1) hy => ?_
  obtain ⟨g, hg, hg1⟩ : ∃ g : ℤˣ × ℤˣ, (letI := action; g • y = y) ∧ g ≠ 1 := by
    by_contra! h
    exact hy h
  obtain ⟨k, hk⟩ := exists_halfTurn_eq hg1
  have h2 := eq_single_of_halfTurn_eq ((hk y).trans (congrArg Subtype.val hg))
  have h3 : |(y : Space) k| = 1 := by
    have h4 := norm_eq_of_mem_sphere y
    rwa [h2, PiLp.norm_single] at h4
  obtain h4 | h4 := (abs_eq zero_le_one).1 h3
  · exact ⟨(k, 1), Subtype.ext (by simpa [h4] using h2.symm)⟩
  · exact ⟨(k, -1), Subtype.ext (by simpa [h4] using h2.symm)⟩

/-- The singular points of the product of the line and the sphere have codimension two. -/
theorem isSlight_compl_regular : IsSlight (𝓘(ℝ, ℝ).prod (𝓡 2))
    (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover)))ᶜ := by
  refine IsSlight.of_forall (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) isOpen_regular.isClosed_compl (by simp)
    fun x _ => ?_
  have h1 : IsOpen ((regular : Set (Cover (𝓡 2) Turnover))ᶜ \ {x.2})ᶜ :=
    (finite_compl_regular.subset sdiff_subset).isClosed.isOpen_compl
  refine ⟨_, (h1.preimage continuous_snd).mem_nhds fun h => h.2 rfl, univ,
    range fun t : ℝ => (t, (0 : EuclideanSpace ℝ (Fin 2))), fun v => (v.1, x.2), isOpen_univ,
    subset_univ _, (contDiff_fst.contMDiff.prodMk contMDiff_const).contMDiffOn, ?_, ?_⟩
  · rintro z ⟨hz, hzr⟩
    have h2 : z.2 = x.2 := by
      by_contra h2
      exact hz ⟨fun h => hzr ⟨mem_univ _, h⟩, h2⟩
    exact ⟨_, ⟨z.1, rfl⟩, Prod.ext rfl h2.symm⟩
  · have h2 : ContDiff ℝ 1 fun t : ℝ => (t, (0 : EuclideanSpace ℝ (Fin 2))) := by fun_prop
    refine (add_le_add_left h2.dimH_range_le 2).trans ?_
    simp
    norm_num

/-- The regular points are the images of the points off the axes. -/
private theorem exists_place_eq {x : ℝ × Turnover} (hx : x.1 ∈ Ioo (-2 : ℝ) 2)
    (hxr : (lift x : Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover)) ∈ regular) :
    ∃ y : Space, (∀ k, halfTurn k y ≠ y) ∧ place y = x := by
  let s : sphere (0 : Space) 1 := (lift x.2 : Cover (𝓡 2) Turnover)
  refine ⟨polar.symm (x.1, s), fun k hk => ?_, ?_⟩
  · obtain ⟨g, hg, hgk⟩ := exists_evenFlip_eq k
    have h1 : (2 + x.1) / (2 - x.1) ≠ 0 :=
      (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
    have h2 : halfTurn k s = (s : Space) := smul_right_injective Space h1
      ((halfTurn_smul k _ _).symm.trans hk)
    exact hg (hxr.2 g (Subtype.ext ((hgk s).trans h2)))
  · rw [place, polar.right_inv (x := (x.1, s)) ⟨hx, mem_univ _⟩]
    exact Prod.ext rfl (proj_lift (I := 𝓡 2) x.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Twisted bundles are isomorphic** on the product of a bounded interval and the two-sphere with
three cone points. -/
theorem exists_isCovered {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover) 3}
    (F₀ : QuaternionBundle T₀) {T : MetricFrame I X 3} (F : QuaternionBundle T)
    {j : OpenPartialHomeomorph (ℝ × Turnover) X} (hj : j.source = univ) (hT : T₀.IsPositive T j)
    (h₀ : ∀ p : ℝ × Turnover, (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F₀.toMetricBundle.IsTwistedAt p)
    (h : ∀ p : ℝ × Turnover, (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F.toMetricBundle.IsTwistedAt (j p)) :
    ∃ m : ℝ × Turnover → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, m x (p * q) = m x p * m x q) ∧
      F₀.IsCovered F.toMetricBundle
        (j.restrOpen (Ioo (-1) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)) m := by
  obtain ⟨T₁, F₁, -, h1⟩ := F.exists_carried hT.symm hj
  have hF₁ : F₁.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ] := h1.symm.isCovered
  obtain ⟨p₀, hp₀, hpF₀⟩ := exists_frame F₀
  obtain ⟨p₁, hp₁, hpF₁⟩ := exists_frame F₁
  let _ := action
  obtain ⟨A, hA, m, hKA, hm, h2⟩ := QuaternionBundle.exists_isCovered_of_isTwistedAt
    isLocallyDouble.prod (isFiniteQuotient_map.isSharp (I := 𝓡 2)).prod
    isSlight_compl_regular.isNonseparating (F := F₀) (F' := F₁) (O := Ioo (-2) 2 ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ) hp₀ hp₁
    (fun x hx hxr => by
      obtain ⟨y, hy, rfl⟩ := exists_place_eq hx.1 hxr
      exact ⟨hpF₀ y hy, hpF₁ y hy⟩)
    (fun x _ hxr => by
      have h2 : (lift x.2 : Cover (𝓡 2) Turnover) ∉ regular := fun h => hxr ⟨mem_univ _, h⟩
      exact ⟨h₀ x h2, hF₁.isTwistedAt (hj ▸ mem_univ x) (h x h2)⟩)
    (K := Icc (-1) 1 ×ˢ univ) (isCompact_Icc.prod isCompact_univ)
    (prod_mono_left (Icc_subset_Ioo (by norm_num) (by norm_num)))
  exact ⟨m, hm, .of_forall fun x hx => ⟨_, .rfl, (OpenPartialHomeomorph.ofSet A hA).trans j,
    ⟨hKA ⟨Ioo_subset_Icc_self hx.2.1, mem_univ _⟩, hx.1⟩, .rfl, h2.trans hF₁⟩⟩

end FurtherProofs.WebHomology.Turnover
