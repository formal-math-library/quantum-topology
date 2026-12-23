/-
The two sides of a bicollared 2-sphere in Euclidean three-space.
-/
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The sides of a bicollared sphere

Let `c : S × ℝ → M` be an open embedding, with `S` compact and path connected, and `Σ` its middle
level `c (S × {0})`.

* `Manifold3.roundCollar p r`: the bicollar of the round sphere of radius `r` about `p`.
* `Manifold3.joinedIn_compl_bicollar`: the complement of `Σ` has at most two path components, when
  `M` is connected and locally path connected.
* `Manifold3.exists_ball_of_not_joinedIn`: if two points of `ℝ³` lie on different sides of a
  bicollared sphere, a ball bounded by the sphere contains one of them and misses the other.
* `Manifold3.not_range_subset_of_winding`: a closed curve in `ℝ³` that winds once around a set does
  not lie in a ball that misses the set.
-/

namespace Manifold3

open Set Metric Topology
open scoped Real

/-- The bicollar of the sphere of radius `r` about `p`. -/
noncomputable def roundCollar (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p + r • Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))

/-- The bicollar of a round sphere is an open embedding. -/
theorem isOpenEmbedding_roundCollar (p : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (roundCollar p r) := by
  have h := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap Real.expOrderIso.toHomeomorph.isOpenEmbedding))
  exact ((Homeomorph.addLeft p).isOpenEmbedding.comp
    (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding).comp h

/-- The middle level of the bicollar is the round sphere. -/
theorem range_roundCollar (p : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    (range fun x => roundCollar p r (x, 0)) = sphere p r := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    simp [roundCollar, norm_smul, abs_of_pos hr]
  · intro hy
    refine ⟨⟨r⁻¹ • (y - p), ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        mem_sphere_iff_norm.mp hy, inv_mul_cancel₀ hr.ne']
    · simp [roundCollar, smul_smul, hr.ne']

/-- The complement of the middle level of a bicollar `c : S × ℝ → M` has at most two path
components: every point of it can be joined to `c (s, 1)` or to `c (s, -1)`. -/
theorem joinedIn_compl_bicollar {S M : Type*} [TopologicalSpace S] [CompactSpace S]
    [PathConnectedSpace S] [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    [LocallyPathConnectedSpace M] {c : S × ℝ → M} (hc : IsOpenEmbedding c) (s : S) {x : M}
    (hx : x ∉ range fun s => c (s, 0)) :
    JoinedIn (range fun s => c (s, 0))ᶜ x (c (s, 1)) ∨
      JoinedIn (range fun s => c (s, 0))ᶜ x (c (s, -1)) := by
  set F : Set M := (range fun s => c (s, 0))ᶜ with hF
  have hFo : IsOpen F :=
    (isCompact_range (hc.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  have hside : ∀ (I : Set ℝ), Convex ℝ I → 0 ∉ I → ∀ t ∈ I, ∀ u ∈ I, ∀ r : S,
      JoinedIn F (c (r, t)) (c (s, u)) := by
    intro I hI h0 t ht u hu r
    have h1 : IsPathConnected (univ ×ˢ I : Set (S × ℝ)) :=
      isPathConnected_univ.prod (hI.isPathConnected ⟨t, ht⟩)
    refine ((h1.image hc.continuous).joinedIn _ ⟨(r, t), ⟨trivial, ht⟩, rfl⟩ _
      ⟨(s, u), ⟨trivial, hu⟩, rfl⟩).mono ?_
    rintro _ ⟨⟨r', t'⟩, ⟨-, ht'⟩, rfl⟩ ⟨r'', h⟩
    obtain rfl : 0 = t' := congrArg Prod.snd (hc.injective h)
    exact h0 ht'
  have hcol : ∀ q : S × ℝ, c q ∈ F →
      JoinedIn F (c q) (c (s, 1)) ∨ JoinedIn F (c q) (c (s, -1)) := by
    rintro ⟨r, t⟩ hq
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inr (hside (Iio 0) (convex_Iio 0) (by simp) t h _ (by simp) r)
    · exact absurd ⟨r, rfl⟩ hq
    · exact Or.inl (hside (Ioi 0) (convex_Ioi 0) (by simp) t h _ (by simp) r)
  let W : Set M := range c ∪ (pathComponentIn F (c (s, 1)) ∪ pathComponentIn F (c (s, -1)))
  have hWo : IsOpen W :=
    hc.isOpen_range.union ((hFo.pathComponentIn _).union (hFo.pathComponentIn _))
  have hWc : IsClosed W := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    have hyF : y ∈ F := fun ⟨r, hr⟩ => hy (Or.inl ⟨_, hr⟩)
    refine Filter.mem_of_superset ((hFo.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hyF))
      fun z hz hzW => hy (Or.inr ?_)
    have hzy : JoinedIn F y z := hz
    have h2 : JoinedIn F z (c (s, 1)) ∨ JoinedIn F z (c (s, -1)) := by
      rcases hzW with ⟨q, rfl⟩ | h | h
      · exact hcol q hzy.target_mem
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    exact h2.imp (fun h => (hzy.trans h).symm) fun h => (hzy.trans h).symm
  have hW : W = univ := IsClopen.eq_univ ⟨hWc, hWo⟩ ⟨_, Or.inl ⟨(s, 0), rfl⟩⟩
  rcases hW ▸ mem_univ x with ⟨q, rfl⟩ | h | h
  · exact hcol q hx
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- The image of the open unit ball under a continuous map of the closed ball is path connected. -/
theorem isPathConnected_image_ball {E X : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {f : closedBall (0 : E) 1 → X} (hf : Continuous f) :
    IsPathConnected (f '' {x | ‖(x : E)‖ < 1}) := by
  refine IsPathConnected.image ?_ hf
  rw [IsInducing.subtypeVal.isPathConnected_iff]
  have h : Subtype.val '' {x : closedBall (0 : E) 1 | ‖(x : E)‖ < 1} = ball 0 1 := by
    ext z
    simpa using fun h : ‖z‖ < 1 => h.le
  rw [h]
  exact (convex_ball 0 1).isPathConnected ⟨0, by simp⟩

/-- If two points of `ℝ³` lie on different sides of a bicollared sphere, the sphere bounds an
embedded ball that contains one of them and misses the other. -/
theorem exists_ball_of_not_joinedIn
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsOpenEmbedding c) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ range fun s => c (s, 0)) (hy : y ∉ range fun s => c (s, 0))
    (hxy : ¬ JoinedIn (range fun s => c (s, 0))ᶜ x y) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3), IsEmbedding f ∧
      (∀ p q, JoinedIn (range fun s => c (s, 0))ᶜ p q → p ∈ range f → q ∈ range f) ∧
        (x ∈ range f ∧ y ∉ range f ∨ y ∈ range f ∧ x ∉ range f) := by
  obtain ⟨f, hf, hfo, hfS⟩ := exists_ball_of_bicollar_euclidean hc
  set S : Set (EuclideanSpace ℝ (Fin 3)) := range fun s => c (s, 0) with hS
  set U : Set (EuclideanSpace ℝ (Fin 3)) := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} with hU
  have hrange : range f = U ∪ S := by
    rw [hU, ← hfS, ← image_union, ← image_univ]
    congr 1
    ext p
    simpa using le_iff_lt_or_eq.mp (mem_closedBall_zero_iff.mp p.2)
  have hUS : Disjoint U S := by
    rw [hU, ← hfS]
    refine (disjoint_image_iff hf.injective).mpr (Set.disjoint_left.mpr fun p hp hp' => ?_)
    exact (ne_of_lt hp) hp'
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hstay : ∀ p q, JoinedIn Sᶜ p q → p ∈ range f → q ∈ range f := by
    rintro p q ⟨γ, hγ⟩ hp
    by_contra hq
    have h1 : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    obtain ⟨z, -, hz1, hz2⟩ := h1 U (range f)ᶜ hfo hclosed.isOpen_compl
      (by
        rintro _ ⟨t, rfl⟩
        by_cases h : γ t ∈ range f
        · exact Or.inl ((hrange ▸ h).resolve_right (hγ t))
        · exact Or.inr h)
      ⟨p, ⟨0, γ.source⟩, (hrange ▸ hp).resolve_right (γ.source ▸ hγ 0)⟩
      ⟨q, ⟨1, γ.target⟩, hq⟩
    exact hz2 (hrange ▸ Or.inl hz1)
  have hUpc : IsPathConnected U := isPathConnected_image_ball hf.continuous
  have hmem : ∀ p, p ∉ S → p ∈ range f → p ∈ U := fun p hp h => (hrange ▸ h).resolve_right hp
  refine ⟨f, hf, hstay, ?_⟩
  by_cases h1 : x ∈ range f
  · refine Or.inl ⟨h1, fun h2 => hxy ?_⟩
    exact (hUpc.joinedIn x (hmem x hx h1) y (hmem y hy h2)).mono hUS.subset_compl_right
  by_cases h2 : y ∈ range f
  · exact Or.inr ⟨h2, h1⟩
  exfalso
  obtain ⟨s⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hz : f ⟨0, by simp⟩ ∈ U := ⟨_, by simp, rfl⟩
  have hzx : ¬ JoinedIn Sᶜ (f ⟨0, by simp⟩) x := fun h => h1 (hstay _ _ h ⟨_, rfl⟩)
  have hzy : ¬ JoinedIn Sᶜ (f ⟨0, by simp⟩) y := fun h => h2 (hstay _ _ h ⟨_, rfl⟩)
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere one_lt_rank_euclidean 0
      zero_le_one)
  rcases joinedIn_compl_bicollar hc s hx with h3 | h3 <;>
    rcases joinedIn_compl_bicollar hc s hy with h4 | h4 <;>
      rcases joinedIn_compl_bicollar hc s (Set.disjoint_left.mp hUS hz) with h5 | h5
  all_goals first
    | exact hxy (h3.trans h4.symm)
    | exact hzx (h5.trans h3.symm)
    | exact hzy (h5.trans h4.symm)

/-- A closed curve `γ` in `ℝ³` that winds once around a set `B` does not lie in an embedded ball
that misses `B`.  The winding is measured by a continuous complex function `g` that vanishes only
on `B`: along the curve, it is `t ↦ r * exp (i t)`. -/
theorem not_range_subset_of_winding {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * π)) {B : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : Continuous g) (hgB : ∀ x, g x = 0 → x ∈ B) {r : ℂ}
    (hwind : ∀ t : ℝ, g (γ t) = r * Complex.exp (t * Complex.I))
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hf : IsEmbedding f) (hfB : Disjoint (range f) B) : ¬ range γ ⊆ range f := by
  intro hγf
  have hmem : ∀ t, γ t ∈ range f := fun t => hγf ⟨t, rfl⟩
  let u : ℝ → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t =>
    hf.toHomeomorph.symm ⟨γ t, hmem t⟩
  have hu : ∀ t, f (u t) = γ t := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ t, hmem t⟩)
  have huc : Continuous u := hf.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _)
  have huper : ∀ t, u (t + 2 * π) = u t := fun t => hf.injective (by rw [hu, hu, hper])
  let κ : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hκ : Continuous κ := continuous_projIcc
  have hball : ∀ (s : unitInterval) (z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (1 - s : ℝ) • (z : EuclideanSpace ℝ (Fin 3)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun s z => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2)]
      exact mul_le_one₀ (by linarith [s.2.1]) (norm_nonneg _) (mem_closedBall_zero_iff.mp z.2)
  refine Complex.not_exists_circle_contraction r
    (fun p => g (f ⟨_, hball (κ p.1) (u (2 * π * p.2))⟩)) ?_ ?_ ?_ ?_ ?_
  · exact hg.comp (hf.continuous.comp (by fun_prop))
  · exact fun p h0 => Set.disjoint_left.mp hfB ⟨_, rfl⟩ (hgB _ h0)
  · intro s t
    simp only [mul_add, mul_one, huper]
  · intro t
    have h0 : κ 0 = 0 := projIcc_left _
    simp only [h0, Set.Icc.coe_zero, sub_zero, one_smul, Subtype.coe_eta, hu, hwind]
    congr 2
    push_cast
    ring
  · intro t
    have h1 : κ 1 = 1 := projIcc_right _
    simp only [h1, Set.Icc.coe_one, sub_self, zero_smul]

end Manifold3
