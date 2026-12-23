/-
Smooth families of link cobordisms, and their charts.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Smooth families of link cobordisms

A family `S u` of link cobordisms, `u` a real number, is smooth when near every pair of a parameter
and a point of the surface at that parameter it is parametrized by positive parametrizations that
depend smoothly on `u`, when over bounded intervals of parameters it is compact, and when its
collars have locally uniform height.  The ends of the cobordisms may move with `u`.

## Main definitions

* `Knot.IsFamilyChart`: a smooth family of positive parametrizations of a family of surfaces.
* `Knot.LinkCobordism.IsSmoothFamily`: smooth families of link cobordisms.

## Main results

* `Knot.IsFamilyChart.exists_leftInverse`: the parameters are smooth functions of the pair
  (parameter of the family, point).
* `Knot.IsFamilyChart.mem_range_of_hasDerivAt`: velocities of paths in a family are tangent to it.
-/

open scoped Manifold ContDiff Topology

open Filter Set

noncomputable section

namespace Knot

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The maps `q ↦ φ (u, q)`, `u ∈ I`, are positive parametrizations of pieces of the surfaces
`{p | (u, p) ∈ T}` for the pairs of forms `c u`; `φ` is smooth in all its variables and
`w ↦ (w.1, φ w)` maps open sets of variables onto relatively open subsets of `T`. -/
structure IsFamilyChart (T : Set (ℝ × E)) (c : ℝ → E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (I : Set ℝ)
    (V : Set (ℝ × ℝ)) (φ : ℝ × (ℝ × ℝ) → E) : Prop where
  /-- The parameters form an open set. -/
  isOpen_param : IsOpen I
  /-- The variables of the surfaces form an open set. -/
  isOpen_dom : IsOpen V
  /-- The parametrization is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ φ (I ×ˢ V)
  /-- At each parameter it is a positive parametrization. -/
  isPositiveChart : ∀ u ∈ I, IsPositiveChart {p | (u, p) ∈ T} (c u) V fun q => φ (u, q)
  /-- Open sets of variables have relatively open images. -/
  exists_isOpen_image : ∀ W ⊆ I ×ˢ V, IsOpen W →
    ∃ N : Set (ℝ × E), IsOpen N ∧ (fun w => (w.1, φ w)) '' W = T ∩ N

namespace IsFamilyChart

variable {T : Set (ℝ × E)} {c : ℝ → E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {I I' : Set ℝ}
  {V V' : Set (ℝ × ℝ)} {φ φ' : ℝ × (ℝ × ℝ) → E} {w : ℝ × (ℝ × ℝ)}

theorem isOpen_prod (h : IsFamilyChart T c I V φ) : IsOpen (I ×ˢ V) :=
  h.isOpen_param.prod h.isOpen_dom

theorem mapsTo (h : IsFamilyChart T c I V φ) (hw : w ∈ I ×ˢ V) : (w.1, φ w) ∈ T :=
  (h.isPositiveChart w.1 hw.1).mapsTo hw.2

theorem contDiffOn_graph (h : IsFamilyChart T c I V φ) :
    ContDiffOn ℝ ∞ (fun w => (w.1, φ w)) (I ×ˢ V) :=
  contDiff_fst.contDiffOn.prodMk h.contDiffOn

theorem differentiableAt (h : IsFamilyChart T c I V φ) (hw : w ∈ I ×ˢ V) :
    DifferentiableAt ℝ φ w :=
  (h.contDiffOn.differentiableOn (by simp) w hw).differentiableAt (h.isOpen_prod.mem_nhds hw)

theorem differentiableAt_graph (h : IsFamilyChart T c I V φ) (hw : w ∈ I ×ˢ V) :
    DifferentiableAt ℝ (fun w => (w.1, φ w)) w :=
  differentiableAt_fst.prodMk (h.differentiableAt hw)

theorem fderiv_graph_apply (h : IsFamilyChart T c I V φ) (hw : w ∈ I ×ˢ V)
    (v : ℝ × (ℝ × ℝ)) :
    fderiv ℝ (fun w => (w.1, φ w)) w v = (v.1, fderiv ℝ φ w v) := by
  rw [(hasFDerivAt_fst.prodMk (h.differentiableAt hw).hasFDerivAt).fderiv]
  rfl

/-- The derivative of the parametrization of one surface of the family. -/
theorem fderiv_slice_apply (h : IsFamilyChart T c I V φ) (hw : w ∈ I ×ˢ V) (v : ℝ × ℝ) :
    fderiv ℝ (fun q => φ (w.1, q)) w.2 v = fderiv ℝ φ w (0, v) :=
  DFunLike.congr_fun (((h.differentiableAt hw).hasFDerivAt (x := w)).comp (f := fun q => (w.1, q))
    w.2 ((hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2))).fderiv v

theorem injective_fderiv_graph (h : IsFamilyChart T c I V φ) (hw : w ∈ I ×ˢ V) :
    Function.Injective (fderiv ℝ (fun w => (w.1, φ w)) w) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, v⟩ hav
  rw [h.fderiv_graph_apply hw] at hav
  obtain ⟨ha, hv⟩ := Prod.mk_eq_zero.1 hav
  simp only at ha hv
  subst ha
  rw [← h.fderiv_slice_apply hw] at hv
  rw [(h.isPositiveChart w.1 hw.1).injective_fderiv hw.2 (hv.trans (map_zero _).symm)]
  rfl

theorem injOn_graph (h : IsFamilyChart T c I V φ) :
    InjOn (fun w => (w.1, φ w)) (I ×ˢ V) := by
  rintro ⟨u, q⟩ hw ⟨u', q'⟩ hw' heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, heq⟩ := heq
  obtain rfl : q = q' := (h.isPositiveChart u hw.1).injOn hw.2 hw'.2 heq
  rfl

variable [FiniteDimensional ℝ E]

/-- Near each of its points a family of parametrizations has a smooth left inverse, and every
pair (parameter, point of the surface) near it is in its image. -/
theorem exists_leftInverse (h : IsFamilyChart T c I V φ) {w₀ : ℝ × (ℝ × ℝ)}
    (hw₀ : w₀ ∈ I ×ˢ V) :
    ∃ (N : Set (ℝ × E)) (P : ℝ × E → ℝ × (ℝ × ℝ)), IsOpen N ∧ (w₀.1, φ w₀) ∈ N ∧
      ContDiffOn ℝ ∞ P N ∧ (∀ z ∈ T ∩ N, P z ∈ I ×ˢ V ∧ ((P z).1, φ (P z)) = z) ∧
      ∀ w ∈ I ×ˢ V, (w.1, φ w) ∈ N → P (w.1, φ w) = w := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨q, -, L, Θ, W, hW, hw₀W, hWsub, hΘ, -, hWeq⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) h.isOpen_prod hw₀ h.contDiffOn_graph
      (h.injective_fderiv_graph hw₀)
  obtain ⟨N, hN, hNimg⟩ := h.exists_isOpen_image W hWsub hW
  let P : ℝ × E → ℝ × (ℝ × ℝ) := fun z => (L.symm (Θ z)).1
  have hP : ∀ w ∈ W, P (w.1, φ w) = w := fun w hw => by
    simp only [P, (hWeq w hw).2, L.symm_apply_apply]
  refine ⟨N ∩ Θ.source, P, hN.inter Θ.open_source, ⟨?_, (hWeq w₀ hw₀W).1⟩,
    contDiff_fst.comp_contDiffOn
      (L.symm.contDiff.comp_contDiffOn (hΘ.mono inter_subset_right)), ?_, ?_⟩
  · exact (hNimg.subset (mem_image_of_mem _ hw₀W)).2
  · rintro z ⟨hzT, hzN, -⟩
    obtain ⟨w, hw, rfl⟩ := hNimg.symm.subset (show z ∈ T ∩ N from ⟨hzT, hzN⟩)
    rw [hP w hw]
    exact ⟨hWsub hw, rfl⟩
  · rintro w hw ⟨hwN, -⟩
    obtain ⟨w', hw', heq⟩ := hNimg.symm.subset (show (w.1, φ w) ∈ T ∩ N from ⟨h.mapsTo hw, hwN⟩)
    obtain rfl := h.injOn_graph (hWsub hw') hw heq
    exact hP w' hw'

/-- The velocity of a path that runs in the family is tangent to it. -/
theorem mem_range_of_hasDerivAt (h : IsFamilyChart T c I V φ) (hw : w ∈ I ×ˢ V)
    {γ : ℝ → ℝ × E} {s₀ : ℝ} {v : ℝ × E} (h0 : γ s₀ = (w.1, φ w)) (hγ : HasDerivAt γ v s₀)
    (hT : ∀ᶠ s in 𝓝 s₀, γ s ∈ T) :
    v ∈ LinearMap.range (fderiv ℝ (fun w => (w.1, φ w)) w : ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × E) := by
  obtain ⟨N, P, hN, hw₀, hP, hTN, hP0⟩ := h.exists_leftInverse hw
  have hPd : HasFDerivAt P (fderiv ℝ P (γ s₀)) (γ s₀) :=
    ((hP.differentiableOn (by simp)).differentiableAt (hN.mem_nhds (h0 ▸ hw₀))).hasFDerivAt
  have hgd : HasFDerivAt (fun w => (w.1, φ w)) (fderiv ℝ (fun w => (w.1, φ w)) w)
      (P (γ s₀)) := by
    rw [h0, hP0 w hw hw₀]
    exact (h.differentiableAt_graph hw).hasFDerivAt
  have h1 : HasDerivAt (fun s => ((P (γ s)).1, φ (P (γ s))))
      (fderiv ℝ (fun w => (w.1, φ w)) w (fderiv ℝ P (γ s₀) v)) s₀ :=
    hgd.comp_hasDerivAt s₀ (hPd.comp_hasDerivAt s₀ hγ)
  have h2 : γ =ᶠ[𝓝 s₀] fun s => ((P (γ s)).1, φ (P (γ s))) := by
    filter_upwards [hT, hγ.continuousAt.preimage_mem_nhds (hN.mem_nhds (h0 ▸ hw₀))] with s hsT hsN
    exact ((hTN _ ⟨hsT, hsN⟩).2).symm
  exact ⟨_, (hγ.unique (h1.congr_of_eventuallyEq h2)).symm⟩

/-- Two families of parametrizations through one point have the same tangent space there. -/
theorem fderiv_graph_mem_range (h : IsFamilyChart T c I V φ) (h' : IsFamilyChart T c I' V' φ')
    (hw : w ∈ I ×ˢ V) {w' : ℝ × (ℝ × ℝ)} (hw' : w' ∈ I' ×ˢ V')
    (heq : (w'.1, φ' w') = (w.1, φ w)) (v : ℝ × (ℝ × ℝ)) :
    fderiv ℝ (fun w => (w.1, φ' w)) w' v ∈
      LinearMap.range (fderiv ℝ (fun w => (w.1, φ w)) w : ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × E) := by
  have hl : HasDerivAt (fun s : ℝ => w' + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w'
  refine h.mem_range_of_hasDerivAt hw (γ := fun s => ((w' + s • v).1, φ' (w' + s • v))) (s₀ := 0)
    (by simpa using heq) ((h'.differentiableAt_graph hw').hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)) ?_
  filter_upwards [hl.continuousAt.preimage_mem_nhds (h'.isOpen_prod.mem_nhds (by simpa using hw'))]
    with s hs using h'.mapsTo hs

end IsFamilyChart

end Charts

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The pairs of a parameter and a point of the surface at this parameter, collars included. -/
def familyCarrier (S : ∀ u, LinkCobordism (L₀ u) (L₁ u)) :
    Set (ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ)) :=
  {z | z.2 ∈ (S z.1).carrier}

/-- The link cobordisms `S u` form a smooth family in the parameter `u`; their ends may move. -/
structure IsSmoothFamily (S : ∀ u, LinkCobordism (L₀ u) (L₁ u)) : Prop where
  /-- Every point lies in a smooth family of positive parametrizations. -/
  exists_familyChart : ∀ u₀, ∀ p ∈ (S u₀).carrier, ∃ I V φ,
    IsFamilyChart (familyCarrier S) (fun u => (S u).coframe) I V φ ∧
      ∃ q ∈ V, u₀ ∈ I ∧ φ (u₀, q) = p
  /-- Over a bounded interval of parameters the surfaces form a compact set. -/
  isCompact_slab : ∀ a b : ℝ,
    IsCompact (familyCarrier S ∩ Icc a b ×ˢ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
  /-- The collars have locally uniform height. -/
  exists_collar : ∀ u₀, ∃ ε > 0, ∀ᶠ u in 𝓝 u₀, ∀ t x,
    (t < ε → ((x, t) ∈ (S u).carrier ↔ x ∈ (L₀ u).carrier)) ∧
      (1 - ε < t → ((x, t) ∈ (S u).carrier ↔ x ∈ (L₁ u).carrier))

namespace IsSmoothFamily

variable {S : ∀ u, LinkCobordism (L₀ u) (L₁ u)}

/-- On a compact interval of parameters the collars have a uniform height. -/
theorem exists_uniform_collar (hS : IsSmoothFamily S) (a b : ℝ) :
    ∃ ε > 0, ∀ u ∈ Icc a b, ∀ t x,
      (t < ε → ((x, t) ∈ (S u).carrier ↔ x ∈ (L₀ u).carrier)) ∧
        (1 - ε < t → ((x, t) ∈ (S u).carrier ↔ x ∈ (L₁ u).carrier)) := by
  refine (isCompact_Icc (a := a) (b := b)).induction_on
    (p := fun s => ∃ ε > 0, ∀ u ∈ s, ∀ t x,
      (t < ε → ((x, t) ∈ (S u).carrier ↔ x ∈ (L₀ u).carrier)) ∧
        (1 - ε < t → ((x, t) ∈ (S u).carrier ↔ x ∈ (L₁ u).carrier))) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun u hu => hu.elim⟩
  · exact fun s t hst ⟨ε, hε, h⟩ => ⟨ε, hε, fun u hu => h u (hst hu)⟩
  · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro u (hu | hu) τ x <;> refine ⟨fun hτ => ?_, fun hτ => ?_⟩
    · exact (h u hu τ x).1 (hτ.trans_le (min_le_left _ _))
    · exact (h u hu τ x).2 (lt_of_le_of_lt (sub_le_sub (by norm_num) (min_le_left ε ε')) hτ)
    · exact (h' u hu τ x).1 (hτ.trans_le (min_le_right _ _))
    · exact (h' u hu τ x).2 (lt_of_le_of_lt (sub_le_sub (by norm_num) (min_le_right ε ε')) hτ)
  · intro u _
    obtain ⟨ε, hε, h⟩ := hS.exists_collar u
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, ε, hε, fun v hv => hv⟩

end IsSmoothFamily

end LinkCobordism

end Knot
