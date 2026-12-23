/-
The realisation of a stellar subdivision is homeomorphic to that of the complex.
-/
import Canon.Lemmas.Links2.SimplicialRealization
import Canon.SimplicialComplex.Stellar

/-!
# The realisation of a stellar subdivision

The simplexwise linear map that sends the new vertex of a stellar subdivision to the barycentre of
the subdivided simplex is a homeomorphism of the geometric realisations.

## Main results

* `Published2.SimplicialRealization.continuous_of_support_subset`: a map into a finite part of a
  complex is continuous when all weights are.
* `Published2.SimplicialRealization.isHomeomorph_of_sharedWeight`: the map above is a
  homeomorphism.
-/

noncomputable section

open Convexity

namespace Published2.SimplicialRealization

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- A map to the geometric realisation of `K` is continuous when its weights are continuous and
finitely many vertices are enough for all its values. -/
theorem continuous_of_support_subset {X : Type*} [TopologicalSpace X]
    {f : X → SimplicialRealization K} (T : Finset V) (hT : ∀ x, (f x).1.weights.support ⊆ T)
    (hc : ∀ v, Continuous fun x => (f x).1.weights v) : Continuous f := by
  classical
  let A : {u : Finset V // u ⊆ T ∧ u ∈ K.faces} → Set X := fun u =>
    {x | (f x).1.weights.support ⊆ u.1}
  have hfin : Finite {u : Finset V // u ⊆ T ∧ u ∈ K.faces} :=
    Set.Finite.subset T.powerset.finite_toSet fun u hu => Finset.mem_powerset.2 hu.1
  refine (locallyFinite_of_finite A).continuous ?_ (fun u => ?_) fun u => ?_
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟨_, hT x, (f x).2⟩, Finset.Subset.refl _⟩
  · have : A u = ⋂ v ∈ (u.1 : Set V)ᶜ, {x | (f x).1.weights v = 0} := by
      ext x
      simp only [A, Set.mem_iInter]
      exact ⟨fun h v hv => Finsupp.notMem_support_iff.1 fun h' => hv (h h'),
        fun h v hv => by_contra fun h' => Finsupp.mem_support_iff.1 hv (h v h')⟩
    rw [this]
    exact isClosed_biInter fun v _ => isClosed_eq (hc v) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun x : A u => coordinates (f x) u.1 x.2 :=
      continuous_induced_rng.2 (continuous_pi fun v => (hc v).comp continuous_subtype_val)
    refine ((continuous_ofFace ⟨u.1, u.2.2⟩).comp h).congr fun x => ?_
    exact ofFace_coordinates (f x) ⟨u.1, u.2.2⟩ x.2

section Stellar

variable [DecidableEq V] {s : Finset V} {a : V}

/-- The weights of the point with weights `y` of a stellar subdivision in the coordinates of the
complex: the weight of the new vertex is shared by the vertices of the subdivided simplex. -/
def sharedWeight (s : Finset V) (a : V) (y : V →₀ ℝ) (v : V) : ℝ :=
  (if v = a then 0 else y v) + if v ∈ s then y a / s.card else 0

omit [DecidableEq V] in
theorem notMem_of_mem_faces (ha : a ∉ K.vertices) {t : Finset V} (ht : t ∈ K.faces) : a ∉ t :=
  fun hat => ha ((K.isRelLowerSet_faces ht).2 (by simpa using hat) (by simp))

/-- The vertices with positive shared weight form a simplex of the complex. -/
theorem support_mem_of_sharedWeight (ha : a ∉ K.vertices)
    (y : SimplicialRealization (K.stellarSubdivisionB s a)) {z : StdSimplex ℝ V}
    (hz : ∀ v, z.weights v = sharedWeight s a y.1.weights v) : z.weights.support ∈ K.faces := by
  rcases y.2 with ⟨ht, -⟩ | ⟨-, -, ht⟩
  · have hya : y.1.weights a = 0 := Finsupp.notMem_support_iff.1 (notMem_of_mem_faces ha ht)
    refine (K.isRelLowerSet_faces ht).2 (fun v hv => ?_) z.support_weights_nonempty
    rw [Finsupp.mem_support_iff, hz, sharedWeight, hya] at hv
    rw [Finsupp.mem_support_iff]
    rintro hv0
    simp [hv0] at hv
  · refine (K.isRelLowerSet_faces ht).2 (fun v hv => ?_) z.support_weights_nonempty
    rw [Finsupp.mem_support_iff, hz, sharedWeight] at hv
    by_contra h
    simp only [Finset.mem_union, Finset.mem_erase, Finsupp.mem_support_iff, not_or, not_and,
      not_not] at h
    rw [if_neg h.2, add_zero, ite_ne_left_iff] at hv
    exact hv.2.symm (h.1 hv.1)

/-- The smallest weight on the simplex `s`. -/
private def lowest (hne : s.Nonempty) (x : V →₀ ℝ) : ℝ :=
  s.inf' hne x

/-- The weights of the point with weights `x` in the coordinates of the stellar subdivision. -/
private def subdividedWeight (a : V) (hne : s.Nonempty) (x : V →₀ ℝ) : V →₀ ℝ :=
  x + lowest hne x • (Finsupp.single a (s.card : ℝ) - Finsupp.indicator s fun _ _ => 1)

private theorem subdividedWeight_apply (hne : s.Nonempty) (x : V →₀ ℝ) (v : V) :
    subdividedWeight a hne x v =
      x v + lowest hne x * ((if v = a then (s.card : ℝ) else 0) - if v ∈ s then 1 else 0) := by
  simp [subdividedWeight, Finsupp.single_apply, Finsupp.indicator_apply, eq_comm]

omit [DecidableEq V] in
private theorem sum_subdividedWeight (hne : s.Nonempty) (x : V →₀ ℝ) :
    ((subdividedWeight a hne x).sum fun _ r => r) = x.sum fun _ r => r := by
  have key : ∀ f : V →₀ ℝ, (f.sum fun _ r => r) =
      Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)) f := fun f => by
    simp [Finsupp.linearCombination_apply]
  have h : Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)) (Finsupp.indicator s fun _ _ => (1 : ℝ)) =
      s.card := by
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset s _) _ (by simp)]
    have h1 : ∀ v ∈ s, (Finsupp.indicator s fun _ _ => (1 : ℝ)) v • (1 : ℝ) = 1 := fun v hv => by
      simp [Finsupp.indicator_of_mem hv]
    rw [Finset.sum_congr rfl h1]
    simp
  rw [key, key, subdividedWeight, map_add, map_smul, map_sub, h]
  simp

omit [DecidableEq V] in
private theorem lowest_nonneg (hne : s.Nonempty) (x : StdSimplex ℝ V) :
    0 ≤ lowest hne x.weights :=
  Finset.le_inf' _ _ fun v _ => x.nonneg v

omit [DecidableEq V] in
private theorem lowest_le (hne : s.Nonempty) (x : V →₀ ℝ) {v : V} (hv : v ∈ s) :
    lowest hne x ≤ x v :=
  Finset.inf'_le _ hv

private theorem subdividedWeight_nonneg (hne : s.Nonempty) (has : a ∉ s) (x : StdSimplex ℝ V) :
    0 ≤ subdividedWeight a hne x.weights := by
  intro v
  rw [subdividedWeight_apply]
  have h := lowest_nonneg hne x
  by_cases hv : v ∈ s
  · rw [if_neg fun h' : v = a => has (h' ▸ hv), if_pos hv]
    simpa using lowest_le hne x.weights hv
  · rw [if_neg hv, sub_zero]
    refine add_nonneg (x.nonneg v) (mul_nonneg h ?_)
    split_ifs
    exacts [Nat.cast_nonneg _, le_rfl]

private theorem support_subdividedWeight_mem (hs : s ∈ K.faces) (ha : a ∉ K.vertices)
    (hne : s.Nonempty) (x : SimplicialRealization K) :
    (subdividedWeight a hne x.1.weights).support ∈ (K.stellarSubdivisionB s a).faces := by
  have has := notMem_of_mem_faces ha hs
  obtain ⟨v₀, hv₀, h₀⟩ := s.exists_mem_eq_inf' hne x.1.weights
  rcases (lowest_nonneg hne x.1).eq_or_lt with h | h
  · rw [subdividedWeight, ← h, zero_smul, add_zero]
    exact Or.inl ⟨x.2, fun hsub =>
      Finsupp.mem_support_iff.1 (hsub hv₀) (h₀.symm.trans h.symm)⟩
  · refine Or.inr ⟨?_, fun hsub => ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, subdividedWeight_apply, if_pos rfl, if_neg has, sub_zero]
      have : (0 : ℝ) < s.card := Nat.cast_pos.2 hne.card_pos
      exact (add_pos_of_nonneg_of_pos (x.1.nonneg a) (mul_pos h this)).ne'
    · refine Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase (hsub hv₀)) ?_
      rw [subdividedWeight_apply, if_neg fun h' : v₀ = a => has (h' ▸ hv₀), if_pos hv₀, ← h₀]
      simp [lowest]
    · refine (K.isRelLowerSet_faces x.2).2 (fun v hv => ?_) (hne.mono Finset.subset_union_right)
      rw [Finsupp.mem_support_iff]
      by_cases hvs : v ∈ s
      · exact (h.trans_le (lowest_le hne _ hvs)).ne'
      · have hv := (Finset.mem_union.1 hv).resolve_right hvs
        rw [Finset.mem_erase, Finsupp.mem_support_iff, subdividedWeight_apply, if_neg hvs] at hv
        simpa [hv.1] using hv.2

/-- The point of the stellar subdivision with the subdivided weights. -/
private def toSubdivision (hs : s ∈ K.faces) (ha : a ∉ K.vertices) (x : SimplicialRealization K) :
    SimplicialRealization (K.stellarSubdivisionB s a) :=
  have hne := (K.isRelLowerSet_faces hs).1
  ⟨⟨subdividedWeight a hne x.1.weights,
    subdividedWeight_nonneg hne (notMem_of_mem_faces ha hs) x.1,
    (sum_subdividedWeight hne _).trans x.1.total⟩, support_subdividedWeight_mem hs ha hne x⟩

private theorem continuous_toSubdivision (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    Continuous (toSubdivision hs ha) := by
  have hne := (K.isRelLowerSet_faces hs).1
  have hw : ∀ v, Continuous fun x : SimplicialRealization K =>
      subdividedWeight a hne x.1.weights v := by
    intro v
    simp only [subdividedWeight_apply]
    exact (continuous_weights v).add
      ((Continuous.finset_inf'_apply hne fun w _ => continuous_weights w).mul continuous_const)
  refine continuous_iff_ofFace.2 fun t => continuous_of_support_subset (insert a (t.1 ∪ s)) ?_
    fun v => (hw v).comp (continuous_ofFace t)
  intro x v hv
  by_contra h
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at h
  refine Finsupp.mem_support_iff.1 hv ((subdividedWeight_apply hne _ v).trans ?_)
  rw [if_neg h.1, if_neg h.2.2, weights_ofFace_of_notMem t x h.2.1]
  simp

private theorem exists_weight_eq_zero (hs : s ∈ K.faces) (ha : a ∉ K.vertices)
    (y : SimplicialRealization (K.stellarSubdivisionB s a)) : ∃ v ∈ s, y.1.weights v = 0 := by
  have has := notMem_of_mem_faces ha hs
  rcases y.2 with ⟨-, h⟩ | ⟨-, h, -⟩ <;> obtain ⟨v, hv, h⟩ := Finset.not_subset.1 h
  · exact ⟨v, hv, Finsupp.notMem_support_iff.1 h⟩
  · exact ⟨v, hv, Finsupp.notMem_support_iff.1 fun h' =>
      h (Finset.mem_erase.2 ⟨fun h'' => has (h'' ▸ hv), h'⟩)⟩

/-- **The realisation of a stellar subdivision**: the map to the realisation of the complex that
shares the weight of the new vertex among the vertices of the subdivided simplex is a
homeomorphism. -/
theorem isHomeomorph_of_sharedWeight (hs : s ∈ K.faces) (ha : a ∉ K.vertices)
    {f : SimplicialRealization (K.stellarSubdivisionB s a) → SimplicialRealization K}
    (hf : ∀ y v, (f y).1.weights v = sharedWeight s a y.1.weights v) : IsHomeomorph f := by
  have hne := (K.isRelLowerSet_faces hs).1
  have has := notMem_of_mem_faces ha hs
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  have hlow : ∀ y, lowest hne (f y).1.weights = y.1.weights a / s.card := by
    intro y
    obtain ⟨v₀, hv₀, h₀⟩ := exists_weight_eq_zero hs ha y
    refine le_antisymm ((lowest_le hne _ hv₀).trans_eq ?_) (Finset.le_inf' _ _ fun v hv => ?_)
    · rw [hf, sharedWeight, h₀, if_pos hv₀, ite_self, zero_add]
    · rw [hf, sharedWeight, if_pos hv]
      refine le_add_of_nonneg_left ?_
      split_ifs
      exacts [le_rfl, y.1.nonneg v]
  let e : SimplicialRealization (K.stellarSubdivisionB s a) ≃ₜ SimplicialRealization K :=
    { toFun := f
      invFun := toSubdivision hs ha
      left_inv := fun y => by
        refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun v => ?_))
        refine (subdividedWeight_apply hne _ v).trans ?_
        rw [hlow, hf, sharedWeight]
        by_cases hv : v = a
        · subst hv
          rw [if_pos rfl, if_neg has, if_pos rfl]
          field_simp
          simp [has]
        · by_cases hvs : v ∈ s <;> simp [hv, hvs]
      right_inv := fun x => by
        refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun v => ?_))
        have hxa : x.1.weights a = 0 := Finsupp.notMem_support_iff.1 (notMem_of_mem_faces ha x.2)
        have hw := subdividedWeight_apply (a := a) hne x.1.weights
        refine (hf _ v).trans ?_
        change (if v = a then 0 else subdividedWeight a hne x.1.weights v) +
          (if v ∈ s then subdividedWeight a hne x.1.weights a / s.card else 0) = x.1.weights v
        rw [hw, hw, hxa, if_pos rfl, if_neg has]
        by_cases hv : v = a
        · subst hv
          simp [has, hxa]
        · by_cases hvs : v ∈ s
          · simp [hv, hvs, hcard]
          · simp [hv, hvs]
      continuous_toFun := by
        refine continuous_iff_ofFace.2 fun t =>
          continuous_of_support_subset (t.1 ∪ s) ?_ fun v => ?_
        · intro y v hv
          by_contra h
          simp only [Finset.mem_union, not_or] at h
          refine Finsupp.mem_support_iff.1 hv ((hf _ v).trans ?_)
          rw [sharedWeight, if_neg h.2, weights_ofFace_of_notMem t y h.1]
          simp
        · have : Continuous fun y : SimplicialRealization (K.stellarSubdivisionB s a) =>
              (f y).1.weights v := by
            simp only [hf, sharedWeight]
            refine Continuous.add ?_ ?_ <;> split_ifs
            exacts [continuous_const, continuous_weights v, (continuous_weights a).div_const _,
              continuous_const]
          exact this.comp (continuous_ofFace t)
      continuous_invFun := continuous_toSubdivision hs ha }
  exact e.isHomeomorph

/-- The place of the vertex `v` of the subdivision on `s` with the new vertex `a`: the barycentre of
`s` for `v = a`, and `v` itself for an old vertex. -/
private def place (hs : s ∈ K.faces) (a v : V) : StdSimplex ℝ V :=
  have : Nonempty s := (K.isRelLowerSet_faces hs).1.to_subtype
  if v = a then (ofFace ⟨s, hs⟩ stdSimplex.barycenter).1 else .single v

private theorem weights_iConvexComb_place (hs : s ∈ K.faces) (a : V) (y : StdSimplex ℝ V) (v : V) :
    (y.iConvexComb (place hs a)).weights v =
      sharedWeight s a y.weights v := by
  have h : ∀ i, (place hs a i).weights v =
      (if i = a then (if v ∈ s then (s.card : ℝ)⁻¹ else 0) else 0) +
        if i = v then (if v = a then 0 else 1) else 0 := by
    intro i
    have : Nonempty s := (K.isRelLowerSet_faces hs).1.to_subtype
    unfold place
    by_cases hi : i = a
    · rw [if_pos hi, if_pos hi, hi]
      by_cases hv : v ∈ s
      · rw [weights_ofFace _ _ hv, stdSimplex.barycenter_apply]
        aesop
      · rw [weights_ofFace_of_notMem _ _ hv]
        aesop
    · rw [if_neg hi, if_neg hi]
      by_cases hv : i = v
      · simp [← hv, hi]
      · simp [hv]
  have h0 : ∀ (w : V) (r : ℝ), (if w ∈ y.weights.support then y.weights w * r else 0) =
      y.weights w * r := by
    intro w r
    aesop
  rw [StdSimplex.weights_iConvexComb, Finsupp.sum_apply, sharedWeight]
  simp only [Finsupp.smul_apply, h, Finsupp.sum, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∀ (w : V) (r : ℝ), ∑ i ∈ y.weights.support, y.weights i * (if i = w then r else 0) =
      y.weights w * r := by
    intro w r
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', h0]
  rw [h1, h1, add_comm]
  congr 1 <;> split_ifs <;> simp [div_eq_mul_inv]

/-- **The homeomorphism of a stellar subdivision**: the realisation of the stellar subdivision on
the simplex `s` with the new vertex `a` is homeomorphic to that of the complex by the map that
shares the weight of `a` among the vertices of `s`. -/
theorem exists_homeomorph_sharedWeight (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    ∃ h : SimplicialRealization (K.stellarSubdivisionB s a) ≃ₜ SimplicialRealization K,
      ∀ y v, (h y).1.weights v = sharedWeight s a y.1.weights v :=
  ⟨IsHomeomorph.homeomorph
    (fun y => ⟨y.1.iConvexComb (place hs a),
      support_mem_of_sharedWeight ha y (weights_iConvexComb_place hs a y.1)⟩)
    (isHomeomorph_of_sharedWeight hs ha fun y => weights_iConvexComb_place hs a y.1),
    fun y => weights_iConvexComb_place hs a y.1⟩

end Stellar

end Published2.SimplicialRealization
