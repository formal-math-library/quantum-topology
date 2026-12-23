/-
Staircase triangulations of the region between two sections, and their collapse.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Canon.Lemmas.SimplicialComplex.ConvexInFace

/-!
# Staircases

Let `H` be a finite complex in a real vector space, `d` a vector such that no line in its
direction meets the polyhedron of `H` twice, and `lo ≤ hi` functions that are affine on each face
of `H`. The region of the points `x + t • d` with `lo x ≤ t ≤ hi x` is triangulated by staircases,
and collapses onto the graph of `lo` together with the columns over any given subcomplex.

* `HandleCalculus.stairFaces`, `HandleCalculus.stairMap`: the staircases and their realisation.
* `HandleCalculus.exists_staircase`: the triangulation and the collapse.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

/-- Clipping the partial sums of nonnegative numbers, taken in decreasing order of rank, at a
level cuts the numbers so that they add up to the level. -/
theorem sum_min_sub_min {ι : Type*} [DecidableEq ι] (r : ι → ℕ) (w : ι → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (c : Finset ι) :
    InjOn r (c : Set ι) →
      ∑ h ∈ c, (min s ((∑ b ∈ c.filter fun b => r h < r b, w b) + w h) -
        min s (∑ b ∈ c.filter fun b => r h < r b, w b)) = min s (∑ b ∈ c, w b) := by
  induction c using Finset.induction_on_min_value r with
  | empty => intro _; simp [hs]
  | @insert a c ha hmin ih =>
    intro hr
    rw [Finset.coe_insert] at hr
    have hlt : ∀ x ∈ c, r a < r x := fun x hx => lt_of_le_of_ne (hmin x hx) fun h =>
      ha ((hr (mem_insert a _) (mem_insert_of_mem a hx) h) ▸ hx)
    have hfa : (insert a c).filter (fun b => r a < r b) = c := by
      rw [Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_true_of_mem hlt]
    have hfc : ∀ h ∈ c, (insert a c).filter (fun b => r h < r b) = c.filter fun b => r h < r b :=
      fun h hh => by rw [Finset.filter_insert, if_neg (not_lt.2 (hlt h hh).le)]
    have e : ∑ h ∈ c, (min s ((∑ b ∈ (insert a c).filter fun b => r h < r b, w b) + w h) -
        min s (∑ b ∈ (insert a c).filter fun b => r h < r b, w b)) = min s (∑ b ∈ c, w b) := by
      rw [← ih (hr.mono (subset_insert a _))]
      exact Finset.sum_congr rfl fun h hh => by rw [hfc h hh]
    rw [Finset.sum_insert ha, hfa, e, Finset.sum_insert ha, add_comm (w a)]
    ring

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The end below (`inl`) or above (`inr`) of the vertical segment over a point. -/
def stairPoint (d : E) (lo hi : E → ℝ) : E ⊕ E → E :=
  Sum.elim (fun h => h + lo h • d) fun h => h + hi h • d

/-- The linear map that realises the ends of vertical segments. -/
noncomputable def stairMap (d : E) (lo hi : E → ℝ) : (E ⊕ E →₀ ℝ) →ₗ[ℝ] E :=
  Finsupp.linearCombination ℝ (stairPoint d lo hi)

/-- The weights of the base point of a combination of ends of vertical segments. -/
noncomputable def stairWeights (E : Type*) : (E ⊕ E →₀ ℝ) →ₗ[ℝ] (E →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun o => Finsupp.single (Sum.elim id id o) 1

/-- The height of a combination of ends of vertical segments. -/
noncomputable def stairHeight (lo hi : E → ℝ) : (E ⊕ E →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (Sum.elim lo hi)

omit [AddCommGroup E] [Module ℝ E] in
/-- The weight of a base vertex is the sum of the weights of the two ends over it. -/
theorem stairWeights_apply (y : E ⊕ E →₀ ℝ) (h : E) :
    stairWeights E y h = y (.inl h) + y (.inr h) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, hf, hg]
    ring
  | single o b =>
    rcases o with a | a <;>
      simp [stairWeights, Finsupp.single_apply]

/-- A combination of ends lies over its base point at its height. -/
theorem stairMap_eq (d : E) (lo hi : E → ℝ) (y : E ⊕ E →₀ ℝ) :
    stairMap d lo hi y = weightedSum E (stairWeights E y) + stairHeight lo hi y • d := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, add_smul, hf, hg]
    abel
  | single o b =>
    rcases o with a | a <;>
      simp [stairMap, stairWeights, stairHeight, stairPoint, smul_add, smul_smul]

omit [AddCommGroup E] [Module ℝ E] in
/-- The base point has the same total weight. -/
theorem coordSum_stairWeights (y : E ⊕ E →₀ ℝ) :
    coordSum E (stairWeights E y) = coordSum (E ⊕ E) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single o b => simp [stairWeights]

variable [DecidableEq E]

/-- The base of a set of ends. -/
def stairBase (u : Finset (E ⊕ E)) : Finset E :=
  u.image (Sum.elim id id)

omit [AddCommGroup E] [Module ℝ E] in
/-- The support of the base weights of a nonnegative combination is the base of its support. -/
theorem support_stairWeights {y : E ⊕ E →₀ ℝ} (hy : ∀ o, 0 ≤ y o) :
    (stairWeights E y).support = stairBase y.support := by
  ext h
  simp only [stairBase, Finset.mem_image, Finsupp.mem_support_iff, stairWeights_apply, Sum.exists,
    Sum.elim_inl, Sum.elim_inr, id_eq, exists_eq_right]
  rw [ne_eq, add_eq_zero_iff_of_nonneg (hy _) (hy _), not_and_or]

/-- The staircases over a complex, the vertices of the base ranked by `r`: the ends over a face,
no upper end where the segment is a point, and no proper lower end of higher rank than an upper
one. -/
def stairFaces (H : SimplicialComplex ℝ E) (lo hi : E → ℝ) (r : E → ℕ) :
    PreAbstractSimplicialComplex (E ⊕ E) where
  faces := {u | stairBase u ∈ H.faces ∧ (∀ b, Sum.inr b ∈ u → lo b ≠ hi b) ∧
    ∀ a b, Sum.inl a ∈ u → Sum.inr b ∈ u → lo a ≠ hi a → r a ≤ r b}
  isRelLowerSet_faces := fun _ hu =>
    ⟨Finset.image_nonempty.1 (H.nonempty_of_mem_faces hu.1), fun _ hv hne =>
      ⟨H.down_closed hu.1 (Finset.image_subset_image hv) (hne.image _),
        fun b hb => hu.2.1 b (hv hb), fun a b ha hb => hu.2.2 a b (hv ha) (hv hb)⟩⟩

/-- The faces of the staircases over a finite complex are finitely many. -/
theorem finite_stairFaces {H : SimplicialComplex ℝ E} (hH : H.faces.Finite) (lo hi : E → ℝ)
    (r : E → ℕ) : (stairFaces H lo hi r).faces.Finite := by
  refine (hH.biUnion fun c _ => (c.disjSum c).powerset.finite_toSet).subset fun u hu => ?_
  refine mem_biUnion hu.1 (Finset.mem_powerset.2 fun o ho => ?_)
  have : Sum.elim id id o ∈ stairBase u := Finset.mem_image_of_mem _ ho
  rcases o with a | a
  · exact Finset.inl_mem_disjSum.2 this
  · exact Finset.inr_mem_disjSum.2 this

variable {H : SimplicialComplex ℝ E} {d : E} {lo hi : E → ℝ} {r : E → ℕ}

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- On the support of a base point the height is the height of the lower section plus the
weights of the upper ends times the lengths of the segments. -/
theorem stairHeight_eq (y : E ⊕ E →₀ ℝ) (s : Finset E)
    (hs : ∀ o ∈ y.support, Sum.elim id id o ∈ s) :
    stairHeight lo hi y =
      ∑ h ∈ s, stairWeights E y h * lo h + ∑ h ∈ s, y (.inr h) * (hi h - lo h) := by
  have hsub : y.support ⊆ s.disjSum s := fun o ho => by
    rcases o with a | a
    · exact Finset.inl_mem_disjSum.2 (hs _ ho)
    · exact Finset.inr_mem_disjSum.2 (hs _ ho)
  rw [stairHeight, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset y hsub (fun i a => a • Sum.elim lo hi i)
      fun _ _ => zero_smul ℝ _, Finset.sum_disjSum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [stairWeights_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
  ring

omit [DecidableEq E] in
/-- The value of a function affine on the faces at a point with given weights. -/
theorem apply_weightedSum {H : SimplicialComplex ℝ E} {f : E → ℝ}
    (hf : ∀ c ∈ H.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn f g (convexHull ℝ (c : Set E)))
    {μ : E →₀ ℝ} (h0 : ∀ i, 0 ≤ μ i) (h1 : coordSum E μ = 1) (hμ : μ.support ∈ H.faces) :
    f (weightedSum E μ) = ∑ h ∈ μ.support, μ h * f h := by
  have hz : ∀ i, i ∉ μ.support → μ i = 0 := fun i => Finsupp.notMem_support_iff.1
  have h1' : ∑ h ∈ μ.support, μ h = 1 := (coordSum_eq_sum hz).symm.trans h1
  obtain ⟨g, hg⟩ := hf _ hμ
  rw [weightedSum_eq_sum hz, hg ((convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1'
    fun i hi => subset_convexHull ℝ _ hi), affineMap_apply_sum_smul g _ _ h1']
  exact Finset.sum_congr rfl fun h hh => by rw [hg (subset_convexHull ℝ _ hh)]

/-- The realisation of the staircases is injective. -/
theorem injOn_stairMap
    (hle : ∀ h ∈ H.vertices, lo h ≤ hi h) (hr : InjOn r H.vertices)
    (hd : ∀ x ∈ H.space, ∀ x' ∈ H.space, ∀ t : ℝ, x + t • d = x' → t = 0) :
    InjOn (stairMap d lo hi) (onFinsupp (𝕜 := ℝ) (stairFaces H lo hi r)).space := by
  classical
  intro y hy y' hy' heq
  obtain ⟨h0, h1, hsb, hsr, hsl⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
  obtain ⟨h0', h1', hsb', hsr', hsl'⟩ := (mem_space_onFinsupp_iff_support _ y').1 hy'
  have hspace : ∀ z : E ⊕ E →₀ ℝ, (∀ o, 0 ≤ z o) → coordSum (E ⊕ E) z = 1 →
      stairBase z.support ∈ H.faces →
      stairWeights E z ∈ (onFinsupp (𝕜 := ℝ) H.toPreAbstractSimplicialComplex).space := by
    intro z z0 z1 zb
    exact (mem_space_onFinsupp_iff_support _ _).2
      ⟨fun h => stairWeights_apply z h ▸ add_nonneg (z0 _) (z0 _),
        (coordSum_stairWeights z).trans z1, support_stairWeights z0 ▸ zb⟩
  have hmem := hspace y h0 h1 hsb
  have hmem' := hspace y' h0' h1' hsb'
  have hin : ∀ μ ∈ (onFinsupp (𝕜 := ℝ) H.toPreAbstractSimplicialComplex).space,
      weightedSum E μ ∈ H.space := fun μ hμ => image_weightedSum_space H ▸ mem_image_of_mem _ hμ
  rw [stairMap_eq, stairMap_eq] at heq
  have ht : stairHeight lo hi y - stairHeight lo hi y' = 0 :=
    hd _ (hin _ hmem) _ (hin _ hmem') _ (by rw [sub_smul, add_sub, heq]; abel)
  rw [sub_eq_zero] at ht
  rw [ht] at heq
  have hμ : stairWeights E y = stairWeights E y' := injOn_weightedSum H hmem hmem'
    (add_right_cancel heq)
  set c := stairBase y.support with hc
  have hc' : stairBase y'.support = c := by
    rw [hc, ← support_stairWeights h0, ← support_stairWeights h0', hμ]
  rw [stairHeight_eq y c fun o ho => Finset.mem_image_of_mem _ ho,
    stairHeight_eq y' c fun o ho => hc' ▸ Finset.mem_image_of_mem _ ho, hμ, add_right_inj] at ht
  have hsum : ∀ h, y (.inl h) + y (.inr h) = y' (.inl h) + y' (.inr h) := fun h => by
    rw [← stairWeights_apply, ← stairWeights_apply, hμ]
  have hvert : ∀ h ∈ c, h ∈ H.vertices := fun h hh =>
    H.down_closed hsb (Finset.singleton_subset_iff.2 hh) (Finset.singleton_nonempty h)
  have hcase : (∀ h, y (.inr h) ≤ y' (.inr h)) ∨ ∀ h, y' (.inr h) ≤ y (.inr h) := by
    by_contra! hcon
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hcon
    have ea : Sum.inr a ∈ y.support :=
      Finsupp.mem_support_iff.2 (lt_of_le_of_lt (h0' _) ha).ne'
    have eb : Sum.inr b ∈ y'.support :=
      Finsupp.mem_support_iff.2 (lt_of_le_of_lt (h0 _) hb).ne'
    have la : Sum.inl a ∈ y'.support :=
      Finsupp.mem_support_iff.2 (ne_of_gt (by linarith [h0 (.inl a), hsum a]))
    have lb : Sum.inl b ∈ y.support :=
      Finsupp.mem_support_iff.2 (ne_of_gt (by linarith [h0' (.inl b), hsum b]))
    have e1 := hsl b a lb ea (hsr' b eb)
    have e2 := hsl' a b la eb (hsr a ea)
    have hac : a ∈ c := hc ▸ Finset.mem_image_of_mem (Sum.elim id id) ea
    have hbc : b ∈ c := hc' ▸ Finset.mem_image_of_mem (Sum.elim id id) eb
    have hab := hr (hvert a hac) (hvert b hbc) (le_antisymm e2 e1)
    subst hab
    linarith
  have hr' : ∀ h, y (.inr h) = y' (.inr h) := by
    intro h
    by_cases hh : h ∈ c
    · by_cases hlh : lo h = hi h
      · rw [Finsupp.notMem_support_iff.1 fun e => hsr h e hlh,
          Finsupp.notMem_support_iff.1 fun e => hsr' h e hlh]
      · have hz : ∀ g ∈ c, (y (.inr g) - y' (.inr g)) * (hi g - lo g) = 0 := by
          have hs : ∑ g ∈ c, (y (.inr g) - y' (.inr g)) * (hi g - lo g) = 0 := by
            simp only [sub_mul, Finset.sum_sub_distrib, ht, sub_self]
          rcases hcase with hle' | hle'
          · exact fun g hg => (Finset.sum_eq_zero_iff_of_nonpos fun i hic =>
              mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle' i))
                (sub_nonneg.2 (hle i (hvert i hic)))).1 hs g hg
          · exact fun g hg => (Finset.sum_eq_zero_iff_of_nonneg fun i hic =>
              mul_nonneg (sub_nonneg.2 (hle' i)) (sub_nonneg.2 (hle i (hvert i hic)))).1 hs g hg
        exact sub_eq_zero.1
          ((mul_eq_zero.1 (hz h hh)).resolve_right (sub_ne_zero.2 (Ne.symm hlh)))
    · rw [Finsupp.notMem_support_iff.1
          fun e => hh (hc ▸ Finset.mem_image_of_mem (Sum.elim id id) e),
        Finsupp.notMem_support_iff.1
          fun e => hh (hc' ▸ Finset.mem_image_of_mem (Sum.elim id id) e)]
  ext (h | h)
  · linarith [hsum h, hr' h]
  · exact hr' h

/-- Every point of the region between the sections is realised by a staircase over the face that
carries its base, by lower ends alone if it lies on the lower section. -/
theorem exists_stairMap_eq
    (hlo : ∀ c ∈ H.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn lo g (convexHull ℝ (c : Set E)))
    (hhi : ∀ c ∈ H.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn hi g (convexHull ℝ (c : Set E)))
    (hle : ∀ h ∈ H.vertices, lo h ≤ hi h) (hr : InjOn r H.vertices)
    {μ : E →₀ ℝ} (hμ : μ ∈ (onFinsupp (𝕜 := ℝ) H.toPreAbstractSimplicialComplex).space)
    {t : ℝ} (ht : t ∈ Icc (lo (weightedSum E μ)) (hi (weightedSum E μ))) :
    ∃ y ∈ (onFinsupp (𝕜 := ℝ) (stairFaces H lo hi r)).space,
      stairMap d lo hi y = weightedSum E μ + t • d ∧ stairBase y.support = μ.support ∧
        (t = lo (weightedSum E μ) → ∀ b, Sum.inr b ∉ y.support) := by
  classical
  obtain ⟨h0, h1, hc⟩ := (mem_space_onFinsupp_iff_support _ μ).1 hμ
  set c := μ.support with hcdef
  have hvert : ∀ h ∈ c, h ∈ H.vertices := fun h hh =>
    H.down_closed hc (Finset.singleton_subset_iff.2 hh) (Finset.singleton_nonempty h)
  set s := t - lo (weightedSum E μ) with hsdef
  have hs : 0 ≤ s := sub_nonneg.2 ht.1
  set w : E → ℝ := fun h => μ h * (hi h - lo h) with hwdef
  have hw : ∀ h ∈ c, 0 ≤ w h := fun h hh => mul_nonneg (h0 h) (sub_nonneg.2 (hle h (hvert h hh)))
  set T : E → ℝ := fun h => ∑ b ∈ c.filter (fun b => r h < r b), w b with hTdef
  have hT : ∀ h, 0 ≤ T h := fun h =>
    Finset.sum_nonneg fun b hb => hw b (Finset.mem_filter.1 hb).1
  set δ : E → ℝ := fun h => min s (T h + w h) - min s (T h) with hδdef
  have hδ : ∀ h ∈ c, 0 ≤ δ h ∧ δ h ≤ w h := fun h hh => by
    have := hw h hh
    simp only [hδdef]
    rcases le_total s (T h) with e | e <;> rcases le_total s (T h + w h) with e' | e' <;>
      simp only [min_eq_left, min_eq_right, e, e'] <;> constructor <;> linarith
  let β : E →₀ ℝ := Finsupp.onFinset c (fun h => if h ∈ c then δ h / (hi h - lo h) else 0)
    fun h hh => by
      by_contra e
      exact hh (if_neg e)
  have hβc : ∀ h ∈ c, 0 ≤ β h ∧ β h ≤ μ h ∧ β h * (hi h - lo h) = δ h := fun h hh => by
    have e : β h = δ h / (hi h - lo h) := if_pos hh
    rcases (sub_nonneg.2 (hle h (hvert h hh))).eq_or_lt with hz | hp
    · have : δ h = 0 := le_antisymm ((hδ h hh).2.trans (by simp [hwdef, ← hz])) (hδ h hh).1
      exact ⟨by simp [e, this], by simp [e, this, h0 h], by simp [e, this]⟩
    · refine ⟨e ▸ div_nonneg (hδ h hh).1 hp.le, e ▸ (div_le_iff₀ hp).2 (hδ h hh).2, ?_⟩
      rw [e, div_mul_cancel₀ _ hp.ne']
  have hβn : ∀ h, h ∉ c → β h = 0 := fun h hh => if_neg hh
  have hβμ : ∀ h, 0 ≤ β h ∧ β h ≤ μ h := fun h => by
    by_cases hh : h ∈ c
    · exact ⟨(hβc h hh).1, (hβc h hh).2.1⟩
    · rw [hβn h hh]
      exact ⟨le_rfl, h0 h⟩
  let y : E ⊕ E →₀ ℝ := Finsupp.sumElim (μ - β) β
  have hyl : ∀ h, y (.inl h) = μ h - β h := fun h => by simp [y]
  have hyr : ∀ h, y (.inr h) = β h := fun h => by simp [y]
  have hy0 : ∀ o, 0 ≤ y o := by
    rintro (h | h)
    · rw [hyl]; linarith [hβμ h]
    · rw [hyr]; exact (hβμ h).1
  have hwy : stairWeights E y = μ := by
    ext h
    rw [stairWeights_apply, hyl, hyr]
    ring
  have hbase : stairBase y.support = c := by rw [← support_stairWeights hy0, hwy]
  have hne : ∀ h, Sum.inr h ∈ y.support → h ∈ c ∧ δ h ≠ 0 := fun h hh => by
    rw [Finsupp.mem_support_iff, hyr] at hh
    have hhc : h ∈ c := by
      by_contra e
      exact hh (hβn h e)
    exact ⟨hhc, fun e => hh (by rw [show β h = δ h / (hi h - lo h) from if_pos hhc, e, zero_div])⟩
  refine ⟨y, (mem_space_onFinsupp_iff_support _ y).2 ⟨hy0, ?_, hbase ▸ hc, ?_, ?_⟩, ?_, hbase, ?_⟩
  · rw [← coordSum_stairWeights, hwy, h1]
  · intro b hb e
    obtain ⟨hbc, hδb⟩ := hne b hb
    exact hδb (le_antisymm ((hδ b hbc).2.trans (by simp [hwdef, e])) (hδ b hbc).1)
  · intro a b ha hb hla
    obtain ⟨hbc, hδb⟩ := hne b hb
    rw [Finsupp.mem_support_iff, hyl] at ha
    have hac : a ∈ c := by
      by_contra e
      exact ha (by rw [hβn a e, Finsupp.notMem_support_iff.1 (hcdef ▸ e)]; ring)
    by_contra! hlt
    have hbs : T b < s := by
      by_contra! e
      refine hδb ?_
      simp only [hδdef]
      rw [min_eq_left e, min_eq_left (by linarith [hw b hbc])]
      ring
    have has : s < T a + w a := by
      by_contra! e
      refine ha (sub_eq_zero.2 (mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm hla)) ?_))
      rw [(hβc a hac).2.2]
      simp only [hδdef]
      rw [min_eq_right e, min_eq_right (by linarith [hw a hac]), hwdef]
      ring
    have hTle : T a + w a ≤ T b := by
      simp only [hTdef]
      rw [add_comm, ← Finset.sum_insert (a := a) fun e : a ∈ c.filter (fun x => r a < r x) =>
        lt_irrefl _ (Finset.mem_filter.1 e).2]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        fun x hx _ => hw x (Finset.mem_filter.1 hx).1
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_filter.2 ⟨hac, hlt⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, hlt.trans (Finset.mem_filter.1 hx).2⟩
    linarith
  · rw [stairMap_eq, hwy]
    congr 2
    have hsum : ∑ h ∈ c, w h = hi (weightedSum E μ) - lo (weightedSum E μ) := by
      rw [apply_weightedSum hhi h0 h1 hc, apply_weightedSum hlo h0 h1 hc, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ => by simp only [hwdef]; ring
    rw [stairHeight_eq y c fun o ho => hbase ▸ Finset.mem_image_of_mem _ ho, hwy,
      ← apply_weightedSum hlo h0 h1 hc,
      Finset.sum_congr rfl fun h hh => by rw [hyr, (hβc h hh).2.2]]
    simp only [hδdef, hTdef]
    rw [sum_min_sub_min r w s hs c (hr.mono fun h hh => hvert h hh), hsum,
      min_eq_left (sub_le_sub_right ht.2 _)]
    ring
  · intro htlo b hb
    obtain ⟨hbc, hδb⟩ := hne b hb
    refine hδb ?_
    have : s = 0 := sub_eq_zero.2 htlo
    simp only [hδdef, this, min_eq_left (hT b), min_eq_left (add_nonneg (hT b) (hw b hbc)),
      sub_self]

omit [DecidableEq E] in
/-- **Staircases.** The region between two sections over a finite complex has a finite
triangulation, fibred over the faces, which collapses onto the lower section together with the
columns over a subcomplex `K`. -/
theorem exists_staircase (H K : SimplicialComplex ℝ E) (hH : H.faces.Finite)
    (hK : K.faces ⊆ H.faces) (d : E) (lo hi : E → ℝ)
    (hlo : ∀ c ∈ H.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn lo g (convexHull ℝ (c : Set E)))
    (hhi : ∀ c ∈ H.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn hi g (convexHull ℝ (c : Set E)))
    (hle : ∀ h ∈ H.vertices, lo h ≤ hi h)
    (hd : ∀ x ∈ H.space, ∀ x' ∈ H.space, ∀ t : ℝ, x + t • d = x' → t = 0) :
    ∃ S B : SimplicialComplex ℝ E, S.faces.Finite ∧
      S.space = {z | ∃ x ∈ H.space, ∃ t ∈ Icc (lo x) (hi x), z = x + t • d} ∧
      B.space = {z | ∃ x ∈ H.space, ∃ t ∈ Icc (lo x) (hi x),
        (t = lo x ∨ x ∈ K.space) ∧ z = x + t • d} ∧
      (∀ c ∈ H.faces, ∃ u ∈ B.faces, (u : Set E) = (fun x => x + lo x • d) '' (c : Set E)) ∧
      (∀ c ∈ H.faces, ∃ u ∈ S.faces, (u : Set E) = (fun x => x + hi x • d) '' (c : Set E)) ∧
      (∀ u ∈ B.faces, (∃ c ∈ H.faces, (u : Set E) = (fun x => x + lo x • d) '' (c : Set E)) ∨
        ∃ c ∈ K.faces, convexHull ℝ (u : Set E) ⊆
          {z | ∃ x ∈ convexHull ℝ (c : Set E), ∃ t ∈ Icc (lo x) (hi x), z = x + t • d}) ∧
      (∀ u ∈ S.faces, ∃ c ∈ H.faces, convexHull ℝ (u : Set E) ⊆
          {z | ∃ x ∈ convexHull ℝ (c : Set E), ∃ t ∈ Icc (lo x) (hi x), z = x + t • d}) ∧
      Relation.ReflTransGen IsElementaryCollapse S B := by
  classical
  have hV : (H.vertices).Finite := by
    rw [vertices_eq]
    exact hH.biUnion fun c _ => c.finite_toSet
  let r : E → ℕ := fun v =>
    if h : v ∈ hV.toFinset then (hV.toFinset.equivFin ⟨v, h⟩ : ℕ) else 0
  have hr : InjOn r H.vertices := fun a ha b hb h => by
    simp only [r, dif_pos (hV.mem_toFinset.2 ha), dif_pos (hV.mem_toFinset.2 hb)] at h
    exact congrArg Subtype.val (hV.toFinset.equivFin.injective (Fin.ext h))
  let P := stairFaces H lo hi r
  let PB : PreAbstractSimplicialComplex (E ⊕ E) :=
    { faces := {u | u ∈ P.faces ∧ (stairBase u ∈ K.faces ∨ ∀ b, Sum.inr b ∉ u)}
      isRelLowerSet_faces := fun u hu => ⟨(P.isRelLowerSet_faces hu.1).1, fun v hv hne =>
        ⟨(P.isRelLowerSet_faces hu.1).2 hv hne, hu.2.imp
          (fun h => K.down_closed h (Finset.image_subset_image hv) (hne.image _))
          fun h b hb => h b (hv hb)⟩⟩ }
  let Φ := stairMap d lo hi
  have hinj := injOn_stairMap (lo := lo) (hi := hi) hle hr hd
  have hspaceB : (onFinsupp (𝕜 := ℝ) PB).space ⊆ (onFinsupp (𝕜 := ℝ) P).space := fun y hy =>
    (mem_space_onFinsupp_iff_support _ y).2
      (((mem_space_onFinsupp_iff_support _ y).1 hy).imp_right fun h => ⟨h.1, h.2.1⟩)
  let S := (onFinsupp (𝕜 := ℝ) P).imageOfInjOn Φ hinj
  let B := (onFinsupp (𝕜 := ℝ) PB).imageOfInjOn Φ (hinj.mono hspaceB)
  let φ := stairPoint d lo hi
  have himage : ∀ u : Finset (E ⊕ E),
      (u.image fun o => Finsupp.single o (1 : ℝ)).image Φ = u.image φ := fun u => by
    rw [Finset.image_image]
    exact Finset.image_congr fun o _ => by simp [Φ, φ, stairMap]
  have hSf : ∀ v, v ∈ S.faces ↔ ∃ u ∈ P.faces, u.image φ = v := fun v => by
    constructor
    · rintro ⟨w, ⟨u, hu, hw⟩, hv⟩
      exact ⟨u, hu, by rw [← himage, ← hv, ← hw]⟩
    · rintro ⟨u, hu, hv⟩
      exact ⟨_, ⟨u, hu, rfl⟩, (himage u).trans hv⟩
  have hBf : ∀ v, v ∈ B.faces ↔ ∃ u ∈ PB.faces, u.image φ = v := fun v => by
    constructor
    · rintro ⟨w, ⟨u, hu, hw⟩, hv⟩
      exact ⟨u, hu, by rw [← himage, ← hv, ← hw]⟩
    · rintro ⟨u, hu, hv⟩
      exact ⟨_, ⟨u, hu, rfl⟩, (himage u).trans hv⟩
  have hPfin : P.faces.Finite := finite_stairFaces hH lo hi r
  -- points of the realisation
  have hfwd : ∀ y ∈ (onFinsupp (𝕜 := ℝ) P).space,
      ∃ μ ∈ (onFinsupp (𝕜 := ℝ) H.toPreAbstractSimplicialComplex).space,
        μ.support = stairBase y.support ∧
        ∃ t ∈ Icc (lo (weightedSum E μ)) (hi (weightedSum E μ)),
          Φ y = weightedSum E μ + t • d ∧
            ((∀ b, Sum.inr b ∉ y.support) → t = lo (weightedSum E μ)) := by
    intro y hy
    obtain ⟨h0, h1, hs, -, -⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
    have hsup := support_stairWeights h0
    have hμ0 : ∀ h, 0 ≤ stairWeights E y h := fun h =>
      stairWeights_apply y h ▸ add_nonneg (h0 _) (h0 _)
    have hμ1 := (coordSum_stairWeights y).trans h1
    have hμs : (stairWeights E y).support ∈ H.faces := hsup ▸ hs
    refine ⟨stairWeights E y, (mem_space_onFinsupp_iff_support _ _).2 ⟨hμ0, hμ1, hμs⟩, hsup,
      stairHeight lo hi y, ?_, stairMap_eq d lo hi y, ?_⟩
    · rw [stairHeight_eq y _ fun o ho => (congrArg (Sum.elim id id o ∈ ·) hsup).mpr
          (Finset.mem_image_of_mem _ ho),
        apply_weightedSum hlo hμ0 hμ1 hμs, apply_weightedSum hhi hμ0 hμ1 hμs, mem_Icc]
      have hv : ∀ h ∈ (stairWeights E y).support, 0 ≤ hi h - lo h := fun h hh => sub_nonneg.2
        (hle h (H.down_closed hμs (Finset.singleton_subset_iff.2 hh) (Finset.singleton_nonempty h)))
      refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun h hh => mul_nonneg (h0 _) (hv h hh)),
        ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun h hh => ?_
      rw [stairWeights_apply]
      nlinarith [mul_nonneg (h0 (.inl h)) (hv h hh)]
    · intro hno
      rw [stairHeight_eq y _ fun o ho => (congrArg (Sum.elim id id o ∈ ·) hsup).mpr
          (Finset.mem_image_of_mem _ ho),
        apply_weightedSum hlo hμ0 hμ1 hμs,
        Finset.sum_eq_zero (s := _) (f := fun h => y (.inr h) * _)
          fun h _ => by rw [Finsupp.notMem_support_iff.1 (hno h), zero_mul], add_zero]
  have hrange : ∀ u : Finset (E ⊕ E), u ∈ P.faces →
      convexHull ℝ (u.image φ : Set E) ⊆ {z | ∃ x ∈ convexHull ℝ (stairBase u : Set E),
        ∃ t ∈ Icc (lo x) (hi x), z = x + t • d} := by
    intro u hu z hz
    rw [← himage, Finset.coe_image, ← Φ.image_convexHull] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hy' := convexHull_subset_space ((image_single_mem_faces_onFinsupp P u).2 hu) hy
    obtain ⟨μ, hμ, hsup, t, ht, hΦ, -⟩ := hfwd y hy'
    refine ⟨weightedSum E μ, ?_, t, ht, hΦ⟩
    rw [← image_weightedSum_convexHull]
    refine mem_image_of_mem _ ((mem_convexHull_image_single _ _).2 ?_)
    obtain ⟨hμ0, hμ1, -⟩ := (mem_space_onFinsupp_iff_support _ μ).1 hμ
    have hsub : μ.support ⊆ stairBase u := by
      rw [hsup]
      refine Finset.image_subset_image fun o ho => ?_
      by_contra e
      exact Finsupp.mem_support_iff.1 ho (((mem_convexHull_image_single u y).1 hy).2.2 o e)
    have hz' : ∀ i, i ∉ stairBase u → μ i = 0 :=
      fun i hi => Finsupp.notMem_support_iff.1 fun e => hi (hsub e)
    exact ⟨hμ0, (coordSum_eq_sum hz').symm.trans hμ1, hz'⟩
  have hphull : ∀ c : Finset E, c ∈ H.faces →
      stairBase (c.image fun h => if lo h = hi h then Sum.inl h else Sum.inr h) = c := fun c _ => by
    rw [stairBase, Finset.image_image]
    refine (Finset.image_congr fun h _ => ?_).trans Finset.image_id
    by_cases e : lo h = hi h <;> simp [e]
  refine ⟨S, B, finite_faces_imageOfInjOn _ _ _ (hPfin.image _), ?_, ?_, fun c hc => ?_,
    fun c hc => ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [space_imageOfInjOn]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨μ, hμ, -, t, ht, hΦ, -⟩ := hfwd y hy
      exact ⟨_, image_weightedSum_space H ▸ mem_image_of_mem _ hμ, t, ht, hΦ⟩
    · rintro ⟨x, hx, t, ht, rfl⟩
      rw [← image_weightedSum_space H] at hx
      obtain ⟨μ, hμ, rfl⟩ := hx
      obtain ⟨y, hy, he, -⟩ := exists_stairMap_eq (d := d) hlo hhi hle hr hμ ht
      exact ⟨y, hy, he⟩
  · rw [space_imageOfInjOn]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨μ, hμ, hsup, t, ht, hΦ, hno⟩ := hfwd y (hspaceB hy)
      refine ⟨_, image_weightedSum_space H ▸ mem_image_of_mem _ hμ, t, ht, ?_, hΦ⟩
      obtain ⟨-, -, hcase⟩ := ((mem_space_onFinsupp_iff_support _ y).1 hy).2
      refine hcase.symm.imp hno fun hb => ?_
      rw [← image_weightedSum_space K]
      obtain ⟨hμ0, hμ1, -⟩ := (mem_space_onFinsupp_iff_support _ μ).1 hμ
      exact mem_image_of_mem _ ((mem_space_onFinsupp_iff_support _ μ).2 ⟨hμ0, hμ1, hsup ▸ hb⟩)
    · rintro ⟨x, hx, t, ht, hcase, rfl⟩
      obtain ⟨μ, hμ, rfl, hμK⟩ : ∃ μ ∈ (onFinsupp (𝕜 := ℝ) H.toPreAbstractSimplicialComplex).space,
          weightedSum E μ = x ∧ (x ∈ K.space → μ.support ∈ K.faces) := by
        by_cases hxK : x ∈ K.space
        · rw [← image_weightedSum_space K] at hxK
          obtain ⟨μ, hμ, rfl⟩ := hxK
          obtain ⟨a, b, c⟩ := (mem_space_onFinsupp_iff_support _ μ).1 hμ
          exact ⟨μ, (mem_space_onFinsupp_iff_support _ μ).2 ⟨a, b, hK c⟩, rfl, fun _ => c⟩
        · rw [← image_weightedSum_space H] at hx
          obtain ⟨μ, hμ, rfl⟩ := hx
          exact ⟨μ, hμ, rfl, fun h => absurd h hxK⟩
      obtain ⟨y, hy, he, hb, hno⟩ := exists_stairMap_eq (d := d) hlo hhi hle hr hμ ht
      obtain ⟨a, b, c⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
      exact ⟨y, (mem_space_onFinsupp_iff_support _ y).2 ⟨a, b, c,
        hcase.symm.imp (fun h => hb ▸ hμK h) hno⟩, he⟩
  · refine ⟨(c.image Sum.inl).image φ, (hBf _).2 ⟨_, ⟨⟨?_, by simp, by simp⟩, Or.inr (by simp)⟩,
      rfl⟩, ?_⟩
    · rw [stairBase, Finset.image_image]
      simpa using hc
    · rw [Finset.image_image, Finset.coe_image]
      rfl
  · refine ⟨(c.image fun h => if lo h = hi h then Sum.inl h else Sum.inr h).image φ,
      (hSf _).2 ⟨_, ⟨(hphull c hc).symm ▸ hc, fun b hb => ?_, fun a b ha _ hla => ?_⟩, rfl⟩, ?_⟩
    · obtain ⟨h, -, hh⟩ := Finset.mem_image.1 hb
      split_ifs at hh with e
      cases hh
      exact e
    · obtain ⟨h, -, hh⟩ := Finset.mem_image.1 ha
      split_ifs at hh with e
      cases hh
      exact absurd e hla
    · rw [Finset.image_image, Finset.coe_image]
      refine Set.image_congr fun h _ => ?_
      by_cases e : lo h = hi h <;> simp [φ, stairPoint, e]
  · obtain ⟨u, ⟨hu, hcase⟩, rfl⟩ := (hBf v).1 hv
    rcases hcase with hcase | hcase
    · exact Or.inr ⟨_, hcase, hrange u hu⟩
    · refine Or.inl ⟨_, hu.1, ?_⟩
      rw [stairBase, Finset.coe_image, Finset.coe_image, Set.image_image]
      refine Set.image_congr fun o ho => ?_
      rcases o with a | a
      · rfl
      · exact absurd (Finset.mem_coe.1 ho) (hcase a)
  · obtain ⟨u, hu, rfl⟩ := (hSf v).1 hv
    exact ⟨_, hu.1, hrange u hu⟩
  -- the pairs
  have hφinj : ∀ o o', {o} ∈ P.faces → {o'} ∈ P.faces → φ o = φ o' → o = o' := by
    intro o o' ho ho' h
    have e : ∀ q, {q} ∈ P.faces → Finsupp.single q (1 : ℝ) ∈ (onFinsupp (𝕜 := ℝ) P).space :=
      fun q hq => vertices_subset_space ((single_mem_vertices_onFinsupp P q).2 hq)
    exact single_one_injective (hinj (e o ho) (e o' ho') (by simpa [φ, stairMap] using h))
  have hsing : ∀ u ∈ P.faces, ∀ o ∈ u, {o} ∈ P.faces := fun u hu o ho =>
    (P.isRelLowerSet_faces hu).2 (Finset.singleton_subset_iff.2 ho) (Finset.singleton_nonempty o)
  have himginj : ∀ u ∈ P.faces, ∀ u' ∈ P.faces, u.image φ ⊆ u'.image φ → u ⊆ u' := by
    intro u hu u' hu' h o ho
    obtain ⟨o', ho', he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem φ ho))
    rwa [← hφinj o' o (hsing u' hu' o' ho') (hsing u hu o ho) he]
  have himgeq : ∀ u ∈ P.faces, ∀ u' ∈ P.faces, u.image φ = u'.image φ → u = u' :=
    fun u hu u' hu' h => (himginj u hu u' hu' h.le).antisymm (himginj u' hu' u hu h.ge)
  let m : Finset (E ⊕ E) → E := fun u =>
    if h : u.toRight.Nonempty then Classical.choose (u.toRight.exists_min_image r h) else 0
  have hm : ∀ u : Finset (E ⊕ E), (∃ b, Sum.inr b ∈ u) →
      Sum.inr (m u) ∈ u ∧ ∀ b, Sum.inr b ∈ u → r (m u) ≤ r b := by
    rintro u ⟨b, hb⟩
    have h : u.toRight.Nonempty := ⟨b, Finset.mem_toRight.2 hb⟩
    simp only [m, dif_pos h]
    exact ⟨Finset.mem_toRight.1 (Classical.choose_spec (u.toRight.exists_min_image r h)).1,
      fun b hb => (Classical.choose_spec (u.toRight.exists_min_image r h)).2 b
        (Finset.mem_toRight.2 hb)⟩
  -- faces outside the lower complex come in pairs that differ in the lower end at `m`
  have hvert : ∀ u ∈ P.faces, ∀ b, Sum.inr b ∈ u → b ∈ H.vertices := fun u hu b hb =>
    H.down_closed hu.1 (Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨_, hb, rfl⟩))
      (Finset.singleton_nonempty b)
  have hmeq : ∀ u ∈ P.faces, ∀ w ∈ P.faces, (∀ b, Sum.inr b ∈ u ↔ Sum.inr b ∈ w) →
      (∃ b, Sum.inr b ∈ u) → m u = m w := by
    intro u hu w hw hiff hex
    obtain ⟨hm1, hm2⟩ := hm u hex
    obtain ⟨hm3, hm4⟩ := hm w ⟨_, (hiff _).1 hex.choose_spec⟩
    exact hr (hvert u hu _ hm1) (hvert w hw _ hm3)
      (le_antisymm (hm2 _ ((hiff _).2 hm3)) (hm4 _ ((hiff _).1 hm1)))
  let D₀ : Finset (Finset (E ⊕ E)) :=
    hPfin.toFinset.filter fun u => u ∉ PB.faces ∧ Sum.inl (m u) ∉ u
  have hD₀ : ∀ u ∈ D₀, u ∈ P.faces ∧ u ∉ PB.faces ∧ Sum.inl (m u) ∉ u ∧ ∃ b, Sum.inr b ∈ u := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hu
    refine ⟨hPfin.mem_toFinset.1 h1, h2, h3, ?_⟩
    by_contra! e
    exact h2 ⟨hPfin.mem_toFinset.1 h1, Or.inr e⟩
  let f₀ : Finset (E ⊕ E) → Finset (E ⊕ E) := fun u => insert (Sum.inl (m u)) u
  have hf₀ : ∀ u ∈ D₀, f₀ u ∈ P.faces ∧ m (f₀ u) = m u := by
    intro u hu
    obtain ⟨hP, -, -, hex⟩ := hD₀ u hu
    obtain ⟨hm1, hm2⟩ := hm u hex
    have hfP : f₀ u ∈ P.faces := by
      refine ⟨?_, fun b hb => hP.2.1 b (by simpa [f₀] using hb), fun a b ha hb hla => ?_⟩
      · have : stairBase (f₀ u) = stairBase u := by
          rw [stairBase, stairBase, Finset.image_insert, Finset.insert_eq_of_mem]
          exact Finset.mem_image.2 ⟨_, hm1, rfl⟩
        rw [this]
        exact hP.1
      · have hb' : Sum.inr b ∈ u := by simpa [f₀] using hb
        rcases Finset.mem_insert.1 ha with h | h
        · cases h
          exact hm2 b hb'
        · exact hP.2.2 a b h hb' hla
    exact ⟨hfP, hmeq _ hfP u hP (fun b => by simp [f₀]) ⟨_, Finset.mem_insert_of_mem hm1⟩⟩
  have hpair : ∀ w ∈ P.faces, w ∉ PB.faces → ∃ u ∈ D₀, (w = u ∨ w = f₀ u) ∧ m u = m w ∧
      u = w.erase (Sum.inl (m w)) := by
    intro w hw hwB
    have hex : ∃ b, Sum.inr b ∈ w := by
      by_contra! e
      exact hwB ⟨hw, Or.inr e⟩
    obtain ⟨hm1, -⟩ := hm w hex
    have hmem : Sum.inr (m w) ∈ w.erase (Sum.inl (m w)) :=
      Finset.mem_erase.2 ⟨Sum.inr_ne_inl, hm1⟩
    have huP : w.erase (Sum.inl (m w)) ∈ P.faces :=
      (P.isRelLowerSet_faces hw).2 (Finset.erase_subset _ _) ⟨_, hmem⟩
    have hmm : m (w.erase (Sum.inl (m w))) = m w :=
      hmeq _ huP w hw (fun b => by simp) ⟨_, hmem⟩
    have huB : w.erase (Sum.inl (m w)) ∉ PB.faces := by
      rintro ⟨-, h | h⟩
      · refine hwB ⟨hw, Or.inl ?_⟩
        convert h using 1
        refine (Finset.image_subset_image (Finset.erase_subset _ _)).antisymm' fun x hx => ?_
        obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
        by_cases e : o = Sum.inl (m w)
        · exact Finset.mem_image.2 ⟨_, hmem, by rw [e]; rfl⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨e, ho⟩)
      · exact h _ hmem
    refine ⟨_, Finset.mem_filter.2 ⟨hPfin.mem_toFinset.2 huP, huB, by simp [hmm]⟩, ?_, hmm, rfl⟩
    by_cases e : Sum.inl (m w) ∈ w
    · exact Or.inr (by rw [show f₀ _ = insert (Sum.inl (m (w.erase (Sum.inl (m w))))) _ from rfl,
        hmm, Finset.insert_erase e])
    · exact Or.inl (Finset.erase_eq_of_notMem e).symm
  -- transfer to the images
  let pre : Finset E → Finset (E ⊕ E) := fun v =>
    (hPfin.toFinset.biUnion id).filter fun o => φ o ∈ v
  have hpre : ∀ u ∈ P.faces, pre (u.image φ) = u := by
    intro u hu
    ext o
    simp only [pre, Finset.mem_filter, Finset.mem_biUnion, hPfin.mem_toFinset, id_eq,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨u', hu', ho⟩, o', ho', he⟩
      rwa [← hφinj o' o (hsing u hu o' ho') (hsing u' hu' o ho) he]
    · exact fun ho => ⟨⟨u, hu, ho⟩, o, ho, rfl⟩
  let N := hV.toFinset.card
  let M := (hPfin.toFinset.biUnion id).card + 1
  refine reflTransGen_collapse_of_matching S B (D₀.image fun u => u.image φ)
    (fun v => (f₀ (pre v)).image φ) (fun v => (N - r (m (pre v))) * M + v.card) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := (hSf v).1 hv
      by_cases hB : u ∈ PB.faces
      · exact Or.inl ((hBf _).2 ⟨u, hB, rfl⟩)
      · obtain ⟨w, hw, hor, -, -⟩ := hpair u hu hB
        refine Or.inr ⟨w.image φ, Finset.mem_image_of_mem _ hw, ?_⟩
        rw [hpre w (hD₀ w hw).1]
        exact hor.imp (congrArg _) (congrArg _)
    · rintro (hv | ⟨τ, hτ, hv⟩)
      · obtain ⟨u, hu, rfl⟩ := (hBf v).1 hv
        exact (hSf _).2 ⟨u, hu.1, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ
        rw [hpre w (hD₀ w hw).1] at hv
        rcases hv with rfl | rfl
        · exact (hSf _).2 ⟨w, (hD₀ w hw).1, rfl⟩
        · exact (hSf _).2 ⟨_, (hf₀ w hw).1, rfl⟩
  · rintro τ hτ hB
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨u, hu, he⟩ := (hBf _).1 hB
    exact (hD₀ w hw).2.1 (himgeq u hu.1 w (hD₀ w hw).1 he ▸ hu)
  · rintro τ hτ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ
    simp only [hpre w (hD₀ w hw).1]
    exact Finset.image_subset_image (Finset.subset_insert _ _)
  · rintro τ hτ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨hwP, -, hl, -⟩ := hD₀ w hw
    simp only [hpre w hwP]
    have hio : ∀ u ∈ P.faces, InjOn φ (u : Set (E ⊕ E)) := fun u hu a ha b hb =>
      hφinj a b (hsing u hu a ha) (hsing u hu b hb)
    rw [Finset.card_image_of_injOn (hio _ (hf₀ w hw).1), Finset.card_image_of_injOn (hio _ hwP),
      Finset.card_insert_of_notMem hl]
  · rintro τ hτ τ' hτ' h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hτ'
    simp only [hpre w (hD₀ w hw).1] at h
    have he := himgeq _ (hf₀ w hw).1 w' (hD₀ w' hw').1 h
    refine (hD₀ w' hw').2.2.1 ?_
    rw [← he, (hf₀ w hw).2]
    exact Finset.mem_insert_self _ _
  · rintro τ hτ τ' hτ' h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hτ'
    simp only [hpre w (hD₀ w hw).1, hpre w' (hD₀ w' hw').1] at h
    have he := himgeq _ (hf₀ w hw).1 _ (hf₀ w' hw').1 h
    have hmw : m w = m w' := by rw [← (hf₀ w hw).2, he, (hf₀ w' hw').2]
    congr 1
    rw [← Finset.erase_insert (hD₀ w hw).2.2.1, show insert _ w = f₀ w from rfl, he, hmw,
      show f₀ w' = insert _ w' from rfl, Finset.erase_insert (hD₀ w' hw').2.2.1]
  · rintro τ hτ v hv hsub
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ
    obtain ⟨hwP, hwB, hwl, hex⟩ := hD₀ w hw
    obtain ⟨u, hu, rfl⟩ := (hSf v).1 hv
    have hwu : w ⊆ u := himginj w hwP u hu hsub
    have huB : u ∉ PB.faces := fun h => hwB ((PB.isRelLowerSet_faces h).2 hwu
      (Finset.image_nonempty.1 (H.nonempty_of_mem_faces hwP.1)))
    obtain ⟨w', hw', hor, hmw', he'⟩ := hpair u hu huB
    have hw'P := (hD₀ w' hw').1
    simp only [hpre w hwP]
    by_cases hww : w' = w
    · subst hww
      rcases hor with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr ⟨w'.image φ, Finset.mem_image_of_mem _ hw', ?_, by
      rw [hpre w' hw'P]; exact hor.imp (congrArg _) (congrArg _)⟩)
    simp only [hpre w' hw'P]
    obtain ⟨hm1, hm2⟩ := hm w hex
    obtain ⟨hu1, hu2⟩ := hm u ⟨_, hwu hm1⟩
    have hle' : r (m w') ≤ r (m w) := hmw' ▸ hu2 _ (hwu hm1)
    have hN : ∀ b ∈ H.vertices, r b < N := fun b hb => by
      simp only [r, dif_pos (hV.mem_toFinset.2 hb)]
      exact Fin.isLt _
    have hcardM : (w.image φ).card < M := Nat.lt_succ_of_le (Finset.card_image_le.trans
      (Finset.card_le_card fun o ho =>
        Finset.mem_biUnion.2 ⟨w, hPfin.mem_toFinset.2 hwP, ho⟩))
    rcases hle'.lt_or_eq with hlt | heq
    · have hN1 := hN _ (hvert w hwP _ hm1)
      have h1 : (N - r (m w)) + 1 ≤ N - r (m w') := by omega
      calc (N - r (m w)) * M + (w.image φ).card < (N - r (m w) + 1) * M := by
            rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ (N - r (m w')) * M := Nat.mul_le_mul_right M h1
        _ ≤ _ := Nat.le_add_right _ _
    · rw [heq]
      refine Nat.add_lt_add_left ?_ _
      have hmm : m w' = m w := hmw'.trans (hr (hvert u hu _ hu1) (hvert w hwP _ hm1)
        (by rw [← hmw', heq]))
      have hsubw : w ⊂ w' := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun o ho => ?_, Ne.symm hww⟩
        rw [he']
        refine Finset.mem_erase.2 ⟨?_, hwu ho⟩
        rintro rfl
        rw [← hmw', hmm] at ho
        exact hwl ho
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.image_subset_image hsubw.1, fun e => hww (himgeq w hwP w' hw'P e).symm⟩)

end HandleCalculus
