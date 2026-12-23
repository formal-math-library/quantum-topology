/-
Disjoint unions of defect cobordisms.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.RenamingCylinders

/-!
# Disjoint unions of defect cobordisms exist

The disjoint union of two triangulated manifolds is triangulated by the disjoint union of the two
complexes, the vertices of the first doubled and those of the second doubled and increased by one.
So two defect cobordisms have a disjoint union between the disjoint unions of their ends.

## Main results

* `FurtherTheory.RTDefect.isRealisation_union`: the triangulation of a disjoint union.
* `FurtherTheory.RTDefect.sumCobordism`: the disjoint union of two defect cobordisms.
* `FurtherTheory.RTDefect.isUnion_sumCobordism`: it is one in the sense of the relation.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DefectTQFT DefectTQFT.RTDefect Finset
open AbstractSimplicialComplex StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.RTDefect

section Realisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {T₁ : TriangulationB X} {T₂ : TriangulationB Y}
  {n c d : ℕ} {L : Fin (n + 1) → Type u}

/-- The names of the vertices of a disjoint union of triangulations. -/
def unionVertex {m m' : ℕ} (v : Fin m → ℕ) (w : Fin m' → ℕ) : Fin (m + m') → ℕ :=
  Fin.addCases (fun i => 2 * v i) fun j => 2 * w j + 1

@[simp]
theorem unionVertex_castAdd {m m' : ℕ} (v : Fin m → ℕ) (w : Fin m' → ℕ) (i : Fin m) :
    unionVertex v w (Fin.castAdd m' i) = 2 * v i := by
  simp [unionVertex]

@[simp]
theorem unionVertex_natAdd {m m' : ℕ} (v : Fin m → ℕ) (w : Fin m' → ℕ) (j : Fin m') :
    unionVertex v w (Fin.natAdd m j) = 2 * w j + 1 := by
  simp [unionVertex]

theorem exists_image_eq {P : StratifiedComplex L c} {m : ℕ} {v : Fin m → ℕ}
    (hr : ∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v) {s : Finset ℕ} (hs : s ∈ P.faces) :
    ∃ u : Finset (Fin m), u.image v = s := by
  refine ⟨univ.filter fun i => v i ∈ s, ?_⟩
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 hi).2
  · obtain ⟨i, rfl⟩ := hr s hs hx
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)

theorem isTop_of_card {P : StratifiedComplex L c} (hd : d + c = n) {s : Finset ℕ}
    (hs : s ∈ P.faces) (hcard : s.card = d + 1) : P.IsTop s := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨x, hx, ?_⟩
  have h1 := P.card_le hx
  have h2 : (x.1 : ℕ) < n + 1 := x.1.2
  omega

theorem isOfClass_sum (h₁ : TriangulationB.IsOfClass I 1 T₁) (h₂ : TriangulationB.IsOfClass I 1 T₂) :
    TriangulationB.IsOfClass I 1 (T₁.sum T₂) := by
  refine ⟨le_rfl, fun t ht => ?_⟩
  rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨g, hgy, hg, hgi⟩ := h₁.2 s hs
    have hx₀ : Nonempty X := ⟨g fun _ => 0⟩
    refine ⟨Sum.inl ∘ g ∘ ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
      (Fin.castAdd T₂.numVertices i), fun z hz => ?_, ?_⟩
    · obtain ⟨x, hx, hxz⟩ := TriangulationB.exists_append_zero_of_mem_closedFace hz
      have hxm : x ∈ ⋃ u ∈ T₁.faces, closedFace u := Set.mem_iUnion₂.2 ⟨s, hs, hx⟩
      have hz' : z = T₁.sumRealizationMap T₂ (Sum.inl ⟨x, hxm⟩) := Subtype.ext hxz.symm
      rw [hz']
      refine Eq.trans ?_ (T₁.sum_toHomeomorph_inl T₂ ⟨x, hxm⟩).symm
      refine congrArg Sum.inl (Eq.trans (congrArg g ?_) (hgy ⟨x, hxm⟩ hx))
      funext i
      exact Fin.append_left _ _ i
    · refine isOfClass_part ContMDiff.inl (Sum.elim id fun _ => hx₀.some)
        (contMDiff_id.sumElim contMDiff_const) (fun _ => rfl) (extendFirst _ _) _ (fun x => ?_)
        (fun x hx => ?_) (fun z hz => ?_) (fun v hv hsum => ?_) hg hgi
      · funext i
        simp [extendFirst_apply]
      · rw [extendFirst_apply]
        exact TriangulationB.append_zero_mem_closedFace hx
      · obtain ⟨x, hx, rfl⟩ := TriangulationB.exists_append_zero_of_mem_closedFace hz
        have e : (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
            (Fin.castAdd T₂.numVertices i)) (Fin.append x 0) = x :=
          funext fun i => Fin.append_left _ _ i
        rw [e, extendFirst_apply]
        exact ⟨hx, rfl⟩
      · have h0 : ∀ j, v (Fin.natAdd T₁.numVertices j) = 0 := fun j =>
          hv _ fun h => by
            obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
            exact TriangulationB.castAdd_ne_natAdd i j hi
        refine ⟨?_, fun i hi => hv _ fun h => hi (by simpa using h), ?_⟩
        · rw [extendFirst_apply]
          funext k
          induction k using Fin.addCases with
          | left i => simp
          | right j => simp [h0]
        · rw [Fin.sum_univ_add] at hsum
          simpa [h0] using hsum
  · obtain ⟨g, hgy, hg, hgi⟩ := h₂.2 s hs
    have hx₀ : Nonempty Y := ⟨g fun _ => 0⟩
    refine ⟨Sum.inr ∘ g ∘ ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
      (Fin.natAdd T₁.numVertices i), fun z hz => ?_, ?_⟩
    · obtain ⟨x, hx, hxz⟩ := TriangulationB.exists_zero_append_of_mem_closedFace hz
      have hxm : x ∈ ⋃ u ∈ T₂.faces, closedFace u := Set.mem_iUnion₂.2 ⟨s, hs, hx⟩
      have hz' : z = T₁.sumRealizationMap T₂ (Sum.inr ⟨x, hxm⟩) := Subtype.ext hxz.symm
      rw [hz']
      refine Eq.trans ?_ (T₁.sum_toHomeomorph_inr T₂ ⟨x, hxm⟩).symm
      refine congrArg Sum.inr (Eq.trans (congrArg g ?_) (hgy ⟨x, hxm⟩ hx))
      funext i
      exact Fin.append_right _ _ i
    · refine isOfClass_part ContMDiff.inr (Sum.elim (fun _ => hx₀.some) id)
        (contMDiff_const.sumElim contMDiff_id) (fun _ => rfl) (extendLast _ _) _ (fun x => ?_)
        (fun x hx => ?_) (fun z hz => ?_) (fun v hv hsum => ?_) hg hgi
      · funext i
        simp [extendLast_apply]
      · rw [extendLast_apply]
        exact TriangulationB.zero_append_mem_closedFace hx
      · obtain ⟨x, hx, rfl⟩ := TriangulationB.exists_zero_append_of_mem_closedFace hz
        have e : (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ)
            (Fin.natAdd T₁.numVertices i)) (Fin.append 0 x) = x :=
          funext fun i => Fin.append_right _ _ i
        rw [e, extendLast_apply]
        exact ⟨hx, rfl⟩
      · have h0 : ∀ i, v (Fin.castAdd T₂.numVertices i) = 0 := fun i =>
          hv _ fun h => by
            obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h
            exact TriangulationB.castAdd_ne_natAdd i j hj.symm
        refine ⟨?_, fun i hi => hv _ fun h => hi (by simpa using h), ?_⟩
        · rw [extendLast_apply]
          funext k
          induction k using Fin.addCases with
          | left i => simp [h0]
          | right j => simp
        · rw [Fin.sum_univ_add] at hsum
          simpa [h0] using hsum

/-- A sign of a simplex of the first triangulation is its sign in the disjoint union. -/
theorem hasSimplexSign_sum_inl [T2Space X] [T2Space Y] {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I Y} {a : Fin (d + 1) → Fin T₁.numVertices} {ε : ℤˣ}
    (h : HasSimplexSign T₁ o a ε) :
    HasSimplexSign (T₁.sum T₂) (o.sum o') (fun j => Fin.castAdd T₂.numVertices (a j)) ε := by
  unfold HasSimplexSign at h ⊢
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl] at h ⊢
    exact isPositiveOrdering_sum_inl h
  · rw [if_neg (by decide)] at h ⊢
    rw [Manifold.Orientation.neg_sum]
    exact isPositiveOrdering_sum_inl h

/-- A sign of a simplex of the second triangulation is its sign in the disjoint union. -/
theorem hasSimplexSign_sum_inr [T2Space X] [T2Space Y] {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I Y} {a : Fin (d + 1) → Fin T₂.numVertices} {ε : ℤˣ}
    (h : HasSimplexSign T₂ o' a ε) :
    HasSimplexSign (T₁.sum T₂) (o.sum o') (fun j => Fin.natAdd T₁.numVertices (a j)) ε := by
  unfold HasSimplexSign at h ⊢
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl] at h ⊢
    exact isPositiveOrdering_sum_inr h
  · rw [if_neg (by decide)] at h ⊢
    rw [Manifold.Orientation.neg_sum]
    exact isPositiveOrdering_sum_inr h

/-- The disjoint union of two triangulations carries the disjoint union of the two complexes. -/
theorem isRealisation_union [T2Space X] [T2Space Y] {P Q : StratifiedComplex L c}
    {v : Fin T₁.numVertices → ℕ} {w : Fin T₂.numVertices → ℕ} {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation I Y} (hd : d + c = n) (h₁ : IsRealisation P T₁ v o d)
    (h₂ : IsRealisation Q T₂ w o' d) :
    IsRealisation ((P.map (2 * ·)).union (Q.map (2 * · + 1))) (T₁.sum T₂) (unionVertex v w)
      (o.sum o') d := by
  obtain ⟨hc, hi, hf, hr, ho⟩ := h₁
  obtain ⟨hc', hi', hf', hr', ho'⟩ := h₂
  have hP : Set.InjOn (fun v => 2 * v) P.vertices := injOn_two_mul _
  have hQ : Set.InjOn (fun v => 2 * v + 1) Q.vertices := injOn_two_mul_add_one _
  have hU : ∀ t, t ∈ ((P.map (2 * ·)).union (Q.map (2 * · + 1))).faces ↔
      (∃ s ∈ P.faces, s.image (2 * ·) = t) ∨ ∃ s ∈ Q.faces, s.image (2 * · + 1) = t := fun t => by
    rw [faces_union]
    exact or_congr (mem_faces_map hP) (mem_faces_map hQ)
  have hinjv : Function.Injective (unionVertex v w) := fun x y h => by
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [unionVertex_castAdd, unionVertex_natAdd] at h
    · exact congrArg _ (hi (by omega))
    · omega
    · omega
    · exact congrArg _ (hi' (by omega))
  have himg : ∀ s : Finset (Fin T₁.numVertices),
      (s.map (Fin.castAddEmb _)).image (unionVertex v w) = (s.image v).image (2 * ·) :=
    fun s => by simp only [image_map_castAdd, unionVertex_castAdd, Finset.image_image]; rfl
  have himg' : ∀ s : Finset (Fin T₂.numVertices),
      (s.map (Fin.natAddEmb _)).image (unionVertex v w) = (s.image w).image (2 * · + 1) :=
    fun s => by simp only [image_map_natAdd, unionVertex_natAdd, Finset.image_image]; rfl
  refine ⟨isOfClass_sum hc hc', hinjv, fun t => ⟨fun ht => ?_, fun ht => ?_⟩,
    fun t ht => ?_, fun a ha hta => ?_⟩
  · rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact (hU _).2 (Or.inl ⟨_, (hf s).1 hs, (himg s).symm⟩)
    · exact (hU _).2 (Or.inr ⟨_, (hf' s).1 hs, (himg' s).symm⟩)
  · rcases (hU _).1 ht with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
    · obtain ⟨u, rfl⟩ := exists_image_eq hr hs
      exact Or.inl ⟨u, (hf u).2 hs, Finset.image_injective hinjv ((himg u).trans hst)⟩
    · obtain ⟨u, rfl⟩ := exists_image_eq hr' hs
      exact Or.inr ⟨u, (hf' u).2 hs, Finset.image_injective hinjv ((himg' u).trans hst)⟩
  · intro x hx
    rcases (hU t).1 ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;>
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    · obtain ⟨i, rfl⟩ := hr s hs hp
      exact ⟨Fin.castAdd _ i, unionVertex_castAdd v w i⟩
    · obtain ⟨i, rfl⟩ := hr' s hs hp
      exact ⟨Fin.natAdd _ i, unionVertex_natAdd v w i⟩
  · rcases hta with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩ <;> simp only at hst
    · have hmem : ∀ j, ∃ i, Fin.castAdd T₂.numVertices i = a j := fun j => by
        have : a j ∈ s.map (Fin.castAddEmb _) := hst ▸ mem_image_of_mem a (mem_univ j)
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 this
        exact ⟨i, hi⟩
      choose b hb using hmem
      obtain rfl : a = fun j => Fin.castAdd _ (b j) := funext fun j => (hb j).symm
      have hmono : StrictMono (v ∘ b) := fun i j hij => by
        have := ha hij
        simp only [Function.comp, unionVertex_castAdd] at this ⊢
        omega
      have hbf : univ.image b ∈ T₁.faces := by
        have e : (univ.image b).map (Fin.castAddEmb T₂.numVertices) =
            s.map (Fin.castAddEmb _) := by
          rw [hst, Finset.map_eq_image, Finset.image_image]; rfl
        rwa [Finset.map_injective _ e]
      have hs0 := (hf _).1 hbf
      rw [Finset.image_image] at hs0
      have htop : P.IsTop (univ.image (v ∘ b)) := isTop_of_card hd hs0 (by
        rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin])
      have e : univ.image (unionVertex v w ∘ fun j => Fin.castAdd _ (b j)) =
          (univ.image (v ∘ b)).image (2 * ·) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun j _ => unionVertex_castAdd v w (b j)
      have horient : ((P.map (2 * ·)).union (Q.map (2 * · + 1))).orient
          (univ.image (unionVertex v w ∘ fun j => Fin.castAdd _ (b j))) =
          P.orient (univ.image (v ∘ b)) := by
        obtain ⟨hT, hO⟩ := orient_map_image hP htop
        rw [e]
        refine (if_pos (mem_faces.1 hT.mem_faces)).trans ?_
        rw [hO, relabelSign_of_strictMono (fun p q (h : p < q) => by omega), mul_one]
      exact (congrArg (HasSimplexSign _ _ _) horient).mpr (hasSimplexSign_sum_inl (ho b hmono hbf))
    · have hmem : ∀ j, ∃ i, Fin.natAdd T₁.numVertices i = a j := fun j => by
        have : a j ∈ s.map (Fin.natAddEmb _) := hst ▸ mem_image_of_mem a (mem_univ j)
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 this
        exact ⟨i, hi⟩
      choose b hb using hmem
      obtain rfl : a = fun j => Fin.natAdd _ (b j) := funext fun j => (hb j).symm
      have hmono : StrictMono (w ∘ b) := fun i j hij => by
        have := ha hij
        simp only [Function.comp, unionVertex_natAdd] at this ⊢
        omega
      have hbf : univ.image b ∈ T₂.faces := by
        have e : (univ.image b).map (Fin.natAddEmb T₁.numVertices) =
            s.map (Fin.natAddEmb _) := by
          rw [hst, Finset.map_eq_image, Finset.image_image]; rfl
        rwa [Finset.map_injective _ e]
      have hs0 := (hf' _).1 hbf
      rw [Finset.image_image] at hs0
      have htop : Q.IsTop (univ.image (w ∘ b)) := isTop_of_card hd hs0 (by
        rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin])
      have e : univ.image (unionVertex v w ∘ fun j => Fin.natAdd _ (b j)) =
          (univ.image (w ∘ b)).image (2 * · + 1) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun j _ => unionVertex_natAdd v w (b j)
      have hnot : ¬ ((P.map (2 * ·)).label
          ((univ.image (w ∘ b)).image (2 * · + 1))).isSome := fun h => by
        obtain ⟨u, hu, he⟩ := exists_of_mem_faces_map (mem_faces.2 h)
        obtain ⟨p, hp⟩ := nonempty_of_mem_faces hu
        obtain ⟨q, -, hq⟩ := mem_image.1 (he ▸ mem_image_of_mem (2 * ·) hp)
        omega
      have horient : ((P.map (2 * ·)).union (Q.map (2 * · + 1))).orient
          (univ.image (unionVertex v w ∘ fun j => Fin.natAdd _ (b j))) =
          Q.orient (univ.image (w ∘ b)) := by
        obtain ⟨hT, hO⟩ := orient_map_image hQ htop
        rw [e]
        refine (if_neg hnot).trans ?_
        rw [hO, relabelSign_of_strictMono (fun p q (h : p < q) => by omega), mul_one]
      exact (congrArg (HasSimplexSign _ _ _) horient).mpr
        (hasSimplexSign_sum_inr (ho' b hmono hbf))

end Realisation

variable {D : DefectData.{u} 3} {S S' T T' : DefectSurface D}

/-- A vertex of the incoming end is a vertex of the triangulation of a cobordism. -/
theorem exists_vertex_eq_inMap (M : DefectCobordism S S') (i : Fin S.triangulation.numVertices) :
    ∃ j, M.vertex j = M.shape.inMap (S.vertex i) := by
  have h : {S.vertex i} ∈ S.shape.complex.faces := by
    simpa using (S.isRealisation.2.2.1 {i}).1 (S.triangulation.singleton_mem i)
  have h' : ({S.vertex i} : Finset ℕ).image M.shape.inMap ∈ M.shape.complex.faces := by
    rw [mem_faces, M.shape.label_in _ h]
    exact h
  exact M.isRealisation.2.2.2.1 _ h' (by simp)

/-- A vertex of the outgoing end is a vertex of the triangulation of a cobordism. -/
theorem exists_vertex_eq_outMap (M : DefectCobordism S S') (i : Fin S'.triangulation.numVertices) :
    ∃ j, M.vertex j = M.shape.outMap (S'.vertex i) := by
  have h : {S'.vertex i} ∈ S'.shape.complex.faces := by
    simpa using (S'.isRealisation.2.2.1 {i}).1 (S'.triangulation.singleton_mem i)
  have h' : ({S'.vertex i} : Finset ℕ).image M.shape.outMap ∈ M.shape.complex.faces := by
    rw [mem_faces, M.shape.label_out _ h]
    exact h
  exact M.isRealisation.2.2.2.1 _ h' (by simp)

/-- A point of a triangulation has a coordinate that does not vanish. -/
theorem exists_coord_ne_zero {X : Type} [TopologicalSpace X] {T : TriangulationB X}
    (y : ↥(⋃ s ∈ T.faces, closedFace s)) : ∃ i, y.1 i ≠ 0 := by
  by_contra! h
  obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
  have := hy.1.2
  simp [h] at this

/-- On an end the triangulation of a disjoint union is that of the end. -/
theorem sum_compat {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {T₁ : TriangulationB X} {T₂ : TriangulationB Y}
    {T₁' : TriangulationB X'} {T₂' : TriangulationB Y'} {v₁ : Fin T₁.numVertices → ℕ}
    {v₂ : Fin T₂.numVertices → ℕ} {w₁ : Fin T₁'.numVertices → ℕ} {w₂ : Fin T₂'.numVertices → ℕ}
    {f g : ℕ → ℕ} {e : X → X'} {e' : Y → Y'} (hf : ∀ i, ∃ j, w₁ j = f (v₁ i))
    (hg : ∀ i, ∃ j, w₂ j = g (v₂ i))
    (h₁ : ∀ (y : ↥(⋃ s ∈ T₁.faces, closedFace s)) (z : ↥(⋃ s ∈ T₁'.faces, closedFace s)),
      (∀ i j, w₁ j = f (v₁ i) → z.1 j = y.1 i) → T₁'.toHomeomorph z = e (T₁.toHomeomorph y))
    (h₂ : ∀ (y : ↥(⋃ s ∈ T₂.faces, closedFace s)) (z : ↥(⋃ s ∈ T₂'.faces, closedFace s)),
      (∀ i j, w₂ j = g (v₂ i) → z.1 j = y.1 i) → T₂'.toHomeomorph z = e' (T₂.toHomeomorph y))
    (y : ↥(⋃ s ∈ (T₁.sum T₂).faces, closedFace s))
    (z : ↥(⋃ s ∈ (T₁'.sum T₂').faces, closedFace s))
    (hz : ∀ i j, unionVertex w₁ w₂ j =
      (if unionVertex v₁ v₂ i % 2 = 0 then 2 * f (unionVertex v₁ v₂ i / 2)
        else 2 * g (unionVertex v₁ v₂ i / 2) + 1) → z.1 j = y.1 i) :
    (T₁'.sum T₂').toHomeomorph z = Sum.map e e' ((T₁.sum T₂).toHomeomorph y) := by
  have hl : ∀ i j, w₁ j = f (v₁ i) →
      z.1 (Fin.castAdd T₂'.numVertices j) = y.1 (Fin.castAdd T₂.numVertices i) := fun i j h =>
    hz _ _ (by simp [h])
  have hr : ∀ i j, w₂ j = g (v₂ i) →
      z.1 (Fin.natAdd T₁'.numVertices j) = y.1 (Fin.natAdd T₁.numVertices i) := fun i j h =>
    hz _ _ (by
      have e₁ : (2 * v₂ i + 1) % 2 = 1 := by omega
      have e₂ : (2 * v₂ i + 1) / 2 = v₂ i := by omega
      simp [h, e₁, e₂])
  obtain ⟨y | y, rfl⟩ := (T₁.bijective_sumRealizationMap T₂).2 y <;>
    obtain ⟨z | z, rfl⟩ := (T₁'.bijective_sumRealizationMap T₂').2 z
  · refine (T₁'.sum_toHomeomorph_inl T₂' z).trans (Eq.trans (congrArg Sum.inl (h₁ y z ?_))
      (congrArg (Sum.map e e') (T₁.sum_toHomeomorph_inl T₂ y)).symm)
    exact fun i j h => (Fin.append_left _ _ j).symm.trans ((hl i j h).trans (Fin.append_left _ _ i))
  · obtain ⟨i, hi⟩ := exists_coord_ne_zero y
    obtain ⟨j, hj⟩ := hf i
    exact absurd ((Fin.append_left _ _ i).symm.trans ((hl i j hj).symm.trans
      (Fin.append_left _ _ j))) hi
  · obtain ⟨i, hi⟩ := exists_coord_ne_zero y
    obtain ⟨j, hj⟩ := hg i
    exact absurd ((Fin.append_right _ _ i).symm.trans ((hr i j hj).symm.trans
      (Fin.append_right _ _ j))) hi
  · refine (T₁'.sum_toHomeomorph_inr T₂' z).trans (Eq.trans (congrArg Sum.inr (h₂ y z ?_))
      (congrArg (Sum.map e e') (T₁.sum_toHomeomorph_inr T₂ y)).symm)
    exact fun i j h => (Fin.append_right _ _ j).symm.trans
      ((hr i j h).trans (Fin.append_right _ _ i))

/-- The disjoint union of two defect cobordisms, between the disjoint unions of their ends. -/
def sumCobordism (M : DefectCobordism S S') (N : DefectCobordism T T') :
    DefectCobordism (sumSurface S T) (sumSurface S' T') where
  toExtendedBordismB := M.toExtendedBordismB.sum N.toExtendedBordismB
  shape := M.shape.tensor N.shape
  triangulation := M.triangulation.sum N.triangulation
  vertex := unionVertex M.vertex N.vertex
  isRealisation := isRealisation_union rfl M.isRealisation N.isRealisation
  in_compat y z hz := by
    refine (sum_compat (exists_vertex_eq_inMap M) (exists_vertex_eq_inMap N) M.in_compat
      N.in_compat y z hz).trans ?_
    generalize (S.triangulation.sum T.triangulation).toHomeomorph y = x
    cases x <;> rfl
  out_compat y z hz := by
    refine (sum_compat (exists_vertex_eq_outMap M) (exists_vertex_eq_outMap N) M.out_compat
      N.out_compat y z hz).trans ?_
    generalize (S'.triangulation.sum T'.triangulation).toHomeomorph y = x
    cases x <;> rfl

/-- It is a disjoint union in the sense of the relation. -/
theorem isUnion_sumCobordism (M : DefectCobordism S S') (N : DefectCobordism T T') :
    DefectCobordism.IsUnion M N (sumCobordism M N) :=
  ⟨rfl, Prebordism.CollarEquiv.refl (M.shape.tensor N.shape).hasEnds⟩

end FurtherTheory.RTDefect

end
