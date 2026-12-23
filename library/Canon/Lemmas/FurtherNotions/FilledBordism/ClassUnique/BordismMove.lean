import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.EndMatch
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.HalfExtension
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.MapFamily
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabTangent

/-!
# Moving a bordism to another one with the same 4-manifold

Two bordisms with coloured boundary, of dimension four, have parts in the half-space that are the
same compact 4-manifold with corners.  Near their ends they agree.  Then the first is moved to the
second away from smaller intervals.

## Main results

* `FurtherNotions.exists_isMove`: the map that moves the first to the second.
* `FurtherNotions.exists_mem_tangentSpace_snd_eq`, `FurtherNotions.exists_mem_tangentSpace_wall_ne_zero`:
  the tangent spaces of a bordism over its intervals.
-/

open Bundle Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- A compact set in an open box lies in a smaller one. -/
theorem exists_box_of_isCompact {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)} (hC : IsCompact C)
    {β α : ι → ℝ} (h : C ⊆ univ.pi fun i => Ioo (β i) (α i)) :
    ∃ ε > 0, C ⊆ univ.pi fun i => Ioo (β i + ε) (α i - ε) := by
  classical
  obtain ⟨ε, hε, hεO⟩ := hC.exists_cthickening_subset_open
    (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo) h
  refine ⟨ε, hε, fun t ht i _ => ?_⟩
  have hd (s : ℝ) (hs : |s| = ε) : t + Pi.single i s ∈ univ.pi fun i => Ioo (β i) (α i) :=
    hεO (Metric.mem_cthickening_of_dist_le _ _ _ _ ht (by simp [Pi.norm_single, hs]))
  have h₁ := (hd (-ε) (by rw [abs_neg, abs_of_pos hε]) i trivial).1
  have h₂ := (hd ε (abs_of_pos hε) i trivial).2
  simp only [Pi.add_apply, Pi.single_eq_same] at h₁ h₂
  constructor <;> linarith

/-- The open box between the first and the last intervals. -/
def gapBox {n : ℕ} {K : Fin n → ℕ} (J : ∀ i, IntSimplex (K i) 0) : Set (Fin n → ℝ) :=
  univ.pi fun i => Ioo ((J i).b 0 (ExtSimplex.vertex 0))
    ((J i).a (Fin.last _) (ExtSimplex.vertex 0))

section Points

variable {n d r : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The points of a bordism over a compact set of the box are compact. -/
theorem isCompact_preimage_bordismPoints (σ : PBordSimplex r n d k 0) {C : Set (Fin d → ℝ)}
    (hC : IsCompact C) (h : ∀ t ∈ C, (t, ExtSimplex.vertex 0) ∈ boxFamily σ.I) :
    IsCompact {x : bordismPoints σ | x.1.2 ∈ C} := by
  have h₁ := σ.proper (C ×ˢ {ExtSimplex.vertex 0}) (fun y hy => by
    obtain ⟨hy, hy'⟩ := hy
    obtain ⟨t, s⟩ := y
    obtain rfl : s = ExtSimplex.vertex 0 := hy'
    exact h t hy) (hC.prod isCompact_singleton)
  refine Subtype.isCompact_iff.2 ?_
  convert h₁.image (f := fun y : Total r d 0 => (y.1, y.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) using 1
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1.1, x.1.2, ExtSimplex.vertex 0), ⟨x.2, hx, rfl⟩, rfl⟩
  · rintro ⟨⟨u, t, s⟩, ⟨hy, ht, hs⟩, rfl⟩
    obtain rfl : s = ExtSimplex.vertex 0 := hs
    exact ⟨⟨(u, t), hy⟩, ht, rfl⟩

variable {σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k 0} {y : (Fin r → ℝ) × (Fin d → ℝ)}

/-- Over the intervals of a direction a bordism is submersed to the coordinates from it on. -/
theorem exists_mem_tangentSpace_snd_eq (hy : y ∈ bordismPoints σ.toPBordSimplex) {i : Fin d}
    (j : Fin (k i + 1)) (ha : (σ.I i).a j (ExtSimplex.vertex 0) ≤ y.2 i)
    (hb : y.2 i ≤ (σ.I i).b j (ExtSimplex.vertex 0)) (w : Fin d → ℝ) :
    ∃ v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y, ∀ i', i ≤ i' → v.2 i' = w i' := by
  obtain ⟨-, h⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hy).1
    (σ.isSubmersiveOnAt_base i j y hy ha hb)
  obtain ⟨v, hv, hvw⟩ := h.ge (trivial : (fun i' : {i' // i ≤ i'} => w i') ∈ ⊤)
  exact ⟨v, hv, fun i' hi' => congrFun hvw ⟨i', hi'⟩⟩

/-- There it crosses the hyperplane along a vector that keeps these coordinates. -/
theorem exists_mem_tangentSpace_wall_ne_zero (h : GraphInf.IsTransverse σ.I σ.graphInf)
    (hy : y ∈ bordismPoints σ.toPBordSimplex) (h0 : wallCoord r d y = 0) {i : Fin d}
    (j : Fin (k i + 1)) (ha : (σ.I i).a j (ExtSimplex.vertex 0) ≤ y.2 i)
    (hb : y.2 i ≤ (σ.I i).b j (ExtSimplex.vertex 0)) :
    ∃ v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y, wallCoord r d v ≠ 0 ∧
      ∀ i', i ≤ i' → v.2 i' = 0 := by
  obtain ⟨z, hz, hzy, hz0, hzi⟩ := h.2 i j _ ⟨⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy,
    Submodule.zero_mem _⟩, rfl⟩ ((firstCoord_apply _).symm.trans h0) ha hb
  obtain ⟨v, hv, hzv⟩ := exists_mem_tangentSpace hz hzy
  rw [hzv] at hz0 hzi
  exact ⟨v, hv, fun h => hz0 ((firstCoord_apply _).symm.trans h), hzi⟩

/-- Everywhere it crosses the hyperplane. -/
theorem exists_wallCoord_ne_zero (h : GraphInf.IsTransverse σ.I σ.graphInf)
    (hy : y ∈ bordismPoints σ.toPBordSimplex) (h0 : wallCoord r d y = 0) :
    ∃ v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y, wallCoord r d v ≠ 0 := by
  obtain ⟨-, h₁⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hy).1
    (isSubmersiveOnAt_bordismPoints h hy h0)
  obtain ⟨v, hv, hv1⟩ := h₁.ge (trivial : (1 : ℝ) ∈ ⊤)
  exact ⟨v, hv, (hv1 : wallCoord r d v = 1).trans_ne one_ne_zero⟩

end Points

/-- The hyperplane of the half-space in which a bordism with coloured boundary lies. -/
theorem wallCoord_succ {r d : ℕ} (y : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    wallCoord (r + 1) d y = y.1 0 :=
  (firstCoord_apply y.1).trans (dif_pos r.succ_pos)

section Move

variable {r : ℕ} {k : Fin 4 → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {σ σ' : StrSimplex (EuclideanSpace ℝ (Fin 4)) E (r + 1) 4 4 k 0}

/-- **Bordisms with the same 4-manifold differ by a movement.** -/
theorem exists_isMove (hk : ∀ i, k i = 1)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) (htr' : GraphInf.IsTransverse σ'.I σ'.graphInf)
    {J : ∀ i, IntSimplex (k i) 0}
    (hJ : ∀ i t, (σ.I i).a t (ExtSimplex.vertex 0) ≤ (J i).a t (ExtSimplex.vertex 0) ∧
      (J i).b t (ExtSimplex.vertex 0) ≤ (σ.I i).b t (ExtSimplex.vertex 0))
    (hJ' : ∀ i, (J i).a 0 (ExtSimplex.vertex 0) = (σ.I i).a 0 (ExtSimplex.vertex 0) ∧
      (J i).b (Fin.last _) (ExtSimplex.vertex 0) = (σ.I i).b (Fin.last _) (ExtSimplex.vertex 0))
    {W : Bordism.CornerPiece} [CompactSpace W.carrier] (hW : Module.finrank ℝ W.vectorSpace = 4)
    {j j' : W.carrier → (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)}
    (hj : ContMDiff W.modelWithCorners 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) ∞ j)
    (hji : Injective j) (hjd : ∀ x, Injective
      (mfderiv W.modelWithCorners 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) j x))
    (hj' : ContMDiff W.modelWithCorners 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) ∞ j')
    (hji' : Injective j') (hjd' : ∀ x, Injective
      (mfderiv W.modelWithCorners 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) j' x))
    {a b δ : ℝ} (hδ : 0 < δ) (hab : a + δ < b - δ)
    (ha : (σ.I 3).a 0 (ExtSimplex.vertex 0) ≤ a) (ha' : a + δ ≤ (σ.I 3).b 0 (ExtSimplex.vertex 0))
    (hb : (σ.I 3).a (Fin.last _) (ExtSimplex.vertex 0) ≤ b - δ)
    (hb' : b ≤ (σ.I 3).b (Fin.last _) (ExtSimplex.vertex 0))
    (hjr : range j = {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord (r + 1) 4 y ∧
      heightCoord (r + 1) 3 y ∈ Icc a b})
    (hjr' : range j' = {y | y ∈ bordismPoints σ'.toPBordSimplex ∧ 0 ≤ wallCoord (r + 1) 4 y ∧
      heightCoord (r + 1) 3 y ∈ Icc a b})
    (hnear : ∀ y, heightCoord (r + 1) 3 y ∈ Iic (a + δ) ∪ Ici (b - δ) → 0 ≤ wallCoord (r + 1) 4 y →
      (y ∈ bordismPoints σ'.toPBordSimplex ↔ y ∈ bordismPoints σ.toPBordSimplex))
    (hend : ∀ w, heightCoord (r + 1) 3 (j w) = a ∨ heightCoord (r + 1) 3 (j w) = b → j' w = j w)
    (hO : ∀ w, (j w).2 ∈ gapBox J) (hO' : ∀ w, (j' w).2 ∈ gapBox J)
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) (bordismPoints σ.toPBordSimplex)]
    [IsManifold (𝓡 4) ∞ (bordismPoints σ.toPBordSimplex)]
    (hι : ContMDiff (𝓡 4) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) ∞
      (Subtype.val : bordismPoints σ.toPBordSimplex → (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)))
    (hιd : ∀ x : bordismPoints σ.toPBordSimplex, Injective (differential Subtype.val x))
    (htan : ∀ (x : bordismPoints σ.toPBordSimplex) v,
      v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) x ↔ ∃ w, differential Subtype.val x w = v) :
    ∃ (e : W.carrier ≃ₘ^∞⟮W.modelWithCorners, W.modelWithCorners⟯ W.carrier)
      (f : bordismPoints σ.toPBordSimplex → (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) (δ' : ℝ), 0 < δ' ∧
      W.orientation.Preserves W.orientation e ∧ IsMove J (gapBox J) Subtype.val f ∧
      (∀ w (x : bordismPoints σ.toPBordSimplex), j w = x → f x = j' (e w)) ∧
      (∀ x : bordismPoints σ.toPBordSimplex, 0 ≤ wallCoord (r + 1) 4 x →
        f x ∈ bordismPoints σ'.toPBordSimplex ∧ 0 ≤ wallCoord (r + 1) 4 (f x)) ∧
      ∀ x : bordismPoints σ.toPBordSimplex, 0 ≤ wallCoord (r + 1) 4 x →
        heightCoord (r + 1) 3 (x : (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) < a + δ' ∨
          b - δ' < heightCoord (r + 1) 3 (x : (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) → f x = x := by
  let V := (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)
  let L : V →L[ℝ] ℝ := wallCoord (r + 1) 4
  let H : V →L[ℝ] ℝ := heightCoord (r + 1) 3
  have hN := σ.isSubmanifold_base
  have hN' := σ'.isSubmanifold_base
  have hLN (y) (hy : y ∈ bordismPoints σ.toPBordSimplex) (h0 : L y = 0) :=
    exists_wallCoord_ne_zero htr hy h0
  have hLN' (y) (hy : y ∈ bordismPoints σ'.toPBordSimplex) (h0 : L y = 0) :=
    exists_wallCoord_ne_zero htr' hy h0
  have hint (y) (h : H y ∈ Icc a (a + δ) ∪ Icc (b - δ) b) : ∃ t : Fin (k 3 + 1),
      (σ.I 3).a t (ExtSimplex.vertex 0) ≤ H y ∧ H y ≤ (σ.I 3).b t (ExtSimplex.vertex 0) :=
    h.elim (fun h => ⟨0, ha.trans h.1, h.2.trans ha'⟩)
      fun h => ⟨Fin.last _, hb.trans h.1, h.2.trans hb'⟩
  obtain ⟨e, δ₁, hδ₁, he, hje⟩ := exists_diffeomorph_eq_near_ends (L := L) (H := H) hN hδ hab
    (fun y hy h => by
      obtain ⟨t, h₁, h₂⟩ := hint y h
      exact exists_heightCoord_eq_one hy t h₁ h₂)
    (fun y hy h0 h => by
      obtain ⟨t, h₁, h₂⟩ := hint y h
      obtain ⟨v, hv, hv₁, hv₂⟩ := exists_wallCoord_eq_one htr hy h0 t h₁ h₂
      exact ⟨v, hv, hv₂, hv₁⟩) hW hj hji hjd hj' hji' hjd' (fun y _ => by rw [hjr]; exact Iff.rfl)
    (fun y hy => by
      rw [hjr, hjr']
      exact and_congr_left fun h => hnear y hy h.1) hend
  -- the diffeomorphism extends to a map of the bordism
  obtain ⟨ε, hε, hεC⟩ := exists_box_of_isCompact (C := (fun y : V => y.2) '' (range j ∪ range j'))
    (β := fun i => (J i).b 0 (ExtSimplex.vertex 0))
    (α := fun i => (J i).a (Fin.last _) (ExtSimplex.vertex 0))
    (((isCompact_range hj.continuous).union (isCompact_range hj'.continuous)).image continuous_snd)
    (by
      rintro _ ⟨_, ⟨w, rfl⟩ | ⟨w, rfl⟩, rfl⟩
      exacts [hO w, hO' w])
  let O : Set (Fin 4 → ℝ) := univ.pi fun i => Ioo ((J i).b 0 (ExtSimplex.vertex 0) + ε)
    ((J i).a (Fin.last _) (ExtSimplex.vertex 0) - ε)
  obtain ⟨f, hf, hfj, hfend, hfneg, hfO, hfO', hfd, hf0⟩ := exists_extension_of_diffeomorph (L := L)
    (H := H) (δ := min δ₁ δ) hN hN' hLN hLN' (lt_min hδ₁ hδ) hW hj hji hjd hjr hj' hji' hjd' hjr' e
    (fun w hw => hje w (hw.imp (fun h => h.trans_le (by gcongr; exact min_le_left _ _))
      fun h => lt_of_le_of_lt (by gcongr; exact min_le_left _ _) h))
    (fun w hw => by
      obtain ⟨h₁, h₂, h₃⟩ := hjr'.le ⟨e w, rfl⟩
      have h₄ := (hnear _ (hw.imp (fun h => h.le.trans (by gcongr; exact min_le_right _ _))
        fun h => le_trans (by gcongr; exact min_le_right _ _) h.le) h₂).1 h₁
      obtain ⟨w', hw'⟩ := hjr.ge ⟨h₄, h₂, h₃⟩
      have h₅ := hje w' (by
        rw [hw']
        exact hw.imp (fun h => h.trans_le (by gcongr; exact min_le_left _ _))
          fun h => lt_of_le_of_lt (by gcongr; exact min_le_left _ _) h)
      rw [← hw', e.injective (hji' (h₅.trans hw'))])
    (O := (fun y : V => y.2) ⁻¹' O)
    ((isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).preimage continuous_snd)
    ((convex_pi fun i _ => convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ _ _))
    (fun y hy => hεC ⟨y, Or.inl hy, rfl⟩) (fun y hy => hεC ⟨y, Or.inr hy, rfl⟩) hι hιd
  have hLx (x : bordismPoints σ.toPBordSimplex) : L x = x.1.1 0 := wallCoord_succ x.1
  have hLf (x : bordismPoints σ.toPBordSimplex) : L (f x) = (f x).1 0 := wallCoord_succ (f x)
  have hOJ : closure O ⊆ gapBox J := by
    rw [closure_pi_set]
    refine pi_mono fun i _ => (closure_mono Ioo_subset_Icc_self).trans ?_
    rw [isClosed_Icc.closure_eq]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  have hvertex (t : Fin 4 → ℝ) : (t, ExtSimplex.vertex 0) ∈ boxFamily J ↔
      (t, ExtSimplex.vertex 0) ∈ boxFamily σ.I := by
    simp only [boxFamily, mem_ofPred_eq, hJ']
  have hsigma (i : Fin 4) (l) {s : ℝ} (h₁ : (J i).a l (ExtSimplex.vertex 0) ≤ s)
      (h₂ : s ≤ (J i).b l (ExtSimplex.vertex 0)) : (σ.I i).a l (ExtSimplex.vertex 0) ≤ s ∧
        s ≤ (σ.I i).b l (ExtSimplex.vertex 0) := ⟨(hJ i l).1.trans h₁, h₂.trans (hJ i l).2⟩
  have hfI (x : bordismPoints σ.toPBordSimplex) (hx : 0 ≤ L x) (h : H x ∈ Icc a b) :
      ∃ w, j w = x ∧ f x = j' (e w) ∧ f x ∈ bordismPoints σ'.toPBordSimplex ∧ 0 ≤ L (f x) ∧
        H (f x) ∈ Icc a b := by
    obtain ⟨w, hw⟩ := hjr.ge ⟨x.2, hx, h⟩
    have h₁ := hfj w x hw
    exact ⟨w, hw, h₁, h₁ ▸ hjr'.le ⟨e w, rfl⟩⟩
  have hfN (x : bordismPoints σ.toPBordSimplex) (hx : 0 ≤ L x) :
      f x ∈ bordismPoints σ'.toPBordSimplex ∧ 0 ≤ L (f x) := by
    by_cases h : H x ∈ Icc a b
    · obtain ⟨-, -, -, h₁, h₂, -⟩ := hfI x hx h
      exact ⟨h₁, h₂⟩
    · rw [hfend x hx h]
      refine ⟨(hnear x ?_ hx).2 x.2, hx⟩
      by_contra h'
      simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at h'
      exact h ⟨by linarith [h'.1], by linarith [h'.2]⟩
  refine ⟨e, f, min δ₁ δ, lt_min hδ₁ hδ, he, ?_, hfj, hfN, fun x hx h => ?_⟩
  · refine ⟨isOpen_set_pi finite_univ fun i _ => isOpen_Ioo, convex_pi fun i _ => convex_Ioo _ _,
      fun t ht i => ?_, fun t ht i l h₁ h₂ => ?_, hι, Subtype.val_injective, hιd,
      fun x => (hvertex _).2 (σ.subset_box _ x.2),
      fun C hC h => isCompact_preimage_bordismPoints _ hC fun t ht => (hvertex t).1 (h t ht),
      σ.isBounded.subset ?_, fun x i l h₁ h₂ w => ?_, fun x i l h0 h₁ h₂ => ?_, hf, fun x hx => ?_,
      fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => hfd x ((hLx x).ge.trans' hx),
      fun x => ?_, fun x hx => ?_⟩
    · have h : t i ∈ Icc ((J i).b 0 (ExtSimplex.vertex 0))
          ((J i).a (Fin.last _) (ExtSimplex.vertex 0)) :=
        closure_minimal (pi_mono fun i _ => Ioo_subset_Icc_self)
          (isClosed_set_pi fun i _ => isClosed_Icc) ht i trivial
      exact ⟨((J i).lt _ _).trans_le h.1, h.2.trans_lt ((J i).lt _ _)⟩
    · obtain rfl | rfl : l = 0 ∨ l = Fin.last _ := by
        have := hk i
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
        omega
      · exact h₂.not_gt (ht i trivial).1
      · exact h₁.not_gt (ht i trivial).2
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, x.2, rfl⟩
    · obtain ⟨v, hv, hvw⟩ := exists_mem_tangentSpace_snd_eq x.2 l (hsigma i l h₁ h₂).1
        (hsigma i l h₁ h₂).2 w
      obtain ⟨u, rfl⟩ := (htan x v).1 hv
      exact ⟨u, hvw⟩
    · obtain ⟨v, hv, hv0, hvi⟩ := exists_mem_tangentSpace_wall_ne_zero htr x.2 ((hLx x).trans h0) l
        (hsigma i l h₁ h₂).1 (hsigma i l h₁ h₂).2
      obtain ⟨u, rfl⟩ := (htan x v).1 hv
      exact ⟨u, fun h => hv0 ((wallCoord_succ _).trans h), hvi⟩
    · filter_upwards [(isClosed_closure.isOpen_compl.preimage
        (continuous_snd.comp continuous_subtype_val)).mem_nhds fun h => hx (hOJ h)] with y hy
      exact hfO y fun h => hy (subset_closure h)
    · by_cases h : (x : V).2 ∈ O
      · exact hOJ (subset_closure (hfO' x h))
      · exact (congrArg (fun y : V => y.2 ∈ gapBox J) (hfO x h)).mpr hx
    · replace hx := hx.trans_eq (hLx x).symm
      replace hy := hy.trans_eq (hLx y).symm
      by_cases hxb : H x ∈ Icc a b <;> by_cases hyb : H y ∈ Icc a b
      · obtain ⟨w, hw, hfx, -⟩ := hfI x hx hxb
        obtain ⟨w', hw', hfy, -⟩ := hfI y hy hyb
        exact Subtype.ext (hw.symm.trans ((congrArg j (e.injective (hji'
          (hfx.symm.trans (hxy.trans hfy))))).trans hw'))
      · obtain ⟨-, -, -, -, -, h⟩ := hfI x hx hxb
        exact absurd (hfend y hy hyb ▸ hxy ▸ h) hyb
      · obtain ⟨-, -, -, -, -, h⟩ := hfI y hy hyb
        exact absurd (hfend x hx hxb ▸ hxy ▸ h) hxb
      · exact Subtype.ext ((hfend x hx hxb).symm.trans (hxy.trans (hfend y hy hyb)))
    · rw [← hLx, ← hLf]
      obtain h | h | h := lt_trichotomy (L x) 0
      · rw [sign_neg h, sign_neg (hfneg x h)]
      · rw [h, (hf0 x h).1]
      · rw [sign_pos h, sign_pos ((hfN x h.le).2.lt_of_ne' fun h0 => ?_)]
        -- a point of the hyperplane would be critical for the first coordinate
        have hev : ∀ᶠ y : bordismPoints σ.toPBordSimplex in 𝓝 x, 0 < L y :=
          (L.continuous.comp continuous_subtype_val).continuousAt.eventually_mem (Ioi_mem_nhds h)
        refine mfderiv_comp_ne_zero finrank_euclideanSpace_fin hN' (hf.mdifferentiableAt (by simp))
          (hev.mono fun y hy => (hfN y hy.le).1) (hfd x h.le) (hLN' _ (hfN x h.le).1 h0) ?_
        exact IsLocalMin.mfderiv_eq_zero' (hev.mono fun y hy => h0.trans_le (hfN y hy.le).2)
    · obtain ⟨-, v, hv, hv'⟩ := hf0 x ((hLx x).trans hx)
      exact ⟨v, hv.trans_eq (wallCoord_succ _), hv'.trans_eq (wallCoord_succ _)⟩
  · by_cases hxb : H x ∈ Icc a b
    · obtain ⟨w, hw⟩ := hjr.ge ⟨x.2, hx, hxb⟩
      rw [hfj w x hw, hje w, hw]
      rw [hw]
      exact h.imp (fun h => h.trans_le (by gcongr; exact min_le_left _ _))
        fun h => lt_of_le_of_lt (by gcongr; exact min_le_left _ _) h
    · exact hfend x hx hxb

end Move

end FurtherNotions
