import Canon.Lemmas.Bordism.Higher.NonemptyFibre
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.BordismMove
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.BordismStructure
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.HalfRetract
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.MoveSimplex
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.PositiveFrame
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.StructureHomotopy

/-!
# Bordisms with the same 4-manifold are joined by a family

Two bordisms with coloured boundary and one orientation have parts in the half-space that are the
same compact 4-manifold with corners, and they agree near their ends.  The movement of the first to
the second, with a path of structures on it, is a family of bordisms.

## Main result

* `FurtherNotions.exists_family_of_same_manifold`: the family, which is constant over smaller intervals.
-/

open Bundle Module Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Graph

variable {n d r : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The structure of a bordism is a map: a tangent vector has one image. -/
theorem eq_of_mem_graphInf (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k 0)
    {y : TotalInf d 0} {w : (ℕ → ℝ) × (Fin d → ℝ)}
    {t t' : TotalSpace (EuclideanSpace ℝ (Fin n)) E} (h : ((y, w), t) ∈ σ.graphInf)
    (h' : ((y, w), t') ∈ σ.graphInf) : t = t' := by
  obtain ⟨_, _, _, hT⟩ := σ.exists_linearEquiv_graphInf ⟨_, h, rfl⟩
  obtain ⟨_, rfl⟩ := (hT _ _).1 h
  obtain ⟨_, rfl⟩ := (hT _ _).1 h'
  rfl

/-- A point of the graph of a bordism lies over a point of it. -/
theorem exists_mem_bordismPoints (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k 0)
    {z : GraphInf (EuclideanSpace ℝ (Fin n)) E d 0} (hz : z ∈ σ.graphInf) :
    ∃ y ∈ bordismPoints σ.toPBordSimplex,
      Total.toInf (y.1, y.2, ExtSimplex.vertex 0) = z.1.1 := by
  obtain ⟨⟨⟨y₁, y₂, s⟩, hy⟩, hyz⟩ := σ.exists_toInf_eq_of_mem_graphInf hz
  obtain rfl : s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero s
  exact ⟨(y₁, y₂), hy, hyz⟩

/-- The points of a bordism are those of its graph. -/
theorem mem_bordismPoints_iff (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k 0)
    {y : (Fin r → ℝ) × (Fin d → ℝ)} : y ∈ bordismPoints σ.toPBordSimplex ↔
      ∃ z ∈ σ.graphInf, z.1.1 = Total.toInf (y.1, y.2, ExtSimplex.vertex 0) := by
  refine ⟨fun h => σ.exists_mem_graphInf_of_mem h, fun ⟨z, hz, hzy⟩ => ?_⟩
  obtain ⟨x, hx, hxz⟩ := exists_mem_bordismPoints σ hz
  have h := Total.toInf_injective (hxz.trans hzy)
  obtain rfl : x = y := Prod.ext (congrArg (fun w => w.1) h) (congrArg (fun w => w.2.1) h)
  exact hx

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- A point of the graph of a structure on a part of a manifold depends on the structure at this
point only. -/
theorem mem_partGraph_congr {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S : Set M} {ι : M → (Fin r → ℝ) × (Fin n → ℝ)}
    {g g' : M → X} {A : ∀ x, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g x)}
    {A' : ∀ x, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g' x)}
    {z : GraphInf (EuclideanSpace ℝ (Fin n)) E n 0}
    (h : ∀ x ∈ S, (ι x).2 = z.1.1.2.1 → ∀ v,
      (⟨g x, A x v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨g' x, A' x v⟩) :
    z ∈ partGraph S ι g A ↔ z ∈ partGraph S ι g' A' := by
  constructor
  · rintro ⟨x, hx, v, rfl⟩
    exact ⟨x, hx, v, Prod.ext rfl (h x hx rfl v)⟩
  · rintro ⟨x, hx, v, rfl⟩
    exact ⟨x, hx, v, Prod.ext rfl (h x hx rfl v).symm⟩

end Graph

variable {r : ℕ} {k : Fin 4 → ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 4) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle 4 E).TotalSpace}
  {σ σ' : StrSimplex (EuclideanSpace ℝ (Fin 4)) E (r + 1) 4 4 k 0} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}

/-- **Bordisms with the same 4-manifold are joined by a family** that is constant over smaller
intervals. -/
theorem exists_family_of_same_manifold
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ) (hk : ∀ i, k i = 1)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) (htr' : GraphInf.IsTransverse σ'.I σ'.graphInf)
    {J : ∀ i, IntSimplex (k i) 0}
    (hJ : ∀ i t, (σ.I i).a t (ExtSimplex.vertex 0) ≤ (J i).a t (ExtSimplex.vertex 0) ∧
      (J i).b t (ExtSimplex.vertex 0) ≤ (σ.I i).b t (ExtSimplex.vertex 0))
    (hJ' : ∀ i, (J i).a 0 (ExtSimplex.vertex 0) = (σ.I i).a 0 (ExtSimplex.vertex 0) ∧
      (J i).b (Fin.last _) (ExtSimplex.vertex 0) = (σ.I i).b (Fin.last _) (ExtSimplex.vertex 0))
    {W : Manifold.OrientedManifold.{0} I} [CompactSpace W.carrier]
    {j j' : W.carrier → (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)}
    (hj : ContMDiff I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) j x))
    (hj' : ContMDiff I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) ∞ j') (hji' : Injective j')
    (hjd' : ∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)) j' x))
    {a b δ : ℝ} (hδ : 0 < δ) (hab : a + δ < b - δ)
    (ha : (σ.I 3).a 0 (ExtSimplex.vertex 0) ≤ a) (ha' : a + δ ≤ (σ.I 3).b 0 (ExtSimplex.vertex 0))
    (hb : (σ.I 3).a (Fin.last _) (ExtSimplex.vertex 0) ≤ b - δ)
    (hb' : b ≤ (σ.I 3).b (Fin.last _) (ExtSimplex.vertex 0))
    (haJ : (J 3).b 0 (ExtSimplex.vertex 0) < a)
    (hbJ : b < (J 3).a (Fin.last _) (ExtSimplex.vertex 0))
    (hjr : range j = {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord (r + 1) 4 y ∧
      heightCoord (r + 1) 3 y ∈ Icc a b})
    (hjr' : range j' = {y | y ∈ bordismPoints σ'.toPBordSimplex ∧ 0 ≤ wallCoord (r + 1) 4 y ∧
      heightCoord (r + 1) 3 y ∈ Icc a b})
    (hnear : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0, 0 ≤ z.1.1.1 0 →
      z.1.1.2.1 3 ∈ Iic (a + δ) ∪ Ici (b - δ) → (z ∈ σ'.graphInf ↔ z ∈ σ.graphInf))
    (hend : ∀ w, heightCoord (r + 1) 3 (j w) = a ∨ heightCoord (r + 1) 3 (j w) = b → j' w = j w)
    (hO : ∀ y ∈ bordismPoints σ.toPBordSimplex, 0 ≤ wallCoord (r + 1) 4 y → ∀ i ≠ 3, y.2 i ∈
      Ioo ((J i).b 0 (ExtSimplex.vertex 0)) ((J i).a (Fin.last _) (ExtSimplex.vertex 0)))
    (hO' : ∀ y ∈ bordismPoints σ'.toPBordSimplex, 0 ≤ wallCoord (r + 1) 4 y → ∀ i ≠ 3, y.2 i ∈
      Ioo ((J i).b 0 (ExtSimplex.vertex 0)) ((J i).a (Fin.last _) (ExtSimplex.vertex 0)))
    (hpos : ∀ w, HasPositiveFrameAt φ σ.graphInf W.orientation j w)
    (hpos' : ∀ w, HasPositiveFrameAt φ σ'.graphInf W.orientation j' w) :
    ∃ ε : StableBdryTuple (EuclideanSpace ℝ (Fin 4)) E 4 4 1 k 1,
      ε.1.1 = (fun i => (J i).spatial fun _ => 0) ∧
      (ε.spatial fun _ : Fin 1 => 0).1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0 ∧
      (ε.spatial fun _ : Fin 1 => 1).1.2 0 = σ'.graphInf ∩ GraphInf.halfSpace _ E 4 0 ∧
      ∀ z, z.1.1.2.1 ∉ gapBox J →
        (z ∈ ε.1.2 0 ↔ GraphInf.map (fun _ => 0) z ∈ σ.graphInf ∩ GraphInf.halfSpace _ E 4 0) := by
  let V := (Fin (r + 1) → ℝ) × (Fin 4 → ℝ)
  let L : V →L[ℝ] ℝ := wallCoord (r + 1) 4
  have hLN (y) (hy : y ∈ bordismPoints σ.toPBordSimplex) (h0 : L y = 0) :=
    exists_wallCoord_ne_zero htr hy h0
  have hL0 (y : V) : L y = extendZero (r + 1) y.1 0 := firstCoord_apply y.1
  have hnearN (y : V) (h : heightCoord (r + 1) 3 y ∈ Iic (a + δ) ∪ Ici (b - δ)) (h0 : 0 ≤ L y) :
      y ∈ bordismPoints σ'.toPBordSimplex ↔ y ∈ bordismPoints σ.toPBordSimplex := by
    rw [mem_bordismPoints_iff, mem_bordismPoints_iff]
    refine exists_congr fun z => and_congr_left fun hz => hnear z ?_ ?_
    · rw [hz]
      exact h0.trans_eq (hL0 y)
    · rw [hz]
      exact h
  have hnear' (y : V) (h : heightCoord (r + 1) 3 y ∉ Icc a b) :
      heightCoord (r + 1) 3 y ∈ Iic (a + δ) ∪ Ici (b - δ) := by
    by_contra h'
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at h'
    exact h ⟨le_trans (by linarith) h'.1.le, h'.2.le.trans (by linarith)⟩
  have hgap (y : V) (h : ∀ i ≠ 3, y.2 i ∈ Ioo ((J i).b 0 (ExtSimplex.vertex 0))
      ((J i).a (Fin.last _) (ExtSimplex.vertex 0))) (hy : heightCoord (r + 1) 3 y ∈ Icc a b) :
      y.2 ∈ gapBox J := fun i _ => by
    obtain rfl | hi := eq_or_ne i 3
    · exact ⟨haJ.trans_le hy.1, hy.2.trans_lt hbJ⟩
    · exact h i hi
  obtain ⟨_, _, g₀, A₀, hι, hιd, htan, hA₀, hA₀i, hG⟩ := exists_linearMaps_of_strSimplex σ
  obtain ⟨e, f, δ', hδ', he, hf, hfj, hfN, hfend⟩ := exists_isMove (W := ⟨_, _, I, W⟩) hk htr htr'
    hJ hJ' finrank_euclideanSpace_fin hj hji hjd hj' hji' hjd' hδ hab ha ha' hb hb' hjr hjr' hnearN
    hend (fun w => hgap _ (hO _ (hjr.le ⟨w, rfl⟩).1 (hjr.le ⟨w, rfl⟩).2.1) (hjr.le ⟨w, rfl⟩).2.2)
    (fun w => hgap _ (hO' _ (hjr'.le ⟨w, rfl⟩).1 (hjr'.le ⟨w, rfl⟩).2.1) (hjr'.le ⟨w, rfl⟩).2.2)
    hι hιd htan
  let C : Set (bordismPoints σ.toPBordSimplex) := {x | 0 ≤ L x}
  have hCC : {x : bordismPoints σ.toPBordSimplex | 0 ≤ (x : V).1 0} = C :=
    Set.ext fun x => by rw [mem_ofPred_eq, ← wallCoord_succ (x : V)]; rfl
  have hft := hf.contMDiff_right
  have hfT (x) (hx : x ∈ C) (v) : differential f x v ∈
      tangentSpace (bordismPoints σ'.toPBordSimplex) (f x) :=
    mfderiv_mem_tangentSpace_of_half σ.isSubmanifold_base hLN hι hιd hft σ'.isSubmanifold_base
      (fun x hx => (hfN x hx).1) hx v
  -- near the ends the bordism does not move
  have hc : Continuous fun y : bordismPoints σ.toPBordSimplex => heightCoord (r + 1) 3 (y : V) :=
    (heightCoord (r + 1) 3).continuous.comp continuous_subtype_val
  have hdf (x : bordismPoints σ.toPBordSimplex) (hx : x ∈ C)
      (h : heightCoord (r + 1) 3 (x : V) ∉ Icc a b) :
      f x = x ∧ differential f x = differential Subtype.val x := by
    have h' : heightCoord (r + 1) 3 (x : V) < a + δ' ∨ b - δ' < heightCoord (r + 1) 3 (x : V) := by
      by_contra h'
      simp only [not_or, not_lt] at h'
      exact h ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hev : ∀ᶠ y : bordismPoints σ.toPBordSimplex in 𝓝 x,
        heightCoord (r + 1) 3 (y : V) < a + δ' ∨ b - δ' < heightCoord (r + 1) 3 (y : V) :=
      ((isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)).mem_nhds h'
    exact ⟨hfend x hx h', mfderiv_eq_of_half σ.isSubmanifold_base hLN hι hιd hft hι hx
      (hev.mono fun y hy hy0 => hfend y hy0 hy)⟩
  have hσ (x : bordismPoints σ.toPBordSimplex) (hx : x ∈ C)
      (h : heightCoord (r + 1) 3 (x : V) ∉ Icc a b) (v : EuclideanSpace ℝ (Fin 4))
      (t : TotalSpace (EuclideanSpace ℝ (Fin 4)) E) :
      ((Total.toInf ((f x).1, (f x).2, ExtSimplex.vertex 0),
        extendZeroProd (r + 1) 4 (differential f x v)), t) ∈ σ'.graphInf ↔
      ((Total.toInf (x.1.1, x.1.2, ExtSimplex.vertex 0),
        extendZeroProd (r + 1) 4 (differential Subtype.val x v)), t) ∈ σ.graphInf := by
    obtain ⟨h₁, h₂⟩ := hdf x hx h
    let s : ExtSimplex 0 := ExtSimplex.vertex 0
    have h₃ : (Total.toInf ((f x).1, (f x).2, s), extendZeroProd (r + 1) 4 (differential f x v)) =
        (Total.toInf (x.1.1, x.1.2, s), extendZeroProd (r + 1) 4 (differential Subtype.val x v)) :=
      Prod.ext (congrArg (fun y : V => Total.toInf (y.1, y.2, s)) h₁)
        (congrArg (fun D : EuclideanSpace ℝ (Fin 4) →L[ℝ] V => extendZeroProd (r + 1) 4 (D v)) h₂)
    rw [h₃]
    exact hnear _ (le_trans hx (hL0 x).le) (hnear' x h)
  obtain ⟨o, ho⟩ := σ.exists_orientation_of_forall_mem hφ hι hιd fun x => x.2
  have hpt (x : bordismPoints σ.toPBordSimplex) (hx : x ∈ C) :
      HasPositiveFrameAt φ σ'.graphInf o f x := by
    by_cases h : heightCoord (r + 1) 3 (x : V) ∈ Icc a b
    · obtain ⟨w, hw⟩ := hjr.ge ⟨x.2, hx, h⟩
      let i : W.carrier → bordismPoints σ.toPBordSimplex := fun w => ⟨j w, (hjr.le ⟨w, rfl⟩).1⟩
      have hi : ContMDiff I (𝓡 4) ∞ i := (contMDiff_isInvertible_mfderiv_of_val
        finrank_euclideanSpace_fin hι hιd (i := i) hj hjd).1
      have h₁ : HasPositiveFrameAt φ σ'.graphInf o f (i w) :=
        HasPositiveFrameAt.of_comp hφ σ σ' (e := e) (hι.mdifferentiableAt (by simp))
          (hft.mdifferentiableAt (by simp)) (hj'.mdifferentiableAt (by simp))
          (hi.mdifferentiableAt (by simp)) (e.contMDiff.mdifferentiableAt (by simp)) (he w) rfl
          (funext fun w => hfj w _ rfl) (ho _) (hpos w) (hpos' (e w))
      exact (Subtype.ext hw : i w = x) ▸ h₁
    · obtain ⟨b, q, hb, hq⟩ := ho x
      exact ⟨b, q, hb, fun i => (hσ x hx h _ _).2 (hq i)⟩
  obtain ⟨g₁, A₁, hA₁, hG₁⟩ : ∃ (g₁ : bordismPoints σ.toPBordSimplex → X)
      (A₁ : ∀ x, EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E (g₁ x)),
      ContinuousOn (fun v : TangentBundle (𝓡 4) (bordismPoints σ.toPBordSimplex) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (g₁ v.1) (A₁ v.1 v.2)) (TotalSpace.proj ⁻¹' C) ∧
      ∀ x ∈ C, ∀ v, ((Total.toInf ((f x).1, (f x).2, ExtSimplex.vertex 0),
        extendZeroProd (r + 1) 4 (differential f x v)), ⟨g₁ x, A₁ x v⟩) ∈ σ'.graphInf := by
    obtain h | ⟨⟨x⟩⟩ := isEmpty_or_nonempty (bordismPoints σ.toPBordSimplex)
    · exact ⟨isEmptyElim, isEmptyElim, fun v => isEmptyElim v.1, isEmptyElim⟩
    · have : Nonempty X := ⟨g₀ x⟩
      exact exists_linearMaps_comp σ' hft (fun x hx => (hfN x hx).1) hfT
  have hG₀ (x : bordismPoints σ.toPBordSimplex) (v : EuclideanSpace ℝ (Fin 4)) :
      ((Total.toInf (x.1.1, x.1.2, ExtSimplex.vertex 0),
        extendZeroProd (r + 1) 4 (differential Subtype.val x v)), ⟨g₀ x, A₀ x v⟩) ∈ σ.graphInf :=
    hG.ge ⟨x, trivial, v, rfl⟩
  have h₀ : IsPositiveOn φ o C g₀ A₀ := by
    refine ⟨hA₀.continuousOn, fun x hx => ?_⟩
    obtain ⟨b, q, hb, hq⟩ := ho x
    exact ⟨b, q, hb, fun i => eq_of_mem_graphInf σ (hG₀ x (b i)) (hq i)⟩
  have h₁ : IsPositiveOn φ o C g₁ A₁ := by
    refine ⟨hA₁, fun x hx => ?_⟩
    obtain ⟨b, q, hb, hq⟩ := hpt x hx
    exact ⟨b, q, hb, fun i => eq_of_mem_graphInf σ' (hG₁ x hx (b i)) (hq i)⟩
  obtain ⟨U, R, hU, hCU, hR, hRC, hRid⟩ := exists_retraction_half σ.isSubmanifold_base hLN
  let S : Set (bordismPoints σ.toPBordSimplex) := {x | (x : V).2 ∉ gapBox J}
  obtain ⟨g, A, hA, hAi, hg0, hg1, hgS⟩ := exists_linearMaps_homotopy hφ (o := o) (C := C) (S := S)
    (L := fun x =>
      (toEuclidean : V ≃L[ℝ] _).toLinearMap.comp (differential Subtype.val x).toLinearMap)
    (fun x => toEuclidean.injective.comp (hιd x))
    (toEuclidean.continuous.comp ((continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp
        (hι.continuous_tangentMap (by simp))))
    (isClosed_le continuous_const (L.continuous.comp continuous_subtype_val))
    ((isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).isClosed_compl.preimage
      (continuous_snd.comp continuous_subtype_val))
    hU hCU hR hRC hRid h₀ h₁ (by
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage hc).mem_nhdsSet.2 fun x hx h =>
        hx.2 (hgap _ (hO _ x.2 hx.1) h)] with x hx hxC v
      exact eq_of_mem_graphInf σ (hG₀ x v) ((hσ x hxC hx v _).1 (hG₁ x hxC v)))
  have hhalf (z) : z ∈ partGraph C Subtype.val g₀ A₀ ↔
      z ∈ σ.graphInf ∩ GraphInf.halfSpace _ E 4 0 := by
    rw [hG]
    constructor
    · rintro ⟨x, hx, v, rfl⟩
      exact ⟨⟨x, trivial, v, rfl⟩, le_trans hx (hL0 x).le⟩
    · rintro ⟨⟨x, -, v, rfl⟩, h⟩
      exact ⟨x, le_trans h (hL0 x).ge, v, rfl⟩
  obtain ⟨ε, hεI, hε₀, hε₁, hεO⟩ := hf.exists_family hA hAi
  rw [hCC] at hε₀ hε₁ hεO
  refine ⟨ε, hεI, Set.ext fun z => ?_, Set.ext fun z => ?_, fun z hz => ?_⟩
  · rw [hε₀]
    exact (mem_partGraph_congr fun x hx _ v => hg0 0 le_rfl x hx v).trans (hhalf z)
  · rw [hε₁]
    refine (mem_partGraph_congr fun x hx _ v => hg1 1 le_rfl x hx v).trans ⟨?_, fun ⟨hz, h0⟩ => ?_⟩
    · rintro ⟨x, hx, v, rfl⟩
      exact ⟨hG₁ x hx v, (hfN x hx).2.trans_eq (hL0 _)⟩
    · obtain ⟨y, hyN, hyz⟩ := exists_mem_bordismPoints σ' hz
      have hLy : 0 ≤ L y := le_trans h0 ((congrArg (fun w => w.1 0) hyz).ge.trans (hL0 y).ge)
      obtain ⟨x, hx, hfx⟩ : ∃ x ∈ C, f x = y := by
        by_cases h : heightCoord (r + 1) 3 y ∈ Icc a b
        · obtain ⟨w, hw⟩ := hjr'.ge ⟨hyN, hLy, h⟩
          have hw' := hjr.le ⟨e.symm w, rfl⟩
          exact ⟨⟨_, hw'.1⟩, hw'.2.1, (hfj _ _ rfl).trans
            ((congrArg j' (e.apply_symm_apply w)).trans hw)⟩
        · have hy := (hnearN y (hnear' y h) hLy).1 hyN
          exact ⟨⟨y, hy⟩, hLy, (hdf ⟨y, hy⟩ hLy h).1⟩
      obtain ⟨v, hv, hzv⟩ := exists_mem_tangentSpace (y := y) hz hyz.symm
      have hrange : (differential f x).toLinearMap.range =
          tangentSpace (bordismPoints σ'.toPBordSimplex) (f x) := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rintro _ ⟨u, rfl⟩
          exact hfT x hx u
        · rw [finrank_tangentSpace σ'.isSubmanifold_base (hfN x hx).1]
          exact (LinearMap.finrank_range_of_inj (f := (differential f x).toLinearMap)
            (hf.injective_mfderiv_right x (hCC.ge hx))).trans finrank_euclideanSpace_fin
      obtain ⟨u, hu⟩ := hrange.ge (hfx ▸ hv)
      have hz₁ : z.1 = (Total.toInf ((f x).1, (f x).2, ExtSimplex.vertex 0),
          extendZeroProd (r + 1) 4 (differential f x u)) :=
        Prod.ext (hfx ▸ hyz.symm) (hzv.trans (congrArg (extendZeroProd (r + 1) 4) hu).symm)
      have hz₂ : ((Total.toInf ((f x).1, (f x).2, ExtSimplex.vertex 0),
          extendZeroProd (r + 1) 4 (differential f x u)), z.2) ∈ σ'.graphInf := hz₁ ▸ hz
      exact ⟨x, hx, u, Prod.ext hz₁ (eq_of_mem_graphInf σ' hz₂ (hG₁ x hx u))⟩
  · refine (hεO z hz).trans
      ((mem_partGraph_congr fun x hx hxz v => hgS _ x ⟨hx, ?_⟩ v).trans (hhalf _))
    exact fun h => hz (hxz ▸ h)

end FurtherNotions
