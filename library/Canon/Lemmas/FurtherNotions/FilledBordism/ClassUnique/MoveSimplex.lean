import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.MapFamily
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.OpenFamily

/-!
# The family of bordisms given by a movement

## Main results

* `FurtherNotions.IsMove.exists_family`: when a map moves a part of a bordism, then the bordism and its
  image are the ends of a family of bordisms with coloured boundary.
-/

open Bundle Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {r n q : ℕ} {M : Type}

/-- A linear map that forgets the further coordinates, on the differential. -/
theorem map_mfderiv_withBlock {k : ℕ} {H E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {J : ModelWithCorners ℝ E H}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : M → (Fin r → ℝ) × (Fin k → ℝ)} {c : M → ℝ}
    {e : M → EuclideanSpace ℝ (Fin q)} (hA : ContMDiff J 𝓘(ℝ, (Fin r → ℝ) × (Fin k → ℝ)) ∞ A)
    (hc : ContMDiff J 𝓘(ℝ, ℝ) ∞ c) (he : ContMDiff J (𝓡 q) ∞ e)
    (p : (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ) →L[ℝ] W) (p' : (Fin r → ℝ) × (Fin k → ℝ) →L[ℝ] W)
    (hp : ∀ x, p (withBlock A c e x) = p' (A x)) (x : M) (v : TangentSpace J x) :
    p (mfderiv J 𝓘(ℝ, (Fin (r + (q + 1)) → ℝ) × (Fin k → ℝ)) (withBlock A c e) x v) =
      p' (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin k → ℝ)) A x v) := by
  have h₁ := p.hasMFDerivAt.comp x
    ((contMDiff_withBlock hA hc he).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h₂ := p'.hasMFDerivAt.comp x (hA.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  rw [show p ∘ withBlock A c e = p' ∘ A from funext hp] at h₁
  exact DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v

variable {K : Fin n → ℕ} {I : ∀ i, IntSimplex (K i) 0} {O : Set (Fin n → ℝ)}
  {ι f : M → (Fin (r + 1) → ℝ) × (Fin n → ℝ)} {χ : (Fin n → ℝ) → ℝ}
  {T : ((Fin (r + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin q)}

/-- The last coordinates go along segments. -/
theorem moveMap_snd (a : ℝ) (x : M) :
    (moveMap χ T ι f a x).2 = (1 - a) • (ι x).2 + a • (f x).2 := by
  simp [moveMap, withBlock, padProd, lastBlockProd]

/-- The first coordinate goes along segments. -/
theorem moveMap_zero (a : ℝ) (x : M) :
    (moveMap χ T ι f a x).1 0 = (1 - a) * (ι x).1 0 + a * (f x).1 0 :=
  withBlock_castAdd x 0

/-- The bordism on the way from `ι` to `f`, as a family over the extended simplex. -/
def moveFamily (χ : (Fin n → ℝ) → ℝ)
    (T : ((Fin (r + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin q))
    (ι f : M → (Fin (r + 1) → ℝ) × (Fin n → ℝ)) (t : Fin 1 → ℝ) :
    M → (Fin (r + 1 + (q + 1)) → ℝ) × (Fin n → ℝ) :=
  moveMap χ T ι f (Real.smoothTransition (t 0))

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

namespace IsMove

variable (h : IsMove I O ι f) (hχ : ContDiff ℝ ∞ χ) (hχO : support χ = O) (hχ0 : ∀ t, 0 ≤ χ t)

include h

theorem snd_moveMap_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {x : M} (hx : (ι x).2 ∈ O) :
    (moveMap χ T ι f a x).2 ∈ O := by
  rw [moveMap_snd]
  exact h.convex hx (h.mem_of_mem x hx) (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel 1 a)

theorem snd_moveMap_eq (a : ℝ) {x : M} (hx : (ι x).2 ∉ O) :
    (moveMap χ T ι f a x).2 = (ι x).2 := by
  rw [moveMap_snd, (h.eventuallyEq x hx).self_of_nhds, ← add_smul, sub_add_cancel, one_smul]

theorem snd_moveMap_mem_iff {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : M) :
    (moveMap χ T ι f a x).2 ∈ O ↔ (ι x).2 ∈ O :=
  ⟨fun hO => by_contra fun hx => hx (h.snd_moveMap_eq a hx ▸ hO), h.snd_moveMap_mem ha⟩

theorem mem_boxFamily_moveMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : M) :
    ((moveMap χ T ι f a x).2, ExtSimplex.vertex 0) ∈ boxFamily I := by
  by_cases hx : (ι x).2 ∈ O
  · exact h.closure_subset _ (subset_closure (h.snd_moveMap_mem ha hx))
  · rw [h.snd_moveMap_eq a hx]
    exact h.mem_box x

theorem snd_notMem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {x : M} {i : Fin n} {j : Fin (K i + 1)}
    (h₁ : (I i).a j (ExtSimplex.vertex 0) ≤ (moveMap χ T ι f a x).2 i)
    (h₂ : (moveMap χ T ι f a x).2 i ≤ (I i).b j (ExtSimplex.vertex 0)) : (ι x).2 ∉ O :=
  fun hx => h.notMem _ (h.snd_moveMap_mem ha hx) i j h₁ h₂

/-- The bordism stays on its side of the hyperplane. -/
theorem sign_moveMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : M) :
    SignType.sign ((moveMap χ T ι f a x).1 0) = SignType.sign ((ι x).1 0) := by
  have h₁ := h.sign_eq x
  have h₂ := sub_nonneg.2 ha.2
  rw [moveMap_zero]
  rcases lt_trichotomy ((ι x).1 0) 0 with h₀ | h₀ | h₀
  · rw [sign_neg h₀, sign_eq_neg_one_iff] at h₁ ⊢
    exact convex_Iio (0 : ℝ) h₀ h₁ h₂ ha.1 (sub_add_cancel 1 a)
  · rw [h₀, sign_zero, sign_eq_zero_iff] at h₁ ⊢
    rw [h₁, mul_zero, mul_zero, add_zero]
  · rw [sign_pos h₀, sign_eq_one_iff] at h₁ ⊢
    exact convex_Ioi (0 : ℝ) h₀ h₁ h₂ ha.1 (sub_add_cancel 1 a)

theorem isCompact_closure : IsCompact (closure O) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure <| (Metric.isBounded_Icc
    (fun i => (I i).a 0 (ExtSimplex.vertex 0)) fun i => (I i).b (Fin.last (K i))
      (ExtSimplex.vertex 0)).subset fun t ht =>
        ⟨fun i => (h.closure_subset t ht i).1.le, fun i => (h.closure_subset t ht i).2.le⟩

theorem isBounded_range : Bornology.IsBounded (range ι) ∧ Bornology.IsBounded (range f) := by
  have h₁ : Bornology.IsBounded (range ι) := by
    refine (h.isBounded.prod (Metric.isBounded_Icc (fun i => (I i).a 0 (ExtSimplex.vertex 0))
      fun i => (I i).b (Fin.last (K i)) (ExtSimplex.vertex 0))).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun i => (h.mem_box x i).1.le, fun i => (h.mem_box x i).2.le⟩
  refine ⟨h₁, (h₁.union ((h.isCompact _ h.isCompact_closure h.closure_subset).image
    h.contMDiff_right.continuous).isBounded).subset ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : (ι x).2 ∈ O
  · exact Or.inr ⟨x, subset_closure hx, rfl⟩
  · exact Or.inl ⟨x, (h.eventuallyEq x hx).self_of_nhds.symm⟩

include hχ

/-- The differential in the coordinates that go along segments. -/
theorem differential_moveMap_apply (a : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    (differential (moveMap χ T ι f a) x v).1 0 =
        (1 - a) * (differential ι x v).1 0 + a * (differential f x v).1 0 ∧
      (differential (moveMap χ T ι f a) x v).2 =
        (1 - a) • (differential ι x v).2 + a • (differential f x v).2 := by
  have h₁ := DFunLike.congr_fun (h.hasMFDerivAt_segment a x).mfderiv v
  constructor
  · exact (map_mfderiv_withBlock (h.contMDiff_segment a) (h.contMDiff_blockSize hχ a)
      (h.contMDiff_coordinates T)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _))
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _))
        (moveMap_zero a) x v).trans
          (congrArg (fun y : (Fin (r + 1) → ℝ) × (Fin n → ℝ) => y.1 0) h₁)
  · exact (map_mfderiv_withBlock (h.contMDiff_segment a) (h.contMDiff_blockSize hχ a)
      (h.contMDiff_coordinates T) (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)
        (moveMap_snd a) x v).trans
          (congrArg (fun y : (Fin (r + 1) → ℝ) × (Fin n → ℝ) => y.2) h₁)

/-- Off the open set nothing moves, in the last coordinates. -/
theorem differential_moveMap_snd (a : ℝ) {x : M} (hx : (ι x).2 ∉ O) (v : EuclideanSpace ℝ (Fin n)) :
    (differential (moveMap χ T ι f a) x v).2 = (differential ι x v).2 := by
  rw [(h.differential_moveMap_apply hχ a x v).2, h.differential_eq hx, ← add_smul, sub_add_cancel,
    one_smul]

theorem isBounded_moveMap :
    Bornology.IsBounded (range fun z : Icc (0 : ℝ) 1 × M => moveMap χ T ι f z.1 z.2) := by
  let V := (Fin (r + 1) → ℝ) × (Fin n → ℝ)
  have hA : ContMDiff 𝓘(ℝ, ℝ × V × V) 𝓘(ℝ, V) ∞
      fun p : ℝ × V × V => (1 - p.1) • p.2.1 + p.1 • p.2.2 := by
    refine ContDiff.contMDiff ?_
    fun_prop
  have hc : ContMDiff 𝓘(ℝ, ℝ × V × V) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × V × V => blockSize χ p.1 p.2.1 :=
    ((contDiff_blockSize hχ).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contMDiff
  have he : ContMDiff 𝓘(ℝ, ℝ × V × V) (𝓡 q) ∞ fun p : ℝ × V × V => T p.2.1 :=
    (T.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (h.isBounded_range.1.isCompact_closure.prod
    h.isBounded_range.2.isCompact_closure) |>.image
      (contMDiff_withBlock hA hc he).continuous).isBounded.subset ?_
  rintro _ ⟨⟨a, x⟩, rfl⟩
  exact ⟨(a, ι x, f x), ⟨a.2, subset_closure ⟨x, rfl⟩, subset_closure ⟨x, rfl⟩⟩, rfl⟩

theorem contMDiff_moveFamily : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 n))
    𝓘(ℝ, (Fin (r + 1 + (q + 1)) → ℝ) × (Fin n → ℝ)) ∞
      (fun z : (Fin 1 → ℝ) × M => moveFamily χ T ι f z.1 z.2) := by
  have h₁ : ContDiff ℝ ∞ fun t : Fin 1 → ℝ => Real.smoothTransition (t 0) :=
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)
  have h₂ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : (Fin 1 → ℝ) × M => Real.smoothTransition (z.1 0)) := h₁.contMDiff.comp contMDiff_fst
  have h₃ := (h.contMDiff_moveMap (T := T) hχ).comp (h₂.prodMk contMDiff_snd)
  exact h₃

omit hχ in
/-- The points over a compact set of the boxes, at all times in such a set, are compact. -/
theorem isCompact_moveFamily (hJ : Continuous fun z : (Fin 1 → ℝ) × M =>
      moveFamily χ T ι f z.1 z.2) {C : Set ((Fin n → ℝ) × ExtSimplex 1)} (hC : IsCompact C)
    (hCI : ∀ y ∈ C, (y.1, ExtSimplex.vertex 0) ∈ boxFamily I) :
    IsCompact {z | (familyPoint (moveFamily χ T ι f) z).2 ∈ C} := by
  have h₁ : IsCompact ((fun x => (ι x).2) ⁻¹' (closure O ∪ Prod.fst '' C)) := by
    refine h.isCompact _ (h.isCompact_closure.union (hC.image continuous_fst)) ?_
    rintro t (ht | ⟨y, hy, rfl⟩)
    exacts [h.closure_subset t ht, hCI y hy]
  have h₂ : Continuous fun s : ExtSimplex 1 => fun i : Fin 1 => s.1 i.succ :=
    continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  refine ((hC.image (h₂.comp continuous_snd)).prod h₁).of_isClosed_subset
    (hC.isClosed.preimage ((continuous_snd.comp hJ).prodMk
      ((contDiff_timePoint.continuous.comp continuous_fst).subtype_mk _)))
        fun z hz => ⟨⟨_, hz, ?_⟩, ?_⟩
  · exact funext fun i => rfl
  · by_cases hx : (ι z.2).2 ∈ O
    · exact Or.inl (subset_closure hx)
    · exact Or.inr ⟨_, hz, h.snd_moveMap_eq _ hx⟩

include hχO hχ0

variable [IsManifold (𝓡 n) ∞ M] {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- **The family of bordisms given by a movement.**  With structures on the moving bordism it is a
family of bordisms with coloured boundary, the boundary being the part on the hyperplane. -/
theorem exists_stableBdryTuple {g : ℝ × M → X}
    {A : ∀ q : ℝ × M, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g q)}
    (hA : Continuous fun w : ℝ × TangentBundle (𝓡 n) M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (w.1, w.2.1)) (A (w.1, w.2.1) w.2.2))
    (hinj : ∀ q, Injective (A q)) :
    ∃ ε : StableBdryTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 1,
      ε.1.1 = (fun i => (I i).spatial fun _ => 0) ∧
      ∀ z, z ∈ ε.1.2 0 ↔ ∃ (t : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)), 0 ≤ (ι x).1 0 ∧
        z = (((familyPoint (moveFamily χ T ι f) (fun _ => t, x)).toInf,
          extendZeroProd _ n (differential (moveFamily χ T ι f fun _ => t) x v)),
            ⟨g (t, x), A (t, x) v⟩) := by
  have hI (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hbox (s : ExtSimplex 1) : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) s =
      ExtSimplex.vertex 0 := Subsingleton.elim _ _
  have hJ := h.contMDiff_moveFamily (T := T) hχ
  have hmem (z) : (familyPoint (moveFamily χ T ι f) z).2 ∈
      boxFamily (fun i => (I i).spatial fun _ : Fin 2 => 0) := fun i => by
    have h₁ := h.mem_boxFamily_moveMap (χ := χ) (T := T) (hI (z.1 0)) z.2 i
    rw [← hbox (timePoint z.1)] at h₁
    exact h₁
  obtain ⟨hemb, hcl⟩ := isEmbedding_familyPoint hJ.continuous
    (fun t => h.injective_moveMap hχO hχ0 (hI (t 0))) hmem fun C hC hCc =>
      h.isCompact_moveFamily hJ.continuous hCc fun y hy i => by
        have h₁ := hC hy i
        simp only [IntSimplex.spatial_a, IntSimplex.spatial_b, hbox] at h₁
        exact h₁
  have hbdd : Bornology.IsBounded
      (range fun z : (Fin 1 → ℝ) × M => (moveFamily χ T ι f z.1 z.2).1) := by
    refine (h.isBounded_moveMap hχ (T := T)).image_fst.subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨(⟨_, hI (z.1 0)⟩, z.2), rfl⟩, rfl⟩
  have hd (t : Fin 1 → ℝ) (x : M) :=
    h.injective_differential_moveMap hχ hχO hχ0 (T := T) (hI (t 0)) x
  obtain ⟨τ, hτI, hτM, hτv⟩ := exists_pBordSimplex_of_isEmbedding _ hJ hemb hmem hcl hd hbdd
    fun t x i j h₁ h₂ w => by
      simp only [IntSimplex.spatial_a, IntSimplex.spatial_b, hbox] at h₁ h₂
      have hx := h.snd_notMem (hI (t 0)) h₁ h₂
      rw [moveFamily, h.snd_moveMap_eq _ hx] at h₁ h₂
      obtain ⟨v, hv⟩ := h.cut x i j h₁ h₂ w
      exact ⟨v, fun i' hi' =>
        (congrFun (h.differential_moveMap_snd hχ _ hx v) i').trans (hv i' hi')⟩
  have hall : {z | (familyPoint (moveFamily χ T ι f) z).2 ∈ boxFamily τ.I} = univ :=
    eq_univ_of_forall fun z => hτI ▸ hmem z
  have hA' := hA.comp (f := fun w : (Fin 1 → ℝ) × TangentBundle (𝓡 n) M => (w.1 0, w.2))
    (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨σ, rfl, hσ⟩ := exists_strSimplex_of_linearMaps_family finrank_euclideanSpace_fin hJ hd
    hemb τ (by rw [hall, image_univ, hτM]) (fun z _ => hτv z) (g := fun z => g (z.1 0, z.2))
    (A := fun z => A (z.1 0, z.2)) hA' fun z => hinj _
  have hzero (R : ℕ) [NeZero R] (v : Fin R → ℝ) : extendZero R v 0 = v 0 :=
    (dif_pos (NeZero.pos R)).trans (congrArg v (Fin.ext (by simp)))
  have hσ' (z) : z ∈ σ.graphInf ↔ ∃ (t : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)),
      z = (((familyPoint (moveFamily χ T ι f) (fun _ => t, x)).toInf,
        extendZeroProd _ n (differential (moveFamily χ T ι f fun _ => t) x v)),
          ⟨g (t, x), A (t, x) v⟩) := by
    refine (hσ z).trans ⟨?_, ?_⟩
    · rintro ⟨⟨t, x⟩, v, -, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a : ℝ, t = fun _ => a :=
        ⟨t 0, funext fun i => congrArg t (Subsingleton.elim i 0)⟩
      exact ⟨a, x, v, rfl⟩
    · rintro ⟨t, x, v, rfl⟩
      exact ⟨(fun _ => t, x), v, hall.superset (mem_univ _), rfl⟩
  have htr : GraphInf.IsTransverse (fun i => (I i).spatial fun _ : Fin 2 => 0) σ.graphInf := by
    refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 h₁ h₂ => ?_⟩
    · obtain ⟨t, x, v, rfl⟩ := (hσ' z).1 hz
      have h₀ := (h.sign_moveMap (T := T) (χ := χ) (hI t) x).symm.trans
        (sign_eq_zero_iff.2 ((hzero _ _).symm.trans hz0))
      obtain ⟨w, hw, hw'⟩ := h.exists_pos x (sign_eq_zero_iff.1 h₀)
      refine ⟨_, (hσ' _).2 ⟨t, x, w, rfl⟩, rfl, ?_⟩
      refine ((hzero _ _).trans (h.differential_moveMap_apply hχ _ x w).1).trans_ne (ne_of_gt ?_)
      exact convex_Ioi (0 : ℝ) hw hw' (sub_nonneg.2 (hI t).2) (hI t).1 (sub_add_cancel 1 _)
    · obtain ⟨t, x, v, rfl⟩ := (hσ' z).1 hz
      have h₀ := sign_eq_zero_iff.1 ((h.sign_moveMap (T := T) (χ := χ) (hI t) x).symm.trans
        (sign_eq_zero_iff.2 ((hzero _ _).symm.trans hz0)))
      simp only [IntSimplex.spatial_a, IntSimplex.spatial_b, hbox] at h₁ h₂
      have hx := h.snd_notMem (T := T) (χ := χ) (hI t) h₁ h₂
      have hs := congrFun (h.snd_moveMap_eq (T := T) (χ := χ) (Real.smoothTransition t) hx) i
      obtain ⟨w, hw, hw'⟩ := h.cut_wall x i j h₀ (h₁.trans_eq hs) (hs.symm.trans_le h₂)
      refine ⟨_, (hσ' _).2 ⟨t, x, w, rfl⟩, rfl, ?_, fun i' hi' => ?_⟩
      · refine ((hzero _ _).trans (h.differential_moveMap_apply hχ _ x w).1).trans_ne ?_
        rwa [h.differential_eq hx, ← add_mul, sub_add_cancel, one_mul]
      · exact (congrFun (h.differential_moveMap_snd hχ _ hx w) i').trans (hw' i' hi')
  refine ⟨⟨(fun i => (I i).spatial fun _ => 0, fun _ => σ.graphInf ∩ GraphInf.halfSpace _ _ n 1),
    ⟨(fun i => (I i).spatial fun _ => 0, fun _ => σ.graphInf), ⟨_, fun _ => ⟨σ, hτI, rfl⟩⟩,
      Subsingleton.pairwise⟩, rfl, fun _ => htr, fun _ => rfl⟩, rfl, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨hz, hz0⟩
    obtain ⟨t, x, v, rfl⟩ := (hσ' z).1 hz
    refine ⟨t, x, v, ?_, rfl⟩
    rw [← sign_nonneg_iff, ← h.sign_moveMap (T := T) (χ := χ) (hI t) x, sign_nonneg_iff]
    exact hz0.trans_eq (hzero _ _)
  · rintro ⟨t, x, v, h₀, rfl⟩
    refine ⟨(hσ' _).2 ⟨t, x, v, rfl⟩, ?_⟩
    rw [← sign_nonneg_iff, ← h.sign_moveMap (T := T) (χ := χ) (hI t) x, sign_nonneg_iff] at h₀
    exact h₀.trans_eq (hzero _ _).symm

end IsMove

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- The graph of a structure on the part `S` of an embedded manifold. -/
def partGraph (S : Set M) (ι : M → (Fin r → ℝ) × (Fin n → ℝ)) (g : M → X)
    (A : ∀ x, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g x)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) :=
  {z | ∃ x ∈ S, ∃ v, z = ((Total.toInf ((ι x).1, (ι x).2, ExtSimplex.vertex 0),
    extendZeroProd r n (differential ι x v)), ⟨g x, A x v⟩)}

namespace IsMove

variable (h : IsMove I O ι f) (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ t, 0 ≤ χ t)

include h hχ hχ0

/-- Where the further coordinates vanish, the bordism on the way is one without them. -/
theorem toInf_moveFamily {t : ℝ} {x : M}
    (hx : blockSize χ (Real.smoothTransition t) (ι x) = 0)
    {p : M → (Fin (r + 1) → ℝ) × (Fin n → ℝ)}
    (hp : (1 - Real.smoothTransition t) • ι x + Real.smoothTransition t • f x = p x)
    (hdp : (1 - Real.smoothTransition t) • differential ι x +
      Real.smoothTransition t • differential f x = differential p x)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((familyPoint (moveFamily χ T ι f) (fun _ => t, x)).toInf,
        extendZeroProd _ n (differential (moveFamily χ T ι f fun _ => t) x v)) =
      ((extendZero (r + 1) (p x).1, (p x).2, timePoint fun _ => t),
        extendZeroProd (r + 1) n (differential p x v)) := by
  have hI : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have h₁ : moveFamily χ T ι f (fun _ => t) x = padProd (r + 1) (r + 1 + (q + 1)) n (p x) := by
    simp only [moveFamily, moveMap, withBlock, hx, hp, zero_smul, map_zero, add_zero]
  have h₂ := (h.differential_moveMap hχ hχ0 (T := T) hI hx v).trans
    (congrArg (padProd (r + 1) (r + 1 + (q + 1)) n) (DFunLike.congr_fun hdp v))
  have h₃ := extendZeroProd_padProd (Nat.le_add_right (r + 1) (q + 1)) n
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ((congrArg _ h₂).trans (h₃ _))
  · exact (congrArg (fun y => (extendZeroProd (r + 1 + (q + 1)) n y).1) h₁).trans
      (congrArg Prod.fst (h₃ _))
  · exact (congrArg (fun y => (extendZeroProd (r + 1 + (q + 1)) n y).2) h₁).trans
      (congrArg Prod.snd (h₃ _))

/-- Where the further coordinates vanish, the points of the graph on the way are those of a graph
without them. -/
theorem mem_iff_mem_partGraph {g : ℝ × M → X}
    {A : ∀ q : ℝ × M, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g q)}
    {p : M → (Fin (r + 1) → ℝ) × (Fin n → ℝ)} {z : GraphInf (EuclideanSpace ℝ (Fin n)) E n 1}
    {t : ℝ} (hzt : z.1.1.2.2 = timePoint fun _ => t)
    (hz : ∀ x, 0 ≤ (ι x).1 0 → (moveFamily χ T ι f (fun _ => t) x).2 = z.1.1.2.1 ∨
      (p x).2 = z.1.1.2.1 → blockSize χ (Real.smoothTransition t) (ι x) = 0 ∧
        (1 - Real.smoothTransition t) • ι x + Real.smoothTransition t • f x = p x ∧
          (1 - Real.smoothTransition t) • differential ι x +
            Real.smoothTransition t • differential f x = differential p x) :
    (∃ (t : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)), 0 ≤ (ι x).1 0 ∧
        z = (((familyPoint (moveFamily χ T ι f) (fun _ => t, x)).toInf,
          extendZeroProd _ n (differential (moveFamily χ T ι f fun _ => t) x v)),
            ⟨g (t, x), A (t, x) v⟩)) ↔
      GraphInf.map (fun _ => 0) z ∈
        partGraph {x | 0 ≤ (ι x).1 0} p (fun x => g (t, x)) fun x => A (t, x) := by
  constructor
  · rintro ⟨t', x, v, h₀, rfl⟩
    obtain rfl : t' = t := congrArg (fun s : ExtSimplex 1 => s.1 1) hzt
    obtain ⟨h₁, h₂, h₃⟩ := hz x h₀ (Or.inl rfl)
    refine ⟨x, h₀, v, Prod.ext ?_ rfl⟩
    have h₄ := h.toInf_moveFamily hχ hχ0 (T := T) h₁ h₂ h₃ v
    exact Prod.ext (Prod.ext (congrArg (fun y => y.1.1) h₄) (Prod.ext
      (congrArg (fun y => y.1.2.1) h₄) (Subsingleton.elim _ _))) (congrArg (fun y => y.2) h₄)
  · rintro ⟨x, h₀, v, hv⟩
    obtain ⟨h₁, h₂, h₃⟩ := hz x h₀ (Or.inr (congrArg (fun y => y.1.1.2.1) hv).symm)
    have h₄ := h.toInf_moveFamily hχ hχ0 (T := T) h₁ h₂ h₃ v
    refine ⟨t, x, v, h₀, Prod.ext (Eq.trans ?_ h₄.symm) (congrArg (fun y => y.2) hv)⟩
    exact Prod.ext (Prod.ext (congrArg (fun y => y.1.1.1) hv) (Prod.ext
      (congrArg (fun y => y.1.1.2.1) hv) hzt)) (congrArg (fun y => y.1.2) hv)

omit hχ hχ0 in
/-- **A movement is a family of bordisms.**  It joins the bordism to its image under the map, and it
is constant off the open set, up to the structure. -/
theorem exists_family [IsManifold (𝓡 n) ∞ M] [TopologicalSpace X]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    {g : ℝ × M → X} {A : ∀ q : ℝ × M, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E (g q)}
    (hA : Continuous fun w : ℝ × TangentBundle (𝓡 n) M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (w.1, w.2.1)) (A (w.1, w.2.1) w.2.2))
    (hinj : ∀ q, Injective (A q)) :
    ∃ ε : StableBdryTuple (EuclideanSpace ℝ (Fin n)) E n n 1 K 1,
      ε.1.1 = (fun i => (I i).spatial fun _ => 0) ∧
      (ε.spatial fun _ : Fin 1 => 0).1.2 0 =
        partGraph {x | 0 ≤ (ι x).1 0} ι (fun x => g (0, x)) (fun x => A (0, x)) ∧
      (ε.spatial fun _ : Fin 1 => 1).1.2 0 =
        partGraph {x | 0 ≤ (ι x).1 0} f (fun x => g (1, x)) (fun x => A (1, x)) ∧
      ∀ z, z.1.1.2.1 ∉ O → (z ∈ ε.1.2 0 ↔ GraphInf.map (fun _ => 0) z ∈
        partGraph {x | 0 ≤ (ι x).1 0} ι (fun x => g (z.1.1.2.2.1 1, x))
          fun x => A (z.1.1.2.2.1 1, x)) := by
  obtain ⟨χ, hχO, hχ, hχI⟩ := h.isOpen.exists_contDiff_support_eq (n := ⊤)
  have hχ0 (t) : 0 ≤ χ t := (hχI ⟨t, rfl⟩).1
  have hI (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain ⟨ε, hεI, hε⟩ := h.exists_stableBdryTuple hχ hχO hχ0 (T := toEuclidean) hA hinj
  have htime (i : Fin 2) (s : ExtSimplex 0) :
      ExtSimplex.map (fun _ : Fin 1 => i) s = timePoint fun _ => (Pi.single i 1 : Fin 2 → ℝ) 1 := by
    rw [Subsingleton.elim s (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
    refine Subtype.ext (funext fun j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ExtSimplex.vertex, timePoint]
  have hmap (i : Fin 2) (z : GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) :
      GraphInf.map (fun _ => 0) (GraphInf.map (fun _ : Fin 1 => i) z) = z := by
    rw [← GraphInf.map_comp, show (fun _ : Fin 2 => (0 : Fin 1)) ∘ (fun _ : Fin 1 => i) = id from
      funext fun _ => Subsingleton.elim _ _, GraphInf.map_id]
  refine ⟨ε, hεI, Set.ext fun z => ?_, Set.ext fun z => ?_, fun z hz => ?_⟩
  · refine ((hε (GraphInf.map (fun _ => 0) z)).trans (h.mem_iff_mem_partGraph hχ hχ0 (t := 0)
      (p := ι) ?_ fun x h₀ _ => ⟨?_, ?_, ?_⟩)).trans (by rw [hmap])
    · exact (htime 0 _).trans (by simp)
    · exact (blockSize_eq_zero_iff hχ0 (hI 0)).2 ⟨h₀, Or.inl Real.smoothTransition.zero⟩
    · simp
    · simp
  · refine ((hε (GraphInf.map (fun _ => 1) z)).trans (h.mem_iff_mem_partGraph hχ hχ0 (t := 1)
      (p := f) ?_ fun x h₀ _ => ⟨?_, ?_, ?_⟩)).trans (by rw [hmap])
    · exact (htime 1 _).trans (by simp)
    · exact (blockSize_eq_zero_iff hχ0 (hI 1)).2 ⟨h₀, Or.inr (Or.inl Real.smoothTransition.one)⟩
    · simp
    · simp
  · refine (hε z).trans (h.mem_iff_mem_partGraph hχ hχ0 ?_ fun x h₀ hx => ?_)
    · exact (timePoint_tail _).symm.trans (congrArg timePoint (funext fun i => by
        rw [Subsingleton.elim i 0]; rfl))
    · have h₁ : (ι x).2 ∉ O := by
        rintro hO
        obtain h₂ | h₂ := hx
        · exact hz (h₂ ▸ h.snd_moveMap_mem (hI _) hO)
        · exact hz (h₂ ▸ hO)
      refine ⟨(blockSize_eq_zero_iff hχ0 (hI _)).2 ⟨h₀, Or.inr (Or.inr ?_)⟩, ?_, ?_⟩
      · exact notMem_support.1 (hχO ▸ h₁)
      · rw [(h.eventuallyEq x h₁).self_of_nhds, ← add_smul, sub_add_cancel, one_smul]
      · rw [h.differential_eq h₁, ← add_smul, sub_add_cancel, one_smul]

end IsMove

end FurtherNotions
