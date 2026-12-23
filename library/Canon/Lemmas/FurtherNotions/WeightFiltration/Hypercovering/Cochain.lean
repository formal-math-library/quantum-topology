/-
The complex of cochains of a compactified hypercovering.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels

/-!
# The complex of cochains of a compactified hypercovering

The cochains of a hypercovering are a complex, to which that of the variety maps.  The cochains with
values in the canonical truncations are a subcomplex.

## Main results

* `FurtherNotions.CompactifiedHypercovering.coboundary_coboundary`
* `FurtherNotions.CompactifiedHypercovering.coboundary_pullback`
* `FurtherNotions.CompactifiedHypercovering.coboundary_mem_truncation`
-/

open AlgebraicTopology CategoryTheory Module Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions

section Truncated

variable {S : Type} [TopologicalSpace S] {V : Set S} {m : ℤ} {q : ℕ} {a : singularCochain S ℚ q}

/-- The restriction of a cochain to a subset is zero when it is zero on the simplices there. -/
theorem singularCochainMap_subtypeVal_eq_zero_iff :
    singularCochainMap ℚ ℚ q (⟨Subtype.val, continuous_subtype_val⟩ : C(V, S)) a = 0 ↔
      ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ V) → a σ = 0 := by
  refine ⟨fun h σ hσ => ?_, fun h => funext fun σ => h _ fun t => ?_⟩
  · rw [← singularSimplexMap_restrictSimplex σ hσ]
    exact congrFun h _
  · exact (SingularSimplex.toMap σ t).2

theorem mem_truncatedCochains_of_lt (h : q < m) : a ∈ truncatedCochains V m q := by
  rw [truncatedCochains, if_pos h]
  trivial

theorem mem_truncatedCochains_self_iff : a ∈ truncatedCochains V q q ↔
    ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ V) → singularCoboundary ℚ S ℚ q a σ = 0 := by
  rw [truncatedCochains, if_neg (lt_irrefl _), if_pos rfl, Submodule.mem_comap,
    mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary]
  exact singularCochainMap_subtypeVal_eq_zero_iff

theorem mem_truncatedCochains_of_gt_iff (h : m < q) : a ∈ truncatedCochains V m q ↔
    ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ V) → a σ = 0 := by
  rw [truncatedCochains, if_neg h.not_gt, if_neg h.ne', Submodule.mem_comap, Submodule.mem_bot]
  exact singularCochainMap_subtypeVal_eq_zero_iff

/-- The coboundary of a truncated cochain is truncated. -/
theorem singularCoboundary_mem_truncatedCochains (ha : a ∈ truncatedCochains V m q) :
    singularCoboundary ℚ S ℚ q a ∈ truncatedCochains V m (q + 1) := by
  rcases lt_trichotomy ((q + 1 : ℕ) : ℤ) m with h | rfl | h
  · exact mem_truncatedCochains_of_lt h
  · exact mem_truncatedCochains_self_iff.2 fun σ _ =>
      congrFun (singularCoboundary_sq_apply ℚ S ℚ q a) σ
  · refine (mem_truncatedCochains_of_gt_iff h).2 fun σ hσ => ?_
    rcases (Int.lt_add_one_iff.1 (by exact_mod_cast h) : m ≤ q).eq_or_lt with rfl | h'
    · exact mem_truncatedCochains_self_iff.1 ha σ hσ
    · rw [singularCoboundary_apply_eq_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [(mem_truncatedCochains_of_gt_iff h').1 ha _ fun t => ?_, smul_zero]
      exact hσ (stdSimplex.map j.succAbove t)

/-- The pull-back of a truncated cochain is truncated. -/
theorem singularCochainMap_mem_truncatedCochains {T : Type} [TopologicalSpace T] {W : Set T}
    {f : C(T, S)} (hf : Set.MapsTo f W V) (ha : a ∈ truncatedCochains V m q) :
    singularCochainMap ℚ ℚ q f a ∈ truncatedCochains W m q := by
  rcases lt_trichotomy (q : ℤ) m with h | rfl | h
  · exact mem_truncatedCochains_of_lt h
  · refine mem_truncatedCochains_self_iff.2 fun σ hσ => ?_
    rw [← singularCochainMap_singularCoboundary]
    exact mem_truncatedCochains_self_iff.1 ha _ fun t => hf (hσ t)
  · exact (mem_truncatedCochains_of_gt_iff h).2 fun σ hσ =>
      (mem_truncatedCochains_of_gt_iff h).1 ha _ fun t => hf (hσ t)

end Truncated

/-- Two alternating sums over faces in a row are zero. -/
theorem sum_smul_sum_smul_eq_zero {A : Type*} [AddCommGroup A] [Module ℚ A] {n : ℕ}
    (f : Fin (n + 2) → Fin (n + 1) → A)
    (h : ∀ i j : Fin (n + 1), i ≤ j → f j.succ i = f i.castSucc j) :
    ∑ i : Fin (n + 2), (-1 : ℚ) ^ (i : ℕ) • ∑ j : Fin (n + 1), (-1 : ℚ) ^ (j : ℕ) • f i j = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  refine WeightFiltration.sum_sum_eq_zero (fun i j => ((-1 : ℚ) ^ (i : ℕ) * (-1) ^ (j : ℕ)) • f i j)
    fun i j hij => ?_
  rw [h i j hij, ← add_smul]
  simp [pow_succ, mul_comm]

/-- An alternating sum of combinations of three elements. -/
theorem sum_smul_map_add {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {n : ℕ} (φ : Fin n → B →ₗ[ℚ] A) (s : Fin n → ℚ) (k l : ℚ) (f g h : Fin n → B) :
    ∑ j, s j • φ j (f j + k • g j + l • h j) =
      ∑ j, s j • φ j (f j) + k • ∑ j, s j • φ j (g j) + l • ∑ j, s j • φ j (h j) := by
  simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm k,
    smul_comm l]

namespace CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r) (v : H.Cochain)

theorem simplexCoboundary_simplexCoboundary :
    H.simplexCoboundary (H.simplexCoboundary v) = 0 := by
  funext p b q x
  match q with
  | 0 => rfl
  | 1 => exact map_zero _
  | q + 2 => exact singularCoboundary_sq_apply ℚ _ ℚ q _

theorem simplexCoboundary_cechCoboundary :
    H.simplexCoboundary (H.cechCoboundary v) = H.cechCoboundary (H.simplexCoboundary v) := by
  funext p b q x
  match b, q with
  | 0, 0 => rfl
  | 0, q + 1 => exact map_zero _
  | b + 1, 0 => simp [simplexCoboundary, cechCoboundary]
  | b + 1, q + 1 => simp [simplexCoboundary, cechCoboundary]

theorem simplexCoboundary_faceCoboundary :
    H.simplexCoboundary (H.faceCoboundary v) = H.faceCoboundary (H.simplexCoboundary v) := by
  funext ⟨p, hp⟩ b q x
  match p, q with
  | 0, 0 => rfl
  | 0, q + 1 => exact map_zero _
  | p + 1, 0 => simp [simplexCoboundary, faceCoboundary]
  | p + 1, q + 1 => simp [simplexCoboundary, faceCoboundary, singularCochainMap_singularCoboundary]

theorem cechCoboundary_faceCoboundary :
    H.cechCoboundary (H.faceCoboundary v) = H.faceCoboundary (H.cechCoboundary v) := by
  funext ⟨p, hp⟩ b q x
  match p, b with
  | 0, 0 => rfl
  | 0, b + 1 => exact Finset.sum_eq_zero fun j _ => smul_zero _
  | p + 1, 0 => simp [cechCoboundary, faceCoboundary]
  | p + 1, b + 1 =>
    simp only [cechCoboundary, faceCoboundary, Finset.smul_sum, map_sum, map_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem cechCoboundary_cechCoboundary : H.cechCoboundary (H.cechCoboundary v) = 0 := by
  funext p b q x
  match b with
  | 0 => rfl
  | 1 => exact Finset.sum_eq_zero fun j _ => smul_zero _
  | b + 2 =>
    refine sum_smul_sum_smul_eq_zero (fun i j => v p b q ((x ∘ i.succAbove) ∘ j.succAbove))
      fun i j hij => congrArg (v p b q) (funext fun k => congrArg x ?_)
    exact DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom
      (SimplexCategory.δ_comp_δ hij)) k

theorem faceCoboundary_faceCoboundary : H.faceCoboundary (H.faceCoboundary v) = 0 := by
  funext ⟨p, hp⟩ b q x
  match p with
  | 0 => rfl
  | 1 => exact Finset.sum_eq_zero fun j _ => (congrArg _ (map_zero _)).trans (smul_zero _)
  | p + 2 =>
    simp only [faceCoboundary, map_sum, map_smul]
    refine sum_smul_sum_smul_eq_zero (fun i j => _) fun i j hij => funext fun σ => ?_
    exact congrArg₂ (v _ b q) (funext fun k => H.levels.face_face p hp i j hij _)
      (SingularSimplex.ext_toMap fun t => Subtype.ext
        (Prod.ext (H.levels.face_face p hp i j hij _) rfl))

theorem simplexCoboundary_coboundary (p : Fin (r + 1)) (b q : ℕ) (x) :
    H.simplexCoboundary (H.coboundary v) p b q x =
      -((-1 : ℚ) ^ q • H.simplexCoboundary (H.cechCoboundary v) p b q x +
        (-1 : ℚ) ^ (q + b) • H.simplexCoboundary (H.faceCoboundary v) p b q x) := by
  cases q with
  | zero => simp [simplexCoboundary]
  | succ q =>
    have h : singularCoboundary ℚ _ ℚ q (H.simplexCoboundary v p b q x) = 0 := congrFun (congrFun
      (congrFun (congrFun (H.simplexCoboundary_simplexCoboundary v) p) b) (q + 1)) x
    refine (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_add _ _ _) (map_smul _ _ _)).trans ?_)
    rw [map_smul, h, add_right_comm q 1 b, pow_succ, pow_succ]
    simp only [simplexCoboundary]
    module

theorem cechCoboundary_coboundary (p : Fin (r + 1)) (b q : ℕ) (x) :
    H.cechCoboundary (H.coboundary v) p b q x = H.cechCoboundary (H.simplexCoboundary v) p b q x -
      (-1 : ℚ) ^ (q + b) • H.cechCoboundary (H.faceCoboundary v) p b q x := by
  cases b with
  | zero => simp [cechCoboundary]
  | succ b =>
    have h : H.cechCoboundary (H.cechCoboundary v) p (b + 1) q x = 0 := congrFun (congrFun
      (congrFun (congrFun (H.cechCoboundary_cechCoboundary v) p) (b + 1)) q) x
    have h1 : H.cechCoboundary (H.coboundary v) p (b + 1) q x =
      H.cechCoboundary (H.simplexCoboundary v) p (b + 1) q x +
        (-1 : ℚ) ^ q • H.cechCoboundary (H.cechCoboundary v) p (b + 1) q x +
        (-1 : ℚ) ^ (q + b) • H.cechCoboundary (H.faceCoboundary v) p (b + 1) q x :=
      sum_smul_map_add (fun _ => LinearMap.id) _ _ _ _ _ _
    rw [h1, h, ← add_assoc, pow_succ]
    module

theorem faceCoboundary_coboundary (p : Fin (r + 1)) (b q : ℕ) (x) :
    H.faceCoboundary (H.coboundary v) p b q x = H.faceCoboundary (H.simplexCoboundary v) p b q x +
      (-1 : ℚ) ^ q • H.faceCoboundary (H.cechCoboundary v) p b q x := by
  obtain ⟨_ | p, hp⟩ := p
  · exact ((congrArg (0 + ·) (smul_zero _)).trans (add_zero 0)).symm
  · have h : H.faceCoboundary (H.faceCoboundary v) ⟨p + 1, hp⟩ b q x = 0 := congrFun (congrFun
      (congrFun (congrFun (H.faceCoboundary_faceCoboundary v) ⟨p + 1, hp⟩) b) q) x
    have h1 : H.faceCoboundary (H.coboundary v) ⟨p + 1, hp⟩ b q x =
      H.faceCoboundary (H.simplexCoboundary v) ⟨p + 1, hp⟩ b q x +
        (-1 : ℚ) ^ q • H.faceCoboundary (H.cechCoboundary v) ⟨p + 1, hp⟩ b q x +
        (-1 : ℚ) ^ (q + b) • H.faceCoboundary (H.faceCoboundary v) ⟨p + 1, hp⟩ b q x :=
      sum_smul_map_add _ _ _ _ _ _ _
    rw [h1, h, smul_zero, add_zero]

/-- **The cochains of a hypercovering are a complex.** -/
theorem coboundary_coboundary : H.coboundary (H.coboundary v) = 0 := by
  funext p b q x
  change H.simplexCoboundary (H.coboundary v) p b q x +
    (-1 : ℚ) ^ q • H.cechCoboundary (H.coboundary v) p b q x +
    (-1 : ℚ) ^ (q + b) • H.faceCoboundary (H.coboundary v) p b q x = 0
  rw [simplexCoboundary_coboundary, cechCoboundary_coboundary, faceCoboundary_coboundary,
    simplexCoboundary_cechCoboundary, simplexCoboundary_faceCoboundary,
    cechCoboundary_faceCoboundary]
  module

/-- The coboundary at one point of the level `X_0`. -/
theorem coboundary_zero_zero (q : ℕ) (x : Fin 1 → (H.levels.obj 0).points) :
    H.coboundary v 0 0 (q + 1) x = singularCoboundary ℚ _ ℚ q (v 0 0 q x) := by
  change singularCoboundary ℚ _ ℚ q (v 0 0 q x) + (-1 : ℚ) ^ (q + 1) • 0 +
    (-1 : ℚ) ^ (q + 1) • 0 = _
  rw [smul_zero, add_zero, add_zero]

/-- The map of `U_0` to the variety. -/
def openPartMap : C(H.openPart 0, M) := ⟨fun y => y.1.2, by fun_prop⟩

variable {i : ℕ} (a : singularCochain M ℚ i)

theorem pullback_same (x) : H.pullback i a 0 0 i x = singularCochainMap ℚ ℚ i H.openPartMap a := by
  simp only [pullback, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same]
  rfl

theorem pullback_ne {p : Fin (r + 1)} {b q : ℕ} (h : ¬(p = 0 ∧ b = 0 ∧ q = i)) (x) :
    H.pullback i a p b q x = 0 := by
  change Pi.single (M := fun p => ∀ b q, (Fin (b + 1) → (H.levels.obj p).points) →
    singularCochain (H.openPart p) ℚ q) 0 (Pi.single 0 (Pi.single i _)) p b q x = 0
  by_cases hp : p = 0
  · subst hp
    rw [Pi.single_eq_same]
    by_cases hb : b = 0
    · subst hb
      rw [Pi.single_eq_same, Pi.single_eq_of_ne fun hq => h ⟨rfl, rfl, hq⟩]
      rfl
    · rw [Pi.single_eq_of_ne hb]
      rfl
  · rw [Pi.single_eq_of_ne hp]
    rfl

theorem simplexCoboundary_pullback : H.simplexCoboundary (H.pullback i a) =
    H.pullback (i + 1) (singularCoboundary ℚ M ℚ i a) := by
  funext p b q x
  cases q with
  | zero => exact (H.pullback_ne _ (by simp) x).symm
  | succ q =>
    by_cases h : p = 0 ∧ b = 0 ∧ q = i
    · obtain ⟨rfl, rfl, rfl⟩ := h
      change singularCoboundary ℚ _ ℚ q (H.pullback q a 0 0 q x) = _
      rw [pullback_same, pullback_same, singularCochainMap_singularCoboundary]
    · rw [H.pullback_ne _ (by simpa using h)]
      exact (congrArg _ (H.pullback_ne a h x)).trans (map_zero _)

theorem cechCoboundary_pullback : H.cechCoboundary (H.pullback i a) = 0 := by
  funext p b q x
  cases b with
  | zero => rfl
  | succ b =>
    by_cases h : p = 0 ∧ b = 0 ∧ q = i
    · obtain ⟨rfl, rfl, rfl⟩ := h
      refine (Finset.sum_congr rfl fun j _ => congrArg _ (H.pullback_same a _)).trans ?_
      rw [Fin.sum_univ_two]
      simp
    · exact Finset.sum_eq_zero fun j _ => (congrArg _ (H.pullback_ne a h _)).trans (smul_zero _)

theorem faceCoboundary_pullback : H.faceCoboundary (H.pullback i a) = 0 := by
  funext ⟨p, hp⟩ b q x
  cases p with
  | zero => rfl
  | succ p =>
    by_cases h : p = 0 ∧ b = 0 ∧ q = i
    · obtain ⟨rfl, rfl, rfl⟩ := h
      refine (Finset.sum_congr rfl fun j _ => congrArg _ (congrArg _
        (H.pullback_same a _))).trans ((Fin.sum_univ_two _).trans ?_)
      have h : singularCochainMap ℚ ℚ q (H.openPartFace 0 hp 1)
          (singularCochainMap ℚ ℚ q H.openPartMap a) = singularCochainMap ℚ ℚ q
            (H.openPartFace 0 hp 0) (singularCochainMap ℚ ℚ q H.openPartMap a) := rfl
      rw [h, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_smul]
      exact add_neg_cancel _
    · exact Finset.sum_eq_zero fun j _ => (congrArg _ ((congrArg _ (H.pullback_ne a
        (by simpa [Fin.ext_iff] using h) _)).trans (map_zero _))).trans (smul_zero _)

/-- The pull-back commutes with the coboundary. -/
theorem coboundary_pullback : H.coboundary (H.pullback i a) =
    H.pullback (i + 1) (singularCoboundary ℚ M ℚ i a) := by
  funext p b q x
  change H.simplexCoboundary (H.pullback i a) p b q x +
    (-1 : ℚ) ^ q • H.cechCoboundary (H.pullback i a) p b q x +
    (-1 : ℚ) ^ (q + b) • H.faceCoboundary (H.pullback i a) p b q x = _
  rw [simplexCoboundary_pullback, cechCoboundary_pullback, faceCoboundary_pullback]
  simp

/-- The cochains that are cohomologous to the pull-back of a cocycle are cocycles. -/
theorem coboundary_pullback_sub_eq_zero {a : singularCochain M ℚ i}
    (ha : singularCoboundary ℚ M ℚ i a = 0) (v : H.Cochain) :
    H.coboundary (H.pullback i a - H.coboundary v) = 0 := by
  rw [map_sub, coboundary_pullback, coboundary_coboundary, sub_zero, ha]
  exact (H.pullback (i + 1)).map_zero

/-- There are smaller neighbourhoods of the points of the levels that the faces respect. -/
theorem exists_neighbourhoods_face {N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points}
    (hN : ∀ p x, N p x ∈ 𝓝 x) :
    ∃ N' : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points,
      (∀ p x, N' p x ∈ 𝓝 x) ∧ (∀ p x, N' p x ⊆ N p x) ∧
        ∀ (p : ℕ) (hp : p + 1 < r + 1) (j x), Set.MapsTo (H.levels.face p hp j) (N' ⟨p + 1, hp⟩ x)
          (N' ⟨p, Nat.lt_of_succ_lt hp⟩ (H.levels.face p hp j x)) := by
  let N' (p : ℕ) : ∀ hp : p < r + 1, (H.levels.obj ⟨p, hp⟩).points →
      Set (H.levels.obj ⟨p, hp⟩).points := p.rec (fun hp => N ⟨0, hp⟩) fun p N' hp x =>
    N ⟨p + 1, hp⟩ x ∩
      ⋂ j, H.levels.face p hp j ⁻¹' N' (Nat.lt_of_succ_lt hp) (H.levels.face p hp j x)
  refine ⟨fun p => N' p p.2, fun p => ?_, fun p x => ?_, fun p hp j x y hy => ?_⟩
  · obtain ⟨p, hp⟩ := p
    induction p with
    | zero => exact hN _
    | succ p ih => exact fun x => Filter.inter_mem (hN _ _) (Filter.iInter_mem.2 fun j =>
        (H.levels.continuous_face p hp j).continuousAt (ih _ _))
  · obtain ⟨_ | p, hp⟩ := p
    · exact subset_rfl
    · exact Set.inter_subset_left
  · exact Set.mem_iInter.1 hy.2 j

/-- **The cochains with values in the truncations are a subcomplex.** -/
theorem coboundary_mem_truncation {m : ℤ} {w : H.Cochain} (hw : w ∈ H.truncation m) :
    H.coboundary w ∈ H.truncation m := by
  obtain ⟨N, hN, hw⟩ := hw
  obtain ⟨N', hN', hNN, hf⟩ := H.exists_neighbourhoods_face hN
  replace hw p b q (x : Fin (b + 1) → (H.levels.obj p).points) :
      w p b q x ∈ truncatedCochains {y | ∀ j, y.1.1 ∈ N' p (x j)} (m + p) q :=
    truncatedCochains_mono (Set.ofPred_subset_ofPred.2 fun _ h j => hNN _ _ (h j)) le_rfl
      (hw p b q x)
  refine ⟨N', hN', fun p b q x => add_mem (add_mem ?_ (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_)⟩
  · cases q with
    | zero => exact zero_mem _
    | succ q => exact singularCoboundary_mem_truncatedCochains (hw p b q x)
  · cases b with
    | zero => exact zero_mem _
    | succ b => exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (truncatedCochains_mono
        (Set.ofPred_subset_ofPred.2 fun _ h i => h (j.succAbove i)) le_rfl (hw p b q _))
  · obtain ⟨_ | p, hp⟩ := p
    · exact zero_mem _
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (truncatedCochains_mono
        subset_rfl (by simp) (singularCochainMap_mem_truncatedCochains ?_ (hw ⟨p, _⟩ b q _)))
      exact fun y hy i => hf p hp j (x i) (hy i)

end CompactifiedHypercovering

end FurtherNotions
