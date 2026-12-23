/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CollarTwist
import Canon.Lemmas.HQFT.CollarEmbedding
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# A cobordism absorbs a cylinder

A collar of a base makes an X-cobordism a gluing of itself and the cylinder over that base, its
map changed by a homotopy relative to the boundary.

Route: the squeeze along the collar embeds the cobordism in itself and leaves the part of the
collar below height one to the cylinder.  The inverse of the squeeze, extended by the collapse of
that part onto the base, is homotopic to the identity relative to the boundary.

## Main results

* `Manifold.injective_mfderiv_collarTwist`, `Manifold.Orientation.preserves_collarTwist`: the
  squeeze has injective differentials and preserves every orientation, on the boundary too.
* `Manifold.exists_pushOffCollar`: the squeeze, and the map carried along.
* `HQFT.XCobordism.exists_absorbed₀`, `HQFT.XCobordism.exists_absorbed₁`: a cobordism absorbs the
  cylinder over either of its bases.
-/

open Set Topology Function Manifold InstantonFloer
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace Manifold

section Twist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [CompactSpace N] [ChartedSpace G N]
  {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W} {φ : ℝ → ℝ} {R : ℝ}

/-- The twist of a collar by a function with nonzero derivative preserves every orientation. -/
theorem Orientation.preserves_collarTwist [FiniteDimensional ℝ E] [IsManifold I 1 W]
    (o : Orientation I W) (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Injective c) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hR : ∀ t, R ≤ t → φ t = t) (hd : ∀ t, deriv φ t ≠ 0) : o.Preserves o (collarTwist c φ) := by
  intro w
  by_cases hw : w ∈ range c
  swap
  · exact o.preservesAt_collarTwist_of_notMem hc.contMDiff.continuous hinj hR
      fun ⟨q, _, h⟩ => hw ⟨q, h⟩
  obtain ⟨q, rfl⟩ := hw
  have hfar : c (halfLineMk (|R| + 1), q.2) ∉ c '' {q | halfLineCoord q.1 ≤ R} := by
    rintro ⟨r, hr, h⟩
    rw [hinj h, mem_ofPred_eq, halfLineCoord_mk_of_nonneg (by positivity)] at hr
    linarith [le_abs_self R]
  refine (o.preservesAt_collarTwist_of_notMem hc.contMDiff.continuous hinj hR
    hfar).of_isPreconnected (isPreconnected_range (hc.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk (continuous_const (y := q.2)))))
    (fun y _ => (contMDiff_collarTwist hc hinj hφ h0 hR y).of_le (by simp)) (fun y _ => ?_)
    ⟨_, rfl⟩ ⟨halfLineCoord q.1, by simp only [comp_apply, halfLineMk_coord]⟩
  let L : E →L[ℝ] E := mfderiv I I (collarTwist c φ) y
  have hL : Injective L := injective_mfderiv_collarTwist hc hinj hφ h0 hR hd y
  exact ⟨hL, L.toLinearMap.injective_iff_surjective.1 hL⟩

end Twist

/-- The push off a collar and the part of the collar up to height one cover the manifold and meet
in the pushed bottom. -/
theorem range_pushOffCollar {A M W : Type*} {c : EuclideanHalfSpace 1 × M → W} {σ : W → W}
    {j : A → W}
    (hσ : range σ = (c '' {q | halfLineCoord q.1 < 1})ᶜ)
    (hσ0 : ∀ b, σ (c (halfLineMk 0, b)) = c (halfLineMk 1, b))
    (hj : range j = c '' {q | halfLineCoord q.1 ≤ 1}) :
    range σ ∩ range j = range (fun b => σ (c (halfLineMk 0, b))) ∧ range σ ∪ range j = univ := by
  refine ⟨subset_antisymm ?_ ?_, eq_univ_of_forall fun y => ?_⟩
  · rintro y ⟨h, hy⟩
    rw [hσ] at h
    obtain ⟨q, hq, rfl⟩ := hj.subset hy
    have h1 : halfLineCoord q.1 = 1 := le_antisymm hq (not_lt.1 fun hlt => h ⟨q, hlt, rfl⟩)
    exact ⟨q.2, (hσ0 q.2).trans (congrArg c (Prod.ext (h1 ▸ halfLineMk_coord q.1) rfl))⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨mem_range_self _, hj.symm.subset ⟨(halfLineMk 1, b), ?_, (hσ0 b).symm⟩⟩
    exact (halfLineCoord_mk_of_nonneg zero_le_one).le
  · by_cases hy : y ∈ c '' {q | halfLineCoord q.1 < 1}
    · obtain ⟨q, hq, rfl⟩ := hy
      exact Or.inr (hj.symm.subset ⟨q, le_of_lt (show halfLineCoord q.1 < 1 from hq), rfl⟩)
    · exact Or.inl (hσ.symm.subset hy)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  {c : EuclideanHalfSpace 1 × M → W}

/-- A point of a collar is on the boundary only at height zero. -/
theorem halfLineCoord_eq_zero_of_mem_boundary [IsManifold (𝓡 m) ∞ M]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) {q : EuclideanHalfSpace 1 × M}
    (hq : c q ∈ (𝓡∂ (m + 1)).boundary W) : halfLineCoord q.1 = 0 := by
  have h : q ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary (EuclideanHalfSpace 1 × M) :=
    (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hc q)).2 hq
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h
  exact (mem_boundary_euclideanHalfSpace_iff _).1 h.1

/-- **Pushing a manifold off a collar.**  A manifold with a collar embeds in itself onto the
complement of the part of the collar below height one, and each map of it, carried along and
extended by its values on the bottom, is homotopic to itself relative to the boundary. -/
theorem exists_pushOffCollar [CompactSpace M] [IsManifold (𝓡 m) ∞ M] [T2Space W]
    [IsManifold (𝓡∂ (m + 1)) ∞ W]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    {Y : Type*} [TopologicalSpace Y] (f : C(W, Y)) :
    ∃ (σ : W → W) (u : C(W, Y)), ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ ∧ Injective σ ∧
      (∀ o : Orientation (𝓡∂ (m + 1)) W, o.Preserves o σ) ∧
      range σ = (c '' {q | halfLineCoord q.1 < 1})ᶜ ∧
      (∀ b, σ (c (halfLineMk 0, b)) = c (halfLineMk 1, b)) ∧ (∀ y ∉ range c, σ y = y) ∧
      (∀ y, u (σ y) = f y) ∧ (∀ t ≤ 1, ∀ b, u (c (halfLineMk t, b)) = f (c (halfLineMk 0, b))) ∧
      u.HomotopicRel f ((𝓡∂ (m + 1)).boundary W) := by
  have : IsManifold (𝓡∂ (m + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨Φ, hmono, hd, hlow, hhigh, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 3) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos
    (by norm_num)
  have hΦ0 : Φ 0 = 1 := by rw [hlow 0 zero_le_one, mul_zero, zero_add]
  have h0 : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht =>
    zero_le_one.trans (hΦ0.symm.le.trans (hmono.monotone ht))
  have hR : ∀ t, 3 ≤ t → Φ t = t := fun t ht => by rw [hhigh t ht, one_mul, add_zero]
  have hR' : ∀ t, 3 ≤ t → Φ.symm t = t := fun t ht =>
    (congrArg Φ.symm (hR t ht)).symm.trans (Φ.symm_apply_apply t)
  have hsymm : ∀ t ≤ 1, Φ.symm t ≤ 0 := fun t ht => not_lt.1 fun h => by
    have h1 := hmono h
    rw [hΦ0, Φ.apply_symm_apply] at h1
    exact h1.not_ge ht
  -- the inverse of the squeeze collapses the room, and slides back to the identity
  have hcont := continuous_collarTwist_family (T := unitInterval)
    (.of_continuous_injective_isOpenMap hc.contMDiff.continuous hinj hc.isOpenMap)
    (φ := fun s t => (1 - (s : ℝ)) * Φ.symm t + s * t) (R := 3)
    (by
      have := Φ.symm.contMDiff.continuous
      unfold uncurry
      fun_prop)
    (fun s t ht => by rw [hR' t ht]; ring)
  have hzero : (fun t => (1 - ((0 : unitInterval) : ℝ)) * Φ.symm t + (0 : unitInterval) * t) =
      Φ.symm := funext fun t => by simp
  have hone : (fun t => (1 - ((1 : unitInterval) : ℝ)) * Φ.symm t + (1 : unitInterval) * t) =
      id := funext fun t => by simp
  have hcoll : Continuous (collarTwist c Φ.symm) := by
    have h := hcont.comp (Continuous.prodMk_right (0 : unitInterval))
    simp only [comp_def, hzero] at h
    exact h
  have hfix : ∀ (s : unitInterval) (y), y ∈ (𝓡∂ (m + 1)).boundary W →
      collarTwist c (fun t => (1 - (s : ℝ)) * Φ.symm t + s * t) y = y := fun s y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨q, rfl⟩ := hyc
      rw [collarTwist_apply hinj]
      refine congrArg c (Prod.ext (halfLine_ext ?_) rfl)
      rw [halfLineMap, halfLineCoord_mk, halfLineCoord_eq_zero_of_mem_boundary hc hy, mul_zero,
        add_zero]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s.2.2)
        (hsymm 0 zero_le_one))
    · exact collarTwist_of_notMem_range hyc _
  refine ⟨collarTwist c Φ, f.comp ⟨collarTwist c Φ.symm, hcoll⟩,
    contMDiff_collarTwist hc hinj Φ.contMDiff.contDiff h0 hR,
    injective_collarTwist hinj h0 hmono.injective.injOn,
    fun o => o.preserves_collarTwist hc hinj Φ.contMDiff.contDiff h0 hR fun t => (hd t).ne',
    ?_, fun b => ?_, fun y hy => collarTwist_of_notMem_range hy _, fun y => ?_, fun t ht b => ?_,
    ⟨{ toFun := fun z => f (collarTwist c (fun t => (1 - (z.1 : ℝ)) * Φ.symm t + z.1 * t) z.2)
       continuous_toFun := f.continuous.comp hcont
       map_zero_left := fun y => by rw [hzero]; rfl
       map_one_left := fun y => by rw [hone, collarTwist_id hinj]; rfl
       prop' := fun s y hy => ?_ }⟩⟩
  · rw [range_collarTwist hinj (h0 0 le_rfl) (fun t ht => hmono.monotone ht) fun t ht =>
      ⟨Φ.symm t, hmono.le_iff_le.1 (ht.trans_eq (Φ.apply_symm_apply t).symm),
        Φ.apply_symm_apply t⟩, hΦ0]
  · rw [collarTwist_apply hinj, halfLineMap_mk Φ le_rfl, hΦ0]
  · refine congrArg f ((collarTwist_collarTwist hinj h0 y).trans ?_)
    rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, collarTwist_id hinj, id]
  · refine congrArg f ((collarTwist_apply hinj _ _).trans (congrArg c (Prod.ext (halfLine_ext ?_)
      rfl)))
    rw [halfLineMap, halfLineCoord_mk, halfLineCoord_mk, halfLineCoord_mk]
    exact (max_eq_right (hsymm _ (max_le ht zero_le_one))).trans (max_self 0).symm
  · exact congrArg f ((hfix s y hy).trans (hzero ▸ hfix 0 y hy).symm)

end Manifold

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The image of a cylinder in a collar, read through an involution of the heights. -/
theorem XManifold.range_cylinder_map (M : XManifold.{u} X x n) {W : Type*}
    {c : EuclideanHalfSpace 1 × M.M → W} {e : ℝ → ℝ} (hee : ∀ t, e (e t) = t)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ Icc (0 : ℝ) 1) {j : M.cylinderCobordism.W → W}
    (hj : ∀ (t : Icc (0 : ℝ) 1) m, j (M.slice t m) = c (halfLineMk (e t), m)) :
    range j = c '' {q | halfLineCoord q.1 ≤ 1} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    obtain ⟨t, m, rfl⟩ : ∃ t m, M.slice t m = p := ⟨_, _, rfl⟩
    refine ⟨(halfLineMk (e t), m), ?_, (hj t m).symm⟩
    exact (halfLineCoord_mk_of_nonneg (he t t.2).1).trans_le (he t t.2).2
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨M.slice ⟨e (halfLineCoord q.1), he _ ⟨halfLineCoord_nonneg _, hq⟩⟩ q.2,
      (hj _ _).trans (congrArg c (Prod.ext ?_ rfl))⟩
    rw [hee, halfLineMk_coord]

namespace XCobordism

variable (V : XCobordism.{u} X x n)

/-- A collar of one part of the boundary does not meet another. -/
theorem notMem_range_collar {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {c : EuclideanHalfSpace 1 × M → V.W} {i : M → V.W} {i' : N → V.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = i m) (hi' : range i' ⊆ (𝓡∂ (n + 1)).boundary V.W)
    (h : Disjoint (range i) (range i')) (m : N) : i' m ∉ range c := by
  rintro ⟨q, hq⟩
  refine disjoint_left.1 h ⟨q.2, ?_⟩ ⟨m, rfl⟩
  have h0 := halfLineCoord_eq_zero_of_mem_boundary hc (q := q) (hq ▸ hi' ⟨m, rfl⟩)
  rw [← hq, ← hc0, show halfLineMk 0 = q.1 from h0 ▸ halfLineMk_coord q.1]

/-- **A cobordism absorbs the cylinder over its incoming base**, up to a homotopy of its map
relative to the boundary. -/
theorem exists_absorbed₀ :
    ∃ (u : C(V.W, X)) (h₀ : ∀ p ∈ V.base₀.basepoints, u (V.incl₀ p) = x)
      (h₁ : ∀ p ∈ V.base₁.basepoints, u (V.incl₁ p) = x)
      (D : Gluing V.xBase₀.cylinderCobordism V (mk V.toCobordism u h₀ h₁)
        (XManifold.XHomeomorph.refl V.xBase₀)),
      (∀ m, D.j₀ (V.xBase₀.cylinderCobordism.incl₀ m) = V.incl₀ m) ∧
      (∀ m, D.j₁ (V.incl₁ m) = V.incl₁ m) ∧
      u.HomotopicRel V.charMap ((𝓡∂ (n + 1)).boundary V.W) := by
  obtain ⟨c, hc, hinj, hc0⟩ := V.exists_baseCollar₀
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := V.exists_collarEmbedding₀ hc hinj hc0
  obtain ⟨σ, u, hσs, hσinj, hσo, hσr, hσ0, hσ, huσ, huc, hu⟩ :=
    exists_pushOffCollar hc hinj V.charMap
  obtain ⟨hinter, hunion⟩ := range_pushOffCollar hσr hσ0
    (V.xBase₀.range_cylinder_map (e := id) (fun _ => rfl) (fun _ => id) hj)
  have hσ₁ : ∀ m, σ (V.incl₁ m) = V.incl₁ m := fun m => hσ _
    (V.notMem_range_collar hc hc0 (V.range_union ▸ subset_union_right) V.disjoint_range m)
  have hb₀ : ∀ m, u (V.incl₀ m) = V.charMap (V.incl₀ m) := fun m =>
    hu.fst_eq_snd (V.range_union.subset (Or.inl ⟨m, rfl⟩))
  have hb₁ : ∀ m, u (V.incl₁ m) = V.charMap (V.incl₁ m) := fun m =>
    hu.fst_eq_snd (V.range_union.subset (Or.inr ⟨m, rfl⟩))
  refine ⟨u, fun p hp => (hb₀ p).trans (V.charMap_basepoint₀ p hp),
    fun p hp => (hb₁ p).trans (V.charMap_basepoint₁ p hp),
    { j₀ := j
      j₁ := σ
      isClosedEmbedding₀ := hjs.continuous.isClosedEmbedding hjinj
      isClosedEmbedding₁ := hσs.continuous.isClosedEmbedding hσinj
      contMDiff₀ := hjs
      contMDiff₁ := hσs
      isPreserving₀ := hjp
      isPreserving₁ := (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 (hσo _)
      glue := fun m => (hj ⊤ m).trans ((hσ0 m).symm.trans (congrArg σ (hc0 m)))
      range_inter := (inter_comm _ _).trans (hinter.trans (congrArg range (funext fun m =>
        (hσ0 m).trans (hj ⊤ m).symm)))
      range_union := (union_comm _ _).trans hunion
      base₀ := ⟨(XManifold.XHomeomorph.refl V.xBase₀).toDiffeomorph,
        (XManifold.XHomeomorph.refl V.xBase₀).isPreserving,
        (XManifold.XHomeomorph.refl V.xBase₀).image_basepoints, hb₀⟩
      base₁ := ⟨(XManifold.XHomeomorph.refl V.xBase₁).toDiffeomorph,
        (XManifold.XHomeomorph.refl V.xBase₁).isPreserving,
        (XManifold.XHomeomorph.refl V.xBase₁).image_basepoints, hb₁⟩
      incl₀_comp := fun m => (hj ⊥ m).trans (hc0 m)
      incl₁_comp := hσ₁
      charMap₀ := fun p => ?_
      charMap₁ := huσ }, fun m => (hj ⊥ m).trans (hc0 m), hσ₁, hu⟩
  obtain ⟨t, m, rfl⟩ : ∃ t m, V.xBase₀.slice t m = p := ⟨_, _, rfl⟩
  exact (congrArg u (hj t m)).trans ((huc _ t.2.2 m).trans (congrArg V.charMap (hc0 m)))

/-- **A cobordism absorbs the cylinder over its outgoing base**, up to a homotopy of its map
relative to the boundary. -/
theorem exists_absorbed₁ :
    ∃ (u : C(V.W, X)) (h₀ : ∀ p ∈ V.base₀.basepoints, u (V.incl₀ p) = x)
      (h₁ : ∀ p ∈ V.base₁.basepoints, u (V.incl₁ p) = x)
      (D : Gluing V V.xBase₁.cylinderCobordism (mk V.toCobordism u h₀ h₁)
        (XManifold.XHomeomorph.refl V.xBase₁)),
      (∀ m, D.j₀ (V.incl₀ m) = V.incl₀ m) ∧
      (∀ m, D.j₁ (V.xBase₁.cylinderCobordism.incl₁ m) = V.incl₁ m) ∧
      u.HomotopicRel V.charMap ((𝓡∂ (n + 1)).boundary V.W) := by
  obtain ⟨c, hc, hinj, hc0⟩ := V.exists_baseCollar₁
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := V.exists_collarEmbedding₁ hc hinj hc0
  obtain ⟨σ, u, hσs, hσinj, hσo, hσr, hσ0, hσ, huσ, huc, hu⟩ :=
    exists_pushOffCollar hc hinj V.charMap
  obtain ⟨hinter, hunion⟩ := range_pushOffCollar hσr hσ0
    (V.xBase₁.range_cylinder_map (e := fun t => 1 - t) (fun _ => sub_sub_self _ _)
      (fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩) hj)
  have hσ₀ : ∀ m, σ (V.incl₀ m) = V.incl₀ m := fun m => hσ _
    (V.notMem_range_collar hc hc0 (V.range_union ▸ subset_union_left) V.disjoint_range.symm m)
  have hbot : ∀ m, j (V.xBase₁.slice ⊥ m) = c (halfLineMk 1, m) := fun m =>
    (hj ⊥ m).trans (congrArg (fun t => c (halfLineMk t, m)) (sub_zero 1))
  have htop : ∀ m, j (V.xBase₁.slice ⊤ m) = V.incl₁ m := fun m =>
    (hj ⊤ m).trans ((congrArg (fun t => c (halfLineMk t, m)) (sub_self 1)).trans (hc0 m))
  have hb₀ : ∀ m, u (V.incl₀ m) = V.charMap (V.incl₀ m) := fun m =>
    hu.fst_eq_snd (V.range_union.subset (Or.inl ⟨m, rfl⟩))
  have hb₁ : ∀ m, u (V.incl₁ m) = V.charMap (V.incl₁ m) := fun m =>
    hu.fst_eq_snd (V.range_union.subset (Or.inr ⟨m, rfl⟩))
  refine ⟨u, fun p hp => (hb₀ p).trans (V.charMap_basepoint₀ p hp),
    fun p hp => (hb₁ p).trans (V.charMap_basepoint₁ p hp),
    { j₀ := σ
      j₁ := j
      isClosedEmbedding₀ := hσs.continuous.isClosedEmbedding hσinj
      isClosedEmbedding₁ := hjs.continuous.isClosedEmbedding hjinj
      contMDiff₀ := hσs
      contMDiff₁ := hjs
      isPreserving₀ := (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 (hσo _)
      isPreserving₁ := hjp
      glue := fun m => (congrArg σ (hc0 m)).symm.trans ((hσ0 m).trans (hbot m).symm)
      range_inter := hinter.trans (congrArg range (funext fun m => congrArg σ (hc0 m)))
      range_union := hunion
      base₀ := ⟨(XManifold.XHomeomorph.refl V.xBase₀).toDiffeomorph,
        (XManifold.XHomeomorph.refl V.xBase₀).isPreserving,
        (XManifold.XHomeomorph.refl V.xBase₀).image_basepoints, hb₀⟩
      base₁ := ⟨(XManifold.XHomeomorph.refl V.xBase₁).toDiffeomorph,
        (XManifold.XHomeomorph.refl V.xBase₁).isPreserving,
        (XManifold.XHomeomorph.refl V.xBase₁).image_basepoints, hb₁⟩
      incl₀_comp := hσ₀
      incl₁_comp := htop
      charMap₀ := huσ
      charMap₁ := fun p => ?_ }, hσ₀, htop, hu⟩
  obtain ⟨t, m, rfl⟩ : ∃ t m, V.xBase₁.slice t m = p := ⟨_, _, rfl⟩
  exact (congrArg u (hj t m)).trans ((huc _ (sub_le_self _ t.2.1) m).trans
    (congrArg V.charMap (hc0 m)))

end XCobordism

end HQFT

end
