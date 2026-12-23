/-
Heights along the collars of a homeomorphism that permutes them.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Collar
import Canon.Lemmas.FurtherTheorems.FibredClass.LiftIsotopy

/-!
# Growth along collars

A homeomorphism `p` of a compact space permutes finitely many disjoint collars, which are annuli
with open interiors, and carries their level circles to level circles.  Its lift `P` to a covering
acts on the strips over the collars.  A height on the covering rises by a constant in each period of
a strip, and one can direct the strips so that this constant is not negative.  Then `p` is changed
inside the collars, through an isotopy, so that the points of a strip turn no less than its boundary
points, and the height does not fall behind the boundary.

## Main definition

* `FurtherTheorems.FibredClass.IsCollarFamily κ`: disjoint closed collars.

## Main result

* `FurtherTheorems.FibredClass.IsCollarFamily.exists_growth`: growth along collars.
-/

open Set Real Function
open Homeomorph (IsotopicThrough)

namespace FurtherTheorems.FibredClass

variable {S E Γ J : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group Γ] [MulAction Γ E]

/-- Disjoint closed **collars** in a space: embedded annuli whose interiors are open. -/
structure IsCollarFamily (κ : J → unitInterval × Circle → S) : Prop where
  continuous : ∀ j, Continuous (κ j)
  injective : Injective fun z : J × (unitInterval × Circle) => κ z.1 z.2
  isOpen : ∀ j, IsOpen (κ j '' (Ioo 0 1 ×ˢ univ))

variable {κ : J → unitInterval × Circle → S} {q : E → S}

theorem IsCollarFamily.isClosedEmbedding [T2Space S] (hκ : IsCollarFamily κ) (j : J) :
    Topology.IsClosedEmbedding (κ j) :=
  (hκ.continuous j).isClosedEmbedding fun z w h =>
    (Prod.mk.inj (@hκ.injective (j, z) (j, w) h)).2

theorem IsCollarFamily.apply_mem_iff [T2Space S] (hκ : IsCollarFamily κ) {j : J}
    {z : unitInterval × Circle} :
    κ j z ∈ κ j '' (Ioo 0 1 ×ˢ univ) ↔ z.1 ∈ Ioo (0 : unitInterval) 1 := by
  rw [(hκ.isClosedEmbedding j).injective.mem_set_image]
  simp

/-- A homeomorphism that carries the level circles of a collar to those of another one gives a
homeomorphism of the annulus. -/
theorem IsCollarFamily.exists_homeomorph [T2Space S] (hκ : IsCollarFamily κ) (p : S ≃ₜ S)
    {i j : J} {τ : unitInterval ≃ₜ unitInterval}
    (hp : ∀ r, p '' (κ j '' ({r} ×ˢ univ)) = κ i '' ({τ r} ×ˢ univ)) :
    ∃ f : unitInterval × Circle ≃ₜ unitInterval × Circle, (∀ z, p (κ j z) = κ i (f z)) ∧
      ∀ z, (f z).1 = τ z.1 := by
  have hU : ∀ i, ⋃ r, κ i '' ({r} ×ˢ univ) = range (κ i) := fun i => by
    rw [← image_iUnion, ← iUnion_prod_const, iUnion_of_singleton, univ_prod_univ, image_univ]
  have hr : p '' range (κ j) = range (κ i) := by
    rw [← hU, ← hU, image_iUnion, iUnion_congr hp]
    exact τ.surjective.iUnion_comp fun r => κ i '' ({r} ×ˢ univ)
  let f := (hκ.isClosedEmbedding j).isEmbedding.toHomeomorph.trans <|
    (p.image (range (κ j))).trans <| (Homeomorph.setCongr hr).trans
      (hκ.isClosedEmbedding i).isEmbedding.toHomeomorph.symm
  have hf : ∀ z, p (κ j z) = κ i (f z) := fun z => by
    have h := (hκ.isClosedEmbedding i).isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (p.image (range (κ j))
        ((hκ.isClosedEmbedding j).isEmbedding.toHomeomorph z)))
    exact (congrArg Subtype.val h).symm
  refine ⟨f, hf, fun z => ?_⟩
  obtain ⟨w, hw, h⟩ := (hp z.1).subset ⟨κ j z, ⟨z, ⟨rfl, mem_univ _⟩, rfl⟩, rfl⟩
  rw [hf] at h
  rw [← (hκ.isClosedEmbedding i).injective h]
  exact hw.1

/-- A map of the strip to the base lifts to a covering. -/
theorem exists_lift_strip (hq : IsCoveringMap q) (hqs : Surjective q)
    {f : unitInterval × ℝ → S} (hf : Continuous f) :
    ∃ k : unitInterval × ℝ → E, Continuous k ∧ ∀ z, q (k z) = f z := by
  obtain ⟨e₀, he₀⟩ := hqs (f (0, 0))
  obtain ⟨k₀, ⟨-, hk₀⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    (⟨fun x => f (0, x), by fun_prop⟩ : C(ℝ, S)) 0 e₀ he₀
  let k := hq.liftHomotopy ⟨f, hf⟩ k₀ fun x => (congrFun hk₀ x).symm
  exact ⟨k, k.continuous, congrFun (hq.liftHomotopy_lifts _ _ _)⟩

/-- Two lifts of one map differ by a deck transformation. -/
theorem exists_forall_eq_smul (hq : IsQuotientCoveringMap q Γ) {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] [Nonempty A] {k k' : A → E} (hk : Continuous k) (hk' : Continuous k')
    (h : ∀ a, q (k a) = q (k' a)) : ∃ γ : Γ, ∀ a, k' a = γ • k a := by
  have := hq.toContinuousConstSMul
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.1 (h a₀).symm
  exact ⟨γ, congrFun (hq.isCoveringMap.eq_of_comp_eq hk' (hk.const_smul γ)
    (funext fun a => (h a).symm.trans (hq.map_smul γ).symm) a₀ hγ.symm)⟩

/-- The directed lift of an annulus: the height does not fall along it. -/
theorem exists_directed_lift (hq : IsQuotientCoveringMap q Γ) {h : E → ℝ} {v : Γ → ℝ}
    (hv : ∀ γ x, h (γ • x) = h x + v γ) {κ : unitInterval × Circle → S} (hκ : Continuous κ) :
    ∃ (ι : Circle ≃ₜ Circle) (k : unitInterval × ℝ → E) (c : Γ), Continuous k ∧
      (∀ r x, q (k (r, x)) = κ (r, ι (Circle.exp x))) ∧
      (∀ r x, k (r, x + 2 * π) = c • k (r, x)) ∧ 0 ≤ v c := by
  obtain ⟨k, hk, hqk⟩ := exists_lift_strip hq.isCoveringMap hq.surjective
    (f := fun z => κ (z.1, Circle.exp z.2)) (by fun_prop)
  obtain ⟨c, hc⟩ := exists_forall_eq_smul hq hk (k' := fun z => k (z.1, z.2 + 2 * π)) (by fun_prop)
    fun z => by rw [hqk, hqk, Circle.periodic_exp]
  by_cases h0 : 0 ≤ v c
  · exact ⟨.refl _, k, c, hk, fun r x => hqk (r, x), fun r x => hc (r, x), h0⟩
  · refine ⟨.inv _, fun z => k (z.1, -z.2), c⁻¹, by fun_prop, fun r x => ?_, fun r x => ?_, ?_⟩
    · rw [hqk, Circle.exp_neg]
      rfl
    · have h1 := hc (r, -(x + 2 * π))
      rw [← inv_smul_eq_iff] at h1
      simpa using h1.symm
    · have h1 := hv c⁻¹ (c • k (0, 0))
      rw [inv_smul_smul, hv c] at h1
      linarith


/-- **One collar.**  The map `f` of a collar is joined to a map along which the height does not fall
behind the rims. -/
theorem exists_collar_map (hq : IsQuotientCoveringMap q Γ) {h : E → ℝ} {v : Γ → ℝ}
    (hv : ∀ γ x, h (γ • x) = h x + v γ) {P : E → E} (hP : Continuous P)
    (hPΓ : ∀ (γ : Γ) x, P (γ • x) = γ • P x) {κ : unitInterval × Circle → S}
    {k k' : unitInterval × ℝ → E} (hk : Continuous k) (hk' : Continuous k') {c c' : Γ}
    (hc : ∀ r x, k (r, x + 2 * π) = c • k (r, x))
    (hc' : ∀ r x, k' (r, x + 2 * π) = c' • k' (r, x)) (hw : 0 ≤ v c) (hw' : 0 ≤ v c')
    (hqk' : ∀ r x, q (k' (r, x)) = κ (r, Circle.exp x))
    {f : unitInterval × Circle ≃ₜ unitInterval × Circle} {τ : unitInterval ≃ₜ unitInterval}
    (hf : ∀ z, (f z).1 = τ z.1) (hPf : ∀ r x, q (P (k (r, x))) = κ (f (r, Circle.exp x))) :
    ∃ (m : unitInterval × (unitInterval × Circle) → unitInterval × Circle)
      (L K : unitInterval × ℝ → ℝ) (g : Γ), Continuous m ∧ Continuous L ∧ Continuous K ∧
      (∀ t, Bijective fun z => m (t, z)) ∧ (∀ z, m (0, z) = f z) ∧ (∀ t z, (m (t, z)).1 = τ z.1) ∧
      (∀ t z, z.1 ∉ Ioo (0 : unitInterval) 1 → m (t, z) = f z) ∧
      (∀ (t : unitInterval) r x, (m (t, (r, Circle.exp x))).2 =
        Circle.exp ((1 - (t : ℝ)) * L (r, x) + t * K (r, x))) ∧
      (∀ r x, P (k (r, x)) = g • k' (τ r, L (r, x))) ∧ (v c = 0 → v c' = 0) ∧
      (v c ≠ 0 → ∀ r e x x', IsNearEnd r e → x' ≤ x → K (e, x') ≤ K (r, x)) := by
  obtain ⟨L, hL, hLf⟩ := exists_lift_strip Circle.isCoveringMap_exp Circle.exp_surjective
    (f := fun z => (f (z.1, Circle.exp z.2)).2) (by fun_prop)
  have hfL : ∀ r x, f (r, Circle.exp x) = (τ r, Circle.exp (L (r, x))) := fun r x =>
    Prod.ext (hf _) (hLf (r, x)).symm
  obtain ⟨g, hg⟩ := exists_forall_eq_smul hq (k := fun z => k' (τ z.1, L z))
    (k' := fun z => P (k z)) (by fun_prop) (by fun_prop) fun z => by
      rw [hqk', ← hfL]
      exact (hPf z.1 z.2).symm
  -- the degree
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, ∀ r x, L (r, x + 2 * π) = L (r, x) + δ * (2 * π) := by
    have h1 : ∀ z : unitInterval × ℝ,
        Circle.exp (L (z.1, z.2 + 2 * π)) = Circle.exp (L z) := fun z => by
      rw [hLf, hLf, Circle.periodic_exp]
    obtain ⟨δ, hδ⟩ := Circle.exp_eq_exp.1 (h1 (0, 0))
    refine ⟨δ, fun r x => congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun z : unitInterval × ℝ => L (z.1, z.2 + 2 * π)) (g₂ := fun z => L z + δ * (2 * π))
      (by fun_prop) (by fun_prop) (funext fun z => ?_) (0, 0) hδ) (r, x)⟩
    simp only [comp_apply]
    rw [h1, Circle.exp_eq_exp]
    exact ⟨-δ, by push_cast; ring⟩
  have hwδ : v c = δ * v c' := by
    have h1 := hv c (P (k (0, 0)))
    rw [← hPΓ, ← hc, hg (0, 0 + 2 * π), hg (0, 0), hv, hv, hδ] at h1
    have h2 : Periodic (fun x => h (k' (τ 0, x)) - v c' / (2 * π) * x) (2 * π) := fun x => by
      simp only [hc', hv]
      field_simp
      ring
    have h3 := h2.int_mul δ (L (0, 0))
    have h5 : v c' / (2 * π) * (L (0, 0) + δ * (2 * π)) =
        v c' / (2 * π) * L (0, 0) + δ * v c' := by
      field_simp
    simp only at h1 h3
    rw [h5] at h3
    linarith
  have hinj : ∀ r x y, Circle.exp (L (r, x)) = Circle.exp (L (r, y)) →
      Circle.exp x = Circle.exp y := fun r x y hxy =>
    (Prod.mk.inj (f.injective (by rw [hfL, hfL, hxy] :
      f (r, Circle.exp x) = f (r, Circle.exp y)))).2
  have hδ1 : δ = 1 ∨ δ = -1 := Circle.eq_one_or_neg_one_of_injective (F := fun x => L (0, x))
    (by fun_prop) (hδ 0) (hinj 0)
  by_cases h0 : v c = 0
  · refine ⟨fun z => f z.2, L, L, g, by fun_prop, hL, hL, fun _ => f.bijective, fun _ => rfl,
      fun _ => hf, fun _ _ _ => rfl, fun t r x => ?_, fun r x => hg (r, x), fun _ => ?_,
      fun h => absurd h0 h⟩
    · simp only [hfL, ← add_mul, sub_add_cancel, one_mul]
    · rcases hδ1 with rfl | rfl <;> simpa [h0, eq_comm] using hwδ
  · obtain rfl : δ = 1 := hδ1.resolve_right fun h => h0 <| by
      rw [h] at hwδ
      push_cast at hwδ
      linarith
    have hper : ∀ r x, L (r, x + 2 * π) = L (r, x) + 2 * π := fun r x => by
      rw [hδ, Int.cast_one, one_mul]
    have hmono : ∀ r, StrictMono fun x => L (r, x) := fun r =>
      Circle.strictMono_of_injective (by fun_prop) (hper r) (hinj r)
    obtain ⟨K, hK, hKp, hKm, hKL, hgrow⟩ := exists_turn hL hper hmono
    obtain ⟨H, hH, hH1⟩ := Circle.exists_homeomorph_prod (P := unitInterval × unitInterval)
      (K := fun z => (1 - (z.1.1 : ℝ)) * L (z.1.2, z.2) + z.1.1 * K (z.1.2, z.2)) (by fun_prop)
      (fun p x => by simp only [hper, hKp]; ring) fun p x y hxy => by
        have h1 := hmono p.2 hxy
        have h2 := hKm p.2 hxy
        simp only at h1 h2 ⊢
        rcases eq_or_lt_of_le p.1.2.1 with h3 | h3
        · rw [← h3]
          linarith
        · nlinarith [p.1.2.2]
    have hHf : ∀ (t : unitInterval) z, (t = 0 ∨ z.1 ∉ Ioo (0 : unitInterval) 1) →
        (τ z.1, (H ((t, z.1), z.2)).2) = f z := by
      rintro t ⟨r, z⟩ ht
      obtain ⟨x, rfl⟩ := Circle.exp_surjective z
      simp only [hH, hfL]
      rcases ht with rfl | hr
      · simp
      · rw [hKL r hr, ← add_mul, sub_add_cancel, one_mul]
    refine ⟨fun z => (τ z.2.1, (H ((z.1, z.2.1), z.2.2)).2), L, K, g, by fun_prop, hL, hK,
      fun t => ⟨fun z w hzw => ?_, fun w => ?_⟩, fun z => hHf 0 z (.inl rfl), fun _ _ => rfl,
      fun t z hz => hHf t z (.inr hz), fun t r x => by simp [hH], fun r x => hg (r, x),
      fun h => absurd h h0, fun _ => hgrow⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hzw
      have h3 := τ.injective h1
      have h4 : H ((t, z.1), z.2) = H ((t, w.1), w.2) :=
        Prod.ext (by rw [hH1, hH1, h3]) h2
      exact Prod.ext h3 (Prod.mk.inj (H.injective h4)).2
    · have h1 := hH1 (H.symm ((t, τ.symm w.1), w.2))
      rw [H.apply_symm_apply] at h1
      have h2 : ((t, τ.symm w.1), (H.symm ((t, τ.symm w.1), w.2)).2) =
          H.symm ((t, τ.symm w.1), w.2) := Prod.ext h1 rfl
      exact ⟨(τ.symm w.1, (H.symm ((t, τ.symm w.1), w.2)).2), by simp [h2]⟩

/-- Maps of the collars that agree with a map `g` on the rims are glued to `g`. -/
theorem IsCollarFamily.exists_glue [T2Space S] [Finite J] (hκ : IsCollarFamily κ) {T W : Type*}
    [TopologicalSpace T] [TopologicalSpace W] {g : T × S → W} (hg : Continuous g)
    {m : J → T × (unitInterval × Circle) → W} (hm : ∀ j, Continuous (m j))
    (hrim : ∀ j t z, z.1 ∉ Ioo (0 : unitInterval) 1 → m j (t, z) = g (t, κ j z)) :
    ∃ F : T × S → W, Continuous F ∧ (∀ j t z, F (t, κ j z) = m j (t, z)) ∧
      ∀ t x, (∀ j, x ∉ κ j '' (Ioo 0 1 ×ˢ univ)) → F (t, x) = g (t, x) := by
  classical
  let F : T × S → W := fun q =>
    if h : ∃ jz : J × (unitInterval × Circle), κ jz.1 jz.2 = q.2 then
      m h.choose.1 (q.1, h.choose.2) else g q
  have hF : ∀ j t z, F (t, κ j z) = m j (t, z) := fun j t z => by
    have h : ∃ jz : J × (unitInterval × Circle), κ jz.1 jz.2 = κ j z := ⟨(j, z), rfl⟩
    have h1 : h.choose = (j, z) := hκ.injective h.choose_spec
    simp only [F, dif_pos h, h1]
  have hFg : ∀ t x, (∀ j, x ∉ κ j '' (Ioo 0 1 ×ˢ univ)) → F (t, x) = g (t, x) := fun t x hx => by
    by_cases h : ∃ jz : J × (unitInterval × Circle), κ jz.1 jz.2 = x
    · obtain ⟨⟨j, z⟩, rfl⟩ := h
      rw [hF]
      exact hrim j t z fun hz => hx j ⟨z, ⟨hz, mem_univ _⟩, rfl⟩
    · exact dif_neg h
  refine ⟨F, ?_, hF, hFg⟩
  let s : Option J → Set (T × S) := fun o =>
    o.elim (univ ×ˢ ⋂ j, (κ j '' (Ioo 0 1 ×ˢ univ))ᶜ) fun j => univ ×ˢ range (κ j)
  refine (locallyFinite_of_finite s).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
    by_cases h : ∃ j, q.2 ∈ range (κ j)
    · obtain ⟨j, hj⟩ := h
      exact ⟨some j, mem_univ _, hj⟩
    · exact ⟨none, mem_univ _, mem_iInter.2 fun j hj => h ⟨j, image_subset_range _ _ hj⟩⟩
  · rintro (_ | j)
    · exact isClosed_univ.prod (isClosed_iInter fun j => (hκ.isOpen j).isClosed_compl)
    · exact isClosed_univ.prod (isCompact_range (hκ.continuous j)).isClosed
  · rintro (_ | j)
    · exact hg.continuousOn.congr fun q hq => hFg q.1 q.2 fun j hj => mem_iInter.1 hq.2 j hj
    · have he := (hκ.isClosedEmbedding j).isEmbedding
      let u : range (κ j) ≃ₜ unitInterval × Circle := he.toHomeomorph.symm
      have h1 : ∀ q : s (some j), F q = m j (q.1.1, u ⟨q.1.2, q.2.2⟩) := fun q => by
        rw [← hF]
        exact congrArg F (Prod.ext rfl (congrArg Subtype.val
          (he.toHomeomorph.apply_symm_apply ⟨q.1.2, q.2.2⟩)).symm)
      exact continuousOn_iff_continuous_domRestrict.2 <|
        Continuous.congr (by fun_prop) fun q => (h1 q).symm

/-- A function on the strip that rises by `w` in each period is linear up to a bounded error. -/
theorem exists_forall_abs_sub_le {f : unitInterval × ℝ → ℝ} (hf : Continuous f) {w : ℝ}
    (hw : ∀ r x, f (r, x + 2 * π) = f (r, x) + w) :
    ∃ M, ∀ r x, |f (r, x) - w / (2 * π) * x| ≤ M := by
  have hg : Continuous fun z : unitInterval × ℝ => f z - w / (2 * π) * z.2 := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    ).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun r x => ?_⟩
  have hper : Periodic (fun x => f (r, x) - w / (2 * π) * x) (2 * π) := fun x => by
    simp only [hw]
    field_simp
    ring
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ two_pi_pos x
  rw [hxy]
  exact hM (r, y) ⟨mem_univ _, hy.1, hy.2.le⟩


omit [TopologicalSpace S] in
/-- A bijection that permutes sets keeps the points off them. -/
theorem forall_notMem_apply_iff {p : S → S} (hp : Injective p) {σ : Equiv.Perm J} {U : J → Set S}
    (hU : ∀ j, p '' U j = U (σ j)) (x : S) : (∀ j, p x ∉ U j) ↔ ∀ j, x ∉ U j :=
  (σ.forall_congr_right (q := fun j => p x ∉ U j)).symm.trans
    (forall_congr' fun j => by rw [← hU, hp.mem_set_image])

/-- A homeomorphism that permutes the collars is changed inside the collars by given isotopies of
the annulus. -/
theorem IsCollarFamily.exists_isotopy [T2Space S] [CompactSpace S] [Finite J]
    (hκ : IsCollarFamily κ) (p : S ≃ₜ S) {σ : Equiv.Perm J}
    (hp : ∀ j, p '' (κ j '' (Ioo 0 1 ×ˢ univ)) = κ (σ j) '' (Ioo 0 1 ×ˢ univ))
    {m : J → unitInterval × (unitInterval × Circle) → unitInterval × Circle}
    (hm : ∀ j, Continuous (m j)) (hbij : ∀ j t, Bijective fun z => m j (t, z))
    (hm0 : ∀ j z, p (κ j z) = κ (σ j) (m j (0, z)))
    (hrim : ∀ j t z, z.1 ∉ Ioo (0 : unitInterval) 1 → m j (t, z) = m j (0, z))
    (hint : ∀ j t z, z.1 ∈ Ioo (0 : unitInterval) 1 → (m j (t, z)).1 ∈ Ioo (0 : unitInterval) 1) :
    ∃ G : unitInterval → S ≃ₜ S, Continuous (fun z : unitInterval × S => G z.1 z.2) ∧ G 0 = p ∧
      (∀ t x, (∀ j, x ∉ κ j '' (Ioo 0 1 ×ˢ univ)) → G t x = p x) ∧
      ∀ j t z, G t (κ j z) = κ (σ j) (m j (t, z)) := by
  obtain ⟨G, hG, hGκ, hGp⟩ := hκ.exists_glue (T := unitInterval) (g := fun z => p z.2)
    (by fun_prop) (m := fun j z => κ (σ j) (m j z)) (fun j => (hκ.continuous _).comp (hm j))
    fun j t z hz => by rw [hrim j t z hz, hm0]
  -- the points off the collars
  have hoff := forall_notMem_apply_iff p.injective hp
  have hb : ∀ t, Bijective fun x => G (t, x) := fun t => by
    have hne : ∀ x y, (∀ j, x ∉ κ j '' (Ioo 0 1 ×ˢ univ)) →
        (¬∀ j, y ∉ κ j '' (Ioo 0 1 ×ˢ univ)) → G (t, x) ≠ G (t, y) := fun x y hx hy hxy => by
      push Not at hy
      obtain ⟨j, z, hz, rfl⟩ := hy
      rw [hGp _ _ hx, hGκ] at hxy
      exact (hoff x).2 hx (σ j) (hxy ▸ hκ.apply_mem_iff.2 (hint j t z hz.1))
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : ∀ j, x ∉ κ j '' (Ioo 0 1 ×ˢ univ) <;>
        by_cases hy : ∀ j, y ∉ κ j '' (Ioo 0 1 ×ˢ univ)
      · simp only [hGp _ _ hx, hGp _ _ hy] at hxy
        exact p.injective hxy
      · exact absurd hxy (hne x y hx hy)
      · exact absurd hxy.symm (hne y x hy hx)
      · push Not at hx hy
        obtain ⟨i, z, -, rfl⟩ := hx
        obtain ⟨j, w, -, rfl⟩ := hy
        simp only [hGκ] at hxy
        obtain ⟨h2, h3⟩ := Prod.mk.inj (@hκ.injective (σ i, m i (t, z)) (σ j, m j (t, w)) hxy)
        obtain rfl := σ.injective h2
        rw [(hbij i t).1 h3]
    · by_cases hy : ∀ j, y ∉ κ j '' (Ioo 0 1 ×ˢ univ)
      · refine ⟨p.symm y, ?_⟩
        simp only
        rw [hGp _ _ ((hoff _).1 (by simpa using hy)), p.apply_symm_apply]
      · push Not at hy
        obtain ⟨i, w, -, rfl⟩ := hy
        obtain ⟨z, rfl⟩ := (hbij (σ.symm i) t).2 w
        exact ⟨κ (σ.symm i) z, by simp [hGκ]⟩
  have hc : ∀ t, Continuous fun x => G (t, x) := fun t => by fun_prop
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ (hb t)) (hc t), hG,
    Homeomorph.ext fun x => ?_, hGp, fun j t z => hGκ j t z⟩
  by_cases h : ∃ j z, κ j z = x
  · obtain ⟨j, z, rfl⟩ := h
    exact (hGκ j 0 z).trans (hm0 j z).symm
  · exact hGp 0 x fun j hj => h ⟨j, hj.choose, hj.choose_spec.2⟩

/-- The growth along directed collars. -/
theorem IsCollarFamily.exists_growth_of_directed [T2Space S] [CompactSpace S] [Finite J]
    (hκ : IsCollarFamily κ) (hq : IsQuotientCoveringMap q Γ) (p : S ≃ₜ S) {σ : Equiv.Perm J}
    {τ : J → unitInterval ≃ₜ unitInterval}
    (hτ : ∀ j, τ j = .refl _ ∨ τ j = unitInterval.symmHomeomorph)
    {f : J → unitInterval × Circle ≃ₜ unitInterval × Circle}
    (hf : ∀ j z, p (κ j z) = κ (σ j) (f j z)) (hfτ : ∀ j z, (f j z).1 = τ j z.1)
    {P : E ≃ₜ E} (hP : P ∈ equivariantHomeo Γ E) (hPq : ∀ x, q (P x) = p (q x))
    {h : E → ℝ} (hh : Continuous h) {v : Γ → ℝ} (hv : ∀ γ x, h (γ • x) = h x + v γ)
    {k : J → unitInterval × ℝ → E} {c : J → Γ}
    (hk : ∀ j, Continuous (k j)) (hqk : ∀ j r x, q (k j (r, x)) = κ j (r, Circle.exp x))
    (hc : ∀ j r x, k j (r, x + 2 * π) = c j • k j (r, x)) (hw : ∀ j, 0 ≤ v (c j)) :
    ∃ (p' : S ≃ₜ S) (P' : E ≃ₜ E), IsotopicThrough ⊤ p p' ∧
      IsotopicThrough (equivariantHomeo Γ E) P P' ∧ (∀ x, q (P' x) = p' (q x)) ∧
      ∃ C, ∀ x, ∃ x₀, (∀ j, q x₀ ∉ κ j '' (Ioo 0 1 ×ˢ univ)) ∧ h x ≤ h x₀ + C ∧
        ∀ n, h (P^[n] x₀) ≤ h (P'^[n] x) + C := by
  have := hq.toContinuousConstSMul
  have hcov := hq.isCoveringMap
  have hτo : ∀ j r, r ∈ Ioo (0 : unitInterval) 1 ↔ τ j r ∈ Ioo (0 : unitInterval) 1 := fun j r => by
    rcases hτ j with h | h <;> rw [h]
    · rfl
    · rw [← not_iff_not, notMem_Ioo_iff, notMem_Ioo_iff]
      simp [or_comm]
  have hτe : ∀ j r e, IsNearEnd r e → IsNearEnd (τ j r) (τ j e) := fun j r e h1 => by
    rcases hτ j with h | h <;> rw [h]
    exacts [h1, h1.symm]
  have hp : ∀ j, p '' (κ j '' (Ioo 0 1 ×ˢ univ)) = κ (σ j) '' (Ioo 0 1 ×ˢ univ) := fun j => by
    have h1 : f j '' (Ioo 0 1 ×ˢ univ) = Ioo 0 1 ×ˢ univ := by
      ext w
      obtain ⟨z, rfl⟩ := (f j).surjective w
      rw [(f j).injective.mem_set_image, mem_prod, mem_prod, hfτ, ← hτo]
      exact Iff.rfl
    conv_rhs => rw [← h1, image_image]
    rw [image_image]
    exact image_congr fun z _ => hf j z
  choose m L K g hm hL hK hbij hm0 hmτ hrim hmL hPk hw0 hgrow using fun j =>
    exists_collar_map hq hv P.continuous hP (hk j) (hk (σ j)) (hc j) (hc (σ j)) (hw j) (hw (σ j))
      (hqk (σ j)) (hfτ j) fun r x => by rw [hPq, hqk, hf]
  obtain ⟨G, hG, hG0, hGp, hGκ⟩ := hκ.exists_isotopy p hp hm hbij (fun j z => by rw [hf, hm0])
    (fun j t z hz => by rw [hrim j t z hz, hm0]) fun j t z hz => by rwa [hmτ, ← hτo]
  obtain ⟨F, hF, hF0, hFΓ, hFq⟩ := exists_lift_isotopy hq hG hP fun x => by rw [hPq, hG0]
  -- lifts are determined by their start
  have huniq : ∀ (x : E) (a : unitInterval → E), Continuous a → (∀ t, q (a t) = G t (q x)) →
      a 0 = P x → ∀ t, F t x = a t := fun x a ha hqa h0 =>
    congrFun (hcov.eq_of_comp_eq (hF.comp (.prodMk_left x)) ha
      (funext fun t => (hFq t x).trans (hqa t).symm) 0 (by simp [hF0, h0]))
  have hFk : ∀ j r x, F 1 (k j (r, x)) = g j • k (σ j) (τ j r, K j (r, x)) := fun j r x => by
    have h1 := huniq (k j (r, x)) (fun t => g j • k (σ j)
      (τ j r, (1 - (t : ℝ)) * L j (r, x) + t * K j (r, x))) (by fun_prop)
      (fun t => by
        rw [hq.map_smul, hqk, hqk, hGκ]
        exact congrArg _ (Prod.ext (hmτ j t (r, Circle.exp x)).symm (hmL j t r x).symm))
      (by simp [hPk]) 1
    simpa using h1
  refine ⟨G 1, F 1, Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hG⟩, fun x => by simp [hG0],
    fun x => rfl, fun t => ⟨G t, Subgroup.mem_top _, fun x => rfl⟩⟩,
    Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hF⟩, fun x => by simp [hF0], fun x => rfl,
      fun t => ⟨F t, hFΓ t, fun x => rfl⟩⟩, hFq 1, ?_⟩
  -- heights along the strips
  choose M hM using fun j => exists_forall_abs_sub_le (hh.comp (hk j)) (w := v (c j)) fun r x => by
    simp [hc, hv]
  obtain ⟨C, hC⟩ : ∃ C, ∀ j, M j ≤ C :=
    (finite_range M).bddAbove.imp fun C hC j => hC (mem_range_self j)
  -- two points of one strip, the second behind the first
  let R : E → E → Prop := fun x x₀ => ∃ (j : J) (γ : Γ) (r e : unitInterval) (y y' : ℝ),
    x = γ • k j (r, y) ∧ x₀ = γ • k j (e, y') ∧ (v (c j) = 0 ∨ IsNearEnd r e ∧ y' ≤ y)
  have hR : ∀ x x₀, R x x₀ → R (F 1 x) (F 1 x₀) := by
    rintro x x₀ ⟨j, γ, r, e, y, y', rfl, rfl, h1⟩
    refine ⟨σ j, γ * g j, _, _, _, _, by rw [hFΓ 1, hFk, mul_smul],
      by rw [hFΓ 1, hFk, mul_smul], ?_⟩
    by_cases h0 : v (c j) = 0
    · exact .inl (hw0 j h0)
    · obtain ⟨h2, h3⟩ := h1.resolve_left h0
      exact .inr ⟨hτe j r e h2, hgrow j h0 r e y y' h2 h3⟩
  have hRh : ∀ x x₀, R x x₀ → h x₀ ≤ h x + 2 * C := by
    rintro x x₀ ⟨j, γ, r, e, y, y', rfl, rfl, h1⟩
    have h2 := abs_le.1 (hM j r y)
    have h3 := abs_le.1 (hM j e y')
    have h4 : v (c j) / (2 * π) * y' ≤ v (c j) / (2 * π) * y := by
      rcases h1 with h1 | h1
      · simp [h1]
      · exact mul_le_mul_of_nonneg_left h1.2 (div_nonneg (hw j) two_pi_pos.le)
    simp only [comp_apply] at h2 h3
    rw [hv, hv]
    linarith [hC j]
  have hiter : ∀ x₀, (∀ j, q x₀ ∉ κ j '' (Ioo 0 1 ×ˢ univ)) → ∀ n,
      (F 1)^[n] x₀ = P^[n] x₀ := fun x₀ hx₀ n => by
    induction n generalizing x₀ with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply, iterate_succ_apply, huniq x₀ (fun _ => P x₀) continuous_const
        (fun t => by rw [hGp _ _ hx₀, hPq]) rfl]
      exact ih _ fun j => by
        rw [hPq]
        exact (forall_notMem_apply_iff p.injective hp _).2 hx₀ j
  refine ⟨max (2 * C) 0, fun x => ?_⟩
  by_cases hx : ∀ j, q x ∉ κ j '' (Ioo 0 1 ×ˢ univ)
  · refine ⟨x, hx, by simp, fun n => ?_⟩
    rw [hiter x hx]
    simp
  · push Not at hx
    obtain ⟨j, ⟨r, z⟩, -, hz⟩ := hx
    obtain ⟨y, rfl⟩ := Circle.exp_surjective z
    rw [← hqk] at hz
    obtain ⟨γ, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 hz.symm
    obtain ⟨e, he, hre⟩ : ∃ e : unitInterval, e ∉ Ioo (0 : unitInterval) 1 ∧ IsNearEnd r e := by
      rcases le_total (r : ℝ) (1 / 2) with h | h
      · exact ⟨0, notMem_Ioo_iff.2 (.inl rfl), .inl ⟨rfl, h⟩⟩
      · exact ⟨1, notMem_Ioo_iff.2 (.inr rfl), .inr ⟨rfl, h⟩⟩
    have h1 : ∀ i, q (γ • k j (e, y)) ∉ κ i '' (Ioo 0 1 ×ˢ univ) := by
      rintro i ⟨w, hw, hwz⟩
      rw [hq.map_smul, hqk] at hwz
      obtain ⟨-, h2⟩ := Prod.mk.inj (@hκ.injective (i, w) (j, (e, Circle.exp y)) hwz)
      exact he (by simpa [h2] using hw.1)
    refine ⟨γ • k j (e, y), h1, ?_, fun n => ?_⟩
    · have h2 := abs_le.1 (hM j r y)
      have h3 := abs_le.1 (hM j e y)
      simp only [comp_apply] at h2 h3
      simp only [hv]
      linarith [hC j, le_max_left (2 * C) 0]
    · rw [← hiter _ h1]
      have h2 : R ((F 1)^[n] (γ • k j (r, y)))
          ((F 1)^[n] (γ • k j (e, y))) := by
        induction n with
        | zero => exact ⟨j, γ, r, e, y, y, rfl, rfl, .inr ⟨hre, le_rfl⟩⟩
        | succ n ih =>
          rw [iterate_succ_apply', iterate_succ_apply']
          exact hR _ _ ih
      linarith [hRh _ _ h2, le_max_left (2 * C) 0]

/-- **Growth along collars.**  Let `p` permute disjoint collars of a compact space and their level
circles, let `P` be its lift to a covering, and `h` a height on the covering.  After an isotopy of
`p` inside the collars no point of the covering falls behind all points off the collars. -/
theorem IsCollarFamily.exists_growth [T2Space S] [CompactSpace S] [Finite J]
    (hκ : IsCollarFamily κ) (hq : IsQuotientCoveringMap q Γ) (p : S ≃ₜ S) {σ : Equiv.Perm J}
    {τ : J → unitInterval ≃ₜ unitInterval}
    (hτ : ∀ j, τ j = .refl _ ∨ τ j = unitInterval.symmHomeomorph)
    (hp : ∀ j r, p '' (κ j '' ({r} ×ˢ univ)) = κ (σ j) '' ({τ j r} ×ˢ univ))
    {P : E ≃ₜ E} (hP : P ∈ equivariantHomeo Γ E) (hPq : ∀ x, q (P x) = p (q x))
    {h : E → ℝ} (hh : Continuous h) {v : Γ → ℝ} (hv : ∀ γ x, h (γ • x) = h x + v γ) :
    ∃ (p' : S ≃ₜ S) (P' : E ≃ₜ E), IsotopicThrough ⊤ p p' ∧
      IsotopicThrough (equivariantHomeo Γ E) P P' ∧ (∀ x, q (P' x) = p' (q x)) ∧
      ∃ C, ∀ x, ∃ x₀, (∀ j, q x₀ ∉ κ j '' (Ioo 0 1 ×ˢ univ)) ∧ h x ≤ h x₀ + C ∧
        ∀ n, h (P^[n] x₀) ≤ h (P'^[n] x) + C := by
  choose ι k c hk hqk hc hw using fun j => exists_directed_lift hq hv (hκ.continuous j)
  have hU : ∀ j (A : Set unitInterval),
      (fun z : unitInterval × Circle => κ j (z.1, ι j z.2)) '' (A ×ˢ univ) =
        κ j '' (A ×ˢ univ) := fun j A => by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z.1, ι j z.2), ⟨hz.1, mem_univ _⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z.1, (ι j).symm z.2), ⟨hz.1, mem_univ _⟩, by simp⟩
  have hκ' : IsCollarFamily fun j (z : unitInterval × Circle) => κ j (z.1, ι j z.2) :=
    ⟨fun j => (hκ.continuous j).comp (by fun_prop), fun ⟨i, z⟩ ⟨j, w⟩ h => by
      obtain ⟨rfl, h1⟩ := Prod.mk.inj (@hκ.injective (i, (z.1, ι i z.2)) (j, (w.1, ι j w.2)) h)
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      exact Prod.ext rfl (Prod.ext h2 ((ι i).injective h3)), fun j => hU j _ ▸ hκ.isOpen j⟩
  choose f hf hfτ using fun j => hκ'.exists_homeomorph p (i := σ j) (j := j) (τ := τ j) fun r => by
    simpa only [hU] using hp j r
  simpa only [hU] using hκ'.exists_growth_of_directed hq p hτ hf hfτ hP hPq hh hv hk hqk hc hw

end FurtherTheorems.FibredClass
