/-
The classes of rings round discs of a closed surface.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.HeightChange
import Canon.Lemmas.FurtherNotions.ColouredCylinder.LinkLift
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneSystem
import Canon.Lemmas.FurtherNotions.MarkedPoints.PointClass
import Canon.Lemmas.Skein.AlgebraMap

/-!
# Rings round discs of a closed surface

Over the boundary circle of a disc in a closed surface `S` stands a vertical band, a ring, at any
heights.  In the skein algebra of `S` its class is the scalar `-A² - A⁻²`, and a system of rings
over disjoint circles has the product of these scalars.

## Main results

* `FurtherNotions.MarkedPoints.exists_mk_eq_of_lt`: a vertical band can be moved to other heights.
* `FurtherNotions.MarkedPoints.mk_ring_eq`: the class of one ring.
* `FurtherNotions.MarkedPoints.mk_rings_eq`: the class of a system of rings.
-/

open Set Function Metric
open scoped Manifold ContDiff
open QuantumRep Skein

noncomputable section

namespace FurtherNotions.MarkedPoints

section Heights

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)

/-- A vertical band can be moved to the heights `[-1, 1]`. -/
theorem exists_mk_eq_of_lt {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {C : Set F} {a b : ℝ}
    (hab : a < b) (hK : (K : Set (F × ℝ)) = C ×ˢ Icc a b) :
    ∃ K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (K' : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧
      SkeinModule.mk (thickenedOrientation o) ℂ A K' =
        SkeinModule.mk (thickenedOrientation o) ℂ A K := by
  have hba : 0 < b - a := sub_pos.2 hab
  set s := 2 / (b - a) with hs
  have hs0 : 0 < s := by positivity
  let G : ℝ → F × ℝ → F × ℝ := fun u q => (q.1, (1 - u + u * s) * q.2 + u * (-1 - s * a))
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × F × ℝ => G p.1 p.2 := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1 + p.1 * s) * p.2 + p.1 * (-1 - s * a) := by fun_prop
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (h.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  have hslope : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + u * s := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · norm_num
    · linarith [hu.2, mul_pos h hs0]
  have hGi : ∀ u ∈ Icc (0 : ℝ) 1, Injective (G u) := fun u hu q q' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (mul_left_cancel₀ (hslope u hu).ne' (add_right_cancel h2))
  have hGo : ∀ u ∈ Icc (0 : ℝ) 1,
      (thickenedOrientation o).Preserves (thickenedOrientation o) (G u) := fun u hu q => by
    have h : ContDiff ℝ ∞ fun t : ℝ => (1 - u + u * s) * t + u * (-1 - s * a) := by fun_prop
    refine ColouredCylinder.preservesAt_heightChange o
      ((h.contMDiff.comp contMDiff_snd).mdifferentiable (by simp) q) ?_ (hslope u hu)
    simpa using ((hasDerivAt_id q.2).const_mul (1 - u + u * s)).add_const (u * (-1 - s * a))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (G 1) :=
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  have hG0 : G 0 = id := funext fun q => Prod.ext rfl (by simp [G])
  refine ⟨K.map (G 1), ?_, ?_⟩
  · have h2 : G 1 = Prod.map id fun t => s * t + (-1 - s * a) :=
      funext fun q => Prod.ext rfl (by simp [G])
    rw [FramedLink.coe_map hG1 (hGi 1 h1) (hGo 1 h1), hK, h2, prodMap_image_prod, image_id,
      image_affine_Icc' hs0]
    congr 2
    · ring
    · rw [hs]
      field_simp
      ring
  · rw [← SkeinModule.map_mk hG1 (hGi 1 h1) (hGo 1 h1), ← SkeinModule.map_eq_of_family hGs hGi hGo,
      hG0, SkeinModule.map_id]
    rfl

end Heights

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ)

/-- **A ring round a disc** of a closed surface has the class of a trivial loop. -/
theorem mk_ring_eq {g : ℕ} (hS : Surface.IsOfType S g 0 0) {e : ℂ → S}
    (he : ContinuousOn e (closedBall 0 1)) (hei : InjOn e (closedBall 0 1))
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {a b : ℝ} (hab : a < b)
    (hK : (K : Set (S × ℝ)) = (e '' sphere 0 1) ×ˢ Icc a b) :
    SkeinModule.mk (thickenedOrientation o) ℂ A K =
      -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • SkeinModule.mk (thickenedOrientation o) ℂ A ∅ := by
  obtain ⟨K', hK', hKK⟩ := exists_mk_eq_of_lt o A hab hK
  obtain ⟨i, hi, hii, hi0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) (e 0)
  -- a round disc with the same centre
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let σ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => (3 / 2 : ℝ) • ι z
  have hσ : Continuous σ := by fun_prop
  have he' : (i ∘ σ) '' sphere 0 1 = i '' sphere 0 (3 / 2) := by
    rw [image_comp]
    refine congrArg _ (Subset.antisymm ?_ fun x hx => ⟨ι.symm ((2 / 3 : ℝ) • x), ?_, ?_⟩)
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_smul, ι.norm_map, hz]
      norm_num
    · rw [mem_sphere_zero_iff_norm] at hx ⊢
      rw [ι.symm.norm_map, norm_smul, hx]
      norm_num
    · show (3 / 2 : ℝ) • ι (ι.symm ((2 / 3 : ℝ) • x)) = x
      rw [ι.apply_symm_apply, smul_smul]
      norm_num
  have hdisc : ∀ f : ℂ → S, ContinuousOn f (closedBall 0 1) → InjOn f (closedBall 0 1) →
      f 0 = e 0 → IsPointDisc {e 0} (e 0) f := fun f hf hfi h0 => by
    refine ⟨hf, hfi, h0, ?_⟩
    rw [closure_singleton]
    exact inter_eq_right.2 (singleton_subset_iff.2 ⟨0, mem_closedBall_self zero_le_one, h0⟩)
  have hd := hdisc e he hei rfl
  have hd' := hdisc (i ∘ σ) (hi.contMDiff.continuous.comp hσ).continuousOn
    (hii.comp ((smul_right_injective _ (by norm_num : (3 / 2 : ℝ) ≠ 0)).comp ι.injective)).injOn
    (by simp [σ, hi0])
  -- rings round the centre, in the punctured surface
  have hlift : ∀ (f : ℂ → S) (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsPointDisc {e 0} (e 0) f → (L : Set (S × ℝ)) = (f '' sphere 0 1) ×ˢ Icc (-1 : ℝ) 1 →
      ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured {e 0} × ℝ),
        shadow L' = (L : Set (S × ℝ)) := fun f L hf hL => by
    obtain ⟨L', -, hL'⟩ := ColouredCylinder.exists_image_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (f := Prod.map (Subtype.val : punctured {e 0} → S) (id : ℝ → ℝ)) isOpen_univ
      (fun x _ => (Manifold.isLocalDiffeomorph_subtype_val _).prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x)
      (Subtype.val_injective.prodMap injective_id).injOn L (by
        rw [hL]
        rintro q ⟨hq, -⟩
        exact ⟨(⟨q.1, hf.image_sphere_subset hq⟩, q.2), trivial, rfl⟩)
    exact ⟨L', hL'⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (K₁ : Set (S × ℝ)) = (i '' sphere 0 (3 / 2)) ×ˢ Icc (-1 : ℝ) 1 := by
    obtain ⟨m, β, hβ⟩ := SkeinModule.exists_isBandFamily_circle_chart hi.contMDiff
      (fun x => ((hi x).mfderivToContinuousLinearEquiv (by simp)).bijective) hii.injOn
    exact ⟨⟨_, m, β, hβ⟩, rfl⟩
  obtain ⟨L, hL⟩ := hlift e K' hd hK'
  obtain ⟨L₁, hL₁⟩ := hlift (i ∘ σ) K₁ hd' (by rw [hK₁, he'])
  have h := (mk_eq_mk_of_isPointDisc o A hS (finite_singleton (e 0)) hd hd' (hL.trans hK')
    (hL₁.trans (by rw [hK₁, he']))).1
  rw [← hKK, ← SkeinModule.map_prodMap_id_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves (punctured {e 0})) hL.symm, h,
    SkeinModule.map_prodMap_id_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
      (o.restrictOpens_preserves (punctured {e 0})) hL₁.symm]
  have h2 := SkeinModule.mk_ofSet_circle_chart (thickenedOrientation o) ℂ A hi.contMDiff
      (fun x => ((hi x).mfderivToContinuousLinearEquiv (by simp)).bijective) hii.injOn
  rw [← hK₁, FramedLink.ofSet_coe] at h2
  rw [h2, neg_smul, sq, sq]

/-- **A system of rings** over the boundary circles of discs of a closed surface, the circles being
disjoint, has the class of as many trivial loops. -/
theorem mk_rings_eq {g : ℕ} (hS : Surface.IsOfType S g 0 0) {κ : Type*} [Fintype κ]
    {e : κ → ℂ → S} (he : ∀ i, ContinuousOn (e i) (closedBall 0 1))
    (hei : ∀ i, InjOn (e i) (closedBall 0 1))
    (hd : Pairwise fun i j => Disjoint (e i '' sphere 0 1) (e j '' sphere 0 1)) {r : ℝ} (hr : 0 < r)
    {T : κ → Finset ℝ} (hT : ∀ i, (T i : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hL : (L : Set (S × ℝ)) = ⋃ i, (e i '' sphere 0 1) ×ˢ ⋃ t ∈ T i, Icc (t - r) (t + r)) :
    SkeinModule.mk (thickenedOrientation o) ℂ A L =
      (∏ i, (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ (T i).card) •
        SkeinModule.mk (thickenedOrientation o) ℂ A ∅ := by
  classical
  rw [Finset.prod_pow_eq_pow_sum]
  induction hn : ∑ i, (T i).card generalizing T L with
  | zero =>
    have h0 : ∀ i, T i = ∅ := fun i =>
      Finset.card_eq_zero.1 (Finset.sum_eq_zero_iff.1 hn i (Finset.mem_univ i))
    rw [show L = ∅ from FramedLink.ext (by simp [hL, h0]), pow_zero, one_smul]
  | succ n ih =>
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn.trans_ne n.succ_ne_zero)
    have hne : (T i₀).Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hi₀)
    set t₀ := (T i₀).max' hne
    have ht₀ : t₀ ∈ T i₀ := (T i₀).max'_mem hne
    -- the uppermost ring round one of the discs, and the others
    let T' := update T i₀ ((T i₀).erase t₀)
    have hT' : ∀ i t, t ∈ T' i ↔ t ∈ T i ∧ (i = i₀ → t ≠ t₀) := fun i t => by
      by_cases h : i = i₀
      · subst h
        simp [T', and_comm]
      · simp [T', h]
    set R := (e i₀ '' sphere 0 1) ×ˢ Icc (t₀ - r) (t₀ + r)
    set U := ⋃ i, (e i '' sphere 0 1) ×ˢ ⋃ t ∈ T' i, Icc (t - r) (t + r) with hU
    have hmem : ∀ (T : κ → Finset ℝ) q, q ∈ ⋃ i, (e i '' sphere 0 1) ×ˢ ⋃ t ∈ T i,
        Icc (t - r) (t + r) ↔ ∃ i, ∃ t ∈ T i, q.1 ∈ e i '' sphere 0 1 ∧ q.2 ∈ Icc (t - r) (t + r) :=
      fun T q => by
        simp only [mem_iUnion, mem_prod, exists_prop]
        exact ⟨fun ⟨i, h, t, ht, h'⟩ => ⟨i, t, ht, h, h'⟩,
          fun ⟨i, t, ht, h, h'⟩ => ⟨i, h, t, ht, h'⟩⟩
    have hRU : (L : Set (S × ℝ)) = R ∪ U := by
      ext q
      rw [hL, hmem, mem_union, hU, hmem]
      constructor
      · rintro ⟨i, t, ht, h, h'⟩
        by_cases hi : i = i₀ ∧ t = t₀
        · obtain ⟨rfl, rfl⟩ := hi
          exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨i, t, (hT' i t).2 ⟨ht, fun h1 h2 => hi ⟨h1, h2⟩⟩, h, h'⟩
      · rintro (⟨h, h'⟩ | ⟨i, t, ht, h⟩)
        · exact ⟨i₀, t₀, ht₀, h, h'⟩
        · exact ⟨i, t, ((hT' i t).1 ht).1, h⟩
    have habove : ∀ p ∈ R, ∀ q ∈ U, p.1 = q.1 → q.2 < p.2 := fun p hp q hq hpq => by
      obtain ⟨i, t, ht, h, h'⟩ := (hmem T' q).1 hq
      obtain ⟨h1, h2⟩ := (hT' i t).1 ht
      obtain rfl : i = i₀ := by_contra fun hi =>
        disjoint_left.1 (hd hi) h (hpq ▸ hp.1)
      have h3 : 2 * r < |t - t₀| := hT i h1 ht₀ (h2 rfl)
      rw [abs_of_nonpos (sub_nonpos.2 ((T i).le_max' t h1))] at h3
      linarith [h'.2, hp.2.1]
    have hRUd : Disjoint R U := disjoint_left.2 fun q hq hq' => lt_irrefl _ (habove q hq q hq' rfl)
    have hC : ∀ i, IsClosed (e i '' sphere 0 1) := fun i =>
      ((isCompact_sphere _ _).image_of_continuousOn
        ((he i).mono sphere_subset_closedBall)).isClosed
    have hRc : IsClosed R := (hC i₀).prod isClosed_Icc
    have hUc : IsClosed U := isClosed_iUnion_of_finite fun i =>
      (hC i).prod (isClosed_biUnion_finset fun t _ => isClosed_Icc)
    obtain ⟨K₁, hK₁⟩ := exists_coe_eq_of_coe_eq_union L hUc hRc hRUd.symm (by rw [hRU, union_comm])
    obtain ⟨K₂, hK₂⟩ := exists_coe_eq_of_coe_eq_union L hRc hUc hRUd hRU
    have hcard : ∑ i, (T' i).card = n := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => (T i).card) (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun i => (T' i).card) (Finset.mem_univ i₀)
      have h3 : ∑ i ∈ Finset.univ.erase i₀, (T' i).card = ∑ i ∈ Finset.univ.erase i₀, (T i).card :=
        Finset.sum_congr rfl fun i hi => by
          rw [show T' i = T i from update_of_ne (Finset.ne_of_mem_erase hi) _ _]
      have h4 : (T' i₀).card + 1 = (T i₀).card := by
        rw [show T' i₀ = (T i₀).erase t₀ from update_self ..]
        exact Finset.card_erase_add_one ht₀
      omega
    have h1 := mk_ring_eq o A hS (he i₀) (hei i₀) (by linarith) hK₁
    have h2 := ih (fun i s hs t ht => hT i ((hT' i s).1 hs).1 ((hT' i t).1 ht).1) hK₂ hcard
    rw [← SkeinAlgebra.mk_mul_mk_of_above o ℂ A (L₁ := K₁) (L₂ := K₂) (U := L)
      (by rw [hK₁, hK₂]; exact habove) (by rw [hK₁, hK₂]; exact hRU), h1, h2]
    exact (smul_mul_smul_comm _ _ _ _).trans
      (congrArg₂ (· • ·) (pow_succ' _ _).symm (one_mul (1 : SkeinAlgebra o ℂ A)))

end FurtherNotions.MarkedPoints
