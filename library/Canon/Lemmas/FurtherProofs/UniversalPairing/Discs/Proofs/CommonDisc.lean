/-
Discs over one annulus in two manifolds with the same contractible loops.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.LoopCircle
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Wall
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.LevelChart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.OtherSide
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.ThickDisc
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.SameKernel
import Canon.Lemmas.Topology.DiscCone

/-!
# Discs over one annulus

Let `A` and `B` be bounded by the same surface, with the same contractible loops.  If some essential
loop of the surface is contractible in `A` then, by the loop theorem, there are an annulus in the
surface with essential core and thick discs over it in `A` and in `B`.

## Main results

* `UniversalPairing.SameKernel.exists_common_disc`
-/

open Set Metric Function Topology BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- A map which is not injective on the fundamental group makes an essential circle contractible. -/
private theorem exists_circle_of_not_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x : X} (hf : ¬ Injective (FundamentalGroup.map f x)) :
    ∃ γ : C(Circle, X), ¬ γ.Nullhomotopic ∧ (f.comp γ).Nullhomotopic := by
  obtain ⟨l, hl, hne⟩ : ∃ l, FundamentalGroup.map f x l = 1 ∧ l ≠ 1 := by
    by_contra! h
    exact hf ((injective_iff_map_eq_one _).2 h)
  induction l using Quotient.inductionOn with
  | _ p =>
    obtain ⟨γ, hγ, hp⟩ := FiniteTypeFoundations.Regluing.exists_circleLoop_eq p
    have h := FundamentalGroup.representsLoop_fromPath p γ hp
    exact ⟨γ, fun hn => hne (h.eq_one_iff_nullhomotopic.2 hn),
      (h.map f).eq_one_iff_nullhomotopic.1 hl⟩

/-- Two manifolds with the same kernel have the same contractible circles. -/
theorem SameKernel.nullhomotopic_iff (h : SameKernel A B) (γ : C(Circle, S.carrier)) :
    ((boundaryInclusion A).comp γ).Nullhomotopic ↔
      ((boundaryInclusion B).comp γ).Nullhomotopic := by
  rw [← FundamentalGroup.circleLoop_homotopic_refl_iff,
    ← FundamentalGroup.circleLoop_homotopic_refl_iff]
  exact sameKernel_iff.1 h _ (FundamentalGroup.circleLoop γ)

/-- **Thick discs over one annulus.**  If the same loops of the surface are contractible in `A` and
`B`, and one which is essential in the surface, then there are an annulus with essential core and
thick discs over it in both manifolds. -/
theorem SameKernel.exists_common_disc (h : SameKernel A B) {p : S.carrier}
    (hp : ¬ Injective (FundamentalGroup.map (boundaryInclusion A) p)) :
    ∃ k : Circle × ℝ → S.carrier, IsBand k ∧ ¬ Canon.BoundsDiscIn univ (k '' {q | q.2 = 0}) ∧
      (∃ d, IsThickDisc A k d) ∧ ∃ d, IsThickDisc B k d := by
  classical
  obtain ⟨c, hc⟩ := A.exists_isCollar
  obtain ⟨c', hc'⟩ := B.exists_isCollar
  obtain ⟨X, x, y, hU⟩ := SigmaManifold.exists_isUnionAlong hc hc'
  obtain ⟨g, hg, hreg, hzero, -, hA, -, hB⟩ := exists_wallFunction hU
  obtain ⟨-, -, hx, hy, hxi, hyi, -, heq, hxo, hyo, -⟩ := hU
  -- the surface is the level, and `A` and `B` are the two sides
  let s : S.carrier → {z // g z = 0} := fun p => ⟨x (A.boundaryMap p), (hzero _).2 ⟨p, rfl⟩⟩
  have hs : Continuous s := (hx.continuous.comp A.contMDiff_boundaryMap.continuous).subtype_mk _
  let σ : S.carrier ≃ₜ {z // g z = 0} := hs.homeoOfEquivCompactToT2 (f := .ofBijective s
    ⟨fun p q hpq => A.isBoundary_boundaryMap.2.1.injective (hxi (congrArg Subtype.val hpq)),
      fun z => (hzero _).1 z.2 |>.imp fun p hp => Subtype.ext hp⟩)
  have hσ : ∀ z, x (A.boundaryMap (σ.symm z)) = z := fun z =>
    congrArg Subtype.val (σ.apply_symm_apply z)
  let ξ : C(A.carrier, {z // 0 ≤ g z}) :=
    ⟨fun a => ⟨x a, hA.subset ⟨a, rfl⟩⟩, hx.continuous.subtype_mk _⟩
  let j : C({z // g z = 0}, {z // 0 ≤ g z}) :=
    ⟨fun z => ⟨z, z.2.ge⟩, continuous_subtype_val.subtype_mk _⟩
  -- the disc in `A`
  obtain ⟨γ, hγ, hγA⟩ := exists_circle_of_not_injective (boundaryInclusion A) hp
  let σ' : C(S.carrier, {z // g z = 0}) := ⟨σ, σ.continuous⟩
  obtain ⟨e, he, hno⟩ := exists_meridianChart hg hreg (γ := σ'.comp γ) (j := j)
    (fun hn => hγ (by
      convert hn.comp_right (⟨σ.symm, σ.symm.continuous⟩ : C({z // g z = 0}, S.carrier)) using 1
      exact ContinuousMap.ext fun u => (σ.symm_apply_apply _).symm))
    (fun _ => rfl) (by
      convert hγA.comp_right ξ using 1
      exact ContinuousMap.ext fun _ => rfl)
  have hsrc : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), (0 : ℝ)) ∈ e.source := fun z =>
    he.disc_subset ⟨z.2, rfl⟩
  have hec : Continuous fun z : closedBall (0 : ℂ) 1 => e ((z : ℂ), 0) :=
    e.continuousOn.comp_continuous (by fun_prop) hsrc
  have hle : ∀ p ∈ e.source, 0 ≤ g (e p) ↔ ‖p.1‖ ≤ 1 := fun p hp => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, he.pos_iff p hp, eq_comm, he.eq_zero_iff p hp]
  -- its rim is contractible in `A`, hence in `B`
  let core : C(Circle, S.carrier) := ⟨fun u => σ.symm ⟨e ((u : ℂ), 0), (he.eq_zero_iff _
    (hsrc (Circle.toClosedBall u))).2 (Circle.norm_coe u)⟩, σ.symm.continuous.comp
      ((hec.comp Circle.toClosedBall.continuous).subtype_mk _)⟩
  have hcore : ∀ u, x (A.boundaryMap (core u)) = e ((u : ℂ), 0) := fun u => hσ _
  have hcoreA : ((boundaryInclusion A).comp core).Nullhomotopic := by
    rw [Circle.nullhomotopic_iff_exists_extension_closedBall]
    have hr : ∀ z : closedBall (0 : ℂ) 1, ∃ a, x a = e ((z : ℂ), 0) := fun z =>
      hA.superset ((hle _ (hsrc z)).2 (mem_closedBall_zero_iff.1 z.2))
    choose r hr using hr
    refine ⟨⟨r, ?_⟩, fun u => hxi ?_⟩
    · exact (hx.continuous.isClosedEmbedding hxi).isInducing.continuous_iff.2
        (hec.congr fun z => (hr z).symm)
    · exact (hr _).trans (hcore u).symm
  obtain ⟨K, hK⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1
    ((h.nullhomotopic_iff core).1 hcoreA)
  -- the disc in `B`
  have hxy : ∀ p, x (A.boundaryMap p) = y (B.boundaryMap p) := fun p => (heq _ _).2 ⟨p, rfl, rfl⟩
  let F : ℂ → X.carrier := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then y (K ⟨z, hz⟩) else x (A.boundaryMap p)
  have hF : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), F z = y (K ⟨z, hz⟩) := fun z hz => dif_pos hz
  obtain ⟨ρ, τ₂, Θ, hρ, hτ₂, hΘ, hΘi, hΘs, hΘe⟩ := exists_otherSide hg hreg he (F := F)
    (continuousOn_iff_continuous_domRestrict.2 ((hy.continuous.comp K.continuous).congr fun z =>
      (hF z z.2).symm))
    (fun z hz => by
      rw [hF z hz]
      exact hB.subset ⟨_, rfl⟩)
    (fun z hz => by
      rw [hF z (mem_closedBall_zero_iff.2 hz.le)]
      refine (congrArg y (hK ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)).trans ?_
      exact (hxy _).symm.trans (hcore _))
  -- the annulus
  obtain ⟨τ₁, hτ₁, hslab⟩ := Canon.Chartwise.exists_slab_subset e.open_source he.disc_subset
  set τ := min τ₁ τ₂
  have hτ : 0 < τ := lt_min hτ₁ hτ₂
  have hψ : ∀ t : ℝ, τ * (t / √(1 + t ^ 2)) ∈ Ioo (-τ) τ := fun t => by
    have h0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h1 : |t| < √(1 + t ^ 2) := (Real.lt_sqrt (abs_nonneg t)).2 (by rw [sq_abs]; linarith)
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hτ, abs_div, abs_of_pos h0]
    exact mul_lt_of_lt_one_right hτ ((div_lt_one h0).2 h1)
  have hrim : ∀ (u : Circle) (t : ℝ), ((u : ℂ), τ * (t / √(1 + t ^ 2))) ∈ e.source := fun u t =>
    (hΘe u _ (Circle.norm_coe u) (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
      (hψ t))).1
  let k : Circle × ℝ → S.carrier := fun q => σ.symm ⟨e ((q.1 : ℂ), τ * (q.2 / √(1 + q.2 ^ 2))),
    (he.eq_zero_iff _ (hrim q.1 q.2)).2 (Circle.norm_coe q.1)⟩
  have hk : ∀ u t, x (A.boundaryMap (k (u, t))) = e ((u : ℂ), τ * (t / √(1 + t ^ 2))) :=
    fun u t => hσ _
  have hsub : ball (0 : ℂ) (1 + τ₁) ×ˢ Ioo (-τ) τ ⊆ e.source := fun p hp =>
    hslab τ₁ le_rfl ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self
      (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hp.2)⟩
  have hsub' : ball (0 : ℂ) ρ ×ˢ Ioo (-τ) τ ⊆ ball 0 ρ ×ˢ Ioo (-τ₂) τ₂ :=
    prod_mono_right (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have hSA : range (x ∘ A.boundaryMap) = {z | g z = 0} := ext fun z => (hzero z).symm
  have hSB : range (y ∘ B.boundaryMap) = {z | g z = 0} := by
    rw [← hSA]
    exact congrArg range (funext fun p => (hxy p).symm)
  obtain ⟨hkb, hkA⟩ := exists_isThickDisc hx hxi hxo (Θ := e) (ρ := 1 + τ₁) (by linarith) hτ
    (fun p hp => ⟨{ toPartialEquiv := e.toPartialEquiv
                    open_source := e.open_source
                    open_target := e.open_target
                    contMDiffOn_toFun := he.contMDiffOn
                    contMDiffOn_invFun := he.contMDiffOn_symm }, hsub hp, fun _ _ => rfl⟩)
    (e.injOn.mono hsub) (fun p hp => hA ▸ hle p (hsub hp))
    (fun p hp => hSA ▸ he.eq_zero_iff p (hsub hp)) hk
  obtain ⟨-, hkB⟩ := exists_isThickDisc hy hyi hyo hρ hτ (fun p hp => hΘ p (hsub' hp))
    (hΘi.mono hsub') (fun p hp => hB ▸ (hΘs p (hsub' hp)).1)
    (fun p hp => hSB ▸ (hΘs p (hsub' hp)).2) (k := k) fun u t => by
      rw [← hxy, hk, (hΘe u _ (Circle.norm_coe u) (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _))
        (min_le_right _ _) (hψ t))).2]
  refine ⟨k, hkb, ?_, hkA, hkB⟩
  rintro ⟨f, hf, -, hfrim⟩
  refine hno ⟨fun q => σ (f q), IsEmbedding.subtypeVal.comp (σ.isEmbedding.comp hf), ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (σ (f q)).2
  · rw [← image_image (fun p => (σ p : X.carrier)) f, hfrim, image_image]
    have hk0 : ∀ u : Circle, (σ (k (u, 0)) : X.carrier) = e ((u : ℂ), 0) := fun u => by
      have := hk u 0
      rwa [zero_div, mul_zero] at this
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, rfl, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), (hk0 u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(⟨u, hu⟩, 0), rfl, hk0 ⟨u, hu⟩⟩

end UniversalPairing
