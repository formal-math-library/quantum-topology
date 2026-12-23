import Canon.Lemmas.Covering.BandRetract
import Canon.Lemmas.FurtherProofs.CompactFactors.RealForm
import Canon.Lemmas.WittenVolume.Differential

/-!
# The simple factors of a simply connected compact group

The complexified Lie algebra of a simply connected compact group of unitary matrices is a sum of
simple Lie algebras.  The projections to the summands preserve the real form, so they integrate to
endomorphisms of the group.  These are idempotent, their images commute and generate the group: the
group is the product of the images, which are retracts of it and so simply connected.

## Main results

* `FurtherProofs.CompactFactors.exists_continuousMulEquiv`: complementary projections of a compact
  group.
* `FurtherProofs.CompactFactors.exists_endomorphism`: integration of an endomorphism.
* `FurtherProofs.CompactFactors.isSimplyConnectedCompactForm_range`: the image of a projection.
* `FurtherProofs.CompactFactors.exists_projections`: the projections of the group.
* `FurtherProofs.CompactFactors.exists_factors`: the simple factors.
-/

open Matrix NormedSpace Topology LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator DirectSum

namespace FurtherProofs.CompactFactors

/-- **Complementary projections of a compact group** decompose it as a product. -/
theorem exists_continuousMulEquiv {G U : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [T2Space U] {ι : G →* U} (hι : Continuous ι)
    (hinj : Function.Injective ι) {J : Type*} [Fintype J] [DecidableEq J] {π : J → G →* G}
    (hπ : ∀ j, Continuous (π j))
    (hzero : ∀ i j, i ≠ j → ∀ g, π i (π j g) = 1) (hid : ∀ j g, π j (π j g) = π j g)
    (hcomm : ∀ i j, i ≠ j → ∀ g h, Commute (π i g) (π j h))
    (htop : ⨆ j, (π j).range = ⊤) :
    ∃ e : G ≃ₜ* ∀ j, (ι.comp (π j)).range, ∀ j k, ι (e.symm (Pi.mulSingle j k)) = k := by
  let m (j) : (ι.comp (π j)).range →* G := (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp
    (Subgroup.inclusion (by rintro _ ⟨g, rfl⟩; exact ⟨π j g, rfl⟩))
  have hm (j) (g : G) : m j ⟨ι (π j g), g, rfl⟩ = π j g :=
    hinj (MonoidHom.apply_ofInjective_symm hinj _)
  have hc : Pairwise fun i j => ∀ k l, Commute (m i k) (m j l) := by
    rintro i j hij ⟨_, g, rfl⟩ ⟨_, h, rfl⟩
    exact hm i g ▸ hm j h ▸ hcomm i j hij g h
  let M := MonoidHom.noncommPiCoprod m hc
  let e : G →* ∀ j, (ι.comp (π j)).range := MonoidHom.pi fun j => (ι.comp (π j)).rangeRestrict
  have he : Continuous e := continuous_pi fun j => (hι.comp (hπ j)).subtype_mk _
  have hM : Function.Surjective M := by
    rw [← MonoidHom.range_eq_top, MonoidHom.noncommPiCoprod_range, eq_top_iff, ← htop]
    refine iSup_mono fun j => ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, hm j g⟩
  have hMj (j) (g : G) : M (Pi.mulSingle j ⟨ι (π j g), g, rfl⟩) = π j g :=
    (MonoidHom.noncommPiCoprod_mulSingle ..).trans (hm j g)
  have heM : Function.LeftInverse e M := by
    suffices e.comp M = .id _ from DFunLike.congr_fun this
    refine MonoidHom.pi_ext fun j k => funext fun i => Subtype.ext ?_
    obtain ⟨_, g, rfl⟩ := k
    refine (congrArg (fun x => ι (π i x)) (hMj j g)).trans ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [hid]
    · simp [hzero i j hij, hij]
  let E : G ≃* ∀ j, (ι.comp (π j)).range :=
    { e with
      invFun := M
      left_inv := heM.rightInverse_of_surjective hM
      right_inv := heM }
  refine ⟨{ E with
    continuous_toFun := he
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) he },
    fun j k => ?_⟩
  obtain ⟨_, g, rfl⟩ := k
  exact congrArg ι (hMj j g)

section CompactForm

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {ι : G →* Matrix n n ℂ} (hι : Continuous ι) (hinj : Function.Injective ι)
  {φ : L →ₗ[ℂ] Matrix n n ℂ} (hG : IsSimplyConnectedCompactForm (MonoidHom.mrange ι) φ)

include hι hinj hG

/-- The abstract group is simply connected. -/
theorem simplyConnectedSpace : SimplyConnectedSpace G := by
  have h : IsSimplyConnected (ι '' Set.univ) := by
    rw [Set.image_univ]
    exact hG.simplyConnectedSpace
  rw [(hι.isClosedEmbedding hinj).isEmbedding.isSimplyConnected_image] at h
  have := h.simplyConnectedSpace
  exact (Homeomorph.Set.univ G).toHomotopyEquiv.simplyConnectedSpace_iff.1 this

/-- **An endomorphism of the Lie algebra that preserves the real form** is the differential of an
endomorphism of the group. -/
theorem exists_endomorphism [IsTopologicalGroup G] (f : L →ₗ⁅ℂ⁆ L)
    (hf : ∀ x, φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) →
      φ (f x) ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) :
    ∃ π : G →* G, Continuous π ∧ ∀ x, φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) →
      ∀ g (t : ℝ), ι g = exp (t • φ x) → ι (π g) = exp (t • φ (f x)) := by
  have := hG.simplyConnectedSpace
  have := simplyConnectedSpace hι hinj hG
  obtain ⟨l, hl⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hG.injective)
  replace hl (x : L) : l (φ x) = x := LinearMap.congr_fun hl x
  have hrange : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ∃ x, φ x = X := fun X hX =>
    (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
  obtain ⟨ρ, hρ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv
    (LinearMap.toContinuousLinearMap ((φ ∘ₗ (f : L →ₗ[ℂ] L) ∘ₗ l).restrictScalars ℝ))
    fun X hX Y hY => by
      obtain ⟨x, rfl⟩ := hrange X hX
      obtain ⟨y, rfl⟩ := hrange Y hY
      simp [← hG.map_lie, hl]
  have key (x : L) (hx : φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (g : G) (t : ℝ)
      (hg : ι g = exp (t • φ x)) : ρ (ι.mrangeRestrict g) = exp (t • φ (f x)) := by
    rw [show ι.mrangeRestrict g = ⟨exp (t • φ x), hx t⟩ from Subtype.ext hg, hexp _ hx t]
    simp [hl]
  have hmem (g : G) : ∃ h, ι h = ρ (ι.mrangeRestrict g) := by
    refine WittenVolume.forall_of_forall_exp hι (fun g => ∃ h, ι h = ρ (ι.mrangeRestrict g))
      ⟨1, by simp⟩ ?_ (fun g X hX hg => ?_) g
    · rintro a b ⟨a', ha⟩ ⟨b', hb⟩
      exact ⟨a' * b', by rw [map_mul, map_mul, map_mul, ha, hb]⟩
    · obtain ⟨x, rfl⟩ := hrange X hX
      rw [← one_smul ℝ (φ x)] at hg
      exact key x hX g 1 hg ▸ hf x hX 1
  choose q hq using hmem
  refine ⟨.mk' q fun a b => hinj (by simp [hq]), ?_,
    fun x hx g t hg => (hq g).trans (key x hx g t hg)⟩
  rw [(hι.isClosedEmbedding hinj).continuous_iff]
  exact (hρ.comp (hι.subtype_mk _)).congr fun g => (hq g).symm

/-- The image of an idempotent endomorphism is a simply connected compact group, with the image of
the differential as its complexified Lie algebra. -/
theorem isSimplyConnectedCompactForm_range {π : G →* G} (hπ : Continuous π)
    (hid : ∀ g, π (π g) = π g) {P : L →ₗ⁅ℂ⁆ L}
    (hexp : ∀ x, φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) →
      ∀ g (t : ℝ), ι g = exp (t • φ x) → ι (π g) = exp (t • φ (P x)))
    {L' : Type*} [LieRing L'] [LieAlgebra ℂ L'] {i : L' →ₗ⁅ℂ⁆ L} (hi : Function.Injective i)
    (hPi : ∀ y, P (i y) = i y) (hsurj : ∀ x, ∃ y, i y = P x) :
    IsSimplyConnectedCompactForm (MonoidHom.mrange (ι.comp π)) (φ ∘ₗ (i : L' →ₗ[ℂ] L)) where
  isUnit := by
    rintro _ ⟨g, rfl⟩
    exact (Group.isUnit (π g)).map ι
  isCompact := isCompact_range (hι.comp hπ)
  simplyConnectedSpace := by
    have := simplyConnectedSpace hι hinj hG
    have h : (Set.range π).IsRetractOf Set.univ := ⟨Set.subset_univ _, π, hπ.continuousOn,
      fun g _ => ⟨g, rfl⟩, by rintro _ ⟨g, rfl⟩; exact hid g⟩
    have h' := (hι.isClosedEmbedding hinj).isEmbedding.isSimplyConnected_image.2
      h.isSimplyConnected
    rw [← Set.range_comp] at h'
    exact h'.simplyConnectedSpace
  map_lie x y := by simp [hG.map_lie]
  injective := hG.injective.comp hi
  range_eq := by
    refine le_antisymm ?_ (Submodule.span_le.2 fun X hX => ?_)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨a, b, ha, hb, hab⟩ := hG.exists_eq_add_smul (i y)
      have key {a : L} (ha : φ a ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) :
          φ (P a) ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange (ι.comp π))) := by
        refine Submodule.subset_span fun t => ?_
        obtain ⟨g, hg⟩ := ha t
        exact ⟨g, hexp a ha g t hg⟩
      have h := add_mem (key ha) (Submodule.smul_mem _ Complex.I (key hb))
      rw [← map_smul, ← map_add, ← map_smul, ← map_add, ← hab, hPi] at h
      exact h
    · have hX' : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) := fun t => by
        obtain ⟨g, hg⟩ := hX t
        exact ⟨π g, hg⟩
      obtain ⟨x, rfl⟩ := (hG.range_eq ▸ Submodule.subset_span hX' : X ∈ LinearMap.range φ)
      have h (t : ℝ) : exp (t • φ (P x)) = exp (t • φ x) := by
        obtain ⟨g, hg⟩ := hX t
        exact (hexp x hX' (π g) t hg).symm.trans ((congrArg ι (hid g)).trans hg)
      obtain ⟨y, hy⟩ := hsurj x
      refine ⟨y, (congrArg φ hy).trans ?_⟩
      exact (JonesRep.hasDerivAt_exp_smul_zero (φ (P x))).unique
        ((JonesRep.hasDerivAt_exp_smul_zero (φ x)).congr_of_eventuallyEq (.of_forall h))

/-- **The projections of the group to its factors.** -/
theorem exists_projections [IsTopologicalGroup G] {J : Type*} [Fintype J] [DecidableEq J]
    {P : J → L →ₗ⁅ℂ⁆ L} (hP : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0) (hsum : ∀ x, ∑ j, P j x = x)
    (hreal : ∀ x, φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) → ∀ j,
      φ (P j x) ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) :
    ∃ π : J → G →* G, (∀ j, Continuous (π j)) ∧ (∀ i j, i ≠ j → ∀ g, π i (π j g) = 1) ∧
      (∀ j g, π j (π j g) = π j g) ∧ (∀ i j, i ≠ j → ∀ g h, Commute (π i g) (π j h)) ∧
      ⨆ j, (π j).range = ⊤ ∧ ∀ j x, φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) →
        ∀ g (t : ℝ), ι g = exp (t • φ x) → ι (π j g) = exp (t • φ (P j x)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have := simplyConnectedSpace hι hinj hG
  choose π hπ hexp using fun j => exists_endomorphism hι hinj hG (P j) fun x hx => hreal x hx j
  have hself (j : J) (x : L) : P j (P j x) = P j x := by
    have h := hsum (P j x)
    rwa [Finset.sum_eq_single j (fun i _ hi => hP i j hi x) (by simp)] at h
  have hrange : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ∃ x, φ x = X := fun X hX =>
    (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
  have gen {p : G → Prop} (one : p 1) (mul : ∀ a b, p a → p b → p (a * b))
      (h : ∀ x, φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) → ∀ g, ι g = exp (φ x) → p g) (g : G) :
      p g := WittenVolume.forall_of_forall_exp hι p one mul (fun g X hX hg => by
        obtain ⟨x, rfl⟩ := hrange X hX
        exact h x hX g hg) g
  have hexp1 (j : J) {x : L} (hx : φ x ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) {g : G}
      (hg : ι g = exp (φ x)) : ι (π j g) = exp (φ (P j x)) := by
    simpa using hexp j x hx g 1 (by simpa using hg)
  have hc {i j : J} (hij : i ≠ j) (x y : L) : Commute (φ (P i x)) (φ (P j y)) :=
    sub_eq_zero.1 (by rw [← hG.map_lie, LieHom.lie_apply_eq_zero hP hsum hij, map_zero])
  have hcomm (i j : J) (hij : i ≠ j) (g h : G) : Commute (π i g) (π j h) := by
    revert h
    refine gen (by simp) (fun a b ha hb => by simpa using ha.mul_right hb) fun y hy h hh => ?_
    revert g
    refine gen (by simp) (fun a b ha hb => by simpa using ha.mul_left hb) fun x hx g hg => hinj ?_
    rw [map_mul, map_mul, hexp1 i hx hg, hexp1 j hy hh]
    exact (hc hij x y).exp
  refine ⟨π, hπ, fun i j hij => gen (by simp) (fun a b ha hb => by simp [ha, hb])
    fun x hx g hg => hinj ?_, fun j => gen (by simp) (fun a b ha hb => by simp [ha, hb])
    fun x hx g hg => hinj ?_, hcomm, eq_top_iff.2 fun g _ => gen (one_mem _) (fun a b => mul_mem)
    (fun x hx g hg => ?_) g, hexp⟩
  · rw [hexp1 i (hreal x hx j) (hexp1 j hx hg), hP i j hij, map_zero, NormedSpace.exp_zero, map_one]
  · rw [hexp1 j (hreal x hx j) (hexp1 j hx hg), hself, hexp1 j hx hg]
  · have hp : ((Finset.univ : Finset J) : Set J).Pairwise
        (Function.onFun Commute fun j => φ (P j x)) := fun i _ j _ hij => hc hij x x
    have h : g = Finset.univ.noncommProd (fun j => π j g) fun i _ j _ hij => hcomm i j hij g g := by
      refine hinj (hg.trans ?_)
      rw [← hsum x, map_sum, Matrix.exp_sum_of_commute _ _ hp]
      refine Eq.trans ?_ (Finset.map_noncommProd ..).symm
      exact Finset.noncommProd_congr rfl (fun j _ => (hexp1 j hx hg).symm) _
    rw [h]
    exact Subgroup.noncommProd_mem _ _ fun j _ => Subgroup.mem_iSup_of_mem j ⟨g, rfl⟩

end CompactForm

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (unitaryGroup n ℂ)}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **The simple factors of a simply connected compact group.** -/
theorem exists_factors
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (unitaryGroup n ℂ).subtype) φ)
    {J : Type*} [Fintype J] [DecidableEq J] {L' : J → Type*} [∀ j, LieRing (L' j)]
    [∀ j, LieAlgebra ℂ (L' j)] [∀ j, LieAlgebra.IsSimple ℂ (L' j)] (ψ : (⨁ j, L' j) ≃ₗ⁅ℂ⁆ L) :
    ∃ (K : J → Subgroup (unitaryGroup n ℂ)) (e : G ≃ₜ* ∀ j, K j),
      (∀ j, CompactSpace (K j)) ∧
      (∀ j (k : K j), (e.symm (Pi.mulSingle j k) : unitaryGroup n ℂ) = k) ∧
      ∀ j, IsSimplyConnectedCompactForm ((K j).toSubmonoid.map (unitaryGroup n ℂ).subtype)
        (φ ∘ₗ (ψ : (⨁ j, L' j) →ₗ[ℂ] L) ∘ₗ DirectSum.lof ℂ J L' j) := by
  let ι : G →* Matrix n n ℂ := (unitaryGroup n ℂ).subtype.comp G.subtype
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hinj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hu : MonoidHom.mrange ι ≤ unitaryGroup n ℂ := by
    rintro _ ⟨g, rfl⟩
    exact g.1.2
  have hc : CompactSpace G := isCompact_iff_compactSpace.1
    (IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact)
  have hmap {H : Type _} [Group H] (f : H →* unitaryGroup n ℂ) :
      MonoidHom.mrange ((unitaryGroup n ℂ).subtype.comp f) =
        f.range.toSubmonoid.map (unitaryGroup n ℂ).subtype := (MonoidHom.map_mrange ..).symm
  have hG' : IsSimplyConnectedCompactForm (MonoidHom.mrange ι) φ := by
    rwa [hmap, Subgroup.range_subtype]
  let i (j) : L' j →ₗ⁅ℂ⁆ L := (ψ : (⨁ j, L' j) →ₗ⁅ℂ⁆ L).comp (DirectSum.lieAlgebraOf ℂ J L' j)
  let c (j) : L →ₗ⁅ℂ⁆ L' j :=
    (DirectSum.lieAlgebraComponent ℂ J L' j).comp (ψ.symm : L →ₗ⁅ℂ⁆ ⨁ j, L' j)
  have hc (j x) : c j x = ψ.symm x j := rfl
  have hi (j y) : i j y = ψ (DirectSum.of L' j y) := rfl
  have hci (j y) : c j (i j y) = y := by
    simp [hc, hi]
  have hci0 (j k y) (h : j ≠ k) : c j (i k y) = 0 := by
    simp [hc, hi, DirectSum.of_eq_of_ne _ _ _ h]
  have hsum (x : L) : ∑ j, i j (c j x) = x := by
    simp only [hc, hi]
    rw [← map_sum, DirectSum.sum_univ_of, LieEquiv.apply_symm_apply]
  let P (j) := (i j).comp (c j)
  have hP (j k : J) (h : j ≠ k) (x : L) : P j (P k x) = 0 := by
    simp [P, hci0 j k _ h]
  have hcentre (j x) (h : ∀ y, ⁅P j x, P j y⁆ = 0) : P j x = 0 := by
    have hz : c j x ∈ LieAlgebra.center ℂ (L' j) := fun y => by
      have h := congrArg (c j) (h (i j y))
      simp only [P, LieHom.comp_apply, hci, ← LieHom.map_lie, map_zero] at h
      rw [← lie_skew, h, neg_zero]
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hz
    simp [P, hz]
  obtain ⟨π, hπ, hzero, hid, hcomm, htop, hexp⟩ := exists_projections hι hinj hG' hP hsum
    fun x hx j => hG'.map_mem_lieAlgebra hu hP hsum hcentre hx j
  obtain ⟨e, he⟩ := exists_continuousMulEquiv (ι := G.subtype) continuous_subtype_val
    Subtype.val_injective hπ hzero hid hcomm htop
  refine ⟨fun j => (G.subtype.comp (π j)).range, e, fun j => isCompact_iff_compactSpace.1
    (isCompact_range (continuous_subtype_val.comp (hπ j))), he, fun j => ?_⟩
  rw [← hmap]
  exact isSimplyConnectedCompactForm_range hι hinj hG' (hπ j) (hid j) (hexp j) (i := i j)
    (Function.LeftInverse.injective (hci j)) (fun y => by simp [P, hci]) fun x => ⟨c j x, rfl⟩

end FurtherProofs.CompactFactors
