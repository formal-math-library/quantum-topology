/-
Fundamental groups of spaces obtained by adding an open solid torus along its complement of the
core.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.TurnLoop
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Adding an open solid torus

Let a space `X` be the union of an open path-connected subspace `Y` and of an open solid torus
`φ : ℂ × Circle → X` which meets `Y` in the torus without its core.  Then the fundamental group of
`Y` maps onto that of `X`, and a homomorphism of the fundamental group of `Y` extends to `X`
exactly when it kills the meridian of the solid torus.

## Main results

* `FundamentalGroup.surjective_mapOfEq_of_solidTorus`: the surjection.
* `FundamentalGroup.exists_monoidHom_of_solidTorus`: the extension.
-/

open Set Topology unitInterval
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace FundamentalGroup

/-- The circle in the plane without the origin. -/
def circleInPunctured : C(Circle, {z : ℂ // z ≠ 0}) :=
  ⟨fun u => ⟨u, Circle.coe_ne_zero u⟩, continuous_subtype_val.subtype_mk _⟩

@[simp]
theorem coe_circleInPunctured (u : Circle) : (circleInPunctured u).1 = u :=
  rfl

/-- Every loop of the plane without the origin at `1` is homotopic to one on the circle. -/
theorem exists_loop_circle_homotopic (l : Path (circleInPunctured 1) (circleInPunctured 1)) :
    ∃ k : Path (1 : Circle) 1, (k.map circleInPunctured.continuous).Homotopic l := by
  let r : {z : ℂ // z ≠ 0} → Circle := fun z => ⟨‖z.1‖⁻¹ • z.1, by
    simp [Submonoid.unitSphere, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)]⟩
  have hr : Continuous r := (((continuous_norm.comp continuous_subtype_val).inv₀
    fun z => norm_ne_zero_iff.2 z.2).smul continuous_subtype_val).subtype_mk _
  have hr1 : r (circleInPunctured 1) = 1 := by
    refine Subtype.ext ?_
    show ‖((1 : Circle) : ℂ)‖⁻¹ • ((1 : Circle) : ℂ) = ((1 : Circle) : ℂ)
    simp
  refine ⟨(l.map hr).cast hr1.symm hr1.symm, Path.homotopic_of_segment_ne_zero _ _ fun t s h => ?_⟩
  have hn : 0 < ‖(l t).1‖ := norm_pos_iff.2 (l t).2
  have hc : 0 < (1 - (s : ℝ)) * ‖(l t).1‖⁻¹ + (s : ℝ) := by
    rcases s.2.1.lt_or_eq with hs | hs
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [s.2.2]) (by positivity)) hs
    · rw [← hs]; simp [hn]
  change (1 - (s : ℝ)) • (‖(l t).1‖⁻¹ • (l t).1) + (s : ℝ) • (l t).1 = 0 at h
  rw [smul_smul, ← add_smul, smul_eq_zero] at h
  exact h.elim hc.ne' (l t).2

/-- A class of loops of the solid torus without its core is a class of the meridian times a class
of the longitude. -/
theorem exists_eq_meridian_mul_longitude
    (α : FundamentalGroup ({z : ℂ // z ≠ 0} × Circle) (circleInPunctured 1, 1)) :
    ∃ β δ : FundamentalGroup Circle 1, α = map (sliceLeft 1) _ (map circleInPunctured 1 β) *
      map (sliceRight (circleInPunctured 1)) 1 δ := by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective
    (prodMulEquiv (circleInPunctured 1) (1 : Circle) α).1.toPath
  obtain ⟨k, hk⟩ := exists_loop_circle_homotopic l
  refine ⟨fromPath (mk k), (prodMulEquiv (circleInPunctured 1) (1 : Circle) α).2,
    (prodMulEquiv (circleInPunctured 1) (1 : Circle)).injective ?_⟩
  refine Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    (prodMulEquiv_map_inl _ _ _) (prodMulEquiv_map_inr _ _ _))).symm
  refine Prod.ext (Eq.trans ?_ (mul_one _).symm) (one_mul _).symm
  exact hl.symm.trans (Path.Homotopic.Quotient.eq.2 hk).symm

/-- A class of loops of the solid torus is a class of the longitude. -/
theorem eq_map_longitude (α : FundamentalGroup (ℂ × Circle) (1, 1)) :
    α = map (sliceRight (1 : ℂ)) 1 (map ContinuousMap.snd _ α) := by
  refine (prodMulEquiv (1 : ℂ) (1 : Circle)).injective (Eq.trans ?_
    (prodMulEquiv_map_inr (1 : ℂ) (1 : Circle) (map ContinuousMap.snd _ α)).symm)
  exact Prod.ext (Subsingleton.elim _ _) rfl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {φ : ℂ × Circle → X}
  {ι : C(Y, X)} {τ : C({z : ℂ // z ≠ 0} × Circle, Y)} {y₀ : Y}

/-- The classes of two loops with the same values, seen through a map, are equal. -/
theorem mapOfEq_mk (f : C(Y, X)) {x : X} (h : f y₀ = x) (l : Path y₀ y₀) :
    mapOfEq f h (fromPath (mk l)) = fromPath (mk ((l.map f.continuous).cast h.symm h.symm)) := by
  rw [mapOfEq_apply]
  rfl

/-- A loop which lies in the solid torus is homotopic in `Y ∪ φ(ℂ × Circle)` to the image of the
longitude. -/
theorem eq_map_of_mem_range (hφ : IsOpenEmbedding φ) (hτ : ∀ q, ι (τ q) = φ (q.1.1, q.2))
    {x₀ : X} (hx₀ : ι (τ (circleInPunctured 1, 1)) = x₀) (q : Path x₀ x₀)
    (hq : ∀ t, q t ∈ range φ) :
    ∃ a, mapOfEq ι hx₀ a = fromPath (mk q) := by
  have h0 : φ (1, 1) = x₀ := by
    rw [← hx₀, hτ]
    simp
  choose v hv using hq
  have hvc : Continuous v := hφ.isEmbedding.continuous_iff.2 (by
    rw [show φ ∘ v = fun t => q t from funext hv]
    exact q.continuous)
  let p : Path ((1 : ℂ), (1 : Circle)) (1, 1) := ⟨⟨v, hvc⟩,
    hφ.injective (by rw [hv, q.source, h0]), hφ.injective (by rw [hv, q.target, h0])⟩
  let L : C(Circle, Y) := τ.comp (sliceRight (circleInPunctured 1))
  refine ⟨map L 1 (fromPath (mk (p.map continuous_snd))), ?_⟩
  have h := congrArg (mapOfEq (⟨φ, hφ.continuous⟩ : C(ℂ × Circle, X)) h0)
    (eq_map_longitude (fromPath (mk p)))
  rw [mapOfEq_mk] at h
  refine ((mapOfEq_mk ι hx₀ ((p.map continuous_snd).map L.continuous)).trans ?_).trans
    (h.symm.trans ?_)
  · refine Eq.trans ?_
      (mapOfEq_mk _ h0 ((p.map continuous_snd).map (sliceRight (1 : ℂ)).continuous)).symm
    refine congrArg (fun z => fromPath (mk z)) (Path.ext (funext fun t => ?_))
    show ι (τ (circleInPunctured 1, (p t).2)) = φ ((1 : ℂ), (p t).2)
    simp [hτ]
  · exact congrArg (fun z => fromPath (mk z)) (Path.ext (funext fun t => by simp [p, hv]))

/-- The fundamental group of `Y` maps onto that of the union with the solid torus. -/
theorem surjective_mapOfEq_of_solidTorus [PathConnectedSpace Y] (hι : IsOpenEmbedding ι)
    (hφ : IsOpenEmbedding φ) (hτ : ∀ q, ι (τ q) = φ (q.1.1, q.2))
    (hcov : range ι ∪ range φ = univ) (hcore : ∀ a, φ a ∈ range ι → a.1 ≠ 0) {x₀ : X}
    (hx₀ : ι y₀ = x₀) : Function.Surjective (mapOfEq ι hx₀) := by
  have hint : range ι ∩ range φ = range fun q : {z : ℂ // z ≠ 0} × Circle => φ (q.1.1, q.2) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨z, w⟩, rfl⟩
      exact ⟨(⟨z, hcore _ hx⟩, w), rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨τ q, hτ q⟩, mem_range_self _⟩
  have hP : PathConnectedSpace {z : ℂ // z ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ))
  have hW : IsPathConnected (range ι ∩ range φ) := by
    rw [hint]
    exact isPathConnected_range (hφ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  -- at the base point of the torus
  have key : ∀ x₁ (h₁ : ι (τ (circleInPunctured 1, 1)) = x₁),
      Function.Surjective (mapOfEq ι h₁) := by
    intro x₁ h₁
    rw [← MonoidHom.range_eq_top]
    refine eq_top_of_isOpen_union hι.isOpen_range hφ.isOpen_range hcov
      (isPathConnected_range ι.continuous) (isPathConnected_range hφ.continuous) hW
      (w := x₁) ⟨⟨_, h₁⟩, ⟨((1 : ℂ), (1 : Circle)), by
        rw [← h₁, hτ]; simp⟩⟩ _ (fun q hq => ?_) fun q hq => ?_
    · choose v hv using hq
      have hvc : Continuous v := hι.isEmbedding.continuous_iff.2 (by
        rw [show ι ∘ v = fun t => q t from funext hv]
        exact q.continuous)
      let p : Path (τ (circleInPunctured 1, 1)) (τ (circleInPunctured 1, 1)) := ⟨⟨v, hvc⟩,
        hι.injective (by rw [hv, q.source, h₁]), hι.injective (by rw [hv, q.target, h₁])⟩
      exact ⟨fromPath (mk p), (mapOfEq_mk ι h₁ p).trans
        (congrArg (fun z => fromPath (mk z)) (Path.ext (funext fun t => by simp [p, hv])))⟩
    · exact eq_map_of_mem_range hφ hτ h₁ q hq
  subst hx₀
  intro b
  let c : Path y₀ (τ (circleInPunctured 1, 1)) := PathConnectedSpace.somePath _ _
  obtain ⟨a, ha⟩ := key _ rfl (fundamentalGroupMulEquivOfPath (c.map ι.continuous) b)
  have hmap : ∀ (y : Y) (a : FundamentalGroup Y y), mapOfEq ι (rfl : ι y = ι y) a = map ι y a :=
    fun y a => by
      induction a using Quotient.inductionOn with
      | _ l => exact mapOfEq_mk ι rfl l
  refine ⟨fundamentalGroupMulEquivOfPath c.symm a, ?_⟩
  rw [hmap] at ha ⊢
  rw [map_fundamentalGroupMulEquivOfPath, ha, show (c.symm.map ι.continuous) =
    (c.map ι.continuous).symm from rfl, fundamentalGroupMulEquivOfPath_symm_apply]

/-- A homomorphism of the fundamental group of `Y` which kills the meridian of the solid torus,
carried to the base point along a path, extends to the union. -/
theorem exists_monoidHom_of_solidTorus [PathConnectedSpace Y] (hι : IsOpenEmbedding ι)
    (hφ : IsOpenEmbedding φ) (hτ : ∀ q, ι (τ q) = φ (q.1.1, q.2))
    (hcov : range ι ∪ range φ = univ) (hcore : ∀ a, φ a ∈ range ι → a.1 ≠ 0)
    {H : Type*} [Group H] (ψ : FundamentalGroup Y y₀ →* H)
    (c : Path (τ (circleInPunctured 1, 1)) y₀)
    (hμ : ∀ β : FundamentalGroup Circle 1, ψ (fundamentalGroupMulEquivOfPath c
      (map τ _ (map (sliceLeft 1) _ (map circleInPunctured 1 β)))) = 1)
    {x₀ : X} (hx₀ : ι y₀ = x₀) :
    ∃ Ψ : FundamentalGroup X x₀ →* H, Ψ.comp (mapOfEq ι hx₀) = ψ := by
  have hmap : ∀ (y : Y) (a : FundamentalGroup Y y), mapOfEq ι (rfl : ι y = ι y) a = map ι y a :=
    fun y a => by
      induction a using Quotient.inductionOn with
      | _ l => exact mapOfEq_mk ι rfl l
  let y₁ := τ (circleInPunctured 1, 1)
  set ψ₁ : FundamentalGroup Y y₁ →* H :=
    ψ.comp (fundamentalGroupMulEquivOfPath c).toMonoidHom with hψ₁
  have hint : range ι ∩ range φ = range fun q : {z : ℂ // z ≠ 0} × Circle => φ (q.1.1, q.2) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨z, w⟩, rfl⟩
      exact ⟨(⟨z, hcore _ hx⟩, w), rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨τ q, hτ q⟩, mem_range_self _⟩
  have : PathConnectedSpace {z : ℂ // z ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ))
  have hW : IsPathConnected (range ι ∩ range φ) := by
    rw [hint]
    exact isPathConnected_range (hφ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have h1φ : φ (1, 1) = ι y₁ := by
    rw [hτ]
    simp
  let iU : C(range ι, Y) :=
    ⟨hι.isEmbedding.toHomeomorph.symm, hι.isEmbedding.toHomeomorph.symm.continuous⟩
  have hiU : ∀ x, ι (iU x) = x := fun x =>
    congrArg Subtype.val (hι.isEmbedding.toHomeomorph.apply_symm_apply x)
  let L : C(range φ, Y) := (τ.comp (sliceRight (circleInPunctured 1))).comp
    ⟨fun x => (hφ.isEmbedding.toHomeomorph.symm x).2,
      continuous_snd.comp hφ.isEmbedding.toHomeomorph.symm.continuous⟩
  have hiV : ∀ x : range φ, φ (hφ.isEmbedding.toHomeomorph.symm x) = x := fun x =>
    congrArg Subtype.val (hφ.isEmbedding.toHomeomorph.apply_symm_apply x)
  have hxU : ι y₁ ∈ range ι := mem_range_self _
  have hxV : ι y₁ ∈ range φ := ⟨(1, 1), h1φ⟩
  have hiU₁ : iU ⟨ι y₁, hxU⟩ = y₁ := hι.injective (hiU _)
  have hL₁ : L ⟨ι y₁, hxV⟩ = y₁ := by
    have h : hφ.isEmbedding.toHomeomorph.symm ⟨ι y₁, hxV⟩ = (1, 1) :=
      hφ.injective ((hiV _).trans h1φ.symm)
    show τ (circleInPunctured 1, (hφ.isEmbedding.toHomeomorph.symm ⟨ι y₁, hxV⟩).2) = y₁
    rw [h]
  obtain ⟨Ψ, ⟨hΨU, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hι.isOpen_range
    hφ.isOpen_range hcov (isPathConnected_range ι.continuous)
    (isPathConnected_range hφ.continuous) hW hxU hxV (ψ₁.comp (mapOfEq iU hiU₁))
    (ψ₁.comp (mapOfEq L hL₁)) fun a => by
      induction a using Quotient.inductionOn with | _ l => ?_
      have hmem : ∀ t, ∃ q : {z : ℂ // z ≠ 0} × Circle, φ (q.1.1, q.2) = (l t).1 :=
        fun t => hint.subset (l t).2
      choose v hv using hmem
      have hj : IsOpenEmbedding fun q : {z : ℂ // z ≠ 0} × Circle => φ (q.1.1, q.2) :=
        hφ.comp ((isOpen_ne.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id)
      have hvc : Continuous v := hj.isEmbedding.continuous_iff.2 (by
        rw [show (fun q : {z : ℂ // z ≠ 0} × Circle => φ (q.1.1, q.2)) ∘ v = fun t => (l t).1 from
          funext hv]
        exact continuous_subtype_val.comp l.continuous)
      have hv1 : ∀ t, (l t).1 = ι y₁ → v t = (circleInPunctured 1, 1) := fun t ht =>
        hj.injective ((hv t).trans (ht.trans (h1φ.symm.trans (by simp))))
      let p : Path (circleInPunctured 1, (1 : Circle)) (circleInPunctured 1, 1) :=
        ⟨⟨v, hvc⟩, hv1 0 (by simp), hv1 1 (by simp)⟩
      obtain ⟨β, δ, hβδ⟩ := exists_eq_meridian_mul_longitude (fromPath (mk p))
      have hδ : map ContinuousMap.snd _ (fromPath (mk p)) = δ :=
        (congrArg Prod.snd ((congrArg (prodMulEquiv (circleInPunctured 1) (1 : Circle)) hβδ).trans
          ((map_mul _ _ _).trans (congrArg₂ (· * ·) (prodMulEquiv_map_inl _ _ _)
            (prodMulEquiv_map_inr _ _ _))))).trans (one_mul δ)
      have hτp : ψ₁ (map τ _ (fromPath (mk p))) =
          ψ₁ (map τ _ (map (sliceRight (circleInPunctured 1)) 1 δ)) :=
        (congrArg (fun a => ψ₁ (map τ _ a)) hβδ).trans ((congrArg ψ₁ (map_mul _ _ _)).trans
          ((map_mul _ _ _).trans (mul_eq_right.2 (hμ β))))
      show ψ₁ (mapOfEq iU hiU₁ (fromPath (mk (l.map (ContinuousMap.inclusion
        inter_subset_left).continuous)))) = ψ₁ (mapOfEq L hL₁ (fromPath (mk (l.map
          (ContinuousMap.inclusion inter_subset_right).continuous))))
      refine (congrArg ψ₁ (mapOfEq_mk iU hiU₁ _)).trans
        (Eq.trans ?_ (congrArg ψ₁ (mapOfEq_mk L hL₁ _)).symm)
      refine (congrArg (fun z => ψ₁ (fromPath (mk z))) (Path.ext (funext fun t => ?_) :
        _ = p.map τ.continuous)).trans (hτp.trans ?_)
      · refine hι.injective ((hiU _).trans ?_)
        show (l t).1 = ι (τ (v t))
        exact ((hτ _).trans (hv t)).symm
      · rw [← hδ]
        refine congrArg (fun z => ψ₁ (fromPath (mk z))) (Path.ext (funext fun t => ?_) :
          ((p.map continuous_snd).map (sliceRight (circleInPunctured 1)).continuous).map
            τ.continuous = _)
        have h : hφ.isEmbedding.toHomeomorph.symm ⟨(l t).1, inter_subset_right (l t).2⟩ =
            ((v t).1.1, (v t).2) := hφ.injective ((hiV _).trans (hv t).symm)
        show τ (circleInPunctured 1, (v t).2) = τ (circleInPunctured 1,
          (hφ.isEmbedding.toHomeomorph.symm ⟨(l t).1, inter_subset_right (l t).2⟩).2)
        rw [h]
  have hΨ₁ : ∀ a, Ψ (map ι y₁ a) = ψ₁ a := by
    intro a
    induction a using Quotient.inductionOn with | _ l => ?_
    let l' : Path (⟨ι y₁, hxU⟩ : range ι) ⟨ι y₁, hxU⟩ :=
      ⟨⟨fun t => ⟨ι (l t), mem_range_self _⟩, (ι.continuous.comp l.continuous).subtype_mk _⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
    have h := DFunLike.congr_fun hΨU (fromPath (mk l'))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, mapOfEq_mk] at h
    refine (congrArg (fun z => Ψ (fromPath (mk z))) (Path.ext (funext fun t => ?_) :
      l.map ι.continuous = _)).trans (h.trans (congrArg (fun z => ψ₁ (fromPath (mk z)))
        (Path.ext (funext fun t => ?_) : _ = l)))
    · rfl
    · exact hι.injective ((hiU _).trans rfl)
  subst hx₀
  refine ⟨Ψ.comp (fundamentalGroupMulEquivOfPath (c.symm.map ι.continuous)).toMonoidHom,
    MonoidHom.ext fun a => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hmap]
  rw [← map_fundamentalGroupMulEquivOfPath, hΨ₁, hψ₁, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  congr 1
  have h := fundamentalGroupMulEquivOfPath_symm_apply c.symm a
  rwa [Path.symm_symm] at h

end FundamentalGroup
