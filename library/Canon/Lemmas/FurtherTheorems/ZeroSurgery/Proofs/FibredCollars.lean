/-
The collars of the capped surface in a fibred zero surgery.
-/
import Canon.Lemmas.CircleFibration.LineCover
import Canon.Lemmas.Links3.Proofs.Manifold.Orientable
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CircleSheetBand
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibreUnique
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibredLevel
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SurfaceType
import Canon.Lemmas.Topology.CircleBundle
import Canon.Manifold3.FibredOverCircle

/-!
# The collars of the capped surface in a fibred zero surgery

Let zero surgery on a knot of positive genus fibre over the circle.  The fibre is a closed surface
that does not separate, so its genus is at least that of the knot, and a surface of this genus in
the class of the fibre projects to it by degree one.  So the two have one genus, and each collar
of the surface carries the fundamental groupoid of its complement.

## Main results

* `FurtherTheorems.ZeroSurgery.eventually_isGroupoidOnto_collars`
-/

noncomputable section

open Set Function Filter Topology Bundle Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff Real unitInterval

namespace FurtherTheorems.ZeroSurgery

section Cover

variable {N : Type} [TopologicalSpace N] {f : C(N, Circle)} {b₀ : Circle}
  {q : C(ℝ × ↥(f ⁻¹' {b₀}), N)} (hq : IsCoveringMap q) (hqf : ∀ a, f (q a) = b₀ * Circle.exp a.1)
  (hq0 : ∀ y, q (0, y) = y) (hqi : ∀ s y y', q (s, y) = q (s, y') → y = y')
  (hqs : ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x)

include hqf hqi in
/-- The cover is injective over less than a turn. -/
theorem injOn_cover : InjOn q {a | |a.1| < π} := by
  rintro ⟨s, y⟩ (hs : |s| < π) ⟨t, z⟩ (ht : |t| < π) h
  have h1 : Circle.exp s = Circle.exp t := by
    have := congrArg f h
    rw [hqf, hqf] at this
    exact mul_left_cancel this
  rw [abs_lt] at hs ht
  have h2 : s = t := by
    rw [← Circle.arg_exp hs.1 hs.2.le, ← Circle.arg_exp ht.1 ht.2.le, h1]
  subst h2
  rw [hqi _ _ _ h]

include hqf hq0 hqs in
/-- The degree of a bundle with connected fibre is onto. -/
theorem surjective_circleDegreeHom_of_cover [PathConnectedSpace ↥(f ⁻¹' {b₀})]
    (y₀ : ↥(f ⁻¹' {b₀})) : Surjective (circleDegreeHom f (y₀ : N)) := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective b₀
  obtain ⟨y₁, hy₁⟩ := hqs y₀ (2 * π) (by rw [Circle.exp_two_pi, mul_one]; exact y₀.2)
  obtain ⟨γ⟩ : Nonempty (Path ((0 : ℝ), y₀) (2 * π, y₁)) := ⟨PathConnectedSpace.somePath _ _⟩
  let p : Path (y₀ : N) y₀ := (γ.map q.continuous).cast (hq0 y₀).symm hy₁.symm
  have h := circleDegreeHom_of_lift f (p := p) (k := 1) ⟨fun s => θ + (γ s).1, by fun_prop⟩
    (fun s => by
      show Circle.exp (θ + (γ s).1) = f (q (γ s))
      rw [Circle.exp_add, hθ, hqf]) (by simp)
  refine fun n => ⟨FundamentalGroup.fromPath (.mk p) ^ n.toAdd, ?_⟩
  rw [map_zpow, h]
  exact Multiplicative.toAdd.injective (by simp)

include hq hqf hq0 hqi in
/-- The fibre of a bundle over the circle is two-sided. -/
theorem isTwoSided_fibre : Canon.IsTwoSided (f ⁻¹' {b₀}) := by
  let i : ↥(f ⁻¹' {b₀}) × Ioo (-1 : ℝ) 1 → ℝ × ↥(f ⁻¹' {b₀}) := fun w => (w.2, w.1)
  have hi : IsOpenEmbedding i :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding
  have hπ := Real.pi_gt_three
  refine ⟨q ∘ i, .of_continuous_injective_isOpenMap (q.continuous.comp hi.continuous)
    (fun w w' h => hi.injective (injOn_cover hqf hqi ?_ ?_ h))
    (hq.isLocalHomeomorph.isOpenMap.comp hi.isOpenMap), fun y => hq0 y⟩
  · exact (abs_lt.2 w.2.2).trans (by linarith)
  · exact (abs_lt.2 w'.2.2).trans (by linarith)

include hqf hqs in
/-- The fibre of a bundle over the circle with connected fibre does not separate. -/
theorem isConnected_compl_fibre [ConnectedSpace ↥(f ⁻¹' {b₀})] :
    IsConnected (f ⁻¹' {b₀})ᶜ := by
  have hπ := Real.pi_pos
  have himg : (f ⁻¹' {b₀})ᶜ = q '' (Ioo 0 (2 * π) ×ˢ univ) := by
    ext x
    constructor
    · intro (hx : f x ≠ b₀)
      set s := Complex.arg (b₀⁻¹ * f x : Circle)
      have hs : f x = b₀ * Circle.exp s := by rw [Circle.exp_arg, mul_inv_cancel_left]
      have hs0 : s ≠ 0 := fun h => hx (by rw [hs, h, Circle.exp_zero, mul_one])
      have h1 := Complex.neg_pi_lt_arg (b₀⁻¹ * f x : Circle)
      have h2 := Complex.arg_le_pi (b₀⁻¹ * f x : Circle)
      rcases hs0.lt_or_gt with h | h
      · obtain ⟨y, hy⟩ := hqs x (s + 2 * π) (by
          rw [Circle.exp_add, Circle.exp_two_pi, mul_one, hs])
        exact ⟨_, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, hy⟩
      · obtain ⟨y, hy⟩ := hqs x s hs
        exact ⟨_, ⟨⟨h, by linarith⟩, mem_univ _⟩, hy⟩
    · rintro ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ h
      have h1 : b₀ * Circle.exp s = b₀ := (hqf (s, y)).symm.trans h
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 h1)
      have h2 : (0 : ℝ) < k := by
        by_contra hc
        nlinarith [hs.1, not_lt.1 hc]
      have h3 : (k : ℝ) < 1 := by
        by_contra hc
        nlinarith [hs.2, not_lt.1 hc]
      have h4 : 0 < k := by exact_mod_cast h2
      have h5 : k < 1 := by exact_mod_cast h3
      omega
  rw [himg]
  exact ((isConnected_Ioo (by linarith)).prod isConnected_univ).image _ q.continuous.continuousOn

end Cover

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The collars of the capped surface.**  Let zero surgery on a knot of positive genus `g` be
fibred, and let a closed surface of genus `g` with connected complement be the level of a smooth
map to the circle.  Then each small collar of the level is onto in its complement. -/
theorem eventually_isGroupoidOnto_collars {K : Canon.Knot} {g : ℕ} (hg : K.1.HasSeifertGenus g)
    (hg0 : 0 < g) (hM : IsZeroSurgery K.1.sphereImage M) (hfib : Manifold3.IsFibredOverCircle M)
    {φ : M → ℂ} (hφ : IsCircleSheet φ) (hS : IsSurfaceOfType g 0 {x | φ x = 1})
    (hc : IsConnected {x | φ x = 1}ᶜ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto {x | ∃ t ∈ Ioo 0 δ, hφ.toCircle x = Circle.exp t} {x | hφ.toCircle x ≠ 1} ∧
      IsGroupoidOnto {x | ∃ t ∈ Ioo (-δ) 0, hφ.toCircle x = Circle.exp t}
        {x | hφ.toCircle x ≠ 1} := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_of_chartedSpace
  -- the bundle, its fibre and its cover
  obtain ⟨f, F, _, hK, hF, hFc, hf⟩ := hfib
  have hf' : ∀ b, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := fun b => by
    obtain ⟨e, he⟩ := hf b
    obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
    exact ⟨e', he' ▸ he⟩
  obtain ⟨q, hq, hqf, hq0, hqi, hqs⟩ := Topology.CircleBundle.exists_cover_of_bundle f hf' 1
  obtain ⟨e₁, he₁⟩ := hf 1
  let h₁ := (e₁.preimageSingletonHomeomorph he₁).symm
  have : ConnectedSpace ↥(f ⁻¹' {1}) := h₁.surjective.connectedSpace h₁.continuous
  obtain ⟨-, hMo, -⟩ := hM.closedOrientable
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨oM⟩ := (Published3.Links.Orientable.isOrientableManifold_iff_isOrientableB (by simp)
    (𝓡 3) hMo.1).1 hMo
  obtain ⟨a, hFt⟩ := exists_isOfType_fibre oM hF hf
  replace hFt := hFt.of_homeomorph h₁
  have := hFt.pathConnectedSpace
  -- a surface in the class of the fibre
  have key : ∀ {ψ : M → ℂ} (hψ : IsCircleSheet ψ) (L : C(M, ℝ)),
      IsSurfaceOfType g 0 {x | ψ x = 1} → (∀ x, hψ.toCircle x = f x * Circle.exp (L x)) →
      ∃ ε > (0 : ℝ), ∀ δ ∈ Ioc 0 ε,
        IsGroupoidOnto {x | ∃ t ∈ Ioo 0 δ, hψ.toCircle x = Circle.exp t}
          {x | hψ.toCircle x ≠ 1} ∧
        IsGroupoidOnto {x | ∃ t ∈ Ioo (-δ) 0, hψ.toCircle x = Circle.exp t}
          {x | hψ.toCircle x ≠ 1} := by
    intro ψ hψ L hψS hL
    obtain ⟨U, e, hU, h1, he⟩ := exists_homeomorph_prod_of_isCircleSheet hψ
    have hS' : Surface.IsOfType ↥(hψ.toCircle ⁻¹' {1}) g 0 0 :=
      (isOfType_of_isSurfaceOfType hψS).of_homeomorph (Homeomorph.setCongr
        (Set.ext fun x => (hψ.toCircle_eq_one_iff (x := x)).symm))
    obtain ⟨-, -, -, -, -, -, -, -, hle⟩ := exists_liftedCollar hq hqf hqi hqs hL hU h1 he hFt hS'
      (r₀ := 0) (by simp)
    -- the genus of the fibre
    obtain ⟨-, hgen⟩ := exists_seifertGenus_le_of_nonseparating_surface_proved K.1.sphereImage
      (by
        obtain ⟨τ, -, ⟨hτ, -⟩, hcore, -⟩ := hM
        exact ⟨τ, hτ, hcore⟩) M hM a (f ⁻¹' {1}) hFt.isSurfaceOfType
      (isTwoSided_fibre hq hqf hq0 hqi) (isConnected_compl_fibre hqf hqs)
    obtain ⟨k, hk, hKk⟩ := hgen K.1 K.2 (AreAmbientIsotopic.refl _)
    obtain rfl := IsLeast.unique hKk hg
    obtain rfl : a = k := by
      unfold Surface.chiMinusOfType at hle
      omega
    simpa using isGroupoidOnto_compl_level hq hqf hqi hqs hL hU h1 he hFt hS'
  -- the class of the surface
  obtain ⟨y₀⟩ : Nonempty ↥(f ⁻¹' {1}) := inferInstance
  have hne : {x | φ x = 1}.Nonempty :=
    have := hS.connectedSpace
    nonempty_coe_sort.1 inferInstance
  obtain ⟨sgn, u, hsgn, hu⟩ := hM.exists_exp_mul_eq_zpow (x₀ := (y₀ : M)) hφ.toCircle f
    (hφ.surjective_circleDegreeHom hne hc _) (surjective_circleDegreeHom_of_cover hqf hq0 hqs y₀)
  rcases hsgn with rfl | rfl
  · obtain ⟨ε, hε, h⟩ := key hφ (-u) hS fun x => by
      rw [← zpow_one (f x), ← hu, ContinuousMap.neg_apply, Circle.exp_neg, mul_inv_cancel_comm]
    filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ using h δ hδ
  have hconj : ∀ x, hφ.conj.toCircle x = (hφ.toCircle x)⁻¹ := fun x =>
    Circle.ext (by rw [Circle.coe_inv_eq_conj]; rfl)
  have hlev : {x | (starRingEnd ℂ) (φ x) = 1} = {x | φ x = 1} := Set.ext fun x =>
    hφ.conj.toCircle_eq_one_iff.symm.trans
      ((by rw [hconj, inv_eq_one] : _ ↔ hφ.toCircle x = 1).trans hφ.toCircle_eq_one_iff)
  obtain ⟨ε, hε, h⟩ := key hφ.conj u (hlev.symm ▸ hS) fun x => by
    rw [hconj, ← inv_inj, inv_inv, mul_inv, ← zpow_neg_one (f x), ← hu, mul_inv_cancel_comm]
  have hset : ∀ J J' : Set ℝ, (∀ t, t ∈ J ↔ -t ∈ J') →
      {x | ∃ t ∈ J, hφ.toCircle x = Circle.exp t} =
        {x | ∃ t ∈ J', hφ.conj.toCircle x = Circle.exp t} := fun J J' hJ => Set.ext fun x => by
    show (∃ t ∈ J, _) ↔ ∃ t ∈ J', _
    simp only [hconj]
    exact ⟨fun ⟨t, ht, hx⟩ => ⟨-t, (hJ t).1 ht, by rw [hx, Circle.exp_neg]⟩,
      fun ⟨t, ht, hx⟩ => ⟨-t, (hJ _).2 (by rwa [neg_neg]),
        by rw [Circle.exp_neg, ← hx, inv_inv]⟩⟩
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
  obtain ⟨h1, h2⟩ := h δ hδ
  simp only [hconj, ne_eq, inv_eq_one] at h1 h2
  simp only [← hconj] at h1 h2
  rw [hset (Ioo 0 δ) (Ioo (-δ) 0) fun t => by simp [and_comm],
    hset (Ioo (-δ) 0) (Ioo 0 δ) fun t => by simp [and_comm, neg_lt]]
  exact ⟨h2, h1⟩

end FurtherTheorems.ZeroSurgery

end
