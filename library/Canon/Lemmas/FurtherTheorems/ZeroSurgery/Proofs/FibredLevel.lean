/-
A level in a fibred class with the genus of the fibre carries the fundamental group of its sides.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.CircleFibration.BandCollar
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Halves
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.OfGroup

/-!
# Levels with the genus of the fibre

Let `f` be a bundle over the circle with closed fibre `F`, covered by `ℝ × F`, and let `h` be a map
in the class of `f` with a level `h⁻¹ p` that is a product nearby and a closed surface of the genus
of `F`.  Each lift of the level to `ℝ × F` separates the two ends, so it projects to `F` by degree
one, and this is an isomorphism on fundamental groups, as surface groups are Hopfian.  So the lift
carries the fundamental group of `ℝ × F`, hence that of both of its sides, and the strip between
two lifts has the group of each.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_liftedCollar`
* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_liftedLevel`
* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_strip`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_compl_level`
-/

noncomputable section

open Set Function Topology Filter Surface FarFloer.FibredDetection
open scoped Real unitInterval

namespace FurtherTheorems.ZeroSurgery

/-- In a collar the part over a convex set of heights is an equivalence into that over a larger
one. -/
theorem isGroupoidEquiv_collar {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {c : S × Ioo (-1 : ℝ) 1 → X} (hc : IsEmbedding c) {J J' : Set ℝ} (hJ : Convex ℝ J)
    (hJ' : Convex ℝ J') (hJJ : J ⊆ J') (hne : J.Nonempty) (hJ1 : J' ⊆ Ioo (-1) 1) :
    IsGroupoidEquiv (c '' {z | (z.2 : ℝ) ∈ J}) (c '' {z | (z.2 : ℝ) ∈ J'}) := by
  obtain ⟨t₀, ht₀⟩ := hne
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have h0 : ∀ K : Set ℝ, c '' {z | (z.2 : ℝ) ∈ K} = ∅ := fun K =>
      eq_empty_of_forall_notMem fun _ ⟨z, _, _⟩ => hS.false z.1
    rw [h0, h0]
    exact .refl _
  let e₀ : S × Ioo (-1 : ℝ) 1 := (s₀, ⟨t₀, hJ1 (hJJ ht₀)⟩)
  have : Nonempty (S × Ioo (-1 : ℝ) 1) := ⟨e₀⟩
  have hconv : ∀ {K : Set ℝ}, Convex ℝ K → t₀ ∈ K → ∀ t ∈ K, ∀ u : I,
      (1 - u) * t + u * t₀ ∈ K := fun hK h0 t ht u => by
    simpa using hK ht h0 (sub_nonneg.2 u.2.2) u.2.1 (by ring)
  -- the push in the collar
  let m : I × (S × Ioo (-1 : ℝ) 1) → S × Ioo (-1 : ℝ) 1 := fun w =>
    (w.2.1, ⟨(1 - w.1) * w.2.2 + w.1 * t₀,
      hconv (convex_Ioo _ _) (hJ1 (hJJ ht₀)) _ w.2.2.2 w.1⟩)
  have hm : Continuous m := by
    refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  have hinv : ∀ z, invFun c (c z) = z := leftInverse_invFun hc.injective
  have hinvc : ContinuousOn (invFun c) (range c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (range c).domRestrict (invFun c) = hc.toHomeomorph.symm := by
      funext ⟨_, z, rfl⟩
      show invFun c (c z) = hc.toHomeomorph.symm (hc.toHomeomorph z)
      rw [hinv, Homeomorph.symm_apply_apply]
    rw [h1]
    exact hc.toHomeomorph.symm.continuous
  refine IsGroupoidEquiv.of_push (image_mono fun z hz => hJJ hz)
    (fun w => c (m (w.1, invFun c w.2))) ?_ ?_ ?_ ?_ ?_
  · refine hc.continuous.comp_continuousOn (hm.comp_continuousOn (continuousOn_fst.prodMk
      (hinvc.comp continuousOn_snd fun w hw => image_subset_range _ _ hw.2)))
  · rintro _ ⟨z, -, rfl⟩
    simp [m, hinv]
  · rintro u _ ⟨z, hz, rfl⟩
    exact ⟨_, by simpa [m, hinv] using hconv hJ' (hJJ ht₀) _ hz u, rfl⟩
  · rintro u _ ⟨z, hz, rfl⟩
    exact ⟨_, by simpa [m, hinv] using hconv hJ ht₀ _ hz u, rfl⟩
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨_, by simpa [m, hinv] using ht₀, rfl⟩

variable {N : Type} [TopologicalSpace N] [CompactSpace N] {f : C(N, Circle)}
  {b₀ : Circle} {q : C(ℝ × ↥(f ⁻¹' {b₀}), N)} (hq : IsCoveringMap q)
  (hqf : ∀ a, f (q a) = b₀ * Circle.exp a.1) (hqi : ∀ s y y', q (s, y) = q (s, y') → y = y')
  (hqs : ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x)
  {h : C(N, Circle)} {L : C(N, ℝ)} (hL : ∀ x, h x = f x * Circle.exp (L x))
  {p : Circle} {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U)
  {e : ↥(h ⁻¹' U) ≃ₜ ↥U × ↥(h ⁻¹' {p})} (he : ∀ x, ((e x).1 : Circle) = h x)

include hq hqf hqi hqs hL hU hp he in
/-- **The lifts of a closed level** have collars and project to the fibre onto on fundamental
groups.  The fibre is closed, and its complexity is at most that of the level. -/
theorem exists_liftedCollar {g n g' : ℕ} (hF : IsOfType ↥(f ⁻¹' {b₀}) g n 0)
    (hS : IsOfType ↥(h ⁻¹' {p}) g' 0 0) {r₀ : ℝ} (hr₀ : b₀ * Circle.exp r₀ = p) :
    ∃ (ε : ℝ) (c : ↥(h ⁻¹' {p}) × Ioo (-1 : ℝ) 1 → ℝ × ↥(f ⁻¹' {b₀})) (hc : IsOpenEmbedding c),
      0 < ε ∧ (∀ z, (c z).1 + L (q (c z)) - r₀ = ε * z.2) ∧
      range c = {a | |a.1 + L (q a) - r₀| < ε} ∧
      (∀ s, Surjective (FundamentalGroup.map (⟨fun s => (c (s, ⟨0, by norm_num⟩)).2,
        by have := hc.continuous; fun_prop⟩ : C(↥(h ⁻¹' {p}), ↥(f ⁻¹' {b₀}))) s)) ∧
      n = 0 ∧ chiMinusOfType g n ≤ chiMinusOfType g' 0 := by
  obtain ⟨ε, c, hε, hεπ, hc, hqc, hcF, hch, hc0, hrange⟩ :=
    Topology.CircleBundle.exists_band_collar hq.isLocalHomeomorph hqi f hqf hqs h L hL hU hp e he
      hr₀
  have := hF.pathConnectedSpace
  have := hS.pathConnectedSpace
  let z₀ : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  -- the level separates the ends
  have hlev : ∀ a : ℝ × ↥(f ⁻¹' {b₀}), a.1 + L (q a) = r₀ ↔ ∃ s, c (s, z₀) = a := fun a => by
    constructor
    · intro ha
      obtain ⟨⟨s, t⟩, rfl⟩ : a ∈ range c := hrange ▸ (by
        show |a.1 + L (q a) - r₀| < ε
        rw [ha, sub_self, abs_zero]; exact hε)
      have ht : ε * (t : ℝ) = 0 := by
        have := hcF (s, t)
        rw [ha, sub_self] at this
        exact this.symm
      obtain rfl : t = z₀ := Subtype.ext ((mul_eq_zero.1 ht).resolve_left hε.ne')
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      have := hcF (s, z₀)
      simp only [z₀, mul_zero] at this
      linarith
  let sw := Homeomorph.prodComm ℝ ↥(f ⁻¹' {b₀})
  let c' : ↥(h ⁻¹' {p}) × Ioo (-1 : ℝ) 1 → ↥(f ⁻¹' {b₀}) × ℝ := sw ∘ c
  have hc' : IsOpenEmbedding c' := sw.isOpenEmbedding.comp hc
  let pr : C(↥(h ⁻¹' {p}), ↥(f ⁻¹' {b₀})) :=
    ⟨fun s => (c (s, z₀)).2, by have := hc.continuous; fun_prop⟩
  have hlam : Continuous fun y : ↥(f ⁻¹' {b₀}) × ℝ => y.2 + L (q (y.2, y.1)) := by fun_prop
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |L x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp L.continuous)).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  obtain ⟨x₀⟩ := hF.connectedSpace.toNonempty
  obtain ⟨hsur, hn, hχ, -⟩ := hF.degreeOne_of_separates hS hc' (p := pr) (fun s => rfl)
    (A := {y | y.2 + L (q (y.2, y.1)) < r₀}) (B := {y | r₀ < y.2 + L (q (y.2, y.1))})
    (isOpen_lt hlam continuous_const) (isOpen_lt continuous_const hlam)
    (disjoint_left.2 fun y (h1 : _ < r₀) (h2 : r₀ < _) => lt_asymm h1 h2) (by
      ext y
      have hy := hlev (y.2, y.1)
      constructor
      · rintro (h1 | h1) ⟨s, rfl⟩
        · exact absurd (hy.2 ⟨s, rfl⟩) (ne_of_lt h1)
        · exact absurd (hy.2 ⟨s, rfl⟩) (ne_of_gt h1)
      · intro h1
        rcases lt_trichotomy (y.2 + L (q (y.2, y.1))) r₀ with h2 | h2 | h2
        · exact .inl h2
        · obtain ⟨s, hs⟩ := hy.1 h2
          exact absurd ⟨s, congrArg sw hs⟩ h1
        · exact .inr h2)
    (x := x₀) (R := M + |r₀| + 1) fun t ht => by
      have h1 := abs_le.1 (hM (q (-t, x₀)))
      have h2 := abs_le.1 (hM (q (t, x₀)))
      constructor
      · show -t + L (q (-t, x₀)) < r₀
        linarith [neg_abs_le r₀]
      · show r₀ < t + L (q (t, x₀))
        linarith [le_abs_self r₀]
  exact ⟨ε, c, hc, hε, hcF, hrange, hsur, hn.1 rfl, hχ⟩

variable {g : ℕ} (hF : IsOfType ↥(f ⁻¹' {b₀}) g 0 0) (hS : IsOfType ↥(h ⁻¹' {p}) g 0 0)

include hq hqf hqi hqs hF hL hU hp he hS in
/-- **A lifted level carries the fundamental group**, and so do the strips beside it. -/
theorem isGroupoidEquiv_liftedLevel {r₀ : ℝ} (hr₀ : b₀ * Circle.exp r₀ = p) :
    ∃ ε > (0 : ℝ), ∀ J : Set ℝ, Convex ℝ J → J.Nonempty → (∀ t ∈ J, |t - r₀| < ε) →
      IsGroupoidEquiv {a : ℝ × ↥(f ⁻¹' {b₀}) | a.1 + L (q a) ∈ J} univ := by
  obtain ⟨ε, c, hc, hε, hcF, hrange, hsur, -⟩ :=
    exists_liftedCollar hq hqf hqi hqs hL hU hp he hF hS hr₀
  have := hF.pathConnectedSpace
  have := hS.pathConnectedSpace
  let z₀ : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let pr : C(↥(h ⁻¹' {p}), ↥(f ⁻¹' {b₀})) :=
    ⟨fun s => (c (s, z₀)).2, by have := hc.continuous; fun_prop⟩
  -- the level carries the fundamental group
  have hcore : IsGroupoidEquiv (c '' {z | (z.2 : ℝ) ∈ ({0} : Set ℝ)}) univ := by
    have himg : c '' {z | (z.2 : ℝ) ∈ ({0} : Set ℝ)} = range fun s => c (s, z₀) := by
      refine Subset.antisymm ?_ (range_subset_iff.2 fun s => ⟨_, rfl, rfl⟩)
      rintro _ ⟨⟨s, t⟩, ht, rfl⟩
      exact ⟨s, congrArg (fun u => c (s, u)) (Subtype.ext (Eq.symm ht))⟩
    rw [himg]
    have hmid : IsEmbedding fun s => c (s, z₀) := hc.isEmbedding.comp (isEmbedding_prodMkLeft z₀)
    let Θ := hmid.toHomeomorph
    refine isGroupoidEquiv_univ_of_bijective
      (isPathConnected_range hmid.continuous) fun a => ?_
    obtain ⟨s, rfl⟩ := Θ.surjective a
    let ι : C(↥(range fun s => c (s, z₀)), ℝ × ↥(f ⁻¹' {b₀})) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let pF : C(ℝ × ↥(f ⁻¹' {b₀}), ↥(f ⁻¹' {b₀})) := .snd
    let E : ContinuousMap.HomotopyEquiv (ℝ × ↥(f ⁻¹' {b₀})) ↥(f ⁻¹' {b₀}) :=
      ⟨pF, ⟨fun x => (0, x), by fun_prop⟩,
        ⟨{ toFun := fun u => ((u.1 : ℝ) * u.2.1, u.2.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun u => by simp [pF]
           map_one_left := fun u => by simp }⟩,
        ⟨ContinuousMap.Homotopy.refl _⟩⟩
    have hpr : Bijective (FundamentalGroup.map pF (Θ s : ℝ × ↥(f ⁻¹' {b₀}))) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective _ _
    let θ : C(↥(h ⁻¹' {p}), ↥(range fun s => c (s, z₀))) := Θ
    have hΘ : Bijective (FundamentalGroup.map θ s) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
        Θ.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _
    have hψ : Bijective (FundamentalGroup.map pr s) :=
      hF.bijective_of_surjective_closed hS (hsur s)
    have key : ∀ γ, FundamentalGroup.map pr s γ = FundamentalGroup.map pF (Θ s : ℝ × _)
        (FundamentalGroup.map ι (Θ s)
          (FundamentalGroup.map θ s γ)) := fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    have h1 : Bijective fun γ => FundamentalGroup.map ι (Θ s)
        (FundamentalGroup.map θ s γ) :=
      (Bijective.of_comp_iff' hpr _).1 (by
        rw [show (FundamentalGroup.map pF (Θ s : ℝ × ↥(f ⁻¹' {b₀})) ∘ fun γ =>
          FundamentalGroup.map ι (Θ s) (FundamentalGroup.map θ s γ)) =
          FundamentalGroup.map pr s from funext fun γ => (key γ).symm]
        exact hψ)
    exact (Bijective.of_comp_iff _ hΘ).1 h1
  have hall : IsGroupoidEquiv (c '' {z | (z.2 : ℝ) ∈ Ioo (-1 : ℝ) 1}) univ :=
    hcore.of_subset (isGroupoidEquiv_collar hc.isEmbedding (convex_singleton 0) (convex_Ioo _ _)
      (singleton_subset_iff.2 (by norm_num)) (singleton_nonempty 0) subset_rfl).toIsGroupoidOnto
      (subset_univ _)
  refine ⟨ε, hε, fun J hJ hne hJε => ?_⟩
  have hJ1 : (fun t : ℝ => r₀ + ε * t) ⁻¹' J ⊆ Ioo (-1) 1 := fun t ht => by
    have := hJε _ ht
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε] at this
    exact abs_lt.1 (lt_of_mul_lt_mul_left (by linarith) hε.le)
  have h1 := (isGroupoidEquiv_collar hc.isEmbedding (J := (fun t : ℝ => r₀ + ε * t) ⁻¹' J) ?_
    (convex_Ioo _ _) hJ1 ?_ subset_rfl).trans hall
  · convert h1 using 1
    ext a
    constructor
    · intro ha
      obtain ⟨z, rfl⟩ : a ∈ range c := hrange ▸ hJε _ ha
      refine ⟨z, ?_, rfl⟩
      show r₀ + ε * z.2 ∈ J
      rw [← hcF z, add_sub_cancel]
      exact ha
    · rintro ⟨z, hz, rfl⟩
      have hz' : r₀ + ε * z.2 ∈ J := hz
      rwa [← hcF z, add_sub_cancel] at hz'
  · intro s hs t ht u v hu hv huv
    show r₀ + ε * (u • s + v • t) ∈ J
    have := hJ hs ht hu hv huv
    simp only [smul_eq_mul] at this ⊢
    rwa [show r₀ + ε * (u * s + v * t) = u * (r₀ + ε * s) + v * (r₀ + ε * t) by
      linear_combination (-r₀) * huv]
  · obtain ⟨t, ht⟩ := hne
    exact ⟨(t - r₀) / ε, by
      show r₀ + ε * ((t - r₀) / ε) ∈ J
      rwa [mul_div_cancel₀ _ hε.ne', add_sub_cancel]⟩

include hq hqf hqi hqs hF hL hU hp he hS in
/-- **The strip between two neighbouring lifts of the level** has the fundamental group of each. -/
theorem isGroupoidEquiv_strip {r₀ : ℝ} (hr₀ : b₀ * Circle.exp r₀ = p) :
    ∃ ε > (0 : ℝ), ∀ δ ∈ Ioc 0 ε,
      IsGroupoidEquiv {a : ℝ × ↥(f ⁻¹' {b₀}) | a.1 + L (q a) ∈ Ioo r₀ (r₀ + δ)}
        {a | a.1 + L (q a) ∈ Ioo r₀ (r₀ + 2 * π)} ∧
      IsGroupoidEquiv {a : ℝ × ↥(f ⁻¹' {b₀}) | a.1 + L (q a) ∈ Ioo (r₀ + 2 * π - δ) (r₀ + 2 * π)}
        {a | a.1 + L (q a) ∈ Ioo r₀ (r₀ + 2 * π)} := by
  obtain ⟨ε₀, hε₀, h₀⟩ := isGroupoidEquiv_liftedLevel hq hqf hqi hqs hL hU hp he hF hS hr₀
  obtain ⟨ε₁, hε₁, h₁⟩ := isGroupoidEquiv_liftedLevel hq hqf hqi hqs hL hU hp he hF hS
    (r₀ := r₀ + 2 * π) (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one, hr₀])
  have hπ := Real.pi_gt_three
  have hlam : Continuous fun a : ℝ × ↥(f ⁻¹' {b₀}) => a.1 + L (q a) := by fun_prop
  refine ⟨min 1 (min ε₀ ε₁), by positivity, fun δ hδ => ?_⟩
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδ0 : δ ≤ ε₀ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ ε₁ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpos := hδ.1
  set b := r₀ + 2 * π
  -- the open half spaces
  let D : ℝ → Set (ℝ × ↥(f ⁻¹' {b₀})) := fun t => {a | a.1 + L (q a) < t}
  let V : ℝ → Set (ℝ × ↥(f ⁻¹' {b₀})) := fun t => {a | t < a.1 + L (q a)}
  have hD : ∀ t, IsOpen (D t) := fun t => isOpen_lt hlam continuous_const
  have hV : ∀ t, IsOpen (V t) := fun t => isOpen_lt continuous_const hlam
  have hcap : ∀ s t, D t ∩ V s = {a | a.1 + L (q a) ∈ Ioo s t} := fun s t =>
    Set.ext fun a => and_comm
  have hcup : ∀ {s t}, s < t → D t ∪ V s = univ := fun {s t} hst =>
    eq_univ_of_forall fun a => (lt_or_ge (a.1 + L (q a)) t).imp id fun h => hst.trans_le h
  have hlow : IsGroupoidEquiv {a : ℝ × ↥(f ⁻¹' {b₀}) | a.1 + L (q a) ∈ Ioo r₀ (r₀ + δ)} univ :=
    h₀ _ (convex_Ioo _ _) (nonempty_Ioo.2 (by linarith)) fun t ht =>
      abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhigh : IsGroupoidEquiv {a : ℝ × ↥(f ⁻¹' {b₀}) | a.1 + L (q a) ∈ Ioo (b - δ) b} univ :=
    h₁ _ (convex_Ioo _ _) (nonempty_Ioo.2 (by linarith)) fun t ht =>
      abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb : b = r₀ + 2 * π := rfl
  rw [← hcap, ← hcup (show r₀ < r₀ + δ by linarith)] at hlow
  rw [← hcap, ← hcup (show b - δ < b by linarith)] at hhigh
  rw [← hcap, ← hcap, ← hcap]
  have hstrip : D b ∩ V r₀ ∪ V (b - δ) = V r₀ := Set.ext fun a => by
    show (a.1 + L (q a) < b ∧ r₀ < a.1 + L (q a)) ∨ b - δ < a.1 + L (q a) ↔ r₀ < a.1 + L (q a)
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      exact (lt_or_ge (a.1 + L (q a)) b).imp (fun h' => ⟨h', h⟩) fun h' => by linarith
  have hstrip' : D b ∩ V r₀ ∪ D (r₀ + δ) = D b := Set.ext fun a => by
    show (a.1 + L (q a) < b ∧ r₀ < a.1 + L (q a)) ∨ a.1 + L (q a) < r₀ + δ ↔ a.1 + L (q a) < b
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      exact (lt_or_ge r₀ (a.1 + L (q a))).imp (fun h' => ⟨h, h'⟩) fun h' => by linarith
  constructor
  · refine isGroupoidEquiv_of_common (isGroupoidEquiv_half (hD _) (hV _) hlow) ?_
      (inter_subset_inter_left _ fun a (ha : _ < r₀ + δ) => show _ < b by linarith)
    refine hstrip.subst (motive := IsGroupoidEquiv (D b ∩ V r₀))
      (IsGroupoidEquiv.union ((hD _).inter (hV _)) (hV _) ?_)
    rw [show D b ∩ V r₀ ∩ V (b - δ) = D b ∩ V (b - δ) from Set.ext fun a =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, show r₀ < _ by linarith [show b - δ < _ from h.2]⟩,
        h.2⟩⟩]
    exact isGroupoidEquiv_half (hD _) (hV _) hhigh
  · have hhalf : ∀ {A B : Set (ℝ × ↥(f ⁻¹' {b₀}))}, IsOpen A → IsOpen B →
        IsGroupoidEquiv (A ∩ B) (A ∪ B) → IsGroupoidEquiv (A ∩ B) A := fun {A B} hA hB h => by
      rw [inter_comm, union_comm] at h
      rw [inter_comm]
      exact isGroupoidEquiv_half hB hA h
    refine isGroupoidEquiv_of_common (hhalf (hD _) (hV _) hhigh) ?_
      (inter_subset_inter_right _ fun a (ha : b - δ < _) => show r₀ < _ by linarith)
    refine hstrip'.subst (motive := IsGroupoidEquiv (D b ∩ V r₀))
      (IsGroupoidEquiv.union ((hD _).inter (hV _)) (hD _) ?_)
    rw [show D b ∩ V r₀ ∩ D (r₀ + δ) = D (r₀ + δ) ∩ V r₀ from Set.ext fun a =>
      ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨show _ < b by linarith [show _ < r₀ + δ from h.1], h.2⟩,
        h.1⟩⟩]
    exact hhalf (hD _) (hV _) hlow

/-- An onto inclusion in a part of a covering space over which the paths of a set lift is onto
below. -/
theorem isGroupoidOnto_of_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : C(Y, X)} {A' S' : Set Y} {A B : Set X} (h : IsGroupoidOnto A' S') (hAB : A ⊆ B)
    (hS : ∀ y ∈ S', q y ∈ B) (hA : ∀ y ∈ S', y ∈ A' ↔ q y ∈ A)
    (hlift : ∀ x ∈ B, ∃ y ∈ S', q y = x)
    (hpath : ∀ {x x' : X} (γ : Path x x'), (∀ t, γ t ∈ B) → ∀ y ∈ S', q y = x →
      ∃ (y' : Y) (Γ : Path y y'), (∀ t, q (Γ t) = γ t) ∧ ∀ t, Γ t ∈ S') :
    IsGroupoidOnto A B where
  subset := hAB
  joined b hb := by
    obtain ⟨y, hy, rfl⟩ := hlift b hb
    obtain ⟨a, ha, η, hη⟩ := h.joined y hy
    exact ⟨q a, (hA a (h.subset ha)).1 ha, η.map q.continuous, fun t => hS _ (hη t)⟩
  onto {a a'} ha ha' γ hγ := by
    obtain ⟨y, hy, rfl⟩ := hlift a (hAB ha)
    obtain ⟨y', Γ, hΓ, hΓS⟩ := hpath γ hγ y hy rfl
    obtain rfl : q y' = a' := by simpa using hΓ 1
    obtain ⟨ξ, hξ, hom⟩ := h.onto ((hA y hy).2 ha)
      ((hA y' (by simpa using hΓS 1)).2 ha') Γ hΓS
    refine ⟨ξ.map q.continuous, fun t => (hA _ (h.subset (hξ t))).1 (hξ t), ?_⟩
    obtain ⟨F, hF⟩ := hom.exists_homotopy
    rw [show γ = Γ.map q.continuous from Path.ext (funext fun t => (hΓ t).symm)]
    exact Path.HomotopicIn.of_homotopy (F.map q) fun z => hS _ (hF z)

include hq hqf hqi hqs hF hL hU hp he hS in
/-- **The complement of the level** has its fundamental groupoid carried by each of the two collars
of the level. -/
theorem isGroupoidOnto_compl_level :
    ∃ ε > (0 : ℝ), ∀ δ ∈ Ioc 0 ε,
      IsGroupoidOnto {x | ∃ t ∈ Ioo 0 δ, h x = p * Circle.exp t} {x | h x ≠ p} ∧
      IsGroupoidOnto {x | ∃ t ∈ Ioo (-δ) 0, h x = p * Circle.exp t} {x | h x ≠ p} := by
  have hπ := Real.pi_gt_three
  set r₀ : ℝ := Complex.arg (b₀⁻¹ * p : Circle)
  have hr₀ : b₀ * Circle.exp r₀ = p := by rw [Circle.exp_arg, mul_inv_cancel_left]
  obtain ⟨ε, hε, hstrip⟩ := isGroupoidEquiv_strip hq hqf hqi hqs hL hU hp he hF hS hr₀
  have hlam : Continuous fun a : ℝ × ↥(f ⁻¹' {b₀}) => a.1 + L (q a) := by fun_prop
  have hh : ∀ a, h (q a) = p * Circle.exp (a.1 + L (q a) - r₀) := fun a => by
    rw [hL, hqf, ← hr₀, mul_assoc, mul_assoc, ← Circle.exp_add, ← Circle.exp_add]
    congr 2
    ring
  have hne : ∀ a, h (q a) = p ↔ ∃ k : ℤ, a.1 + L (q a) = r₀ + k * (2 * π) := fun a => by
    rw [hh, mul_eq_left, Circle.exp_eq_one]
    exact exists_congr fun k => sub_eq_iff_eq_add'
  have hin : ∀ a : ℝ × ↥(f ⁻¹' {b₀}), a.1 + L (q a) ∈ Ioo r₀ (r₀ + 2 * π) → h (q a) ≠ p :=
    fun a ha h1 => by
      obtain ⟨k, hk⟩ := (hne a).1 h1
      rw [hk] at ha
      have h2 : (0 : ℝ) < k := by
        by_contra hc
        nlinarith [ha.1, not_lt.1 hc]
      have h3 : (k : ℝ) < 1 := by
        by_contra hc
        nlinarith [ha.2, not_lt.1 hc]
      have h4 : 0 < k := by exact_mod_cast h2
      have h5 : k < 1 := by exact_mod_cast h3
      omega
  have hlift : ∀ x, h x ≠ p → ∃ a, a.1 + L (q a) ∈ Ioo r₀ (r₀ + 2 * π) ∧ q a = x := fun x hx => by
    -- the angle from the level in `[0, 2π)`
    set u : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (p⁻¹ * h x : Circle))
    have hu := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (p⁻¹ * h x : Circle))
    rw [zero_add] at hu
    have hexp : p * Circle.exp u = h x := by
      have h1 : Circle.exp u = Circle.exp (Complex.arg (p⁻¹ * h x : Circle)) := by
        refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0
          (Complex.arg (p⁻¹ * h x : Circle)), ?_⟩
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (Complex.arg (p⁻¹ * h x : Circle))
        rw [zsmul_eq_mul] at this
        rw [Int.cast_neg, neg_mul]
        linarith
      rw [h1, Circle.exp_arg, mul_inv_cancel_left]
    have hu0 : u ≠ 0 := fun h0 => hx (by rw [← hexp, h0, Circle.exp_zero, mul_one])
    obtain ⟨y, hy⟩ := hqs x (r₀ + u - L x) (by
      rw [Circle.exp_sub, Circle.exp_add, mul_div_assoc', ← mul_assoc, hr₀, hexp, hL,
        mul_div_cancel_right])
    refine ⟨(r₀ + u - L x, y), ?_, hy⟩
    rw [hy, sub_add_cancel]
    exact ⟨by linarith [hu.1.lt_of_ne' hu0], by linarith [hu.2]⟩
  have hpath : ∀ {x x' : N} (γ : Path x x'), (∀ t, γ t ∈ {x | h x ≠ p}) →
      ∀ a ∈ {a : ℝ × ↥(f ⁻¹' {b₀}) | a.1 + L (q a) ∈ Ioo r₀ (r₀ + 2 * π)}, q a = x →
      ∃ (a' : ℝ × ↥(f ⁻¹' {b₀})) (Γ : Path a a'), (∀ t, q (Γ t) = γ t) ∧
        ∀ t, Γ t ∈ {a : ℝ × ↥(f ⁻¹' {b₀}) | a.1 + L (q a) ∈ Ioo r₀ (r₀ + 2 * π)} := by
    intro x x' γ hγ a ha hax
    obtain ⟨Γ, hΓ, hΓ0⟩ := hq.exists_path_lifts γ.toContinuousMap a (by simp [hax])
    have hqΓ : ∀ t, q (Γ t) = γ t := congrFun hΓ
    refine ⟨Γ 1, ⟨Γ, hΓ0, rfl⟩, hqΓ, fun t => ?_⟩
    -- the lift stays between the two levels
    have hconn : IsPreconnected (range fun t : I => (Γ t).1 + L (q (Γ t))) :=
      isPreconnected_range (hlam.comp Γ.continuous)
    have hmem0 : a.1 + L (q a) ∈ range fun t : I => (Γ t).1 + L (q (Γ t)) := ⟨0, by simp [hΓ0]⟩
    have hoff : ∀ k : ℤ, r₀ + k * (2 * π) ∉ range fun t : I => (Γ t).1 + L (q (Γ t)) :=
      fun k ⟨t, ht⟩ => hγ t (hqΓ t ▸ (hne (Γ t)).2 ⟨k, ht⟩)
    constructor
    · by_contra hlt
      exact hoff 0 (hconn.Icc_subset ⟨t, rfl⟩ hmem0
        ⟨by simpa using not_lt.1 hlt, by simpa using ha.1.le⟩)
    · by_contra hlt
      exact hoff 1 (hconn.Icc_subset hmem0 ⟨t, rfl⟩
        ⟨by simpa using ha.2.le, by simpa using not_lt.1 hlt⟩)
  refine ⟨min ε π, by positivity, fun δ hδ => ?_⟩
  obtain ⟨h1, h2⟩ := hstrip δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδπ : δ ≤ π := hδ.2.trans (min_le_right _ _)
  -- angles in a short interval are read off
  have huniq : ∀ {s t : ℝ}, |s - t| < 2 * π → p * Circle.exp s = p * Circle.exp t → s = t :=
    fun {s t} hst heq => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (mul_left_cancel heq)
      rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hst
      have h3 : |(k : ℝ)| < 1 := by
        by_contra hc
        nlinarith [not_lt.1 hc]
      have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      simp [hk, this]
  refine ⟨isGroupoidOnto_of_lift h1.toIsGroupoidOnto ?_ hin (fun a ha => ?_) hlift hpath,
    isGroupoidOnto_of_lift h2.toIsGroupoidOnto ?_ hin (fun a ha => ?_) hlift hpath⟩
  · rintro x ⟨t, ht, hx⟩ hxp
    have := huniq (s := t) (t := 0) (by
      rw [sub_zero, abs_of_pos ht.1]; linarith [ht.2]) (by rw [← hx, hxp]; simp)
    linarith [ht.1]
  · constructor
    · intro ha'
      exact ⟨a.1 + L (q a) - r₀, ⟨by linarith [ha'.1], by linarith [ha'.2]⟩, hh a⟩
    · rintro ⟨t, ht, hx⟩
      rw [hh a] at hx
      have := huniq (abs_lt.2 ⟨by linarith [ha.1, ht.2], by linarith [ha.2, ht.1]⟩) hx
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rintro x ⟨t, ht, hx⟩ hxp
    have := huniq (s := t) (t := 0) (by
      rw [sub_zero, abs_of_neg ht.2]; linarith [ht.1]) (by rw [← hx, hxp]; simp)
    linarith [ht.2]
  · constructor
    · intro ha'
      refine ⟨a.1 + L (q a) - r₀ - 2 * π, ⟨by linarith [ha'.1], by linarith [ha'.2]⟩, ?_⟩
      rw [hh a, Circle.exp_sub _ (2 * π), Circle.exp_two_pi, div_one]
    · rintro ⟨t, ht, hx⟩
      rw [hh a, ← mul_one (Circle.exp t), ← Circle.exp_two_pi, ← Circle.exp_add] at hx
      have := huniq (abs_lt.2 ⟨by linarith [ha.1, ht.2], by linarith [ha.2, ht.1]⟩) hx
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end FurtherTheorems.ZeroSurgery

end
