/-
Maps to the circle on the product piece of a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegularSides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.Topology.CircleDegree

/-!
# Maps to the circle on the product piece of a closure

Two maps to the circle on the product piece of a closure that have one regular fibre there, the
product of the interval and an arc of the auxiliary surface, have one class, if they turn equally
often along a boundary circle, and do turn there.

## Main results

* `InstantonKnot.exists_log_product`
-/

open Set Filter Topology Sutured
open FurtherProofs.PropertyP (IsCircleMap)
open scoped ComplexConjugate Manifold ContDiff

namespace FurtherProofs.InstantonKnot

/-- Maps to the circle on a product that have one class inside have one class. -/
theorem sameClassOn_univ_of_inner {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (hT : TopManifold.IsTopologicalManifold 2 T) {f g : Icc (-1 : ℝ) 1 × T → ℂ}
    (hf : Continuous f) (hf1 : ∀ x, ‖f x‖ = 1) (hg : Continuous g) (hg1 : ∀ x, ‖g x‖ = 1)
    (h : SameClassOn {x | |(x.1 : ℝ)| < 1 ∧ x.2 ∉ TopManifold.boundary 2 T} f g) :
    SameClassOn univ f g := by
  obtain ⟨G, hG0, hG1, -⟩ := TopManifold.exists_push_off_boundary hT
  have hmem (t : Icc (-1 : ℝ) 1) (s : unitInterval) :
      (t : ℝ) * (1 - s / 2) ∈ Icc (-1 : ℝ) 1 ∧ (s = 1 → |(t : ℝ) * (1 - s / 2)| < 1) := by
    have h1 := t.2
    have h2 := s.2
    refine ⟨⟨by nlinarith [h1.1, h1.2, h2.1, h2.2], by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩, ?_⟩
    rintro rfl
    rw [abs_lt, Set.Icc.coe_one]
    constructor <;> linarith [h1.1, h1.2]
  let Γ : C(Icc (-1 : ℝ) 1 × T, Icc (-1 : ℝ) 1 × T) :=
    ⟨fun x => (⟨_, (hmem x.1 1).1⟩, G (x.2, 1)), by fun_prop⟩
  have hΓ : (ContinuousMap.id _).Homotopic Γ :=
    ⟨{ toFun := fun q => (⟨_, (hmem q.2.1 q.1).1⟩, G (q.2.2, q.1))
       continuous_toFun := by fun_prop
       map_zero_left := fun x => by
        refine Prod.ext (Subtype.ext ?_) (hG0 _)
        simp
       map_one_left := fun x => rfl }⟩
  have h1 := h.comp (t := univ) Γ.continuous.continuousOn fun x _ =>
    ⟨(hmem x.1 1).2 rfl, hG1 _⟩
  exact ((SameClassOn.of_homotopic hΓ hf hf1).trans h1).trans
    (SameClassOn.of_homotopic hΓ hg hg1).symm

/-- The degree of the conjugate of a map of the circle, up to an exponential factor. -/
theorem degree_eq_neg {E E' : C(Circle, Circle)} {l : Circle → ℝ} (hl : Continuous l)
    (h : ∀ z, E' z = (E z)⁻¹ * Circle.exp (l z)) : Circle.degree E' = -Circle.degree E := by
  obtain ⟨F, hF⟩ := Circle.exists_lift E
  refine Circle.degree_eq_of_lift (F := fun t => -F t + l (Circle.exp t)) (t := 0) (by fun_prop)
    (fun t => by rw [h, ← hF, Circle.exp_add, Circle.exp_neg]) ?_
  rw [Circle.lift_add_two_pi F.continuous hF, Circle.exp_add, Circle.exp_two_pi, mul_one]
  push_cast
  ring

section Sides

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- Inside the product piece the two sides of a regular fibre are connected. -/
theorem exists_isConnected_sides_inclT (C : γ.Closure oY) {θ : Y → ℂ} (hθ : IsCircleMap θ)
    {p : Icc (-1 : ℝ) 1 × C.T} (hp : |(p.1 : ℝ)| < 1) (hb : p.2 ∉ TopManifold.boundary 2 C.T)
    (h1 : θ (C.inclT p) = 1) (hr : Manifold.angularForm (𝓡 3) θ (C.inclT p) ≠ 0)
    {W : Set (Icc (-1 : ℝ) 1 × C.T)} (hW : W ∈ 𝓝 p) :
    ∃ N ⊆ W, N ∈ 𝓝 p ∧ IsConnected (N ∩ {x | 0 < (θ (C.inclT x)).im}) ∧
      IsConnected (N ∩ {x | (θ (C.inclT x)).im < 0}) := by
  have := C.isOfType.compactSpace
  -- the rest of the closure
  let K : Set Y := range C.inclM ∪ C.inclT '' {q | 1 ≤ |(q.1 : ℝ)|}
  have hK : IsClosed K := (isCompact_range C.inclM.continuous).isClosed.union
    ((isClosed_le continuous_const (by fun_prop)).isCompact.image C.inclT.continuous).isClosed
  have hinj : ∀ q q', C.inclT q ∉ K → C.inclT q = C.inclT q' → q = q' := fun q q' hq h => by
    have h1 : ∀ q, C.inclT q ∉ K → (q.1 : ℝ) ≠ -1 := fun q hq h => hq (.inr ⟨q, by
      show 1 ≤ |(q.1 : ℝ)|
      rw [h]
      norm_num, rfl⟩)
    exact C.injOn_inclT_plus (h1 q hq) (h1 q' (h ▸ hq)) h
  have hpK : C.inclT p ∉ K := by
    have hp' := abs_lt.1 hp
    rintro (⟨x, hx⟩ | ⟨q, hq, hqp⟩)
    · have key : ∃ i z, p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ)) := by
        by_cases hxm : x ∈ γ.rMinus
        · exact C.meet_minus x (fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h hxm) p.1
            hp'.2.ne p.2 hx
        · exact C.meet_plus x hxm p.1 hp'.1.ne' p.2 hx
      obtain ⟨i, z, hz, -⟩ := key
      rw [C.boundary_eq, hz] at hb
      exact hb (mem_iUnion.2 ⟨i, z, rfl⟩)
    · have hne : q ≠ p := fun h => (h ▸ hq : 1 ≤ |(p.1 : ℝ)|).not_gt hp
      by_cases hq1 : (q.1 : ℝ) = -1
      · exact hne (C.injOn_inclT_minus (show (q.1 : ℝ) ≠ 1 by rw [hq1]; norm_num) hp'.2.ne hqp)
      · exact hne (C.injOn_inclT_plus hq1 hp'.1.ne' hqp)
  have hU : Kᶜ ∩ (C.inclT '' (interior W)ᶜ)ᶜ ∈ 𝓝 (C.inclT p) :=
    (hK.isOpen_compl.inter (isOpen_interior.isClosed_compl.isCompact.image
      C.inclT.continuous).isClosed.isOpen_compl).mem_nhds ⟨hpK, fun ⟨q, hq, hqp⟩ =>
        hq (hinj p q hpK hqp.symm ▸ mem_interior_iff_mem_nhds.2 hW)⟩
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (θ y).im) (C.inclT p) ≠ 0 := fun h0 => hr (by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim _ _)
    rw [hv, angularForm_eq_im h1, ← mfderiv_im (hθ.contMDiff.mdifferentiableAt (by simp)), h0]
    exact mul_zero _)
  obtain ⟨N, hNU, hN, hpos, hneg⟩ := exists_isConnected_sides
    (Complex.imCLM.contDiff.contMDiff.comp hθ.contMDiff).contMDiffAt
    (show (θ (C.inclT p)).im = 0 by rw [h1, Complex.one_im]) hd hU
  have hpre : ∀ S ⊆ N, IsConnected S → IsConnected (C.inclT ⁻¹' S) := fun S hSN hS => by
    have hmem : ∀ y ∈ S, ∃ q, C.inclT q = y := fun y hy =>
      (C.cover.superset (mem_univ y)).resolve_left fun h => (hNU (hSN hy)).1 (.inl h)
    obtain ⟨y, hy⟩ := hS.nonempty
    obtain ⟨q, rfl⟩ := hmem y hy
    have hg : (univ : Set S) ⊆ range (S.restrictPreimage C.inclT) := fun y _ =>
      let ⟨q, hq⟩ := hmem y y.2
      ⟨⟨q, (hq.symm ▸ y.2 : C.inclT q ∈ S)⟩, Subtype.ext hq⟩
    have := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
    exact ⟨⟨q, hy⟩, isPreconnected_iff_preconnectedSpace.2 ⟨
      isPreconnected_univ.preimage_of_isClosedMap
        (fun q q' h => Subtype.ext (hinj q q' (hNU (hSN q.2)).1 (congrArg Subtype.val h)))
        (C.inclT.continuous.isClosedMap.restrictPreimage S) hg⟩⟩
  exact ⟨C.inclT ⁻¹' N, fun x hx => interior_subset (by_contra fun hxW => (hNU hx).2 ⟨x, hxW, rfl⟩),
    C.inclT.continuous.continuousAt hN, hpre _ inter_subset_left hpos,
    hpre _ inter_subset_left hneg⟩

end Sides

/-- **Two maps to the circle on the product piece of a closure** with one fibre `[-1, 1] × a`, for
an arc `a` of the auxiliary surface, have one class. -/
theorem exists_log_product {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ : SuturedManifold o} {γ' : SuturedManifold o'}
    {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} (C : γ.Closure oY) (D : γ'.Closure oZ) {τ : C.T ≃ₜ D.T}
    {θ : Y → ℂ} {θ' : Z → ℂ} (hθ : IsCircleMap θ)
    (hr : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) (hθ' : IsCircleMap θ')
    (hr' : ∀ y, θ' y = 1 → Manifold.angularForm (𝓡 3) θ' y ≠ 0) {a : C(unitInterval, C.T)}
    (hab : ∀ s, a s ∈ TopManifold.boundary 2 C.T ↔ s = 0 ∨ s = 1)
    (h : ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| < 1 → ∀ y, θ (C.inclT (t, y)) = 1 ↔ y ∈ range a)
    (h' : ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| < 1 → ∀ y, θ' (D.inclT (t, τ y)) = 1 ↔ y ∈ range a)
    (i : Fin γ.numAnnuli) {E E' : C(Circle, Circle)}
    (hE : ∀ z, (E z : ℂ) = θ (C.inclT (⟨0, by norm_num⟩, C.edge i z)))
    (hE' : ∀ z, (E' z : ℂ) = θ' (D.inclT (⟨0, by norm_num⟩, τ (C.edge i z))))
    (hd : Circle.degree E ≠ 0) (hEE : Circle.degree E = Circle.degree E') :
    ∃ l : C(Icc (-1 : ℝ) 1 × C.T, ℝ), (∀ t s, l (t, a s) = 0) ∧
      ∀ t y, θ' (D.inclT (t, τ y)) = θ (C.inclT (t, y)) * Complex.exp (l (t, y) * .I) := by
  have := C.isOfType.compactSpace
  let f : Icc (-1 : ℝ) 1 × C.T → ℂ := fun x => θ (C.inclT x)
  let g : Icc (-1 : ℝ) 1 × C.T → ℂ := fun x => θ' (D.inclT (x.1, τ x.2))
  have hf : Continuous f := hθ.contMDiff.continuous.comp C.inclT.continuous
  have hg : Continuous g := hθ'.contMDiff.continuous.comp (D.inclT.continuous.comp (by fun_prop))
  have hf1 x : ‖f x‖ = 1 := hθ.norm_eq_one _
  have hg1 x : ‖g x‖ = 1 := hθ'.norm_eq_one _
  let s : Set (Icc (-1 : ℝ) 1 × C.T) := {x | |(x.1 : ℝ)| < 1 ∧ x.2 ∉ TopManifold.boundary 2 C.T}
  have hopen : IsOpen {x : Icc (-1 : ℝ) 1 × C.T | |(x.1 : ℝ)| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hone : ∀ x : Icc (-1 : ℝ) 1 × C.T, |(x.1 : ℝ)| < 1 → (f x = 1 ↔ g x = 1) := fun x hx =>
    (h x.1 hx x.2).trans (h' x.1 hx x.2).symm
  have hsides : ∀ p ∈ s, f p = 1 → ∀ W ∈ 𝓝 p, ∃ N ⊆ W, N ∈ 𝓝 p ∧
      IsConnected (N ∩ {x | 0 < (f x).im}) ∧ IsConnected (N ∩ {x | (f x).im < 0}) :=
    fun p hp h1 W hW => exists_isConnected_sides_inclT C hθ hp.1 hp.2 h1 (hr _ h1) hW
  have hsides' : ∀ p ∈ s, f p = 1 → ∀ W ∈ 𝓝 p, (∃ x ∈ W, 0 < (g x).im) ∧ ∃ x ∈ W, (g x).im < 0 :=
    fun p hp h1 W hW => by
      have hg1 : θ' (D.inclT (p.1, τ p.2)) = 1 := (hone p hp.1).1 h1
      have hb : τ p.2 ∉ TopManifold.boundary 2 D.T := fun h => hp.2 (by
        rwa [← TopManifold.preimage_boundary τ])
      have hW' : (fun x : Icc (-1 : ℝ) 1 × D.T => (x.1, τ.symm x.2)) ⁻¹' W ∈ 𝓝 (p.1, τ p.2) :=
        ContinuousAt.preimage_mem_nhds (Continuous.continuousAt (by fun_prop)) (by
          rwa [τ.symm_apply_apply])
      obtain ⟨N, hN, -, h2, h3⟩ := exists_isConnected_sides_inclT D hθ' (p := (p.1, τ p.2)) hp.1 hb
        hg1 (hr' _ hg1) hW'
      obtain ⟨x, hx, hx'⟩ := h2.nonempty
      obtain ⟨y, hy, hy'⟩ := h3.nonempty
      exact ⟨⟨_, hN hx, by simpa [g] using hx'⟩, _, hN hy, by simpa [g] using hy'⟩
  have hsign : ∀ p ∈ s, f p = 1 →
      (∀ᶠ x in 𝓝 p, SignType.sign (g x).im = SignType.sign (f x).im) ∨
        ∀ᶠ x in 𝓝 p, SignType.sign (g x).im = -SignType.sign (f x).im := fun p hp h1 => by
    have hre {k : Icc (-1 : ℝ) 1 × C.T → ℂ} (hk : Continuous k) (h1 : k p = 1) :
        ∀ᶠ x in 𝓝 p, 0 < (k x).re :=
      continuousAt_const.eventually_lt (Complex.continuous_re.comp hk).continuousAt (by simp [h1])
    refine eventually_sign_eq (Complex.continuous_im.comp hg) ?_ (fun W hW => ?_)
      (hsides' p hp h1)
    · filter_upwards [hre hf h1, hre hg ((hone p hp.1).1 h1),
        hopen.mem_nhds hp.1] with x hx hx' hx1
      rw [← eq_one_iff_im_eq_zero (hf1 x) hx, hone x hx1]
      exact eq_one_iff_im_eq_zero (hg1 x) hx'
    · obtain ⟨N, hN, hN', h2, h3⟩ := hsides p hp h1 W hW
      exact ⟨N, hN, hN', h2.isPreconnected, h3.isPreconnected⟩
  -- the fibre is connected
  let j : Ioo (-1 : ℝ) 1 × Ioo (0 : ℝ) 1 → Icc (-1 : ℝ) 1 × C.T := fun q =>
    (⟨q.1, Ioo_subset_Icc_self q.1.2⟩, a ⟨q.2, Ioo_subset_Icc_self q.2.2⟩)
  have hj : Continuous j := by fun_prop
  have hjs : ∀ q, j q ∈ s ∧ f (j q) = 1 := fun q => by
    have h1 : |(q.1 : ℝ)| < 1 := abs_lt.2 q.1.2
    refine ⟨⟨h1, fun hb => ?_⟩, (h _ h1 _).2 ⟨_, rfl⟩⟩
    rcases (hab _).1 hb with h0 | h0
    · exact q.2.2.1.ne' (congrArg Subtype.val h0)
    · exact q.2.2.2.ne (congrArg Subtype.val h0)
  have hjr : ∀ p ∈ s, f p = 1 → ∃ q, j q = p := fun p hp h1 => by
    obtain ⟨r, hr⟩ := (h p.1 hp.1 p.2).1 h1
    have hr' := fun h => hp.2 (hr ▸ (hab r).2 h)
    exact ⟨(⟨p.1, abs_lt.1 hp.1⟩, ⟨r, r.2.1.lt_of_ne fun h => hr' (.inl (Subtype.ext h.symm)),
      r.2.2.lt_of_ne fun h => hr' (.inr (Subtype.ext h))⟩), Prod.ext rfl hr⟩
  have hall : (∀ q, ∀ᶠ x in 𝓝 (j q), SignType.sign (g x).im = SignType.sign (f x).im) ∨
      ∀ q, ∀ᶠ x in 𝓝 (j q), SignType.sign (g x).im = -SignType.sign (f x).im := by
    have := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1))
    have := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1))
    have hcompl : {q | ∀ᶠ x in 𝓝 (j q), SignType.sign (g x).im = SignType.sign (f x).im}ᶜ =
        {q | ∀ᶠ x in 𝓝 (j q), SignType.sign (g x).im = -SignType.sign (f x).im} := by
      refine Subset.antisymm (fun q hq => (hsign _ (hjs q).1 (hjs q).2).resolve_left hq)
        fun q hq hq' => ?_
      obtain ⟨N, hN, -, h2, -⟩ := hsides _ (hjs q).1 (hjs q).2 _ (hq.and hq')
      obtain ⟨x, hx, hx'⟩ := h2.nonempty
      have := (hN hx).1.symm.trans (hN hx).2
      rw [sign_pos hx'] at this
      exact absurd this (by decide)
    have hop {P : Icc (-1 : ℝ) 1 × C.T → Prop} : IsOpen {q | ∀ᶠ x in 𝓝 (j q), P x} :=
      isOpen_setOfPred_eventually_nhds.preimage hj
    rcases isClopen_iff.1 ⟨isOpen_compl_iff.1 (hcompl ▸ hop), hop⟩ with h0 | h0
    · exact .inr fun q => hcompl.subset fun hq => h0.subset hq
    · exact .inl fun q => h0.superset (mem_univ q)
  obtain ⟨l, hl, hfg⟩ : SameClassOn univ f g := by
    have hT := C.isOfType.isTopologicalManifold
    rcases hall with hall | hall
    · refine sameClassOn_univ_of_inner hT hf hf1 hg hg1 (.of_sign hf hf1 hg hg1
        (fun x hx => hone x hx.1) fun p hp h1 => ?_)
      obtain ⟨q, rfl⟩ := hjr p hp h1
      exact hall q
    · obtain ⟨l, hl, hfg⟩ : SameClassOn univ (fun x => conj (f x)) g := by
        refine sameClassOn_univ_of_inner hT (Complex.continuous_conj.comp hf)
          (fun x => (RCLike.norm_conj _).trans (hf1 x)) hg hg1
          (.of_sign (Complex.continuous_conj.comp hf)
            (fun x => (RCLike.norm_conj _).trans (hf1 x)) hg hg1
            (fun x hx => (map_eq_one_iff _ (starRingEnd ℂ).injective).trans (hone x hx.1))
            fun p hp h1 => ?_)
        obtain ⟨q, rfl⟩ := hjr p hp ((map_eq_one_iff _ (starRingEnd ℂ).injective).1 h1)
        filter_upwards [hall q] with x hx
        rw [hx, Complex.conj_im, Left.sign_neg]
      have := degree_eq_neg (E := E) (E' := E')
        (l := fun z => l (⟨0, by norm_num⟩, C.edge i z))
        ((continuousOn_univ.1 hl).comp (by fun_prop)) fun z => Circle.ext (by
          rw [hE', Circle.coe_mul, Circle.coe_inv_eq_conj, hE, Circle.coe_exp]
          exact hfg (⟨0, by norm_num⟩, C.edge i z) (mem_univ _))
      omega
  rw [continuousOn_univ] at hl
  -- the logarithm is constant on the fibre
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ q : Ioo (-1 : ℝ) 1 × unitInterval,
      l (⟨q.1, Ioo_subset_Icc_self q.1.2⟩, a q.2) = 0 + m * (2 * Real.pi) := by
    have := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1))
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨0, by norm_num⟩
    refine Circle.exists_int_of_exp_eq (hl.comp (by fun_prop)) continuous_const fun q =>
      Circle.ext ?_
    let x : Icc (-1 : ℝ) 1 × C.T := (⟨q.1, Ioo_subset_Icc_self q.1.2⟩, a q.2)
    have hx : |(x.1 : ℝ)| < 1 := abs_lt.2 q.1.2
    have h1 : f x = 1 := (h _ hx _).2 ⟨_, rfl⟩
    have h2 := hfg x (mem_univ x)
    rw [h1, one_mul, (hone x hx).1 h1] at h2
    rw [Circle.exp_zero, Circle.coe_one, Circle.coe_exp]
    exact h2.symm
  refine ⟨⟨fun x => l x - m * (2 * Real.pi), by fun_prop⟩, fun t r => ?_, fun t y => ?_⟩
  · have hclos : EqOn (fun t => l (projIcc (-1) 1 (by norm_num) t, a r) - m * (2 * Real.pi))
        (fun _ => 0) (closure (Ioo (-1 : ℝ) 1)) := by
      refine EqOn.closure (fun t ht => ?_) (by fun_prop) continuous_const
      show l (projIcc _ _ _ t, a r) - _ = 0
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht), hm (⟨t, ht⟩, r), zero_add, sub_self]
    rw [closure_Ioo (by norm_num)] at hclos
    simpa only [projIcc_val, ContinuousMap.coe_mk] using hclos t.2
  · refine (hfg (t, y) (mem_univ _)).trans (congrArg _ ?_)
    have := congrArg Subtype.val (Circle.exp_sub (l (t, y)) (m * (2 * Real.pi)))
    rw [Circle.exp_int_mul_two_pi, div_one] at this
    exact this.symm

end FurtherProofs.InstantonKnot
