/-
Products of surfaces and the circle, glued along a torus of orbits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AdaptedCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.TwistedProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SheetGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TwistedCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights

/-!
# Products glued along a torus

The product of a surface of genus `g` and the circle, with a bundle that is odd on a torus of
orbits, and such a product for genus two, are glued crosswise along their tori.  The result is the
product for genus `g + 1`.  So excision determines the homology of products from that for genus two.

## Main results

* `InstantonKnot.Marked.exists_excision_isTwistedProduct`: the gluing.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {g : ℕ}
  {σ : Y → Circle} {act : Circle → Y → Y} {c : Circle → Y} {y₀ : Y}

/-- The curve in the covering with one more sheet is glued from the curves in the covering and in
the manifold. -/
theorem coverCurve_succ {τ : C(Y, Circle)} (h : IsTwistedRotation g σ τ act c y₀) (h0 : τ y₀ = -1)
    (k : ℕ) [NeZero k] : coverCurve (k + 1) τ act c y₀ =
      CyclicCover.glue k τ '' (Sum.inl '' coverCurve k τ act c y₀ ∪ Sum.inr '' range c) := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (NeZero.pos k)
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have hπ : -(π / k) ∈ Ioc (-(2 * π)) 0 :=
    ⟨neg_lt_neg ((div_le_self pi_pos.le hk).trans_lt (by linarith [pi_pos])),
      neg_nonpos.2 (by positivity)⟩
  have hroot {p : CyclicCover k τ} (hp : p.root = Circle.exp (-(π / k))) :
      (CyclicCover.glue k τ (.inl p)).root = Circle.exp (-(π / (k + 1 : ℕ))) := by
    refine (CyclicCover.root_toNext hπ hp.symm).trans (congrArg _ ?_)
    push_cast
    field_simp
  refine Subset.antisymm ?_ ?_
  · rintro q (hq | ⟨⟨b, hb⟩, hq⟩)
    · obtain ⟨p | y, rfl⟩ := (CyclicCover.glue k τ).surjective q
      exacts [⟨_, .inl ⟨p, .inl hq, rfl⟩, rfl⟩, ⟨_, .inr ⟨y, hq, rfl⟩, rfl⟩]
    · have h1 : Circle.exp (-(π / k)) ^ k = τ q.proj := by
        rw [circleExp_neg_pi_div_pow, ← hb, h.turn_act, h0]
      exact ⟨_, .inl ⟨⟨(q.proj, Circle.exp (-(π / k))), h1⟩, .inr ⟨⟨b, hb⟩, rfl⟩, rfl⟩,
        CyclicCover.ext rfl ((hroot rfl).trans hq.symm)⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
    · exact hp.imp id fun hp => ⟨hp.1, hroot hp.2⟩
    · exact .inl hy

/-- In a short collar of the torus the curve is the circle. -/
theorem preimage_lift_coverCurve {τ : C(Y, Circle)} (h : IsTwistedRotation g σ τ act c y₀)
    (h0 : τ y₀ = -1) (k : ℕ) [NeZero k] {S : Type} [TopologicalSpace S] {u : S × ℝ → Y}
    (hu : IsShortCollar τ u) :
    CyclicCover.lift k τ u 0 ⁻¹' coverCurve k τ act c y₀ = u ⁻¹' range c := by
  refine Subset.antisymm (fun p hp => hp.resolve_right ?_) fun p hp => .inl hp
  rintro ⟨⟨b, hb⟩, -⟩
  have h1 := hu.re_pos p
  rw [← show act b y₀ = u p from hb, h.turn_act, h0] at h1
  norm_num at h1

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {τ : Y → Circle}

/-- **Products glued along a torus.**  The product of a surface of genus `g` and the circle, and one
for genus two, are glued to the product for genus `g + 1`, and the surfaces add up. -/
theorem Marked.exists_excision_isTwistedProduct {g : ℕ} (hg : 2 ≤ g) :
    ∃ (A P B : Marked) (E : Excision A P B) (τ : P.Y → ℂ), E.genus = 1 ∧ A.IsTwistedProduct g ∧
      P.IsTwistedProduct 2 ∧ B.IsTwistedProduct (g + 1) ∧ IsOddSurface P.curve τ 1 ∧
        E.Fits A.surface (fun y => P.surface y * τ y) B.surface := by
  obtain ⟨Y, _, _, _, _, _, _, o, σ, τ, act, c, y₀, h, h0⟩ := exists_isTwistedRotation
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have : NeZero k := ⟨by omega⟩
  have hcon (m : ℕ) [NeZero m] : ConnectedSpace (CyclicCover m τ) :=
    CyclicCover.connectedSpace h.contMDiff_circle.continuous h.turn_circle
  have ho (m : ℕ) [NeZero m] :
      ∃ o' : Manifold.Orientation (𝓡 3) (CyclicCover m τ), o'.Preserves o CyclicCover.proj :=
    have hp := CyclicCover.isLocalDiffeomorph_proj (k := m) (τ := τ) (𝓡 3)
    (Manifold.Orientation.existsUnique_preserves o (hp.contMDiff.of_le (by simp))
      fun p => (hp p).bijective_mfderiv (by simp)).exists
  obtain ⟨act₁, c₁, p₁, h₁, hw₁⟩ := h.exists_cyclicCover h0 k
  obtain ⟨act₂, c₂, p₂, h₂, hw₂⟩ := h.exists_cyclicCover h0 (k + 1)
  obtain ⟨o₁, ho₁⟩ := ho k
  obtain ⟨o₂, ho₂⟩ := ho (k + 1)
  have hτ := h.isOddSurface_turn_circle
  have := hτ.isOfType.connectedSpace
  obtain ⟨S, _, _, _, _, _, _, oS, u, F, hu, hue, hud, -, hF, hK⟩ := exists_adaptedCollar o
    hτ.toIsCircleMap (fun y hy => hτ.toIsCircleMap.angularForm_ne_zero (hτ.mfderiv_ne_zero y hy))
    (isConnected_iff_connectedSpace.2 this) hτ.isTransverseCurve (K := {y | (τ y : ℂ).re ≤ 0})
    (isClosed_le (Complex.continuous_re.comp hτ.contMDiff.continuous) continuous_const)
    fun y hy h1 => by
      have h2 : (τ y : ℂ).re ≤ 0 := hy
      rw [h1] at h2
      norm_num at h2
  have hs : IsShortCollar τ u :=
    ⟨hud, hue, fun p => lt_of_not_ge fun h2 => disjoint_left.1 hK ⟨p, rfl⟩ h2⟩
  let A := h₁.isOddSurface_height.marked o₁
  let P := h.isOddSurface_div.marked o
  let B := h₂.isOddSurface_height.marked o₂
  let E : Excision A P B :=
    { S := S
      genus := 1
      left := CyclicCover.lift k τ u 0
      right := u
      fst := CyclicCover.lift (k + 1) τ u 0
      snd := CyclicCover.lift (k + 1) τ u 1
      glue := CyclicCover.glue k τ
      isCrossGluing := CyclicCover.isCrossGluing hs hu ho₁ ho₂
      dualLeft := fun p => p.root
      dualRight := fun y => τ y
      dual := fun p => p.root
      isDual_left := CyclicCover.isDual_lift hs
      isDual_right := hud
      isDual := CyclicCover.isDual_lift hs
      isOddSurface_left := h₁.isOddSurface_turn
      isOddSurface_right := hτ
      isOddSurface := h₂.isOddSurface_turn
      exists_preimage_eq_prod := ⟨F, (hw₁ ▸ preimage_lift_coverCurve h h0 k hs).trans hF, hF⟩
      exists_hasDirection := ⟨1, 1, hasDirection_one h₁.isOddSurface_turn h₁.ncard_union_inter,
        hasDirection_one hτ h.ncard_circle_inter, fun _ => rfl⟩
      curve_eq := hw₂.trans ((coverCurve_succ h h0 k).trans (by rw [← hw₁]; rfl)) }
  exact ⟨A, P, B, E, fun y => τ y, rfl, h₁.isTwistedProduct o₁, h.isTwistedProduct_div o,
    h₂.isTwistedProduct o₂, hτ, ⟨fun y _ => rfl, fun y _ =>
      (congrArg ((↑) : Circle → ℂ) (div_mul_cancel (σ y) (τ y)).symm).trans (Circle.coe_mul _ _)⟩⟩

end FurtherProofs.InstantonKnot
