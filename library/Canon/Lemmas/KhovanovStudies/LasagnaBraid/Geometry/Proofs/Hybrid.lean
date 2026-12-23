/-
The triangle of a triple point, numbered as one likes, and pieces along segments.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Geometry.Proofs.TrianglePiece
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.FrozenSegment
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.RadialTriangle
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinPaths

/-!
# The shadow of a triangle at a triple point

At a triple point of the projection of a moving link the hybrid differs from the link before by a
triangle in a disc, whose arcs may be numbered as the branches of the triple point are, whatever
their heights.  A twin piece along the segment of a parameter of one variable is one along the
segment of the family that it traces.

## Main results

* `KhovanovStudies.LasagnaBraid.exists_shadowTriangle`: **the triangle.**
* `KhovanovStudies.LasagnaBraid.exists_rank`: ranks of three different numbers.
* `KhovanovStudies.LasagnaBraid.isTwinPiece_of_line`: pieces along segments.
-/

noncomputable section

open Set Metric GlFoam FoamCat
open Diagram (PlaneDiagram vertProj SameParam IsBumpAt IsTripleTime planeDet)
open FloerLinks FloerLinks.MoveStep
open Knot (Link)
open FurtherProofs.LasagnaBraid
open scoped Manifold ContDiff Topology

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

/-- Three different numbers have ranks. -/
theorem exists_rank {g : Fin 3 → ℝ} (hg : Function.Injective g) :
    ∃ rk : Fin 3 → ℕ, Function.Injective rk ∧ ∀ v w, rk w < rk v ↔ g w < g v := by
  classical
  set rk : Fin 3 → ℕ := fun v => (Finset.univ.filter fun w => g w < g v).card with hrk
  have hmono : ∀ {v w}, g w < g v → rk w < rk v := fun {v w} h =>
    Finset.card_lt_card ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 hx).2.trans h⟩, fun hsub =>
        lt_irrefl _ (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩))).2⟩
  refine ⟨rk, fun v w he => ?_, fun v w => ⟨fun h => ?_, hmono⟩⟩
  · by_contra hne
    rcases (hg.ne hne).lt_or_gt with h | h
    exacts [(hmono h).ne he, (hmono h).ne' he]
  · rcases lt_trichotomy (g w) (g v) with h' | h' | h'
    exacts [h', absurd h (by rw [hg h']; exact lt_irrefl _), absurd h (hmono h').not_gt]

/-- A turn changes its sign with the order. -/
theorem planeDet_swap (v w : EuclideanSpace ℝ (Fin 2)) : planeDet w v = -planeDet v w := by
  simp only [planeDet]
  ring

/-- Two turns that are not zero have one sign if they are positive together. -/
theorem neg_pos_iff_of_pos_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ↔ 0 < b) :
    0 < -a ↔ 0 < -b := by
  constructor <;> intro h' <;> rw [neg_pos] at h' ⊢
  · exact hb.lt_or_gt.resolve_right fun e => h'.not_gt (h.2 e)
  · exact ha.lt_or_gt.resolve_right fun e => h'.not_gt (h.1 e)

/-- The order of the heights of three branches, as a renumbering. -/
theorem exists_perm_ordered {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {e : ℝ}
    {κ : Fin 3 → Fin n} {τ₀ : Fin 3 → ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e (κ 0) (κ 1) (κ 2) (τ₀ 0) (τ₀ 1) (τ₀ 2))
    {g : Fin 3 → ℝ} (hg : ∀ v, g v = F e (κ v) (τ₀ v) 2) (hinj : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin 3),
      IsTripleTime (fun u i t => vertProj (F u i t)) e (κ (π 0)) (κ (π 1)) (κ (π 2))
        (τ₀ (π 0)) (τ₀ (π 1)) (τ₀ (π 2)) ∧
      F e (κ (π 1)) (τ₀ (π 1)) 2 < F e (κ (π 0)) (τ₀ (π 0)) 2 ∧
      F e (κ (π 2)) (τ₀ (π 2)) 2 < F e (κ (π 1)) (τ₀ (π 1)) 2 := by
  simp only [← hg]
  rcases (hinj.ne (show (0 : Fin 3) ≠ 1 by decide)).lt_or_gt with h₁ | h₁ <;>
    rcases (hinj.ne (show (1 : Fin 3) ≠ 2 by decide)).lt_or_gt with h₂ | h₂ <;>
    rcases (hinj.ne (show (0 : Fin 3) ≠ 2 by decide)).lt_or_gt with h₃ | h₃
  · exact ⟨Equiv.swap 0 2, by simpa [Equiv.swap_apply_def] using he.swap₁₂.swap₂₃.swap₁₂,
      by simpa [Equiv.swap_apply_def] using h₂, by simpa [Equiv.swap_apply_def] using h₁⟩
  · linarith
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1),
      by simpa [Equiv.swap_apply_def] using he.swap₁₂.swap₂₃,
      by simpa [Equiv.swap_apply_def] using h₂, by simpa [Equiv.swap_apply_def] using h₃⟩
  · exact ⟨Equiv.swap 0 1, by simpa [Equiv.swap_apply_def] using he.swap₁₂,
      by simpa [Equiv.swap_apply_def] using h₁, by simpa [Equiv.swap_apply_def] using h₃⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2),
      by simpa [Equiv.swap_apply_def] using he.swap₂₃.swap₁₂,
      by simpa [Equiv.swap_apply_def] using h₃, by simpa [Equiv.swap_apply_def] using h₁⟩
  · exact ⟨Equiv.swap 1 2, by simpa [Equiv.swap_apply_def] using he.swap₂₃,
      by simpa [Equiv.swap_apply_def] using h₃, by simpa [Equiv.swap_apply_def] using h₂⟩
  · linarith
  · exact ⟨1, by simpa using he, by simpa using h₁, by simpa using h₂⟩

/-- **The triangle of a triple point**, numbered as the branches are. -/
theorem exists_shadowTriangle {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {κ : Fin 3 → Fin n}
    {τ₀ : Fin 3 → ℝ}
    (he : IsTripleTime (fun u i t => vertProj (F u i t)) e (κ 0) (κ 1) (κ 2) (τ₀ 0) (τ₀ 1) (τ₀ 2))
    {g : Fin 3 → ℝ} (hg : ∀ v, g v = F e (κ v) (τ₀ v) 2) (hinj : Function.Injective g)
    {w : ℝ} (hw : 0 < w) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e (κ 0) (τ₀ 0))) ρ → ∃ δ > 0,
      ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ ball (vertProj (F e (κ 0) (τ₀ 0))) ρ →
          (H.IsOver l τ ↔ D.IsOver l τ)) →
        ∃ (R : ℝ) (lo hi : Fin 3 → ℝ) (pt : Fin 2 → Fin 3 → Fin 3 → ℝ), 15 * ρ / 16 ≤ R ∧
          IsShadowTriangle ![D, H] (vertProj (F e (κ 0) (τ₀ 0))) R κ lo hi pt ∧
          (∀ v, Icc (lo v) (hi v) ⊆ Icc (τ₀ v - w) (τ₀ v + w)) ∧
          (∀ a v, EntersTransversally (![D, H] a (κ v)) (vertProj (F e (κ 0) (τ₀ 0))) (lo v) ∧
            LeavesTransversally (![D, H] a (κ v)) (vertProj (F e (κ 0) (τ₀ 0))) (hi v)) ∧
          ∀ v v', v ≠ v' →
            (0 < planeDet (deriv (fun t => vertProj (F e (κ v) t)) (τ₀ v))
                (deriv (fun t => vertProj (F e (κ v') t)) (τ₀ v')) ↔
              0 < planeDet (deriv (D (κ v)) (pt 0 v v')) (deriv (D (κ v')) (pt 0 v' v))) := by
  obtain ⟨π, he', h₁₂, h₂₃⟩ := exists_perm_ordered he hg hinj
  have hall : ∀ v, vertProj (F e (κ v) (τ₀ v)) = vertProj (F e (κ 0) (τ₀ 0)) := fun v => by
    fin_cases v
    exacts [rfl, he.eq₁₂.symm, (he.eq₁₂.trans he.eq₂₃).symm]
  obtain ⟨ρ₀, hρ₀, key⟩ := exists_radialTriangle hF he' h₁₂ h₂₃ one_pos hw
  rw [hall (π 0)] at key
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ => ?_⟩
  obtain ⟨δ, hδ, key⟩ := key ρ hρ hρle χ hχ
  refine ⟨δ, hδ, fun s t hs hse het ht G D H hG hD hH hover => ?_⟩
  obtain ⟨R, a, b, a', b', a'', b'', x, y, z, x', y', z', hR, -, ⟨hb₁, hb₂, hb₃⟩, hsl, htr,
    d₁, d₂, d₃⟩ := key s t hs hse het ht G D H hG hD hH hover
  have hT := (isShadowTriangle_of_slides hsl).reindex π.symm
  have hκ : ![κ (π 0), κ (π 1), κ (π 2)] ∘ π.symm = κ := funext fun v => by
    obtain ⟨v, rfl⟩ := π.surjective v
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    fin_cases v <;> rfl
  rw [hκ] at hT
  refine ⟨R, _, _, _, by linarith, hT, fun v => ?_, fun i v => ?_, fun v v' hvv => ?_⟩
  · obtain ⟨v, rfl⟩ := π.surjective v
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    fin_cases v
    exacts [hb₁, hb₂, hb₃]
  · obtain ⟨v, rfl⟩ := π.surjective v
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have := htr (![D, H] i) (by fin_cases i; exacts [.inl rfl, .inr rfl]) v
    fin_cases v <;> exact this
  · obtain ⟨v, rfl⟩ := π.surjective v
    obtain ⟨v', rfl⟩ := π.surjective v'
    set τ' := trianglePoints x y z with hτ'
    have hne : ∀ {u u' : Fin 3}, u ≠ u' →
        planeDet (deriv (fun t => vertProj (F e (κ (π u)) t)) (τ₀ (π u)))
          (deriv (fun t => vertProj (F e (κ (π u')) t)) (τ₀ (π u'))) ≠ 0 := fun {u u'} hu => by
      refine he.transversal _ _ _ _ ((hall _).trans (hall _).symm) ?_
      have hu' := π.injective.ne hu
      revert hu'
      generalize π u = v, π u' = v'
      intro hu'
      have n₁ := he.not_sameParam₁₂
      have n₂ := he.not_sameParam₁₃
      have n₃ := he.not_sameParam₂₃
      fin_cases v <;> fin_cases v' <;> first
        | exact absurd rfl hu'
        | assumption
        | exact fun h => n₁ h.symm
        | exact fun h => n₂ h.symm
        | exact fun h => n₃ h.symm
    have hne' : ∀ {u u' : Fin 3}, u ≠ u' →
        planeDet (deriv (D (κ (π u))) (τ' u u')) (deriv (D (κ (π u'))) (τ' u' u)) ≠ 0 :=
      fun {u u'} hu => by
        have := hT.planeDet_ne_zero 0 (π.injective.ne hu)
        simpa using this
    simp only [Equiv.symm_apply_apply, Matrix.cons_val_zero]
    have hv : v ≠ v' := fun h => hvv (by rw [h])
    fin_cases v <;> fin_cases v' <;> first
      | exact absurd rfl hv
      | exact d₁
      | exact d₂
      | exact d₃
      | (rw [planeDet_swap]
         conv_rhs => rw [planeDet_swap]
         first
          | exact neg_pos_iff_of_pos_iff (hne (by decide)) (hne' (u := 0) (u' := 1) (by decide)) d₁
          | exact neg_pos_iff_of_pos_iff (hne (by decide)) (hne' (u := 0) (u' := 2) (by decide)) d₂
          | exact neg_pos_iff_of_pos_iff (hne (by decide)) (hne' (u := 1) (u' := 2) (by decide)) d₃)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K K' : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {Q Q' : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L L' J J' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A piece along a segment of one parameter** is one along the segment that it traces. -/
theorem isTwinPiece_of_line (hK : Link.IsLinkFamily K) (hK' : Link.IsLinkFamily K')
    (hQ : Link.IsLinkFamily Q) (hQ' : Link.IsLinkFamily Q') {x y : V} {a b : ℝ}
    (hv : ∀ p : ℝ, Q (a + p • (b - a)) = K (x + p • (y - x)))
    (hv' : ∀ p : ℝ, Q' (a + p • (b - a)) = K' (x + p • (y - x)))
    {M M' : Fin 2 → Fin n × ℝ} (hx : K x = L) (hy : K y = L') (hx' : K' x = J) (hy' : K' y = J')
    (h : IsTwinPiece N k (Link.Isotopy.alongTo hQ (rfl : Q a = Q a) (rfl : Q b = Q b))
      (Link.Isotopy.alongTo hQ' (rfl : Q' a = Q' a) (rfl : Q' b = Q' b)) M M') :
    IsTwinPiece N k (Link.Isotopy.alongTo hK hx hy) (Link.Isotopy.alongTo hK' hx' hy') M M' := by
  subst hx hy hx' hy'
  have e₀ : Q a = K x := by simpa using hv 0
  have e₁ : Q b = K y := by simpa using hv 1
  have e₀' : Q' a = K' x := by simpa using hv' 0
  have e₁' : Q' b = K' y := by simpa using hv' 1
  have hf : (Link.Isotopy.alongTo hQ (rfl : Q a = Q a) (rfl : Q b = Q b)).toFun =
      (Link.Isotopy.alongTo hK (rfl : K x = K x) (rfl : K y = K y)).toFun :=
    funext fun r => by rw [Link.Isotopy.alongTo_apply, Link.Isotopy.alongTo_apply, hv]
  have hg : (Link.Isotopy.alongTo hQ' (rfl : Q' a = Q' a) (rfl : Q' b = Q' b)).toFun =
      (Link.Isotopy.alongTo hK' (rfl : K' x = K' x) (rfl : K' y = K' y)).toFun :=
    funext fun r => by rw [Link.Isotopy.alongTo_apply, Link.Isotopy.alongTo_apply, hv']
  generalize Link.Isotopy.alongTo hK (rfl : K x = K x) (rfl : K y = K y) = f at hf ⊢
  generalize Link.Isotopy.alongTo hK' (rfl : K' x = K' x) (rfl : K' y = K' y) = g at hg ⊢
  generalize K x = A, K y = B, K' x = A', K' y = B' at e₀ e₁ e₀' e₁' f g hf hg ⊢
  subst e₀ e₁ e₀' e₁'
  obtain rfl := Link.Isotopy.eq_of_toFun_eq hf
  obtain rfl := Link.Isotopy.eq_of_toFun_eq hg
  exact h

end KhovanovStudies.LasagnaBraid

end
