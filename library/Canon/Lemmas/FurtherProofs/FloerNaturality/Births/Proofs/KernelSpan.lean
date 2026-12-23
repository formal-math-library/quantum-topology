/-
Loops that die in a larger space are products of loops that die in two handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLoops

/-!
# Products of loops that die in two handlebodies

Let two handlebodies and a larger space be given whose common boundary is the surface after surgery
on a circle. If every loop that dies in the space is a product of loops that die in the
handlebodies, then this holds before surgery too, when the circle is added to one handlebody and a
dual circle to the other.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Lifts.ker_le_sup`.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface FundamentalGroup

variable {F : BasedSurface} {K : Cut F} {G : Type*} [Group G]

namespace Cut

/-- A loop off the circle `K` and its dual circle is a product of loops that die in `X'` and in `Y'`
if it is one of loops that die in `X` and `Y` after surgery. -/
theorem mem_sup_of_mem_sup {e : K.Dual} {X Y : Body K.base} {X' Y' : Body F}
    (hX : K.Adds X e.curve (K.curve.range ∪ e.curve.range) X')
    (hY : K.Adds Y K.curve K.curve.range Y') (hY₀ : Y.Normal) {p : Path F.point F.point}
    {q : Path K.base.point K.base.point} (hp : ∀ t, p t ∉ K.curve.range ∪ e.curve.range)
    (hq : ∀ t, q t = K.cap.toFun (p t)) (h : fromPath (.mk q) ∈ X ⊔ Y) :
    fromPath (.mk p) ∈ X' ⊔ Y' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Subgroup.mem_sup_of_normal_right.1 h
  obtain ⟨p₁, q₁, hp₁, hq₁, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) x
  obtain ⟨p₂, q₂, hp₂, hq₂, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) y
  -- the loop and the product of the two loops differ by one that dies after surgery
  have hr : ∀ t, ((p₂.trans p₁).trans p.symm) t ∉ K.curve.range ∪ e.curve.range := fun t => by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [hp₂ _, hp₁ _, hp _]
  have hs : ∀ t, ((q₂.trans q₁).trans q.symm) t = K.cap.toFun (((p₂.trans p₁).trans p.symm) t) :=
    fun t => by
      simp only [Path.trans_apply, Path.symm_apply, comp_apply]
      split_ifs
      exacts [hq₂ _, hq₁ _, hq _]
  have h1 : fromPath (.mk ((p₂.trans p₁).trans p.symm)) ∈ Y' := by
    refine (hY.mem_iff _ _ (fun t h => hr t (.inl h)) hs).2 ?_
    have : fromPath (.mk ((q₂.trans q₁).trans q.symm)) =
        (fromPath (.mk q))⁻¹ * (fromPath (.mk q₁) * fromPath (.mk q₂)) := rfl
    rw [this, hxy, inv_mul_cancel]
    exact Y.one_mem
  have h2 : fromPath (.mk ((p₂.trans p₁).trans p.symm)) =
      (fromPath (.mk p))⁻¹ * (fromPath (.mk p₁) * fromPath (.mk p₂)) := rfl
  have h3 : fromPath (.mk p₁) ∈ X' := (hX.mem_iff p₁ q₁ hp₁ hq₁).2 hx
  have h4 : fromPath (.mk p₂) ∈ Y' := (hY.mem_iff p₂ q₂ (fun t h => hp₂ t (.inl h)) hq₂).2 hy
  rw [h2] at h1
  exact inv_mem_iff.1 (((X' ⊔ Y').mul_mem_cancel_right (Subgroup.mul_mem_sup h3 h4)).1
    (Subgroup.mem_sup_right h1))

/-- **Loops that die in a larger space** are products of loops that die in one of two handlebodies,
if this holds after surgery. -/
theorem Lifts.ker_le_sup {e : K.Dual} {X Y : Body K.base} {X' Y' : Body F}
    (hX : K.Adds X e.curve (K.curve.range ∪ e.curve.range) X')
    (hY : K.Adds Y K.curve K.curve.range Y') (hY₀ : Y.Normal) (hX' : X'.Normal) (hY' : Y'.Normal)
    {θ' : FundamentalGroup K.base K.base.point →* G} {θ : FundamentalGroup F F.point →* G}
    (hθ : K.Lifts θ' θ) (he : Body.Bounds θ.ker e.curve) (h : θ'.ker ≤ X ⊔ Y) :
    θ.ker ≤ X' ⊔ Y' := fun x hx => by
  obtain ⟨p, hp, hxp⟩ := K.exists_mul_inv_mem e (M := (X' ⊔ Y') ⊓ θ.ker) inferInstance
    ((hY.bounds.mono le_sup_right).inf hθ.bounds inferInstance)
    ((hX.bounds.mono le_sup_left).inf he inferInstance) x
  have h1 : θ (fromPath (.mk p)) = 1 := by
    have h2 : θ (x * (fromPath (.mk p))⁻¹) = 1 := hxp.2
    rwa [map_mul, map_inv, MonoidHom.mem_ker.1 hx, one_mul, inv_eq_one] at h2
  have hp' : ∀ t, p t ∉ K.curve.range := fun t h => hp t (.inl h)
  have h3 := mem_sup_of_mem_sup hX hY hY₀ hp (q := K.loop p hp') (fun t => rfl)
    (h ((hθ.apply_eq p (K.loop p hp') hp' fun t => rfl).symm.trans h1))
  exact ((X' ⊔ Y').mul_mem_cancel_right (inv_mem h3)).1 hxp.1

end Cut

end FurtherProofs.FloerNaturality

end
