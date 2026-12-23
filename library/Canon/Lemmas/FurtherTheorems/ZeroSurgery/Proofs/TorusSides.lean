/-
A solid torus in the three-sphere bounded by a collared level is one of its two sides.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Exchange
import Canon.Lemmas.FundamentalGroup.Commute

/-!
# The sides of a torus in the three-sphere

The zero level of a function on the three-sphere is a torus with a collar, and the function is
positive on a connected set.  If this torus bounds a solid torus, the open solid torus is the
positive or the negative side, and the fundamental group of that side is abelian.

## Main results

* `FurtherTheorems.ZeroSurgery.mul_comm_openPart`
* `FurtherTheorems.ZeroSurgery.openPart_eq_or_eq`
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- The group of an open solid torus is abelian. -/
theorem mul_comm_openPart {X : Type*} [TopologicalSpace X] {σ : SolidTorus → X} (hσ : IsTube σ)
    (x : ↥(σ '' SolidTorus.openPart)) (a b : FundamentalGroup ↥(σ '' SolidTorus.openPart) x) :
    a * b = b * a := by
  obtain ⟨f, hf, hσf⟩ := hσ
  have h : σ '' SolidTorus.openPart = f '' (univ ×ˢ ball 0 1) := by
    rw [show σ = fun p : SolidTorus => f (p.1, p.2) from funext hσf, image_openPart_eq]
  let u : ↥(ball (0 : ℂ) 1) ≃ₜ Multiplicative ℂ := Homeomorph.unitBall.symm
  exact FundamentalGroup.mul_comm_of_homeomorph ((Homeomorph.setCongr h).trans
    ((hf.isEmbedding.homeomorphImage _).symm.trans ((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.Set.univ Circle).prodCongr u))))
    FundamentalGroup.mul_comm_of_isTopologicalGroup x a b

variable {h : SphereThree → ℝ} {e : Torus × ℝ → SphereThree}

/-- A part of the negative side of a collared level contains the collar. -/
private theorem collar_subset (hh : Continuous h) (he : IsOpenEmbedding e)
    (he0 : (range fun x => e (x, 0)) = {x | h x = 0})
    (hep : ∀ p, (0 < h (e p) ↔ 0 < p.2) ∧ (h (e p) = 0 ↔ p.2 = 0)) {V : Set SphereThree}
    (hV : IsOpen V) (hne : V.Nonempty) (hVh : V ⊆ {x | h x < 0})
    (hcl : closure V ∩ {x | h x < 0} ⊆ V) : e '' (univ ×ˢ Iio 0) ⊆ V := by
  have hCh : e '' (univ ×ˢ Iio 0) ⊆ {x | h x < 0} := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact lt_of_le_of_ne (not_lt.1 fun h0 => lt_asymm ((hep p).1.1 h0) hp) fun h0 =>
      (show p.2 < 0 from hp).ne ((hep p).2.1 h0)
  have hC : IsPreconnected (e '' (univ ×ˢ Iio 0)) :=
    (isPreconnected_univ.prod isPreconnected_Iio).image _ he.continuous.continuousOn
  refine hC.subset_of_closure_inter_subset hV ?_ fun x hx => hcl ⟨hx.1, hCh hx.2⟩
  -- otherwise the part is open and closed
  have : ConnectedSpace SphereThree := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; exact_mod_cast by simp) 0 zero_le_one)
  obtain ⟨y, hy, hyV⟩ : ∃ y ∈ closure V, y ∉ V := by
    by_contra! hno
    have h1 := IsClopen.eq_univ ⟨closure_subset_iff_isClosed.1 hno, hV⟩ hne
    have h2 : e (1, 0) ∈ {x | h x = 0} := he0 ▸ mem_range_self _
    exact (hVh (h1.symm ▸ mem_univ (e (1, 0)))).ne h2
  have hy0 : h y = 0 := le_antisymm (closure_minimal (fun x hx => (hVh hx).le)
    (isClosed_le hh continuous_const) hy) (not_lt.1 fun h0 => hyV (hcl ⟨hy, h0⟩))
  obtain ⟨t, rfl⟩ : y ∈ range fun x => e (x, 0) := he0 ▸ hy0
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem_closure_iff.1 hy _ he.isOpen_range (mem_range_self _)
  refine ⟨e p, ⟨p, ⟨trivial, ?_⟩, rfl⟩, hp⟩
  exact lt_of_le_of_ne (not_lt.1 fun h0 => lt_asymm ((hep p).1.2 h0) (hVh hp)) fun h0 =>
    (hVh hp).ne ((hep p).2.2 h0)

/-- **The sides of a torus.**  A solid torus whose boundary is the zero level of a function, with
connected positive part and a collar, is one of the two sides. -/
theorem openPart_eq_or_eq (hh : Continuous h) (hpos : IsConnected {x | 0 < h x})
    (he : IsOpenEmbedding e) (he0 : (range fun x => e (x, 0)) = {x | h x = 0})
    (hep : ∀ p, (0 < h (e p) ↔ 0 < p.2) ∧ (h (e p) = 0 ↔ p.2 = 0))
    {σ : SolidTorus → SphereThree} (hσ : IsTube σ)
    (hb : σ '' range SolidTorus.boundaryMap = {x | h x = 0}) :
    σ '' SolidTorus.openPart = {x | 0 < h x} ∨ σ '' SolidTorus.openPart = {x | h x < 0} := by
  obtain ⟨hU, hr, -⟩ := Manifold3.CompressibleTorus.tube_region hσ
  set U := σ '' SolidTorus.openPart
  have hUne : U.Nonempty := ⟨_, mem_image_of_mem σ (show SolidTorus.core 1 ∈ _ by
    simp [SolidTorus.core, SolidTorus.openPart])⟩
  have hU0 : ∀ x ∈ U, h x ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩ h0
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hb.ge h0
    exact SolidTorus.boundaryMap_notMem_openPart t (hσ.isEmbedding.injective ht ▸ hp)
  have hrU : range σ = U ∪ {x | h x = 0} := by
    rw [← hb, ← image_union, openPart_union_range_boundaryMap, image_univ]
  have hcl : closure U ⊆ U ∪ {x | h x = 0} :=
    hrU ▸ closure_minimal (image_subset_range _ _) hr
  have hUc : IsPreconnected U := by
    obtain ⟨f, hf, hσf⟩ := hσ
    have h1 : U = f '' (univ ×ˢ ball 0 1) :=
      (image_congr fun p _ => hσf p).trans (image_openPart_eq f)
    rw [h1]
    exact (isPreconnected_univ.prod (convex_ball _ _).isPreconnected).image _
      hf.continuous.continuousOn
  have hclU {S : Set SphereThree} (hS : ∀ x ∈ S, h x ≠ 0) : closure U ∩ S ⊆ U := fun x hx =>
    (hcl hx.1).resolve_right (hS x hx.2)
  rcases isPreconnected_iff_subset_of_disjoint.1 hUc _ _ (isOpen_lt continuous_const hh)
    (isOpen_lt hh continuous_const) (fun x hx => (hU0 x hx).lt_or_gt.symm)
    (eq_empty_of_forall_notMem fun x hx =>
      lt_asymm (show 0 < h x from hx.2.1) hx.2.2) with hp | hn
  · refine .inl (hp.antisymm (hpos.isPreconnected.subset_of_closure_inter_subset hU ?_
      (hclU fun x hx => (show 0 < h x from hx).ne')))
    exact hUne.mono fun x hx => ⟨hp hx, hx⟩
  · refine .inr (hn.antisymm fun x hx => by_contra fun hxU => ?_)
    have h1 := collar_subset hh he he0 hep hU hUne hn (hclU fun x hx => (show h x < 0 from hx).ne)
    have h2 := collar_subset (V := {x | h x < 0} \ range σ) hh he he0 hep
      ((isOpen_lt hh continuous_const).sdiff hr) ⟨x, hx, fun hr' => ?_⟩ sdiff_subset
      fun y hy => ⟨hy.2, fun hyr => ?_⟩
    · have h3 : e (1, -1) ∈ e '' (univ ×ˢ Iio 0) := ⟨_, ⟨trivial, by simp⟩, rfl⟩
      exact (h2 h3).2 (image_subset_range _ _ (h1 h3))
    · exact (hrU.le hr').elim hxU (show h x < 0 from hx).ne
    · obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 hy.1 U hU
        ((hrU.le hyr).resolve_right (show h y < 0 from hy.2).ne)
      exact hz.2 (image_subset_range _ _ hzU)

end FurtherTheorems.ZeroSurgery

end
