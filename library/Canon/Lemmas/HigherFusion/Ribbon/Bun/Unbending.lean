import Canon.Lemmas.Bordism.Higher.BoundaryFamilies
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ChartChanges
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicalBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bun.FaceCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Unbent

/-!
# Smooth structures across the walls extend from the boundary of a simplex

A constructible bundle over the `0`-simplex is a conically smooth family of manifolds with walls
with a structure that is smooth across the walls.  Over the simplex of parameters such a structure
extends from the faces: near the walls with two sides there are coordinates that are smooth for the
structures over the faces.

## Main results

* `HigherFusion.SmoothSpace.IsConicallySmooth.exists_bend_eq`
-/

open CategoryTheory Simplicial Set Filter Topology
open HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open ParameterSpace (simplex)
open Region (simplexMap isSmooth_simplexMap)

variable {l : ℕ}

/-- **Smooth structures across the walls extend from the boundary of a simplex.**  A conically
smooth family over the simplex has a structure of a constructible bundle that restricts to given
structures over the faces. -/
theorem IsConicallySmooth.exists_bend_eq {Y : SmoothSpace (simplex l) 0}
    (hY : Y.IsConicallySmooth) {X : FaceRetraction l → SmoothSpace (simplex l) 0}
    (hX : ∀ α, (X α).IsConstructibleBundle)
    (hXY : ∀ α, (X α).bend = Y.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _))
    (hXX : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 →
      (X α).pull (simplexMap γ.1.toOrderHom) (isSmooth_simplexMap _) = X γ) :
    ∃ Z : SmoothSpace (simplex l) 0, Z.IsConstructibleBundle ∧ Z.bend = Y ∧
      ∀ α : FaceRetraction l, Z.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _) = X α := by
  let g (α : FaceRetraction l) : (simplex l).Point → (simplex l).Point :=
    simplexMap α.1.toOrderHom
  have hg (α) (y) : g α (g α y) = g α y := by
    have e : α.1.toOrderHom.comp α.1.toOrderHom = α.1.toOrderHom :=
      congrArg SimplexCategory.Hom.toOrderHom α.2.1
    exact (congrFun (Region.simplexMap_comp _ _) y).symm.trans (congrArg (simplexMap · y) e)
  have hgp {α} {x : (simplex l).Places 0} (hx : g α x.1.1 = x.1.1) :
      ((g α x.1.1, x.1.2), x.2) = x := Prod.ext (Prod.ext hx rfl) rfl
  have hXc (α) (x) (hx : x ∈ (X α).space) := (hX α).exists_isChart hx
  -- the smooth maps over the faces
  let D (k : ℕ) : Set (Plot (simplex l) (0 : Fin 1) k) :=
    {c | ∃ α, c ∈ (X α).smooth 0 k ∧ ∀ v ∈ c.domain, g α (c.base v).1.1 = (c.base v).1.1}
  have hD : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ Y.space ∧
      ∀ O, Y.IsOpen O → c.point v ∈ O → ∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ O := by
    rintro k c ⟨α, hc, hcα⟩ v hv
    refine ⟨?_, fun O hO hvO => ?_⟩
    · have h₁ : c.point v ∈ (X α).bend.space := (X α).mem_space 0 k c hc v hv
      rw [hXY] at h₁
      exact hgp (x := c.point v) (hcα v hv) ▸ h₁
    · have h₁ : (Y.pull (g α) (isSmooth_simplexMap _)).IsOpen
        {x | ((g α x.1.1, x.1.2), x.2) ∈ O} := fun j k _ hc v => hO j k _ hc v
      rw [← hXY] at h₁
      filter_upwards [isOpen_bend (hXc α) h₁ 0 k c hc v hv
        ((congrArg (· ∈ O) (hgp (x := c.point v) (hcα v hv))).mpr hvO), self_mem_nhdsWithin]
        with w hw hw'
      exact (congrArg (· ∈ O) (hgp (x := c.point w) (hcα w hw'))).mp hw
  have h : ∀ x, Y.IsTwoSidedAt x → ∃ O t κ, x ∈ O ∧ Y.IsChart True (univ, {0}) O t κ ∧
      ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ O →
        ContDiffWithinAt ℝ ∞ (fun w => t (c.point w)) c.domain v := by
    rintro x ⟨hx, O, t, κ, hxO, h⟩
    obtain ⟨O', t', κ', hx', h', H⟩ := exists_isChart_of_faces hX hXY hXX hx h hxO
    refine ⟨O', t', κ', hx', h', ?_⟩
    rintro k c ⟨α, hc, hcα⟩ v hv hvO
    have hO := (hD k c ⟨α, hc, hcα⟩ v hv).2 O' h'.isOpen hvO
    exact (H α k ⟨c.domain ∩ {w | c.point w ∈ O'}, c.base, c.place, _⟩
      (restrict_mem_smooth hc inter_subset_left) (fun w hw => hcα w hw.1)
        (fun w hw => hw.2) v ⟨hv, hvO⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hO)
  have h' : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, ¬Y.IsTwoSidedAt (c.point v) → ∃ d ∈ Y.smooth 0 k,
      ∀ᶠ w in 𝓝[c.domain] v, w ∈ d.domain ∧ d.base w = c.base w ∧ d.place w = c.place w := by
    rintro k c ⟨α, hc, hcα⟩ v hv hvY
    obtain ⟨m, hm, O, t, κ, hx, hO⟩ := hXc α _ ((X α).mem_space 0 k c hc v hv)
    have hcO := hO.isOpen 0 k c hc v hv hx
    -- near the point the map stays on one side of the wall
    have hs : ∃ s : ℤˣ, m.2.Nonempty → ∀ᶠ w in 𝓝[c.domain] v, 0 ≤ (s : ℤ) * t (c.point w) 2 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, fun h => (not_nonempty_empty h).elim⟩
      · have h₀ : t (c.point v) 2 ≠ 0 := fun h₀ => by
          have hw : c.point v ∈ (X α).bend.wall := (hO.mem_wall _ hx).2 h₀
          obtain ⟨m', hm', O', t', κ', hx', h'⟩ := hY.exists_isChart (hD k c ⟨α, hc, hcα⟩ v hv).1
          have hXO := hO.bend (by simp [wallModels])
          rw [hXY] at hw hXO
          have e := hgp (x := c.point v) (hcα v hv)
          obtain rfl := (h'.pull (isSmooth_simplexMap _)).eq_of_mem_wall hm'
            ((congrArg (· ∈ O') e).mpr hx') hw hXO hx
          exact hvY ⟨e ▸ hw, _, _, _, hx', h'⟩
        have ht := continuousWithinAt_pi.1 (hO.contDiffWithinAt hc hv hx).continuousWithinAt 2
        rcases h₀.lt_or_gt with h₀ | h₀
        · exact ⟨-1, fun _ => (ht.eventually (gt_mem_nhds h₀)).mono fun w hw => by
            simpa using hw.le⟩
        · exact ⟨1, fun _ => (ht.eventually (lt_mem_nhds h₀)).mono fun w hw => by
            simpa using hw.le⟩
      · exact ⟨1, fun _ => hcO.mono fun w hw => by simpa using (hO.left_inv _ hw).1⟩
      · exact ⟨-1, fun _ => hcO.mono fun w hw => by simpa using (hO.left_inv _ hw).1⟩
      · exact ⟨1, fun _ => hcO.mono fun w hw => by
          simpa using (mem_singleton_iff.1 (hO.left_inv _ hw).1).ge⟩
    obtain ⟨s, hs⟩ := hs
    let d : Plot (simplex l) (0 : Fin 1) k := ⟨c.domain ∩ {w | c.point w ∈ O ∧
      (m.2.Nonempty → 0 ≤ (s : ℤ) * t (c.point w) 2)}, c.base, c.place,
        c.contDiffOn.mono inter_subset_left⟩
    have hd : d ∈ (X α).bend.smooth 0 k :=
      ((hO.bend hm).mem_smooth k d fun w hw => hw.2.1).2 ⟨fun w hw =>
        (hO.contDiffWithinAt hc hw.1 hw.2.1).mono inter_subset_left, fun _ hm w _ =>
          ⟨s, eventually_mem_nhdsWithin.mono fun w hw => hw.2.2 hm⟩⟩
    rw [hXY] at hd
    refine ⟨_, hd, ?_⟩
    filter_upwards [hcO, eventually_imp_distrib_left.2 hs, self_mem_nhdsWithin] with w h₁ h₂ h₃
    exact ⟨⟨h₃, h₁, h₂⟩, Subtype.ext (Prod.ext (hcα w h₃) rfl), rfl⟩
  obtain ⟨Z, hZY, hZ, hDZ⟩ := hY.exists_bend_eq_of_isChart hD h h'
  have hZ' : Z.IsConstructibleBundle := IsConicallySmooth.isConstructibleBundle (hZY ▸ hY) hZ
  refine ⟨Z, hZ', hZY, fun α => Eq.symm ?_⟩
  refine eq_of_bend_eq (hXc α)
    (fun x hx => (hZ'.pull (isSmooth_simplexMap _)).exists_isChart hx) ?_ fun k c hc => ?_
  · rw [hXY, bend_pull, hZY]
  · refine hDZ k ⟨α, ?_, fun v _ => hg α _⟩
    rw [← hXX α α α.2.1] at hc
    exact hc

end HigherFusion.SmoothSpace

end
