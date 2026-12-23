/-
Lemmas only: loops along a strong deformation retraction.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Loops along a retraction

Let a set deform onto a subset, the subset staying put, and let a larger part of it be joined to
the subset within itself.  In each path connected piece of the set that is a union of components
the larger part is path connected and carries all loops.

## Main results

* `FloerLinks.Detection.Collar.isPathConnected_inter_of_retraction`
* `FloerLinks.Detection.Collar.exists_loop_of_retraction`
-/

open Set Topology

namespace FloerLinks.Detection.Collar

variable {X : Type*} [TopologicalSpace X] {U A₀ A S : Set X} {H : ℝ × X → X}

/-- A path of the set from the piece stays in the piece. -/
theorem range_subset_of_component (hcomp : ∀ x ∈ S, connectedComponentIn U x ⊆ S) {a b : X}
    (ha : a ∈ S) (γ : Path a b) (hγ : range γ ⊆ U) : range γ ⊆ S :=
  ((isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range hγ).trans
    (hcomp a ha)

/-- The deformation moves a point of the piece within the piece. -/
theorem retraction_mem (hH : ContinuousOn H (Icc 0 1 ×ˢ U)) (hmem : MapsTo H (Icc 0 1 ×ˢ U) U)
    (h0 : ∀ x ∈ U, H (0, x) = x) (hSU : S ⊆ U)
    (hcomp : ∀ x ∈ S, connectedComponentIn U x ⊆ S) {x : X} (hx : x ∈ S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : H (t, x) ∈ S := by
  have hsub : (fun t => (t, x)) '' Icc (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ U := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨hr, hSU hx⟩
  have hpre : IsPreconnected (H '' ((fun t => (t, x)) '' Icc (0 : ℝ) 1)) :=
    (isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn).image _
      (hH.mono hsub)
  refine hcomp x hx (hpre.subset_connectedComponentIn
    ⟨(0, x), ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, h0 x (hSU hx)⟩
    ((image_mono hsub).trans hmem.image_subset) ⟨(t, x), ⟨t, ht, rfl⟩, rfl⟩)

/-- In the piece the larger part is path connected. -/
theorem isPathConnected_inter_of_retraction (hH : ContinuousOn H (Icc 0 1 ×ˢ U))
    (hmem : MapsTo H (Icc 0 1 ×ˢ U) U) (h0 : ∀ x ∈ U, H (0, x) = x)
    (h1 : ∀ x ∈ U, H (1, x) ∈ A₀) (hfix : ∀ x ∈ A₀, ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = x)
    (hA₀ : A₀ ⊆ A) (hA : A ⊆ U) (hjoin : ∀ x ∈ A, ∃ y ∈ A₀, JoinedIn A x y)
    (hS : IsPathConnected S) (hSU : S ⊆ U)
    (hcomp : ∀ x ∈ S, connectedComponentIn U x ⊆ S) : IsPathConnected (A ∩ S) := by
  obtain ⟨z, hz⟩ := hS.nonempty
  have h1S : ∀ x ∈ S, H (1, x) ∈ A ∩ S := fun x hx =>
    ⟨hA₀ (h1 x (hSU hx)), retraction_mem hH hmem h0 hSU hcomp hx (right_mem_Icc.2 zero_le_one)⟩
  have hdown : ∀ x ∈ A ∩ S, ∃ y ∈ A₀, y ∈ S ∧ JoinedIn (A ∩ S) x y := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hjoin x hx.1
    have hr : range hxy.somePath ⊆ S :=
      range_subset_of_component hcomp hx.2 _ fun _ ⟨t, ht⟩ => ht ▸ hA (hxy.somePath_mem t)
    exact ⟨y, hy, hr hxy.somePath.target_mem_range,
      hxy.somePath, fun t => ⟨hxy.somePath_mem t, hr ⟨t, rfl⟩⟩⟩
  have hlevel : ∀ x ∈ A₀, x ∈ S → JoinedIn (A ∩ S) (H (1, z)) x := fun x hx hxS => by
    have hzx := hS.joinedIn z hz x hxS
    refine ⟨⟨⟨fun t => H (1, hzx.somePath t), ?_⟩, ?_, ?_⟩, fun t => h1S _ (hzx.somePath_mem t)⟩
    · exact hH.comp_continuous (continuous_const.prodMk hzx.somePath.continuous)
        fun t => ⟨right_mem_Icc.2 zero_le_one, hSU (hzx.somePath_mem t)⟩
    · simp
    · simp [hfix x hx 1 (right_mem_Icc.2 zero_le_one)]
  refine ⟨H (1, z), h1S z hz, fun {x} hx => ?_⟩
  obtain ⟨y, hy, hyS, hxy⟩ := hdown x hx
  exact (hlevel y hy hyS).trans hxy.symm

/-- In the piece every loop at a point of the larger part is homotopic to one in that part. -/
theorem exists_loop_of_retraction (hH : ContinuousOn H (Icc 0 1 ×ˢ U))
    (hmem : MapsTo H (Icc 0 1 ×ˢ U) U) (h0 : ∀ x ∈ U, H (0, x) = x)
    (h1 : ∀ x ∈ U, H (1, x) ∈ A₀) (hfix : ∀ x ∈ A₀, ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = x)
    (hA₀ : A₀ ⊆ A) (hA : A ⊆ U) (hjoin : ∀ x ∈ A, ∃ y ∈ A₀, JoinedIn A x y)
    (hSU : S ⊆ U) (hcomp : ∀ x ∈ S, connectedComponentIn U x ⊆ S) {a : X} (ha : a ∈ A ∩ S)
    (p : Path a a) (hp : range p ⊆ S) :
    ∃ q : Path a a, range q ⊆ A ∩ S ∧ ∃ F : Path.Homotopy p q, range F ⊆ S := by
  obtain ⟨b, hb, hab⟩ := hjoin a ha.1
  have hr : range hab.somePath ⊆ S :=
    range_subset_of_component hcomp ha.2 _ fun _ ⟨t, ht⟩ => ht ▸ hA (hab.somePath_mem t)
  have hbS : b ∈ S := hr hab.somePath.target_mem_range
  let γ : Path (⟨a, ha.2⟩ : S) ⟨b, hbS⟩ :=
    { toFun := fun t => ⟨hab.somePath t, hr ⟨t, rfl⟩⟩
      continuous_toFun := hab.somePath.continuous.subtype_mk _
      source' := Subtype.ext hab.somePath.source
      target' := Subtype.ext hab.somePath.target }
  let pS : Path (⟨a, ha.2⟩ : S) ⟨a, ha.2⟩ :=
    { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let p' : Path (⟨b, hbS⟩ : S) ⟨b, hbS⟩ := γ.symm.trans (pS.trans γ)
  have hcont : Continuous fun x : unitInterval × S => H ((x.1 : ℝ), (x.2 : X)) :=
    hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun x => ⟨x.1.2, hSU x.2.2⟩
  let R : unitInterval × S → S := fun x =>
    ⟨H ((x.1 : ℝ), (x.2 : X)), retraction_mem hH hmem h0 hSU hcomp x.2.2 x.1.2⟩
  have hR : Continuous R := hcont.subtype_mk _
  have hRb : ∀ t, R (t, ⟨b, hbS⟩) = ⟨b, hbS⟩ := fun t => Subtype.ext (hfix b hb t t.2)
  let q' : Path (⟨b, hbS⟩ : S) ⟨b, hbS⟩ :=
    { toFun := fun t => R (1, p' t)
      continuous_toFun := hR.comp (continuous_const.prodMk p'.continuous)
      source' := by rw [p'.source, hRb]
      target' := by rw [p'.target, hRb] }
  let F : Path.Homotopy p' q' :=
    { toFun := fun x => R (x.1, p' x.2)
      continuous_toFun := hR.comp (continuous_fst.prodMk (p'.continuous.comp continuous_snd))
      map_zero_left := fun t => Subtype.ext (h0 _ (hSU (p' t).2))
      map_one_left := fun t => rfl
      prop' := fun t x hx => by
        rcases hx with rfl | rfl
        · exact (congrArg (fun y => R (t, y)) p'.source).trans ((hRb t).trans p'.source.symm)
        · exact (congrArg (fun y => R (t, y)) p'.target).trans ((hRb t).trans p'.target.symm) }
  let qS := γ.trans (q'.trans γ.symm)
  have hhom : pS.Homotopic qS := by
    refine Path.Homotopic.Quotient.exact ?_
    have e : Path.Homotopic.Quotient.mk p' = Path.Homotopic.Quotient.mk q' :=
      Path.Homotopic.Quotient.eq.2 ⟨F⟩
    simp only [qS, Path.Homotopic.Quotient.mk_trans, ← e, p', Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨G⟩ := hhom
  refine ⟨(qS.map continuous_subtype_val).cast rfl rfl, ?_,
    (G.map ⟨Subtype.val, continuous_subtype_val⟩).cast (by ext; rfl) (by ext; rfl), ?_⟩
  · rintro _ ⟨t, rfl⟩
    have ht : qS t ∈ range γ ∪ (range q' ∪ range γ.symm) := by
      rw [← Path.trans_range, ← Path.trans_range]
      exact ⟨t, rfl⟩
    rw [Path.symm_range] at ht
    refine ⟨show (qS t : X) ∈ A from ?_, (qS t).2⟩
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · exact hab.somePath_mem s
    · exact hA₀ (h1 _ (hSU (p' s).2))
    · exact hab.somePath_mem s
  · rintro _ ⟨t, rfl⟩
    exact (G t).2

end FloerLinks.Detection.Collar
