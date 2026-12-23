/-
Reduced suspensions of path-connected spaces are simply connected.
-/
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.RelativeCohomology.Suspension

/-!
# The reduced suspension of a path-connected space is simply connected

The reduced suspension of a well-pointed space is the union of a contractible neighbourhood `W` of
its base point and of the complement of the base point.  Every point `[x, t]` is joined to the base
point by the path `s ↦ [x, s t]`.  A path off the base point lifts to the cylinder, so it is
homotopic to the path that runs to the base point and back along these rays; and in `W` the same
holds, because the loops `s ↦ [x, s]` are null-homotopic if the space is path-connected.

## Main results

* `SimplyConnectedSpace.of_forall_homotopic`: a covering criterion.
* `PointedTopCat.pathConnectedSpace_right_suspension`: reduced suspensions are path-connected.
* `PointedTopCat.IsWellPointed.simplyConnectedSpace_suspension`: the suspension is simply connected.
-/

open Set unitInterval Topology

/-- **A covering criterion for simple connectedness.**  Let two open sets cover a space, and let the
paths `η x` join a point to every point `x`.  If every path in one of the two sets is homotopic to
the way along these paths, the space is simply connected. -/
theorem SimplyConnectedSpace.of_forall_homotopic {Y : Type*} [TopologicalSpace Y] {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {w : Y} (η : ∀ x : Y, Path w x)
    (hη : ∀ (x y : Y) (p : Path x y), ((∀ t, p t ∈ U) ∨ (∀ t, p t ∈ V)) →
      ((η x).trans p).Homotopic (η y)) : SimplyConnectedSpace Y := by
  have hη' : ∀ (x y : Y) (p : Path x y), ((∀ t, p t ∈ U) ∨ (∀ t, p t ∈ V)) →
      p.Homotopic ((η x).symm.trans (η y)) := fun x y p hp => by
    have h := Path.Homotopic.Quotient.eq.2 (hη x y p hp)
    rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans, ← h]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have key : ∀ {a b : Y} (γ : Path a b), γ.Homotopic ((η a).symm.trans (η b)) := fun {a b} γ => by
    have h := subpath_homotopic_of_cover hU hV hUV η hη' γ
    rw [Path.subpath_zero_one] at h
    have gen : ∀ (a' b' : Y) (ha : a' = a) (hb : b' = b),
        (γ.cast ha hb).Homotopic ((η a').symm.trans (η b')) →
          γ.Homotopic ((η a).symm.trans (η b)) := by
      rintro _ _ rfl rfl h
      simpa using h
    exact gen _ _ γ.source γ.target h
  rw [simply_connected_iff_paths_homotopic']
  exact ⟨⟨⟨w⟩, fun x y => ⟨(η x).symm.trans (η y)⟩⟩, fun p p' => (key p).trans (key p').symm⟩

namespace PointedTopCat

universe u

variable {X : PointedTopCat.{u}}

/-- The projection of the cylinder to the suspension. -/
private def proj (X : PointedTopCat.{u}) : C(X.right × I, (suspension.obj X).right) :=
  ⟨fun p => Quot.mk _ p, continuous_quot_mk⟩

private theorem proj_eq_pt {p : X.right × I} (hp : SuspensionCollapsed X.pt p) :
    proj X p = (suspension.obj X).pt :=
  (suspension_mk_eq_pt_iff X p).2 hp

/-- The ray from the base point to a point of the suspension, along the points `[x, s t]`. -/
private def ray (p : X.right × I) : Path (suspension.obj X).pt (proj X p) where
  toFun s := proj X (p.1, s * p.2)
  continuous_toFun := by fun_prop
  source' := proj_eq_pt (Or.inr (Or.inl (zero_mul _)))
  target' := congrArg (fun t => proj X (p.1, t)) (one_mul _)

variable (X) in
/-- Reduced suspensions are path-connected. -/
theorem pathConnectedSpace_right_suspension : PathConnectedSpace (suspension.obj X).right := by
  have h : ∀ z, Joined (suspension.obj X).pt z := fun z => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep z
    exact ⟨ray p⟩
  exact ⟨⟨(suspension.obj X).pt⟩, fun x y => (h x).symm.trans (h y)⟩

/-- The loop `s ↦ [x, s]` of the suspension of a path-connected space is null-homotopic. -/
private theorem meridian_homotopic [PathConnectedSpace X.right] (x : X.right)
    {l : Path (suspension.obj X).pt (suspension.obj X).pt} (hl : ∀ s, l s = proj X (x, s)) :
    l.Homotopic (Path.refl _) := by
  let c : Path x X.pt := PathConnectedSpace.somePath x X.pt
  have h := Path.Homotopic.of_square ⟨fun z => proj X (c z.2, z.1), by fun_prop⟩
    l (Path.refl _) (Path.refl _) (Path.refl _)
    (fun s => by rw [hl]; exact congrArg (fun y => proj X (y, s)) c.source.symm)
    (fun s => (proj_eq_pt (Or.inr (Or.inr rfl))).symm)
    (fun s => (proj_eq_pt (Or.inr (Or.inl rfl))).symm)
    (fun s => (proj_eq_pt (Or.inl c.target)).symm)
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simpa using h

/-- The ray to a point near the upper end of the cylinder is homotopic to the one from above. -/
private theorem ray_homotopic [PathConnectedSpace X.right] (p : X.right × I)
    {r : Path (suspension.obj X).pt (proj X p)} (hr : ∀ s, r s = proj X (p.1, σ (s * σ p.2))) :
    (ray p).Homotopic r := by
  let l : Path (suspension.obj X).pt (suspension.obj X).pt :=
    { toFun s := proj X (p.1, s)
      continuous_toFun := by fun_prop
      source' := proj_eq_pt (Or.inr (Or.inl rfl))
      target' := proj_eq_pt (Or.inr (Or.inr rfl)) }
  have h := Path.Homotopic.of_square ⟨fun z => proj X (p.1, z.1 * σ (z.2 * σ p.2)), by fun_prop⟩
    l r (Path.refl _) (ray p)
    (fun s => by simp [l]) (fun s => by simp [hr])
    (fun s => (proj_eq_pt (Or.inr (Or.inl (zero_mul _)))).symm)
    (fun s => by simp [ray])
  have hl := meridian_homotopic p.1 (l := l) fun s => rfl
  rw [← Path.Homotopic.Quotient.eq] at h hl ⊢
  simpa [hl] using h.symm

/-- **Reduced suspensions are simply connected.**  The reduced suspension of a well-pointed
path-connected space is simply connected. -/
theorem IsWellPointed.simplyConnectedSpace_suspension (hX : X.IsWellPointed)
    [PathConnectedSpace X.right] : SimplyConnectedSpace (PointedTopCat.suspension.obj X).right := by
  obtain ⟨hcl, V, h, hVo, hV, h0, hpt, hVV, h1⟩ := hX
  obtain ⟨K, hK0, hKpt, hKV, hK1⟩ := exists_suspension_deformation X h h0 hpt hVV h1
  choose r hr using fun z : (PointedTopCat.suspension.obj X).right => Quot.exists_rep z
  have hW : ContractibleSpace (suspensionEnds X V) := by
    refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, pt_mem_suspensionEnds X hV⟩, ⟨
      { toFun := fun z => ⟨K (z.1, z.2), hKV z.1 z.2 z.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (hK0 z)
        map_one_left := fun z => Subtype.ext (hK1 z z.2) }⟩⟩
  have hS : IsSimplyConnected (suspensionEnds X V) :=
    (inferInstance : SimplyConnectedSpace (suspensionEnds X V))
  refine SimplyConnectedSpace.of_forall_homotopic (isOpen_suspensionEnds X hVo hV)
    (isClosed_singleton_suspension_pt X hcl).isOpen_compl ?_
    (fun z => (ray (r z)).cast rfl (hr z).symm) fun x y p hp => ?_
  · refine eq_univ_of_forall fun z => ?_
    by_cases hz : z = (PointedTopCat.suspension.obj X).pt
    exacts [Or.inl (hz ▸ pt_mem_suspensionEnds X hV), Or.inr hz]
  rcases hp with hp | hp
  · -- a path in the contractible neighbourhood
    have key : ∀ z ∈ suspensionEnds X V, ∃ q : Path (PointedTopCat.suspension.obj X).pt z,
        (∀ s, q s ∈ suspensionEnds X V) ∧ ((ray (r z)).cast rfl (hr z).symm).Homotopic q := by
      intro z hz
      have hmem := fun p => mk_mem_suspensionEnds_iff X hV p
      have hz' := (hmem (r z)).1 ((hr z).symm ▸ hz)
      by_cases h23 : (r z).1 ∈ V ∨ ((r z).2 : ℝ) < 1 / 3
      · refine ⟨_, fun s => (hmem ((r z).1, s * (r z).2)).2 (h23.imp_right fun h3 => Or.inl ?_),
          .refl _⟩
        exact (mul_le_of_le_one_left (r z).2.2.1 s.2.2).trans_lt h3
      · have h3 : 2 / 3 < ((r z).2 : ℝ) := by
          rcases hz' with h3 | h3 | h3
          exacts [absurd (Or.inl h3) h23, absurd (Or.inr h3) h23, h3]
        let q : Path (PointedTopCat.suspension.obj X).pt (proj X (r z)) :=
          { toFun s := proj X ((r z).1, σ (s * σ (r z).2))
            continuous_toFun := by fun_prop
            source' := proj_eq_pt (Or.inr (Or.inr (by simp)))
            target' := by simp }
        refine ⟨q.cast rfl (hr z).symm, fun s => (hmem _).2 (Or.inr (Or.inr ?_)), ?_⟩
        · have h4 := mul_le_of_le_one_left (σ (r z).2).2.1 s.2.2
          simp only [coe_symm_eq, Icc.coe_mul] at h4 ⊢
          linarith
        · exact (ray_homotopic (r z) fun s => rfl).pathCast rfl (hr z).symm
    have hx : x ∈ suspensionEnds X V := p.source ▸ hp 0
    have hy : y ∈ suspensionEnds X V := p.target ▸ hp 1
    obtain ⟨q, hq, hqx⟩ := key x hx
    obtain ⟨q', hq', hqy⟩ := key y hy
    refine ((hqx.hcomp (.refl p)).trans
      (Path.Homotopic.of_forall_mem_of_isSimplyConnected hS _ _ (fun s => ?_) hq')).trans hqy.symm
    have hs : (q.trans p) s ∈ range (q.trans p) := mem_range_self s
    rw [Path.trans_range] at hs
    rcases hs with ⟨u, hu⟩ | ⟨u, hu⟩
    exacts [hu ▸ hq u, hu ▸ hp u]
  · -- a path off the base point lifts to the cylinder
    let e := (AlgebraicTopology.isHomeomorph_restrictPreimage_suspension X hcl).homeomorph
    let l : C(I, X.right × I) := ⟨fun s => (e.symm ⟨p s, hp s⟩).1, by fun_prop⟩
    have hl : ∀ s, proj X (l s) = p s := fun s =>
      congrArg Subtype.val (e.apply_symm_apply ⟨p s, hp s⟩)
    have hlr : ∀ s, l s = r (p s) := fun s => by
      rcases (suspension_mk_eq_mk_iff X (l s) (r (p s))).1 ((hl s).trans (hr _).symm) with h | h
      exacts [h, absurd ((hl s).symm.trans (proj_eq_pt h.1)) (hp s)]
    have h := Path.Homotopic.of_square
      ⟨fun z => proj X ((l z.1).1, z.2 * (l z.1).2), by fun_prop⟩ (Path.refl _)
      ((ray (r y)).cast rfl (hr y).symm) ((ray (r x)).cast rfl (hr x).symm) p
      (fun s => (proj_eq_pt (Or.inr (Or.inl (zero_mul _)))).symm)
      (fun s => show proj X ((r y).1, s * (r y).2) = _ by simp [hlr])
      (fun s => show proj X ((r x).1, s * (r x).2) = _ by simp [hlr]) (fun s => by simp [hl])
    rw [← Path.Homotopic.Quotient.eq] at h ⊢
    simpa using h.symm

end PointedTopCat
