import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Paths in thin neighbourhoods of compact sets

Let a compact, locally path connected set `K` lie in an open set `V` which is simply connected
near each point of `K`.  Then `K` has an open neighbourhood `U` in `V` every point of which is
joined in it to `K`, and in which every path between points of `K` is homotopic in `V` to a path in
`K`.  So what is known about the loops of a capped grope holds for all its thin neighbourhoods; no
regular neighbourhood is needed.

## Main results

* `FundamentalGroup.exists_isOpen_forall_homotopic_into`.
-/

open Set Topology unitInterval

namespace FundamentalGroup

variable {M : Type*} [TopologicalSpace M]

/-- Paths of an open set with values in a simply connected subset are homotopic there. -/
theorem homotopic_of_subset_isSimplyConnected {V B : Set M} (hB : IsSimplyConnected B) (hBV : B ⊆ V)
    {a b : V} (p q : Path a b) (hp : ∀ t, (p t : M) ∈ B) (hq : ∀ t, (q t : M) ∈ B) :
    p.Homotopic q := by
  have := hB.simplyConnectedSpace
  have ha : (a : M) ∈ B := by simpa using hp 0
  have hb : (b : M) ∈ B := by simpa using hp 1
  let lift : ∀ r : Path a b, (∀ t, (r t : M) ∈ B) → Path (⟨a, ha⟩ : B) ⟨b, hb⟩ := fun r hr =>
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)
  exact ⟨{ toFun := fun x => ⟨(H x : M), hBV (H x).2⟩
           continuous_toFun := by fun_prop
           map_zero_left := fun t => Subtype.ext (by simp [lift])
           map_one_left := fun t => Subtype.ext (by simp [lift])
           prop' := fun s t ht => Subtype.ext (by
             have := congrArg Subtype.val (H.prop' s t ht)
             simpa [lift] using this) }⟩

variable [RegularSpace M] [LocallyPathConnectedSpace M]

/-- A compact set has a fine cover by path connected open sets, indexed by its points, two of
which meet only within one member of a given cover. -/
theorem exists_starRefinement {K : Set M} (hK : IsCompact K) {A : M → Set M}
    (hA : ∀ x ∈ K, IsOpen (A x) ∧ x ∈ A x) :
    ∃ Q : M → Set M, (∀ y ∈ K, IsOpen (Q y) ∧ y ∈ Q y ∧ IsPathConnected (Q y)) ∧
      ∀ y ∈ K, ∀ z ∈ K, (Q y ∩ Q z).Nonempty → ∃ x ∈ K, Q y ⊆ A x ∧ Q z ⊆ A x := by
  have hex : ∀ x : M, ∃ C : Set M, x ∈ K → C ∈ 𝓝 x ∧ IsClosed C ∧ C ⊆ A x := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨C, hC, hCc, hCA⟩ := exists_mem_nhds_isClosed_subset ((hA x hx).1.mem_nhds (hA x hx).2)
      exact ⟨C, fun _ => ⟨hC, hCc, hCA⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose C hC using hex
  obtain ⟨T, hcov⟩ := hK.elim_nhds_subcover' (fun x _ => interior (C x))
    fun x hx => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hC x hx).1)
  classical
  have hsel : ∀ y : M, ∃ x : M, y ∈ K → x ∈ K ∧ ∃ h : x ∈ K, (⟨x, h⟩ : K) ∈ T ∧ y ∈ interior (C x) :=
    fun y => by
      by_cases hy : y ∈ K
      · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
        exact ⟨x, fun _ => ⟨x.2, x.2, hx, hyx⟩⟩
      · exact ⟨y, fun h => absurd h hy⟩
  choose c hc using hsel
  set Q₀ : M → Set M := fun y => interior (C (c y)) ∩
    ⋂ x ∈ T, if y ∈ C x then A x else (C x)ᶜ
  have hQ₀ : ∀ y ∈ K, IsOpen (Q₀ y) ∧ y ∈ Q₀ y := fun y hy => by
    refine ⟨isOpen_interior.inter (isOpen_biInter_finset fun x _ => ?_), (hc y hy).2.choose_spec.2, ?_⟩
    · split
      exacts [(hA x x.2).1, (hC x x.2).2.1.isOpen_compl]
    · refine mem_iInter₂.2 fun x _ => ?_
      split
      exacts [(hC x x.2).2.2 ‹_›, ‹_›]
  refine ⟨fun y => pathComponentIn (Q₀ y) y, fun y hy => ⟨(hQ₀ y hy).1.pathComponentIn y,
    mem_pathComponentIn_self (hQ₀ y hy).2, isPathConnected_pathComponentIn (hQ₀ y hy).2⟩,
    fun y hy z hz ⟨u, hu, hu'⟩ => ?_⟩
  obtain ⟨hxK, hxT, hzx⟩ := (hc z hz).2
  have hu0 := pathComponentIn_subset hu
  have hu1 := interior_subset (pathComponentIn_subset hu').1
  have hyC : y ∈ C (c z) := by
    by_contra hcon
    have := mem_iInter₂.1 hu0.2 ⟨c z, hxK⟩ hxT
    rw [if_neg hcon] at this
    exact this hu1
  refine ⟨c z, hxK, fun v hv => ?_, fun v hv => ?_⟩
  · have := mem_iInter₂.1 (pathComponentIn_subset hv).2 ⟨c z, hxK⟩ hxT
    rwa [if_pos hyC] at this
  · exact (hC (c z) hxK).2.2 (interior_subset (pathComponentIn_subset hv).1)

/-- **Paths in a thin neighbourhood deform into the compact set.** -/
theorem exists_isOpen_forall_homotopic_into {K V : Set M} (hK : IsCompact K)
    [LocallyPathConnectedSpace K] (hKV : K ⊆ V)
    (hsc : ∀ x ∈ K, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ V ∧ IsSimplyConnected B) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧ (∀ a ∈ U, ∃ k ∈ K, JoinedIn U a k) ∧
      ∀ {a b : V}, (a : M) ∈ K → (b : M) ∈ K → ∀ γ : Path a b, (∀ t, (γ t : M) ∈ U) →
        ∃ δ : Path a b, (∀ t, (δ t : M) ∈ K) ∧ γ.Homotopic δ := by
  choose! B hBo hxB hBV hBs using hsc
  -- in `A x` the points of `K` are joined to `x` inside `K ∩ B x`
  have hex : ∀ x : M, ∃ A : Set M, x ∈ K → IsOpen A ∧ x ∈ A ∧ A ⊆ B x ∧
      ∀ k ∈ A, k ∈ K → JoinedIn (K ∩ B x) x k := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨O, hO, hOP⟩ := isOpen_induced_iff.1
        (((hBo x hx).preimage continuous_subtype_val).pathComponentIn (⟨x, hx⟩ : K))
      refine ⟨O ∩ B x, fun _ => ⟨hO.inter (hBo x hx), ⟨?_, hxB x hx⟩, inter_subset_right,
        fun k hk hkK => ?_⟩⟩
      · exact hOP.symm.subset (mem_pathComponentIn_self (F := Subtype.val ⁻¹' B x) (hxB x hx))
      · obtain ⟨p, hp⟩ : JoinedIn (Subtype.val ⁻¹' B x : Set K) ⟨x, hx⟩ ⟨k, hkK⟩ :=
          hOP.subset (show (⟨k, hkK⟩ : K) ∈ Subtype.val ⁻¹' O from hk.1)
        exact ⟨p.map continuous_subtype_val, fun t => ⟨(p t).2, hp t⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose A hA using hex
  obtain ⟨Q, hQ, hstar⟩ := exists_starRefinement hK fun x hx => ⟨(hA x hx).1, (hA x hx).2.1⟩
  have hQV : ∀ y ∈ K, Q y ⊆ V := fun y hy => by
    obtain ⟨x, hx, hyx, -⟩ := hstar y hy y hy ⟨y, (hQ y hy).2.1, (hQ y hy).2.1⟩
    exact hyx.trans ((hA x hx).2.2.1.trans (hBV x hx))
  refine ⟨⋃ y ∈ K, Q y, isOpen_biUnion fun y hy => (hQ y hy).1,
    fun y hy => mem_biUnion hy (hQ y hy).2.1, iUnion₂_subset hQV, fun u hu => ?_, ?_⟩
  · obtain ⟨y, hy, huy⟩ := mem_iUnion₂.1 hu
    exact ⟨y, hy, ((hQ y hy).2.2.joinedIn u huy y (hQ y hy).2.1).mono
      fun v hv => mem_biUnion hy hv⟩
  intro a b ha hb γ hγ
  -- corners of `K` at the ends of the steps, joined by short paths
  have step : ∀ (u : V) {y z : V}, (y : M) ∈ K → (z : M) ∈ K → (u : M) ∈ Q y → (u : M) ∈ Q z →
      ∃ (x : M) (q' : Path y z), x ∈ K ∧ Q y ⊆ B x ∧ Q z ⊆ B x ∧
        ∀ t, (q' t : M) ∈ K ∧ (q' t : M) ∈ B x := by
    intro u y z hy hz huy huz
    obtain ⟨x, hx, hyx, hzx⟩ := hstar _ hy _ hz ⟨u, huy, huz⟩
    obtain ⟨p, hp⟩ := (((hA x hx).2.2.2 _ (hyx (hQ _ hy).2.1) hy).symm).trans
      ((hA x hx).2.2.2 _ (hzx (hQ _ hz).2.1) hz)
    exact ⟨x, { toFun := fun t => ⟨p t, hKV (hp t).1⟩
                continuous_toFun := by fun_prop
                source' := Subtype.ext (by simp)
                target' := Subtype.ext (by simp) }, hx, hyx.trans (hA x hx).2.2.1,
      hzx.trans (hA x hx).2.2.1, fun t => hp t⟩
  obtain ⟨t, ht0, htmono, ⟨n, htn⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun y : K => (fun s => (γ s : M)) ⁻¹' Q y)
    (fun y => (hQ y y.2).1.preimage (by fun_prop))
    (fun s _ => by
      obtain ⟨y, hy, hsy⟩ := mem_iUnion₂.1 (hγ s)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hsy⟩)
  have key : ∀ m, ∃ (y : V) (c : Path (γ (t m)) y) (δ : Path (γ (t 0)) y), (y : M) ∈ K ∧
      (∀ s, (c s : M) ∈ Q y) ∧ (∀ s, (δ s : M) ∈ K) ∧
        ((γ.subpath (t 0) (t m)).trans c).Homotopic δ := by
    intro m
    induction m with
    | zero =>
      have hK0 : ((γ (t 0) : V) : M) ∈ K := by rw [ht0, γ.source]; exact ha
      refine ⟨γ (t 0), Path.refl _, Path.refl _, hK0, fun _ => (hQ _ hK0).2.1, fun _ => hK0, ?_⟩
      rw [Path.subpath_self]
      exact ⟨Path.Homotopy.transRefl _⟩
    | succ m ih =>
      obtain ⟨y, c, δ, hy, hc, hδ, hh⟩ := ih
      obtain ⟨⟨z, hz⟩, hseg⟩ := htc m
      have hz0 : ((γ (t m) : V) : M) ∈ Q z := hseg (left_mem_Icc.2 (htmono (Nat.le_succ m)))
      obtain ⟨p, hp⟩ := (hQ z hz).2.2.joinedIn _ (hseg (right_mem_Icc.2 (htmono (Nat.le_succ m))))
        z (hQ z hz).2.1
      let c' : Path (γ (t (m + 1))) (⟨z, hKV hz⟩ : V) :=
        { toFun := fun s => ⟨p s, hQV z hz (hp s)⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext p.source
          target' := Subtype.ext p.target }
      obtain ⟨x, q', hx, hyx, hzx, hq'⟩ := step (γ (t m)) (z := ⟨z, hKV hz⟩) hy hz
        (by simpa using hc 0) hz0
      refine ⟨_, c', δ.trans q', hz, fun s => hp s, ?_, ?_⟩
      · intro s
        rw [Path.trans_apply]
        split
        exacts [hδ _, (hq' _).1]
      · have hsquare : ((γ.subpath (t m) (t (m + 1))).trans c').Homotopic (c.trans q') := by
          refine homotopic_of_subset_isSimplyConnected (hBs x hx) (hBV x hx) _ _ (fun s => ?_)
            fun s => ?_
          · rw [Path.trans_apply]
            split
            · refine hzx (hseg ?_)
              rw [← uIcc_of_le (htmono (Nat.le_succ m)), ← Path.range_subpathAux]
              exact mem_range_self _
            · exact hzx (hp _)
          · rw [Path.trans_apply]
            split
            exacts [hyx (hc _), (hq' _).2]
        refine Path.Homotopic.trans ?_ (hh.hcomp (Path.Homotopic.refl q'))
        refine Path.Homotopic.trans (Path.Homotopic.hcomp
          (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t m) (t (m + 1))⟩)
          (Path.Homotopic.refl c')) ?_
        refine Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩ ?_
        exact Path.Homotopic.trans ((Path.Homotopic.refl _).hcomp hsquare)
          (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩)
  obtain ⟨y, c, δ, hy, hc, hδ, hh⟩ := key n
  have hbn : γ (t n) = b := by rw [htn n le_rfl, γ.target]
  have ha0 : γ (t 0) = a := by rw [ht0, γ.source]
  have hbQ : ((γ (t n) : V) : M) ∈ K := by rw [hbn]; exact hb
  obtain ⟨x, q', hx, hyx, hbx, hq'⟩ := step (γ (t n)) hy hbQ (by simpa using hc 0) (hQ _ hbQ).2.1
  refine ⟨(δ.trans q').cast ha0.symm hbn.symm, fun s => ?_, ?_⟩
  · rw [Path.cast_coe, Path.trans_apply]
    split
    exacts [hδ _, (hq' _).1]
  · have hback : (c.trans q').Homotopic (Path.refl (γ (t n))) :=
      homotopic_of_subset_isSimplyConnected (hBs x hx) (hBV x hx) _ _ (fun s => by
        rw [Path.trans_apply]
        split
        exacts [hyx (hc _), (hq' _).2]) fun s => hbx (hQ _ hbQ).2.1
    have h1 : (γ.subpath (t 0) (t n)).Homotopic (δ.trans q') := by
      refine Path.Homotopic.trans ?_ (hh.hcomp (Path.Homotopic.refl q'))
      refine Path.Homotopic.trans ?_ (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩)
      exact Path.Homotopic.trans (Path.Homotopic.symm ⟨Path.Homotopy.transRefl _⟩)
        ((Path.Homotopic.refl _).hcomp hback.symm)
    have h2 : γ = (γ.subpath (t 0) (t n)).cast ha0.symm hbn.symm := by
      ext s
      simp [Path.subpath, ht0, htn n le_rfl]
    have h3 : ((γ.subpath (t 0) (t n)).cast ha0.symm hbn.symm).Homotopic
        ((δ.trans q').cast ha0.symm hbn.symm) := h1.pathCast _ _
    exact (congrArg (fun p : Path a b => p.Homotopic ((δ.trans q').cast ha0.symm hbn.symm)) h2).mpr h3

end FundamentalGroup
