/-
Nearby closed curves are freely homotopic.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Mathlib.Topology.Subpath
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# Nearby closed curves are freely homotopic

In a locally path-connected, semilocally simply connected space `X` the free homotopy class of a
closed curve `d : C(Circle, X)` is locally constant for the compact-open topology: `d` has an open
neighbourhood in `C(Circle, X)` all of whose members are homotopic to `d`.

The neighbourhood is the usual one.  The circle is cut into finitely many arcs each of which `d`
maps into an open, path-connected, relatively simply connected set `U j`, and each cut point is
given a smaller path-connected open set `V j` inside the two neighbouring sets.  A curve `κ` that
maps the arcs into the same `U j` and the cut points into the same `V j` is joined to `d` at the
cut points by paths inside the `V j`; the two ways round each of the resulting squares are
homotopic since they lie in `U j`, and the squares add up to a conjugation of the loop of `d` into
the loop of `κ`.

## Main results

* `FundamentalGroup.exists_isOpen_forall_exists_path`: the based form.  Given a neighbourhood `W`
  of the base point `d 1`, every `κ` near `d` comes with a path `δ` inside `W` from `d 1` to
  `κ 1` which conjugates the loop of `d` into the loop of `κ`.
* `FundamentalGroup.exists_isOpen_forall_mulEquivOfPath_circleClass`: the same in the fundamental
  group: the change of base point along `δ` carries the class of the loop of `d` to that of `κ`.
* `FundamentalGroup.exists_isOpen_forall_homotopic`: local constancy of the free homotopy class.
* `FundamentalGroup.exists_isOpen_forall_homotopic_of_eq`: nearby closed curves through the same
  point at a given parameter are homotopic as loops at that point.
* `FundamentalGroup.RepresentsLoop.exists_isOpen`: the closed curves represented by a given
  element of the fundamental group form an open set.
-/

open Topology Set unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A concatenation of two paths inside a set stays inside the set. -/
theorem _root_.Path.trans_mem_of_forall_mem {a b c : X} {p : Path a b} {q : Path b c}
    {S : Set X} (hp : ∀ s, p s ∈ S) (hq : ∀ s, q s ∈ S) (s : I) : (p.trans q) s ∈ S := by
  have h : (p.trans q) s ∈ range (p.trans q) := mem_range_self s
  rw [Path.trans_range] at h
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact hu ▸ hp u
  · exact hu ▸ hq u

/-- A piece of a path between two ordered parameters stays inside a set which contains the
image of the interval between them. -/
theorem _root_.Path.subpath_mem {a b : X} (γ : Path a b) {t₀ t₁ : I} (h : t₀ ≤ t₁) {S : Set X}
    (hS : ∀ u ∈ Icc t₀ t₁, γ u ∈ S) (s : I) : (γ.subpath t₀ t₁) s ∈ S := by
  have h1 : (γ.subpath t₀ t₁) s ∈ range (γ.subpath t₀ t₁) := mem_range_self s
  rw [Path.range_subpath_of_le γ t₀ t₁ h] at h1
  obtain ⟨u, hu, hus⟩ := h1
  exact hus ▸ hS u hu

/-- Paths with the same underlying functions satisfy the same commutation relation up to
homotopy: this moves a relation between paths whose end points are equal, but not syntactically
so, to loops `a'`, `b'` and one connecting path `q`. -/
theorem trans_homotopic_trans_of_forall_eq {x₁ x₂ y₁ y₂ x y : X} {a : Path x₁ x₂}
    {b : Path y₁ y₂} {q₁ : Path x₁ y₁} {q₂ : Path x₂ y₂}
    (h : (a.trans q₂).Homotopic (q₁.trans b)) {a' : Path x x} {b' : Path y y} {q : Path x y}
    (ha : ∀ s, a s = a' s) (hb : ∀ s, b s = b' s) (hq₁ : ∀ s, q₁ s = q s)
    (hq₂ : ∀ s, q₂ s = q s) : (a'.trans q).Homotopic (q.trans b') := by
  have e1 : x₁ = x := by simpa using ha 0
  have e2 : x₂ = x := by simpa using ha 1
  have e3 : y₁ = y := by simpa using hb 0
  have e4 : y₂ = y := by simpa using hb 1
  subst e1 e2 e3 e4
  have e5 : a = a' := Path.ext (funext ha)
  have e6 : b = b' := Path.ext (funext hb)
  have e7 : q₁ = q := Path.ext (funext hq₁)
  have e8 : q₂ = q := Path.ext (funext hq₂)
  subst e5 e6 e7 e8
  exact h

/-- If `a δ` is homotopic to `δ b` then `b` is homotopic to `δ⁻¹ a δ`. -/
theorem homotopic_symm_trans_trans {x y : X} {a : Path x x} {b : Path y y} {δ : Path x y}
    (h : (a.trans δ).Homotopic (δ.trans b)) : b.Homotopic (δ.symm.trans (a.trans δ)) := by
  have h1 : b.Homotopic ((δ.symm.trans δ).trans b) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans b⟩).trans
      (Path.Homotopic.hcomp ⟨Path.Homotopy.reflSymmTrans δ⟩ (Path.Homotopic.refl b))
  have h2 : ((δ.symm.trans δ).trans b).Homotopic (δ.symm.trans (δ.trans b)) :=
    ⟨Path.Homotopy.transAssoc δ.symm δ b⟩
  exact (h1.trans h2).trans (Path.Homotopic.hcomp (Path.Homotopic.refl _) h.symm)

/-- **Nearby closed curves are conjugate by short paths.**  In a locally path-connected,
semilocally simply connected space let `d` be a closed curve and `W` a neighbourhood of its base
point `d 1`.  Then `d` has an open neighbourhood in the compact-open topology of `C(Circle, X)`
every member `κ` of which comes with a path `δ` inside `W` from `d 1` to `κ 1` such that the loop
of `κ` is homotopic to the loop that runs back along `δ`, around `d`, and along `δ`. -/
theorem exists_isOpen_forall_exists_path [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (d : C(Circle, X)) {W : Set X} (hW : W ∈ 𝓝 (d 1)) :
    ∃ N : Set C(Circle, X), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, ∃ δ : Path (d 1) (κ 1),
      (∀ s, δ s ∈ W) ∧ (circleLoop κ).Homotopic (δ.symm.trans ((circleLoop d).trans δ)) := by
  classical
  set γ : Path (d 1) (d 1) := circleLoop d with hγ
  have hγs : ∀ s : I, γ s = d (Circle.exp (2 * Real.pi * s)) := fun s => rfl
  -- the good open sets cover the space
  have hcover : ∀ x : X, ∃ U : {U : Set X // IsOpen U ∧ IsPathConnected U ∧
      IsRelSimplyConnected U}, x ∈ U.1 := fun x => by
    obtain ⟨U, hU, hxU, -, hUp, hUs⟩ := hX.exists_isOpen_isPathConnected (x := x) Filter.univ_mem
    exact ⟨⟨U, hU, hUp, hUs⟩, hxU⟩
  -- cut the interval into pieces each mapped into a good set
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, htc⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun U : {U : Set X // IsOpen U ∧ IsPathConnected U ∧ IsRelSimplyConnected U} =>
        γ ⁻¹' U.1)
      (fun U => U.2.1.preimage γ.continuous)
      (fun s _ => by
        obtain ⟨U, hU⟩ := hcover (γ s)
        exact mem_iUnion.2 ⟨U, hU⟩)
  choose U hU using htc
  have hn1 : t n = 1 := htn n le_rfl
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [ht0] at hn1
    exact zero_ne_one hn1
  have hγ0 : γ (t 0) = d 1 := by rw [ht0]; exact γ.source
  have hγn : γ (t n) = d 1 := by rw [hn1]; exact γ.target
  have hle : ∀ j, t j ≤ t (j + 1) := fun j => htm (Nat.le_succ j)
  have hUl : ∀ j, γ (t j) ∈ (U j).1 := fun j => hU j ⟨le_rfl, hle j⟩
  have hUr : ∀ j, γ (t (j + 1)) ∈ (U j).1 := fun j => hU j ⟨hle j, le_rfl⟩
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn0)
  have hd0 : d 1 ∈ (U 0).1 := hγ0 ▸ hUl 0
  have hdn : d 1 ∈ (U (n - 1)).1 := by
    have h := hUr (n - 1)
    rw [hn', hγn] at h
    exact h
  -- the sets around the cut points
  obtain ⟨V₀, hV₀o, hV₀d, hV₀W, hV₀p, -⟩ := hX.exists_isOpen_isPathConnected
    (x := d 1) (N := ((U 0).1 ∩ (U (n - 1)).1) ∩ W)
    (Filter.inter_mem (((U 0).2.1.inter (U (n - 1)).2.1).mem_nhds ⟨hd0, hdn⟩) hW)
  have hV₀s : V₀ ⊆ (U 0).1 ∩ (U (n - 1)).1 := hV₀W.trans inter_subset_left
  have hV' : ∀ j, ∃ V : Set X, IsOpen V ∧ γ (t (j + 1)) ∈ V ∧ V ⊆ (U (j + 1)).1 ∩ (U j).1 ∧
      IsPathConnected V := fun j => by
    obtain ⟨V, hVo, hV, hVs, hVp, -⟩ := hX.exists_isOpen_isPathConnected
      (x := γ (t (j + 1))) (N := (U (j + 1)).1 ∩ (U j).1)
      (((U (j + 1)).2.1.inter (U j).2.1).mem_nhds ⟨hUl (j + 1), hUr j⟩)
    exact ⟨V, hVo, hV, hVs, hVp⟩
  choose V' hV'o hV'm hV's hV'p using hV'
  -- `V j` is the set around the `j`-th cut point; the first and the last cut point coincide
  set V : ℕ → Set X := fun j => if j = 0 ∨ j = n then V₀ else V' (j - 1) with hVdef
  have hV0 : V 0 = V₀ := if_pos (Or.inl rfl)
  have hVn : V n = V₀ := if_pos (Or.inr rfl)
  have hVj : ∀ j, j + 1 ≠ n → V (j + 1) = V' j := fun j hj => by
    rw [hVdef]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, hj, if_false,
      Nat.add_sub_cancel]
  have hVo : ∀ j, IsOpen (V j) := fun j => by
    rw [hVdef]
    dsimp only
    split_ifs
    · exact hV₀o
    · exact hV'o _
  have hVU : ∀ j, j < n → V j ⊆ (U j).1 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hV0]
      exact hV₀s.trans inter_subset_left
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hVj i hj.ne]
      exact (hV's i).trans inter_subset_left
  have hVU' : ∀ j, j < n → V (j + 1) ⊆ (U j).1 := by
    intro j hj
    by_cases hjn : j + 1 = n
    · rw [hjn, hVn]
      have e : j = n - 1 := by omega
      rw [e]
      exact hV₀s.trans inter_subset_right
    · rw [hVj j hjn]
      exact (hV's j).trans inter_subset_right
  have hγV : ∀ j, j ≤ n → γ (t j) ∈ V j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hV0, hγ0]
      exact hV₀d
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      by_cases hin : i + 1 = n
      · rw [hin, hVn, hγn]
        exact hV₀d
      · rw [hVj i hin]
        exact hV'm i
  -- the neighbourhood
  refine ⟨{κ : C(Circle, X) |
      (∀ j ∈ Finset.range n, MapsTo κ ((fun s : I => Circle.exp (2 * Real.pi * s)) ''
        Icc (t j) (t (j + 1))) (U j).1) ∧
      ∀ j ∈ Finset.range (n + 1), κ (Circle.exp (2 * Real.pi * t j)) ∈ V j}, ?_, ?_, ?_⟩
  · -- it is open
    have h1 : IsOpen (⋂ j ∈ Finset.range n, {κ : C(Circle, X) |
        MapsTo κ ((fun s : I => Circle.exp (2 * Real.pi * s)) '' Icc (t j) (t (j + 1)))
          (U j).1}) :=
      isOpen_biInter_finset fun j _ =>
        ContinuousMap.isOpen_setOfPred_mapsTo
          ((isCompact_Icc).image (by fun_prop)) (U j).2.1
    have h2 : IsOpen (⋂ j ∈ Finset.range (n + 1), {κ : C(Circle, X) |
        κ (Circle.exp (2 * Real.pi * t j)) ∈ V j}) :=
      isOpen_biInter_finset fun j _ =>
        (hVo j).preimage (continuous_eval_const _)
    convert h1.inter h2 using 1
    ext κ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  · -- it contains `d`
    refine ⟨fun j _ => ?_, fun j hj => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hU j hs
    · exact hγV j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · -- its members are homotopic to `d`
    rintro κ ⟨hκU, hκV⟩
    set γ' : Path (κ 1) (κ 1) := circleLoop κ with hγ'
    have hγ'0 : γ' (t 0) = κ 1 := by rw [ht0]; exact γ'.source
    have hγ'n : γ' (t n) = κ 1 := by rw [hn1]; exact γ'.target
    have hκV' : ∀ j, j ≤ n → γ' (t j) ∈ V j := fun j hj =>
      hκV j (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))
    -- the path joining the base points
    have hκ1 : κ 1 ∈ V₀ := by
      have h := hκV' 0 (Nat.zero_le n)
      rwa [hV0, hγ'0] at h
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Path (d 1) (κ 1), ∀ s, q₀ s ∈ V₀ :=
      ⟨(hV₀p.joinedIn _ hV₀d _ hκ1).somePath, (hV₀p.joinedIn _ hV₀d _ hκ1).somePath_mem⟩
    -- the paths joining the cut points
    have hp : ∀ j, ∃ p : Path (γ (t j)) (γ' (t j)), (j ≤ n → ∀ s, p s ∈ V j) ∧
        ((j = 0 ∨ j = n) → ∀ s, p s = q₀ s) := by
      intro j
      by_cases hj : j = 0 ∨ j = n
      · have e1 : γ (t j) = d 1 := by
          rcases hj with rfl | rfl
          · exact hγ0
          · exact hγn
        have e2 : γ' (t j) = κ 1 := by
          rcases hj with rfl | rfl
          · exact hγ'0
          · exact hγ'n
        refine ⟨q₀.cast e1 e2, fun _ s => ?_, fun _ s => rfl⟩
        have hVV : V j = V₀ := by
          rcases hj with rfl | rfl
          · exact hV0
          · exact hVn
        rw [hVV]
        exact hq₀ s
      · by_cases hjn : j ≤ n
        · have hjo : JoinedIn (V j) (γ (t j)) (γ' (t j)) := by
            have hpc : IsPathConnected (V j) := by
              obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 :=
                ⟨j - 1, by have := fun h => hj (Or.inl h); omega⟩
              rw [hVj i fun h => hj (Or.inr h)]
              exact hV'p i
            exact hpc.joinedIn _ (hγV j hjn) _ (hκV' j hjn)
          exact ⟨hjo.somePath, fun _ => hjo.somePath_mem, fun h => absurd h hj⟩
        · have e1 : t j = 1 := htn j (le_of_not_ge hjn)
          have e2 : γ (t j) = d 1 := by rw [e1]; exact γ.target
          have e3 : γ' (t j) = κ 1 := by rw [e1]; exact γ'.target
          exact ⟨q₀.cast e2 e3, fun h => absurd h hjn, fun h => absurd h hj⟩
    choose p hpV hpq using hp
    -- each square commutes up to homotopy
    have hsq : ∀ j, j < n → ((γ.subpath (t j) (t (j + 1))).trans (p (j + 1))).Homotopic
        ((p j).trans (γ'.subpath (t j) (t (j + 1)))) := by
      intro j hj
      refine (U j).2.2.2 _ _ (Path.trans_mem_of_forall_mem
        (Path.subpath_mem γ (hle j) fun u hu => hU j hu)
        fun s => hVU' j hj (hpV (j + 1) hj s))
        (Path.trans_mem_of_forall_mem (fun s => hVU j hj (hpV j hj.le s))
          (Path.subpath_mem γ' (hle j) fun u hu => ?_))
      exact hκU j (Finset.mem_range.2 hj) (mem_image_of_mem _ hu)
    -- the squares add up
    have hind : ∀ j, j ≤ n → ((γ.subpath (t 0) (t j)).trans (p j)).Homotopic
        ((p 0).trans (γ'.subpath (t 0) (t j))) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Path.subpath_self, Path.subpath_self]
        exact Path.Homotopic.trans ⟨Path.Homotopy.reflTrans (p 0)⟩
          (Path.Homotopic.symm ⟨Path.Homotopy.transRefl (p 0)⟩)
      | succ j ih =>
        intro hj
        have hjn : j < n := hj
        have h1 : ((γ.subpath (t 0) (t (j + 1))).trans (p (j + 1))).Homotopic
            (((γ.subpath (t 0) (t j)).trans (γ.subpath (t j) (t (j + 1)))).trans (p (j + 1))) :=
          Path.Homotopic.hcomp
            (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t j) (t (j + 1))⟩)
            (Path.Homotopic.refl _)
        have h2 : (((γ.subpath (t 0) (t j)).trans (γ.subpath (t j) (t (j + 1)))).trans
            (p (j + 1))).Homotopic
            ((γ.subpath (t 0) (t j)).trans ((p j).trans (γ'.subpath (t j) (t (j + 1))))) :=
          Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
            (Path.Homotopic.hcomp (Path.Homotopic.refl _) (hsq j hjn))
        have h3 : ((γ.subpath (t 0) (t j)).trans
            ((p j).trans (γ'.subpath (t j) (t (j + 1))))).Homotopic
            (((p 0).trans (γ'.subpath (t 0) (t j))).trans (γ'.subpath (t j) (t (j + 1)))) :=
          (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
            (Path.Homotopic.hcomp (ih hjn.le) (Path.Homotopic.refl _))
        have h4 : (((p 0).trans (γ'.subpath (t 0) (t j))).trans
            (γ'.subpath (t j) (t (j + 1)))).Homotopic
            ((p 0).trans (γ'.subpath (t 0) (t (j + 1)))) :=
          Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
            (Path.Homotopic.hcomp (Path.Homotopic.refl _)
              ⟨Path.Homotopy.subpathTransSubpath γ' (t 0) (t j) (t (j + 1))⟩)
        exact ((h1.trans h2).trans h3).trans h4
    -- conclusion
    have hfin := hind n le_rfl
    have hsub : ∀ (c : C(Circle, X)) (s : I),
        ((circleLoop c).subpath (t 0) (t n)) s = circleLoop c s := by
      intro c s
      rw [ht0, hn1]
      simp only [Path.subpath, Path.coe_mk', ContinuousMap.coe_mk, Function.comp_apply,
        Icc.convexComb_zero_one]
    exact ⟨q₀, fun s => (hV₀W (hq₀ s)).2, homotopic_symm_trans_trans
      (trans_homotopic_trans_of_forall_eq hfin (hsub d) (hsub κ) (hpq 0 (Or.inl rfl))
        (hpq n (Or.inr rfl)))⟩

/-- **Nearby closed curves have conjugate classes.**  In a locally path-connected, semilocally
simply connected space let `d` be a closed curve and `W` a neighbourhood of its base point `d 1`.
Then `d` has an open neighbourhood in `C(Circle, X)` every member `κ` of which comes with a path
`δ` inside `W` from `d 1` to `κ 1` such that the change of base point along `δ` carries the class
of the loop of `d` to the class of the loop of `κ`. -/
theorem exists_isOpen_forall_mulEquivOfPath_circleClass [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (d : C(Circle, X)) {W : Set X} (hW : W ∈ 𝓝 (d 1)) :
    ∃ N : Set C(Circle, X), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, ∃ δ : Path (d 1) (κ 1),
      (∀ s, δ s ∈ W) ∧ fundamentalGroupMulEquivOfPath δ (circleClass d) = circleClass κ := by
  obtain ⟨N, hN, hd, hNh⟩ := exists_isOpen_forall_exists_path hX d hW
  refine ⟨N, hN, hd, fun κ hκ => ?_⟩
  obtain ⟨δ, hδW, hδ⟩ := hNh κ hκ
  refine ⟨δ, hδW, ?_⟩
  show fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk (circleLoop d))) =
    fromPath (Path.Homotopic.Quotient.mk (circleLoop κ))
  rw [Path.Homotopic.Quotient.eq.2 hδ]
  rfl

/-- **Nearby closed curves are freely homotopic.**  In a locally path-connected, semilocally
simply connected space every closed curve `d` has an open neighbourhood, in the compact-open
topology of `C(Circle, X)`, all of whose members are freely homotopic to `d`. -/
theorem exists_isOpen_forall_homotopic [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (d : C(Circle, X)) :
    ∃ N : Set C(Circle, X), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, κ.Homotopic d := by
  obtain ⟨N, hN, hd, hNh⟩ := exists_isOpen_forall_exists_path hX d (W := univ) Filter.univ_mem
  refine ⟨N, hN, hd, fun κ hκ => ?_⟩
  obtain ⟨δ, -, hδ⟩ := hNh κ hκ
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap (δ.symm.trans ((circleLoop d).trans δ))
  have h1 : κ.Homotopic ℓ := homotopic_of_path_homotopic hδ (fun _ => rfl) hℓ
  have h2 : ℓ.Homotopic d := by
    refine homotopic_of_conj δ.symm (circleLoop d) (fun s => ?_) (fun _ => rfl)
    rw [hℓ, Path.symm_symm]
  exact h1.trans h2

/-- **The closed curves represented by an element of the fundamental group form an open set**,
in a locally path-connected, semilocally simply connected space: every closed curve represented
by `g` has an open neighbourhood of closed curves represented by `g`. -/
theorem RepresentsLoop.exists_isOpen [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) {x₀ : X} {g : FundamentalGroup X x₀} {d : C(Circle, X)}
    (h : RepresentsLoop g d) :
    ∃ N : Set C(Circle, X), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, RepresentsLoop g κ := by
  obtain ⟨N, hN, hd, hNh⟩ := exists_isOpen_forall_homotopic hX d
  exact ⟨N, hN, hd, fun κ hκ => h.of_homotopic (hNh κ hκ).symm⟩

/-- A loop which is conjugate to another one by a null-homotopic loop is homotopic to it. -/
theorem homotopic_of_homotopic_symm_trans_trans {a : X} {p q δ : Path a a}
    (h : p.Homotopic (δ.symm.trans (q.trans δ))) (hδ : δ.Homotopic (Path.refl a)) :
    p.Homotopic q := by
  have h1 : (δ.symm.trans (q.trans δ)).Homotopic
      ((Path.refl a).symm.trans (q.trans (Path.refl a))) :=
    Path.Homotopic.hcomp (Path.Homotopic.symm₂ hδ)
      (Path.Homotopic.hcomp (Path.Homotopic.refl q) hδ)
  have h2 : ((Path.refl a).symm.trans (q.trans (Path.refl a))).Homotopic
      (q.trans (Path.refl a)) := by
    rw [Path.refl_symm]
    exact ⟨Path.Homotopy.reflTrans _⟩
  have h3 : (q.trans (Path.refl a)).Homotopic q := ⟨Path.Homotopy.transRefl q⟩
  exact ((h.trans h1).trans h2).trans h3

/-- **Nearby closed curves through the same point are homotopic as loops at that point.**  Let
`d` be a closed curve of a locally path-connected, semilocally simply connected space and `t` a
parameter.  Then `d` has an open neighbourhood in `C(Circle, X)` such that for every member `κ`
which passes through the same point as `d` at the parameter `t`, the loops of `κ` and of `d`
run once from the parameter `t` are homotopic relative to their common end point. -/
theorem exists_isOpen_forall_homotopic_of_eq [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (d : C(Circle, X)) (t : ℝ) :
    ∃ N : Set C(Circle, X), IsOpen N ∧ d ∈ N ∧ ∀ κ ∈ N, ∀ {x : X} (p q : Path x x),
      (∀ s : I, p s = κ (Circle.exp (2 * Real.pi * (t + s)))) →
      (∀ s : I, q s = d (Circle.exp (2 * Real.pi * (t + s)))) → p.Homotopic q := by
  -- the rotation of the circle which moves the parameter `t` to the base point
  let rot : C(Circle, Circle) := ⟨fun z => Circle.exp (2 * Real.pi * t) * z, by fun_prop⟩
  have hrot : ∀ (κ : C(Circle, X)) (s : ℝ),
      κ.comp rot (Circle.exp (2 * Real.pi * s)) = κ (Circle.exp (2 * Real.pi * (t + s))) := by
    intro κ s
    change κ (Circle.exp (2 * Real.pi * t) * Circle.exp (2 * Real.pi * s)) = _
    rw [← Circle.exp_add, ← mul_add]
  obtain ⟨U, hU, hUs⟩ := hX (d.comp rot 1)
  obtain ⟨N₀, hN₀, hdN₀, hN₀h⟩ := exists_isOpen_forall_exists_path hX (d.comp rot) hU
  refine ⟨(fun κ : C(Circle, X) => κ.comp rot) ⁻¹' N₀,
    hN₀.preimage (ContinuousMap.continuous_precomp rot), hdN₀, fun κ hκ x p q hp hq => ?_⟩
  obtain ⟨δ, hδU, hδ⟩ := hN₀h (κ.comp rot) hκ
  have hx : x = d.comp rot 1 := by
    have h1 := hq 0
    rw [Path.source, Set.Icc.coe_zero, ← hrot, mul_zero, Circle.exp_zero] at h1
    exact h1
  subst hx
  have hb : κ.comp rot 1 = d.comp rot 1 := by
    have h1 := hp 0
    rw [Path.source, Set.Icc.coe_zero, ← hrot, mul_zero, Circle.exp_zero] at h1
    exact h1.symm
  have hq' : q = circleLoop (d.comp rot) := by
    ext s
    rw [hq s, ← hrot]
    rfl
  have key : ∀ {b : X} (hb : b = d.comp rot 1) (P : Path b b) (δ : Path (d.comp rot 1) b),
      (∀ s, δ s ∈ U) → (∀ s, P s = p s) →
      P.Homotopic (δ.symm.trans ((circleLoop (d.comp rot)).trans δ)) → p.Homotopic q := by
    intro b hb P δ hδU hP hδ
    subst hb
    have hPp : P = p := Path.ext (funext hP)
    rw [hPp, ← hq'] at hδ
    exact homotopic_of_homotopic_symm_trans_trans hδ
      (hUs δ (Path.refl _) hδU fun _ => mem_of_mem_nhds hU)
  refine key hb (circleLoop (κ.comp rot)) δ hδU (fun s => ?_) hδ
  rw [hp s, ← hrot]
  rfl

end FundamentalGroup
