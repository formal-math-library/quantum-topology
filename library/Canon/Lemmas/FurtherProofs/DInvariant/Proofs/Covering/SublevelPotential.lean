import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Covering.TransportPotential
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Potentials swept up the sublevels of a function

Let `f` be a non-negative function on a compact space such that near every point `x` with
`0 < f x` the points of smaller value form, in small neighbourhoods, a path-connected set, and
near every zero so do the zeros.  Then a potential of a path transport on the zero set extends
uniquely to a potential on the whole space: no handle of index zero or one is attached as the
level rises.

## Main results

* `FurtherProofs.DInvariant.PathTransport.exists_isPotentialOn_of_semilocallySimplyConnected`:
  potentials near the points.
* `FurtherProofs.DInvariant.PathTransport.exists_isPotentialOn_nhds`: one step of the extension.
* `FurtherProofs.DInvariant.PathTransport.eqOn_of_sublevel`: uniqueness.
* `FurtherProofs.DInvariant.PathTransport.exists_isPotentialOn_univ_of_sublevel`: existence. -/

open Set Filter Topology

universe u v

namespace FurtherProofs.DInvariant.PathTransport

open FurtherProofs.DInvariant

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] {τ : PathTransport X G}

/-- Two potentials which agree at a point of a path-connected set agree on it. -/
theorem IsPotentialOn.eqOn_of_isPathConnected {P : Set X} {u u' : X → G}
    (h : τ.IsPotentialOn P u) (h' : τ.IsPotentialOn P u') (hP : IsPathConnected P) {x : X}
    (hx : x ∈ P) (he : u x = u' x) : EqOn u u' P := fun y hy => by
  obtain ⟨c, hc⟩ := h.exists_const_mul h' hP
  obtain rfl : c = 1 := by simpa [← he] using hc x hx
  simp [hc y hy]

/-- A point of a locally path-connected space has an open path-connected neighbourhood inside any
given one. -/
theorem exists_isOpen_isPathConnected [LocallyPathConnectedSpace X] {x : X} {N : Set X}
    (hN : N ∈ 𝓝 x) : ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsPathConnected U := by
  obtain ⟨U₀, hsub, ho, hx⟩ := mem_nhds_iff.1 hN
  exact ⟨pathComponentIn U₀ x, ho.pathComponentIn x, mem_pathComponentIn_self hx,
    pathComponentIn_subset.trans hsub, isPathConnected_pathComponentIn hx⟩

/-- A path transport has a potential near every point of a locally path-connected, semilocally
simply connected space. -/
theorem exists_isPotentialOn_of_semilocallySimplyConnected [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (τ : PathTransport X G) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ u, τ.IsPotentialOn U u := by
  classical
  obtain ⟨U, hUo, hxU, -, hUc, hUs⟩ :=
    hX.exists_isOpen_isPathConnected (univ_mem : (univ : Set X) ∈ 𝓝 x)
  refine ⟨U, hUo.mem_nhds hxU, fun y =>
    if hy : y ∈ U then τ.toFun (hUc.joinedIn x hxU y hy).somePath else 1, fun a b γ hγ => ?_⟩
  have ha : a ∈ U := by simpa using hγ 0
  have hb : b ∈ U := by simpa using hγ 1
  simp only [dif_pos ha, dif_pos hb]
  rw [eq_inv_mul_iff_mul_eq, ← τ.map_trans]
  refine τ.map_homotopic (hUs _ _ (fun t => ?_) fun t =>
    (hUc.joinedIn x hxU b hb).somePath_mem t)
  rcases (Path.trans_range (hUc.joinedIn x hxU a ha).somePath γ).subset (mem_range_self t) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ (hUc.joinedIn x hxU a ha).somePath_mem s
  · exact hs ▸ hγ s

variable [LocallyPathConnectedSpace X]
  (hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ u, τ.IsPotentialOn U u)

include hloc in
/-- **One step**: a potential on a subset `D` of a closed set `C`, near each point of which the
points of `D` form small path-connected sets, extends to a potential near all points of `C`. -/
theorem exists_isPotentialOn_nhds [CompactSpace X] [T2Space X] {C D : Set X} (hC : IsClosed C)
    (hDC : D ⊆ C)
    (hD : ∀ x ∈ C, ∀ N ∈ 𝓝 x, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsPathConnected (U ∩ D))
    {ψ : X → G} (hψ : ∀ y ∈ D, ∃ V ∈ 𝓝 y, τ.IsPotentialOn (V ∩ D) ψ) :
    ∃ u : X → G, EqOn u ψ D ∧ ∀ x ∈ C, ∃ V ∈ 𝓝 x, τ.IsPotentialOn V u := by
  classical
  -- normalised potentials near the points
  have hpt : ∀ x : C, ∃ (U : Set X) (h : X → G), IsOpen U ∧ (x : X) ∈ U ∧
      τ.IsPotentialOn U h ∧ EqOn h ψ (U ∩ D) := by
    rintro ⟨x, hx⟩
    obtain ⟨U₀, hU₀, u₀, hu₀⟩ := hloc x
    obtain ⟨U, hUo, hxU, hUsub, hUc⟩ := hD x hx U₀ hU₀
    have hu : τ.IsPotentialOn U u₀ := hu₀.mono hUsub
    obtain ⟨z, hz, -⟩ := id hUc
    have : PreconnectedSpace ↥(U ∩ D) :=
      isPreconnected_iff_preconnectedSpace.1 hUc.isConnected.isPreconnected
    have hlc : IsLocallyConstant fun y : ↥(U ∩ D) => ψ y * (u₀ y)⁻¹ := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
      obtain ⟨V, hV, hVψ⟩ := hψ y y.2.2
      obtain ⟨V', hV'o, hyV', hV'sub, hV'c⟩ := hD y (hDC y.2.2) (V ∩ U)
        (inter_mem hV (hUo.mem_nhds y.2.1))
      obtain ⟨c, hc⟩ := ((hu.mono fun p hp => (hV'sub hp.1).2) :
        τ.IsPotentialOn (V' ∩ D) u₀).exists_const_mul
        (hVψ.mono fun p hp => ⟨(hV'sub hp.1).1, hp.2⟩) hV'c
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hV'o.mem_nhds hyV')] with y' hy'
      rw [hc y ⟨hyV', y.2.2⟩, hc y' ⟨hy', y'.2.2⟩]
      group
    refine ⟨U, fun p => ψ z * (u₀ z)⁻¹ * u₀ p, hUo, hxU, hu.const_mul _, fun y hy => ?_⟩
    have e := hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨z, hz⟩
    simp only at e
    show ψ z * (u₀ z)⁻¹ * u₀ y = ψ y
    rw [← e]
    group
  choose U h hUo hxU hh hhψ using hpt
  have hcl : ∀ x : C, ∃ K : Set X, K ∈ 𝓝 (x : X) ∧ IsClosed K ∧ K ⊆ U x := fun x =>
    exists_mem_nhds_isClosed_subset ((hUo x).mem_nhds (hxU x))
  choose K hK hKc hKU using hcl
  obtain ⟨s, hs⟩ := hC.isCompact.elim_finite_subcover (fun x : C => interior (K x))
    (fun _ => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hK ⟨x, hx⟩)⟩
  -- the points where two of the potentials differ
  let B : Set X := ⋃ i ∈ s, ⋃ j ∈ s, {y | y ∈ K i ∩ K j ∧ h i y ≠ h j y}
  have hBc : IsClosed B := by
    refine s.finite_toSet.isClosed_biUnion fun i _ => s.finite_toSet.isClosed_biUnion fun j _ => ?_
    refine isClosed_iff_nhds.2 fun y hy => ?_
    have hmem : y ∈ K i ∩ K j := by
      refine (isClosed_iff_nhds.1 ((hKc i).inter (hKc j))) y fun N hN => ?_
      obtain ⟨p, hpN, hp, -⟩ := hy N hN
      exact ⟨p, hpN, hp⟩
    refine ⟨hmem, fun he => ?_⟩
    obtain ⟨V, hVo, hyV, hVsub, hVc⟩ := exists_isOpen_isPathConnected
      (((hUo i).inter (hUo j)).mem_nhds ⟨hKU i hmem.1, hKU j hmem.2⟩)
    obtain ⟨p, hpV, -, hp⟩ := hy V (hVo.mem_nhds hyV)
    exact hp (((hh i).mono fun q hq => (hVsub hq).1).eqOn_of_isPathConnected
      ((hh j).mono fun q hq => (hVsub hq).2) hVc hyV he hpV)
  have hBC : ∀ x ∈ C, x ∉ B := by
    rintro x hx hxB
    simp only [B, mem_iUnion] at hxB
    obtain ⟨i, -, j, -, hmem, hne⟩ := hxB
    obtain ⟨V, hVo, hxV, hVsub, hVc⟩ := exists_isOpen_isPathConnected
      (((hUo i).inter (hUo j)).mem_nhds ⟨hKU i hmem.1, hKU j hmem.2⟩)
    obtain ⟨V', hV'o, hxV', hV'sub, hV'c⟩ := hD x hx V (hVo.mem_nhds hxV)
    obtain ⟨z, hz, -⟩ := id hV'c
    have e : h i z = h j z := (hhψ i ⟨(hVsub (hV'sub hz.1)).1, hz.2⟩).trans
      (hhψ j ⟨(hVsub (hV'sub hz.1)).2, hz.2⟩).symm
    exact hne (((hh i).mono fun q hq => (hVsub hq).1).eqOn_of_isPathConnected
      ((hh j).mono fun q hq => (hVsub hq).2) hVc (hV'sub hz.1) e hxV)
  refine ⟨fun y => if y ∈ D then ψ y else if hy : ∃ i ∈ s, y ∈ interior (K i) then h hy.choose y
    else 1, fun y hy => if_pos hy, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x ∈ interior (K i) := by simpa using hs hx
  refine ⟨interior (K i) ∩ Bᶜ,
    (isOpen_interior.inter hBc.isOpen_compl).mem_nhds ⟨hxi, hBC x hx⟩,
    ((hh i).mono fun y hy => hKU i (interior_subset hy.1)).congr fun y hy => ?_⟩
  by_cases hyD : y ∈ D
  · rw [if_pos hyD]
    exact hhψ i ⟨hKU i (interior_subset hy.1), hyD⟩
  · have hex : ∃ i ∈ s, y ∈ interior (K i) := ⟨i, hi, hy.1⟩
    rw [if_neg hyD, dif_pos hex]
    by_contra hne
    refine hy.2 ?_
    simp only [B, mem_iUnion]
    exact ⟨i, hi, hex.choose, hex.choose_spec.1,
      ⟨interior_subset hy.1, interior_subset hex.choose_spec.2⟩, hne⟩

variable {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
  (hpos : ∀ x, 0 < f x → ∀ N ∈ 𝓝 x, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧
    IsPathConnected (U ∩ {y | f y < f x}))

include hf hf0 hpos in
/-- **Uniqueness**: potentials near the points of a sublevel which agree on the zero set agree
on the sublevel. -/
theorem eqOn_of_sublevel [CompactSpace X] {t : ℝ} {u u' : X → G}
    (hu : ∀ x, f x ≤ t → ∃ V ∈ 𝓝 x, τ.IsPotentialOn V u)
    (hu' : ∀ x, f x ≤ t → ∃ V ∈ 𝓝 x, τ.IsPotentialOn V u')
    (h0 : EqOn u u' (f ⁻¹' {0})) : EqOn u u' {x | f x ≤ t} := by
  intro x₀ hx₀
  by_contra hne
  have hnear : ∀ y, f y ≤ t → ∃ V, IsOpen V ∧ y ∈ V ∧ IsPathConnected V ∧
      τ.IsPotentialOn V u ∧ τ.IsPotentialOn V u' := fun y hy => by
    obtain ⟨V, hV, hVu⟩ := hu y hy
    obtain ⟨V', hV', hVu'⟩ := hu' y hy
    obtain ⟨U, hUo, hyU, hUsub, hUc⟩ := exists_isOpen_isPathConnected (inter_mem hV hV')
    exact ⟨U, hUo, hyU, hUc, hVu.mono fun p hp => (hUsub hp).1,
      hVu'.mono fun p hp => (hUsub hp).2⟩
  have hclosed : IsClosed {y | f y ≤ t ∧ u y ≠ u' y} := by
    refine isClosed_iff_nhds.2 fun y hy => ?_
    have hyt : f y ≤ t := (isClosed_iff_nhds.1 (isClosed_le hf continuous_const)) y fun N hN =>
      let ⟨p, hpN, hp, _⟩ := hy N hN
      ⟨p, hpN, hp⟩
    refine ⟨hyt, fun he => ?_⟩
    obtain ⟨V, hVo, hyV, hVc, hVu, hVu'⟩ := hnear y hyt
    obtain ⟨p, hpV, -, hp⟩ := hy V (hVo.mem_nhds hyV)
    exact hp (hVu.eqOn_of_isPathConnected hVu' hVc hyV he hpV)
  obtain ⟨y, ⟨hyt, hyne⟩, hmin⟩ :=
    hclosed.isCompact.exists_isMinOn ⟨x₀, hx₀, hne⟩ hf.continuousOn
  have hypos : 0 < f y := (hf0 y).lt_of_ne fun e => hyne (h0 e.symm)
  obtain ⟨V, hVo, hyV, hVc, hVu, hVu'⟩ := hnear y hyt
  obtain ⟨U, -, -, hUsub, hUc⟩ := hpos y hypos V (hVo.mem_nhds hyV)
  obtain ⟨z, hz, -⟩ := id hUc
  have hzne : u z ≠ u' z := fun he =>
    hyne (hVu.eqOn_of_isPathConnected hVu' hVc (hUsub hz.1) he hyV)
  exact (show f z < f y from hz.2).not_ge
    (isMinOn_iff.1 hmin z ⟨(le_of_lt hz.2).trans hyt, hzne⟩)

include hloc hf hf0 hpos in
/-- **Existence**: a potential on the zero set, near whose points the zeros form small
path-connected sets, extends to the whole space. -/
theorem exists_isPotentialOn_univ_of_sublevel [CompactSpace X] [T2Space X]
    (hzero : ∀ x, f x = 0 → ∀ N ∈ 𝓝 x, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧
      IsPathConnected (U ∩ f ⁻¹' {0}))
    {ψ : X → G} (hψ : ∀ y, f y = 0 → ∃ V ∈ 𝓝 y, τ.IsPotentialOn (V ∩ f ⁻¹' {0}) ψ) :
    ∃ u : X → G, EqOn u ψ (f ⁻¹' {0}) ∧ τ.IsPotentialOn univ u := by
  classical
  set A : Set X := f ⁻¹' {0}
  let Good : ℝ → Prop := fun t =>
    ∃ u : X → G, EqOn u ψ A ∧ ∀ x, f x ≤ t → ∃ V ∈ 𝓝 x, τ.IsPotentialOn V u
  have hbase : Good 0 := by
    obtain ⟨u, he, hu⟩ := exists_isPotentialOn_nhds hloc (C := A) (D := A)
      (isClosed_singleton.preimage hf) subset_rfl (fun x hx => hzero x hx) fun y hy => hψ y hy
    exact ⟨u, he, fun x hx => hu x (le_antisymm hx (hf0 x))⟩
  have hup : ∀ t, Good t → ∃ η > 0, Good (t + η) := by
    rintro t ⟨u, he, hu⟩
    let P : Set X := {x | ∃ V ∈ 𝓝 x, τ.IsPotentialOn V u}
    have hP : IsClosed Pᶜ := isClosed_compl_iff.2 <| isOpen_iff_mem_nhds.2 fun x ⟨V, hV, hVu⟩ =>
      mem_of_superset (interior_mem_nhds.2 hV) fun y hy =>
        ⟨V, mem_interior_iff_mem_nhds.1 hy, hVu⟩
    rcases Pᶜ.eq_empty_or_nonempty with h | hne
    · exact ⟨1, one_pos, u, he, fun x _ => by_contra fun hx => h.le hx⟩
    obtain ⟨y, hy, hmin⟩ := hP.isCompact.exists_isMinOn hne hf.continuousOn
    have hty : t < f y := lt_of_not_ge fun hle => hy (hu y hle)
    exact ⟨(f y - t) / 2, by linarith, u, he, fun x hx => by_contra fun hxP => by
      linarith [isMinOn_iff.1 hmin x hxP]⟩
  have hlim : ∀ c, 0 < c → (∀ t < c, Good t) → Good c := by
    intro c hc hall
    choose U hU hUp using fun t : Iio c => hall t t.2
    have hag : ∀ (a b : Iio c) (x : X), f x ≤ a → f x ≤ b → U a x = U b x := fun a b x ha hb => by
      rcases le_total (a : ℝ) b with hab | hba
      · exact eqOn_of_sublevel hf hf0 hpos (hUp a) (fun y hy => hUp b y (hy.trans hab))
          (fun y hy => (hU a hy).trans (hU b hy).symm) ha
      · exact eqOn_of_sublevel hf hf0 hpos (fun y hy => hUp a y (hy.trans hba)) (hUp b)
          (fun y hy => (hU a hy).trans (hU b hy).symm) hb
    let ψ' : X → G := fun x =>
      if hx : f x < c then U ⟨(f x + c) / 2, show _ < c by linarith⟩ x else 1
    have hψ' : ∀ (a : Iio c) x, f x ≤ a → ψ' x = U a x := fun a x ha => by
      have hx : f x < c := ha.trans_lt a.2
      simp only [ψ', dif_pos hx]
      exact hag _ a x (by show f x ≤ (f x + c) / 2; linarith) ha
    obtain ⟨u, he, hu⟩ := exists_isPotentialOn_nhds hloc (C := {x | f x ≤ c})
      (D := {x | f x < c}) (ψ := ψ') (isClosed_le hf continuous_const)
      (fun x hx => le_of_lt (α := ℝ) hx)
      (fun x hx N hN => by
        rcases (show f x ≤ c from hx).lt_or_eq with hlt | he
        · obtain ⟨V, hVo, hxV, hVsub, hVc⟩ := exists_isOpen_isPathConnected
            (inter_mem hN ((isOpen_lt hf continuous_const).mem_nhds hlt))
          exact ⟨V, hVo, hxV, fun p hp => (hVsub hp).1,
            by rwa [inter_eq_left.2 fun p hp => (hVsub hp).2]⟩
        · obtain rfl := he
          exact hpos x hc N hN)
      fun y hy => by
        have hy' : f y < c := hy
        let a : Iio c := ⟨(f y + c) / 2, show _ < c by linarith⟩
        obtain ⟨V, hV, hVu⟩ := hUp a y (show f y ≤ (f y + c) / 2 by linarith)
        refine ⟨V ∩ {p | f p < a}, inter_mem hV ((isOpen_lt hf continuous_const).mem_nhds
          (show f y < (f y + c) / 2 by linarith)), ?_⟩
        exact (hVu.mono fun p hp => hp.1.1).congr fun p hp => (hψ' a p (le_of_lt hp.1.2)).symm
    refine ⟨u, fun y hy => ?_, hu⟩
    have h0 : f y = 0 := hy
    rw [he (show f y < c by linarith), hψ' ⟨0, hc⟩ y h0.le]
    exact hU _ hy
  obtain ⟨b, hb⟩ := (isCompact_range hf).bddAbove
  let b' := max b 0
  let S : Set ℝ := {t | t ∈ Icc 0 b' ∧ Good t}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, le_max_right _ _⟩, hbase⟩
  have hSb : BddAbove S := ⟨b', fun t ht => ht.1.2⟩
  set c := sSup S
  have hc0 : 0 ≤ c := le_csSup hSb hS0
  have hcb : c ≤ b' := csSup_le ⟨0, hS0⟩ fun t ht => ht.1.2
  have hgc : Good c := by
    rcases hc0.eq_or_lt with e | hpos'
    · exact e ▸ hbase
    refine hlim c hpos' fun t ht => ?_
    obtain ⟨s, ⟨-, u, he, hu⟩, hts⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ ht
    exact ⟨u, he, fun x hx => hu x (hx.trans hts.le)⟩
  obtain ⟨η, hη, u, he, hu⟩ := hup c hgc
  have hall : b' ≤ c + η := by
    by_contra! h
    have := le_csSup hSb (show c + η ∈ S from ⟨⟨by linarith, h.le⟩, u, he, hu⟩)
    linarith
  refine ⟨u, he, ?_⟩
  choose V hV hVu using fun x => hu x ((hb (mem_range_self x)).trans
    ((le_max_left b 0).trans hall))
  refine (IsPotentialOn.iUnion (fun x => isOpen_interior (s := V x))
    fun x => (hVu x).mono interior_subset).mono fun x _ => ?_
  exact mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hV x)⟩

end FurtherProofs.DInvariant.PathTransport
