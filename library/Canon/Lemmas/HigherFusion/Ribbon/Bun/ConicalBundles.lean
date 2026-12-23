import Canon.Lemmas.HigherFusion.Ribbon.Bun.BentBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bun.BundleCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ChartRestrictions
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicalTopology
import Canon.Lemmas.HigherFusion.Ribbon.Bun.StandardBundle

/-!
# Constructible bundles over the `0`-simplex and conically smooth families

A constructible bundle over the `0`-simplex is a conically smooth family if only those smooth maps
to it are considered that stay on one side of the walls.  Conversely, a space that becomes such a
family is a constructible bundle if it has coordinates that are smooth across the walls.

## Main results

* `HigherFusion.SmoothSpace.IsConstructibleBundle.bend`
* `HigherFusion.SmoothSpace.IsConicallySmooth.isConstructibleBundle`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open Place (position position_mk)

variable {P : ParameterSpace} {X Y : SmoothSpace P 0} {e : Prop} {m : Set ℝ × Set ℝ}
  {O : Set (P.Places 0)} {t : P.Places 0 → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × P.Point → P.Places 0} {k : ℕ}

/-- The open part on which there are coordinates is isomorphic to an open part of the standard
manifold with a wall. -/
theorem IsChart.isIsomorphic (h : X.IsChart e m O t κ) (hY : Y.space = (basic P m).space)
    (h' : Y.IsChart e m Y.space (fun x => position 3 x.2) fun z => ((z.2, default), ⟨3, z.1⟩)) :
    ∃ O', Y.IsOpen O' ∧ (X.inter O).IsIsomorphic (Y.inter O') := by
  let N : Set ((Fin 3 → ℝ) × P.Point) := interior {z | z.1 2 ∈ m.1 →
    κ z ∈ O ∧ t (κ z) = z.1 ∧ (κ z).1.1 = z.2}
  let τ (y : P.Places 0) : (Fin 3 → ℝ) × P.Point := (position 3 y.2, y.1.1)
  have hτ {x} : τ (x.1, ⟨3, t x⟩) = (t x, x.1.1) := Prod.ext (position_mk _) rfl
  have hf {x} (hx : x ∈ O) : (x.1, (⟨3, t x⟩ : Place)) ∈ Y.space ∧ τ (x.1, ⟨3, t x⟩) ∈ N :=
    ⟨hY.ge ⟨t x, rfl, (h.left_inv x hx).1⟩, hτ ▸ mem_interior_iff_mem_nhds.2 (h.right_inv x hx)⟩
  have hg {y} (hy : y ∈ Y.space) (hyN : τ y ∈ N) := interior_subset hyN (h'.left_inv y hy).1
  have hg' {y} (hy : y ∈ Y.space) (hyN : τ y ∈ N) : (y.1, (κ (τ y)).2) = κ (τ y) :=
    Prod.ext (Prod.ext (hg hy hyN).2.2.symm (Subsingleton.elim _ _)) rfl
  let O' : Set (P.Places 0) := Y.space ∩ {y | τ y ∈ N}
  let g (y : P.Places 0) : Place := (κ (τ y)).2
  obtain ⟨F, hF, hFe⟩ := exists_isSmoothMap (X := X.inter O) (Y := Y.inter O')
    (f := fun x => ⟨3, t x⟩) (fun x hx => ⟨(hf hx.2).1, hf hx.2⟩)
    (fun x hx => ⟨(h'.mem_wall _ (hf hx.2).1).2 ((position_mk (t x)).symm ▸
      (h.mem_wall x hx.2).1 hx.1), hf hx.2⟩) fun j k c ⟨hc, hcO⟩ => by
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        refine ⟨(h'.mem_smooth k (c.map fun x => ⟨3, t x⟩) fun v hv => (hf (hcO v hv)).1).2 ?_,
          fun v hv => hf (hcO v hv)⟩
        simpa only [Plot.map, Plot.point, position_mk] using (h.mem_smooth k c hcO).1 hc
  obtain ⟨G, hG, hGe⟩ := exists_isSmoothMap (X := Y.inter O') (Y := X.inter O) (f := g)
    (fun y ⟨_, hy, hyN⟩ => (congrArg (· ∈ (X.inter O).space) (hg' hy hyN)).mpr
      ⟨h.subset (hg hy hyN).1, (hg hy hyN).1⟩)
    (fun y ⟨hyw, hy, hyN⟩ => (congrArg (· ∈ (X.inter O).wall) (hg' hy hyN)).mpr
      ⟨(h.mem_wall _ (hg hy hyN).1).2 ((hg hy hyN).2.1.symm ▸ (h'.mem_wall y hy).1 hyw),
        (hg hy hyN).1⟩) fun j k c ⟨hc, hcN⟩ => by
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        have e v (hv : v ∈ c.domain) : (c.map g).point (n := 0) (j := 0) v =
          κ (τ (c.point (n := 0) (j := 0) v)) := hg' (hcN v hv).1 (hcN v hv).2
        have hO v (hv : v ∈ c.domain) : (c.map g).point (n := 0) (j := 0) v ∈ O :=
          e v hv ▸ (hg (hcN v hv).1 (hcN v hv).2).1
        have ht v (hv : v ∈ c.domain) : t ((c.map g).point (n := 0) (j := 0) v) =
            position 3 (c.point (n := 0) (j := 0) v).2 :=
          e v hv ▸ (hg (hcN v hv).1 (hcN v hv).2).2.1
        obtain ⟨h₁, h₂⟩ := (h'.mem_smooth k c fun v hv => (hcN v hv).1).1 hc
        refine ⟨(h.mem_smooth k _ hO).2 ⟨h₁.congr ht, fun he hm v hv => ?_⟩, hO⟩
        refine (h₂ he hm v hv).imp fun s hs => ?_
        filter_upwards [hs, self_mem_nhdsWithin] with w hw hwc
        rwa [ht w hwc]
  refine ⟨_, h'.isOpen_inter_preimage isOpen_interior, F, G, hF, hG, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hGe (hF.mapsTo x hx), hFe hx]
    exact congrArg Prod.snd ((congrArg κ hτ).trans (h.left_inv x hx.2).2)
  · rw [hFe (hG.mapsTo y hy), hGe hy]
    obtain ⟨_, hy, hyN⟩ := hy
    refine (congrArg (Sigma.mk 3) ((congrArg t (hg' hy hyN)).trans (hg hy hyN).2.1)).trans ?_
    exact congrArg Prod.snd (h'.left_inv y hy).2

/-- Countably many charts suffice. -/
theorem exists_isCharts_of_forall [LindelofSpace X.Carrier]
    (h : ∀ x ∈ X.space, ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ X.IsChart e m O t κ) :
    ∃ O : ℕ → Set (P.Places 0), X.space ⊆ ⋃ i, O i ∧
      ∀ i, ∃ m ∈ wallModels, ∃ t κ, X.IsChart e m (O i) t κ := by
  choose! m hm O t κ hx h using h
  obtain ⟨s, hs, hsX⟩ := countable_cover_nhds (X := X.Carrier) (U := fun x => {y | y.1 ∈ O x.1})
    fun x => (h x.1 x.2).isOpen.isOpen_carrier.mem_nhds (hx x.1 x.2)
  obtain ⟨f, hf⟩ := ((hs.image fun x => O x.1).insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨f, fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hsX.ge (mem_univ ⟨x, hx⟩))
    obtain ⟨i, hi⟩ := hf.le (mem_insert_of_mem _ ⟨y, hy, rfl⟩)
    exact mem_iUnion.2 ⟨i, hi ▸ hxy⟩
  · obtain hi | ⟨y, -, hi⟩ := hf.ge ⟨i, rfl⟩
    · refine ⟨_, .inl rfl, 0, fun z => ((z.2, default), default), hi ▸ ⟨fun _ _ _ _ _ _ h => h.elim,
        empty_subset _, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun k c hc => ?_⟩⟩
      refine iff_of_true (X.mem_smooth 0 k c fun v hv => (hc v hv).elim)
        ⟨fun v hv => (hc v hv).elim, fun _ _ v hv => (hc v hv).elim⟩
    · exact ⟨_, hm y.1 y.2, _, _, (show O y.1 = f i from hi) ▸ h y.1 y.2⟩

/-- Fibre bundles are fibre bundles for the conically smooth structure. -/
theorem IsFibreBundle.bend {X : SmoothSpace P 0} (h : X.IsFibreBundle 0) :
    X.bend.IsFibreBundle 0 := by
  intro b hb
  obtain ⟨V, hV, τ, h₁, h₂⟩ := h b hb
  refine ⟨V, hV, τ, h₁, fun k c hc => and_congr (h₂ k c hc) (forall₂_congr fun v _ => ?_)⟩
  have hi (z : (Fin k → ℝ) × ℝ) : Fin.init (Fin.snoc z.1 z.2 : Fin (k + 1) → ℝ) = z.1 :=
    Fin.init_snoc (α := fun _ => ℝ) z.2 z.1
  have hl (z : (Fin k → ℝ) × ℝ) : (Fin.snoc z.1 z.2 : Fin (k + 1) → ℝ) (Fin.last k) = z.2 :=
    Fin.snoc_last (α := fun _ => ℝ) z.2 z.1
  have hcd : ∀ᶠ z in 𝓝[c.domain] v ×ˢ 𝓝[≥] (0 : ℝ), z.1 ∈ c.domain :=
    eventually_mem_nhdsWithin.prod_inl _
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨?_, ?_⟩
  · filter_upwards [h, self_mem_nhdsWithin] with w hw hwc
    exact ((h₁ _ (hc w hwc).1 (hc w hwc).2.1).2 _ (hc w hwc).2.2).2 hw
  · filter_upwards [h, self_mem_nhdsWithin] with w hw hwc
    exact ((h₁ _ (hc w hwc).1 (hc w hwc).2.1).2 _ (hc w hwc).2.2).1 hw
  · rintro ⟨d, hd, H⟩
    let D : Set (Fin (k + 1) → ℝ) := {w ∈ d.domain | Fin.init w ∈ c.domain ∧
      d.base w = c.base (Fin.init w)}
    have hD := (h₂ (k + 1) ⟨D, d.base, d.place, d.contDiffOn.mono fun _ h => h.1⟩ fun w hw =>
      ⟨hw.2.2 ▸ (hc _ hw.2.1).1, hw.2.2 ▸ (hc _ hw.2.1).2.1, X.mem_space _ _ d hd w hw.1⟩).1
        (restrict_mem_smooth hd fun _ h => h.1)
    refine ⟨_, hD, ?_⟩
    filter_upwards [H, hcd] with z ⟨h₃, h₄, h₅, h₆⟩ hz
    have e : d.point (Fin.snoc z.1 z.2) =
        (overSimplex 0 (c.base z.1), d.place (Fin.snoc z.1 z.2)) :=
      Prod.ext (congrArg (overSimplex 0) h₄) rfl
    refine ⟨⟨h₃, by rwa [hi], by rw [h₄, hi]⟩, rfl, fun h => ?_, fun h => h₆ ?_⟩
    · exact congrArg τ (Prod.ext (congrArg (overSimplex 0) h₄) (h₅ h))
    · rw [e]
      refine ((h₁ _ (hc _ hz).1 (hc _ hz).2.1).2 _ (e ▸ X.mem_space _ _ d hd _ h₃)).1 ?_
      exact (congrArg (fun x => (overSimplex 0 b, τ x) ∈ X.wall) e).mp h
  · rintro ⟨d, hd, H⟩
    let D : Set (Fin (k + 1) → ℝ) := {w ∈ d.domain | Fin.init w ∈ c.domain ∧ d.base w = b}
    have hσ w (hw : w ∈ D) : ∃ y, (overSimplex 0 (c.base (Fin.init w)), y) ∈ X.space ∧
        τ (overSimplex 0 (c.base (Fin.init w)), y) = d.place w := by
      refine (h₁ _ (hc _ hw.2.1).1 (hc _ hw.2.1).2.1).1.surjOn ?_
      exact (congrArg (fun b => (overSimplex 0 b, d.place w) ∈ X.space) hw.2.2).mp
        (X.mem_space _ _ d hd w hw.1)
    choose! σ hσ using hσ
    have hin : ContDiff ℝ ∞ (Fin.init : (Fin (k + 1) → ℝ) → Fin k → ℝ) := by
      unfold Fin.init
      fun_prop
    have hD := (h₂ (k + 1) ⟨D, fun w => c.base (Fin.init w), σ, c.contDiffOn.comp hin.contDiffOn
      fun w hw => hw.2.1⟩ fun w hw => ⟨(hc _ hw.2.1).1, (hc _ hw.2.1).2.1, (hσ w hw).1⟩).2
        (X.mem_smooth _ _ _ fun v hv => ⟨d, hd, eventually_mem_nhdsWithin.mono fun w hw =>
          ⟨hw.1, hw.2.2, (hσ w hw).2.symm⟩⟩)
    refine ⟨_, hD, ?_⟩
    filter_upwards [H, hcd] with z ⟨h₃, h₄, h₅, h₆⟩ hz
    have hzD : (Fin.snoc z.1 z.2 : Fin (k + 1) → ℝ) ∈ D := ⟨h₃, by rwa [hi], h₄⟩
    obtain ⟨h₇, h₈⟩ := hσ _ hzD
    rw [hi] at h₇ h₈
    refine ⟨hzD, congrArg c.base (hi z), fun h => ?_, fun h => h₆ ?_⟩
    · exact (h₁ _ (hc _ hz).1 (hc _ hz).2.1).1.injOn h₇ (hc _ hz).2.2 (h₈.trans (h₅ h))
    · refine (congrArg (· ∈ X.wall) (Prod.ext (congrArg (overSimplex 0) h₄.symm) h₈)).mp
        (((h₁ _ (hc _ hz).1 (hc _ hz).2.1).2 _ h₇).2 ?_)
      exact (congrArg (fun w => (overSimplex 0 (c.base w), σ (Fin.snoc z.1 z.2)) ∈ X.wall)
        (hi z)).mp h

/-- A constructible bundle over the `0`-simplex is a Lindelöf space. -/
theorem IsConstructibleBundle.lindelofSpace [FiniteDimensional ℝ P.Vec]
    (h : X.IsConstructibleBundle) : LindelofSpace X.Carrier := by
  obtain ⟨B, -, f, g, hf, hg, hgf, -⟩ := h.exists_resolution
  let φ (z : B.TotalSpace) : X.Carrier := ⟨_, hg.mapsTo _ ⟨z, rfl⟩⟩
  have hφ : Continuous φ := by
    refine continuous_def.2 fun U hU => ?_
    refine (congrArg _root_.IsOpen ?_).mp
      (WalledBundle.isOpen_smoothSpace_iff.1 (hg.isOpen_preimage hU))
    exact Set.ext fun z => ⟨fun ⟨x, hx, e⟩ =>
      (congrArg (· ∈ U) (Carrier.ext e : x = φ z)).mp hx, fun h => ⟨φ z, h, rfl⟩⟩
  have hs : range φ = univ := eq_univ_of_forall fun x => by
    obtain ⟨z, hz⟩ := hf.mapsTo x.1 x.2
    exact ⟨z, Carrier.ext (Prod.ext (congrArg (fun y => y.1) hz :)
      ((congrArg g hz).trans (hgf x.1 x.2)))⟩
  exact isLindelof_univ_iff.1 (hs ▸ isLindelof_range hφ)

/-- **Constructible bundles over the `0`-simplex are conically smooth families.** -/
theorem IsConstructibleBundle.bend [FiniteDimensional ℝ P.Vec] (h : X.IsConstructibleBundle) :
    X.bend.IsConicallySmooth where
  separated x hx y hy hne := by
    obtain ⟨O, O', hO, hO', h⟩ := h.separated x hx y hy hne
    exact ⟨O, O', fun j k c hc => hO j k c hc.1, fun j k c hc => hO' j k c hc.1, h⟩
  exists_charts := by
    have := h.lindelofSpace
    obtain ⟨O, hO, H⟩ := exists_isCharts_of_forall fun x hx => h.exists_isChart hx
    refine ⟨O, hO, fun i => ?_⟩
    obtain ⟨m, hm, t, κ, H⟩ := H i
    exact ⟨(H.bend hm).isOpen, m, hm, (H.bend hm).isIsomorphic rfl isChart_basic⟩
  isFibreBundle := (h.isFibreBundle 0).bend

/-- **A space with coordinates whose conically smooth structure is a conically smooth family is a
constructible bundle.** -/
theorem IsConicallySmooth.isConstructibleBundle [FiniteDimensional ℝ P.Vec]
    (h : X.bend.IsConicallySmooth)
    (hX : ∀ x ∈ X.space, ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ X.IsChart False m O t κ) :
    X.IsConstructibleBundle := by
  have := h.secondCountableTopology
  have : LindelofSpace X.Carrier := by
    let φ (x : X.bend.Carrier) : X.Carrier := ⟨x.1, x.2⟩
    have hφ : Continuous φ := by
      refine continuous_def.2 fun U hU => ?_
      refine (congrArg X.bend.IsOpen (Set.ext fun x => ?_)).mp fun j k c hc => hU j k c hc.1
      exact ⟨fun ⟨y, hy, e⟩ => ⟨⟨y.1, y.2⟩, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨φ y, hy, e⟩⟩
    have hs : range φ = univ := eq_univ_of_forall fun x => ⟨⟨x.1, x.2⟩, rfl⟩
    exact isLindelof_univ_iff.1 (hs ▸ isLindelof_range hφ)
  obtain ⟨O, hO, H⟩ := exists_isCharts_of_forall hX
  refine IsLocallyResolved.isConstructibleBundle_of_bend ⟨O, hO, fun i => ?_⟩ ?_ h.isFibreBundle
  · obtain ⟨m, hm, t, κ, H⟩ := H i
    obtain ⟨B, hB, hs, h'⟩ := WalledBundle.exists_standardBundle (P := P) hm
    exact ⟨H.isOpen, B, hB, H.isIsomorphic hs h'⟩
  · intro x hx y hy hne
    obtain ⟨O, O', hO, hO', h⟩ := h.separated x hx y hy hne
    exact ⟨O, O', isOpen_bend hX hO, isOpen_bend hX hO', h⟩

end HigherFusion.SmoothSpace

end
