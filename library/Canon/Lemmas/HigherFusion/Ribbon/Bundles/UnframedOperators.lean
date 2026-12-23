import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Unframed

/-!
# Operators on constructible bundles of manifolds with walls

Families of constructible bundles over the simplex, without frames, pull back along smooth maps of
the parameters and along the operators of the simplex.

## Main definitions

* `HigherFusion.WalledBundle.pull`, `HigherFusion.WalledBundle.reindex`: the two kinds of operators
  on bundles.
* `HigherFusion.WalledBundle.Chain.pull`, `HigherFusion.WalledBundle.Chain.reindex`: those on chains
  of isomorphisms.
-/

open Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (face lower unzipMap unzipMap_mem unzipMap_mem_Ioc unzipMap_mem_face lower_unzipMap
  lower_mem_face)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam unzipPoint unzipPoint_id
  unzipPoint_comp unzipPoint_lower)

variable {P Q Q' R R' : ParameterSpace} {l m n q : ℕ}

namespace WalledFamily

/-- The part of a family with its points in the set `S`. -/
abbrev inter (W : WalledFamily Q) (S : Set (Q.Points W.dim)) : WalledFamily Q where
  dim := W.dim
  space := W.space ∩ S
  wall := W.wall ∩ S

/-- The family over the parameters `Q'` given by a map to the parameters `Q`. -/
abbrev pull (W : WalledFamily Q) (g : Q'.Point → Q.Point) : WalledFamily Q' where
  dim := W.dim
  space := {x | (x.1, g x.2) ∈ W.space}
  wall := {x | (x.1, g x.2) ∈ W.wall}

variable {W : WalledFamily Q} {W' : WalledFamily Q'} {ρ : Q.Point → Q'.Point} {B C D : Set Q.Point}
  {D' : Set Q'.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ}

/-- Families of manifolds pull back along smooth maps of the parameters. -/
theorem IsManifold.pull (h : W.IsManifold B) {g : Q'.Point → Q.Point} (hg : IsSmooth g) :
    (W.pull g).IsManifold (g ⁻¹' B) where
  exists_isChartAt w hw := by
    obtain ⟨m, φ, κ, hc⟩ := h.exists_isChartAt _ hw
    exact ⟨m, _, _, hc.pull hg⟩
  subset _ hw := h.subset hw

/-- The part of a family of manifolds over a set of parameters. -/
theorem IsManifold.over (h : W.IsManifold B) (D : Set Q.Point) :
    (W.inter {w | w.2 ∈ D}).IsManifold (B ∩ D) where
  exists_isChartAt w hw := by
    obtain ⟨m, φ, κ, hc⟩ := h.exists_isChartAt _ hw.1
    refine ⟨m, φ, κ, hc.mem_wallModels, hc.contDiffAt, hc.contDiffAt_symm, hc.left_inv, ?_, ?_⟩
    · filter_upwards [hc.mem_space] with z hz
      exact (and_congr_left' hz).trans and_right_comm
    · filter_upwards [hc.mem_wall] with z hz
      exact (and_congr_left' hz).trans and_right_comm
  subset := inter_subset_inter_left _ h.subset

/-- The tangent spaces of the part of a family over a set of parameters. -/
theorem tangent_over {w : Q.Points W.dim} (hw : w.2 ∈ D) :
    (W.inter {w | w.2 ∈ D}).tangent w = W.tangent w :=
  congrArg (tangentConeAt ℝ · w.1) (Set.ext fun y => by simp [stratum, hw])

namespace IsSmoothMap

/-- Smooth maps are continuous. -/
theorem continuousOn_map (hf : W.IsSmoothMap W' ρ C f) :
    ContinuousOn f {w ∈ W.space | w.2 ∈ C} := by
  have e : ∀ w : Q.Points W.dim, Q.ofVec (Q.toVec w) = w := fun w =>
    Prod.ext rfl (Q.retract_vec w.2)
  refine (hf.contDiffOn.continuousOn.comp (f := Q.toVec) (continuous_fst.prodMk
    (Q.continuous_vec.comp' continuous_snd)).continuousOn fun w hw => ?_).congr fun w _ =>
      congrArg f (e w).symm
  exact (congrArg (· ∈ {w ∈ W.space | w.2 ∈ C}) (e w)).mpr hw

/-- Smooth maps pull back along squares of smooth maps of the parameters. -/
theorem pullOn (hf : W.IsSmoothMap W' ρ C f) {g : R.Point → Q.Point} {g' : R'.Point → Q'.Point}
    {σ : R.Point → R'.Point} {E : Set R.Point} (hg : IsSmooth g)
    (h : ∀ b ∈ E, g b ∈ C ∧ g' (σ b) = ρ (g b)) (hW : W.wall ⊆ W.space) :
    (W.pull g).IsSmoothMap (W'.pull g') σ E
      ({w ∈ (W.pull g).space | w.2 ∈ E}.indicator fun w => f (w.1, g w.2)) := by
  set S : Set (R.Points W.dim) := {w ∈ (W.pull g).space | w.2 ∈ E}
  have hψ : ∀ w ∈ S, S.indicator (fun w => f (w.1, g w.2)) w = f (w.1, g w.2) :=
    fun w hw => indicator_of_mem hw _
  refine ⟨fun w hw => indicator_of_notMem (s := S) hw _, fun w hw hE => ?_, fun w hw hE => ?_, ?_⟩
  · change (_, g' (σ w.2)) ∈ W'.space
    rw [hψ w ⟨hw, hE⟩, (h _ hE).2]
    exact hf.mapsTo _ hw (h _ hE).1
  · change (_, g' (σ w.2)) ∈ W'.wall
    rw [hψ w ⟨hW hw, hE⟩, (h _ hE).2]
    exact hf.mapsTo_wall _ hw (h _ hE).1
  · have e : ∀ v : (Fin W.dim → ℝ) × R.Vec, Q.ofVec (v.1, Q.vec (g (R.retract v.2))) =
        (v.1, g (R.retract v.2)) := fun v => Prod.ext rfl (Q.retract_vec _)
    refine (hf.contDiffOn.comp (hg.contDiff_prodMk W.dim).contDiffOn fun v hv => ?_).congr
      fun v hv => (hψ _ hv).trans (congrArg f (e v).symm)
    exact (congrArg (· ∈ {w ∈ W.space | w.2 ∈ C}) (e v)).mpr ⟨hv.1, (h _ hv.2).1⟩

/-- Smooth maps pull back along smooth maps of the parameters. -/
theorem pull (hf : W.IsSmoothMap W' ρ C f) {g : R.Point → Q.Point} {g' : R'.Point → Q'.Point}
    {σ : R.Point → R'.Point} (hg : IsSmooth g) (h : ∀ b, g b ∈ C → g' (σ b) = ρ (g b))
    (hW : W.wall ⊆ W.space) :
    (W.pull g).IsSmoothMap (W'.pull g') σ (g ⁻¹' C) fun w => f (w.1, g w.2) := by
  have := hf.pullOn (σ := σ) (g' := g') hg (fun b (hb : g b ∈ C) => ⟨hb, h b hb⟩) hW
  rwa [indicator_eq_self.2 fun w hw => ?_] at this
  exact by_contra fun h => hw (hf.eq_zero _ h)

/-- Smooth maps restrict to the parts of the families over sets of parameters. -/
theorem over (hf : W.IsSmoothMap W' ρ C f) (hD : C ⊆ D) (hD' : MapsTo ρ C D') :
    (W.inter {w | w.2 ∈ D}).IsSmoothMap (W'.inter {w | w.2 ∈ D'}) ρ C f where
  eq_zero w hw := hf.eq_zero w fun h => hw ⟨⟨h.1, hD h.2⟩, h.2⟩
  mapsTo w hw hC := ⟨hf.mapsTo w hw.1 hC, hD' hC⟩
  mapsTo_wall w hw hC := ⟨hf.mapsTo_wall w hw.1 hC, hD' hC⟩
  contDiffOn := hf.contDiffOn.mono fun _ hv => ⟨hv.1.1, hv.2⟩

end IsSmoothMap

namespace IsLinkMap

/-- Link maps pull back along squares of smooth maps of the parameters. -/
theorem pullOn (hf : W.IsLinkMap W' ρ C f) {g : R.Point → Q.Point} {g' : R'.Point → Q'.Point}
    {σ : R.Point → R'.Point} {E : Set R.Point} (hg : IsSmooth g)
    (h : ∀ b ∈ E, g b ∈ C ∧ g' (σ b) = ρ (g b)) (hW : W.wall ⊆ W.space) :
    (W.pull g).IsLinkMap (W'.pull g') σ E
      ({w ∈ (W.pull g).space | w.2 ∈ E}.indicator fun w => f (w.1, g w.2)) := by
  have hψ : ∀ w, w ∈ {w ∈ (W.pull g).space | w.2 ∈ E} →
      {w ∈ (W.pull g).space | w.2 ∈ E}.indicator (fun w => f (w.1, g w.2)) w = f (w.1, g w.2) :=
    fun w hw => indicator_of_mem hw _
  refine ⟨hf.toIsSmoothMap.pullOn hg h hW, fun w hw hE => ?_, fun K hK hKc => ?_⟩
  · obtain ⟨L, hL, hLf⟩ := hf.submersion _ hw (h _ hE).1
    refine ⟨L, hL.congr (fun y hy => hψ (y, w.2) ⟨hy, hE⟩) (hψ w ⟨hw, hE⟩), ?_⟩
    rw [hψ w ⟨hw, hE⟩]
    change W'.tangent (_, g' (σ w.2)) ⊆ L '' W.tangent (w.1, g w.2)
    rwa [(h _ hE).2]
  · have := R.t2Space
    have := Q.t2Space
    have hgc : ∀ N : ℕ, Continuous fun z : R.Points N => ((z.1, g z.2) : Q.Points N) := fun N =>
      continuous_fst.prodMk (hg.continuous.comp' continuous_snd)
    have hK' : ∀ z ∈ K, (z.1, ρ (g z.2)) ∈ W'.space ∧ g z.2 ∈ C := fun z hz =>
      ⟨(h _ (hK hz).2).2 ▸ (hK hz).1, (h _ (hK hz).2).1⟩
    have hB := hf.proper ((fun z : R.Points W'.dim => ((z.1, g z.2) : Q.Points W'.dim)) '' K)
      (image_subset_iff.2 hK') (hKc.image (hgc _))
    have hB' := ((hB.image continuous_fst).prod (hKc.image continuous_snd)).inter_right
      (hB.isClosed.preimage (hgc _))
    refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)).mp
      (hB'.of_isClosed_subset ((((hf.continuousOn_map.comp (hgc _).continuousOn fun _ h => h).prodMk
        continuous_snd.continuousOn).mono fun w hw =>
          ⟨hw.2.1, hw.2.2.1⟩).preimage_isClosed_of_isClosed hB'.isClosed hKc.isClosed)
            inter_subset_left)
    · have hE : w.2 ∈ E := (hK hw.2).2
      exact ⟨hw.1.2.1, hE, (hψ w ⟨hw.1.2.1, hE⟩).symm ▸ hw.2⟩
    · have hk := hw.2.2
      rw [hψ w ⟨hw.1, hw.2.1⟩] at hk
      have hB'' : ((w.1, g w.2) : Q.Points W.dim) ∈ {w ∈ W.space | w.2 ∈ C ∧
          (f w, w.2) ∈ (fun z : R.Points W'.dim => (z.1, g z.2)) '' K} :=
        ⟨hw.1, (h _ hw.2.1).1, _, hk, rfl⟩
      exact ⟨⟨⟨⟨_, hB'', rfl⟩, _, hk, rfl⟩, hB''⟩, hk⟩

/-- Link maps pull back along smooth maps of the parameters. -/
theorem pull (hf : W.IsLinkMap W' ρ C f) {g : R.Point → Q.Point} {g' : R'.Point → Q'.Point}
    {σ : R.Point → R'.Point} (hg : IsSmooth g) (h : ∀ b, g b ∈ C → g' (σ b) = ρ (g b))
    (hW : W.wall ⊆ W.space) :
    (W.pull g).IsLinkMap (W'.pull g') σ (g ⁻¹' C) fun w => f (w.1, g w.2) := by
  have := hf.pullOn (σ := σ) (g' := g') hg (fun b (hb : g b ∈ C) => ⟨hb, h b hb⟩) hW
  rwa [indicator_eq_self.2 fun w hw => ?_] at this
  exact by_contra fun h => hw (hf.eq_zero _ h)

/-- Link maps restrict to the parts of the families over sets of parameters. -/
theorem over (hf : W.IsLinkMap W' ρ C f) (hD : C ⊆ D) (hD' : MapsTo ρ C D') :
    (W.inter {w | w.2 ∈ D}).IsLinkMap (W'.inter {w | w.2 ∈ D'}) ρ C f where
  toIsSmoothMap := hf.toIsSmoothMap.over hD hD'
  submersion w hw hC := by
    obtain ⟨L, hL, hLf⟩ := hf.submersion w hw.1 hC
    refine ⟨L, hL.mono fun y hy => hy.1, ?_⟩
    rwa [tangent_over (W := W) (hD hC), tangent_over (W := W') (w := (f w, ρ w.2)) (hD' hC)]
  proper K hK hKc := by
    refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)).mp
      (hf.proper K (fun z hz => ⟨(hK hz).1.1, (hK hz).2⟩) hKc)
    exacts [⟨⟨hw.1, hD hw.2.1⟩, hw.2⟩, ⟨hw.1.1, hw.2⟩]

end IsLinkMap

end WalledFamily

namespace WalledBundle

/-- The unzips lie over the cubes. -/
theorem mem_overCube {X : WalledBundle P n} {j : Fin (n + 1)}
    {w : (P.prod (cube j)).Points (X.unzip j).dim} (hw : w ∈ (X.unzip j).space) :
    w.2 ∈ overCube P j :=
  have ⟨_, _, _, h⟩ := (X.isManifold j).exists_isChartAt w hw
  (h.mem_space.self_of_nhds.1 hw).1

/-- The family of bundles over the parameters `P` given by one over `Q`. -/
abbrev pull (X : WalledBundle Q n) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    WalledBundle P n where
  unzip j := (X.unzip j).pull (Prod.map g id)
  link i j h w := X.link i j h (w.1, g w.2.1, w.2.2)
  isManifold j := (X.isManifold j).pull (isSmooth_pullParam hg j)
  isFibreBundle j := (X.isFibreBundle j).pull (isSmooth_pullParam hg j)
  isLinkMap i j h := (X.isLinkMap i j h).pull (isSmooth_pullParam hg j) (fun _ _ => rfl)
    (X.isManifold j).subset
  refl j _ hw := X.refl j _ hw
  trans i j k h h' _ hw := X.trans i j k h h' _ hw

variable (θ : Fin (m + 1) →o Fin (n + 1)) (X : WalledBundle P n)

/-- The pull-back of an unzip along the map of the cubes of an operator of the simplex. -/
abbrev reindexFamily (j : Fin (m + 1)) : WalledFamily (P.prod (cube j)) :=
  (X.unzip (θ j)).pull (Prod.map id (unzipMap θ j))

/-- The points of this pull-back over the face towards the stratum `i`. -/
def reindexSet (i j : Fin (m + 1)) : Set ((P.prod (cube j)).Points (X.unzip (θ j)).dim) :=
  {w ∈ (X.reindexFamily θ j).space | w.2 ∈ {b | b.2 ∈ face i j}}

/-- The restriction of a family of bundles along an operator of the simplex. -/
abbrev reindex : WalledBundle P m where
  unzip j := (X.reindexFamily θ j).inter {w | w.2 ∈ overCube P j}
  link i j h := (X.reindexSet θ i j).indicator fun w =>
    X.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w)
  isManifold j := by
    have h := ((X.isManifold (θ j)).pull (isSmooth_unzipParam θ j)).over (overCube P j)
    exact (congrArg _ (inter_eq_right.2 fun b hb => unzipMap_mem θ j hb)).mp h
  isFibreBundle j := ((X.isFibreBundle (θ j)).pull (isSmooth_unzipParam θ j)).inter
    (fun b hb => unzipMap_mem_Ioc θ j hb) fun w _ hw k => Ioc_subset_Icc_self (hw k)
  isLinkMap i j h := ((X.isLinkMap (θ i) (θ j) (θ.monotone h)).pullOn
    (R := P.prod (cube j)) (R' := P.prod (cube i)) (g' := Prod.map id (unzipMap θ i))
    (σ := Prod.map id (lower h)) (isSmooth_unzipParam θ j)
    (fun (b : (P.prod (cube j)).Point) hb => ⟨unzipMap_mem_face θ h hb,
      Prod.ext rfl (lower_unzipMap θ h b.2).symm⟩) (X.isManifold (θ j)).subset).over
      (fun _ hb => hb.1) fun _ hb => (lower_mem_face h hb).1
  refl j w hw := by
    have hw' : w ∈ X.reindexSet θ j j := ⟨hw.1, hw.2, fun h => absurd h (lt_irrefl _)⟩
    exact (indicator_of_mem hw' _).trans (X.refl (θ j) _ hw.1)
  trans i j k h h' w hw hi hj := by
    have hjk : w ∈ X.reindexSet θ j k := ⟨hw.1, hj⟩
    have hik : w ∈ X.reindexSet θ i k := ⟨hw.1, hi⟩
    have e : ∀ y : Fin (X.unzip (θ j)).dim → ℝ,
        unzipPoint (P := P) θ j (y, w.2.1, lower h' w.2.2) =
          (y, w.2.1, lower (θ.monotone h') (unzipMap θ k w.2.2)) := fun y =>
      Prod.ext rfl (Prod.ext rfl (lower_unzipMap θ h' w.2.2).symm)
    have hl := (X.isLinkMap (θ j) (θ k) (θ.monotone h')).mapsTo (unzipPoint θ k w) hw.1
      (unzipMap_mem_face θ h' hj)
    have hij : (X.link (θ j) (θ k) (θ.monotone h') (unzipPoint θ k w), w.2.1, lower h' w.2.2) ∈
        X.reindexSet θ i j := ⟨(congrArg (· ∈ (X.unzip (θ j)).space) (e _)).mpr hl,
      lower_mem_face h' hi⟩
    have H := X.trans _ _ _ (θ.monotone h) (θ.monotone h') (unzipPoint θ k w) hw.1
      (unzipMap_mem_face θ (h.trans h') hi) (unzipMap_mem_face θ h' hj)
    simp only [indicator_of_mem hjk, indicator_of_mem hik, indicator_of_mem hij, e]
    exact H

/-- The link maps of a restriction. -/
theorem reindex_of_mem {i j : Fin (m + 1)} (h : i ≤ j)
    {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim} (hw : w ∈ X.reindexSet θ i j) :
    (X.reindex θ).link i j h w = X.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w) :=
  indicator_of_mem hw fun w => X.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j w)

variable {X} in
/-- Bundles in the same spaces with the same unzips, and with the same link maps on them, are
equal. -/
theorem ext_of_mem (Y : WalledBundle P n)
    {S T : ∀ j : Fin (n + 1), Set ((P.prod (cube j)).Points (X.unzip j).dim)}
    {l : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (X.unzip j).dim →
      Fin (X.unzip i).dim → ℝ} {h₁ h₂ h₃ h₄ h₅}
    (hY : Y = ⟨fun j => ⟨(X.unzip j).dim, S j, T j⟩, l, h₁, h₂, h₃, h₄, h₅⟩)
    (hS : ∀ j w, w ∈ (X.unzip j).space ↔ w ∈ S j) (hT : ∀ j w, w ∈ (X.unzip j).wall ↔ w ∈ T j)
    (H : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ S j, w.2.2 ∈ face i j →
      X.link i j h w = l i j h w) : X = Y := by
  have H' : ∀ i j h w, X.link i j h w = l i j h w := fun i j h w => by
    by_cases hw : w ∈ S j ∧ w.2.2 ∈ face i j
    · exact H i j h w hw.1 hw.2
    · exact ((X.isLinkMap i j h).eq_zero w fun k => hw ⟨(hS j w).1 k.1, k.2⟩).trans
        ((h₃ i j h).eq_zero w hw).symm
  exact hY ▸ WalledBundle.ext (funext fun j => WalledFamily.ext rfl (heq_of_eq (Set.ext (hS j)))
    (heq_of_eq (Set.ext (hT j))))
      (heq_of_eq (funext fun i => funext fun j => funext fun h => funext fun w => H' i j h w))

/-- Restriction along the identity changes nothing. -/
theorem reindex_id : X.reindex OrderHom.id = X := by
  have e := fun (j : Fin (n + 1)) w => unzipPoint_id (P := P) j (N := (X.unzip j).dim) w
  refine ext_of_mem X (hY := rfl) (fun j w => ?_) (fun j w => ?_) fun i j h w hw hi => ?_
  · exact ⟨fun h => (congrArg (· ∈ (X.unzip j).space) (e j w)).mp h.1,
      fun h => ⟨(congrArg (· ∈ (X.unzip j).space) (e j w)).mpr h, mem_overCube (X := X) h⟩⟩
  · exact ⟨fun h => (congrArg (· ∈ (X.unzip j).wall) (e j w)).mp h.1,
      fun h => ⟨(congrArg (· ∈ (X.unzip j).wall) (e j w)).mpr h,
        mem_overCube (X := X) ((X.isManifold j).subset h)⟩⟩
  · have H := X.reindex_of_mem OrderHom.id h (w := w)
      ⟨(congrArg (· ∈ (X.unzip j).space) (e j w)).mpr hw, hi⟩
    exact H.trans (congrArg (X.link i j h) (e j w))

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp (φ : Fin (l + 1) →o Fin (m + 1)) :
    X.reindex (θ.comp φ) = (X.reindex θ).reindex φ := by
  have e := fun j w => unzipPoint_comp (P := P) θ φ j (N := (X.unzip (θ (φ j))).dim) w
  refine ext_of_mem ((X.reindex θ).reindex φ) (hY := rfl) (fun j w => ?_) (fun j w => ?_)
    fun i j h w hw hi => ?_
  · exact and_congr_left fun hw => (iff_of_eq (congrArg (· ∈ (X.unzip (θ (φ j))).space)
      (e j w))).trans (and_iff_left (unzipMap_mem φ j hw)).symm
  · exact and_congr_left fun hw => (iff_of_eq (congrArg (· ∈ (X.unzip (θ (φ j))).wall)
      (e j w))).trans (and_iff_left (unzipMap_mem φ j hw)).symm
  · have hw₃ : unzipPoint φ j w ∈ X.reindexSet θ (φ i) (φ j) :=
      ⟨hw.1.1, unzipMap_mem_face φ h hi⟩
    have H₁ := X.reindex_of_mem (θ.comp φ) h (w := w)
      ⟨(congrArg (· ∈ (X.unzip (θ (φ j))).space) (e j w)).mpr hw.1.1, hi⟩
    have H₂ := (X.reindex θ).reindex_of_mem φ h (w := w) ⟨hw.1, hi⟩
    exact (H₁.trans (congrArg (X.link (θ (φ i)) (θ (φ j)) _) (e j w))).trans
      (H₂.trans (X.reindex_of_mem θ (φ.monotone h) hw₃)).symm

namespace Chain

/-- The chain of families over the parameters `P` given by one over `Q`. -/
def pull (c : Chain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : Chain P q n where
  bundle a := (c.bundle a).pull g hg
  iso a b j w := c.iso a b j (w.1, g w.2.1, w.2.2)
  isSmoothMap a b j := (c.isSmoothMap a b j).pull (isSmooth_pullParam hg j) (fun _ _ => rfl)
    ((c.bundle a).isManifold j).subset
  refl a j _ hw := c.refl a j _ hw
  trans a b d j _ hw := c.trans a b d j _ hw
  link a b i j h _ hw := c.link a b i j h _ hw

/-- Some of the bundles of a chain. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) (c : Chain P q n) : Chain P p n where
  bundle a := c.bundle (β a)
  iso a b := c.iso (β a) (β b)
  isSmoothMap a b := c.isSmoothMap (β a) (β b)
  refl a := c.refl (β a)
  trans a b d := c.trans (β a) (β b) (β d)
  link a b := c.link (β a) (β b)

variable (c : Chain P q n)

/-- The points of a restriction of an unzip of a chain. -/
abbrev reindexSpace (a : Fin (q + 1)) (j : Fin (m + 1)) :
    Set ((P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim) :=
  (((c.bundle a).reindex θ).unzip j).space

/-- The isomorphisms of a restriction. -/
def reindexIso (a b : Fin (q + 1)) (j : Fin (m + 1)) :
    (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim →
      Fin ((c.bundle b).unzip (θ j)).dim → ℝ :=
  (c.reindexSpace θ a j).indicator fun w => c.iso a b (θ j) (unzipPoint θ j w)

/-- The isomorphisms of a restriction on the unzips. -/
theorem reindexIso_of_mem (a b : Fin (q + 1)) {j : Fin (m + 1)}
    {w : (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim} (hw : w ∈ c.reindexSpace θ a j) :
    c.reindexIso θ a b j w = c.iso a b (θ j) (unzipPoint θ j w) :=
  indicator_of_mem hw fun w => c.iso a b (θ j) (unzipPoint θ j w)

/-- Elsewhere they are zero. -/
theorem reindexIso_of_notMem (a b : Fin (q + 1)) {j : Fin (m + 1)}
    {w : (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim} (hw : w ∉ c.reindexSpace θ a j) :
    c.reindexIso θ a b j w = 0 :=
  indicator_of_notMem hw _

/-- The isomorphisms of a restriction lead to the unzips. -/
theorem reindexIso_mem (a b : Fin (q + 1)) {j : Fin (m + 1)}
    {w : (P.prod (cube j)).Points ((c.bundle a).unzip (θ j)).dim} (hw : w ∈ c.reindexSpace θ a j) :
    (c.reindexIso θ a b j w, w.2) ∈ c.reindexSpace θ b j := by
  rw [c.reindexIso_of_mem θ a b hw]
  exact ⟨(c.isSmoothMap a b (θ j)).mapsTo (unzipPoint θ j w) hw.1 (unzipMap_mem θ j hw.2), hw.2⟩

/-- The restriction of a chain along an operator of the simplex. -/
def reindex : Chain P q m where
  bundle a := (c.bundle a).reindex θ
  iso := c.reindexIso θ
  isSmoothMap a b j := ((c.isSmoothMap a b (θ j)).pullOn (R' := P.prod (cube j))
    (g' := Prod.map id (unzipMap θ j)) (σ := id) (E := overCube P j) (isSmooth_unzipParam θ j)
    (fun _ hb => ⟨unzipMap_mem θ j hb, rfl⟩) ((c.bundle a).isManifold (θ j)).subset).over
    Subset.rfl fun _ hb => hb
  refl a j w hw := (c.reindexIso_of_mem θ a a hw).trans (c.refl a (θ j) _ hw.1)
  trans a b d j w hw := by
    rw [c.reindexIso_of_mem θ b d (c.reindexIso_mem θ a b hw), c.reindexIso_of_mem θ a b hw,
      c.reindexIso_of_mem θ a d hw]
    exact c.trans a b d (θ j) _ hw.1
  link a b i j h w hw hi := by
    have hb := c.reindexIso_mem θ a b hw
    have h₁ := c.reindexIso_of_mem θ a b hw
    have h₂ := (c.bundle b).reindex_of_mem θ h (w := (c.reindexIso θ a b j w, w.2)) ⟨hb.1, hi⟩
    have h₃ := (c.bundle a).reindex_of_mem θ h (w := w) ⟨hw.1, hi⟩
    have h₄ := c.reindexIso_of_mem θ a b
      (w := (((c.bundle a).reindex θ).link i j h w, w.2.1, lower h w.2.2))
      ((((c.bundle a).reindex θ).isLinkMap i j h).mapsTo w hw hi)
    rw [h₂, h₄, h₁, h₃, unzipPoint_lower]
    exact c.link a b (θ i) (θ j) (θ.monotone h) _ hw.1 (unzipMap_mem_face θ h hi)

/-- Restriction along the identity changes nothing. -/
theorem reindex_id : c.reindex OrderHom.id = c := by
  refine Chain.ext (funext fun a => (c.bundle a).reindex_id)
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => ?_))
  have e := unzipPoint_id j w
  by_cases hw : w ∈ c.reindexSpace OrderHom.id a j
  · exact (c.reindexIso_of_mem OrderHom.id a b hw).trans (congrArg (c.iso a b j) e)
  · have h := (c.isSmoothMap a b j).eq_zero w fun h =>
      hw ⟨(congrArg (· ∈ ((c.bundle a).unzip j).space) e).mpr h.1, h.2⟩
    exact (c.reindexIso_of_notMem OrderHom.id a b hw).trans h.symm

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp (φ : Fin (l + 1) →o Fin (m + 1)) :
    c.reindex (θ.comp φ) = (c.reindex θ).reindex φ := by
  refine Chain.ext (funext fun a => (c.bundle a).reindex_comp θ φ)
    (heq_of_eq (funext fun a => funext fun b => funext fun j => funext fun w => ?_))
  have e := unzipPoint_comp θ φ j w
  by_cases hw : w ∈ (c.reindex θ).reindexSpace φ a j
  · have h₁ := c.reindexIso_of_mem (θ.comp φ) a b (w := w)
      ⟨(congrArg (· ∈ ((c.bundle a).unzip (θ (φ j))).space) e).mpr hw.1.1, hw.2⟩
    exact (h₁.trans (congrArg (c.iso a b (θ (φ j))) e)).trans
      (((c.reindex θ).reindexIso_of_mem φ a b hw).trans (c.reindexIso_of_mem θ a b hw.1)).symm
  · have hw' : w ∉ c.reindexSpace (θ.comp φ) a j := fun h => hw
      ⟨⟨(congrArg (· ∈ ((c.bundle a).unzip (θ (φ j))).space) e).mp h.1, unzipMap_mem φ j h.2⟩, h.2⟩
    exact (c.reindexIso_of_notMem (θ.comp φ) a b hw').trans
      ((c.reindex θ).reindexIso_of_notMem φ a b hw).symm

end Chain

end WalledBundle

end HigherFusion

end
