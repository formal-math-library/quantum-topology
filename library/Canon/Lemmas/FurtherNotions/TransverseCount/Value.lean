/-
The value of the dual cocycle of a surface on a transverse surface.
-/
import Canon.Lemmas.FurtherTheory.Lasagna.CyclePieces
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.FurtherNotions.TransverseCount.Crossing
import Canon.Lemmas.FurtherNotions.TransverseCount.Discs
import Canon.Lemmas.FurtherNotions.TransverseCount.Parallel
import Canon.Lemmas.MixedLemmas.Duality.All

/-!
# The value of the dual cocycle on a transverse surface

Let `f` and `g` be transverse closed oriented surfaces in an oriented manifold of dimension four.
There is a cocycle with compact support, dual to the first surface, whose value on the second
surface is the number of the common points, counted with signs.

## Main result

* `TransverseCount.exists_isDual_eq_intersectionNumber`
-/

open FloerTheory.NegativeDefinite.TraceSquare Function Metric Module Set
open TopManifold (manifoldInterior)
open MixedLemmas.Duality
open AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace TransverseCount

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ChartedSpace Plane F]
  [IsManifold (𝓡 2) ∞ F] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace Plane G] [IsManifold (𝓡 2) ∞ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {oF : Manifold.Orientation (𝓡 2) F} {oG : Manifold.Orientation (𝓡 2) G}
  {oM : Manifold.Orientation I M} {o : TopManifold.Orientation (2 + 2) M}
  {O : singularChain ↥(manifoldInterior (2 + 2) M) (2 + 2) → ↥(manifoldInterior (2 + 2) M) → Prop}

/-- **The value of the dual cocycle on a transverse surface.** -/
theorem exists_isDual_eq_intersectionNumber (hM : TopManifold.IsTopologicalManifold (2 + 2) M)
    (ho : Published3.IsTopologicalOrientation oM o) (hO : IsOrientation O)
    (hOo : ∀ z p, O z p ↔ singularChainBoundary _ (2 + 2) z ∈
        singularChainsIn ↥(manifoldInterior (2 + 2) M) {p}ᶜ (2 + 2 - 1) ∧
      relChainClass {p}ᶜ (2 + 2) z = (o.toFun p).val)
    {a : singularChain F 2} (ha : Manifold.IsFundamentalCycle oF a) {b : singularChain G 2}
    (hb : Manifold.IsFundamentalCycle oG b)
    {f : C(F, ↥(manifoldInterior (2 + 2) M))} {g : C(G, ↥(manifoldInterior (2 + 2) M))}
    (hf : ContMDiff (𝓡 2) I ∞ fun x => (f x : M)) (hg : ContMDiff (𝓡 2) I ∞ fun y => (g y : M))
    (hfg : Manifold.Transverse (𝓡 2) (𝓡 2) I (fun x => (f x : M)) fun y => (g y : M)) :
    ∃ (W : Set ↥(manifoldInterior (2 + 2) M))
      (α : singularCochain ↥(manifoldInterior (2 + 2) M) ℤ 2),
      IsDual O W 2 2 α (singularChainPush 2 f a) ∧
        Finsupp.linearCombination ℤ α (singularChainPush 2 g b) =
          Manifold.intersectionNumber oF oG oM (fun x => (f x : M)) fun y => (g y : M) := by
  classical
  have := hM.2.1
  have hfin : {p : F × G | (f p.1 : M) = g p.2}.Finite :=
    hfg.finite_setOf_eq (hf.of_le (by simp)) (hg.of_le (by simp)) (by simp)
  -- the points of the second surface on the first one
  let B : Set G := {y | g y ∈ range f}
  have hB : B.Finite := (hfin.image Prod.snd).subset fun y ⟨x, hx⟩ =>
    ⟨(x, y), congrArg Subtype.val hx, rfl⟩
  have : Fintype ↥B := hB.fintype
  obtain ⟨U, hU, hUd⟩ := hB.t2_separation
  have hUB : ∀ y ∈ B, ∀ z ∈ U y, g z ∈ range f → z = y := fun y hy z hz hzf => by
    by_contra h
    exact disjoint_left.1 (hUd hzf hy h) (hU z).1 hz
  choose d e hd hdi hd0 hdo hdU he heg hef hsign using fun y : ↥B =>
    exists_crossingBidisc (oF := oF) (oG := oG) hM ho hOo hf hg hfg y.2 ((hU y).2.mem_nhds (hU y).1)
      (hUB y y.2)
  have hdc : ∀ y, Continuous (d y) := fun y => (hd y).contMDiff.continuous
  let D : ↥B → C(Plane, G) := fun y => ⟨d y, hdc y⟩
  -- the neighbourhood of the first surface
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let N : Set G := ⋃ y, d y '' ball 0 (13 / 16)
  let W : Set ↥(manifoldInterior (2 + 2) M) :=
    ((⋃ y, e y '' {q | 13 / 16 ≤ ‖(q : Plane × Plane).2‖}) ∪ g '' Nᶜ)ᶜ
  have hN : IsOpen N := isOpen_iUnion fun y => (hd y).isOpenMap _ isOpen_ball
  have hW : IsOpen W := by
    refine (IsClosed.union (isClosed_iUnion_of_finite fun y => ?_) ?_).isOpen_compl
    · exact ((isClosed_le continuous_const (by fun_prop)).isCompact.image (e y).continuous).isClosed
    · exact (hN.isClosed_compl.isCompact.image g.continuous).isClosed
  have heW : ∀ (y : ↥B) (q : ↥fullHandle), 13 / 16 ≤ ‖(q : Plane × Plane).2‖ → e y q ∉ W :=
    fun y q hq h => h (Or.inl (mem_iUnion.2 ⟨y, q, hq, rfl⟩))
  have hfW : ∀ x, f x ∈ W := fun x h => by
    rcases h with h | ⟨y, hy, hyx⟩
    · obtain ⟨y, q, hq, hqx⟩ := mem_iUnion.1 h
      exact hef y q hq ⟨x, hqx.symm⟩
    · exact hy (mem_iUnion.2 ⟨⟨y, x, hyx.symm⟩, 0, mem_ball_self (by norm_num), hd0 _⟩)
  obtain ⟨α, hα⟩ := (hasDuality_of_isOpen hO (by norm_num) hW).exists_isDual (p := 2) (q := 2) rfl
    (singularChainPush 2 f a) (singularChainPush_mem_singularChainsIn_of_forall _ _ hfW _) (by
      rw [singularChainBoundary_singularChainPush, ha.singularChainBoundary_eq_zero, map_zero])
  refine ⟨W, α, hα, ?_⟩
  obtain ⟨K, hK, hKW, hαK, -⟩ := id hα
  -- the value on the disc at a point of the second surface
  have hfib (y : ↥B) : Fintype {x // f x = g y} := ((hfin.image Prod.fst).subset fun x hx =>
    ⟨(x, y), congrArg Subtype.val hx, rfl⟩).fintype
  have hval : ∀ y : ↥B, Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 2 g α)
      (singularChainPush 2 ((D y).comp (discSquare boxSize)) squareChain) =
        ∑ x : {x // f x = g y}, Manifold.intersectionSign oF oG oM (fun x => (f x : M))
          (fun y => (g y : M)) x y := fun y => by
    have h0 : ∀ v : Plane, ‖v‖ ≤ 1 → (0, v) ∈ fullHandle := fun v hv =>
      ⟨mem_closedBall_self zero_le_one, mem_closedBall_zero_iff.2 hv⟩
    have hpre : ∀ x, f x ∈ middleDisc (e y) ↔ x ∈ range (Subtype.val : {x // f x = g y} → F) := by
      refine fun x => ⟨fun ⟨q, hq, hqx⟩ => ?_, fun ⟨z, hz⟩ => ⟨⟨_, h0 0 (by simp)⟩, rfl, ?_⟩⟩
      · rw [heg y q hq] at hqx
        rw [hUB y y.2 _ (hdU y q.2.2) ⟨x, hqx.symm⟩] at hqx
        exact ⟨⟨x, hqx.symm⟩, rfl⟩
      · rw [heg y _ rfl, hd0, ← hz]
        exact z.2.symm
    have h1 := (he y).apply_backMap_eq_sum hO (heW y) ha hfW hα Subtype.val_injective hpre
      (fun x => (hsign y x x.2).1) fun x => (hsign y x x.2).2
    rw [apply_backMap_eq boxSize (e y) (fun q hq h => heW y q hq (hKW h)) hαK] at h1
    have h2 : (e y).comp (midMap boxSize) = g.comp ((D y).comp (discSquare boxSize)) :=
      ContinuousMap.ext fun w => heg y (midMap boxSize w) rfl
    rw [← h1, h2, linearCombination_singularCochainMap_eq, singularChainPush_comp 2 g]
  have hφ : singularCochainMap ℤ ℤ 2 g α ∈ relativeCocycles ℤ G ℤ (g ⁻¹' K)ᶜ 2 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 hαK.1).singularCochainMap ℤ g), ?_⟩
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles.1 hαK.2, map_zero]
  have hKd : ∀ y ∈ g ⁻¹' K, ∃ i, y ∈ D i '' ball 0 (13 / 16) := fun y hy => by
    by_contra h
    exact hKW hy (Or.inr ⟨y, fun hyN => h (mem_iUnion.1 hyN), rfl⟩)
  have hdd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1) :=
    fun i j hij => (hUd i.2 j.2 (Subtype.coe_injective.ne hij)).mono (hdU i).image_subset
      (hdU j).image_subset
  have hsum := linearCombination_eq_sum_discs boxSize hb hd hdi hdo (d := D) hdd
    (hK.isClosed.preimage g.continuous).isCompact hKd hφ
  rw [linearCombination_singularCochainMap_eq] at hsum
  -- the sum over the pairs of points
  have hsign0 : ∀ p ∉ hfin.toFinset, Manifold.intersectionSign oF oG oM (fun x => (f x : M))
      (fun y => (g y : M)) p.1 p.2 = 0 := fun p hp =>
    Manifold.intersectionSign_of_ne fun h => hp (hfin.mem_toFinset.2 h)
  rw [hsum, Manifold.intersectionNumber_eq_sum _ _ _ _ _ _ hsign0,
    Finset.sum_congr rfl fun y _ => hval y, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (p.2.1, p.1.1)) (fun p _ => ?_) ?_ (fun p hp => ?_)
    fun _ _ => rfl
  · exact hfin.mem_toFinset.2 (congrArg Subtype.val p.2.2)
  · rintro ⟨⟨y, hy⟩, x, hx⟩ - ⟨⟨y', hy'⟩, x', hx'⟩ - h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · have h : f p.1 = g p.2 := Subtype.ext (hfin.mem_toFinset.1 hp)
    exact ⟨⟨⟨p.2, p.1, h⟩, p.1, h⟩, by simp, rfl⟩

end TransverseCount
