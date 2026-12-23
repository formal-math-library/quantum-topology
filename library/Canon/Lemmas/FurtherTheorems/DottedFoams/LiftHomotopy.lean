/-
Lifts of a bundle over a set that is deformed into a part of it.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected
import Canon.Lemmas.FurtherTheorems.DottedFoams.OpenPart

/-!
# Lifts and deformations

A locally constant cocycle is a covering space, and a trivialisation of it is a section.  If a
homotopy of the space starts at the identity and ends in a set over which there is a section, the
section is carried back along the homotopy.  So two lifts of a bundle to `SU(2)` over a set off the
singular set are isomorphic if they are isomorphic over a part into which the set is deformed.

## Main results

* `FurtherTheorems.DottedFoams.exists_potential_of_homotopy`: the same for cocycles.
* `FurtherTheorems.DottedFoams.isCompatible_of_homotopy`: the deformation determines the lifts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis GaugeAnalysis.Marking

noncomputable section

namespace FurtherTheorems.DottedFoams

section Cocycle

variable {X : Type*} [TopologicalSpace X] {G : Type*} [AddCommGroup G] {ι : Type*}
  {V : ι → Set X} {g : ι → ι → X → G}

/-- **Potentials are carried back along a homotopy.**  If a homotopy from the identity ends in a set
over which a locally constant cocycle has a potential, it has a potential on the whole space. -/
theorem exists_potential_of_homotopy (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i)
    (hloc : ∀ i j, IsLocallyConstant ((V i ∩ V j).domRestrict (g i j)))
    (hcomp : ∀ i j k, ∀ x ∈ V i ∩ V j ∩ V k, g j k x + g i j x = g i k x)
    (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x) {T : Set X} (h1 : ∀ x, H (1, x) ∈ T)
    {c : ι → X → G} (hc : ∀ i, IsLocallyConstant ((T ∩ V i).domRestrict (c i)))
    (hcc : ∀ i j, ∀ x ∈ T ∩ V i ∩ V j, c j x = c i x + g i j x) :
    ∃ d : ι → X → G, (∀ i, IsLocallyConstant ((V i).domRestrict (d i))) ∧
      ∀ i j, ∀ x ∈ V i ∩ V j, d j x = d i x + g i j x := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose ρ hρ using hcov
  set Z := cocycleCore hV ρ hρ hloc hcomp with hZ
  have cov : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap fun x => ⟨Z.localTrivAt x, Z.mem_localTrivAt_baseSet x⟩
  have hH : Continuous fun x => H (1, x) := H.continuous.comp (by fun_prop)
  let f : C(X, Z.TotalSpace) :=
    { toFun := fun x => ⟨H (1, x), c (ρ (H (1, x))) (H (1, x))⟩
      continuous_toFun := continuous_iff_continuousAt.2 fun x => by
        let i := ρ (H (1, x))
        refine (Z.localTriv i).continuousAt_of_comp_left hH.continuousAt (hρ _) ?_
        have hW : IsOpen {y | H (1, y) ∈ V i} := (hV i).preimage hH
        have hcW : ContinuousOn (fun y => c i (H (1, y))) {y | H (1, y) ∈ V i} :=
          (continuousOn_iff_continuous_domRestrict.2 (hc i).continuous).comp hH.continuousOn
            fun y hy => ⟨h1 y, hy⟩
        refine (hH.continuousAt.prodMk (hcW.continuousAt (hW.mem_nhds (hρ _)))).congr ?_
        filter_upwards [hW.mem_nhds (hρ _)] with y hy
        exact Prod.ext rfl (hcc _ i _ ⟨⟨h1 y, hρ _⟩, hy⟩) }
  let H' : C(unitInterval × X, X) := H.comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩
  have hf : ∀ x, H' (0, x) = Z.proj (f x) := fun x => by simp [H', f]
  let s : C(unitInterval × X, Z.TotalSpace) := cov.liftHomotopy H' f hf
  have hs : ∀ x, (s (1, x)).1 = x := fun x =>
    (congrFun (cov.liftHomotopy_lifts H' f hf) (1, x)).trans (by simp [H', h0])
  refine ⟨fun i x => ((Z.localTriv i) (s (1, x))).2, fun i => ?_, fun i j x hx => ?_⟩
  · refine (IsLocallyConstant.iff_continuous _).2 (continuousOn_iff_continuous_domRestrict.1 ?_)
    refine continuous_snd.comp_continuousOn ((Z.localTriv i).continuousOn.comp
      (s.continuous.comp (by fun_prop)).continuousOn fun x hx => ?_)
    rw [Z.mem_localTriv_source]
    exact (hs x).symm ▸ hx
  · show (show G from (s (1, x)).2) + g (ρ (s (1, x)).1) j (s (1, x)).1 =
      (show G from (s (1, x)).2) + g (ρ (s (1, x)).1) i (s (1, x)).1 + g i j x
    rw [hs, add_assoc, add_comm _ (g i j x), hcomp _ i j x ⟨⟨hρ x, hx.1⟩, hx.2⟩]

end Cocycle

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Comparisons are carried back along a homotopy.**  On a manifold two lifts of one bundle have a
comparison if they have one over a part into which the manifold is deformed. -/
theorem exists_isComparison_of_homotopy {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A}
    {R R' : Set M} (L : SpinLift P R) (L' : SpinLift P R') (hR : ∀ m, m ∈ R) (hR' : ∀ m, m ∈ R')
    (F : C(unitInterval × M, M)) (h0 : ∀ m, F (0, m) = m) {T : Set M} (h1 : ∀ m, F (1, m) ∈ T)
    {v : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (hv : IsComparison L L' T v) : ∃ u, IsComparison L L' univ u := by
  classical
  choose N u hNo hxN hu using fun a : M => exists_isComparison_nhds L L' (hR a) (hR' a)
  -- the signs of the local comparisons, with each other and with the given one
  choose ε hεc hε' hε using fun a b : M =>
    ((hu a).mono (inter_subset_left : N a ∩ N b ⊆ _)).exists_relSign
      ((hu b).mono inter_subset_right) (fun z _ => hR z) (fun z _ => hR' z)
  choose δ hδc hδ' hδ using fun a : M =>
    ((hu a).mono (inter_subset_right : T ∩ N a ⊆ _)).exists_relSign
      (hv.mono inter_subset_left) (fun z _ => hR z) (fun z _ => hR' z)
  have hloc : ∀ (W : Set M) (e : M → ℝ), ContinuousOn e W → (∀ z ∈ W, e z = 1 ∨ e z = -1) →
      IsLocallyConstant (W.domRestrict fun z => signParity (e z)) := fun W e he he' => by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    have ht := tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto z,
      Eventually.of_forall fun y : W => y.2⟩
    filter_upwards [ht.eventually (eventually_eq_of_continuousOn_sign he he' z.2)] with y hy
    simp only [Set.domRestrict_apply, hy]
  have hpiece : ∀ a, ∀ z ∈ N a, ∃ p ∈ L.pieces, ∃ q ∈ L'.pieces, ∃ x ∈ p.2, ∃ y ∈ q.2,
      A.chart p.1 x = z ∧ A.chart p.1 x = A.chart q.1 y ∧ u a p q x y ≠ 0 := fun a z hz => by
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece z (hR z)
    obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece (A.chart p.1 x) (hR' _)
    exact ⟨p, hp, q, hq, x, hx, y, hy, rfl, e.symm, fun h => by
      simpa [h] using ((hu a).liftsRotation p hp q hq x hx y hy e.symm hz).1⟩
  obtain ⟨d, hd, hdd⟩ := exists_potential_of_homotopy (g := fun a b z => signParity (ε a b z)) hNo
    (fun z => ⟨z, hxN z⟩) (fun a b => hloc _ _ (hεc a b) (hε' a b))
    (fun a b c z hz => by
      obtain ⟨p, hp, q, hq, x, hx, y, hy, rfl, e, h⟩ := hpiece a z hz.1.1
      have kab := hε a b p hp q hq x hx y hy e hz.1
      have kac := hε a c p hp q hq x hx y hy e ⟨hz.1.1, hz.2⟩
      have kbc := hε b c p hp q hq x hx y hy e ⟨hz.1.2, hz.2⟩
      rw [kab, smul_smul, kac] at kbc
      rw [smul_left_injective ℝ h kbc, signParity_mul (hε' b c _ ⟨hz.1.2, hz.2⟩) (hε' a b _ hz.1)])
    F h0 h1 (c := fun a z => signParity (δ a z)) (fun a => hloc _ _ (hδc a) (hδ' a))
    fun a b z hz => by
      obtain ⟨p, hp, q, hq, x, hx, y, hy, rfl, e, h⟩ := hpiece a z hz.1.2
      have kab := hε a b p hp q hq x hx y hy e ⟨hz.1.2, hz.2⟩
      have ka := hδ a p hp q hq x hx y hy e hz.1
      have kb := hδ b p hp q hq x hx y hy e ⟨hz.1.1, hz.2⟩
      rw [kab, smul_smul, ka] at kb
      rw [smul_left_injective ℝ h kb, signParity_mul (hδ' b _ ⟨hz.1.1, hz.2⟩)
        (hε' a b _ ⟨hz.1.2, hz.2⟩), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hc' : ∀ a m, paritySign (d a m) = 1 ∨ paritySign (d a m) = -1 := fun a m => by
    simp only [paritySign]
    split_ifs <;> simp
  have hc : ∀ a, ContinuousOn (fun m => paritySign (d a m)) (N a) := fun a =>
    continuousOn_iff_continuous_domRestrict.2 ((hd a).comp paritySign).continuous
  refine exists_isComparison_glue (O := N) hNo (fun z _ => mem_iUnion.2 ⟨z, hxN z⟩)
    (v := fun a p q x y => paritySign (d a (A.chart p.1 x)) • u a p q x y)
    (fun a => ((hu a).smul (hc a) fun m _ => hc' a m).mono inter_subset_right)
    fun a b p hp q hq x hx y hy e hz => ?_
  have hm : A.chart p.1 x ∈ N a ∩ N b := ⟨hz.1.2, hz.2⟩
  have k := hε' a b _ hm
  rw [hε a b p hp q hq x hx y hy e hm, smul_smul, hdd a b _ hm, paritySign_add,
    paritySign_signParity k, mul_assoc]
  rcases k with k | k <;> rw [k] <;> simp

/-- **A deformation determines the lifts.**  Two lifts of a bundle over an open set off the singular
set are isomorphic if they are isomorphic over a part into which the open set is deformed. -/
theorem isCompatible_of_homotopy {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
    {O : Opens M} (hO : Disjoint (O : Set M) S) {L L' : SpinLift P (O : Set M)}
    (F : C(unitInterval × O, O)) (h0 : ∀ m, F (0, m) = m) {T : Set M}
    (h1 : ∀ m, (F (1, m) : M) ∈ T) (hT : L.IsCompatible L' (T ∩ O) fun _ _ => 1) :
    L.IsCompatible L' O fun _ _ => 1 := by
  obtain ⟨v, hv⟩ := isCompatible_one_iff.1 ((isCompatible_openLift_iff (hO := hO)).2 hT)
  obtain ⟨u, hu⟩ := exists_isComparison_of_homotopy (openLift hO L) (openLift hO L')
    (fun m => m.2) (fun m => m.2) F h0 h1 hv
  have := (isCompatible_openLift_iff (hO := hO) (L := L) (L' := L') (T := univ)
    (τ := fun _ _ => 1)).1 (isCompatible_one_iff.2 ⟨u, hu⟩)
  rwa [univ_inter] at this

end FurtherTheorems.DottedFoams
