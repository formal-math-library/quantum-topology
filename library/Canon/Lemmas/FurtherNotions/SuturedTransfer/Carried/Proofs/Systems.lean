/-
Systems of orientations of a balanced diagram and twisted systems of its cappings.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Gluing
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Systems
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Selection
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.TwistExists
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Laws
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Carried

/-!
# Systems of a balanced diagram and twisted groups of its cappings

The domain of a class from a generator of a capping to itself is a periodic domain of the diagram,
so each character gives it a sign.  The systems of a balanced diagram that differ from a given one
by a character, on the generators with structures in a given set, have the group of a twisted system
of a capping.  So a system with cappings that link only linked generators has twisted groups, and
conversely twisted groups are, for all data, those of some system.

## Main definitions

* `FurtherNotions.SuturedTransfer.DiffersIn`: two systems differ by a character on chosen generators.

## Main results

* `FurtherNotions.SuturedTransfer.isTotalOn_cappedCharRule`: characters give signs to the loops of a
  capping.
* `FurtherNotions.SuturedTransfer.exists_isTwist_cappedCharRule`: twisted systems of a capping.
* `FurtherNotions.SuturedTransfer.exists_hasTwistedGroupsIn`: the twisted groups of a system.
* `FurtherNotions.SuturedTransfer.HasTwistedGroupsIn.exists_orientations`: a system with given groups.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Sutured SymmetricProductSpace
open FarFloer.Based FarFloer.Sutured FurtherTheory.SuturedGraded
open Manifold3 (circleSet IsPeriodicDomain)
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D : BalancedDiagram γ} {K : Set D.Surface}

section Domains

variable (C : D.Capping K)

/-- **Periodic domains of a capping are periodic domains of the diagram**, zero outside the part
inside the capping. -/
theorem isPeriodicDomain_indicator {F : C.Closed → ℤ}
    (hF : IsPeriodicDomain univ (circleSet C.lower) (circleSet C.upper) {C.base} F) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions
        (C.map.source.indicator (F ∘ C.map)) ∧
      ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper),
        F q = C.extend (C.map.source.indicator (F ∘ C.map)) q := by
  set f := C.map.source.indicator (F ∘ C.map) with hf
  set U := circleSet D.lower ∪ circleSet D.upper with hU
  set Uc := offCurves (range ∘ C.lower) (range ∘ C.upper) with hUc'
  have hUs : U ⊆ C.map.source :=
    union_subset (iUnion_subset C.lower_mem_source) (iUnion_subset C.upper_mem_source)
  have hUk : IsCompact U := (D.isCompact_iUnion_range D.isCurveFamily_lower).union
    (D.isCompact_iUnion_range D.isCurveFamily_upper)
  have hUc : Uc = (C.map '' U)ᶜ := by
    simp only [hUc', hU, circleSet, image_union, image_iUnion, offCurves, curveUnion,
      Function.comp_apply, BalancedDiagram.Capping.lower, BalancedDiagram.Capping.upper, range_comp]
  have hUc₀ : Uc = univ \ (circleSet C.lower ∪ circleSet C.upper) := compl_eq_univ_sdiff _
  have hconst : ∀ p ∈ Uc, ∀ q ∈ connectedComponentIn Uc p, F q = F p := by
    rw [hUc₀]
    exact hF.1
  have hbase : F C.base = 0 := hF.2.1 _ rfl
  have hmem : ∀ {p}, p ∈ C.map.source → p ∉ U → C.map p ∈ Uc := fun hp hpU =>
    (Sheet.mem_offCurves_iff C.carriesCurves hp).1 hpU
  have h0 : ∀ p ∉ U, ¬ connectedComponentIn Uᶜ p ⊆ C.map.source → f p = 0 := fun p hpU hR => by
    by_cases hp : p ∈ C.map.source
    · have hb := C.isCapOff.subset_connectedComponentIn hUk hUs hp hpU hR C.base_notMem
      rw [← hUc] at hb
      rw [hf, indicator_of_mem hp, Function.comp_apply, ← hconst _ (hmem hp hpU) _ hb, hbase]
    · exact indicator_of_notMem hp _
  have hc : ∀ u ∈ Uᶜ, ∀ w ∈ connectedComponentIn Uᶜ u, f w = f u := fun u hu w hw => by
    by_cases hsub : connectedComponentIn Uᶜ u ⊆ C.map.source
    · have hus := hsub (mem_connectedComponentIn hu)
      rw [hf, indicator_of_mem (hsub hw), indicator_of_mem hus]
      refine hconst _ (hmem hus hu) _ ?_
      refine (isPreconnected_connectedComponentIn.image _ (C.map.continuousOn.mono hsub))
        |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hu)) ?_
        (mem_image_of_mem _ hw)
      rintro _ ⟨q, hq, rfl⟩
      exact hmem (hsub hq) (connectedComponentIn_subset _ _ hq)
    · rw [h0 u hu hsub, h0 w (connectedComponentIn_subset _ _ hw)
        (connectedComponentIn_eq hw ▸ hsub)]
  refine ⟨⟨fun x hx y hy => hc x hx.2 y (by rwa [compl_eq_univ_sdiff]), fun q hq => ?_,
    fun p hp c hcp q hq => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨r, hr, hrq⟩ := C.exists_notMem_source_of_mem_outerRegions hq
    rw [← BalancedDiagram.circleSet_union_eq (D := D)] at hrq
    exact h0 q hq.1 fun hsub => hr (hsub (connectedComponentIn_eq hrq ▸
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hrq⟩)))
  · have hps : p ∈ C.map.source := hUs (Or.inl hp.1)
    obtain ⟨c', r, hr, hr1, hc', hval⟩ := Sheet.exists_chart C.carriesCurves.symm
      (C.map.map_source hps) (c := c) ((C.map.left_inv hps).symm ▸ hcp)
    choose z hz using Manifold3.sector_nonempty
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hF.2.2 (C.map p)
      ⟨(C.carriesCurves.fst p hps).1 hp.1, (C.carriesCurves.snd p hps).1 hp.2⟩ c' hc'
      (fun j => (c'.symm (z j) : C.Closed)) fun j => mem_image_of_mem _ (hz j))
    obtain ⟨ht, he⟩ := hval (z j) (Manifold3.sector_subset_ball j (hz j))
    have hq' : C.map.symm (c'.symm (z j)) ∈ cornerSet c j :=
      he ▸ mem_image_of_mem (fun z => ((c.symm z : _) : D.Surface))
        (Manifold3.smul_mem_sector (hz j) hr hr1)
    have hcs : cornerSet c j ⊆ Uᶜ := fun y hy => (hcp.cornerSet_subset j hy).2
    rw [hc _ (hcs hq') (q j) ((hcp.isPreconnected_cornerSet j).subset_connectedComponentIn hq' hcs
      (hq j)), hf, indicator_of_mem (C.map.map_target ht), Function.comp_apply, C.map.right_inv ht]
  · by_cases hqt : q ∈ C.map.target
    · have := C.extend_map f (C.map.map_target hqt)
      rw [C.map.right_inv hqt] at this
      rw [this, hf, indicator_of_mem (C.map.map_target hqt), Function.comp_apply,
        C.map.right_inv hqt]
    · rw [C.extend_of_notMem _ hqt, ← hbase]
      refine hconst _ C.base_notMem_circles _ ?_
      refine C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn C.base_notMem
        ?_ hqt
      rw [hUc]
      rintro z hz ⟨p, hp, rfl⟩
      exact hz (C.map.map_source (hUs hp))

/-- The extension of a sum. -/
theorem extend_add (f f' : D.Surface → ℤ) (q : C.Closed) :
    C.extend (f + f') q = C.extend f q + C.extend f' q := by
  by_cases hq : q ∈ C.map.target <;> simp [BalancedDiagram.Capping.extend, hq]

/-- The extension of the opposite function. -/
theorem extend_neg (f : D.Surface → ℤ) (q : C.Closed) : C.extend (-f) q = -C.extend f q := by
  by_cases hq : q ∈ C.map.target <;> simp [BalancedDiagram.Capping.extend, hq]

/-- **A periodic domain is known from its extension** to a capping. -/
theorem eq_of_extend_eq {f f' : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions f)
    (hf' : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions f')
    (h : ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), C.extend f q = C.extend f' q)
    {p : D.Surface} (hp : p ∉ circleSet D.lower ∪ circleSet D.upper) : f p = f' p := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set U := circleSet D.lower ∪ circleSet D.upper
  have hUs : U ⊆ C.map.source :=
    union_subset (iUnion_subset C.lower_mem_source) (iUnion_subset C.upper_mem_source)
  by_cases hR : ∃ q ∈ connectedComponentIn Uᶜ p, q ∈ C.map.source
  · obtain ⟨q, hq, hqs⟩ := hR
    have hqU := connectedComponentIn_subset _ _ hq
    have he := h _ ((Sheet.mem_offCurves_iff C.carriesCurves hqs).1 hqU)
    rw [C.extend_map f hqs, C.extend_map f' hqs] at he
    rw [compl_eq_univ_sdiff] at hq
    rw [← hf.1 p ⟨trivial, hp⟩ q hq, ← hf'.1 p ⟨trivial, hp⟩ q hq, he]
  · -- the region is a component of the surface
    push Not at hR
    have hcl : closure (connectedComponentIn Uᶜ p) ⊆ connectedComponentIn Uᶜ p :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hp)) ((closure_minimal (t := C.map.sourceᶜ) hR
          C.map.open_source.isClosed_compl).trans (compl_subset_compl.2 hUs))
    have hopen : IsOpen (connectedComponentIn Uᶜ p) :=
      ((D.isCompact_iUnion_range D.isCurveFamily_lower).union
        (D.isCompact_iUnion_range D.isCurveFamily_upper)).isClosed.isOpen_compl.connectedComponentIn
    have hclopen : IsClopen (connectedComponentIn Uᶜ p) :=
      ⟨isClosed_of_closure_subset hcl, hopen⟩
    obtain ⟨z, hz, hzb⟩ := D.lower_reaches p fun hm => hp (Or.inl hm)
    have hout : p ∈ D.outerRegions := ⟨hp, z, closure_mono (image_mono
      ((isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn (show p ∈ (circleSet D.lower)ᶜ from
          fun hm => hp (Or.inl hm)))).trans
        (hclopen.connectedComponent_subset (mem_connectedComponentIn hp)))) hz, hzb⟩
    rw [hf.2.1 p hout, hf'.2.1 p hout]

variable (h : 0 < D.size) (χ : Character M) (S : Set (cappedDiagram C h).Generator)

/-- Characters give signs to the periodic domains of a capping. -/
theorem exists_cappedCharRule {F : C.Closed → ℤ}
    (hF : IsPeriodicDomain univ (circleSet C.lower) (circleSet C.upper) {C.base} F) :
    ∃ ε, cappedCharRule C h χ F ε := by
  obtain ⟨hP, hext⟩ := isPeriodicDomain_indicator C hF
  obtain ⟨η, hη⟩ := exists_isMapDomain_of_isPeriodicDomain hP
  exact ⟨χ η, _, ⟨η, hη, rfl⟩, hext⟩

/-- **Characters give signs to the loops of a capping.** -/
theorem isTotalOn_cappedCharRule : IsTotalOn (cappedCharRule C h χ) S :=
  fun x _ φ F hF hF0 => exists_cappedCharRule C h χ
    (hF.isPeriodicDomain C.isCurveFamily_lower'.isClosed_range C.isCurveFamily_upper'.isClosed_range
      (by
        rintro _ rfl
        exact hF0 0))

/-- **The systems of a capping have twists by characters.** -/
theorem exists_isTwist_cappedCharRule (p : TamedSystems (cappedDiagram C h)) :
    ∃ p₁, IsTwist (cappedCharRule C h χ) S p p₁ := by
  have hw : range (cappedDiagram C h).w = {C.base} := by
    simp
  refine exists_isTwist rfl (fun F hF => exists_cappedCharRule C h χ (hw ▸ hF)) ?_ ?_ S p
  · rintro F F' _ _ - hFF ⟨f, ⟨η, hη, rfl⟩, hf⟩ ⟨f', ⟨η', hη', rfl⟩, hf'⟩
    exact hη'.apply_eq hη (fun z hz => eq_of_extend_eq C hη'.isPeriodicDomain hη.isPeriodicDomain
      (fun q hq => by rw [← hf' q hq, ← hf q hq, hFF q hq]) hz) χ
  · rintro F F' _ _ ⟨f, ⟨η, hη, rfl⟩, hf⟩ ⟨f', ⟨η', hη', rfl⟩, hf'⟩
    exact ⟨f + f', ⟨η * η', hη.mul hη', (map_mul χ η η').symm⟩, fun q hq => by
      rw [extend_add, Pi.add_apply, hf q hq, hf' q hq]⟩

end Domains

section Systems

variable [Nonempty D.Surface] {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {or or₁ : T.Orientations} {χ : Character M}

/-- Over a class from a generator with a structure in the set to itself the ratio of the two systems
is the value of the character at the maps dual to the class. -/
def DiffersIn (O : Set γ.Spinc) (χ : Character M) (or or₁ : T.Orientations) : Prop :=
  ∀ x ∈ generatorsIn O D,
    ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
      (P : D.Surface → ℤ) (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P → IsMapDomain D η P →
      HasSignRatio (x := x) (y := x) or or₁ φ (χ η)

variable (C : D.Capping K) {h : 0 < D.size} {A : AnalyticData (cappedDiagram C h)}
  {p : TamedSystems (cappedDiagram C h)}

/-- **A class on the capping** whose domain is that of a given class of the diagram. -/
theorem exists_class_extend (hreal : RealisesDomains D K) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    ∃ (ψ : DiskClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y))
      (f : D.Surface → ℤ) (g : C.Closed → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        HasDomain (cappedDiagram C h) (x := C.generatorEquiv x) (y := C.generatorEquiv y) ψ g ∧
        ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), g q = C.extend f q := by
  obtain ⟨u, hu, f, hpts, hφ, huf⟩ := hreal x y φ
  have hus : ∀ z, ∀ p ∈ points (u z), p ∈ C.map.source := fun z p hp =>
    C.subset_source (hpts z p hp)
  have hv : ∀ z, Stab.pushDisk C.map (C.generatorEquiv x).1 u z =
      Stab.mapPoints D.size C.map (u z) := fun z => Stab.pushDisk_apply hus z
  obtain ⟨⟨hla, -⟩, ⟨hua, -⟩⟩ := C.torus_facts
  have hu' : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1
      (Stab.pushDisk C.map (C.generatorEquiv x).1 u) :=
    ⟨fun z hz => (hv z).trans (congrArg _ (hu.1 z hz)),
      fun z hz => (hv z).trans (congrArg _ (hu.2.1 z hz)),
      fun z hz hre => hv z ▸ hla (hu.2.2.1 z hz hre),
      fun z hz hre => hv z ▸ hua (hu.2.2.2 z hz hre)⟩
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨_, hu'⟩ :
    WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1)
  exact ⟨_, f, g, hφ, hg, fun q hq => C.domain_image_eq hu hus hv hu' huf hg hq⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- Signs with given products. -/
theorem sign_mul_eq {a b c d a' b' c' d' : ℤˣ} (h₁ : a * b * d = a' * b' * d')
    (h₂ : c * d = c' * d') : b = b' * (a * a' * (c * c')) := by
  revert a b c d a' b' c' d'
  decide

/-- A class has one ratio. -/
theorem signRatio_unique (hs : 0 < D.size) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {ε ε' : ℤˣ} (h₁ : HasSignRatio (x := x) (y := y) or or₁ φ ε)
    (h₂ : HasSignRatio (x := x) (y := y) or or₁ φ ε') : ε = ε' := by
  have : NeZero D.size := ⟨hs.ne'⟩
  have : T2Space D.Surface := D.t2Space_surface
  have hl := fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  have hu := fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.transverse hl hu
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_tori D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse hl hu) hF x.2 y.2 φ 0
  obtain ⟨Ji, hJi, -⟩ := T.exists_path_eq_I
  obtain ⟨b, hb⟩ := (SurfaceFloerData.isTamedPath hJi).exists_framing hF hr
  exact (h₁ Ji r hJi hr).unique (h₂ Ji r hJi hr) hJi hr hb

/-- **A twisted system with the signs of the diagram.**  A system that differs from one with capped
signs by a character on the chosen generators agrees there with one that has the signs of a twisted
system of the capping. -/
theorem exists_isTwist_of_differsIn
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ circleSet D.lower ∪ circleSet D.upper → p ∈ D.outerRegions)
    (hreal : RealisesDomains D K)
    (hw : FarFloer.Signs.HasWeightedSigns C h or (restrictPaths p (paths_subset_tamed A))
      fun _ _ _ => 1) (hd : DiffersIn O χ or or₁) :
    ∃ (or₂ : T.Orientations) (p₂ : TamedSystems (cappedDiagram C h)),
      (∀ J : T.Path, Nonempty (T.homology J or₁ (generatorsIn O D) ≃+
        T.homology J or₂ (generatorsIn O D))) ∧
      FarFloer.Signs.HasWeightedSigns C h or₂ (restrictPaths p₂ (paths_subset_tamed A))
        (fun _ _ _ => 1) ∧
      IsTwist (cappedCharRule C h χ) (cappedIn O C h) p p₂ := by
  classical
  have : NeZero D.size := ⟨h.ne'⟩
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨p₁, hp₁⟩ := exists_isTwist_cappedCharRule C h χ (cappedIn O C h) p
  obtain ⟨Ji, hJi, hi⟩ := T.exists_path_eq_I
  obtain ⟨χD, hχD, hmul, -⟩ := FarFloer.Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun _ hJ => SurfaceFloerData.isTamedPath hJ)
    (fun _ h₀ _ h₁ => SurfaceFloerData.exists_joiningPath h₀ h₁) hJi hi or or₁
  obtain ⟨χC, hχC, hmulC, hdomC⟩ := exists_ratioCharacter p p₁
  -- the structures of the generators
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  have hS : ∀ x, x ∈ generatorsIn O D ↔ cls x ∈ O := fun x => mem_generatorsIn_iff (hcls x)
  have hclass : ∀ {x y : D.Generator}, WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y → cls x = cls y := fun {x y} φ =>
    (D.existsUnique_isGeneratorSpinc y).unique ((isGeneratorSpinc_iff_of_class φ _).1 (hcls x))
      (hcls y)
  have hclassC : ∀ {u v : (cappedDiagram C h).Generator}, DiskClass (cappedDiagram C h) u v →
      cls (C.generatorEquiv.symm u) = cls (C.generatorEquiv.symm v) := fun {u v} ψ => by
    obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective u
    obtain ⟨y, rfl⟩ := C.generatorEquiv.surjective v
    obtain ⟨s, hx, hy⟩ := exists_isGeneratorSpinc_of_capped_class C ψ
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ((D.existsUnique_isGeneratorSpinc x).unique (hcls x) hx).trans
      ((D.existsUnique_isGeneratorSpinc y).unique hy (hcls y))
  -- the signs over loops with one domain
  have hloop : ∀ z ∈ generatorsIn O D, ∀ (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (z : D.SymProduct) z) (ψ : DiskClass (cappedDiagram C h)
      (C.generatorEquiv z) (C.generatorEquiv z)) (f : D.Surface → ℤ) (g : C.Closed → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      HasDomain (cappedDiagram C h) (x := C.generatorEquiv z) (y := C.generatorEquiv z) ψ g →
      (∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), g q = C.extend f q) →
      χD (x := z) (y := z) φ = χC (x := C.generatorEquiv z) (y := C.generatorEquiv z) ψ := by
    intro z hz φ ψ f g hf hg hfg
    obtain ⟨η, hη⟩ := exists_isMapDomain_of_isPeriodicDomain (isPeriodicDomain_of_loop hf)
    refine (signRatio_unique h (hχD φ) (hd z hz φ f η hf hη)).trans (hasSignRatio_unique
      (hp₁ (C.generatorEquiv z) (mem_image_of_mem _ hz) ψ g _ hg (fun i => ?_)
        ⟨f, ⟨η, hη, rfl⟩, hfg⟩) (hχC _ _ ψ))
    fin_cases i
    exact (hfg _ C.base_notMem_circles).trans (C.extend_of_notMem f C.base_notMem)
  -- joined generators, and a class from the chosen one of each set of joined generators
  let R : Setoid D.Generator :=
    { r := fun x y => Nonempty
        (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
      iseqv := ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(FarFloer.Signs.exists_inverse x.2 y.2 φ).choose⟩,
        fun {x y z} ⟨φ⟩ ⟨φ'⟩ => ⟨juxtapose φ φ'⟩⟩ }
  have hr : ∀ x, Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      ((Quotient.mk R x).out : D.SymProduct) x) := fun x => Quotient.mk_out (s := R) x
  choose ψ f g hf hg hfg using fun (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : D.SymProduct) y) => exists_class_extend (h := h) C hreal φ
  let e : D.Generator → ℤˣ := fun x => χD (hr x).some * χC (ψ _ x (hr x).some)
  have key : ∀ x ∈ generatorsIn O D, ∀ (y : D.Generator) (φ : WhitneyClass
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
      (ψ' : DiskClass (cappedDiagram C h) (C.generatorEquiv x) (C.generatorEquiv y))
      (f' : D.Surface → ℤ) (g' : C.Closed → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f' →
      HasDomain (cappedDiagram C h) (x := C.generatorEquiv x) (y := C.generatorEquiv y) ψ' g' →
      (∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), g' q = C.extend f' q) →
      χD φ = χC ψ' * (e x * e y) := by
    intro x hx y φ ψ' f' g' hf' hg' hfg'
    have key' : ∀ (z z' : D.Generator), z = z' →
        ∀ (a : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (z : D.SymProduct) x) (b : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (z' : D.SymProduct) y),
        χD φ = χC ψ' * (χD a * χC (ψ z x a) * (χD b * χC (ψ z' y b))) := by
      rintro z _ rfl a b
      have hz : z ∈ generatorsIn O D := (hS z).2 ((hclass a).symm ▸ (hS x).1 hx)
      obtain ⟨b₁, -, hb₁⟩ := FarFloer.Signs.exists_inverse z.2 y.2 b
      obtain ⟨b₂, -, hb₂⟩ := FarFloer.Signs.exists_inverse (C.generatorEquiv z).2
        (C.generatorEquiv y).2 (ψ z y b)
      have h₁ := hloop z hz (juxtapose (juxtapose a φ) b₁) (juxtapose (juxtapose (ψ z x a) ψ') b₂)
        _ _ (isDomain_juxtapose z.2 y.2 z.2 (isDomain_juxtapose z.2 x.2 y.2 (hf z x a) hf')
          (hb₁ _ (hf z y b))) (isDomain_juxtapose (C.generatorEquiv z).2 (C.generatorEquiv y).2
          (C.generatorEquiv z).2 (isDomain_juxtapose (C.generatorEquiv z).2 (C.generatorEquiv x).2
            (C.generatorEquiv y).2 (hg z x a) hg') (hb₂ _ (hg z y b))) fun q hq => by
          simp only [Pi.add_apply, Pi.neg_apply, hfg z x a q hq, hfg' q hq, hfg z y b q hq,
            extend_add, extend_neg]
      have h₂ := hloop z hz (juxtapose b b₁) (juxtapose (ψ z y b) b₂) _ _
        (isDomain_juxtapose z.2 y.2 z.2 (hf z y b) (hb₁ _ (hf z y b)))
        (isDomain_juxtapose (C.generatorEquiv z).2 (C.generatorEquiv y).2
          (C.generatorEquiv z).2 (hg z y b) (hb₂ _ (hg z y b))) fun q hq => by
          simp only [Pi.add_apply, Pi.neg_apply, hfg z y b q hq, extend_add, extend_neg]
      rw [hmul, hmul, hmulC, hmulC] at h₁
      rw [hmul, hmulC] at h₂
      exact sign_mul_eq h₁ h₂
    exact key' _ _ (congrArg Quotient.out (Quotient.sound (s := R) ⟨φ⟩)) _ _
  -- the system of the capping
  obtain ⟨p₂, hp₂⟩ := FarFloer.Signs.exists_orientation_of_character C.isCurveFamily_lower'
    C.isCurveFamily_upper' C.transverse p (κ := fun u v ψ' =>
      if cls (C.generatorEquiv.symm u) ∈ O then
        χC ψ' * (e (C.generatorEquiv.symm u) * e (C.generatorEquiv.symm v)) else 1)
    (fun u v w φ φ' => by
      rw [← hclassC φ]
      split_ifs
      · rw [hmulC]
        have : ∀ a b c c' d : ℤˣ, c * c' * (a * d) = c * (a * b) * (c' * (b * d)) := by decide
        exact this _ _ _ _ _
      · rw [one_mul])
    (fun u v φ φ' F F' k hF hF' hk => by rw [hdomC φ φ' F F' k hF hF' hk])
  let ors : γ.Spinc → T.Orientations := fun s => if s ∈ O then or₁ else or
  refine ⟨glueSystems cls (fun x y φ => hclass φ) ors, p₂, fun J => ?_,
    fun J x y φ hφ u hu φ' hu' => ?_, fun u hu ψ' F ε hF h0 hε => ?_⟩
  · have : Finite D.Generator := finite_generator
    refine nonempty_signedHomology_addEquiv_of_counts or₁ _ (Equiv.refl _) fun x y => ?_
    rw [glueSystems_signedCount]
    show (ors (cls x.1)).signedCount J.1 x.1 y.1 _ = _
    rw [show ors (cls x.1) = or₁ from if_pos ((hS x.1).1 x.2)]
    rfl
  · show (ors (cls x)).diskSign J.1 φ _ = _
    have hκ := FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (o := restrictPaths p
      (paths_subset_tamed A)) (o' := restrictPaths p₂ (paths_subset_tamed A)) (fun J' r hJ' =>
        hp₂ φ' J' r (paths_subset_tamed A hJ')) (C.pushPath J.1)
        {v | IsTranslate (Stab.pushDisk C.map (C.generatorEquiv x).1 u) v}
    have hw' := hw J x y φ hφ u hu φ' hu'
    rw [Units.val_one, one_mul] at hw' ⊢
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hκ
    by_cases hx : cls x ∈ O
    · obtain ⟨-, hW, hc, hol⟩ := id hu
      have hus := C.forall_mem_source hV hout J hW hol (hc.symm ▸ hφ)
      obtain ⟨-, hW', hc', -⟩ := id hu'
      obtain ⟨F, hF⟩ := exists_isDomain φ
      obtain ⟨G, hG⟩ := exists_isDomain φ'
      rw [if_pos hx, ← key x ((hS x).2 hx) y φ φ' F G hF hG fun q hq =>
        C.domain_image_eq hW hus (fun t => Stab.pushDisk_apply hus t) hW' (hc.symm ▸ hF)
          (hc'.symm ▸ hG) hq, ← hw'] at hκ
      simp only [ors, if_pos hx]
      exact (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (hχD φ) J.1 _).trans hκ.symm
    · rw [if_neg hx, Units.val_one, one_mul, ← hw'] at hκ
      simp only [ors, if_neg hx]
      exact hκ.symm
  · have h₁ := hp₁ u hu ψ' F ε hF h0 hε
    obtain ⟨x, hx, rfl⟩ := hu
    have h₂ := hp₂ ψ'
    rw [Equiv.symm_apply_apply, if_pos ((hS x).1 hx), Int.units_mul_self, mul_one,
      hasSignRatio_unique (hχC _ _ ψ') h₁] at h₂
    exact h₂

/-- **The groups of the systems with given difference.**  When the twisted systems of a capping have
given groups, these are, for generic paths, the groups of the systems that differ by characters from
one with its signs. -/
theorem holdsForGenericPath_of_differsIn (hD : D.IsAdmissible) (hK : IsCompact K)
    (hV : ∀ z : D.SymProduct, (∃ a ∈ points z, a ∉ K) → z ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ circleSet D.lower ∪ circleSet D.upper → p ∈ D.outerRegions)
    (hreal : RealisesDomains D K) (hA : ∀ J : T.Path, A.IsPath (C.pushPath J.1))
    (hgen : ∀ (Q : _ → Prop) (P : T.Path → Prop), A.HoldsForGenericPath Q →
      (∀ (J : T.Path) J', EqOn J' (C.pushPath J.1) (Icc 0 1) → Q J' → P J) →
      T.HoldsForGenericPath P)
    (hw : FarFloer.Signs.HasWeightedSigns C h or (restrictPaths p (paths_subset_tamed A))
      fun _ _ _ => 1) {G : Type} [AddCommGroup G]
    (hG : ∀ p₁, IsTwist (cappedCharRule C h χ) (cappedIn O C h) p p₁ →
      HasGroup p₁ (cappedIn O C h) G) (hd : DiffersIn O χ or or₁) :
    T.HoldsForGenericPath fun J => Nonempty (T.homology J or₁ (generatorsIn O D) ≃+ G) := by
  obtain ⟨or₂, p₂, he, hw₂, ht⟩ := exists_isTwist_of_differsIn C hV hout hreal hw hd
  refine hgen _ _ ((A.holdsForGenericPath_isHatRegular two_lt_four four_ne_top).and
    (holdsForGenericPath_isPath_finite A (isAdmissible_cappedDiagram C h hD)))
    fun J J₁ he₁ ⟨hr, hJ₁, hfin⟩ => ?_
  obtain ⟨a⟩ := he J
  obtain ⟨b⟩ := nonempty_homology_addEquiv_capped C hK hV hout hw₂ (hA J) he₁ hJ₁ hfin
    (generatorsIn O D)
  obtain ⟨c⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq (restrictPaths p₂ (paths_subset_tamed A))
    p₂ J₁ (cappedIn O C h) (diskSign_restrictPaths A hJ₁)
  obtain ⟨d⟩ := hG p₂ ht A J₁ hJ₁ hr
  exact ⟨((a.trans b).trans c).trans d⟩

omit C in
/-- **Twisted groups are those of a system**, for all data of an admissible diagram. -/
theorem HasTwistedGroupsIn.exists_orientations {G : Character M → ModuleCat.{0} ℤ}
    (hG : HasTwistedGroupsIn O G D) (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ or : T.Orientations, ∀ χ or₁, DiffersIn O χ or or₁ →
      T.HoldsForGenericPath fun J => Nonempty (T.homology J or₁ (generatorsIn O D) ≃+ G χ) := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · obtain ⟨or⟩ := _root_.Sutured.SurfaceFloerData.nonempty_orientations T
    refine ⟨or, fun χ or₁ _ => SurfaceFloerData.holdsForGenericPath_of_forall fun J => ?_⟩
    obtain ⟨e⟩ := hG.1 hs χ
    exact (nonempty_homology_equiv_of_size_eq_zero hs J or₁ _).map fun f => f.trans e.symm
  obtain ⟨K₀, hK₀, hcap⟩ := hG.2 hs
  obtain ⟨Ki, hKi, hVi, houti⟩ := D.exists_compact_inner T
  obtain ⟨L, hL, hreal⟩ := exists_compact_realisesDomains T
  have hK : IsCompact (K₀ ∪ (Ki ∪ L)) := hK₀.union (hKi.union hL)
  have hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K₀ ∪ (Ki ∪ L)) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hVi x ⟨a, ha, fun hm => hna (Or.inr (Or.inl hm))⟩
  have hout := fun p (hp : p ∉ K₀ ∪ (Ki ∪ L)) => houti p fun hm => hp (Or.inr (Or.inl hm))
  have hreal' := hreal.mono (subset_union_right.trans (subset_union_right (s := K₀) (t := Ki ∪ L)))
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨A, hA, -, hgen⟩ := exists_cappedData C hK hV hs
  obtain ⟨p, hp⟩ := hcap C hK subset_union_left
  obtain ⟨or, -, hw, -⟩ := exists_hasCappedSigns C hs hK hV hout hreal' hA
    (fun P R hR hP => hgen R P hR hP) (restrictPaths p (paths_subset_tamed A))
  exact ⟨or, fun χ or₁ hd => holdsForGenericPath_of_differsIn C hD hK hV hout hreal' hA hgen hw
    (hp χ) hd⟩

omit C in
/-- **The twisted groups of a system.**  When all large compact sets have cappings that link only
linked generators and a core exists, a system has twisted groups, and these are, for generic paths,
the groups of the systems that differ from it by characters. -/
theorem exists_hasTwistedGroupsIn (hD : D.IsAdmissible) (hcore : HasTwistedCore O D)
    (hlinked : ∀ {K : Set D.Surface}, IsCompact K → ∃ C : D.Capping K, IsLinkedCapping C)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations) :
    ∃ G : Character M → ModuleCat.{0} ℤ, HasTwistedGroupsIn O G D ∧
      ∀ χ or₁, DiffersIn O χ or or₁ →
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or₁ (generatorsIn O D) ≃+ G χ) := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact ⟨fun _ => ModuleCat.of ℤ (↥(generatorsIn O D) →₀ ℤ),
      ⟨fun _ _ => ⟨AddEquiv.refl _⟩, fun h => absurd hs h.ne'⟩,
      fun χ or₁ _ => SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
        nonempty_homology_equiv_of_size_eq_zero hs J or₁ _⟩
  obtain ⟨Kc, hKc, hsame⟩ := hcore hs
  obtain ⟨Ki, hKi, hVi, houti⟩ := D.exists_compact_inner T
  obtain ⟨L, hL, hreal⟩ := exists_compact_realisesDomains T
  have hK : IsCompact (Kc ∪ (Ki ∪ L)) := hKc.union (hKi.union hL)
  have hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ Kc ∪ (Ki ∪ L)) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, hna⟩ => hVi x ⟨a, ha, fun hm => hna (Or.inr (Or.inl hm))⟩
  have hout := fun p (hp : p ∉ Kc ∪ (Ki ∪ L)) => houti p fun hm => hp (Or.inr (Or.inl hm))
  have hreal' := hreal.mono (subset_union_right.trans (subset_union_right (s := Kc) (t := Ki ∪ L)))
  obtain ⟨C, hC⟩ := hlinked hK
  obtain ⟨A, hA, -, hgen⟩ := exists_cappedData C hK hV hs
  obtain ⟨oC, hw⟩ := exists_weighted_system_of_linked C hC hs hK hV hout hreal' hA or
  obtain ⟨p, hp⟩ := exists_tamedSystem oC
  have hw' : FarFloer.Signs.HasWeightedSigns C hs or (restrictPaths p (paths_subset_tamed A))
      fun _ _ _ => 1 := fun J x y φ hφ u hu φ' hu' => (hw J x y φ hφ u hu φ' hu').trans
      (congrArg _ (FarFloer.Signs.diskSign_eq_of_sign_eq (o := oC)
        (o' := restrictPaths p (paths_subset_tamed A)) (hA J) (hA J)
        (fun r b hr hb => hp φ' _ r b (hA J) hr hb) _).symm)
  obtain ⟨G, hG⟩ := exists_twistedGroups (isAdmissible_cappedDiagram C hs hD)
    (isClassClosed_cappedIn (O := O) C hs) (fun χ => isTotalOn_cappedCharRule C hs χ _) p
  exact ⟨G, ⟨fun h0 => absurd h0 hs.ne', fun _ => ⟨Kc, hKc, fun {K'} C' _ hK' =>
      hsame C C' (subset_union_left.trans C.subset_source) (hK'.trans C'.subset_source) G ⟨p, hG⟩⟩⟩,
    fun χ or₁ hd => holdsForGenericPath_of_differsIn C hD hK hV hout hreal' hA hgen hw' (hG χ) hd⟩

end Systems

end FurtherNotions.SuturedTransfer

end
