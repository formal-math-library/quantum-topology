import Canon.Lemmas.Duality.Oriented.MiddlePairing
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.RelativeCohomology.Discrete
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.Published2.CohomologyWithSupports.IntersectionForm

/-!
# The intersection form of an open oriented manifold

The proofs describe an orientation of a manifold by the singular chains which represent it at each
point, and define the intersection form on the classes of the rational cocycles that vanish outside
a compact set. This orientation is an official one, a locally consistent choice of generators of
the local homology groups, and the form is the official intersection form.

## Main results

* `Published2.Links.MiddlePairing.orientation`, `rel_iff`: the official orientation, and the chains
  which represent it.
* `Published2.Links.MiddlePairing.exists_orientation_eq`, `orientation_zero`: in positive dimension
  every official orientation arises, and in dimension zero the positive one does.
* `Published2.Links.MiddlePairing.middlePairing_eq`: the two forms agree.
-/

noncomputable section

namespace Published2.Links.MiddlePairing

open AlgebraicTopology Published2.CohomologyWithSupports Published3 Published3.CompactSupport Set
open TopManifold Topology

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- A chain which represents the orientation at a point has its boundary outside the point. -/
theorem boundary_mem (hO : IsOrientation O) {z : singularChain M n} {x : M} (hz : O z x) :
    singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
  obtain ⟨N, hN, c, hc, hcN⟩ := hO.exists_nhds x
  have hx := mem_of_mem_nhds hN
  refine (IsOrientedFundamentalChain.of_homologousRel hO (z := c)
    ⟨singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ hc, fun y hy => ?_⟩
    (hO.homologousRel (hcN x hx) hz)).1
  rw [eq_of_mem_singleton hy]
  exact hcN x hx

/-- In dimension zero a chain represents the orientation at a point only if its class there is that
of the point itself, with the positive sign. -/
theorem homologousRel_single_const {O : singularChain M 0 → M → Prop} (hO : IsOrientation O)
    {z : singularChain M 0} {x : M} (hz : O z x) :
    HomologousRel {x}ᶜ z (Finsupp.single (SingularSimplex.const x 0) 1) := by
  obtain ⟨e, hx, he⟩ := hO x
  obtain ⟨f, a, ha, t, -, hxf, hf, -, ht, -, -, h⟩ := (he x hx z).1 hz
  have hσ : SingularSimplex.const x 0 = affineSimplexOn f.continuousOn_symm a ha :=
    SingularSimplex.ext_toMap fun s => (SingularSimplex.toMap_const x 0 s).trans (by
      rw [Subsingleton.elim s t]
      refine Eq.trans ?_ (congrArg f.symm ht).symm
      rw [← hf hxf, f.left_inv hxf])
  rw [hσ]
  exact h.symm

/-- In dimension zero a chain which represents the orientation at a point generates the local
homology there. -/
theorem exists_homologousRel_zsmul_zero {O : singularChain M 0 → M → Prop} (hO : IsOrientation O)
    {z : singularChain M 0} {x : M} (hz : O z x) (c : singularChain M 0) :
    ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z) := by
  refine ⟨c (SingularSimplex.const x 0), HomologousRel.trans (HomologousRel.symm ?_)
    ((homologousRel_single_const hO hz).zsmul _).symm⟩
  refine HomologousRel.of_sub (HomologousRel.of_mem ((mem_singularChainsIn_iff _).2
    fun τ hτ s hs => Finsupp.mem_support_iff.1 hτ ?_))
  obtain rfl : τ = SingularSimplex.const x 0 := SingularSimplex.ext_toMap fun r => by
    rw [Subsingleton.elim r s, show SingularSimplex.toMap τ s = x from hs,
      SingularSimplex.toMap_const]
  simp

/-- At every point some chain represents the orientation. -/
theorem exists_rel (hO : IsOrientation O) (x : M) : ∃ z, O z x := by
  obtain ⟨N, hN, z, -, hz⟩ := hO.exists_nhds x
  exact ⟨z, hz x (mem_of_mem_nhds hN)⟩

/-- The chains which represent the orientation at a point have the same class there. -/
theorem relChainClass_eq (hO : IsOrientation O) {z : singularChain M n} {x : M} (hz : O z x) :
    relChainClass {x}ᶜ n z = relChainClass {x}ᶜ n (exists_rel hO x).choose :=
  relChainClass_eq_of_homologousRel (boundary_mem hO hz)
    (hO.homologousRel hz (exists_rel hO x).choose_spec)

variable [T2Space M]

/-- The class of a chain which represents the orientation at a point is a generator of the local
homology. -/
theorem span_relChainClass (hO : IsOrientation O) {z : singularChain M n} {x : M} (hz : O z x) :
    Submodule.span ℤ {relChainClass ({x}ᶜ : Set M) n z} = ⊤ := by
  refine eq_top_iff.2 fun κ _ => Submodule.mem_span_singleton.2 ?_
  obtain ⟨c, hc, rfl⟩ := FundamentalChain.exists_relChainClass_eq _ n κ
  obtain ⟨m, hm⟩ : ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z) := by
    rcases n with - | n
    · exact exists_homologousRel_zsmul_zero hO hz c
    · exact hO.exists_homologousRel_zsmul n.succ_ne_zero hz c hc
  exact ⟨m, (int_smul_eq_zsmul _ m _).trans ((relChainClass_zsmul (boundary_mem hO hz) m).symm.trans
    (relChainClass_eq_of_homologousRel hc hm).symm)⟩

/-- The official orientation: its generator at a point is the class of the chains which represent
the orientation there. -/
def orientation (hO : IsOrientation O) : ROrientation ℤ n M where
  toFun x := ⟨relChainClass {x}ᶜ n (exists_rel hO x).choose,
    span_relChainClass hO (exists_rel hO x).choose_spec⟩
  locally_consistent x := by
    obtain ⟨N, hN, z, hz, hzN⟩ := hO.exists_nhds x
    have hb : singularChainBoundary M n z ∈ singularChainsIn M (interior N)ᶜ (n - 1) :=
      singularChainsIn_mono (compl_subset_compl.2 interior_subset) _ hz
    refine ⟨interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN,
      relChainClass (interior N)ᶜ n z, fun y hy => ?_, fun y hy => ?_⟩ <;>
      rw [restrict_relChainClass _ hb]
    · exact span_relChainClass hO (hzN y (interior_subset hy))
    · exact relChainClass_eq hO (hzN y (interior_subset hy))

/-- A chain represents the orientation at a point exactly when its boundary misses the point and its
class there is the generator of the official orientation. -/
theorem rel_iff (hO : IsOrientation O) {z : singularChain M n} {x : M} :
    O z x ↔ singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) ∧
      relChainClass {x}ᶜ n z = ((orientation hO).toFun x).val := by
  refine ⟨fun h => ⟨boundary_mem hO h, relChainClass_eq hO h⟩, fun h => ?_⟩
  have hx := (exists_rel hO x).choose_spec
  exact hO.of_homologousRel hx
    (FundamentalChain.homologousRel_of_relChainClass_eq (boundary_mem hO hx) h.1 h.2.symm)

/-- In positive dimension every official orientation arises. -/
theorem exists_orientation_eq {d : ℕ} (hM : IsNManifold (d + 1) M)
    (μ : ROrientation ℤ (d + 1) M) :
    ∃ (O : singularChain M (d + 1) → M → Prop) (hO : IsOrientation O), orientation hO = μ := by
  obtain ⟨O, hO, h⟩ := exists_isOrientation_of_isLocallyConsistent (fun x => by
    obtain ⟨U, hU, hx, ⟨e⟩⟩ := hM.exists_homeomorph x
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      e.toOpenPartialHomeomorph, by simpa using hx⟩)
    (fun x => (μ.toFun x).span_eq_top) μ.isLocallyConsistent
  have hval : (orientation hO).toFun = μ.toFun := funext fun x =>
    (LocalOrientation.mk.injEq ..).mpr ((h _ x).1 (exists_rel hO x).choose_spec).2
  exact ⟨O, hO, (ROrientation.mk.injEq ..).mpr hval⟩

/-- In dimension zero the orientation of the proofs is the positive one: its generator at a point
is the class of the point. -/
theorem orientation_zero {O : singularChain M 0 → M → Prop} (hO : IsOrientation O) (x : M) :
    ((orientation hO).toFun x).val =
      relChainClass {x}ᶜ 0 (Finsupp.single (SingularSimplex.const x 0) 1) :=
  relChainClass_eq_of_homologousRel (Submodule.zero_mem _)
    (homologousRel_single_const hO (exists_rel hO x).choose_spec)

/-- The fundamental chains of a subset are the official ones. -/
theorem isFundamentalChain_iff (hO : IsOrientation O) {K : Set M} {z : singularChain M n} :
    IsFundamentalChain (orientation hO) K z ↔ IsOrientedFundamentalChain O K z :=
  and_congr_right fun hz => forall₂_congr fun x hx => by
    rw [rel_iff hO, and_iff_right]
    exact singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ hz

/-- An oriented space is a manifold. -/
theorem isNManifold (hO : IsOrientation O) : IsNManifold n M :=
  ⟨inferInstance, hO.exists_homeomorph_euclideanSpace⟩

omit [T2Space M] in
/-- The image of the cohomology with compact supports consists of the classes of the cocycles that
vanish outside a compact set. -/
theorem mem_range_iff {k : ℕ} {x : singularCohomologyB ℚ M ℚ k} :
    x ∈ LinearMap.range (CompactSupport.toCohomology (X := M) ℚ ℚ k) ↔
      x ∈ classesIn (univ : Set M) k := by
  rw [mem_range_toCohomology_iff]
  constructor
  · rintro ⟨K, hK, φ, hφ, rfl⟩
    exact mk_mem_classesIn
      ⟨⟨K, hK, subset_univ K, mem_relativeCochains_iff_isVanishingOn.1 hφ⟩, φ.2⟩
  · intro h
    obtain ⟨φ, ⟨⟨K, hK, -, hφK⟩, hφ⟩, rfl⟩ := exists_mk_eq_of_mem_classesIn h
    exact ⟨K, hK, ⟨φ, hφ⟩, mem_relativeCochains_iff_isVanishingOn.2 hφK, rfl⟩

/-- **The form of the proofs is the official intersection form** of the manifold with the official
orientation. -/
theorem middlePairing_eq {k : ℕ} {O : singularChain M (k + k) → M → Prop} (hO : IsOrientation O)
    (he : Even k) (x y : classesIn (univ : Set M) k) :
    Oriented.middlePairing hO rfl he x y = intersectionForm (isNManifold hO) (orientation hO)
      ⟨x.1, mem_range_iff.2 x.2⟩ ⟨y.1, mem_range_iff.2 y.2⟩ := by
  obtain ⟨φ, rfl⟩ := supportedClass_surjective k x
  obtain ⟨ψ, rfl⟩ := supportedClass_surjective k y
  obtain ⟨K, hK, -, hψK⟩ := ψ.2.1
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO hK
  rw [Oriented.middlePairing_apply, Oriented.cupPairing_eq hO isOpen_univ rfl
    (by rw [cocyclesOn_univ]; exact φ.2.2) ψ.2.2 hK (subset_univ K) hψK
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz]
  exact ((exists_isIntersectionNumber (isNManifold hO) (orientation hO) _ _).choose_spec
    |>.eq_linearCombination (isNManifold hO) (φ := ⟨φ.1, φ.2.2⟩) (ψ := ⟨ψ.1, ψ.2.2⟩) rfl rfl hK
      (Or.inr (mem_relativeCochains_iff_isVanishingOn.2 hψK))
      ((isFundamentalChain_iff hO).2 hz)).symm

end Published2.Links.MiddlePairing
