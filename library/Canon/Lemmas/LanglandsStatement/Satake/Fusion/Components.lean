import Canon.Lemmas.LanglandsSatake.Torus.FusionSheaf
import Canon.Lemmas.LanglandsSatake.Torus.StratumClosure

/-!
# The sections of the fusion product over an open set

The closure of a stratum of the Beilinson–Drinfeld Grassmannian of a torus over `X²` is irreducible.
So a section of the fusion product of `A` and `B` over an open set `V` is given by one vector in the
sum of all `A_a ⊗ B_b`, of which just the components count whose closure meets `V`.

## Main definition

* `LanglandsStatement.fusionSectionOf`: the section of the fusion product given by a vector.

## Main results

* `LanglandsSatake.isPreirreducible_closure_pairStratum`: the closures of the strata are
  irreducible.
* `LanglandsStatement.fusionSectionOf_surjective`: every section is given by a vector.
* `LanglandsStatement.fusionSectionOf_eq_zero_iff`: the vectors that give the zero section.
* `LanglandsStatement.nonempty_iso_fusionProduct`: this determines the fusion product.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Topology DirectSum MonoidalCategory
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement LanglandsSatake.Torus

/-- Two functors to modules onto whose values one module maps, compatibly and with the same kernels,
are isomorphic. -/
theorem ModuleCat.nonempty_iso_of_ker_eq {R : Type*} [Ring R] {C : Type*} [Category C]
    {F G : C ⥤ ModuleCat.{w} R} {W : Type*} [AddCommGroup W] [Module R W]
    (a : ∀ c, W →ₗ[R] F.obj c) (b : ∀ c, W →ₗ[R] G.obj c)
    (ha : ∀ {c d} (f : c ⟶ d) (x : W), (F.map f).hom (a c x) = a d x)
    (hb : ∀ {c d} (f : c ⟶ d) (x : W), (G.map f).hom (b c x) = b d x)
    (ha' : ∀ c, Function.Surjective (a c)) (hb' : ∀ c, Function.Surjective (b c))
    (h : ∀ c, LinearMap.ker (a c) = LinearMap.ker (b c)) : Nonempty (F ≅ G) := by
  let E (c : C) : F.obj c ≃ₗ[R] G.obj c := ((a c).quotKerEquivOfSurjective (ha' c)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (h c) ≪≫ₗ (b c).quotKerEquivOfSurjective (hb' c)
  have hE (c x) : E c (a c x) = b c x := by
    simp only [E, LinearEquiv.trans_apply]
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨NatIso.ofComponents (fun c => (E c).toModuleIso) fun {c d} f => ?_⟩
  ext s
  obtain ⟨x, rfl⟩ := ha' c s
  exact (congrArg (E d) (ha f x)).trans
    ((hE d x).trans ((hb f x).symm.trans (congrArg (G.map f).hom (hE c x).symm)))

attribute [local instance] zariskiTopologyPoints

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The rational points of an irreducible scheme form an irreducible space. -/
theorem isPreirreducible_rationalPoints {Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Y.hom] [IrreducibleSpace Y.left] :
    IsPreirreducible
      (Set.univ : Set ((schemePointsUlift.{u, w} Y).obj (CommAlgCat.of k k))) := by
  refine isPreirreducible_iff_isClosed_union_isClosed.2 fun s t hs ht hst => ?_
  obtain ⟨Z, hZ, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 hs
  obtain ⟨W, hW, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 ht
  obtain ⟨Z', i, hi, hmem⟩ := exists_isClosedImmersion_range_points_eq Z hZ
  by_cases h : Set.range i.left = Set.univ
  · refine Or.inl fun y _ => ?_
    obtain ⟨x, hx⟩ := exists_rationalPoint_of_mem_range.{u, w} i (y := y) (h.ge (Set.mem_univ _))
    exact (hmem _ _).2 ⟨x, congrArg ULift.down hx⟩
  · have ho : IsOpen (Set.range i.left)ᶜ := i.left.isClosedEmbedding.isClosed_range.isOpen_compl
    refine Or.inr fun y _ => mem_of_forall_mem_open hW ho (Set.nonempty_compl.2 h)
      (fun z hz => (hst (Set.mem_univ (ULift.up z))).resolve_left fun hzZ => hz ?_) y.down
    obtain ⟨x, hx⟩ := (hmem _ _).1 hzZ
    exact ⟨rationalImage x, congrArg
      (fun g : algSpecObj (CommAlgCat.of k k) ⟶ Y => g.left (IsLocalRing.closedPoint k)) hx⟩

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left]

/-- A point of the stratum of `a` and `b` is a value of each section through `a` and `b`. -/
theorem sectionPoint_eq_of_mem_pairStratum {a b : TorusGrassmannianPoints k M}
    {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    (hs : IsFusionSection a b s) {y : PairPoint M X} (hy : y ∈ pairStratum a b) :
    sectionPoint s (Point.x y) = y := by
  obtain ⟨hne, r, hr, ha, hb⟩ := mem_pairStratum_iff.1 hy
  obtain ⟨r₀, hr₀, ha₀, hb₀⟩ := hs (algebraPoint k ≫ Point.x y) hne
  obtain ⟨r', hr', hloop⟩ := exists_fibreClass_sectionPoint s (Point.x y) hr₀
  refine ext_of_hasLoopClassAt (g := fun i => cond i b a) (x_sectionPoint s _) hr' hr
    (Bool.rec ?_ ?_) (Bool.rec ha hb)
  · rw [coordinate_sectionPoint]
    exact hloop _ _ ha₀
  · rw [coordinate_sectionPoint]
    exact hloop _ _ hb₀

/-- **The closures of the strata** of the Grassmannian over `X²` are irreducible. -/
theorem isPreirreducible_closure_pairStratum (a b : TorusGrassmannianPoints k M) :
    IsPreirreducible (closure (pairStratum a b : Set (PairPoint M X))) := by
  let P := power X (ULift.{u} Bool)
  have := isIntegral_power (X := X) (I := ULift.{u} Bool)
  have := (smooth_and_connectedSpace_power (X := X) (I := ULift.{u} Bool)).1
  obtain ⟨s, hs⟩ := exists_isFusionSection X a b
  have hcont : Continuous fun z : (schemePointsUlift.{u, u + 1} P).obj (CommAlgCat.of k k) =>
      (sectionPoint s z.down : PairPoint M X) :=
    continuous_zariskiTopologyPoints (F := schemePointsUlift.{u, u + 1} P)
      (fun R z => sectionPoint s z.down) fun φ z => (Point.map_map _ _ _).symm
  have h := (isPreirreducible_rationalPoints (Y := P)).image _ hcont.continuousOn
  have hcl : closure (pairStratum a b : Set (PairPoint M X)) = closure ((fun z :
      (schemePointsUlift.{u, u + 1} P).obj (CommAlgCat.of k k) =>
        (sectionPoint s z.down : PairPoint M X)) '' Set.univ) := by
    refine subset_antisymm (closure_mono fun y hy => ⟨ULift.up (Point.x y), trivial,
      sectionPoint_eq_of_mem_pairStratum hs hy⟩) (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨z, -, rfl⟩
    exact sectionPoint_mem_closure hs _
  rw [hcl]
  exact h.closure

end LanglandsSatake

namespace LanglandsStatement

open scoped Classical

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [ConnectedSpace X.left]

/-- The section of the fusion product over `V` that is given by a vector: its value at a point `y`
consists of the components at the pairs `(a, b)` for which `y` lies in the closure of the
stratum. -/
def fusionSectionOf (A B : TorusSatakeCat k M) (V : Opens (PairPoint M X)) :
    pairCohomology A B →ₗ[k] fusionSections X A B V where
  toFun v := ⟨_, filter_mem_fusionSections v V⟩
  map_add' _ _ := Subtype.ext (funext fun _ => DFinsupp.filter_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => DFinsupp.filter_smul _ _ _)

variable {A B : TorusSatakeCat k M} {V : Opens (PairPoint M X)}

/-- **The vectors that give the zero section** over `V` have no component at the pairs whose
closure meets `V`. -/
theorem fusionSectionOf_eq_zero_iff {v : pairCohomology A B} :
    fusionSectionOf A B V v = 0 ↔
      ∀ p, ((V : Set (PairPoint M X)) ∩ closure (pairStratum p.1 p.2)).Nonempty → v p = 0 := by
  rw [Subtype.ext_iff, funext_iff]
  refine ⟨fun h p ⟨y, hyV, hy⟩ => ?_, fun h y => DFinsupp.ext fun p => ?_⟩
  · exact (DFinsupp.filter_apply_pos v hy).symm.trans (DFunLike.congr_fun (h ⟨y, hyV⟩) p)
  · refine (DFinsupp.filter_apply _ p v).trans ?_
    split_ifs with hy
    · exact h p ⟨y, y.2, hy⟩
    · rfl

/-- A section of the fusion product has at a point no component at the pairs whose closure does not
contain it. -/
theorem IsFusionProductSection.apply_eq_zero {f : PairPoint M X → pairCohomology A B}
    {S : Set (PairPoint M X)} (h : IsFusionProductSection A B f S) {y : PairPoint M X} (hy : y ∈ S)
    {p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M}
    (hp : y ∉ closure (pairStratum p.1 p.2)) : f y p = 0 := by
  obtain ⟨v, hv⟩ := h y hy
  rw [hv.self_of_nhds]
  exact DFinsupp.filter_apply_neg v hp

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **A section of the fusion product is constant on the closure of each stratum.** -/
theorem IsFusionProductSection.apply_eq_apply {f : PairPoint M X → pairCohomology A B}
    {S : Set (PairPoint M X)} (h : IsFusionProductSection A B f S) {y y' : PairPoint M X}
    (hy : y ∈ S) (hy' : y' ∈ S) {p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M}
    (hp : y ∈ closure (pairStratum p.1 p.2)) (hp' : y' ∈ closure (pairStratum p.1 p.2)) :
    f y p = f y' p := by
  obtain ⟨v, hv⟩ := h y hy
  obtain ⟨v', hv'⟩ := h y' hy'
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 hv
  obtain ⟨U', hU', hUo', hyU'⟩ := eventually_nhds_iff.1 hv'
  obtain ⟨z, hz, hzU, hzU'⟩ := LanglandsSatake.isPreirreducible_closure_pairStratum (X := X)
    p.1 p.2 U U' hUo hUo' ⟨y, hp, hyU⟩ ⟨y', hp', hyU'⟩
  have hval {w : pairCohomology A B} {x : PairPoint M X}
      (hx : f x = w.filter fun p => x ∈ closure (pairStratum p.1 p.2))
      (hxp : x ∈ closure (pairStratum p.1 p.2)) : f x p = w p := by
    rw [hx]
    exact DFinsupp.filter_apply_pos w hxp
  rw [hval (hU y hyU) hp, hval (hU' y' hyU') hp', ← hval (hU z hzU) hz, ← hval (hU' z hzU') hz]

/-- **Every section of the fusion product is given by a vector.** -/
theorem fusionSectionOf_surjective : Function.Surjective (fusionSectionOf A B V) := by
  intro s
  have key {U W : ModuleCat.{u} k} (h : Subsingleton U) :
      Subsingleton (U ⊗ W : ModuleCat.{u} k) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
  have hfin : {p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M | Nontrivial
      ((stalks k M).obj A p.1 ⊗ (stalks k M).obj B p.2 : ModuleCat.{u} k)}.Finite := by
    refine Set.Finite.subset (((familyEquivalence k M).inverse.obj A).property.2.1.prod
      ((familyEquivalence k M).inverse.obj B).property.2.1) fun p hp => ?_
    refine ⟨not_subsingleton_iff_nontrivial.1 fun h => not_subsingleton_iff_nontrivial.2 hp ?_,
      not_subsingleton_iff_nontrivial.1 fun h => not_subsingleton_iff_nontrivial.2 hp ?_⟩
    · exact key h
    · have e := (β_ ((stalks k M).obj A p.1) ((stalks k M).obj B p.2)).toLinearEquiv
      exact e.subsingleton_congr.2 (key h)
  let c (p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M) :
      ((stalks k M).obj A p.1 ⊗ (stalks k M).obj B p.2 : ModuleCat.{u} k) :=
    if h : ((V : Set (PairPoint M X)) ∩ closure (pairStratum p.1 p.2)).Nonempty then
      s.1 ⟨h.some, h.some_mem.1⟩ p else 0
  let v : pairCohomology A B := DFinsupp.mk hfin.toFinset fun p => c p
  have hv (p) : v p = c p := by
    refine (DFinsupp.mk_apply ..).trans ?_
    split_ifs with hp
    · rfl
    · have : Subsingleton ((stalks k M).obj A p.1 ⊗ (stalks k M).obj B p.2 : ModuleCat.{u} k) :=
        not_nontrivial_iff_subsingleton.1 fun h => hp (hfin.mem_toFinset.2 h)
      exact Subsingleton.elim _ _
  have hs : IsFusionProductSection A B (Function.extend Subtype.val s.1 0) V := s.2
  have hext (y : V) : Function.extend Subtype.val s.1 0 y.1 = s.1 y :=
    Subtype.val_injective.extend_apply s.1 0 y
  refine ⟨v, Subtype.ext (funext fun y => DFinsupp.ext fun p => ?_)⟩
  refine (DFinsupp.filter_apply _ p v).trans ?_
  split_ifs with hy
  · have h : ((V : Set (PairPoint M X)) ∩ closure (pairStratum p.1 p.2)).Nonempty := ⟨y, y.2, hy⟩
    rw [hv, show c p = s.1 ⟨h.some, h.some_mem.1⟩ p from dif_pos h, ← hext, ← hext]
    exact hs.apply_eq_apply h.some_mem.1 y.2 h.some_mem.2 hy
  · rw [← hext]
    exact (hs.apply_eq_zero y.2 hy).symm

/-- **The fusion product is determined by its global sections**: a presheaf of vector spaces on the
points of `Gr_{T,X²}` is isomorphic to it if all its sections over open sets are restrictions of
global ones given by vectors, and the one of a vector vanishes over `V` just when the vector has no
component at the pairs whose closure meets `V`. -/
theorem nonempty_iso_fusionProduct
    {P : TopCat.Presheaf (ModuleCat.{u + 1} k) (TopCat.of (PairPoint M X))}
    (e : pairCohomology A B →ₗ[k] P.obj (op ⊤))
    (hsurj : ∀ (V : Opens (PairPoint M X)) (s : P.obj (op V)),
      ∃ v, (P.map (homOfLE (le_top : V ≤ ⊤)).op).hom (e v) = s)
    (hzero : ∀ (V : Opens (PairPoint M X)) (v : pairCohomology A B),
      (P.map (homOfLE (le_top : V ≤ ⊤)).op).hom (e v) = 0 ↔
        ∀ p, ((V : Set (PairPoint M X)) ∩ closure (pairStratum p.1 p.2)).Nonempty → v p = 0) :
    Nonempty (P ≅ (fusionProduct X A B).obj) := by
  refine ModuleCat.nonempty_iso_of_ker_eq (G := (fusionProduct X A B).obj)
    (fun V => (P.map (homOfLE (le_top : V.unop ≤ ⊤)).op).hom ∘ₗ e)
    (fun V => fusionSectionOf A B V.unop) (fun {V W} i v => ?_) (fun _ _ => rfl)
    (fun V => hsurj V.unop) (fun _ => fusionSectionOf_surjective)
    fun V => Submodule.ext fun v => (hzero V.unop v).trans fusionSectionOf_eq_zero_iff.symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← P.map_comp]
  rfl

end LanglandsStatement

end
