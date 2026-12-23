import Canon.Lemmas.LanglandsSatake.Torus.GraphEquation
import Canon.Lemmas.LanglandsSatake.Torus.LoopClassFunction
import Canon.Lemmas.LanglandsSatake.Torus.MonomialUnits
import Canon.Lemmas.LanglandsSatake.Torus.TorsorSections
import Canon.Lemmas.LanglandsStatement.SatakeTorus.FusionSection

/-!
# Rigidity of families of torus torsors on a power of a curve

Let `X` be a smooth separated connected curve over an algebraically closed field and `T` a torus.
A class of `T`-torsors on `X × X^I` trivialised off the graphs of the tautological tuple is
determined by its loop classes at the coordinates of the tuples of pairwise different rational
points: a rational function which is a unit off the graphs and has order zero on these slices is a
unit.  So fusion sections are unique.  On an open subset only the points in it matter.

## Main results

* `LanglandsSatake.exists_isRationalUnit_of_order_eq_zero`: such a function is a unit.
* `LanglandsSatake.pullbackOpen_eq_of_loopClass_distinct`: the loop classes near the image of a map
  determine the inverse image of the family.
* `LanglandsSatake.ext_of_loopClass_distinct`: the loop classes determine the family.
* `LanglandsSatake.ext_of_fibreClass`: so do the fibres at the rational points.
* `LanglandsSatake.existsUnique_isFusionSection`: there is exactly one fusion section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

namespace LanglandsSatake

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]

/-- A restricted function and the function have the same inverse image in the function field. -/
theorem germToFunctionField_app_map {S Y : Scheme.{u}} [IsIntegral S] (f : S ⟶ Y) {B O : Y.Opens}
    (h : O ≤ B) [Nonempty (f ⁻¹ᵁ B : S.Opens)] [Nonempty (f ⁻¹ᵁ O : S.Opens)] (s : Γ(Y, B)) :
    S.germToFunctionField (f ⁻¹ᵁ O) (f.app O (Y.presheaf.map (homOfLE h).op s)) =
      S.germToFunctionField (f ⁻¹ᵁ B) (f.app B s) :=
  (congrArg (S.germToFunctionField (f ⁻¹ᵁ O))
    (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) s)).trans
      (germToFunctionField_res (f.preimage_mono h) _)

/-- The germ of a restricted inverse image is that of the inverse image. -/
theorem germ_app_map {S Y : Scheme.{u}} (f : S ⟶ Y) {B O : Y.Opens} (h : O ≤ B) (p : S)
    (hp : p ∈ f ⁻¹ᵁ O) (s : Γ(Y, B)) :
    S.presheaf.germ (f ⁻¹ᵁ O) p hp (f.app O (Y.presheaf.map (homOfLE h).op s)) =
      S.presheaf.germ (f ⁻¹ᵁ B) p (f.preimage_mono h hp) (f.app B s) :=
  (congrArg (S.presheaf.germ (f ⁻¹ᵁ O) p hp)
    (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) s)).trans
      (S.presheaf.germ_res_apply _ _ _ _)

/-- The graph of a coordinate of the tautological tuple. -/
abbrev tautologicalGraph (X : Over (Spec (CommRingCat.of k))) (i : I) :
    power X I ⟶ X ⊗ power X I :=
  graph (coord (𝟙 (power X I)) i)

/-- The slice over a rational point of the power carries its coordinate to the graph. -/
theorem sliceAt_coord (z : 𝟙_ _ ⟶ power X I) (i : I)
    (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    (lift (𝟙 X) (toUnit X ≫ z)).left ((coord z i).left w) =
      (tautologicalGraph X i).left (z.left w) := by
  have h : coord z i ≫ lift (𝟙 X) (toUnit X ≫ z) = z ≫ tautologicalGraph X i := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [graph, ← coord_comp]
    · simp [graph]
  exact congrArg (fun f : 𝟙_ _ ⟶ X ⊗ power X I => f.left w) h

variable [IsSeparated X.hom] [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left]

omit [IsSeparated X.hom] in
/-- A smooth curve has two different rational points. -/
theorem exists_rationalPoint_ne :
    ∃ p q : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X, p ≠ q := by
  have := ClassicalLanglands.CurveBridge.nontrivial_space X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := X.left) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  obtain ⟨r, hr⟩ := exists_ne x
  have hne : (({x} : Set X.left)ᶜ).Nonempty := ⟨r, hr⟩
  obtain ⟨x', hx'x, hx'⟩ := nonempty_inter_closedPoints hne hx.isOpen_compl.isLocallyClosed
  refine ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx),
    Over.homMk (pointOfClosedPoint X.hom x' hx') (pointOfClosedPoint_comp X.hom x' hx'),
    fun h => hx'x ?_⟩
  have := congrArg (fun f : 𝟙_ _ ⟶ X => f.left (IsLocalRing.closedPoint k)) h
  change pointOfClosedPoint X.hom x hx _ = pointOfClosedPoint X.hom x' hx' _ at this
  exact ((pointOfClosedPoint_apply X.hom x' hx' _).symm.trans this.symm).trans
    (pointOfClosedPoint_apply X.hom x hx _)

/-- The graphs of different coordinates do not contain one another. -/
theorem generic_tautologicalGraph_notMem {i j : I} (hij : i ≠ j) :
    haveI := isIntegral_power (X := X) (I := I)
    (tautologicalGraph X i).left (genericPoint (power X I).left) ∈
      offGraph (coord (𝟙 (power X I)) j) := by
  classical
  have := isIntegral_power (X := X) (I := I)
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  obtain ⟨p, q, hpq⟩ := exists_rationalPoint_ne (X := X)
  let z : 𝟙_ _ ⟶ power X I := tuple fun l => if l = i then p else q
  let w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  have hmem : (tautologicalGraph X i).left (z.left w) ∈ offGraph (coord (𝟙 (power X I)) j) := by
    rw [← sliceAt_coord z i w]
    have hcomp : lift (𝟙 X) (toUnit X ≫ z) ≫ X ◁ coord (𝟙 (power X I)) j = slice (coord z j) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [slice, ← coord_comp]
    change (X ◁ coord (𝟙 (power X I)) j).left _ ∈ diagonalComplement X
    rw [show (X ◁ coord (𝟙 (power X I)) j).left
        ((lift (𝟙 X) (toUnit X ≫ z)).left ((coord z i).left w)) =
      (slice (coord z j)).left ((coord z i).left w) from
        congrArg (fun f : X ⟶ X ⊗ X => f.left ((coord z i).left w)) hcomp]
    refine slice_notMem_range_diagonal (coord z j) w fun h => hpq ?_
    have := ratPointImage_injective (p := coord z i) (q := coord z j) h
    simpa [z, Ne.symm hij] using this
  exact ((genericPoint_spec (power X I).left).mem_open_set_iff
    (show IsOpen ((tautologicalGraph X i).left ⁻¹' (offGraph (coord (𝟙 (power X I)) j) :
      Set (X ⊗ power X I).left)) from
        (offGraph _).2.preimage (tautologicalGraph X i).left.continuous)).2
      ⟨z.left w, trivial, hmem⟩

omit [ConnectedSpace X.left] [SmoothOfRelativeDimension 1 X.hom] in
/-- Where an open set contains the generic point of a graph it contains a point of the slice over
a tuple of pairwise different rational points. -/
theorem exists_rational_tuple {i : I} {O : (X ⊗ power X I).left.Opens}
    [IsIntegral (power X I).left] [LocallyOfFiniteType (power X I).hom]
    (hO : (tautologicalGraph X i).left (genericPoint (power X I).left) ∈ O)
    (hgen : ∀ l j : I, l ≠ j → (tautologicalGraph X l).left (genericPoint (power X I).left) ∈
      offGraph (coord (𝟙 (power X I)) j)) :
    ∃ z : 𝟙_ _ ⟶ power X I, Function.Injective (coord z) ∧
      ∀ w, (lift (𝟙 X) (toUnit X ≫ z)).left ((coord z i).left w) ∈ O := by
  classical
  have : JacobsonSpace (power X I).left := LocallyOfFiniteType.jacobsonSpace (power X I).hom
  let D : {x : I × I // x.1 ≠ x.2} → Set (power X I).left := fun x =>
    (tautologicalGraph X x.1.1).left ⁻¹' (offGraph (coord (𝟙 (power X I)) x.1.2) : Set _)
  let S : Set (power X I).left := (tautologicalGraph X i).left ⁻¹' (O : Set _) ∩ ⋂ x, D x
  have hS : IsOpen S := (O.2.preimage (tautologicalGraph X i).left.continuous).inter
    (isOpen_iInter_of_finite fun x =>
      (offGraph _).2.preimage (tautologicalGraph X _).left.continuous)
  obtain ⟨t, htS, ht⟩ := nonempty_inter_closedPoints
    (⟨genericPoint _, hO, Set.mem_iInter.2 fun x => hgen _ _ x.2⟩ : S.Nonempty) hS.isLocallyClosed
  let z : 𝟙_ _ ⟶ power X I := Over.homMk (pointOfClosedPoint (power X I).hom t ht)
    (pointOfClosedPoint_comp (power X I).hom t ht)
  have hz : ∀ w, z.left w = t := fun w => pointOfClosedPoint_apply (power X I).hom t ht w
  refine ⟨z, fun l j hlj => ?_, fun w => ?_⟩
  · by_contra hne
    let w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
    have h := Set.mem_iInter.1 htS.2 ⟨(l, j), hne⟩
    refine (mem_offGraph _ _).1 h ⟨t, ?_⟩
    change (tautologicalGraph X j).left t = (tautologicalGraph X l).left t
    rw [← hz w, ← sliceAt_coord z j w, ← sliceAt_coord z l w, hlj]
  · rw [sliceAt_coord, hz]
    exact htS.1

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [IsIntegral X.left] [IsLocallyNoetherian X.left]

omit [Module.Finite ℤ M] [ConnectedSpace X.left] in
/-- The order at a coordinate of the fibre of a trivialised torsor, read from a frame. -/
theorem classOrder_fibreClass_eq_ord [IsIntegral (X ⊗ power X I).left]
    [Nonempty (offGraphs (𝟙 (power X I)))]
    (a : TrivialisedTorsor (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I)))))
    {A : (X ⊗ power X I).left.Opens} [Nonempty A] {σ : openOver A ⟶ a.torsor.tot}
    (hσ : σ ≫ a.torsor.proj = openι A)
    (g : openOver (A ⊓ offGraphs (𝟙 (power X I))) ⟶ torusScheme k M)
    (hg : lift (openIncl (inf_le_left : A ⊓ offGraphs (𝟙 (power X I)) ≤ A) ≫ σ) g ≫ a.torsor.act =
      openIncl inf_le_right ≫ a.triv)
    (z : 𝟙_ _ ⟶ power X I) (p : 𝟙_ _ ⟶ X)
    (hp : (lift (𝟙 X) (toUnit X ≫ z)).left (p.left (IsLocalRing.closedPoint k)) ∈ A) (χ : M) :
    haveI := nonempty_slice_offGraphs z
    haveI := isDiscreteValuationRing_point p
    haveI : Nonempty ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ A : X.left.Opens) := ⟨⟨_, hp⟩⟩
    haveI := nonempty_inf ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ A)
      ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X I)))
    Scheme.ord (X.left.germToFunctionField
      ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ A ⊓
        (lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X I)))
      ((lift (𝟙 X) (toUnit X ≫ z)).left.appLE (A ⊓ offGraphs (𝟙 (power X I)))
        ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ A ⊓
          (lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X I))) le_rfl
        (characterValue g χ))) (p.left (IsLocalRing.closedPoint k)) =
      classOrder (p.left (IsLocalRing.closedPoint k)) (fibreClass a.toClass z) χ := by
  let f : X ⟶ X ⊗ power X I := lift (𝟙 X) (toUnit X ≫ z)
  have hU := nonempty_slice_offGraphs z
  have := isDiscreteValuationRing_point p
  have : Nonempty (f.left ⁻¹ᵁ A : X.left.Opens) := ⟨⟨_, hp⟩⟩
  have := nonempty_inf (f.left ⁻¹ᵁ A) (f.left ⁻¹ᵁ offGraphs (𝟙 (power X I)))
  let l : M →+ ℤ := AddMonoidHom.mk' (fun χ => Scheme.ord (X.left.germToFunctionField _
      (f.left.appLE (A ⊓ offGraphs (𝟙 (power X I)))
        (f.left ⁻¹ᵁ A ⊓ f.left ⁻¹ᵁ offGraphs (𝟙 (power X I))) le_rfl (characterValue g χ)))
        (p.left (IsLocalRing.closedPoint k))) fun χ χ' => by
    have hne : ∀ χ, X.left.germToFunctionField _ (f.left.appLE (A ⊓ offGraphs (𝟙 (power X I)))
        (f.left ⁻¹ᵁ A ⊓ f.left ⁻¹ᵁ offGraphs (𝟙 (power X I))) le_rfl (characterValue g χ)) ≠ 0 :=
      fun χ => by
        rw [characterValue_eq_charactersEquiv]
        exact ((((Units.isUnit _).map _).map _).map _).ne_zero
    have hadd : characterValue g (χ + χ') = characterValue g χ * characterValue g χ' := by
      simp only [characterValue_eq_charactersEquiv, ofAdd_add, map_mul, Units.val_mul]
    dsimp only
    rw [hadd, map_mul, map_mul, Scheme.ord_mul (hne χ) (hne χ')]
  have key := hasCoefficientAt_pullback a f le_rfl le_rfl σ hσ g
    (by
      rw [openRestriction_id_eq (inf_le_right : A ⊓ offGraphs (𝟙 (power X I)) ≤ _),
        openRestriction_id_eq (inf_le_left : A ⊓ offGraphs (𝟙 (power X I)) ≤ _)]
      exact hg.symm)
    (show p.left (IsLocalRing.closedPoint k) ∈ f.left ⁻¹ᵁ A from hp) l fun _ => rfl
  exact (DFunLike.congr_fun ((hasCoefficientAt_iff _ _ _).1 key) χ).symm

/-- **A function which is a unit off the graphs and has order zero on the slices over tuples of
pairwise different points is a unit.** -/
theorem exists_isRationalUnit_of_order_eq_zero [IsIntegral (X ⊗ power X I).left]
    [Nonempty (offGraphs (𝟙 (power X I)))] {A : (X ⊗ power X I).left.Opens} [Nonempty A]
    {f : (X ⊗ power X I).left.functionFieldˣ}
    (hf : IsRationalUnit (A ⊓ offGraphs (𝟙 (power X I))) f)
    (h : ∀ (i : I) (z : 𝟙_ _ ⟶ power X I), Function.Injective (coord z) →
      ∀ (O : (X ⊗ power X I).left.Opens) (v : Γ((X ⊗ power X I).left, O)),
        O ≤ A ⊓ offGraphs (𝟙 (power X I)) →
        (∀ (_ : Nonempty O), (X ⊗ power X I).left.germToFunctionField O v = f) →
        (lift (𝟙 X) (toUnit X ≫ z)).left ((coord z i).left (IsLocalRing.closedPoint k)) ∈ A →
        ∀ (_ : Nonempty ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ O : X.left.Opens)),
        Scheme.ord (X.left.germToFunctionField ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ O)
          ((lift (𝟙 X) (toUnit X ≫ z)).left.app O v))
            ((coord z i).left (IsLocalRing.closedPoint k)) = 0)
    {y : (X ⊗ power X I).left} (hy : y ∈ A) :
    ∃ W, y ∈ W ∧ IsRationalUnit W f := by
  classical
  have := Fintype.ofFinite I
  have := isIntegral_power (X := X) (I := I)
  obtain ⟨_, _⟩ := smooth_and_connectedSpace_power (X := X) (I := I)
  have hsm := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  let U := offGraphs (𝟙 (power X I))
  let η : I → (X ⊗ power X I).left := fun i =>
    (tautologicalGraph X i).left (genericPoint (power X I).left)
  have hgen : ∀ l j : I, l ≠ j → η l ∈ offGraph (coord (𝟙 (power X I)) j) := fun l j h =>
    generic_tautologicalGraph_notMem h
  have hUle : ∀ i, U ≤ offGraph (coord (𝟙 (power X I)) i) := fun i z hz =>
    (mem_offGraphs_iff_forall _ z).1 hz i
  have heq : ∀ i (q : (X ⊗ power X I).left),
      q ∈ Set.range (tautologicalGraph X i).left →
      ∃ (V : (X ⊗ power X I).left.Opens) (hq : q ∈ V) (τ : Γ((X ⊗ power X I).left, V)),
        (∀ y' (h : y' ∈ V), IsUnit ((X ⊗ power X I).left.presheaf.germ V y' h τ) ↔
          y' ∈ offGraph (coord (𝟙 (power X I)) i)) ∧
        Prime ((X ⊗ power X I).left.presheaf.germ V q hq τ) ∧
        ∀ (z : 𝟙_ _ ⟶ power X I) (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
          [IsDomain (X.left.presheaf.stalk ((z ≫ coord (𝟙 (power X I)) i).left w))]
          [IsDiscreteValuationRing
            (X.left.presheaf.stalk ((z ≫ coord (𝟙 (power X I)) i).left w))]
          (h : (lift (𝟙 X) (toUnit X ≫ z)).left ((z ≫ coord (𝟙 (power X I)) i).left w) ∈ V),
          Irreducible (X.left.presheaf.germ ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ V)
            ((z ≫ coord (𝟙 (power X I)) i).left w) h
            ((lift (𝟙 X) (toUnit X ≫ z)).left.app V τ)) := fun i q hq =>
    exists_prime_graph_equation _ ⟨⟨_, hUle i (‹Nonempty (offGraphs (𝟙 (power X I)))›.some).2⟩⟩ q hq
  -- the function is a unit at the generic point of each graph in `A`
  have hgraph : ∀ i, η i ∈ A → ∃ W, η i ∈ W ∧ IsRationalUnit W f := by
    intro i hiA
    obtain ⟨V, hηV, τ, hτ, hprime, hslice⟩ := heq i (η i) ⟨_, rfl⟩
    let V' : (X ⊗ power X I).left.Opens := V ⊓ A ⊓
      ⟨⋂ j : {j // j ≠ i}, (offGraph (coord (𝟙 (power X I)) j.1) : Set _),
        isOpen_iInter_of_finite (s := fun j : {j // j ≠ i} =>
        (offGraph (coord (𝟙 (power X I)) j.1) : Set (X ⊗ power X I).left)) fun j => (offGraph _).2⟩
    have hηV' : η i ∈ V' := ⟨⟨hηV, hiA⟩, Set.mem_iInter.2 fun j => hgen i j.1 (Ne.symm j.2)⟩
    have : Nonempty V' := ⟨⟨η i, hηV'⟩⟩
    let τ' : Γ((X ⊗ power X I).left, V') :=
      (X ⊗ power X I).left.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : V' ≤ V)).op τ
    have hgerm : ∀ q (hq : q ∈ V'), (X ⊗ power X I).left.presheaf.germ V' q hq τ' =
        (X ⊗ power X I).left.presheaf.germ V q hq.1.1 τ := fun q hq =>
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have hp : Prime ((X ⊗ power X I).left.presheaf.germ V' (η i) hηV' τ') := hgerm _ hηV' ▸ hprime
    have hU' : ∀ q (hq : q ∈ V'), q ∈ U ↔
        ∀ _ : Unit, IsUnit ((X ⊗ power X I).left.presheaf.germ V' q hq τ') := by
      intro q hq
      rw [forall_const, hgerm q hq, hτ q hq.1.1]
      refine ⟨fun h => hUle i h, fun h => (mem_offGraphs_iff_forall _ q).2 fun j => ?_⟩
      by_cases hj : j = i
      · exact hj ▸ h
      · exact Set.mem_iInter.1 hq.2 ⟨j, hj⟩
    have hT : (X ⊗ power X I).left.germToFunctionField V' τ' ≠ 0 := fun h0 => hp.ne_zero <| by
      refine IsFractionRing.injective ((X ⊗ power X I).left.presheaf.stalk (η i))
        (X ⊗ power X I).left.functionField ?_
      rw [(X ⊗ power X I).left.algebraMap_germ_eq_germToFunctionField hηV', map_zero]
      exact h0
    obtain ⟨W, hηW, v, e, hv, hfe⟩ := exists_eq_mul_prod_zpow (τ := fun _ : Unit => τ') hηV'
      (fun _ => hp) hU'
      (IsRationalUnit.mono (inf_le_inf_right U (inf_le_left.trans inf_le_right)) hf)
      (T := fun _ => Units.mk0 _ hT) fun _ => rfl
    suffices e () = 0 from ⟨W, hηW, by
      have hfv : f = v := hfe.trans (by simp [this])
      exact hfv ▸ @hv⟩
    -- compare the orders on a slice
    obtain ⟨z, hz, hzO⟩ := exists_rational_tuple (O := V' ⊓ W) (i := i) ⟨hηV', hηW⟩ hgen
    let w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
    let φ : X ⟶ X ⊗ power X I := lift (𝟙 X) (toUnit X ≫ z)
    let O : (X ⊗ power X I).left.Opens := V' ⊓ W ⊓ U
    let p : X.left := (coord z i).left w
    have : Nonempty (φ.left ⁻¹ᵁ (V' ⊓ W) : X.left.Opens) := ⟨⟨p, hzO w⟩⟩
    have := nonempty_slice_offGraphs z
    have hne' : Nonempty (φ.left ⁻¹ᵁ O : X.left.Opens) :=
      nonempty_inf (φ.left ⁻¹ᵁ (V' ⊓ W)) (φ.left ⁻¹ᵁ U)
    have : Nonempty O := ⟨⟨φ.left hne'.some.1, hne'.some.2⟩⟩
    have : Nonempty (φ.left ⁻¹ᵁ V' : X.left.Opens) := ⟨⟨p, (hzO w).1⟩⟩
    obtain ⟨v₀, hv₀⟩ := IsRationalUnit.mono (inf_le_left.trans inf_le_right : O ≤ W) @hv
    let τ₀ : Γ((X ⊗ power X I).left, O) :=
      (X ⊗ power X I).left.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : O ≤ V')).op τ'
    have hτ₀ : IsUnit τ₀ :=
      (X ⊗ power X I).left.toRingedSpace.isUnit_of_isUnit_germ _ _ fun q hq => by
        rw [show (X ⊗ power X I).left.toRingedSpace.presheaf.germ O q hq τ₀ =
          (X ⊗ power X I).left.presheaf.germ V' q hq.1.1 τ' from
            TopCat.Presheaf.germ_res_apply _ _ _ _ _]
        exact (hU' q hq.1.1).1 hq.2 ()
    let u : Γ((X ⊗ power X I).left, O)ˣ := ∏ j : Fin 2, ![v₀, hτ₀.unit] j ^ ![1, e ()] j
    have hu : (X ⊗ power X I).left.germToFunctionField O (u : Γ((X ⊗ power X I).left, O)) = f := by
      have h2 : Units.map ((X ⊗ power X I).left.germToFunctionField O).hom.toMonoidHom u = f := by
        rw [hfe]
        simp only [u, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one,
          map_mul, map_zpow, Finset.univ_unique, Finset.prod_singleton]
        exact congrArg₂ (fun a b => a * b ^ e ()) (Units.ext hv₀)
          (Units.ext (germToFunctionField_res _ τ'))
      exact congrArg Units.val h2
    have hord := h i z hz O u
      (fun q hq => ⟨hq.1.1.1.2, hq.2⟩) (fun _ => hu) (hzO w).1.1.2 hne'
    have : IsDiscreteValuationRing (X.left.presheaf.stalk p) := isDiscreteValuationRing_point _
    let ρ := (φ.left.app O).hom.toMonoidHom
    rw [show φ.left.app O (u : Γ((X ⊗ power X I).left, O)) =
        ((∏ j : Fin 2, Units.map ρ (![v₀, hτ₀.unit] j) ^ ![1, e ()] j : Γ(X.left, φ.left ⁻¹ᵁ O)ˣ) :
          Γ(X.left, φ.left ⁻¹ᵁ O)) from
      congrArg Units.val ((map_prod (Units.map ρ) _ _).trans
        (Finset.prod_congr rfl fun j _ => map_zpow _ _ _)),
      ord_germToFunctionField_prod_zpow, Fin.sum_univ_two] at hord
    have hv0 : Scheme.ord (X.left.germToFunctionField (φ.left ⁻¹ᵁ O)
        (φ.left.app O (v₀ : Γ((X ⊗ power X I).left, O)))) p = 0 := by
      have : Nonempty (V' ⊓ W : (X ⊗ power X I).left.Opens) := ⟨⟨η i, hηV', hηW⟩⟩
      obtain ⟨v₁, hv₁⟩ := IsRationalUnit.mono (inf_le_right : V' ⊓ W ≤ W) @hv
      have hres : (v₀ : Γ((X ⊗ power X I).left, O)) = (X ⊗ power X I).left.presheaf.map
          (homOfLE (inf_le_left : O ≤ V' ⊓ W)).op (v₁ : Γ((X ⊗ power X I).left, V' ⊓ W)) :=
        (X ⊗ power X I).left.germToFunctionField_injective O <| by
          rw [germToFunctionField_res, hv₁, hv₀]
      rw [hres, germToFunctionField_app_map φ.left]
      exact Scheme.ord_of_isUnit (v₁.isUnit.map _) (hzO w)
    have hτ1 : Scheme.ord (X.left.germToFunctionField (φ.left ⁻¹ᵁ O)
        (φ.left.app O τ₀)) p = 1 := by
      rw [germToFunctionField_app_map φ.left]
      have hz' : coord z i = z ≫ coord (𝟙 (power X I)) i := by rw [← coord_comp, Category.comp_id]
      refine ord_germToFunctionField_of_irreducible (V := φ.left ⁻¹ᵁ V') (x := p) (hzO w).1 _ ?_
      refine Eq.mpr (congrArg Irreducible
        (germ_app_map φ.left (inf_le_left.trans inf_le_left : V' ≤ V) p (hzO w).1 τ)) ?_
      have key : ∀ c, c = coord z i → ∀ [IsDiscreteValuationRing (X.left.presheaf.stalk (c.left w))]
          (hc : φ.left (c.left w) ∈ V),
          (Irreducible (X.left.presheaf.germ (φ.left ⁻¹ᵁ V) (c.left w) hc (φ.left.app V τ))) →
          Irreducible (X.left.presheaf.germ (φ.left ⁻¹ᵁ V) p (hzO w).1.1.1 (φ.left.app V τ)) := by
        rintro _ rfl _ _ h
        exact h
      have : IsDiscreteValuationRing
          (X.left.presheaf.stalk ((z ≫ coord (𝟙 (power X I)) i).left w)) :=
        isDiscreteValuationRing_point _
      have hc : φ.left ((z ≫ coord (𝟙 (power X I)) i).left w) ∈ V := hz' ▸ (hzO w).1.1.1
      exact key _ hz'.symm hc (hslice z w hc)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.coe_map] at hord
    change 1 * Scheme.ord _ p + e () * Scheme.ord _ p = 0 at hord
    erw [hv0, hτ1] at hord
    simpa using hord
  -- at any point
  have heq' : ∀ i : {i // y ∈ Set.range (tautologicalGraph X i).left},
      ∃ (V : (X ⊗ power X I).left.Opens) (hq : y ∈ V) (τ : Γ((X ⊗ power X I).left, V)),
        (∀ y' (h : y' ∈ V), IsUnit ((X ⊗ power X I).left.presheaf.germ V y' h τ) ↔
          y' ∈ offGraph (coord (𝟙 (power X I)) i.1)) ∧
        Prime ((X ⊗ power X I).left.presheaf.germ V y hq τ) := fun i =>
    let ⟨V, hq, τ, hτ, hp, _⟩ := heq i.1 y i.2
    ⟨V, hq, τ, hτ, hp⟩
  choose V hyV τ hτ hprime using heq'
  let V₀ : (X ⊗ power X I).left.Opens := A ⊓
    ⟨(⋂ i, (V i : Set _)) ∩ ⋂ j : {j // y ∉ Set.range (tautologicalGraph X j).left},
        (offGraph (coord (𝟙 (power X I)) j.1) : Set _),
      (isOpen_iInter_of_finite (s := fun i => (V i : Set (X ⊗ power X I).left))
        fun i => (V i).2).inter (isOpen_iInter_of_finite
          (s := fun j : {j // y ∉ Set.range (tautologicalGraph X j).left} =>
            (offGraph (coord (𝟙 (power X I)) j.1) : Set (X ⊗ power X I).left))
          fun j => (offGraph _).2)⟩
  have hyV₀ : y ∈ V₀ := ⟨hy, Set.mem_iInter.2 hyV,
    Set.mem_iInter.2 fun j => (mem_offGraph _ y).2 j.2⟩
  have hle : ∀ i, V₀ ≤ V i := fun i q hq => Set.mem_iInter.1 hq.2.1 i
  refine exists_isRationalUnit_of_forall_exists (U := U) (V := V₀)
    (τ := fun i => (X ⊗ power X I).left.presheaf.map (homOfLE (hle i)).op (τ i)) hyV₀
    (fun i => ?_) (fun q hq => ?_) (IsRationalUnit.mono (inf_le_inf_right U inf_le_left) hf)
    fun i => ?_
  · rw [TopCat.Presheaf.germ_res_apply]
    exact hprime i
  · simp only [TopCat.Presheaf.germ_res_apply, hτ]
    refine ⟨fun h i => hUle i.1 h, fun h => (mem_offGraphs_iff_forall _ q).2 fun j => ?_⟩
    by_cases hj : y ∈ Set.range (tautologicalGraph X j).left
    · exact h ⟨j, hj⟩
    · exact Set.mem_iInter.1 hq.2.2 ⟨j, hj⟩
  · obtain ⟨t, ht⟩ := i.2
    have hspec : η i.1 ⤳ y :=
      ((genericPoint_specializes t).map (tautologicalGraph X i.1).left.continuous).trans
        (specializes_of_eq ht)
    have hηV₀ : η i.1 ∈ V₀ := hspec.mem_open V₀.2 hyV₀
    refine ⟨η i.1, hηV₀, hspec, ?_, fun j hj => ?_, hgraph i.1 hηV₀.1⟩
    · rw [TopCat.Presheaf.germ_res_apply, hτ]
      exact fun hmem => (mem_offGraph _ _).1 hmem ⟨_, rfl⟩
    · rw [TopCat.Presheaf.germ_res_apply, hτ]
      exact hgen i.1 j.1 fun h => hj (Subtype.ext h.symm)

/-- **The loop classes at pairwise different points determine the inverse images of the family**
along a map, if they agree at those of these points which lie in an open neighbourhood of the
image. -/
theorem pullbackOpen_eq_of_loopClass_distinct
    {c d : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I))))}
    {V : (X ⊗ power X I).left.Opens}
    (h : ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) (i : I),
      haveI := nonempty_slice_offGraphs z
      Function.Injective (coord z) →
        (lift (𝟙 X) (toUnit X ≫ z)).left ((coord z i).left (IsLocalRing.closedPoint k)) ∈ V →
          loopClass (coord z i) (fibreClass c z) = loopClass (coord z i) (fibreClass d z))
    {Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X ⊗ power X I) (hf : ∀ y, f.left y ∈ V)
    {U' : Y.left.Opens} (hU' : U' ≤ f.left ⁻¹ᵁ offGraphs (𝟙 (power X I))) :
    c.pullbackOpen f hU' = d.pullbackOpen f hU' := by
  have : IsIntegral (X ⊗ power X I).left := isIntegral_tensor_power
  have := isLocallyNoetherian_tensor_power (X := X) (I := I)
  have : Nonempty (offGraphs (𝟙 (power X I))) := nonempty_offGraphs_id.to_subtype
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq d
  refine pullbackOpen_eq_of_isRationalUnit a b f hU' ?_
  let := torsorActObj a.torsor
  let := torsorActObj b.torsor
  rintro _ ⟨y, rfl⟩ _ A A' _ _ hyA hyA' σ hσ σ' hσ' m
  let U := offGraphs (𝟙 (power X I))
  have : Nonempty (A ⊓ A' ⊓ V : (X ⊗ power X I).left.Opens) := ⟨⟨f.left y, ⟨hyA, hyA'⟩, hf y⟩⟩
  have := nonempty_inf A U
  have := nonempty_inf A' U
  have hle : A ⊓ A' ⊓ V ≤ A := inf_le_left.trans inf_le_left
  have hle' : A ⊓ A' ⊓ V ≤ A' := inf_le_left.trans inf_le_right
  obtain ⟨g, hg, hgc⟩ := exists_ratTranslation_eq (M := M) a.torsor.isPullback hσ a.triv_proj
    (inf_le_left : A ⊓ U ≤ A) inf_le_right
  obtain ⟨g', hg', hgc'⟩ := exists_ratTranslation_eq (M := M) b.torsor.isPullback hσ' b.triv_proj
    (inf_le_left : A' ⊓ U ≤ A') inf_le_right
  rw [← hgc, ← hgc']
  refine exists_isRationalUnit_of_order_eq_zero (A := A ⊓ A' ⊓ V) ?_ ?_ ⟨⟨hyA, hyA'⟩, hf y⟩
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply]
    have := nonempty_inf (A ⊓ A' ⊓ V) U
    rw [isRationalUnit_iff_mem_range (hV := this)]
    refine mul_mem ?_ (inv_mem ?_)
    · exact (isRationalUnit_iff_mem_range (V := A ⊓ A' ⊓ V ⊓ U)).1 (IsRationalUnit.mono
        (inf_le_inf_right U hle') (isRationalUnit_genericChar (A' ⊓ U) g' _))
    · exact (isRationalUnit_iff_mem_range (V := A ⊓ A' ⊓ V ⊓ U)).1 (IsRationalUnit.mono
        (inf_le_inf_right U hle) (isRationalUnit_genericChar (A ⊓ U) g _))
  intro i z hz O v hO hv hpA hn
  let φ : X ⟶ X ⊗ power X I := lift (𝟙 X) (toUnit X ≫ z)
  have := nonempty_slice_offGraphs z
  have : Nonempty O := ⟨⟨φ.left hn.some.1, hn.some.2⟩⟩
  let p : X.left := (coord z i).left (IsLocalRing.closedPoint k)
  have : IsDiscreteValuationRing (X.left.presheaf.stalk p) := isDiscreteValuationRing_point _
  have hla := classOrder_fibreClass_eq_ord a hσ g hg z (coord z i) (hle hpA) m
  have hlb := classOrder_fibreClass_eq_ord b hσ' g' hg' z (coord z i) (hle' hpA) m
  have hl : classOrder p (fibreClass a.toClass z) = classOrder p (fibreClass b.toClass z) :=
    neg_injective ((cocharacterPoint_bijective k).1 (h z i hz hpA.2))
  have hOA : O ≤ A ⊓ U := hO.trans (inf_le_inf_right U hle)
  have hOA' : O ≤ A' ⊓ U := hO.trans (inf_le_inf_right U hle')
  have hprod : v * (X ⊗ power X I).left.presheaf.map (homOfLE hOA).op (characterValue g m) =
      (X ⊗ power X I).left.presheaf.map (homOfLE hOA').op (characterValue g' m) :=
    (X ⊗ power X I).left.germToFunctionField_injective O <| by
      rw [map_mul, germToFunctionField_res, germToFunctionField_res, hv,
        ← genericChar_eq_characterValue, ← genericChar_eq_characterValue, ← Units.val_mul]
      simp
  have hval : ∀ {B : (X ⊗ power X I).left.Opens} (hB : O ≤ B) (s : Γ((X ⊗ power X I).left, B))
      {B' : X.left.Opens} (hB' : φ.left ⁻¹ᵁ O ≤ B') (e : B' ≤ φ.left ⁻¹ᵁ B),
      haveI : Nonempty B' := hn.map fun r => ⟨r.1, hB' r.2⟩
      X.left.germToFunctionField (φ.left ⁻¹ᵁ O)
          (φ.left.app O ((X ⊗ power X I).left.presheaf.map (homOfLE hB).op s)) =
        X.left.germToFunctionField B' (φ.left.appLE B B' e s) := by
    intro B hB s B' hB' e
    have : Nonempty B' := hn.map fun r => ⟨r.1, hB' r.2⟩
    have : Nonempty (φ.left ⁻¹ᵁ B : X.left.Opens) := hn.map fun r => ⟨r.1, hB r.2⟩
    rw [germToFunctionField_app_map φ.left hB, Scheme.Hom.appLE]
    exact (germToFunctionField_res e _).symm
  have key := congrArg (fun s => Scheme.ord (X.left.germToFunctionField (φ.left ⁻¹ᵁ O)
    (φ.left.app O s)) p) hprod
  dsimp only at key
  rw [map_mul, map_mul, Scheme.ord_mul,
    hval hOA _ (B' := φ.left ⁻¹ᵁ A ⊓ φ.left ⁻¹ᵁ U) (fun r hr => hOA hr) le_rfl,
    hval hOA' _ (B' := φ.left ⁻¹ᵁ A' ⊓ φ.left ⁻¹ᵁ U) (fun r hr => hOA' hr) le_rfl] at key
  · rw [hla, hlb, hl] at key
    exact add_right_cancel (key.trans (zero_add _).symm)
  · refine (((isUnit_of_mul_isUnit_left
      (y := (X ⊗ power X I).left.presheaf.map (homOfLE hOA).op (characterValue g m)) ?_).map
        (φ.left.app O).hom).map (X.left.germToFunctionField (φ.left ⁻¹ᵁ O)).hom).ne_zero
    rw [hprod, characterValue_eq_charactersEquiv]
    exact ((Units.isUnit _).map _).map _
  · rw [characterValue_eq_charactersEquiv]
    exact (((((Units.isUnit _).map _).map _).map _).map _).ne_zero

/-- **The loop classes at pairwise different points determine the family.** -/
theorem ext_of_loopClass_distinct
    {c d : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I))))}
    (h : ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) (i : I),
      haveI := nonempty_slice_offGraphs z
      Function.Injective (coord z) →
        loopClass (coord z i) (fibreClass c z) = loopClass (coord z i) (fibreClass d z)) :
    c = d := by
  rw [← c.pullbackOpen_id le_rfl, ← d.pullbackOpen_id le_rfl]
  exact pullbackOpen_eq_of_loopClass_distinct (V := ⊤) (fun z i hz _ => h z i hz) (𝟙 _)
    (fun _ => trivial) le_rfl

/-- A family is determined by its fibres at the rational points of the power. -/
theorem ext_of_fibreClass
    {c d : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I))))}
    (h : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I,
      fibreClass c z = fibreClass d z) : c = d :=
  ext_of_loopClass_distinct fun z i _ => by rw [h z]

/-- Two fusion sections through the same points are equal. -/
theorem isFusionSection_unique {a b : TorusGrassmannianPoints k M}
    {s s' : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    (hs : IsFusionSection a b s) (hs' : IsFusionSection a b s') : s = s' := by
  refine ext_of_loopClass_distinct fun z i hz => ?_
  have hne : coord z ⟨false⟩ ≠ coord z ⟨true⟩ := hz.ne (by simp)
  have h₁ := (isFusionSection_iff_loopClass a b s).1 hs z hne
  have h₂ := (isFusionSection_iff_loopClass a b s').1 hs' z hne
  obtain ⟨i | i⟩ := i
  exacts [h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm]

/-- **There is exactly one fusion section** through two points of the Grassmannian of a torus. -/
theorem existsUnique_isFusionSection (a b : TorusGrassmannianPoints k M) :
    ∃! s, IsFusionSection (X := X) a b s := by
  obtain ⟨s, hs⟩ := exists_isFusionSection X a b
  exact ⟨s, hs, fun s' hs' => isFusionSection_unique hs' hs⟩

end LanglandsSatake
