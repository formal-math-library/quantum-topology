import Canon.ClassicalLanglands.BeilinsonDrinfeld.Factorisation
import Canon.Lemmas.LanglandsSatake.Torus.FamilyRigidity

/-!
# Families of torus torsors over an integral base agree when one fibre does

A torsor of a split torus over `X × T`, trivialised off the graphs of maps from `T` to the curve `X`
that are different everywhere, has an order along each graph for each character.  This order is that
of any fibre, because a graph has an equation which is a uniformiser in each fibre.  So two such
torsors over an integral base `T` are isomorphic as soon as they are so in the fibre over one
rational point.

## Main definitions and results

* `LanglandsSatake.pullbackOrder`: the order at a point of the inverse image of a rational function.
* `LanglandsSatake.exists_isRationalUnit_of_pullbackOrder`: a function of order zero in a fibre is a
  unit.
* `LanglandsSatake.ext_of_fibreClass_eq`: families that agree in one fibre are equal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

namespace LanglandsSatake

section PullbackOrder

variable {S Y : Scheme.{u}} [IsIntegral S] (f : S ⟶ Y) (p : S)
  [IsDiscreteValuationRing (S.presheaf.stalk p)]

/-- The order at `p` of the inverse image of a function which is a unit at the image of the generic
point. -/
def pullbackOrder : (Y.presheaf.stalk (f (genericPoint S)))ˣ →* Multiplicative ℤ :=
  (pointOrder p).comp (Units.map (f.stalkMap (genericPoint S)).hom.toMonoidHom)

variable {f p} {V : Y.Opens}

omit [IsDiscreteValuationRing (S.presheaf.stalk p)] in
/-- The image of the generic point lies in every open set which contains the image of a point. -/
theorem map_genericPoint_mem (hp : f p ∈ V) : f (genericPoint S) ∈ V :=
  ((genericPoint_specializes p).map f.continuous).mem_open V.2 hp

omit [IsDiscreteValuationRing (S.presheaf.stalk p)] in
/-- The inverse image of a germ at the image of the generic point. -/
theorem stalkMap_genericPoint_germ (hp : f p ∈ V) (s : Γ(Y, V)) :
    haveI : Nonempty (f ⁻¹ᵁ V) := ⟨⟨p, hp⟩⟩
    f.stalkMap (genericPoint S) (Y.presheaf.germ V _ (map_genericPoint_mem hp) s) =
      S.germToFunctionField (f ⁻¹ᵁ V) (f.app V s) :=
  Scheme.Hom.germ_stalkMap_apply f V _ _ s

/-- The inverse image of a unit near the image of the point has order zero. -/
theorem pullbackOrder_eq_one (hp : f p ∈ V) (s : Γ(Y, V)ˣ) :
    pullbackOrder f p
      (Units.map (Y.presheaf.germ V _ (map_genericPoint_mem hp)).hom.toMonoidHom s) = 1 :=
  pointOrder_eq_one_of_isRationalUnit (V := f ⁻¹ᵁ V) hp
    (@fun _ => ⟨Units.map (f.app V).hom.toMonoidHom s, (stalkMap_genericPoint_germ hp _).symm⟩)

/-- The inverse image of an equation that is a uniformiser at the point has order one. -/
theorem pullbackOrder_of_irreducible (hp : f p ∈ V) (s : Γ(Y, V))
    (hs : Irreducible (S.presheaf.germ (f ⁻¹ᵁ V) p hp (f.app V s)))
    {t : (Y.presheaf.stalk (f (genericPoint S)))ˣ}
    (ht : (t : Y.presheaf.stalk _) = Y.presheaf.germ V _ (map_genericPoint_mem hp) s) :
    pullbackOrder f p t = Multiplicative.ofAdd 1 := by
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨p, hp⟩⟩
  refine pointOrder_eq_iff.2 ?_
  rw [show ((Units.map (f.stalkMap (genericPoint S)).hom.toMonoidHom t :) : S.functionField) =
      algebraMap (S.presheaf.stalk p) S.functionField
        (S.presheaf.germ (f ⁻¹ᵁ V) p hp (f.app V s)) from
    (congrArg (f.stalkMap (genericPoint S)) ht).trans ((stalkMap_genericPoint_germ hp s).trans
      (S.algebraMap_germ_eq_germToFunctionField hp _).symm)]
  exact Ring.ordFrac_irreducible hs

/-- **A function which is a unit off a prime equation** and whose inverse image at a point has order
zero is a unit near the image of the point. -/
theorem exists_isRationalUnit_of_pullbackOrder [IsIntegral Y] {U : Y.Opens} [Nonempty U]
    (hp : f p ∈ V) (τ : Γ(Y, V)) (hτ : Prime (Y.presheaf.germ V (f p) hp τ))
    (hτp : Irreducible (S.presheaf.germ (f ⁻¹ᵁ V) p hp (f.app V τ)))
    (hU : ∀ z (hz : z ∈ V), z ∈ U ↔ IsUnit (Y.presheaf.germ V z hz τ))
    (hgen : f (genericPoint S) ∈ U) {F : Y.functionFieldˣ} (hF : IsRationalUnit (V ⊓ U) F)
    {φ : (Y.presheaf.stalk (f (genericPoint S)))ˣ}
    (hφ : Units.map (algebraMap _ Y.functionField).toMonoidHom φ = F)
    (h : pullbackOrder f p φ = 1) : ∃ W : Y.Opens, f p ∈ W ∧ IsRationalUnit W F := by
  have : Nonempty V := ⟨⟨f p, hp⟩⟩
  let A := Y.presheaf.stalk (f (genericPoint S))
  let t : Aˣ := ((hU _ (map_genericPoint_mem hp)).1 hgen).unit
  have ht : ((Units.map (algebraMap A Y.functionField).toMonoidHom t :) : Y.functionField) =
      Y.germToFunctionField V τ := Y.algebraMap_germ_eq_germToFunctionField _ _
  obtain ⟨W, hW, v, e, hv, hFe⟩ := exists_eq_mul_prod_zpow (τ := fun _ : Unit => τ) hp
    (fun _ => hτ) (fun z hz => (hU z hz).trans (forall_const _).symm) hF
    (T := fun _ => Units.map (algebraMap A Y.functionField).toMonoidHom t) fun _ => ht
  have : Nonempty W := ⟨⟨f p, hW⟩⟩
  obtain ⟨v₀, hv₀⟩ := @hv this
  let w : Aˣ := Units.map (Y.presheaf.germ W _ (map_genericPoint_mem hW)).hom.toMonoidHom v₀
  have hw : Units.map (algebraMap A Y.functionField).toMonoidHom w = v :=
    Units.ext ((Y.algebraMap_germ_eq_germToFunctionField _ _).trans hv₀)
  have hφ' : φ = w * t ^ e () :=
    Units.map_injective (f := (algebraMap A Y.functionField).toMonoidHom)
      (IsFractionRing.injective A Y.functionField) (by
        rw [hφ, hFe, map_mul, map_zpow, hw, Finset.univ_unique, Finset.prod_singleton])
  have he : e () = 0 := by
    rw [hφ', map_mul, map_zpow, pullbackOrder_eq_one hW, one_mul,
      pullbackOrder_of_irreducible hp τ hτp rfl, ← ofAdd_zsmul] at h
    simpa using h
  refine ⟨W, hW, ?_⟩
  have hFv : F = v := hFe.trans (by simp [he])
  exact hFv ▸ @hv

end PullbackOrder

section Fibre

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  {X Y : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [IsLocallyNoetherian X.left]
  [IsIntegral Y.left] {U : Y.left.Opens} [Nonempty U]

/-- **The order of the inverse image** of a trivialised torsor is that of the inverse image of the
rational translation from a frame. -/
theorem exists_pullbackOrder_eq (a : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (f : X ⟶ Y) [Nonempty (f.left ⁻¹ᵁ U)] {p : X.left}
    [IsDiscreteValuationRing (X.left.presheaf.stalk p)] {A : Y.left.Opens} [Nonempty A]
    (hp : f.left p ∈ A) {σ : openOver A ⟶ a.torsor.tot} (hσ : σ ≫ a.torsor.proj = openι A) (χ : M) :
    letI := torsorActObj a.torsor
    ∃ φ : (Y.left.presheaf.stalk (f.left (genericPoint X.left)))ˣ,
      Units.map (algebraMap _ Y.left.functionField).toMonoidHom φ =
        ratTranslation (M := M) a.torsor.isPullback hσ a.triv_proj (Multiplicative.ofAdd χ) ∧
      pullbackOrder f.left p φ =
        Multiplicative.ofAdd (classOrder p (a.toClass.pullbackOpen f le_rfl) χ) := by
  let := torsorActObj a.torsor
  have := nonempty_inf A U
  have : Nonempty (f.left ⁻¹ᵁ A) := ⟨⟨p, hp⟩⟩
  have := nonempty_inf (f.left ⁻¹ᵁ A) (f.left ⁻¹ᵁ U)
  obtain ⟨g, hg, hgc⟩ := exists_ratTranslation_eq (M := M) a.torsor.isPullback hσ a.triv_proj
    (inf_le_left : A ⊓ U ≤ A) inf_le_right
  have hη : f.left (genericPoint X.left) ∈ A ⊓ U := ⟨map_genericPoint_mem hp,
    map_genericPoint_mem (Nonempty.some ‹Nonempty (f.left ⁻¹ᵁ U)›).2⟩
  let θ : Multiplicative M →* (Y.left.presheaf.stalk (f.left (genericPoint X.left)))ˣ :=
    (Units.map ((A ⊓ U).topIso.hom ≫ Y.left.presheaf.germ _ _ hη).hom.toMonoidHom).comp
      (charactersEquiv M (openOver (A ⊓ U)) g)
  have hθ (χ : M) : (θ (Multiplicative.ofAdd χ) : Y.left.presheaf.stalk _) =
      Y.left.presheaf.germ _ _ hη (characterValue g χ) := by
    rw [characterValue_eq_charactersEquiv]
    rfl
  let l : M →+ ℤ := AddMonoidHom.mk' (fun χ => Multiplicative.toAdd
    (pullbackOrder f.left p (θ (Multiplicative.ofAdd χ)))) fun χ χ' => by
      rw [ofAdd_add, map_mul, map_mul, toAdd_mul]
  refine ⟨θ (Multiplicative.ofAdd χ), ?_, ?_⟩
  · rw [← hgc]
    refine Units.ext ((congrArg (algebraMap _ Y.left.functionField) (hθ χ)).trans ?_)
    rw [genericChar_eq_characterValue]
    exact Y.left.algebraMap_germ_eq_germToFunctionField _ _
  · have key := hasCoefficientAt_pullback a f le_rfl le_rfl σ hσ g
      (by
        rw [openRestriction_id_eq (inf_le_right : A ⊓ U ≤ _),
          openRestriction_id_eq (inf_le_left : A ⊓ U ≤ _)]
        exact hg.symm)
      (show p ∈ f.left ⁻¹ᵁ A from hp) l fun χ => by
        refine Eq.trans ?_ (ord_eq_pointOrder p _)
        refine congrArg (Scheme.ord · p) ?_
        refine Eq.trans ?_ (congrArg (f.left.stalkMap (genericPoint X.left)) (hθ χ)).symm
        refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply f.left (A ⊓ U) _ hη _).symm
        rw [Scheme.Hom.app_eq_appLE]
        rfl
    exact congrArg Multiplicative.ofAdd
      (DFunLike.congr_fun ((hasCoefficientAt_iff _ _ _).1 key) χ).symm

end Fibre

section Family

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I] {x : T ⟶ power X I}

omit [IsSeparated X.hom] in
/-- The slice over a rational point carries the value of a map to its graph. -/
theorem slice_apply (ξ : T ⟶ X) (z : 𝟙_ _ ⟶ T)
    (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    (lift (𝟙 X) (toUnit X ≫ z)).left ((z ≫ ξ).left w) = (graph ξ).left (z.left w) := by
  have h : (z ≫ ξ) ≫ lift (𝟙 X) (toUnit X ≫ z) = z ≫ graph ξ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [graph]
  exact congrArg (fun f : 𝟙_ _ ⟶ X ⊗ T => f.left w) h

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left] [IsIntegral T.left]
  [IsIntegral (X ⊗ T).left]

/-- **The prime equation of one of several disjoint graphs** near one of its points. -/
theorem exists_prime_equation_of_disjoint (hx : IsBlockSeparated id x)
    [hne : Nonempty (offGraphs x)] {i : I} {O : (X ⊗ T).left.Opens} {y : (X ⊗ T).left} (hyO : y ∈ O)
    (hy : y ∈ Set.range (graph (coord x i)).left) :
    ∃ V ≤ O, ∃ (hyV : y ∈ V) (τ : Γ((X ⊗ T).left, V)),
      Prime ((X ⊗ T).left.presheaf.germ V y hyV τ) ∧
      (∀ y' (h : y' ∈ V), y' ∈ offGraphs x ↔ IsUnit ((X ⊗ T).left.presheaf.germ V y' h τ)) ∧
      ∀ (z : 𝟙_ _ ⟶ T) (h : (lift (𝟙 X) (toUnit X ≫ z)).left
          ((z ≫ coord x i).left (IsLocalRing.closedPoint k)) ∈ V),
        Irreducible (X.left.presheaf.germ ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ V) _ h
          ((lift (𝟙 X) (toUnit X ≫ z)).left.app V τ)) := by
  obtain ⟨V, hyV, τ, hτ, hprime, hslice⟩ := exists_prime_graph_equation (coord x i)
    ⟨⟨_, (mem_offGraph _ _).2 (mem_offGraphs.1 hne.some.2 i)⟩⟩ y hy
  let N : (X ⊗ T).left.Opens := ⟨⋂ j : {j // j ≠ i}, (offGraph (coord x j.1) : Set _),
    isOpen_iInter_of_finite (s := fun j : {j // j ≠ i} =>
      (offGraph (coord x j.1) : Set (X ⊗ T).left)) fun j => (offGraph _).2⟩
  have hyN : y ∈ N := Set.mem_iInter.2 fun j => (mem_offGraph _ _).2 fun h =>
    Set.disjoint_left.1 (hx i j.1 j.2.symm) hy h
  have hle : V ⊓ N ⊓ O ≤ V := inf_le_left.trans inf_le_left
  have hgerm (y') (h : y' ∈ V ⊓ N ⊓ O) : (X ⊗ T).left.presheaf.germ (V ⊓ N ⊓ O) y' h
      ((X ⊗ T).left.presheaf.map (homOfLE hle).op τ) = (X ⊗ T).left.presheaf.germ V y' (hle h) τ :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hyW : y ∈ V ⊓ N ⊓ O := ⟨⟨hyV, hyN⟩, hyO⟩
  refine ⟨V ⊓ N ⊓ O, inf_le_right, hyW, (X ⊗ T).left.presheaf.map (homOfLE hle).op τ, ?_,
    fun y' h => ?_, fun z h => ?_⟩
  · rwa [hgerm]
  · rw [hgerm, hτ, mem_offGraphs]
    refine ⟨fun h' => (mem_offGraph _ _).2 (h' i), fun h' j => (mem_offGraph _ _).1 ?_⟩
    by_cases hj : j = i
    · exact hj ▸ h'
    · exact Set.mem_iInter.1 h.1.2 ⟨j, hj⟩
  · have := isDiscreteValuationRing_point (z ≫ coord x i)
    exact Eq.mpr (congrArg Irreducible (germ_app_map _ hle _ h τ)) (hslice z _ (hle h))

variable [IsLocallyNoetherian X.left]

omit [IsIntegral T.left] [IsIntegral (X ⊗ T).left] [IsLocallyNoetherian X.left] in
/-- The complement of the graphs meets the slice over each rational point. -/
theorem nonempty_preimage_slice_offGraphs (x : T ⟶ power X I) (z : 𝟙_ _ ⟶ T) :
    Nonempty ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs x : X.left.Opens) := by
  obtain ⟨r, hr⟩ := nonempty_slice_offGraphs (z ≫ x)
  refine ⟨r, mem_offGraphs.2 fun i ⟨t, ht⟩ => mem_offGraphs.1 hr i ⟨x.left t, ?_⟩⟩
  have h₁ : graph (coord x i) ≫ X ◁ x = x ≫ graph (coord (𝟙 _) i) := by
    rw [← graph_comp_whiskerLeft, ← coord_comp, Category.comp_id]
  have h₂ : lift (𝟙 X) (toUnit X ≫ z) ≫ X ◁ x = lift (𝟙 X) (toUnit X ≫ z ≫ x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  exact (congrArg (fun f : T ⟶ X ⊗ power X I => f.left t) h₁).symm.trans
    ((congrArg (X ◁ x).left ht).trans (congrArg (fun f : X ⟶ X ⊗ power X I => f.left r) h₂))

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [IsLocallyNoetherian (X ⊗ T).left]

/-- **Families over an integral base that agree in one fibre are equal**, if the graphs are
disjoint. -/
theorem ext_of_fibreClass_eq (hx : IsBlockSeparated id x)
    {c d : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs x))}
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T) (h : fibreClass c z = fibreClass d z) :
    c = d := by
  let f := lift (𝟙 X) (toUnit X ≫ z)
  have hne := nonempty_preimage_slice_offGraphs x z
  have : Nonempty (offGraphs x) := hne.map fun r => ⟨f.left r.1, r.2⟩
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨b, rfl⟩ := TrivialisedTorsor.exists_toClass_eq d
  refine toClass_eq_of_isRationalUnit a b ?_
  have := a.torsor.flat
  have := a.torsor.surjective
  have := a.torsor.locallyOfFinitePresentation
  have := b.torsor.flat
  have := b.torsor.surjective
  have := b.torsor.locallyOfFinitePresentation
  let := torsorActObj a.torsor
  let := torsorActObj b.torsor
  intro y hyU A A' _ _ hyA hyA' σ hσ σ' hσ' m
  obtain ⟨i, hi⟩ : ∃ i, y ∈ Set.range (graph (coord x i)).left := by
    simpa only [mem_offGraphs, not_forall, not_not] using hyU
  -- the functions are units near the point of the graph in the fibre
  let p : X.left := (z ≫ coord x i).left (IsLocalRing.closedPoint k)
  have : IsDiscreteValuationRing (X.left.presheaf.stalk p) :=
    isDiscreteValuationRing_point (z ≫ coord x i)
  have hq : f.left p = (graph (coord x i)).left (z.left (IsLocalRing.closedPoint k)) :=
    slice_apply (coord x i) z _
  obtain ⟨B, hB, τ, hτ⟩ := exists_section_nhds (M := M) a.torsor.proj a.torsor.isPullback (f.left p)
  obtain ⟨B', hB', τ', hτ'⟩ :=
    exists_section_nhds (M := M) b.torsor.proj b.torsor.isPullback (f.left p)
  have : Nonempty B := ⟨⟨_, hB⟩⟩
  have : Nonempty B' := ⟨⟨_, hB'⟩⟩
  -- units on a smaller open subset form a group
  have hmul {O O₁ O₂ : (X ⊗ T).left.Opens} [Nonempty O] {F G : (X ⊗ T).left.functionFieldˣ}
      (h₁ : O ≤ O₁) (h₂ : O ≤ O₂) (hF : IsRationalUnit O₁ F) (hG : IsRationalUnit O₂ G) :
      IsRationalUnit O (F * G⁻¹) := isRationalUnit_iff_mem_range.2 (mul_mem
    (isRationalUnit_iff_mem_range.1 (IsRationalUnit.mono h₁ @hF))
    (inv_mem (isRationalUnit_iff_mem_range.1 (IsRationalUnit.mono h₂ @hG))))
  obtain ⟨φ, hφ, hφo⟩ := exists_pullbackOrder_eq a f hB hτ m
  obtain ⟨φ', hφ', hφo'⟩ := exists_pullbackOrder_eq b f hB' hτ' m
  obtain ⟨V, hV, hpV, t, ht, hU, hs⟩ := exists_prime_equation_of_disjoint hx (i := i)
    (O := B ⊓ B') (y := f.left p) ⟨hB, hB'⟩ ⟨_, hq.symm⟩
  have : Nonempty V := ⟨⟨_, hpV⟩⟩
  have := nonempty_inf V (offGraphs x)
  obtain ⟨W, hW, hWu⟩ := exists_isRationalUnit_of_pullbackOrder hpV t ht (hs z hpV) hU
    (map_genericPoint_mem hne.some.2) (φ := φ' * φ⁻¹)
    (F := ratTranslation (M := M) b.torsor.isPullback hτ' b.triv_proj (Multiplicative.ofAdd m) *
      (ratTranslation (M := M) a.torsor.isPullback hτ a.triv_proj (Multiplicative.ofAdd m))⁻¹)
    (hmul (inf_le_inf_right _ (hV.trans inf_le_right)) (inf_le_inf_right _ (hV.trans inf_le_left))
      (isRationalUnit_ratTranslation _ _ _ _) (isRationalUnit_ratTranslation _ _ _ _))
    (by rw [map_mul, map_inv, hφ, hφ'])
    (by
      rw [map_mul, map_inv, hφo, hφo']
      exact mul_inv_eq_one.2 (congrArg (fun c => Multiplicative.ofAdd (classOrder p c m)) h.symm))
  -- so they are units at the generic point of the graph, and near each of its points
  obtain ⟨t₀, rfl⟩ := hi
  let η : (X ⊗ T).left := (graph (coord x i)).left (genericPoint T.left)
  have hη (t : T.left) : η ⤳ (graph (coord x i)).left t :=
    (genericPoint_specializes t).map (graph (coord x i)).left.continuous
  obtain ⟨V', hV', hyV', t', ht', hU', -⟩ := exists_prime_equation_of_disjoint hx (i := i)
    (O := A ⊓ A') (y := (graph (coord x i)).left t₀) ⟨hyA, hyA'⟩ ⟨_, rfl⟩
  have hηV' : η ∈ V' := (hη t₀).mem_open V'.2 hyV'
  have hηV : η ∈ V := (hη _).mem_open V.2 (hq ▸ hpV)
  have hηW : η ∈ W := (hη _).mem_open W.2 (hq ▸ hW)
  have : Nonempty V' := ⟨⟨_, hyV'⟩⟩
  have := nonempty_inf V' (offGraphs x)
  refine exists_isRationalUnit_of_forall_exists (τ := fun _ : Unit => t') hyV' (fun _ => ht')
    (fun z hz => (hU' z hz).trans (forall_const _).symm)
    (hmul (inf_le_inf_right _ (hV'.trans inf_le_right)) (inf_le_inf_right _ (hV'.trans inf_le_left))
      (isRationalUnit_ratTranslation _ _ _ _) (isRationalUnit_ratTranslation _ _ _ _))
    fun _ => ⟨η, hηV', hη t₀, fun hu => mem_offGraphs.1 ((hU' η hηV').2 hu) i ⟨_, rfl⟩,
      fun j hj => (hj rfl).elim, V' ⊓ V ⊓ W, ⟨⟨hηV', hηV⟩, hηW⟩, ?_⟩
  have : Nonempty (V' ⊓ V ⊓ W : (X ⊗ T).left.Opens) := ⟨⟨η, ⟨hηV', hηV⟩, hηW⟩⟩
  have hsplit (u v w r : (X ⊗ T).left.functionFieldˣ) :
      u * v * (w * r)⁻¹ = u * w⁻¹ * (v * r⁻¹) := by rw [mul_inv, mul_mul_mul_comm]
  have heq := (congrArg₂ (fun u v => u * v⁻¹)
    (DFunLike.congr_fun (ratTranslation_mul (M := M) b.torsor.isPullback hσ' hτ' b.triv_proj)
      (Multiplicative.ofAdd m))
    (DFunLike.congr_fun (ratTranslation_mul (M := M) a.torsor.isPullback hσ hτ a.triv_proj)
      (Multiplicative.ofAdd m))).symm.trans (hsplit _ _ _ _)
  exact @fun _ => isRationalUnit_iff_mem_range.2 (Set.mem_of_eq_of_mem heq (mul_mem
    (isRationalUnit_iff_mem_range.1 (hmul (O := V' ⊓ V ⊓ W)
      (O₁ := A' ⊓ B') (O₂ := A ⊓ B) (fun z hz => ⟨(hV' hz.1.1).2, (hV hz.1.2).2⟩)
      (fun z hz => ⟨(hV' hz.1.1).1, (hV hz.1.2).1⟩)
      (isRationalUnit_ratTranslation _ hσ' hτ' _) (isRationalUnit_ratTranslation _ hσ hτ _)))
    (isRationalUnit_iff_mem_range.1 (IsRationalUnit.mono inf_le_right @hWu))))

end Family

end LanglandsSatake
