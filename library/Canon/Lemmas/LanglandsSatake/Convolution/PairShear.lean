import Canon.Lemmas.LanglandsSatake.Convolution.GraphPairDescent
import Canon.Lemmas.LanglandsSatake.Convolution.PairAction
import Canon.Lemmas.LanglandsSatake.Convolution.TorsorImage

/-!
# The graphs moving pairs of lattices

A graph `Γ` moves a pair of lattices `(V, V')` to `(Γ V, Γ V')`.  Beside the graph this is a closed
immersion, the shear of pairs.  Moving the graph by a jet before the shear is moving the pair by it.

## Main definitions

* `LanglandsSatake.graphActPair`: the map `(Γ, (V, V')) ↦ (Γ V, Γ V')`.
* `LanglandsSatake.graphLatticeTriple`: the map `(Γ, (V, V')) ↦ (Γ Λ₀, (Γ V, Γ V'))` to triples.
* `LanglandsSatake.latticePairShear`: the map `(Γ, (V, V')) ↦ (Γ, (Γ V, Γ V'))`.

## Main results

* `LanglandsSatake.isClosedImmersion_latticePairShear`
* `LanglandsSatake.map_rightJetAction_latticePairShear`: the shear and the jets.
* `LanglandsSatake.latticePairShear_mapSndVariety`: the shear and the second lattice.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

section Cartesian

variable {D : Type*} [Category* D] [HasFiniteProducts D] {W Y Y' V V' T J : D}

/-- Two maps out of products with one factor in common, side by side. -/
abbrev pairedAlong (α : W ⨯ Y ⟶ V) (β : W ⨯ Y' ⟶ V') : W ⨯ (Y ⨯ Y') ⟶ V ⨯ V' :=
  prod.lift (prod.map (𝟙 W) prod.fst ≫ α) (prod.map (𝟙 W) prod.snd ≫ β)

/-- The shear by an action along a map to the acting object. -/
abbrev actionShear (γ : T ⨯ J ⟶ T) (j : W ⟶ J) : W ⨯ T ⟶ W ⨯ T :=
  prod.lift prod.fst (prod.lift prod.snd (prod.fst ≫ j) ≫ γ)

/-- It is invertible when the action is invertible with the acting object. -/
theorem isIso_actionShear (γ : T ⨯ J ⟶ T) [IsIso (prod.lift γ prod.snd)] (j : W ⟶ J) :
    IsIso (actionShear γ j) := by
  have h : inv (prod.lift γ prod.snd) ≫ prod.snd = prod.snd := by
    rw [IsIso.inv_comp_eq, prod.lift_snd]
  have h' : inv (prod.lift γ prod.snd) ≫ γ = prod.fst := by
    rw [IsIso.inv_comp_eq, prod.lift_fst]
  let x : W ⨯ T ⟶ T ⨯ J := prod.lift prod.snd (prod.fst ≫ j)
  have key (β : T ⨯ J ⟶ T) (y : T ⨯ J ⟶ T ⨯ J) (hy : y ≫ prod.snd = prod.snd) :
      actionShear (y ≫ prod.fst) j ≫ actionShear β j = prod.lift prod.fst (x ≫ y ≫ β) := by
    have e : prod.lift prod.fst (x ≫ y ≫ prod.fst) ≫ x = x ≫ y := by
      apply Limits.prod.hom_ext <;> simp [x, hy, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
    apply Limits.prod.hom_ext
    · simp [prod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc, e, Category.assoc]
  have hx : prod.lift prod.fst (x ≫ prod.fst) = 𝟙 (W ⨯ T) := by
    apply Limits.prod.hom_ext <;> simp [x, prod.lift_fst]
  refine ⟨actionShear (inv (prod.lift γ prod.snd) ≫ prod.fst) j, ?_, ?_⟩
  · have := key (inv (prod.lift γ prod.snd) ≫ prod.fst) (prod.lift γ prod.snd) (prod.lift_snd _ _)
    rwa [prod.lift_fst, IsIso.hom_inv_id_assoc, hx] at this
  · rw [key γ _ h, h', hx]

/-- Two monomorphisms over one factor are one side by side. -/
theorem mono_pairedAlong (α : W ⨯ Y ⟶ V) (β : W ⨯ Y' ⟶ V') [Mono (prod.lift prod.fst α)]
    [Mono (prod.lift prod.fst β)] : Mono (prod.lift prod.fst (pairedAlong α β)) := by
  refine ⟨fun {X} f g h => ?_⟩
  have h₁ : f ≫ prod.fst = g ≫ prod.fst := by
    simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) h
  have h₂ : f ≫ prod.map (𝟙 W) prod.fst = g ≫ prod.map (𝟙 W) prod.fst := by
    rw [← cancel_mono (prod.lift prod.fst α)]
    apply Limits.prod.hom_ext
    · simpa [prod.lift_fst] using h₁
    · simpa only [Category.assoc, prod.lift_fst, prod.lift_snd, prod.lift_snd_assoc] using
        congrArg (· ≫ prod.snd ≫ prod.fst) h
  have h₃ : f ≫ prod.map (𝟙 W) prod.snd = g ≫ prod.map (𝟙 W) prod.snd := by
    rw [← cancel_mono (prod.lift prod.fst β)]
    apply Limits.prod.hom_ext
    · simpa [prod.lift_fst] using h₁
    · simpa only [Category.assoc, prod.lift_snd, prod.lift_snd_assoc] using
        congrArg (· ≫ prod.snd ≫ prod.snd) h
  apply Limits.prod.hom_ext h₁
  apply Limits.prod.hom_ext
  · simpa using congrArg (· ≫ prod.snd) h₂
  · simpa using congrArg (· ≫ prod.snd) h₃

/-- The shear by an action on both factors, followed by the first one. -/
@[reassoc]
theorem actionShear_pairedAction_fst (β : Y ⨯ J ⟶ Y) (β' : Y' ⨯ J ⟶ Y') (j : W ⟶ J) :
    actionShear (pairedAction β β') j ≫ prod.map (𝟙 W) prod.fst =
      prod.map (𝟙 W) prod.fst ≫ actionShear β j := by
  apply Limits.prod.hom_ext
  · simp [prod.lift_fst]
  · simp only [Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc, prod.lift_fst,
      prod.lift_map_assoc, prod.comp_lift_assoc, Category.comp_id, prod.map_fst_assoc,
      Category.id_comp]

/-- The shear by an action on both factors, followed by the second one. -/
@[reassoc]
theorem actionShear_pairedAction_snd (β : Y ⨯ J ⟶ Y) (β' : Y' ⨯ J ⟶ Y') (j : W ⟶ J) :
    actionShear (pairedAction β β') j ≫ prod.map (𝟙 W) prod.snd =
      prod.map (𝟙 W) prod.snd ≫ actionShear β' j := by
  apply Limits.prod.hom_ext
  · simp [prod.lift_fst]
  · simp only [Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc,
      prod.lift_map_assoc, prod.comp_lift_assoc, Category.comp_id, prod.map_fst_assoc,
      Category.id_comp]

end Cartesian

section Jets

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (b c : ℕ)

/-- The action of the graphs on pairs of lattices, `(Γ, (V, V')) ↦ (Γ V, Γ V')`. -/
abbrev graphActPair : graphAmbient ρ b c ⨯ pairAmbient ρ b ⟶ pairAmbient ρ c :=
  pairedAlong (graphAct ρ b c) (graphAct ρ b c)

/-- The **map to triples of lattices**: `(Γ, (V, V')) ↦ (Γ Λ₀, (Γ V, Γ V'))`. -/
def graphLatticeTriple :
    graphAmbient ρ b c ⨯ pairAmbient ρ b ⟶ ρ.latticeAmbient c k ⨯ pairAmbient ρ c :=
  prod.lift (prod.fst ≫ graphLattice ρ b c) (graphActPair ρ b c)

/-- **The shear of pairs of lattices by the graphs is a closed immersion.** -/
theorem isClosedImmersion_latticePairShear :
    IsClosedImmersion (prod.lift prod.fst (graphActPair ρ b c)).left := by
  have := mono_graphShear ρ b c
  have := mono_pairedAlong (graphAct ρ b c) (graphAct ρ b c)
  have : Mono (prod.lift prod.fst (graphActPair ρ b c)).left := Over.mono_left_of_mono _
  have hfst (n : ℕ) : IsProper (prod.fst : graphAmbient ρ b c ⨯ pairAmbient ρ n ⟶ _).left := by
    have := isProper_ambientPair ρ n n
    exact MorphismProperty.of_isPullback (P := @IsProper) (isPullback_prod_left _ _).flip
      inferInstance
  have := hfst b
  have := hfst c
  have : IsProper ((prod.lift prod.fst (graphActPair ρ b c)).left ≫
      (prod.fst : graphAmbient ρ b c ⨯ pairAmbient ρ c ⟶ _).left) := by
    rw [← Over.comp_left, prod.lift_fst]
    infer_instance
  have := IsProper.of_comp (prod.lift prod.fst (graphActPair ρ b c)).left
    (prod.fst : graphAmbient ρ b c ⨯ pairAmbient ρ c ⟶ _).left
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨this, inferInstance⟩

/-- Moving a graph by a jet and acting on pairs of lattices is acting on the pairs moved by the
jet. -/
theorem map_rightJetAction_graphActPair :
    prod.map (rightJetAction ρ b c) (𝟙 (pairAmbient ρ b)) ≫ graphActPair ρ b c =
      actionShear (pairJetAction ρ b) prod.snd ≫ prod.map prod.fst (𝟙 _) ≫
        graphActPair ρ b c := by
  have hsh : shearHom (prod.snd : graphAmbient ρ b c ⨯ affineJetScheme k H (2 * b) ⟶ _)
      (fun j => ρ.jetMatrix j b) (fun j => ρ.jetMatrix_rightInverse j b) =
        actionShear (latticeJetAction ρ b) prod.snd := by
    apply Limits.prod.hom_ext
    · rw [shearHom_jet_fst, prod.lift_fst]
    · rw [shearHom_jet_snd, prod.lift_snd, prod.comp_lift_assoc, prod.lift_snd_assoc, prod.lift_fst,
        Category.assoc]
  have h := map_rightJetAction_graphAct ρ b c
  rw [hsh] at h
  have hc {X X' T : Over (Spec (CommRingCat.of k))} (f : X ⟶ X')
      (p : pairAmbient ρ b ⟶ T) : prod.map f (𝟙 _) ≫ prod.map (𝟙 X') p =
        prod.map (𝟙 X) p ≫ prod.map f (𝟙 T) := by simp
  apply Limits.prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, ← Category.assoc, hc, Category.assoc, h, Category.assoc,
      Category.assoc, prod.lift_fst, ← Category.assoc (prod.map prod.fst _), hc, Category.assoc,
      actionShear_pairedAction_fst_assoc]
  · rw [Category.assoc, prod.lift_snd, ← Category.assoc, hc, Category.assoc, h, Category.assoc,
      Category.assoc, prod.lift_snd, ← Category.assoc (prod.map prod.fst _), hc, Category.assoc,
      actionShear_pairedAction_snd_assoc]

end Jets

section Shear

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {b c : ℕ} (hZ : smoothSeparated k (graphAmbient ρ b c))

/-- **The shear of pairs by the graphs** `(Γ, (V, V')) ↦ (Γ, (Γ V, Γ V'))`, as a map of
varieties. -/
def latticePairShear :
    prodVariety ⟨_, hZ⟩ (latticePairs ρ b) ⟶ prodVariety ⟨_, hZ⟩ (latticePairs ρ c) :=
  ObjectProperty.homMk (prod.lift prod.fst (graphActPair ρ b c))

/-- The shear of pairs by the jets is invertible. -/
theorem exists_jetPairShear [Algebra.Smooth k (JetAlgebra k H (2 * b))] :
    ∃ θ : prodVariety (prodVariety ⟨_, hZ⟩ (jetVariety k H b)) (latticePairs ρ b) ≅
        prodVariety (prodVariety ⟨_, hZ⟩ (jetVariety k H b)) (latticePairs ρ b),
      θ.hom.hom = actionShear (pairJetAction ρ b)
        (prod.snd : graphAmbient ρ b c ⨯ affineJetScheme k H (2 * b) ⟶ _) := by
  have := isIso_lift_latticeJetAction ρ b
  have := isIso_lift_pairedAction (latticeJetAction ρ b) (latticeJetAction ρ b)
  have := isIso_actionShear (pairJetAction ρ b)
    (prod.snd : graphAmbient ρ b c ⨯ affineJetScheme k H (2 * b) ⟶ _)
  let e := asIso (actionShear (pairJetAction ρ b)
    (prod.snd : graphAmbient ρ b c ⨯ affineJetScheme k H (2 * b) ⟶ _))
  exact ⟨ObjectProperty.isoMk _ e, rfl⟩

/-- Moving the graph by a jet before the shear of pairs is moving the pair by it. -/
theorem map_rightJetAction_latticePairShear [Algebra.Smooth k (JetAlgebra k H (2 * b))]
    {θ : prodVariety (prodVariety ⟨_, hZ⟩ (jetVariety k H b)) (latticePairs ρ b) ≅
      prodVariety (prodVariety ⟨_, hZ⟩ (jetVariety k H b)) (latticePairs ρ b)}
    (hθ : θ.hom.hom = actionShear (pairJetAction ρ b)
      (prod.snd : graphAmbient ρ b c ⨯ affineJetScheme k H (2 * b) ⟶ _)) :
    prodVarietyMap (A := prodVariety ⟨_, hZ⟩ (jetVariety k H b)) (B := ⟨_, hZ⟩)
        (ObjectProperty.homMk (rightJetAction ρ b c)) (latticePairs ρ b) ≫
          latticePairShear ρ hZ ≫ prodVarietySnd _ _ =
      θ.hom ≫ prodVarietyMap (prodVarietyFst _ _) (latticePairs ρ b) ≫
          latticePairShear ρ hZ ≫ prodVarietySnd _ _ := by
  have h : latticePairShear ρ hZ ≫ prodVarietySnd _ _ = ObjectProperty.homMk (graphActPair ρ b c) :=
    ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  rw [h]
  refine ObjectProperty.hom_ext _ ((map_rightJetAction_graphActPair ρ b c).trans ?_)
  rw [← hθ]
  rfl

/-- The shear of pairs followed by the second lattice. -/
theorem latticePairShear_mapSndVariety :
    latticePairShear ρ hZ ≫ mapSndVariety ⟨_, hZ⟩
        (ObjectProperty.homMk prod.snd : latticePairs ρ c ⟶ ambientVariety ρ c) =
      mapSndVariety ⟨_, hZ⟩
        (ObjectProperty.homMk prod.snd : latticePairs ρ b ⟶ ambientVariety ρ b) ≫
          graphShear ρ hZ := by
  refine ObjectProperty.hom_ext _ ?_
  change prod.lift prod.fst (graphActPair ρ b c) ≫ prod.map (𝟙 _) prod.snd =
    prod.map (𝟙 _) prod.snd ≫ prod.lift prod.fst (graphAct ρ b c)
  apply Limits.prod.hom_ext
  · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, Category.assoc,
      prod.lift_fst, prod.map_fst, Category.comp_id]
  · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, prod.lift_snd, Category.assoc,
      prod.lift_snd]

end Shear

end LanglandsSatake
