/-
The suspended tetrahedral graph, coloured by unit objects and semions.
-/
import Canon.Lemmas.DefectTQFT.AGS.ClassMonodromy
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Regions
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Polyhedron
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Regions
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight
import Canon.Lemmas.StringNet.VecGWord
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.VecG.FusionRules
import Canon.Lemmas.TensorCat.VecG.Modularization

/-!
# Semions on the suspended tetrahedral graph

In a category with a unit object and a semion of dimension `-1` the products of the dimensions over
the six regions of the suspended tetrahedral graph have both signs.  So their sum over the
admissible colourings stays below the sum of the weights, in which the 6j-symbols cancel the signs.

## Main results

* `FurtherNotions.SymbolWeight.fusionCoeff_le_one`: the category has no multiplicities.
* `FurtherNotions.SymbolWeight.nontrivial_multiplicitySpace_iff`: an odd number of semions has no
  vectors.
* `FurtherNotions.SymbolWeight.finsum_ne_eight`: the products of the dimensions do not add up to the
  sum of the weights.
-/

noncomputable section

namespace FurtherNotions.SymbolWeight

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory DefectTQFT
  FurtherTheory.ShadowFrames FurtherTheory.SuspendedTetrahedron SpineModels groupCohomology
  Geometry.SimplicialComplex.ShadowModels StatementNotions

/-- The semion category. -/
abbrev Semions : Type 1 := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)

/-- The degree of a class of simple objects. -/
abbrev degree (a : SimpleClass Semions) : Multiplicative (ZMod 2) :=
  VecG.classDeg ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) a

/-- The simple objects have no endomorphisms but scalars. -/
theorem isSimpleObject (X : Semions) (_ : Simple X) : IsSimpleObject ℂ X :=
  VecG.bijective_algebraMap_end_of_simple X

/-- The squares of the dimensions add up to `2`. -/
theorem premodularDim_signedTwist : premodularDim ℂ signedTwist = 2 := by
  rw [isModular_signedSemion.1.premodularDim_eq, premodularDimAux]
  refine (VecG.finsum_simpleClass_twist_trans_charAut VecG.semion signTwo fun _ d => d ^ 2).trans ?_
  have h : ∀ g, ((signTwo g : ℂˣ) : ℂ) ^ 2 = 1 := fun g => by
    rcases VecG.eq_one_or_eq_genTwo g with rfl | rfl <;> simp [signTwo, VecG.one_ne_genTwo]
  simp [h]

/-- The twists have square roots, the same for dual classes. -/
theorem exists_twistRoots : ∃ r : SimpleClass Semions → ℂ,
    (∀ a, r a ^ 2 = twistScalar ℂ signedTwist a.out) ∧ ∀ a, r (SimpleClass.dual ℂ a) = r a := by
  choose f hf using fun x : ℂ => IsAlgClosed.exists_pow_nat_eq x zero_lt_two
  exact ⟨fun a => f (twistScalar ℂ _ a.out), fun a => hf _,
    fun a => congrArg f (isModular_signedSemion.1.2.twistScalar_dual_out ℂ a)⟩

/-- A simple object occurs at most once in a product of two others. -/
theorem fusionCoeff_le_one {X Y Z : Semions} (hX : Simple X) (hY : Simple Y) (hZ : Simple Z) :
    fusionCoeff ℂ X Y Z ≤ 1 := by
  obtain ⟨-, -, -, h, h'⟩ := VecG.hasFusionRules_single (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle VecG.semion) Additive.toMul rfl
  obtain ⟨⟨a, ⟨i⟩⟩, ⟨b, ⟨i'⟩⟩, c, ⟨i''⟩⟩ := h X hX, h Y hY, h Z hZ
  rw [fusionCoeff_congr ℂ i i' i'', h']
  dsimp only
  split_ifs <;> simp

/-- Three legs have a vector other than zero exactly if their degrees have the product `1`. -/
theorem nontrivial_multiplicitySpace_iff {x y z : SimpleClass Semions × Bool} :
    Nontrivial (multiplicitySpace SimpleClass.out x y z) ↔
      degree x.1 * (degree y.1 * degree z.1) = 1 := by
  have key : ∀ x : SimpleClass Semions × Bool,
      Nonempty (legObj SimpleClass.out x ≅ VecG.single ℂ _ (degree x.1)) := fun x => by
    obtain ⟨a, b⟩ := x
    obtain ⟨e⟩ := VecG.nonempty_signed_out_iso_single b a
    rw [show (degree a)⁻¹ = degree a from ZMod.neg_eq_self_mod_two _, ite_self] at e
    cases b <;> exact ⟨e⟩
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := key x, key y, key z
  obtain ⟨d⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle VecG.semion) (degree y.1) (degree z.1)
  obtain ⟨d'⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle VecG.semion) (degree x.1) (degree y.1 * degree z.1)
  have e := Linear.homCongr ℂ (Iso.refl (𝟙_ Semions)) ((a ⊗ᵢ ((b ⊗ᵢ c) ≪≫ d)) ≪≫ d')
  rw [e.toEquiv.nontrivial_congr]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    obtain ⟨f, f', hf⟩ := h
    exact hf ((VecG.single_hom_eq_zero (Ne.symm hne) f).trans
      (VecG.single_hom_eq_zero (Ne.symm hne) f').symm)
  · rw [h]
    exact ⟨𝟙 (VecG.single ℂ _ 1), 0, id_nonzero _⟩

/-- The suspended tetrahedral graph has no circle edges: every singular edge has an apex. -/
theorem keepsSheets_suspendedGraph : KeepsSheets suspendedGraph := by
  refine ⟨fun _ _ => 0, fun w h => False.elim ?_⟩
  have hL := isListed_suspendedGraph
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := suspendedGraph.branches w) (by
    rw [h w .refl]; decide)
  obtain ⟨i, j, rfl, rfl, -⟩ := (hL.isSingularEdge_iff card_suspensionTriangles w x).1 hx
  have h1 := h _ .refl
  have h2 := h _ (.single hx)
  rw [ncard_branches hL] at h1 h2
  have h3 := (isSingularEdge_iff hL i j).1 hx
  clear h hx
  revert i j
  decide +kernel

/-- The colours of the triangles of the suspended graph are those of its six regions. -/
theorem faceColour_suspendedGraph {ι : Type*} (φ : Regions suspendedGraph.space → ι) (a : ι)
    {t : Finset (Fin 6)} (ht : t ∈ suspensionTriangles) :
    faceColour φ a (t.image corner) = φ (regionsEquiv.symm (edgeIndex t)) := by
  have ht' : t.image corner ∈ suspendedGraph.faces :=
    (isListed_suspendedGraph.image_mem_faces t).2 ⟨by revert t; decide, t, ht, subset_rfl⟩
  have h3 : (t.image corner).card = 3 := by
    rw [Finset.card_image_of_injective _ corner_injective, card_suspensionTriangles t ht]
  have h := SimpleComplex.centroid_mem_discPoints (finite_faces_realise _)
    isClosedPLSimplePolyhedron_suspendedGraph ht' h3
  rw [faceColour, dif_pos h, ← regionsEquiv_eq_edgeIndex ht (Y := ⟨_, _, h, rfl⟩) rfl,
    Equiv.symm_apply_apply]

/-- The three colours at an edge that has vectors have degrees with the product `1`. -/
theorem degree_mul_degree_apex {φ : Regions suspendedGraph.space → SimpleClass Semions}
    {a : SimpleClass Semions} {j : Fin 4} (h : Nontrivial (firstSpace SimpleClass.out
      (regionOrientation isListed_suspendedGraph) (mirrorFrame isListed_suspendedGraph)
      (faceColour φ a) (edge isListed_suspendedGraph (.inl j)))) :
    degree (φ (regionsEquiv.symm (pairIndex j (planarTarget j 0)))) *
      (degree (φ (regionsEquiv.symm (pairIndex j (planarTarget j 1)))) *
        degree (φ (regionsEquiv.symm (pairIndex j (planarTarget j 2))))) = 1 := by
  have h1 := nontrivial_multiplicitySpace_iff.1 h
  have h2 := fun l => germLeg_apex_zero isListed_suspendedGraph (col := faceColour φ a)
    (φ := fun i => φ (regionsEquiv.symm i)) (fun t ht => faceColour_suspendedGraph φ a ht) j l
  simp only [edge] at h1
  rwa [h2, h2, h2] at h1

/-- The six regions are discs. -/
theorem regionEuler_suspendedGraph (Y : Regions suspendedGraph.space) :
    regionEuler suspendedGraph Y.1 = 1 :=
  (finsum_subtype_eq_finsum_cond (f := fun s : Finset (Fin 6 → ℝ) => (-1 : ℤ) ^ (s.card + 1))
    _).trans ((finsum_faces_region (fun n => (-1 : ℤ) ^ (n + 1)) Y).trans (by norm_num))

/-- The dimension of an object of degree `g`. -/
def sign (g : Multiplicative (ZMod 2)) : ℤ :=
  if g = VecG.genTwo then -1 else 1

/-- The products of the dimensions of admissible colours, some of them left out, do not add up to
`8`, which is the sum of the weights. -/
theorem finsum_ne_eight {z : (Regions suspendedGraph.space → SimpleClass Semions) → ℂ}
    {a : SimpleClass Semions} (hz : ∀ φ, z φ = 0 ∨
      (∀ e, Nontrivial (firstSpace SimpleClass.out (regionOrientation isListed_suspendedGraph)
        (mirrorFrame isListed_suspendedGraph) (faceColour φ a) e)) ∧
      z φ = ∏ᶠ Y, ribbonScalarDim ℂ signedTwist (φ Y).out) : ∑ᶠ φ, z φ ≠ 8 := by
  let d := VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  let p := (regionsEquiv.arrowCongr d.symm).symm
  have h1 : ∀ x, z (p x) ≠ 0 → (∀ j : Fin 4, x (pairIndex j (planarTarget j 0)) *
      (x (pairIndex j (planarTarget j 1)) * x (pairIndex j (planarTarget j 2))) = 1) ∧
        z (p x) = (∏ i, sign (x i) : ℤ) := fun x hx => by
    obtain ⟨h, h'⟩ := (hz (p x)).resolve_left hx
    refine ⟨fun j => ?_, h'.trans ?_⟩
    · simpa [p, d, degree] using degree_mul_degree_apex (h (edge isListed_suspendedGraph (.inl j)))
    · rw [Int.cast_prod, ← finprod_eq_prod_of_fintype]
      refine finprod_eq_of_bijective _ regionsEquiv.bijective fun Y => ?_
      refine (VecG.ribbonScalarDim_twist_trans_charAut_out VecG.semion signTwo _).trans ?_
      change (((if x (regionsEquiv Y) = VecG.genTwo then -1 else 1 : ℂˣ)) : ℂ) = sign _
      unfold sign
      split_ifs <;> simp
  let w : (Fin 6 → Multiplicative (ZMod 2)) → ℤ := fun x => if z (p x) = 0 then 0 else
    ∏ i, sign (x i)
  have h2 : ∀ x, z (p x) = w x := fun x => by
    by_cases hx : z (p x) = 0
    · simp [w, hx]
    · simp only [w, if_neg hx, (h1 x hx).2]
  have h3 : ∑ x, w x ≤ 4 := by
    refine (Finset.sum_le_sum fun x _ => (?_ : w x ≤ if (∀ j : Fin 4,
      x (pairIndex j (planarTarget j 0)) * (x (pairIndex j (planarTarget j 1)) *
        x (pairIndex j (planarTarget j 2))) = 1) ∧ ∏ i, sign (x i) = 1 then 1 else 0)).trans
        (by decide +kernel)
    by_cases hx : z (p x) = 0
    · simp only [w, if_pos hx]
      split_ifs <;> simp
    · simp only [w, if_neg hx, (h1 x hx).1, implies_true, true_and]
      have : ∀ x : Fin 6 → Multiplicative (ZMod 2), ∏ i, sign (x i) ≤
        if ∏ i, sign (x i) = 1 then 1 else 0 := by decide +kernel
      exact this x
  rw [← finsum_comp_equiv p, finsum_eq_sum_of_fintype]
  simp only [h2]
  rw [← Int.cast_sum]
  intro h
  have : ∑ x, w x = 8 := by exact_mod_cast h
  omega

end FurtherNotions.SymbolWeight
