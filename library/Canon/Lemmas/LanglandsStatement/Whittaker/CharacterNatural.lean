import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterClass
import Canon.ClassicalLanglands.AssociatedDeRham

/-!
# The classes of a point are natural

A morphism of points over `R → R'` pulls crossed functions back to crossed functions and `s` to its
image, so it carries the class of a point to that of the other.

## Main results

* `LanglandsStatement.pullHom`: functions pulled back along a morphism of points.
* `LanglandsStatement.HasClass.map`: the classes are natural.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra BunUnipotent.Cospan
open scoped TensorProduct MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {G : Type u} [CommRing G] [HopfAlgebra k G]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k))) Y}
  {E' : SchemeTorsor ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k))) Y'}
  {g : Y' ⟶ Y}

/-- A map of torsors pulls crossed functions back to crossed functions. -/
theorem IsCrossed.totalPullback (m : MapOver g E' E) {ξ a : G} {U : Y.left.Opens}
    {f : totalSections Y.hom E.proj.left U} (hf : E.IsCrossed ξ a U f) :
    E'.IsCrossed ξ a (g.left ⁻¹ᵁ U) (ClassicalLanglands.totalPullback Y.hom Y'.hom E.proj.left
      E'.proj.left g.left (Over.w g) m.hom.left (congrArg CommaMorphism.left m.isPullback.w)
      U f) := by
  have hq : m.hom.left ≫ E.proj.left = E'.proj.left ≫ g.left :=
    congrArg CommaMorphism.left m.isPullback.w
  unfold IsCrossed at *
  rw [projMap_totalPullback, actMap_totalPullback (hα := E.schemeAct_proj)
      (hequiv := schemeAct_comp_mapOver m),
    groupMap_productPullback Y.hom Y'.hom E.proj.left E'.proj.left g.left (Over.w g) m.hom.left hq,
    groupMap_productPullback Y.hom Y'.hom E.proj.left E'.proj.left g.left (Over.w g) m.hom.left hq,
    ← map_mul, ← map_add, hf]

end AlgebraicGeometry.SchemeTorsor

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} {A A' : BunUnipotentPoint P C F} (m : A ⟶ A')

/-- A morphism of points lies over the change of algebras. -/
theorem hom_left_proj : m.borel.torsor.hom.left ≫ A.borel.torsor.proj.left =
    A'.borel.torsor.proj.left ≫ (C ◁ affineMap m.borel.map).left :=
  congrArg CommaMorphism.left m.borel.torsor.isPullback.w

/-- The inverse images of an open of the curve correspond. -/
theorem preimageOpen_le_preimage (U : C.left.Opens) :
    preimageOpen A' U ≤ (C ◁ affineMap m.borel.map).left ⁻¹ᵁ preimageOpen A U := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerLeft_fst]

/-- Functions on the bundle pulled back along a morphism of points. -/
def pullHom (U : C.left.Opens) : borelFunctions A U →ₐ[k] borelFunctions A' U :=
  overMap m.borel.torsor.hom.left
    (by
      rw [← Category.assoc, hom_left_proj, Category.assoc,
        show (C ◁ affineMap m.borel.map).left ≫ (C ⊗ affineBase A.borel.algebra).hom =
          (C ⊗ affineBase A'.borel.algebra).hom from Over.w _])
    (by
      rw [← Scheme.Hom.comp_preimage m.borel.torsor.hom.left, hom_left_proj,
        Scheme.Hom.comp_preimage]
      exact fun x hx ↦ preimageOpen_le_preimage m U hx)

/-- Pulling back commutes with restriction. -/
theorem pullHom_totalRes {U V : C.left.Opens} (h : V ≤ U) (f : borelFunctions A U) :
    pullHom m V (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A h) f) =
      totalRes _ A'.borel.torsor.proj.left (preimageOpen_mono A' h) (pullHom m U f) :=
  overMap_square (z'' := A'.borel.torsor.proj.left ≫ (C ⊗ _).hom) _ _ _ _ _ _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) _ _ _ _ f

/-- Functions on `F` pull back to functions on `F`. -/
theorem pullHom_pullFixed (U : C.left.Opens) (x : totalSections C.hom F.proj.left U) :
    pullHom m U (pullFixed A U x) = pullFixed A' U x :=
  (overMap_comp _ _ _ _ _ _ x).trans
    (overMap_congr (congrArg CommaMorphism.left m.hom_toFixed) _ _ _ _ x)

/-- The scalars change by the map of algebras. -/
theorem pullHom_scalarFunctions (U : C.left.Opens) (s : A.borel.algebra) :
    pullHom m U (scalarFunctions A U s) = scalarFunctions A' U (m.borel.map.hom s) := by
  have w : m.borel.torsor.hom.left ≫
      (A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra)).left =
      (A'.borel.torsor.proj ≫ snd C (affineBase A'.borel.algebra)).left ≫
        Spec.map (CommRingCat.ofHom m.borel.map.hom.toRingHom) := by
    have h : m.borel.torsor.hom ≫ A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra) =
        (A'.borel.torsor.proj ≫ snd C (affineBase A'.borel.algebra)) ≫ affineMap m.borel.map := by
      rw [← Category.assoc, m.borel.torsor.isPullback.w, Category.assoc, Category.assoc,
        whiskerLeft_snd]
    exact congrArg CommaMorphism.left h
  refine (overMap_comp (A.borel.torsor.proj ≫ snd C (affineBase A.borel.algebra)).left
    ((Over.w _).trans (Over.w A.borel.torsor.proj).symm) _ _ le_top _
    (toSpecSections A.borel.algebra s)).trans ?_
  refine (overMap_congr w _ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Over.w (affineMap m.borel.map))).trans
      ((Over.w _).trans (Over.w A'.borel.torsor.proj).symm))) _ le_top _).trans ?_
  refine (overMap_comp (Spec.map (CommRingCat.ofHom m.borel.map.hom.toRingHom))
    (Over.w (affineMap m.borel.map))
    (A'.borel.torsor.proj ≫ snd C (affineBase A'.borel.algebra)).left
    ((Over.w _).trans (Over.w A'.borel.torsor.proj).symm) le_rfl le_top
    (toSpecSections A.borel.algebra s)).symm.trans ?_
  exact congrArg _ (toSpecSections_map m.borel.map.hom (Over.w (affineMap m.borel.map)) s)

/-- Crossed functions pull back to crossed functions. -/
theorem isCrossed_pullHom {ξ a : H ⧸ P.borel} {U : C.left.Opens} {f : borelFunctions A U}
    (hf : A.borel.torsor.IsCrossed ξ a (preimageOpen A U) f) :
    A'.borel.torsor.IsCrossed ξ a (preimageOpen A' U) (pullHom m U f) := by
  refine (congrArg (A'.borel.torsor.IsCrossed ξ a (preimageOpen A' U)) ?_).mp
    ((hf.totalPullback m.borel.torsor).res (preimageOpen_le_preimage m U))
  exact (overMap_comp _ _ _ _ _ _ f).trans (overMap_congr (Category.id_comp _) _ _ _ _ f)

/-- **The classes are natural.** -/
theorem HasClass.map {α : X} {ξ a : H ⧸ P.borel} {U₀ U₁ : C.left.Opens}
    {c : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)} {s : A.borel.algebra}
    (hs : HasClass ξ a U₀ U₁ c A s) : HasClass ξ a U₀ U₁ c A' (m.borel.map.hom s) := by
  obtain ⟨f₀, f₁, hf₀, hf₁, hf⟩ := hs
  refine ⟨pullHom m U₀ f₀, pullHom m U₁ f₁, isCrossed_pullHom m hf₀, isCrossed_pullHom m hf₁, ?_⟩
  rw [← pullHom_totalRes m (inf_le_left : U₀ ⊓ U₁ ≤ U₀),
    ← pullHom_totalRes m (inf_le_right : U₀ ⊓ U₁ ≤ U₁), ← map_sub, hf, map_mul,
    pullHom_scalarFunctions,
    pullHom_pullFixed]

end LanglandsStatement
