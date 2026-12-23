import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.LanglandsSatake.Convolution.GraphDimension
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.Convolution.PartBicone

/-!
# The parts of the relative dimensions of composites of products

For maps `g : X ⟶ Y` and `f : Y ⟶ Z` the pairs of relative dimensions that occur index a finite
decomposition of `X` into open and closed parts, over that of `Y` by the relative dimensions of
`f`, whose unions by total dimension are the parts of `g ≫ f`. So families of classes with the
degrees of these parts are those of the codimensions of the composite. The parts of products with
an identity are preimages, and along the compositions of graphs all the degrees are even.

## Main definitions

* `LanglandsSatake.compPart`, `LanglandsSatake.compPartOver`, `LanglandsSatake.compPartUnder`.

## Main results

* `LanglandsSatake.isClosed_compPart`, `LanglandsSatake.pairwise_disjoint_compPart`,
  `LanglandsSatake.iSup_compPart`
* `LanglandsSatake.compPart_inf_preimage_eq_bot`, `LanglandsSatake.preimage_part_eq_sup_compPart`,
  `LanglandsSatake.part_eq_sup_compPart`, `LanglandsSatake.codimensionLocus_comp_eq_sup`
* `LanglandsSatake.mem_codimensionClasses_comp_iff`
* `LanglandsSatake.even_of_relativeDimensionPart_graphComp_ne_bot` and its two products.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands TopologicalSpace DerivedGeometry
  LanglandsStatement

universe w u

namespace LanglandsSatake

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The relative dimensions of a map that occur. -/
abbrev PartIndex (f : X ⟶ Y) : Type :=
  {r : ℤ // relativeDimensionPart f r ≠ ⊥}

/-- Where the first map has relative dimension `p.1` and the second `p.2` at the image. -/
def compPart (g : X ⟶ Y) (f : Y ⟶ Z) (p : ℤ × ℤ) : X.left.Opens :=
  relativeDimensionPart g p.1 ⊓ g.left ⁻¹ᵁ relativeDimensionPart f p.2

/-- The pairs of relative dimensions that occur. -/
abbrev CompPartIndex (g : X ⟶ Y) (f : Y ⟶ Z) : Type :=
  {p : ℤ × ℤ // compPart g f p ≠ ⊥}

variable (g : X ⟶ Y) (f : Y ⟶ Z)

/-- The relative dimension of the second map on a part of a composite. -/
def compPartOver (p : CompPartIndex g f) : PartIndex f :=
  ⟨p.1.2, fun e => p.2 (eq_bot_iff.2 fun _ hx => (e.le hx.2).elim)⟩

/-- The relative dimension of the first map on a part of a composite. -/
def compPartUnder (p : CompPartIndex g f) : PartIndex g :=
  ⟨p.1.1, fun e => p.2 (eq_bot_iff.2 fun _ hx => e.le hx.1)⟩

variable [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

/-- On a quasi-compact scheme finitely many relative dimensions occur. -/
theorem finite_partIndex [CompactSpace X.left] : Finite (PartIndex g) :=
  (finite_relativeDimensionPart_ne_bot g).to_subtype

/-- Finitely many pairs of relative dimensions occur. -/
theorem finite_compPartIndex [CompactSpace X.left] [CompactSpace Y.left] :
    Finite (CompPartIndex g f) :=
  have := finite_partIndex g
  have := finite_partIndex f
  Finite.of_injective (fun p => (compPartUnder g f p, compPartOver g f p)) fun _ _ h =>
    Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h) (congrArg (fun t => t.2.1) h))

/-- The parts of a composite are closed. -/
theorem isClosed_compPart (p : ℤ × ℤ) : IsClosed (compPart g f p : Set X.left) :=
  (isClosed_relativeDimensionPart g p.1).inter
    ((isClosed_relativeDimensionPart f p.2).preimage g.left.continuous)

/-- The parts of a composite are disjoint. -/
theorem pairwise_disjoint_compPart :
    Pairwise fun p q : CompPartIndex g f => compPart g f p.1 ⊓ compPart g f q.1 = ⊥ := by
  refine fun p q hpq => eq_bot_iff.2 fun x ⟨hp, hq⟩ => ?_
  by_cases h : p.1.1 = q.1.1
  · have h' : p.1.2 ≠ q.1.2 := fun e => hpq (Subtype.ext (Prod.ext h e))
    exact ((pairwise_disjoint_relativeDimensionPart f h').le
      (show g.left x ∈ relativeDimensionPart f p.1.2 ⊓ relativeDimensionPart f q.1.2 from
        ⟨hp.2, hq.2⟩)).elim
  · exact (pairwise_disjoint_relativeDimensionPart g h).le ⟨hp.1, hq.1⟩

/-- Every point lies in a part of the composite. -/
theorem exists_mem_compPart (x : X.left) : ∃ p : CompPartIndex g f, x ∈ compPart g f p.1 := by
  obtain ⟨r, hr⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart g).ge (Opens.mem_top x))
  obtain ⟨s, hs⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge (Opens.mem_top (g.left x)))
  exact ⟨⟨(r, s), (Opens.ne_bot_iff_nonempty _).2 ⟨x, hr, hs⟩⟩, hr, hs⟩

/-- The parts of a composite cover. -/
theorem iSup_compPart : ⨆ p : CompPartIndex g f, compPart g f p.1 = ⊤ :=
  eq_top_iff.2 fun x _ => Opens.mem_iSup.2 (exists_mem_compPart g f x)

omit [Smooth X.hom] in
/-- A part of a composite misses the preimages of the other parts of the second map. -/
theorem compPart_inf_preimage_eq_bot {p : CompPartIndex g f} {i : PartIndex f}
    (h : compPartOver g f p ≠ i) :
    compPart g f p.1 ⊓ g.left ⁻¹ᵁ relativeDimensionPart f i.1 = ⊥ :=
  eq_bot_iff.2 fun x ⟨hp, hx⟩ =>
    ((pairwise_disjoint_relativeDimensionPart f fun e : p.1.2 = i.1 => h (Subtype.ext e)).le
      (show g.left x ∈ relativeDimensionPart f p.1.2 ⊓ relativeDimensionPart f i.1 from
        ⟨hp.2, hx⟩)).elim

variable [Fintype (CompPartIndex g f)]

omit [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [Fintype (CompPartIndex g f)] in
/-- A point lies in a finite union of parts when in one of them. -/
theorem mem_finset_sup_compPart {s : Finset (CompPartIndex g f)} {x : X.left} :
    x ∈ s.sup (fun p => compPart g f p.1) ↔ ∃ p ∈ s, x ∈ compPart g f p.1 := by
  simp only [Finset.sup_eq_iSup, Opens.mem_iSup, exists_prop]

/-- The preimage of a part of the second map is the union of the parts of the composite over it. -/
theorem preimage_part_eq_sup_compPart (i : PartIndex f) :
    g.left ⁻¹ᵁ relativeDimensionPart f i.1 =
      (Finset.univ.filter fun p => compPartOver g f p = i).sup fun p => compPart g f p.1 := by
  ext x
  simp only [SetLike.mem_coe, mem_finset_sup_compPart, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun hx => ?_, fun ⟨p, hpi, hp⟩ => hpi ▸ hp.2⟩
  obtain ⟨p, hp⟩ := exists_mem_compPart g f x
  refine ⟨p, by_contra fun h => ?_, hp⟩
  exact ((compPart_inf_preimage_eq_bot g f h).le ⟨hp, hx⟩).elim

/-- A part of the first map is the union of the parts of the composite in it. -/
theorem part_eq_sup_compPart (r : PartIndex g) :
    relativeDimensionPart g r.1 =
      (Finset.univ.filter fun p => compPartUnder g f p = r).sup fun p => compPart g f p.1 := by
  ext x
  simp only [SetLike.mem_coe, mem_finset_sup_compPart, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨fun hx => ?_, fun ⟨p, hpr, hp⟩ => hpr ▸ hp.1⟩
  obtain ⟨p, hp⟩ := exists_mem_compPart g f x
  refine ⟨p, by_contra fun h => ?_, hp⟩
  exact ((pairwise_disjoint_relativeDimensionPart g fun e : p.1.1 = r.1 => h (Subtype.ext e)).le
    (show x ∈ relativeDimensionPart g p.1.1 ⊓ relativeDimensionPart g r.1 from
      ⟨hp.1, hx⟩)).elim

/-- **The part of codimension `n` of a composite is the union of the parts whose degrees add up
to `n`.** -/
theorem codimensionLocus_comp_eq_sup (δ δ' n : ℕ) :
    codimensionLocus (g ≫ f) (δ' + δ) n =
      (Finset.univ.filter fun p : CompPartIndex g f =>
        (p.1.1 - δ') + ((compPartOver g f p).1 - δ) = (n : ℤ)).sup fun p => compPart g f p.1 := by
  rw [codimensionLocus_eq_relativeDimensionPart, relativeDimensionPart_comp]
  ext x
  simp only [SetLike.mem_coe, mem_finset_sup_compPart, Opens.mem_iSup, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hx⟩
    refine ⟨⟨(i, ((δ' + δ : ℕ) : ℤ) + n - i), (Opens.ne_bot_iff_nonempty _).2 ⟨x, hx⟩⟩, ?_, hx⟩
    simp only [compPartOver]
    push_cast
    ring
  · rintro ⟨p, hp, hx⟩
    simp only [compPartOver] at hp
    exact ⟨p.1.1, hx.1, by
      rw [show ((δ' + δ : ℕ) : ℤ) + n - p.1.1 = p.1.2 by push_cast; omega]; exact hx.2⟩

omit [Fintype (CompPartIndex g f)]

section Classes

variable [Fintype (CompPartIndex g f)]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {δ δ' : ℕ}

/-- **Families with the added degrees on the parts of a composite are the families of its
codimensions.** -/
theorem mem_codimensionClasses_comp_iff
    {x : ∀ n, Abelian.Ext ((transferBimodule (g ≫ f)).sheafTensorOnSheaves.obj M) N n} :
    x ∈ codimensionClasses (g ≫ f) (δ' + δ) M N ↔ x ∈ partsClasses
      (partBicone (fun p : CompPartIndex g f => isClosed_compPart g f p.1)
        (pairwise_disjoint_compPart g f) N)
      (fun p => (p.1.1 - δ') + ((compPartOver g f p).1 - δ))
      ((transferBimodule (g ≫ f)).sheafTensorOnSheaves.obj M) := by
  refine mem_codimensionClasses_iff_post.trans (Iff.trans (forall_congr' fun n => ?_)
    (mem_partsClasses_partBicone_iff _ _ (iSup_compPart g f) _).symm)
  rw [clopenProjection_congr (codimensionLocus_comp_eq_sup g f δ δ' n)
    (isClosed_codimensionLocus _ _ n)
    (isClosed_finset_sup_opens (fun p : CompPartIndex g f => isClosed_compPart g f p.1) _)]

end Classes

omit [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] in
/-- An open subscheme keeps the parts of relative dimension. -/
theorem preimage_relativeDimensionPart_le {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ X)
    [IsOpenImmersion j.left] (r : ℤ) :
    j.left ⁻¹ᵁ relativeDimensionPart g r ≤ relativeDimensionPart (j ≫ g) r := fun x hx => by
  obtain ⟨p, hp⟩ := Opens.mem_iSup.1 hx
  obtain ⟨hpr, h₁, h₂⟩ := Opens.mem_iSup.1 hp
  exact Opens.mem_iSup.2
    ⟨p, Opens.mem_iSup.2 ⟨hpr, preimage_dimensionLocus_le j p.1 h₁, h₂⟩⟩

omit [Smooth Z.hom] in
/-- The parts along a composite with an isomorphism are the preimages. -/
theorem relativeDimensionPart_iso_comp {V : Over (Spec (CommRingCat.of k))} [Smooth V.hom]
    (e : V ⟶ X) [IsOpenImmersion e.left] (r : ℤ) :
    relativeDimensionPart (e ≫ g) r = e.left ⁻¹ᵁ relativeDimensionPart g r := by
  refine le_antisymm (fun x hx => ?_) (preimage_relativeDimensionPart_le g e r)
  obtain ⟨s, hs⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart g).ge (Opens.mem_top (e.left x)))
  by_contra h
  have hsr : s ≠ r := fun e' => h (e' ▸ hs)
  exact ((pairwise_disjoint_relativeDimensionPart (e ≫ g) hsr).le
    ⟨preimage_relativeDimensionPart_le g e s hs, hx⟩).elim

omit [Smooth Z.hom] in
/-- The relative dimensions of a product with an identity on the right occur for the map. -/
theorem relativeDimensionPart_ne_bot_of_prod_map_id {U : Over (Spec (CommRingCat.of k))}
    [Smooth U.hom] {r : ℤ} (h : relativeDimensionPart (prod.map g (𝟙 U)) r ≠ ⊥) :
    relativeDimensionPart g r ≠ ⊥ := by
  rw [relativeDimensionPart_prod_map_id] at h
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 h
  exact (Opens.ne_bot_iff_nonempty _).2 ⟨_, hx⟩

omit [Smooth Z.hom] in
/-- The relative dimensions of a product with an identity on the left occur for the map. -/
theorem relativeDimensionPart_ne_bot_of_prod_map_id_left {U : Over (Spec (CommRingCat.of k))}
    [Smooth U.hom] {r : ℤ} (h : relativeDimensionPart (prod.map (𝟙 U) g) r ≠ ⊥) :
    relativeDimensionPart g r ≠ ⊥ := by
  rw [relativeDimensionPart_prod_map_id_left] at h
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 h
  exact (Opens.ne_bot_iff_nonempty _).2 ⟨_, hx⟩

section Graphs

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

omit [HopfAlgebra k H] in
/-- A product of quasi-compact schemes over the field is a compact space. -/
theorem compactSpace_prod (V W : Over (Spec (CommRingCat.of k))) [QuasiCompact V.hom]
    [QuasiCompact W.hom] : CompactSpace (V ⨯ W).left := by
  have h := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @QuasiCompact.{u}
  have : QuasiCompact (V ⨯ W).hom :=
    ObjectProperty.prop_prod (MorphismProperty.overObj @QuasiCompact.{u}) V W ‹_› ‹_›
  exact compactSpace_of_quasiCompact _

/-- **The relative dimensions of the composition of graphs are even.** -/
theorem even_of_relativeDimensionPart_graphComp_ne_bot (a b c : ℕ) {r : ℤ}
    (h : relativeDimensionPart (graphComp ρ a b c) r ≠ ⊥) : Even r := by
  have hsm := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  have := smooth_graphComp ρ a b c
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 h
  obtain ⟨p, hp⟩ := Opens.mem_iSup.1 hx
  obtain ⟨hpr, hxp⟩ := Opens.mem_iSup.1 hp
  have h2 := even_relativeDimension_graphComp ρ a b c hxp
  rw [← hpr, ← Int.natCast_sub (le_of_mem_dimensionPairLocus _ hxp)]
  exact Int.even_coe_nat _ |>.2 h2

/-- The relative dimensions of the composition of graphs with a further graph on the right are
even. -/
theorem even_of_relativeDimensionPart_graphComp_map_id_ne_bot (a b c : ℕ)
    {U : Over (Spec (CommRingCat.of k))} [Smooth U.hom] {r : ℤ}
    (h : relativeDimensionPart (prod.map (graphComp ρ a b c) (𝟙 U)) r ≠ ⊥) : Even r :=
  have := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  have := smooth_graphAmbient ρ a c
  even_of_relativeDimensionPart_graphComp_ne_bot ρ a b c
    (relativeDimensionPart_ne_bot_of_prod_map_id (graphComp ρ a b c) h)

/-- The relative dimensions of the composition of graphs with a further graph on the left, after
an isomorphism, are even. -/
theorem even_of_relativeDimensionPart_iso_id_map_graphComp_ne_bot (a b c : ℕ)
    {U V : Over (Spec (CommRingCat.of k))} [Smooth U.hom] [Smooth V.hom]
    (e : V ⟶ U ⨯ (graphAmbient ρ b c ⨯ graphAmbient ρ a b)) [IsOpenImmersion e.left] {r : ℤ}
    (h : relativeDimensionPart (e ≫ prod.map (𝟙 U) (graphComp ρ a b c)) r ≠ ⊥) : Even r := by
  have hP := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  have := smooth_graphAmbient ρ a c
  have := smooth_prod_hom (X := U) (Y := graphAmbient ρ b c ⨯ graphAmbient ρ a b) ‹_› hP
  have := smooth_prod_hom (X := U) (Y := graphAmbient ρ a c) ‹_› ‹_›
  rw [relativeDimensionPart_iso_comp] at h
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 h
  exact even_of_relativeDimensionPart_graphComp_ne_bot ρ a b c
    (relativeDimensionPart_ne_bot_of_prod_map_id_left (graphComp ρ a b c)
      ((Opens.ne_bot_iff_nonempty _).2 ⟨_, hx⟩))

variable (k H) in
/-- The dimension of the jets of even order is even. -/
theorem even_jetsDimension (m : ℕ) : Even (jetsDimension k H (2 * m) : ℤ) :=
  (Int.even_coe_nat _).2 ⟨m * Module.finrank H (Ω[H⁄k]), by unfold jetsDimension; ring⟩

/-- The degrees of the classes along the composition of graphs are even. -/
theorem even_partIndex_graphComp (a b c m : ℕ) (r : PartIndex (graphComp ρ a b c)) :
    Even (r.1 - jetsDimension k H (2 * m)) :=
  (even_of_relativeDimensionPart_graphComp_ne_bot ρ a b c r.2).sub (even_jetsDimension k H m)

end Graphs

end LanglandsSatake

end
