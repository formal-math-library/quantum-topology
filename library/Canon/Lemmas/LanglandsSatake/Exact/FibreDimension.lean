/-
The fibres of convolution in the lattice ambient varieties.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Assembly.SchubertInput
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Fibre
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.LanglandsStatement.Satake.CellDimension
import Mathlib.Topology.NoetherianSpace

/-!
# The fibres of convolution in the lattice ambient varieties

For a loop `γ` the classes `g` with `g` in `Gr^l` and `g⁻¹ γ` in `Gr^m` form a locally closed set of
points of the affine Grassmannian, homeomorphic to the fibre of convolution over the class of `γ`.
Inside the lattice ambient of a level they are the closed points of a locally closed set, of
dimension at most `⟨ρ, l + m - ν⟩` when `γ` lies over `Gr^ν`.

## Main results

* `LanglandsSatake.topologicalKrullDim_closure_le`: a locally closed set and its closure.
* `LanglandsSatake.topologicalKrullDim_twistedFst_image`: the fibre and its first projection.
* `LanglandsSatake.isLocallyClosed_convolutionFibre`: it is locally closed.
* `LanglandsSatake.exists_fibre_piece`: the piece in the ambient with its dimension.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace
open LanglandsStatement (MatrixRealisation jacobsonSpace_latticeAmbient)

universe u

namespace LanglandsSatake

/-- In a noetherian scheme of finite type over a field the closure of a locally closed set has no
larger dimension than the set. -/
theorem topologicalKrullDim_closure_le {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [NoetherianSpace Y] {W : Set Y}
    (hW : IsLocallyClosed W) : topologicalKrullDim ↥(closure W) ≤ topologicalKrullDim ↥W := by
  obtain ⟨U, E, hU, hE, rfl⟩ := hW
  refine topologicalKrullDim_le_of_forall_irreducibleComponents fun C hC => ?_
  have hcl : IsClosedEmbedding (Subtype.val : ↥(closure (U ∩ E)) → Y) :=
    isClosed_closure.isClosedEmbedding_subtypeVal
  have hCi : IsIrreducible (Subtype.val '' C) :=
    hC.1.image _ continuous_subtype_val.continuousOn
  have hCc : IsClosed (Subtype.val '' C) :=
    hcl.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC)
  have hne : (Subtype.val '' C ∩ U).Nonempty := by
    by_contra hcon
    have hfin := (NoetherianSpace.finite_irreducibleComponents
      (α := ↥(closure (U ∩ E)))).subset (Set.sdiff_subset (t := {C}))
    have hrest : closure (U ∩ E) ⊆
        Subtype.val '' ⋃₀ (irreducibleComponents ↥(closure (U ∩ E)) \ {C}) := by
      refine closure_minimal (fun x hx => ?_)
        (hcl.isClosedMap _ (hfin.isClosed_biUnion (f := id)
          (fun D hD => isClosed_of_mem_irreducibleComponents D hD.1) |> fun h => by
            simpa [Set.sUnion_eq_biUnion] using h))
      refine ⟨⟨x, subset_closure hx⟩, ⟨irreducibleComponent _,
        ⟨irreducibleComponent_mem_irreducibleComponents _, fun he => hcon ⟨x, ?_, hx.1⟩⟩,
        mem_irreducibleComponent⟩, rfl⟩
      exact ⟨⟨x, subset_closure hx⟩, (Set.mem_singleton_iff.1 he) ▸ mem_irreducibleComponent, rfl⟩
    have hsub : C ⊆ ⋃₀ (irreducibleComponents ↥(closure (U ∩ E)) \ {C}) := fun z _ => by
      obtain ⟨w, hw, he⟩ := hrest z.2
      exact Subtype.ext he ▸ hw
    obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.1 hC.1 hfin.toFinset
      (fun D hD => isClosed_of_mem_irreducibleComponents D (hfin.mem_toFinset.1 hD).1)
      (by simpa using hsub)
    obtain ⟨hD, hDC⟩ := hfin.mem_toFinset.1 hD
    exact hDC ((hC.2 hD.1 hCD).antisymm hCD)
  calc topologicalKrullDim ↥C = topologicalKrullDim ↥(Subtype.val '' C) :=
        ((IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph.topologicalKrullDim_eq)
    _ ≤ topologicalKrullDim ↥(Subtype.val '' C ∩ U) :=
        AlgebraicGeometry.topologicalKrullDim_le_inter_of_isOpen f hCc hCi hU hne
    _ ≤ topologicalKrullDim ↥(U ∩ E) := by
        refine topologicalKrullDim_mono fun x hx => ⟨hx.2, ?_⟩
        obtain ⟨z, -, rfl⟩ := hx.1
        exact closure_minimal Set.inter_subset_right hE z.2

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- The first projections of the fibre over the class of `γ` of convolution on two orbits are the
classes of the `g` in the first orbit with `g⁻¹ γ` in the second. -/
theorem twistedFst_image_fibre (l m : X →+ ℤ) (γ : LoopGroup k H k) :
    (twistedFst k H).app (CommAlgCat.of k k) '' (twistedPoints k H (P.arcOrbit l) (P.arcOrbit m) ∩
        (convolutionMul k H).app (CommAlgCat.of k k) ⁻¹'
          {loopQuotientPoint k H (CommAlgCat.of k k) γ}) =
      loopQuotientPoint k H (CommAlgCat.of k k) ''
        {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
          loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m} := by
  rw [P.twistedPoints_arcOrbit]
  ext c
  constructor
  · rintro ⟨_, ⟨⟨g, x, hg, hx, rfl⟩, he⟩, rfl⟩
    rw [Set.mem_preimage, convolutionMul_point, Set.mem_singleton_iff] at he
    refine ⟨g, ⟨hg, ?_⟩, (twistedFst_point k H (CommAlgCat.of k k) g x).symm⟩
    have h : loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) =
        loopQuotientPoint k H (CommAlgCat.of k k) x := by
      rw [eq_comm, loopQuotientPoint_ground_eq_iff, ← mul_assoc, ← mul_inv_rev]
      exact loopQuotientPoint_ground_eq_iff.1 he
    rw [h]
    exact hx
  · rintro ⟨g, ⟨hg, hγ⟩, rfl⟩
    exact ⟨twistedSquarePoint k H (CommAlgCat.of k k) g (g⁻¹ * γ), ⟨⟨g, _, hg, hγ, rfl⟩, by
      rw [Set.mem_preimage, convolutionMul_point, mul_inv_cancel_left, Set.mem_singleton_iff]⟩,
      twistedFst_point k H (CommAlgCat.of k k) g _⟩

omit [IsAlgClosed k] in
/-- A fibre of convolution has the dimension of its first projection. -/
theorem topologicalKrullDim_twistedFst_image (y : (loopQuotient k H).obj (CommAlgCat.of k k))
    {s : Set ((twistedSquare k H).obj (CommAlgCat.of k k))}
    (hs : ∀ p ∈ s, (convolutionMul k H).app (CommAlgCat.of k k) p = y) :
    topologicalKrullDim ((twistedFst k H).app (CommAlgCat.of k k) '' s) =
      topologicalKrullDim s := by
  have hf : IsEmbedding fun p : s => (twistedFst k H).app (CommAlgCat.of k k) p.1 :=
    ⟨isInducing_twistedFst y hs, fun p q h =>
      Subtype.ext (twistedSquare_ext h ((hs _ p.2).trans (hs _ q.2).symm))⟩
  have himage : Set.range (fun p : s => (twistedFst k H).app (CommAlgCat.of k k) p.1) =
      (twistedFst k H).app (CommAlgCat.of k k) '' s := (Set.image_eq_range _ s).symm
  rw [← himage]
  exact (IsHomeomorph.topologicalKrullDim_eq _ hf.toHomeomorph.isHomeomorph).symm

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
include hG

/-- **Semismallness on classes.** Over a point of `Gr^ν` the classes of the `g` in `Gr^l` with
`g⁻¹ γ` in `Gr^m` are none or have dimension at most `⟨ρ, l + m - ν⟩`. -/
theorem exists_dimension_convolutionFibre {l m ν : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hν : P.IsDominant ν) {γ : LoopGroup k H k}
    (hγ : loopQuotientPoint k H (CommAlgCat.of k k) γ ∈ P.arcOrbit ν)
    (hne : ∃ g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
      loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m) :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (l + m - ν) P.twoRho ∧
      topologicalKrullDim ↥(loopQuotientPoint k H (CommAlgCat.of k k) ''
        {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
          loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m}) ≤ d := by
  obtain ⟨g, hg⟩ := hne
  have hmem := twistedFst_image_fibre P l m γ
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := P.exists_latticeModel hG
  rcases (P.isStratifiedSemismall_of_schubert hG
    (fun m hm => ⟨HopfAlgebra.BorelTorus.exists_schubertVariety_arcOrbit hev htor hsurj hpos V
      hgen hμ hm, P.closure_arcOrbit_eq hG hm⟩)
    (fun l => ⟨P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hG l,
      HopfAlgebra.BorelTorus.closure_semiInfiniteOrbit hev htor hlpos hrad hsurj hbrd hpos V hgen
        hμ l⟩)
    fun l m hm => P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2 l m ν hl hm hν
    _ hγ with h | ⟨d, hd, hle⟩
  · rw [h, Set.image_empty] at hmem
    exact absurd (hmem ▸ Set.mem_image_of_mem (loopQuotientPoint k H (CommAlgCat.of k k)) hg)
      (Set.notMem_empty _)
  · refine ⟨d, hle, le_of_eq ?_⟩
    rw [← hmem, topologicalKrullDim_twistedFst_image _ fun p hp => hp.2]
    exact hd

/-- The orbit of a dominant cocharacter is locally closed. -/
theorem isLocallyClosed_arcOrbit {m : X →+ ℤ} (hm : P.IsDominant m) :
    IsLocallyClosed (P.arcOrbit m) := by
  refine isLocallyClosed_iff_isOpen_coborder.2 ?_
  rw [coborder, isOpen_compl_iff]
  exact LanglandsStatement.MatrixRealisation.isClosed_closure_diff_arcOrbit hG P hm

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hG in
/-- The inverse of a loop over `Gr^m` lies over the orbit of `t^-m`. -/
theorem mem_arcOrbit_neg_iff {m : X →+ ℤ} {g : LoopGroup k H k} :
    loopQuotientPoint k H (CommAlgCat.of k k) g⁻¹ ∈ P.arcOrbit (-m) ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit m := by
  obtain ⟨τ, hτ⟩ := P.exists_translationHom
  have hneg : ∀ n : X →+ ℤ, P.loopPoint (-n) = (P.loopPoint n)⁻¹ := fun n => by
    rw [← hτ, ← hτ, ofAdd_neg, map_inv]
  suffices H₁ : ∀ (n : X →+ ℤ) (g : LoopGroup k H k),
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit n →
        loopQuotientPoint k H (CommAlgCat.of k k) g⁻¹ ∈ P.arcOrbit (-n) from
    ⟨fun h => by simpa using H₁ (-m) g⁻¹ h, H₁ m g⟩
  rintro n g ⟨a, ha⟩
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
  refine ⟨b⁻¹, loopQuotientPoint_ground_eq_iff.2 ⟨a⁻¹, ?_⟩⟩
  rw [hneg, map_inv, map_inv, hb]
  group

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hG in
/-- An orbit is the orbit of each translation in it. -/
theorem arcOrbit_eq_of_mem {m n : X →+ ℤ} (h : P.grassmannianPoint n ∈ P.arcOrbit m) :
    P.arcOrbit n = P.arcOrbit m := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 hc
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a * c, loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩⟩
    rw [hb, map_mul]
    group
  · rintro ⟨a, rfl⟩
    refine ⟨a * c⁻¹, loopQuotientPoint_ground_eq_iff.2 ⟨b⁻¹, ?_⟩⟩
    rw [map_inv, hb, map_mul, map_inv]
    group

/-- The classes of the `g` in `Gr^l` with `g⁻¹ γ` in `Gr^m` form a locally closed set. -/
theorem isLocallyClosed_convolutionFibre {l m : X →+ ℤ} (hl : P.IsDominant l) (γ : LoopGroup k H k) :
    IsLocallyClosed (loopQuotientPoint k H (CommAlgCat.of k k) ''
      {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
        loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m}) := by
  obtain ⟨f, hf, hf'⟩ := exists_homeomorph_loopQuotient_translation k H γ⁻¹
  obtain ⟨n, ⟨hn, hnm⟩, -⟩ := P.existsUnique_mem_arcOrbit hG (P.grassmannianPoint (-m))
  convert (isLocallyClosed_arcOrbit P hG hl).inter
    ((isLocallyClosed_arcOrbit P hG hn).preimage hf.continuous) using 1
  rw [← arcOrbit_eq_of_mem P hnm]
  ext c
  constructor
  · rintro ⟨g, ⟨hg, hγ⟩, rfl⟩
    refine ⟨hg, ?_⟩
    rw [Set.mem_preimage, hf', ← mem_arcOrbit_neg_iff P (m := -m), neg_neg, mul_inv_rev, inv_inv]
    exact hγ
  · rintro ⟨hc, hc'⟩
    obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective c
    rw [Set.mem_preimage, hf', ← mem_arcOrbit_neg_iff P (m := -m), neg_neg, mul_inv_rev,
      inv_inv] at hc'
    exact ⟨g, ⟨hc, hc'⟩, rfl⟩

variable (ρ : MatrixRealisation k H) {N : ℕ}

include P

/-- The closed points of the ambient over a set of classes are, with their topology, a subspace of
the set, by the class of a loop at the point. -/
theorem exists_isInducing_levelPoints (s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))) :
    ∃ f : ↥(ρ.levelPoints N s) → ↥s, IsInducing f ∧ ∀ x g, ρ.IsBounded N g →
      ρ.loopClosedPoint N g = x.1 → (f x).1 = loopQuotientPoint k H (CommAlgCat.of k k) g := by
  choose g hg hgx using fun x : ↥(ρ.levelPoints N s) => x.2
  refine ⟨fun x => ⟨_, (hg x).2⟩, ?_, fun x g' hg' he =>
    (ρ.loopClosedPoint_eq_iff_class hG P (hg x).1 hg').1 ((hgx x).trans he.symm)⟩
  refine (IsInducing.subtypeVal.of_comp_iff).1 ((isInducing_iff _).2
    (TopologicalSpace.ext_iff_isClosed.2 fun C => ?_))
  rw [isClosed_induced_iff, isClosed_induced_iff]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨_, ρ.isClosed_image_loopClosedPoint_mem hG P (N := N) hZ, Set.ext fun x => ?_⟩
    refine ⟨fun ⟨g', ⟨hg', hmem⟩, he⟩ => ?_,
      fun hx => ⟨g x, ⟨(hg x).1, by rw [hgx]; exact hx⟩, rfl⟩⟩
    rw [Set.mem_preimage, ← hgx x,
      ← (ρ.loopClosedPoint_eq_iff_class hG P hg' (hg x).1).2 he]
    exact hmem
  · rintro ⟨t, ht, rfl⟩
    refine ⟨closure (ρ.levelPoints N t), isClosed_closure, Set.ext fun x => ?_⟩
    refine ⟨fun hx => ?_, fun hx => subset_closure ⟨g x, ⟨(hg x).1, hx⟩, hgx x⟩⟩
    refine (ρ.loopClosedPoint_mem_levelPoints hG P (hg x).1).1 ?_
    rw [hgx]
    exact (ρ.closure_levelPoints_inter_closedPoints_eq hG P ht).subset
      ⟨hx, hgx x ▸ ρ.isClosed_loopClosedPoint (g x)⟩

/-- A set of classes has at least the dimension of its closed points in the ambient. -/
theorem topologicalKrullDim_levelPoints_le (s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))) :
    topologicalKrullDim ↥(ρ.levelPoints N s) ≤ topologicalKrullDim ↥s :=
  (exists_isInducing_levelPoints P hG ρ s).choose_spec.1.topologicalKrullDim_le

/-- A set of classes of level `N` has the dimension of its closed points in the ambient. -/
theorem topologicalKrullDim_le_levelPoints {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : ∀ y ∈ s, ∃ g, ρ.IsBounded N g ∧ loopQuotientPoint k H (CommAlgCat.of k k) g = y) :
    topologicalKrullDim ↥s ≤ topologicalKrullDim ↥(ρ.levelPoints N s) := by
  obtain ⟨f, hf, hfg⟩ := exists_isInducing_levelPoints P hG ρ (N := N) s
  choose g hg hgy using fun y : ↥s => hs y y.2
  have hinv : f ∘ (fun y => ⟨_, g y, ⟨hg y, (hgy y).symm ▸ y.2⟩, rfl⟩) = id :=
    funext fun y => Subtype.ext ((hfg _ _ (hg y) rfl).trans (hgy y))
  exact (IsInducing.of_comp (hf.continuous_iff.2 (hinv ▸ continuous_id)) hf.continuous
    (hinv ▸ IsInducing.id)).topologicalKrullDim_le

/-- The points of level `N` of a locally closed set of classes are the closed points of a locally
closed subset of the ambient, of no larger dimension. -/
theorem exists_isLocallyClosed_levelPoints {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : IsLocallyClosed s) :
    ∃ W : Set (ρ.latticeAmbient N k).left, IsLocallyClosed W ∧
      W ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N s ∧
      topologicalKrullDim ↥W ≤ topologicalKrullDim ↥s := by
  have hbd : IsClosed (closure s \ s) := by
    simpa [coborder, isOpen_compl_iff] using isLocallyClosed_iff_isOpen_coborder.1 hs
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  let W : Set (ρ.latticeAmbient N k).left :=
    closure (ρ.levelPoints N (closure s)) \ closure (ρ.levelPoints N (closure s \ s))
  have hW : IsLocallyClosed W :=
    isClosed_closure.isLocallyClosed.inter isClosed_closure.isOpen_compl.isLocallyClosed
  have hpts : W ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N s := by
    ext x
    constructor
    · rintro ⟨⟨hx, hxb⟩, hxc⟩
      obtain ⟨g, ⟨hg, hcl⟩, rfl⟩ :=
        (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_closure).subset ⟨hx, hxc⟩
      exact ⟨g, ⟨hg, by_contra fun h => hxb (subset_closure ⟨g, ⟨hg, hcl, h⟩, rfl⟩)⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hgs⟩, rfl⟩
      refine ⟨⟨subset_closure ⟨g, ⟨hg, subset_closure hgs⟩, rfl⟩, fun h => ?_⟩,
        ρ.isClosed_loopClosedPoint g⟩
      exact ((ρ.loopClosedPoint_mem_levelPoints hG P hg).1
        ((ρ.closure_levelPoints_inter_closedPoints_eq hG P hbd).subset
          ⟨h, ρ.isClosed_loopClosedPoint g⟩)).2 hgs
  refine ⟨W, hW, hpts, ?_⟩
  rw [← JacobsonSpace.topologicalKrullDim_inter_closedPoints hW, hpts]
  exact topologicalKrullDim_levelPoints_le P hG ρ s

/-- The closure of a Schubert cell has dimension at most `⟨2ρ, ν⟩`. -/
theorem topologicalKrullDim_closure_schubertCell_le {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hne : (ρ.schubertPoints P N ν).Nonempty) {d : ℕ} (hd : (d : ℤ) = ν P.twoRho) :
    topologicalKrullDim ↥(closure (ρ.schubertCell P N ν)) ≤ d :=
  (topologicalKrullDim_mono (closure_minimal (fun _ h => h.1) isClosed_closure)).trans
    (ρ.topologicalKrullDim_schubertVariety_le hG P hν hne hd)

/-- **Semismallness in the ambient.** For a loop `γ` over `Gr^ν` the closed points of the loops
`g` of level `N` over `Gr^l` with `g⁻¹ γ` over `Gr^m` are those of a locally closed subset of the
ambient, which is empty or of dimension at most `⟨ρ, l + m - ν⟩`. -/
theorem exists_fibre_piece {l m ν : X →+ ℤ} (hl : P.IsDominant l) (hm : P.IsDominant m)
    (hν : P.IsDominant ν) {γ : LoopGroup k H k}
    (hγ : loopQuotientPoint k H (CommAlgCat.of k k) γ ∈ P.arcOrbit ν) :
    ∃ W : Set (ρ.latticeAmbient N k).left, IsLocallyClosed W ∧
      W ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.loopClosedPoint N ''
        {g | ρ.IsBounded N g ∧ loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
          loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m} ∧
      (W = ∅ ∨ ∃ d : ℕ, 2 * (d : ℤ) ≤ (l + m - ν) P.twoRho ∧
        topologicalKrullDim ↥(closure W) ≤ d) := by
  obtain ⟨W, hW, hpts, hdim⟩ := exists_isLocallyClosed_levelPoints P hG ρ (N := N)
    (isLocallyClosed_convolutionFibre P hG (m := m) hl γ)
  have heq : ρ.levelPoints N (loopQuotientPoint k H (CommAlgCat.of k k) ''
      {g | loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
        loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m}) =
      ρ.loopClosedPoint N ''
        {g | ρ.IsBounded N g ∧ loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
          loopQuotientPoint k H (CommAlgCat.of k k) (g⁻¹ * γ) ∈ P.arcOrbit m} := by
    ext x
    constructor
    · rintro ⟨g, ⟨hg, g', ⟨hl', hm'⟩, he⟩, rfl⟩
      have hg' : ρ.IsBounded N g' := ρ.isBounded_of_class_eq hG P he.symm hg
      exact ⟨g', ⟨hg', hl', hm'⟩, (ρ.loopClosedPoint_eq_iff_class hG P hg' hg).2 he⟩
    · rintro ⟨g, ⟨hg, hl', hm'⟩, rfl⟩
      exact ⟨g, ⟨hg, g, ⟨hl', hm'⟩, rfl⟩, rfl⟩
  refine ⟨W, hW, hpts.trans heq, W.eq_empty_or_nonempty.imp id fun hne => ?_⟩
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨x, hx⟩ := nonempty_inter_closedPoints hne hW
  obtain ⟨g, ⟨-, hg⟩, -⟩ := (hpts.trans heq).subset hx
  obtain ⟨d, hd, hle⟩ := exists_dimension_convolutionFibre P hG hl hm hν hγ ⟨g, hg⟩
  have := ρ.smooth_latticeAmbient N k
  have := ρ.isProper_latticeAmbient N k
  have := LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have := QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : AlgebraicGeometry.IsNoetherian (ρ.latticeAmbient N k).left := {}
  exact ⟨d, hd, (topologicalKrullDim_closure_le (ρ.latticeAmbient N k).hom hW).trans
    (hdim.trans hle)⟩

end LanglandsSatake

end
