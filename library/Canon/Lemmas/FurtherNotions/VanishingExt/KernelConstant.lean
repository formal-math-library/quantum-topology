/-
Morphisms from the direct image of a constant sheaf along a proper map.
-/
import Canon.Lemmas.FurtherNotions.VanishingExt.KernelDuality
import Canon.Lemmas.FurtherNotions.VanishingExt.NearbyCycles
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Morphisms from the direct image of a constant sheaf

Let `r` be a proper map from a space `F` that has a tube in a vector space `V`, with fibre `W`.  The
morphisms from `Rr_* k` are those from the constant sheaf of a fibre product, which are cohomology
with supports.  If the target of `r` is open in `V`, those to the constant sheaf vanish in degrees
less than the dimension of `W`.

## Main results

* `FurtherNotions.VanishingExt.kills_directImage_constant`: endomorphisms of `Rr_* k`.
* `FurtherNotions.VanishingExt.hom_directImage_constant_eq_zero`: morphisms from `Rr_* k` to the
  constant sheaf.
* `FurtherNotions.VanishingExt.hom_cut_constant_eq_zero`: morphisms of constant sheaves as cohomology
  with supports.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.Sheaf.Microlocal
open MicrolocalSheaf MicrolocalSheaf.Transform FurtherTheory.LagrangianFloer
open FarTopology.CochainSheaf

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Morphisms on the fibre product

Let `r` be a proper map from `F` to `N` and `ρ` a map from `Y` to `N`.  If `F` has a tube in a
vector space, the direct image along `r` is the direct image of an object over the graph of `r`
along the projection of `V × N`.  Duality for this projection and base change along `ρ` give the
morphisms from it to a direct image along `ρ` as morphisms on the fibre product of `F` and `Y` over
`N`. -/

section Graph

attribute [local instance] directImagePlusCommShift

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  {V W : Type u} [NormedAddCommGroup V] [NormedAddCommGroup W] {F : Type u} [TopologicalSpace F]
  {e : W × F → V} (he : IsOpenEmbedding e) {N : TopCat.{u}} (r : TopCat.of F ⟶ N)

/-- The graph of a map from `F`, over its target. -/
def graphMap : TopCat.of F ⟶ TopCat.of (V × N) :=
  TopCat.ofHom ⟨fun a ↦ (e (0, a), r a), (he.continuous.comp (by fun_prop)).prodMk r.hom.continuous⟩

/-- The graph of a proper map is closed. -/
theorem isClosedEmbedding_graphMap [T2Space N] (hr : IsProperMap r) :
    IsClosedEmbedding (graphMap he r) := by
  have : IsProperMap (graphMap he r) := isProperMap_of_comp_of_t2 (g := Prod.snd)
    (graphMap he r).hom.continuous continuous_snd hr
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap this.continuous
    (fun a b h ↦ (Prod.ext_iff.1 (he.injective (congrArg Prod.fst h))).2) this.isClosedMap

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [T2Space F] [T2Space N]

/-- Let `G` be an object over the tube with bounded support, cut to a closed subset `Γ` of the core.
Morphisms from its direct image to a direct image `Rρ_* M` restrict to zero over an open subset `W'`
if there are no morphisms on the fibre product from the restriction of `G` to the shifted inverse
image of `M`. -/
theorem kills_cutOpenMap_directImage {B : Set V} (hB : IsCompact B)
    {Γ : Closeds (TopCat.of (V × N))} (hΓB : ∀ z ∈ Γ, z.1 ∈ B)
    (hΓF : (Γ : Set (V × N)) ⊆ Set.range (tubeCore he N)) (C : DPlus R (TopCat.of (V × N)))
    {Y : TopCat.{u}} [T2Space Y] (ρ : Y ⟶ N) (M : DPlus R Y) (W' : Opens N)
    (O : Opens (TopCat.of (F × Y)))
    (hO : ∀ z : F × Y, (e (0, z.1), ρ z.2) ∈ Γ → ρ z.2 ∈ W' → z ∈ O)
    (h : ∀ φ : (cutOpenPlus R O).obj ((cutClosedPlus R (Γ.preimage
        (tubeCore he Y ≫ fibreMap V ρ).hom.continuous)).obj
          ((inverseImagePlus R (tubeCore he Y ≫ fibreMap V ρ)).obj C)) ⟶
      ((inverseImagePlus R (fibreProj F Y)).obj M)⟦(Module.finrank ℝ V - Module.finrank ℝ W : ℤ)⟧,
      φ = 0) :
    Kills ((cutOpenPlusMap R W').app
      ((directImagePlus R (fibreProj V N)).obj ((cutClosedPlus R Γ).obj C)))
      ((directImagePlus R ρ).obj M) := by
  let G := (cutClosedPlus R Γ).obj C
  let g := fibreMap V ρ
  let ι := tubeCore he Y
  let L := (inverseImagePlus R g).obj G
  let U := (Opens.map ρ).obj W'
  let O' := (Opens.map (fibreProj V Y)).obj U
  have hG : HasFibreSupport B G := (hasStalksIn_cutClosedPlus Γ C).mono hΓB
  have hL : HasFibreSupport B L := hG.inverseImage ρ
  have hL' : HasFibreSupport B ((cutOpenPlus R O').obj L) := hL.cutOpen O'
  have hLΓ : HasStalksInPlus (g ⁻¹' Γ) L := (hasStalksIn_cutClosedPlus Γ C).inverseImage g
  have hLF : HasStalksInPlus (Set.range ι) L := hLΓ.mono fun z hz ↦ by
    obtain ⟨a, ha⟩ := hΓF hz
    exact ⟨(a.1, z.2), Prod.ext (show e (0, a.1) = z.1 from congrArg (fun w : V × N ↦ w.1) ha) rfl⟩
  have hcut (S : Set (V × Y)) (hS : HasStalksInPlus S L) :
      HasStalksInPlus (S ∩ O') ((cutOpenPlus R O').obj L) :=
    PerverseDescent.hasStalksIn_inter_derivedCut hS O'
  let f := (cutOpenPlusMap R O').app L
  -- the map on the fibre product
  have h₀ : Kills ((inverseImagePlus R ι).map f) (((inverseImagePlus R (fibreProj F Y)).obj M)⟦
      (Module.finrank ℝ V - Module.finrank ℝ W : ℤ)⟧) := by
    let e₁ := (inverseImagePlusCompIso ι g).app G ≪≫ (cutClosedPlusPullbackIso (ι ≫ g) Γ).app C
    let c := (cutOpenPlusMap R O).app ((cutClosedPlus R (Γ.preimage (ι ≫ g).hom.continuous)).obj
      ((inverseImagePlus R (ι ≫ g)).obj C))
    have hE : HasStalksInPlus (O : Set (F × Y))
        ((inverseImagePlus R ι).obj ((cutOpenPlus R O').obj L)) :=
      ((hcut _ hLΓ).inverseImage ι).mono fun z hz ↦ hO z hz.1 hz.2
    obtain ⟨u, hu⟩ := (comp_bijective_plus hE c fun x hx ↦ isIso_stalk_cutOpenPlusMap O hx _).2
      ((inverseImagePlus R ι).map f ≫ e₁.hom)
    exact Kills.of_eq (f := c) (fun φ ↦ h _) u e₁.inv (by
      rw [← Category.assoc, show u ≫ c = _ from hu, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
  have h₁ : Kills ((directImagePlus R (fibreProj V Y)).map f) M :=
    (kills_directImage_iff_of_tube he hB hL hL' hLF ((hcut _ hLF).mono Set.inter_subset_left) f M).2
      h₀
  -- base change along `ρ`
  refine (kills_adjunction_iff (directImageAdjunction R ρ) _ M).1 ?_
  have := isIso_fibreBaseChange (R := R) hB ρ hG
  let β := (baseChange R (fibreProj_comp V ρ)).app G
  have hE : HasStalksInPlus (U : Set Y) ((inverseImagePlus R ρ).obj ((cutOpenPlus R W').obj
      ((directImagePlus R (fibreProj V N)).obj G))) := (hasStalksIn_cutOpenPlus W' _).inverseImage ρ
  obtain ⟨u, hu⟩ := (comp_bijective_plus hE ((directImagePlus R (fibreProj V Y)).map f)
    fun y hy ↦ isIso_stalk_fibreCutOpen hB U hy hL).2
      ((inverseImagePlus R ρ).map ((cutOpenPlusMap R W').app _) ≫ β)
  exact h₁.of_eq u (inv β) (by
    rw [← Category.assoc, show u ≫ _ = _ from hu, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id])

end Graph

/-! ### Direct images of constant sheaves -/

section DirectImage

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard directImagePlusCommShift

/-- An exact functor sends an object in degree zero to one in degree zero. -/
def plusSingleIso {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* B]
    [Abelian B] [HasDerivedCategory B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (X : A) :
    G.mapDerivedPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≅
      (DerivedCategory.Plus.singleFunctor B 0).obj (G.obj X) :=
  DerivedCategory.Plus.ι.preimageIso ((G.mapDerivedCategorySingleFunctor 0).app X)

variable (k : Type) [CommRing k]

section Constant

variable {X Y : TopCat.{0}}

variable {k} in
/-- There are no morphisms of negative degree between sheaves in degree zero. -/
theorem hom_single_eq_zero (A B : TopCat.Sheaf (ModuleCat.{0} k) X) {q : ℤ} (hq : q < 0)
    (φ : (DerivedCategory.Plus.singleFunctor _ 0).obj A ⟶
      ((DerivedCategory.Plus.singleFunctor _ 0).obj B)⟦q⟧) : φ = 0 := by
  refine DerivedCategory.Plus.ι.map_injective ?_
  have h : DerivedCategory.Plus.ι.map φ ≫ (DerivedCategory.Plus.ι.commShiftIso q).hom.app _ = 0 :=
    MicrolocalSheaf.shiftedHom_single_eq_zero_of_neg A B q hq _
  exact ((Preadditive.IsIso.comp_right_eq_zero _
    ((DerivedCategory.Plus.ι.commShiftIso q).hom.app _)).1 h).trans (Functor.map_zero _ _ _).symm

variable (g : Y ⟶ X)

/-- The inverse image of a constant sheaf is constant. -/
def inverseImageConstantIso : (inverseImagePlus k g).obj (constantPlus k X) ≅ constantPlus k Y :=
  plusSingleIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) g) _ ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso
      (@asIso _ _ _ _ _ (isIso_adjunct_unitSheafMap (k := k) g))

/-- The inverse image of a shifted constant sheaf. -/
def inverseImageConstantShiftIso {m d q : ℤ} (h : m + d = q) :
    ((inverseImagePlus k g).obj ((constantPlus k X)⟦m⟧))⟦d⟧ ≅ (constantPlus k Y)⟦q⟧ :=
  (shiftFunctor _ d).mapIso (((inverseImagePlus k g).commShiftIso m).app _ ≪≫
    (shiftFunctor _ m).mapIso (inverseImageConstantIso k g)) ≪≫
    (shiftFunctorAdd' _ m d q h).symm.app _

end Constant

section Hom

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W] {F : Type}
  [TopologicalSpace F] {e : W × F → V} (he : IsOpenEmbedding e) {N : TopCat.{0}}
  (r : TopCat.of F ⟶ N) [T2Space N]

/-- The direct image of a constant sheaf along a proper map, through the graph of the map. -/
def graphDirectImageIso (hr : IsProperMap r) {Γ : Closeds (TopCat.of (V × N))}
    (hΓ : (Γ : Set (V × N)) = Set.range (graphMap he r)) :
    (directImagePlus k (fibreProj V N)).obj ((cutClosedPlus k Γ).obj (constantPlus k _)) ≅
      (directImagePlus k r).obj (constantPlus k (TopCat.of F)) :=
  (directImagePlus k (fibreProj V N)).mapIso
    ((cutRangeIso (isClosedEmbedding_graphMap he r hr) hΓ).app _ ≪≫
      (directImagePlus k (graphMap he r)).mapIso (inverseImageConstantIso k _)) ≪≫
    (directImageCompIso k (graphMap he r) (fibreProj V N)).symm.app _

variable {k} {r} [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [T2Space F] {B : Set V} (hB : IsCompact B) (hF : ∀ a, e (0, a) ∈ B)
  (hr : IsProperMap r)
include he hB hF hr

/-- Morphisms from `Rr_* k` to a direct image `Rρ_* M` restrict to zero over an open subset `W'` if
there are none from the constant sheaf of the fibre product to the shifted inverse image of `M`. -/
theorem kills_directImage_constant_of_graph {Y : TopCat.{0}} [T2Space Y] (ρ : Y ⟶ N) (M : DPlus k Y)
    (W' : Opens N) {S : Closeds (TopCat.of (F × Y))} (hS : ∀ z : F × Y, z ∈ S ↔ r z.1 = ρ z.2)
    {O : Opens (TopCat.of (F × Y))} (hO : ∀ z : F × Y, r z.1 = ρ z.2 → ρ z.2 ∈ W' → z ∈ O)
    (h : ∀ φ : (cutOpenPlus k O).obj ((cutClosedPlus k S).obj (constantPlus k _)) ⟶
      ((inverseImagePlus k (fibreProj F Y)).obj M)⟦
        (Module.finrank ℝ V - Module.finrank ℝ W : ℤ)⟧, φ = 0) :
    Kills ((cutOpenPlusMap k W').app ((directImagePlus k r).obj (constantPlus k (TopCat.of F))))
      ((directImagePlus k ρ).obj M) := by
  let Γ : Closeds (TopCat.of (V × N)) := ⟨_, (isClosedEmbedding_graphMap he r hr).isClosed_range⟩
  have hΓ (z : F × Y) : (e (0, z.1), ρ z.2) ∈ Γ ↔ r z.1 = ρ z.2 := by
    refine ⟨?_, fun h ↦ ⟨z.1, Prod.ext rfl h⟩⟩
    rintro ⟨a, ha⟩
    obtain rfl : a = z.1 := (Prod.ext_iff.1 (he.injective (congrArg Prod.fst ha))).2
    exact congrArg Prod.snd ha
  let g := tubeCore he Y ≫ fibreMap V ρ
  obtain rfl : Γ.preimage g.hom.continuous = S :=
    Closeds.ext (Set.ext fun z ↦ (hΓ z).trans (hS z).symm)
  let e₁ := graphDirectImageIso k he r hr (Γ := Γ) rfl
  let e₂ := (cutOpenPlus k O).mapIso
    ((cutClosedPlus k (Γ.preimage g.hom.continuous)).mapIso (inverseImageConstantIso k g))
  exact (kills_iff_of_square ((cutOpenPlus k W').mapIso e₁) e₁
    ((cutOpenPlusMap k W').naturality e₁.hom).symm).1 (kills_cutOpenMap_directImage he hB (Γ := Γ)
      (by rintro _ ⟨a, rfl⟩; exact hF a) (by rintro _ ⟨a, rfl⟩; exact ⟨(a, r a), rfl⟩) _ ρ M W' O
      (fun z hz ↦ hO z ((hΓ z).1 hz))
      fun φ ↦ (Preadditive.IsIso.comp_left_eq_zero e₂.inv φ).1 (h (e₂.inv ≫ φ)))

/-- **Endomorphisms of the direct image of a constant sheaf.** Let `r` be a proper map from a space
`F` with a tube in a vector space.  The endomorphisms of `Rr_* k` of degree `m` restrict to zero
over an open subset `W'` if there are no morphisms on `F × F` from the constant sheaf of the fibre
product, over `W'`, to the constant sheaf in the degree shifted by the dimension of `F`. -/
theorem kills_directImage_constant (m : ℤ) (W' : Opens N) {S : Closeds (TopCat.of (F × F))}
    (hS : ∀ z : F × F, z ∈ S ↔ r z.1 = r z.2) {O : Opens (TopCat.of (F × F))}
    (hO : ∀ z : F × F, r z.1 = r z.2 → r z.2 ∈ W' → z ∈ O)
    (h : ∀ φ : (cutOpenPlus k O).obj ((cutClosedPlus k S).obj (constantPlus k _)) ⟶
      (constantPlus k _)⟦m + (Module.finrank ℝ V - Module.finrank ℝ W : ℤ)⟧, φ = 0) :
    Kills ((cutOpenPlusMap k W').app ((directImagePlus k r).obj (constantPlus k (TopCat.of F))))
      (((directImagePlus k r).obj (constantPlus k (TopCat.of F)))⟦m⟧) := by
  let e₁ := inverseImageConstantShiftIso k (fibreProj F (TopCat.of F))
    (rfl : m + (Module.finrank ℝ V - Module.finrank ℝ W : ℤ) = _)
  exact (kills_congr (((directImagePlus k r).commShiftIso m).app _)).1
    (kills_directImage_constant_of_graph he hB hF hr r ((constantPlus k _)⟦m⟧) W' hS hO
      fun φ ↦ (Preadditive.IsIso.comp_right_eq_zero φ e₁.hom).1 (h (φ ≫ e₁.hom)))

end Hom

section Target

variable {k} {V : Type} [NormedAddCommGroup V] {U : TopCat.{0}} {j : U → V}
  (hj : IsOpenEmbedding j)

section Graph

variable {F : TopCat.{0}} (ψ : F ⟶ U)

/-- The difference of a point and the value of a map, over the source of the map. -/
def differenceMap : TopCat.of (F × U) ⟶ TopCat.of (V × F) :=
  TopCat.ofHom ⟨fun z ↦ (j z.2 - j (ψ z.1), z.1),
    ((hj.continuous.comp continuous_snd).sub
      (hj.continuous.comp (ψ.hom.continuous.comp continuous_fst))).prodMk continuous_fst⟩

/-- The map by the differences is an open embedding. -/
theorem isOpenEmbedding_differenceMap : IsOpenEmbedding (differenceMap hj ψ) := by
  have hc : Continuous fun b ↦ j (ψ b) := hj.continuous.comp ψ.hom.continuous
  let σ : F × V ≃ₜ V × F :=
    { toFun := fun z ↦ (z.2 - j (ψ z.1), z.1)
      invFun := fun z ↦ (z.2, z.1 + j (ψ z.2))
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact σ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hj)

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] [T2Space F]
include hj

/-- There are no morphisms of degree less than the dimension from the constant sheaf of a graph to
the constant sheaf of the product. -/
theorem hom_graph_eq_zero {S : Closeds (TopCat.of (F × U))}
    (hS : ∀ z : F × U, z ∈ S ↔ ψ z.1 = z.2) (O : Opens (TopCat.of (F × U))) {q : ℤ}
    (hq : q < Module.finrank ℝ V)
    (φ : (cutOpenPlus k O).obj ((cutClosedPlus k S).obj (constantPlus k _)) ⟶
      (constantPlus k _)⟦q⟧) : φ = 0 := by
  let h := differenceMap hj ψ
  have hh : IsOpenEmbedding h := isOpenEmbedding_differenceMap hj ψ
  let Z := fibreZeroRegion V F
  obtain ⟨O₁, hO₁, rfl⟩ : ∃ O₁ : Opens (TopCat.of (V × F)),
      (O₁ : Set (V × F)) ⊆ Set.range h ∧ (Opens.map h).obj O₁ = O :=
    ⟨⟨h '' O, hh.isOpenMap _ O.isOpen⟩, Set.image_subset_range h O,
      Opens.ext (Set.preimage_image_eq _ hh.injective)⟩
  obtain rfl : Z.preimage h.hom.continuous = S := Closeds.ext (Set.ext fun z ↦ by
    rw [SetLike.mem_coe, SetLike.mem_coe, hS, eq_comm, ← hj.injective.eq_iff]
    exact sub_eq_zero)
  let K := (cutOpenPlus k O₁).obj ((cutClosedPlus k Z).obj (constantPlus k (TopCat.of (V × F))))
  have hZ : HasFibreSupport (Y := F) ({0} : Set V) ((cutClosedPlus k Z).obj (constantPlus k _)) :=
    (hasStalksIn_cutClosedPlus Z _).mono fun z hz ↦ hz
  have hK : HasFibreSupport (Y := F) ({0} : Set V) K := hZ.cutOpen O₁
  have hK' : HasStalksInPlus (Set.range h) K := (hasStalksIn_cutOpenPlus O₁ _).mono hO₁
  -- duality for the projection to `F`
  have h₁ : Kills (𝟙 K) ((constantPlus k (TopCat.of (V × F)))⟦q⟧) := by
    refine (kills_congr (inverseImageConstantShiftIso k (fibreProj V F)
      (sub_add_cancel q (Module.finrank ℝ V : ℤ)))).1
        ((kills_directImage_iff isCompact_singleton hK hK (𝟙 K) _).1
          ((kills_directImage_iff_fibreZero hK hK (𝟙 K) _).2 ?_))
    rw [CategoryTheory.Functor.map_id, kills_id_iff]
    intro φ
    let e := (inverseImagePlus k (fibreZero V F)).mapIso ((cutOpenPlus k O₁).mapIso
      (plusSingleIso (cutClosed k Z) (unitSheaf k (TopCat.of (V × F)))) ≪≫
        plusSingleIso (cutOpen k O₁) _) ≪≫ plusSingleIso (TopCat.Sheaf.pullback _ _) _
    exact (Preadditive.IsIso.comp_left_eq_zero e.inv φ).1
      (hom_single_eq_zero _ _ (by omega) (e.inv ≫ φ))
  have h₂ := (kills_inverseImage_iff hh hK' hK' (𝟙 K) _).2 h₁
  rw [CategoryTheory.Functor.map_id, kills_id_iff] at h₂
  let e₁ := (cutOpenPlusPullbackIso h O₁).app ((cutClosedPlus k Z).obj (constantPlus k _)) ≪≫
    (cutOpenPlus k ((Opens.map h).obj O₁)).mapIso ((cutClosedPlusPullbackIso h Z).app _ ≪≫
      (cutClosedPlus k (Z.preimage h.hom.continuous)).mapIso (inverseImageConstantIso k h))
  let e₂ := ((inverseImagePlus k h).commShiftIso q).app (constantPlus k _) ≪≫
    (shiftFunctor _ q).mapIso (inverseImageConstantIso k h)
  have h0 : (e₁.hom ≫ φ) ≫ e₂.inv = 0 := h₂ _
  exact (Preadditive.IsIso.comp_left_eq_zero e₁.hom φ).1
    ((Preadditive.IsIso.comp_right_eq_zero _ e₂.inv).1 h0)

end Graph

variable {W : Type} [NormedAddCommGroup W] {F : Type} [TopologicalSpace F] {e : W × F → V}
  (he : IsOpenEmbedding e) {ψ : TopCat.of F ⟶ U} [T2Space U] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [T2Space F]
include he hj

/-- **Morphisms from a direct image to the constant sheaf.** Let `ψ` be a proper map from a space
with a tube in a vector space to an open subspace.  There are no morphisms of degree less than the
dimension of the tube from the direct image of the constant sheaf to the constant sheaf. -/
theorem hom_directImage_constant_eq_zero {B : Set V} (hB : IsCompact B) (hF : ∀ a, e (0, a) ∈ B)
    (hψ : IsProperMap ψ) {m : ℤ} (hm : m < Module.finrank ℝ W)
    (φ : (directImagePlus k ψ).obj (constantPlus k (TopCat.of F)) ⟶ (constantPlus k U)⟦m⟧) :
    φ = 0 := by
  let S : Closeds (TopCat.of (F × U)) :=
    ⟨{z | ψ z.1 = z.2}, isClosed_eq (ψ.hom.continuous.comp continuous_fst) continuous_snd⟩
  let e₁ := inverseImageConstantShiftIso k (fibreProj F U)
    (rfl : m + (Module.finrank ℝ V - Module.finrank ℝ W : ℤ) = _)
  have key := kills_directImage_constant_of_graph he hB hF hψ (𝟙 U) ((constantPlus k U)⟦m⟧) ⊤
    (S := S) (fun _ ↦ Iff.rfl) (O := ⊤) (fun _ _ _ ↦ trivial)
    fun φ ↦ (Preadditive.IsIso.comp_right_eq_zero φ e₁.hom).1
      (hom_graph_eq_zero hj ψ (S := S) (fun _ ↦ Iff.rfl) ⊤ (by omega) (φ ≫ e₁.hom))
  have := isIso_cutOpenPlusMap ⊤ (F := (directImagePlus k ψ).obj (constantPlus k (TopCat.of F)))
    fun x hx ↦ absurd trivial hx
  exact (Preadditive.IsIso.comp_left_eq_zero _ φ).1
    ((kills_congr ((directImagePlusIdIso k U).app _)).1 key φ)

end Target

end DirectImage

/-! ### Cohomology with supports as morphisms of constant sheaves

For a closed subset `S` and an open subset `O` the morphisms of degree `q` from the constant sheaf,
cut to `S` and to `O`, to the constant sheaf are the cocycles of degree `q` over `O` with support in
`S` of an injective resolution, up to coboundaries. -/

variable {k : Type u} [Ring k] {X : TopCat.{u}}

open scoped Classical in
/-- Maps from the stalk of the sheaf generated by an open set. -/
def openStalkEquiv (V : Opens X) (x : X) (M : ModuleCat.{u} k) :
    ((moduleStalk k x).obj ((openSheafFunctor k).obj V) ⟶ M) ≃
      (skyscraperPresheaf x M).obj (op V) :=
  ((stalkSkyscraperSheafAdjunction x).homEquiv _ M).trans
    (openSheafEquiv V ((skyscraperSheafFunctor x).obj M))

open scoped Classical in
/-- The maps from stalks are compatible with inclusions of open sets. -/
theorem openStalkEquiv_map {W V : Opens X} (i : W ⟶ V) (x : X) (M : ModuleCat.{u} k)
    (g : (moduleStalk k x).obj ((openSheafFunctor k).obj V) ⟶ M) :
    openStalkEquiv W x M ((moduleStalk k x).map ((openSheafFunctor k).map i) ≫ g) =
      (skyscraperPresheaf x M).map i.op (openStalkEquiv V x M g) := by
  refine (congrArg (openSheafEquiv W _)
    ((stalkSkyscraperSheafAdjunction x).homEquiv_naturality_left _ _)).trans ?_
  exact openSheafEquiv_map_comp i _

/-- The map of an inclusion is bijective on the stalks in the smaller open set. -/
theorem isIso_stalk_openSheafFunctor_map {W V : Opens X} (i : W ⟶ V) {x : X} (hx : x ∈ W) :
    IsIso ((moduleStalk k x).map ((openSheafFunctor k).map i)) := by
  classical
  refine isIso_of_coyoneda_map_bijective _ fun M ↦ ?_
  have h : IsIso ((skyscraperPresheaf x M).map i.op) := by
    rw [skyscraperPresheaf_map, dif_pos (show x ∈ (op W).unop from hx)]
    exact (eqToIso ((if_pos (i.le hx)).trans (if_pos hx).symm)).isIso_hom
  have e : (fun g ↦ (moduleStalk k x).map ((openSheafFunctor k).map i) ≫ g) =
      (openStalkEquiv W x M).symm ∘ (skyscraperPresheaf x M).map i.op ∘ openStalkEquiv V x M :=
    funext fun g ↦ (Equiv.eq_symm_apply _).2 (openStalkEquiv_map i x M g)
  rw [e]
  exact (Equiv.bijective _).comp (((ConcreteCategory.isIso_iff_bijective _).1 h).comp
    (Equiv.bijective _))

/-- The sheaf generated by an open set is supported in it. -/
theorem isSupportedIn_openSheaf (V : Opens X) :
    IsSupportedIn (V : Set X) ((openSheafFunctor k).obj V) := fun x hx ↦ by
  classical
  rw [IsZero.iff_id_eq_zero]
  refine (openStalkEquiv V x _).injective ?_
  have h : IsZero ((skyscraperPresheaf x ((moduleStalk k x).obj
      ((openSheafFunctor k).obj V))).obj (op V)) := by
    change IsZero (if x ∈ V then _ else terminal _)
    rw [if_neg (show x ∉ V from hx)]
    exact terminalIsTerminal.isZero
  have := ModuleCat.subsingleton_of_isZero h
  exact Subsingleton.elim _ _

/-- The quotient `k_{O ∖ Ω}` as a closed cut. -/
theorem nonempty_relativeOpenSheafIso {S : Closeds X} {Ω : Opens X} (h : ∀ x, x ∈ Ω ↔ x ∉ S)
    (O : Opens X) :
    Nonempty (relativeOpenSheaf k Ω O ≅ (cutClosed k S).obj ((openSheafFunctor k).obj O)) := by
  let A := (openSheafFunctor k).obj O
  let a := (openSheafFunctor k).map (homOfLE (inf_le_left : O ⊓ Ω ≤ O))
  have hs : IsSupportedIn (Ω : Set X) ((openSheafFunctor k).obj (O ⊓ Ω)) :=
    (isSupportedIn_openSheaf (O ⊓ Ω)).mono fun x hx ↦ hx.2
  have := isIso_cutOpenMap Ω hs
  have : IsIso ((cutOpen k Ω).map a) := isIso_cutOpen_map Ω a fun x hx ↦ by
    by_cases hO : x ∈ O
    · exact isIso_stalk_openSheafFunctor_map _ ⟨hO, hx⟩
    · exact ⟨0, (isSupportedIn_openSheaf (O ⊓ Ω) x fun h ↦ hO h.1).eq_of_src _ _,
        (isSupportedIn_openSheaf O x hO).eq_of_src _ _⟩
  let θ := inv ((cutOpenMap k Ω).app _) ≫ (cutOpen k Ω).map a
  have ha : a = θ ≫ (cutOpenMap k Ω).app A := by
    rw [Category.assoc, (cutOpenMap k Ω).naturality, IsIso.inv_hom_id_assoc]
    rfl
  exact ⟨cokernelIsoOfEq ha ≪≫ cokernelEpiComp θ _ ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso (cutShortComplex_shortExact h A).gIsCokernel⟩

section Constant

open FarTopology.CochainSheaf TopCat.SheafComplex

attribute [local instance] HasDerivedCategory.standard

/-- The sheaf generated by the whole space is constant. -/
def openTopIso (k : Type u) [CommRing k] (X : TopCat.{u}) :
    (openSheafFunctor k).obj (⊤ : Opens X) ≅ unitSheaf k X :=
  have h {W : Opens X} (f : W ⟶ ⊤) : Finsupp.single f (1 : k) (homOfLE (le_top : W ≤ ⊤)) = 1 := by
    rw [Subsingleton.elim f (homOfLE le_top), Finsupp.single_eq_same]
  (presheafToSheaf _ _).mapIso (NatIso.ofComponents
    (fun W ↦ (Finsupp.uniqueLinearEquiv k k (homOfLE (le_top : W.unop ≤ ⊤))).toModuleIso)
    fun i ↦ ModuleCat.free_hom_ext fun f ↦
      (congrArg (fun z : _ →₀ k ↦ z (homOfLE le_top)) Finsupp.mapDomain_single).trans
        ((h _).trans (h f).symm))

variable {k : Type} [CommRing k] {X : TopCat.{0}} {S : Closeds X} {Ω : Opens X}
  (h : ∀ x, x ∈ Ω ↔ x ∉ S) (O : Opens X)

include h in
/-- The cut of the constant sheaf to an open and a closed subset. -/
theorem nonempty_cutConstantIso : Nonempty (relativeOpenSheaf k Ω O ≅
    (cutOpen k O).obj ((cutClosed k S).obj (unitSheaf k X))) := by
  obtain ⟨e⟩ := nonempty_relativeOpenSheafIso (k := k) h O
  have := isIso_cutOpenMap O (isSupportedIn_openSheaf (k := k) O)
  let a := (openSheafFunctor k).map (homOfLE (le_top : O ≤ ⊤))
  have ha : IsIso ((cutOpen k O).map a) := isIso_cutOpen_map O a fun x hx ↦
    isIso_stalk_openSheafFunctor_map _ hx
  let e₁ : (openSheafFunctor k).obj O ≅ (cutOpen k O).obj (unitSheaf k X) :=
    (asIso ((cutOpenMap k O).app ((openSheafFunctor k).obj O))).symm ≪≫
      @asIso _ _ _ _ ((cutOpen k O).map a) ha ≪≫ (cutOpen k O).mapIso (openTopIso k X)
  exact ⟨e ≪≫ (cutClosed k S).mapIso e₁ ≪≫ (cutOpenClosedIso O S).app _⟩

include h in
/-- **Cohomology with supports.** Let `I` be an injective resolution of the constant sheaf.  If the
cocycles of degree `q` over `O` with support in `S` are coboundaries of such sections, then there
are no morphisms of degree `q` from the constant sheaf, cut to `S` and to `O`, to the constant
sheaf. -/
theorem hom_cut_constant_eq_zero {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} k) X) ℤ}
    [I.IsKInjective] (ε : (CochainComplex.singleFunctor _ 0).obj (unitSheaf k X) ⟶ I) [QuasiIso ε]
    {q : ℤ} (hq : ∀ c : sec I q O, IsRelCocycle Ω c → IsRelCoboundary Ω c)
    (φ : (cutOpenPlus k O).obj ((cutClosedPlus k S).obj (constantPlus k X)) ⟶
      (constantPlus k X)⟦q⟧) : φ = 0 := by
  obtain ⟨e⟩ := nonempty_cutConstantIso (k := k) h O
  let e₁ : (cutOpenPlus k O).obj ((cutClosedPlus k S).obj (constantPlus k X)) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj (relativeOpenSheaf k Ω O) :=
    (cutOpenPlus k O).mapIso (plusSingleIso (cutClosed k S) _) ≪≫ plusSingleIso (cutOpen k O) _ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso e.symm
  let e₂ : (DerivedCategory.singleFunctor _ 0).obj (unitSheaf k X) ≅ DerivedCategory.Q.obj I :=
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫ asIso (DerivedCategory.Q.map ε)
  let e₃ : DerivedCategory.Plus.ι.obj ((constantPlus k X)⟦q⟧) ≅ (DerivedCategory.Q.obj I)⟦q⟧ :=
    (DerivedCategory.Plus.ι.commShiftIso q).app _ ≪≫ (shiftFunctor _ q).mapIso e₂
  obtain ⟨f, hf, hs⟩ := DerivedCategory.homClass_surjective
    (DerivedCategory.Plus.ι.map (e₁.inv ≫ φ) ≫ e₃.hom)
  obtain ⟨b, hb, hdb⟩ := hq _ ((isRelCocycle_relSection_iff f).2 hf)
  obtain ⟨g, rfl⟩ := exists_relSection hb
  have h0 : DerivedCategory.homClass f hf = 0 := (DerivedCategory.homClass_eq_zero_iff f hf).2
    ⟨g, relSection_injective ((relSection_comp_d g).trans hdb)⟩
  have h₁ : DerivedCategory.Plus.ι.map (e₁.inv ≫ φ) = 0 :=
    (Preadditive.IsIso.comp_right_eq_zero _ e₃.hom).1 (hs.symm.trans h0)
  exact (Preadditive.IsIso.comp_left_eq_zero e₁.inv φ).1
    (DerivedCategory.Plus.ι.map_injective (h₁.trans (Functor.map_zero _ _ _).symm))

end Constant

end FurtherNotions.VanishingExt

end
