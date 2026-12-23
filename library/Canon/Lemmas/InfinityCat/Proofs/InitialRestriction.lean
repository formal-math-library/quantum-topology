import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.Proofs.MapsOverFamilies
import Canon.Lemmas.InfinityCat.Proofs.PowerComponents

/-!
# Restriction of maps of two variables to an initial object

Maps of two variables over the nerve of a category that send the edges in the first variable to
coCartesian edges are determined by their restrictions to an initial object of the first variable.
This applies to maps to the powers of a symmetric monoidal infinity-category.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_isEquivalence_mapsOverMap`: an equivalence of
  infinity-categories of maps over a base detects equivalences of maps.
* `InfinityCat.areNaturallyEquivalentOver_of_initial`,
  `InfinityCat.isEquivalence_mapsOverMap_initial`: restriction to an initial object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (uncurry uncurry_natural_left uncurry_natural_right uncurry_injective)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

section Families

variable {B O O' V V' K : SSet.{u}} {p : O ⟶ B} {p' : O' ⟶ B} {q : V ⟶ B} {q' : V' ⟶ B}
  {A : Set (O ⟶ V)} {A' : Set (O' ⟶ V')} {F : O' ⟶ O} {G : V ⟶ V'}

/-- Composition on both sides, for families of maps over a base. -/
theorem uncurry_mapsOverMap (hF : F ≫ p = p') (hG : G ≫ q' = q) (h : ∀ a ∈ A, F ≫ a ≫ G ∈ A')
    (k : K ⟶ (mapsOver p q A : SSet.{u})) :
    uncurry ((k ≫ mapsOverMap F G hF hG h) ≫ Subcomplex.ι _) =
      F ▷ K ≫ uncurry (k ≫ (mapsOver p q A).ι) ≫ G := by
  rw [Category.assoc, mapsOverMap_ι, ihomMap, ← Category.assoc, ← Category.assoc,
    uncurry_natural_right, MonoidalClosed.uncurry_pre_app, Category.assoc]

/-- Families of maps over a base lie over it. -/
theorem uncurry_mapsOver_comp (k : K ⟶ (mapsOver p q A : SSet.{u})) :
    uncurry (k ≫ (mapsOver p q A).ι) ≫ q = fst O K ≫ p := by
  rw [uncurry_natural_left, Category.assoc, uncurry_mapsOver_ι_comp, whiskerLeft_fst_assoc]

/-- If composition on both sides is an equivalence of infinity-categories of maps over a base, then
maps are equivalent over the base if their images are. -/
theorem areNaturallyEquivalentOver_of_isEquivalence_mapsOverMap [Quasicategory V']
    [InnerFibration q] [InnerFibration q'] {hF : F ≫ p = p'} {hG : G ≫ q' = q}
    {h : ∀ a ∈ A, F ≫ a ≫ G ∈ A'} (hE : IsEquivalence (mapsOverMap F G hF hG h)) {a b : O ⟶ V}
    (ha : a ∈ A) (hb : b ∈ A) (hap : a ≫ q = p) (hbp : b ≫ q = p)
    (e : AreNaturallyEquivalentOver q' (F ≫ a ≫ G) (F ≫ b ≫ G)) :
    AreNaturallyEquivalentOver q a b := by
  have : (mapHomotopyCategory ((truncation 2).map (mapsOverMap F G hF hG h))).IsEquivalence :=
    isEquivalence_hoFunctor_map hE
  have := hE.1
  have := hE.2.1
  let x : (mapsOver p q A : SSet.{u}) _⦋0⦌ := ⟨_, homVertexEquiv_mem_mapsOver ha hap⟩
  let y : (mapsOver p q A : SSet.{u}) _⦋0⦌ := ⟨_, homVertexEquiv_mem_mapsOver hb hbp⟩
  obtain ⟨f, hf⟩ := exists_edge_mapsOver (x := (mapsOverMap F G hF hG h).app _ x)
    (y := (mapsOverMap F G hF hG h).app _ y) e
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_iso
    ((mapHomotopyCategory ((truncation 2).map (mapsOverMap F G hF hG h))).preimageIso
      (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y)
        (@asIso _ _ _ _ (HomotopyCategory.homMk f.toTruncated)
          ((isInvertibleEdge_iff_isIso_homMk f).1 ((isInvertibleEdge_iff_edge _).1 hf))))
  exact areNaturallyEquivalentOver_of_edge hg

end Families

section Initial

variable {P D : Type u} [Category.{0} P] [Category.{0} D] {x₀ : P} {O V : SSet.{u}}
  {q : V ⟶ nerve D} {b : nerve P ⊗ O ⟶ nerve D} {A : Set (nerve P ⊗ O ⟶ V)}

/-- The inclusion of the second factor of a product at an object of the first one. -/
abbrev atObject (x₀ : P) (O : SSet.{u}) : O ⟶ nerve P ⊗ O :=
  lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 O)

/-- Maps of two variables that send the edges in the first variable to coCartesian edges form a
trivial fibration over their restrictions to an initial object of the first variable. -/
theorem trivialFibrations_mapsOverMap_initial (hq : IsCoCartesianFibration q) (h₀ : IsInitial x₀)
    (hA : ∀ a, a ≫ q = b → (a ∈ A ↔ ∀ e o, IsCoCartesianEdge q (a.app (op ⦋1⦌) (e, O.σ 0 o)))) :
    trivialFibrations (mapsOverMap (p := b) (A := A) (A' := Set.univ)
      (atObject x₀ O) (𝟙 V) rfl (Category.id_comp q) fun _ _ => trivial) := by
  intro K L i hi
  have : Mono i := hi
  have : Mono (O ◁ i) := ⟨fun f g h => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using h =≫ fst _ _) ((cancel_mono i).1 (by simpa using h =≫ snd _ _))⟩
  refine ⟨fun {a c} sq => ?_⟩
  let v := uncurry (c ≫ Subcomplex.ι _)
  let u := uncurry (a ≫ (mapsOver b q A).ι)
  have hac : atObject x₀ O ▷ K ≫ u = O ◁ i ≫ v := by
    have h := (uncurry_mapsOverMap _ _ _ a).symm.trans
      (congrArg uncurry (sq.w =≫ Subcomplex.ι _))
    rwa [Category.comp_id, Category.assoc, uncurry_natural_left] at h
  obtain ⟨w, hwq, hwi, hw₀, hwe⟩ := hq.exists_family_extension h₀ (O ◁ i)
    (nerve P ◁ fst O L ≫ b) ((α_ (nerve P) O K).inv ≫ u) v (by
      rw [Category.assoc, uncurry_mapsOver_comp]
      rfl) ((uncurry_mapsOver_comp c).trans rfl) (hac ▸ rfl) fun e ok =>
    (congrArg (fun k => IsCoCartesianEdge q (u.app _ ((e, O.σ 0 ok.1), k)))
      (const_app_one (A := nerve P ⊗ O) ok.2 (e, O.σ 0 ok.1))).mp
        ((hA _ (by
          rw [Category.assoc, uncurry_mapsOver_comp]
          rfl)).1 (lift_const_comp_uncurry_mem a ok.2) e ok.1)
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (P := (· ∈ A)) (π := q) (m := b) ((α_ _ _ _).hom ≫ w)
    (by rw [Category.assoc, hwq]; rfl) fun l => (hA _ (by
      rw [Category.assoc, Category.assoc, hwq]
      rfl)).2 fun e o => (congrArg (fun k => IsCoCartesianEdge q (w.app _ (e, O.σ 0 o, k)))
        (const_app_one (A := nerve P ⊗ O) l (e, O.σ 0 o))).mpr (hwe e (o, l))
  refine ⟨⟨⟨g, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (Subcomplex.ι _)]
    refine uncurry_injective ?_
    rw [Category.assoc, uncurry_natural_left, hg]
    exact congrArg ((α_ (nerve P) O K).hom ≫ ·) hwi
  · rw [← cancel_mono (Subcomplex.ι _)]
    refine uncurry_injective ?_
    refine (uncurry_mapsOverMap _ _ _ g).trans ?_
    rw [hg]
    exact hw₀

/-- Restriction to an initial object of the first variable is an equivalence, from the
infinity-category of the maps of two variables that send the edges in the first variable to
coCartesian edges to that of all maps of the second variable. -/
theorem isEquivalence_mapsOverMap_univ (hq : IsCoCartesianFibration q) (h₀ : IsInitial x₀) :
    IsEquivalence (mapsOverMap (p := b) (A' := Set.univ)
      (A := {a | ∀ e o, IsCoCartesianEdge q (a.app (op ⦋1⦌) (e, O.σ 0 o))})
      (atObject x₀ O) (𝟙 V) rfl (Category.id_comp q) fun _ _ => trivial) := by
  have := hq.1
  have : Quasicategory (mapsOver b q
    {a | ∀ e o, IsCoCartesianEdge q (a.app (op ⦋1⦌) (e, O.σ 0 o))} : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (mapsOver (atObject x₀ O ≫ b) q (Set.univ : Set (O ⟶ V)) : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  exact isEquivalence_of_trivialFibration _ fun n =>
    trivialFibrations_mapsOverMap_initial hq h₀ (fun _ _ => Iff.rfl) _
      (MorphismProperty.monomorphisms.infer_property _)

/-- Maps of two variables that send the edges in the first variable to coCartesian edges are
equivalent over the base if their restrictions to an initial object of the first variable are. -/
theorem areNaturallyEquivalentOver_of_initial (hq : IsCoCartesianFibration q) (h₀ : IsInitial x₀)
    {a a' : nerve P ⊗ O ⟶ V} (ha : ∀ e o, IsCoCartesianEdge q (a.app (op ⦋1⦌) (e, O.σ 0 o)))
    (ha' : ∀ e o, IsCoCartesianEdge q (a'.app (op ⦋1⦌) (e, O.σ 0 o))) (h : a ≫ q = a' ≫ q)
    (e : AreNaturallyEquivalentOver q (atObject x₀ O ≫ a) (atObject x₀ O ≫ a')) :
    AreNaturallyEquivalentOver q a a' := by
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact areNaturallyEquivalentOver_of_isEquivalence_mapsOverMap
    (isEquivalence_mapsOverMap_univ hq h₀) ha ha' h rfl
      (by rwa [Category.comp_id, Category.comp_id])

/-- **Restriction to an initial object** of the first variable is an equivalence, from the
infinity-category of the maps of two variables in a set `A` that send the edges in the first
variable to coCartesian edges, to that of the maps that are equivalent to restrictions of maps in
`A`. -/
theorem isEquivalence_mapsOverMap_initial (hq : IsCoCartesianFibration q) (h₀ : IsInitial x₀)
    {p : O ⟶ nerve D} {A' : Set (O ⟶ V)} (hp : atObject x₀ O ≫ b = p)
    (hA : ∀ a ∈ A, a ≫ q = b → ∀ e o, IsCoCartesianEdge q (a.app (op ⦋1⦌) (e, O.σ 0 o)))
    {h : ∀ a ∈ A, atObject x₀ O ≫ a ≫ 𝟙 V ∈ A'}
    (ess : ∀ a' ∈ A', a' ≫ q = p →
      ∃ a ∈ A, a ≫ q = b ∧ AreNaturallyEquivalentOver q (atObject x₀ O ≫ a) a') :
    IsEquivalence (mapsOverMap (atObject x₀ O) (𝟙 V) hp (Category.id_comp q) h) := by
  subst hp
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isEquivalence_mapsOverMap_of_subset (isEquivalence_mapsOverMap_univ hq h₀) hA
    (fun _ _ _ => trivial) fun a' ha' hp => ?_
  obtain ⟨a, ha, hab, e⟩ := ess a' ha' hp
  exact ⟨a, ha, hab, by rwa [Category.comp_id]⟩

end Initial

end InfinityCat
