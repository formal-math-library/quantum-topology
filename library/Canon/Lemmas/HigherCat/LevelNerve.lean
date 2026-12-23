import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Nerves of simplicial categories

The chains of `n` arrows in the levels of a simplicial category form a simplicial set.  A functor of
simplicial categories acts on these by weak equivalences if it has an inverse up to homotopy on the
objects and the arrows.  The inverse and the homotopies need not respect composition.

## Main definitions

* `HigherCat.levelNerve 𝒞`: the nerve of a simplicial category, a simplicial object of simplicial
  sets, with the chains of `n` arrows in degree `n`.
* `HigherCat.IsLevelHomotopic F G`: homotopic families of maps of the objects and the arrows.

## Main results

* `HigherCat.isWeakEquivalence_levelNerveMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

noncomputable section

namespace HigherCat

section Chains

variable {C C' D D' : Type u} [Category.{u} C] [Category.{u} C'] [Category.{u} D] [Category.{u} D']
  {n : ℕ}

/-- The images of the objects and of the single arrows of a chain, under a map that need not respect
composition, form a chain. -/
def chainMap (F : C ⥤q D) (x : ComposableArrows C n) : ComposableArrows D n :=
  .mkOfObjOfMapSucc (fun i => F.obj (x.obj i)) fun i => F.map (x.map (homOfLE i.castSucc_le_succ))

/-- The single arrows of the image of a chain. -/
theorem chainMap_map' (F : C ⥤q D) (x : ComposableArrows C n) (i : ℕ) (hi : i < n) :
    (chainMap F x).map' i (i + 1) = F.map (x.map' i (i + 1)) :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi

/-- The image of a chain under a functor is the composite. -/
theorem chainMap_toPrefunctor (F : C ⥤ D) (x : ComposableArrows C n) :
    chainMap F.toPrefunctor x = x ⋙ F :=
  ComposableArrows.ext (fun _ => rfl) fun i hi =>
    (conj_eqToHom_iff_heq _ _ rfl rfl).2 (heq_of_eq (chainMap_map' F.toPrefunctor x i hi))

/-- The image of a chain under a composite. -/
theorem chainMap_comp (F : C ⥤q D) (G : D ⥤q D') (x : ComposableArrows C n) :
    chainMap (F ⋙q G) x = chainMap G (chainMap F x) :=
  ComposableArrows.ext (fun _ => rfl) fun i hi =>
    (conj_eqToHom_iff_heq _ _ rfl rfl).2 <| heq_of_eq <| (chainMap_map' (F ⋙q G) x i hi).trans <|
      (congrArg G.map (chainMap_map' F x i hi)).symm.trans (chainMap_map' G _ i hi).symm

/-- Images of chains are natural. -/
theorem chainMap_natural {F : C ⥤q D} {F' : C' ⥤q D'} {A : C ⥤ C'} {B : D ⥤ D'}
    (h : F ⋙q B.toPrefunctor = A.toPrefunctor ⋙q F') (x : ComposableArrows C n) :
    chainMap F' (x ⋙ A) = chainMap F x ⋙ B := by
  rw [← chainMap_toPrefunctor, ← chainMap_toPrefunctor, ← chainMap_comp, ← chainMap_comp, h]

end Chains

/-- The nerve of a simplicial category: in degree `n` the simplicial set of the chains of `n` arrows
in the levels. -/
abbrev levelNerve (𝒞 : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  (𝒞 ⋙ nerveFunctor).flip

variable {𝒞 𝒟 : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- The map of nerves of a functor of simplicial categories. -/
abbrev levelNerveMap (Φ : 𝒞 ⟶ 𝒟) : levelNerve 𝒞 ⟶ levelNerve 𝒟 :=
  (flipFunctor _ _ _).map (Functor.whiskerRight Φ nerveFunctor)

/-- Two natural families of maps of the objects and the arrows, which need not respect composition,
are homotopic if a natural family over the interval joins them. -/
def IsLevelHomotopic (F G : ∀ L, 𝒞.obj L ⥤q 𝒟.obj L) : Prop :=
  ∃ H : ∀ L, (Δ[1] : SSet.{u}).obj L → 𝒞.obj L ⥤q 𝒟.obj L,
    (∀ {L L'} (α : L ⟶ L') β, H L β ⋙q (𝒟.map α).toFunctor.toPrefunctor =
      (𝒞.map α).toFunctor.toPrefunctor ⋙q H L' ((Δ[1] : SSet.{u}).map α β)) ∧
    (∀ L, H L (SSet.stdSimplex.const 1 0 L) = F L) ∧
    ∀ L, H L (SSet.stdSimplex.const 1 1 L) = G L

/-- Homotopic families act by homotopic maps on the chains of arrows. -/
theorem IsLevelHomotopic.mk_eq {F G : ∀ L, 𝒞.obj L ⥤q 𝒟.obj L} (h : IsLevelHomotopic F G)
    {N : SimplexCategoryᵒᵖ} {f g : (levelNerve 𝒞).obj N ⟶ (levelNerve 𝒟).obj N}
    (hf : ∀ L (x : ComposableArrows (𝒞.obj L) N.unop.len), f.app L x = chainMap (F L) x)
    (hg : ∀ L (x : ComposableArrows (𝒞.obj L) N.unop.len), g.app L x = chainMap (G L) x) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  obtain ⟨H, hH, h₀, h₁⟩ := h
  refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds {
    app L := TypeCat.ofHom
      fun z : ComposableArrows (𝒞.obj L) N.unop.len × (Δ[1] : SSet.{u}).obj L =>
        chainMap (H L z.2) z.1
    naturality L L' α := ?_ } ?_ ?_)
  · ext z : 3
    exact chainMap_natural (hH α z.2) z.1
  · ext L x : 5
    exact (congrArg (chainMap · x) (h₀ L)).trans (hf L x).symm
  · ext L x : 5
    exact (congrArg (chainMap · x) (h₁ L)).trans (hg L x).symm

/-- A natural path of endomorphisms that begins at the identities acts by a homotopy on the arrows
that follow them. -/
theorem isLevelHomotopic_comp {s : ∀ L, (Δ[1] : SSet.{u}).obj L → ∀ J : 𝒞.obj L, J ⟶ J}
    (hs : ∀ {L L'} (α : L ⟶ L') β J, (𝒞.map α).toFunctor.map (s L β J) =
      s L' ((Δ[1] : SSet.{u}).map α β) ((𝒞.map α).toFunctor.obj J))
    (h₀ : ∀ L J, s L (SSet.stdSimplex.const 1 0 L) J = 𝟙 J)
    {g : ∀ L {J K : 𝒞.obj L}, (J ⟶ K) → (J ⟶ K)}
    (h₁ : ∀ L {J K : 𝒞.obj L} (f : J ⟶ K), s L (SSet.stdSimplex.const 1 1 L) J ≫ f = g L f) :
    IsLevelHomotopic (fun L => 𝟭q (𝒞.obj L)) fun L => ⟨fun J => J, g L⟩ :=
  ⟨fun L β => ⟨fun J => J, fun {J _} f => s L β J ≫ f⟩,
    fun α β => Prefunctor.ext (fun _ => rfl) fun J _ f =>
      ((𝒞.map α).toFunctor.map_comp _ f).trans (congrArg (· ≫ _) (hs α β J)),
    fun L => Prefunctor.ext (fun _ => rfl) fun J _ f =>
      (congrArg (· ≫ f) (h₀ L J)).trans (Category.id_comp f),
    fun L => Prefunctor.ext (fun _ => rfl) fun _ _ f => h₁ L f⟩

/-- **A functor of simplicial categories with an inverse up to homotopy on the objects and the
arrows acts by weak equivalences on the chains of arrows.**  The inverse and the homotopies need not
respect composition. -/
theorem isWeakEquivalence_levelNerveMap (Φ : 𝒞 ⟶ 𝒟) (R : ∀ L, 𝒟.obj L ⥤q 𝒞.obj L)
    (hR : ∀ {L L'} (α : L ⟶ L'), R L ⋙q (𝒞.map α).toFunctor.toPrefunctor =
      (𝒟.map α).toFunctor.toPrefunctor ⋙q R L')
    (h : IsLevelHomotopic (fun L => 𝟭q (𝒞.obj L)) fun L => (Φ.app L).toFunctor.toPrefunctor ⋙q R L)
    (h' : IsLevelHomotopic (fun L => 𝟭q (𝒟.obj L)) fun L => R L ⋙q (Φ.app L).toFunctor.toPrefunctor)
    (N : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((levelNerveMap Φ).app N) := by
  refine isWeakEquivalence_of_homotopyInverse _ {
    app L := TypeCat.ofHom fun x : ComposableArrows (𝒟.obj L) N.unop.len => chainMap (R L) x
    naturality L L' α := ?_ } (h.mk_eq (fun L x => ?_) fun L x => ?_).symm
      (h'.mk_eq (fun L x => ?_) fun L x => ?_).symm
  · ext x : 3
    exact chainMap_natural (hR α) x
  · exact (chainMap_toPrefunctor (𝟭 _) x).symm
  · exact (congrArg (chainMap (R L)) (chainMap_toPrefunctor _ x)).symm.trans
      (chainMap_comp _ _ x).symm
  · exact (chainMap_toPrefunctor (𝟭 _) x).symm
  · exact (chainMap_toPrefunctor _ _).symm.trans (chainMap_comp _ _ x).symm

end HigherCat

end
