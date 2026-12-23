/-
Properties of the reverse of a monoidal infinity-category.
-/
import Canon.InfinityCat.ReversedMonoidal
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.DeltaBaseChange

/-!
# The reverse of a monoidal infinity-category is monoidal

Reversing linear orders is an involution of `N((Δⁿ)ᵒᵖ)`, so a map and its reverse form a
pullback square over it.  It exchanges the two cells of `[2]` and fixes the edge of the map
`[1] → [2]` with image `{0, 2}`, so tensor products of the reverse are those with the two
variables exchanged.

## Main results

* `InfinityCat.NDelta.reverse_reverse`: the reversal is an involution.
* `InfinityCat.IsDeltaMonoidal.reversedMonoidal`: the reverse is monoidal.
* `InfinityCat.IsMonoidalProduct.exists_reversedMonoidal`: its tensor products.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The reversal of linear orders is an involution. -/
theorem DeltaN.reverse_comp_reverse (n : ℕ) :
    DeltaN.reverse.{u} n ⋙ DeltaN.reverse n = 𝟭 (DeltaN.{u} n) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  funext k
  exact SimplexCategory.rev_map_rev_map (f k)

/-- The reversal of `N((Δⁿ)ᵒᵖ)` is an involution. -/
theorem NDelta.reverse_reverse (n : ℕ) :
    NDelta.reverse.{u} n ≫ NDelta.reverse n = 𝟙 (NDelta.{u} n) := by
  have h : (DeltaN.reverse.{u} n).op ⋙ (DeltaN.reverse n).op = 𝟭 _ :=
    congrArg Functor.op (DeltaN.reverse_comp_reverse.{u} n)
  change nerveMap (DeltaN.reverse.{u} n).op ≫ nerveMap (DeltaN.reverse n).op = _
  ext Δ x
  exact (Functor.assoc (x : Fin _ ⥤ (DeltaN.{u} n)ᵒᵖ) _ _).trans
    ((congrArg (Functor.comp (x : Fin _ ⥤ (DeltaN.{u} n)ᵒᵖ)) h).trans (Functor.comp_id _))

instance (n : ℕ) : IsIso (NDelta.reverse.{u} n) :=
  ⟨NDelta.reverse n, NDelta.reverse_reverse n, NDelta.reverse_reverse n⟩

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- A map and its reverse form a pullback square over the reversal. -/
theorem isPullback_reversedMonoidal (p : C ⟶ NDelta.{u} 1) :
    IsPullback (𝟙 C) (reversedMonoidal p) p (NDelta.reverse 1) :=
  IsPullback.of_horiz_isIso ⟨by
    rw [reversedMonoidal, Category.assoc, NDelta.reverse_reverse, Category.comp_id,
      Category.id_comp]⟩

/-- The reverse of a monoidal infinity-category is a monoidal infinity-category. -/
theorem IsDeltaMonoidal.reversedMonoidal (hp : IsDeltaMonoidal 1 p) :
    IsDeltaMonoidal 1 (reversedMonoidal p) := by
  refine isDeltaMonoidal_of_isPullback_nerveMap (DeltaN.reverse.{u} 1)
    (isPullback_reversedMonoidal p) hp rfl fun I => ⟨Equiv.piCongrRight fun _ => Fin.revPerm,
      fun c j x => ?_⟩
  change Fin 2 at x
  change (((SimplexCategory.rev.map (SimplexCategory.mkOfSucc (c j))).toOrderHom x : ℕ)) =
    ((c j).rev : ℕ) + x
  rw [SimplexCategory.rev_map_apply]
  have hc := (c j).isLt
  fin_cases x
  · change ((I j).len + 1 - ((c j : ℕ) + 1 + 1)) = (I j).len - ((c j : ℕ) + 1) + 0
    omega
  · change ((I j).len + 1 - ((c j : ℕ) + 1)) = (I j).len - ((c j : ℕ) + 1) + 1
    omega

/-- In a pullback square a functor associated to the image of an edge gives one associated to
the edge, through any isomorphisms of the fibres that are induced by the top map. -/
theorem IsAssociatedFunctor.of_isPullback_named {X' X S' S : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {q : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' q g) {s s' : S' _⦋0⦌}
    {v v' : S _⦋0⦌} (f : Edge s s') (f' : Edge v v') (hf : g.app _ f.edge = f'.edge)
    (hs : g.app _ s = v) (hs' : g.app _ s' = v')
    {e : (fibre p' s : SSet.{u}) ≅ (fibre q v : SSet.{u})}
    (he : e.hom ≫ (fibre q v).ι = (fibre p' s).ι ≫ t)
    {e' : (fibre p' s' : SSet.{u}) ≅ (fibre q v' : SSet.{u})}
    (he' : e'.hom ≫ (fibre q v').ι = (fibre p' s').ι ≫ t)
    {F : (fibre q v : SSet.{u}) ⟶ (fibre q v' : SSet.{u})} (hF : IsAssociatedFunctor q f' F) :
    IsAssociatedFunctor p' f (e.hom ≫ F ≫ e'.inv) := by
  subst hs hs'
  obtain rfl : f' = f.map g := Edge.ext hf.symm
  obtain rfl : e = fibreIsoOfIsPullback sq s := Iso.ext <| by
    rw [← cancel_mono (fibre q _).ι, he, fibreIsoOfIsPullback_hom_ι]
  obtain rfl : e' = fibreIsoOfIsPullback sq s' := Iso.ext <| by
    rw [← cancel_mono (fibre q _).ι, he', fibreIsoOfIsPullback_hom_ι]
  exact hF.of_isPullback sq f

/-- The reversal fixes the vertices of `N(Δᵒᵖ)`. -/
theorem NDelta.reverse_app_pt (I : Fin 1 → SimplexCategory) :
    (NDelta.reverse.{u} 1).app _ (NDelta.pt I) = NDelta.pt I := by
  unfold NDelta.pt NDelta.reverse
  erw [nerveMap_app_mk₀]
  rfl

/-- The reversal fixes the edge of the map `[1] → [2]` with image `{0, 2}`. -/
theorem NDelta.reverse_app_edgeOf_δ_one :
    (NDelta.reverse.{u} 1).app _ (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge =
      (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge := by
  refine (nerveMap_app_mk₁ (DeltaN.reverse.{u} 1).op _).trans ?_
  refine DeltaN.mk₁_op_eq_of_val rfl _ _ fun j x x' hx => ?_
  obtain rfl : x = x' := Fin.ext hx
  change Fin 2 at x
  fin_cases x <;> rfl

/-- The reversal exchanges the edges of the two cells of `[2]`. -/
theorem NDelta.reverse_app_cellEdge_two (c : Fin 2) :
    (NDelta.reverse.{u} 1).app _
        (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => c).edge =
      (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋2⦌) fun _ => c.rev).edge := by
  refine (nerveMap_app_mk₁ (DeltaN.reverse.{u} 1).op _).trans ?_
  refine DeltaN.mk₁_op_eq_of_val rfl _ _ fun j x x' hx => ?_
  obtain rfl : x = x' := Fin.ext hx
  change Fin 2 at x
  fin_cases c <;> fin_cases x <;> rfl

/-- Inverse pairs stay inverse, up to natural equivalence, when transported along isomorphisms
and with the two factors of the product exchanged. -/
theorem areNaturallyEquivalent_swap_iso {A A' B B' : SSet.{u}} (e : A' ≅ A) (a : B' ≅ B)
    {F₀ F₁ : B ⟶ A} {G : A ⊗ A ⟶ B} (hη : AreNaturallyEquivalent (𝟙 _) (lift F₀ F₁ ≫ G))
    (hε : AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _)) :
    AreNaturallyEquivalent (𝟙 _) (lift (a.hom ≫ F₁ ≫ e.inv) (a.hom ≫ F₀ ≫ e.inv) ≫
        (β_ _ _).hom ≫ (e.hom ⊗ₘ e.hom) ≫ G ≫ a.inv) ∧
      AreNaturallyEquivalent (((β_ _ _).hom ≫ (e.hom ⊗ₘ e.hom) ≫ G ≫ a.inv) ≫
        lift (a.hom ≫ F₁ ≫ e.inv) (a.hom ≫ F₀ ≫ e.inv)) (𝟙 _) := by
  have hl : lift (a.hom ≫ F₁ ≫ e.inv) (a.hom ≫ F₀ ≫ e.inv) =
      a.hom ≫ lift F₀ F₁ ≫ (β_ A A).hom ≫ (e.inv ⊗ₘ e.inv) := by
    ext1 <;> simp
  have hid : (β_ A' A').hom ≫ (e.hom ⊗ₘ e.hom) ≫ (β_ A A).hom ≫ (e.inv ⊗ₘ e.inv) = 𝟙 _ := by
    ext1 <;> simp
  constructor
  · have h := (hη.comp_left a.hom).comp_right a.inv
    simp only [Category.comp_id, Category.assoc, Iso.hom_inv_id] at h
    have hl' : lift (a.hom ≫ F₁ ≫ e.inv) (a.hom ≫ F₀ ≫ e.inv) ≫ (β_ A' A').hom ≫
        (e.hom ⊗ₘ e.hom) = a.hom ≫ lift F₀ F₁ := by
      ext1 <;> simp
    rw [reassoc_of% hl']
    exact h
  · have h := (hε.comp_left ((β_ A' A').hom ≫ (e.hom ⊗ₘ e.hom))).comp_right
      ((β_ A A).hom ≫ (e.inv ⊗ₘ e.inv))
    simp only [Category.assoc, Category.id_comp] at h
    rw [hid] at h
    simp only [hl, Category.assoc, Iso.inv_hom_id_assoc]
    exact h

/-- The tensor products of the reverse are those of `p` with the two variables exchanged. -/
theorem IsMonoidalProduct.exists_reversedMonoidal
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T) :
    ∃ e : (deltaUnderlying 1 (InfinityCat.reversedMonoidal p) : SSet.{u}) ≅
        (deltaUnderlying 1 p : SSet.{u}),
      e.hom ≫ (deltaUnderlying 1 p).ι =
          (deltaUnderlying 1 (InfinityCat.reversedMonoidal p)).ι ∧
        IsMonoidalProduct (InfinityCat.reversedMonoidal p)
          ((β_ _ _).hom ≫ (e.hom ⊗ₘ e.hom) ≫ T ≫ e.inv) := by
  obtain ⟨hp, F₀, F₁, D, G, h₀, h₁, hD, hη, hε, hT'⟩ := hT
  have sq := isPullback_reversedMonoidal p
  obtain ⟨e, he⟩ : ∃ e : (deltaUnderlying 1 (InfinityCat.reversedMonoidal p) : SSet.{u}) ≅
      (deltaUnderlying 1 p : SSet.{u}), e.hom ≫ (deltaUnderlying 1 p).ι =
        (deltaUnderlying 1 (InfinityCat.reversedMonoidal p)).ι ≫ 𝟙 C :=
    exists_fibre_iso_of_isPullback sq (NDelta.reverse_app_pt fun _ => ⦋1⦌)
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback sq (s := NDelta.pt fun _ => ⦋2⦌)
    (NDelta.reverse_app_pt fun _ => ⦋2⦌)
  have hswap := areNaturallyEquivalent_swap_iso e a hη hε
  refine ⟨e, he.trans (Category.comp_id _), hp.reversedMonoidal, a.hom ≫ F₁ ≫ e.inv,
    a.hom ≫ F₀ ≫ e.inv, a.hom ≫ D ≫ e.inv, (β_ _ _).hom ≫ (e.hom ⊗ₘ e.hom) ≫ G ≫ a.inv,
    IsAssociatedFunctor.of_isPullback_named sq _ _ (NDelta.reverse_app_cellEdge_two 0)
      (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _) ha he h₁,
    IsAssociatedFunctor.of_isPullback_named sq _ _ (NDelta.reverse_app_cellEdge_two 1)
      (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _) ha he h₀,
    IsAssociatedFunctor.of_isPullback_named sq _ _ NDelta.reverse_app_edgeOf_δ_one
      (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _) ha he hD, hswap.1, hswap.2, ?_⟩
  have h := (hT'.comp_left ((β_ (deltaUnderlying 1 (InfinityCat.reversedMonoidal p) : SSet.{u})
    (deltaUnderlying 1 (InfinityCat.reversedMonoidal p) : SSet.{u})).hom ≫
      (e.hom ⊗ₘ e.hom))).comp_right e.inv
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

end InfinityCat
