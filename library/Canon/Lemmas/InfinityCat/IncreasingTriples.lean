import Canon.Lemmas.InfinityCat.LastVertexMaps
import Canon.Lemmas.InfinityCat.OrderedElementsVertices

/-!
# Sets of increasing triples of vertices

The only set of increasing triples of vertices of `[n]` is the empty one for `n ≤ 1`, and there are
two such sets for `n = 2`.  So these sets give an infinity-category over `N(Δᵒᵖ)` with the
properties of a left action of the trivial monoidal infinity-category on a point, except that the
Segal condition fails for `[2]`.

## Main results

* `InfinityCat.IncreasingTriples.isIsofibration_proj`: it is an isofibration over `N(Δᵒᵖ)`.
* `InfinityCat.IncreasingTriples.segal`: the Segal condition of a left action for `n ≤ 1`.
* `InfinityCat.IncreasingTriples.not_isEquivalence_two`: it fails for `n = 2`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace IncreasingTriples

/-- The vertices of an object of the simplex category. -/
abbrev Vertices (b : (DeltaN.{0} 1)ᵒᵖ) : Type := Fin ((b.unop.shape 0).len + 1)

/-- The sets of increasing triples of vertices, ordered by inclusion; a map of the simplex
category gives the preimages. -/
def sets : (DeltaN.{0} 1)ᵒᵖ ⥤ PartOrd.{0} where
  obj b := PartOrd.of {R : Set (Vertices b × Vertices b × Vertices b) //
    ∀ t ∈ R, t.1 < t.2.1 ∧ t.2.1 < t.2.2}
  map f := PartOrd.ofHom
    { toFun := fun R => ⟨Prod.map (f.unop 0).toOrderHom
          (Prod.map (f.unop 0).toOrderHom (f.unop 0).toOrderHom) ⁻¹' R.1, fun _ ht =>
        ⟨(f.unop 0).toOrderHom.monotone.reflect_lt (R.2 _ ht).1,
          (f.unop 0).toOrderHom.monotone.reflect_lt (R.2 _ ht).2⟩⟩
      monotone' := fun _ _ h => Set.preimage_mono h }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The infinity-category of the sets of increasing triples over `N(Δᵒᵖ)`. -/
abbrev proj : nerve (OrderedElements sets) ⟶ NDelta.{0} 1 :=
  nerveMap (OrderedElements.π sets)

/-- The object `[k]`. -/
abbrev level (k : ℕ) : (DeltaN.{0} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋k⦌)

/-- The projection is an isofibration. -/
theorem isIsofibration_proj : IsIsofibration proj := by
  refine ⟨inferInstance, inferInstanceAs (Quasicategory (nerve (DeltaN.{0} 1)ᵒᵖ)),
    innerFibration_nerveMap _, fun x y f hf => ?_⟩
  obtain ⟨⟨b, R⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨w, hfw⟩ : ∃ w : b ⟶ b', f.edge = ComposableArrows.mk₁ w := by
    refine ⟨nerve.homEquiv (Edge.mk f.edge (f.src_eq.trans (ComposableArrows.ext₀ rfl))
      f.tgt_eq : (nerve _).Edge (nerveEquiv.symm _) (nerveEquiv.symm _)), ?_⟩
    exact (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _)).symm
  have hw : IsIso w := (congrArg (fun t : ComposableArrows _ 1 => IsIso t.hom) hfw).mp
    ((nerve.nonempty_invStruct_iff f).1 hf)
  let e : (⟨b, R⟩ : OrderedElements sets) ⟶ ⟨b', sets.map w R⟩ := ⟨w, le_rfl⟩
  have he : IsIso e := by
    refine ⟨⟨inv w, le_of_eq ((OrderedElements.map_map_apply _ _ _ _).trans ?_)⟩,
      Subtype.ext (IsIso.hom_inv_id w), Subtype.ext (IsIso.inv_hom_id w)⟩
    rw [IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨nerveEquiv.symm _, nerve.edgeMk e, nerve.nonempty_invStruct_edgeMk e,
    (nerveMap_app_mk₁ _ _).trans hfw.symm⟩

/-- For `k ≤ 1` there is one set of increasing triples. -/
theorem subsingleton_sets {k : ℕ} (hk : k ≤ 1) : Subsingleton (sets.obj (level k)) := by
  have h (R : sets.obj (level k)) : R.1 = ∅ := Set.eq_empty_of_forall_notMem fun t ht => by
    have h₁ : (t.1 : ℕ) < t.2.1 := (R.2 t ht).1
    have h₂ : (t.2.1 : ℕ) < t.2.2 := (R.2 t ht).2
    have h₃ : (t.2.2 : ℕ) < k + 1 := t.2.2.isLt
    omega
  exact ⟨fun R R' => Subtype.ext ((h R).trans (h R').symm)⟩

/-- Maps to the fibre over `[k]` are equal for `k ≤ 1`. -/
theorem hom_fibre_eq {k : ℕ} (hk : k ≤ 1) {K : SSet.{0}}
    (f g : K ⟶ (fibre proj (nerveEquiv.symm (level k)) : SSet.{0})) : f = g := by
  have := subsingleton_sets hk
  have : Quiver.IsThin (OrderedElements.Fibre sets (level k)) := fun _ _ => inferInstance
  exact (cancel_mono (OrderedElements.fibreIso sets (level k)).inv).1
    (OrderedElements.hom_ext_nerve fun _ => ComposableArrows.ext₀
      (OrderedElements.Fibre.ext (Subsingleton.elim _ _)))

/-- The last vertex of `[k]`, as a morphism. -/
abbrev lastVertex (k : ℕ) : level k ⟶ level 0 :=
  Quiver.Hom.op (X := DeltaN.of fun _ => ⦋0⦌) (Y := DeltaN.of fun _ => ⦋k⦌)
    fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)

/-- The Segal condition of a left action on a point holds for `n ≤ 1`, for any map that is the
projection. -/
theorem segal_of_eq {n : ℕ} (hn : n ≤ 1) {q : nerve (OrderedElements sets) ⟶ NDelta.{0} 1}
    (hq : q = proj) (h : proj ≫ 𝟙 _ = q) :
    ∃ F : (fibre q (nerveEquiv.symm (level n)) : SSet.{0}) ⟶ fibre q (nerveEquiv.symm (level 0)),
      IsAssociatedFunctor q (nerve.edgeMk (lastVertex n)) F ∧
        IsEquivalence (lift (fibreMap proj h (nerveEquiv.symm (level n))) F) := by
  subst hq
  refine ⟨OrderedElements.pushMap sets (lastVertex n),
    OrderedElements.isAssociatedFunctor_pushMap sets _, ?_⟩
  have hi : IsIso (lift (fibreMap proj h (nerveEquiv.symm (level n)))
      (OrderedElements.pushMap sets (lastVertex n))) :=
    ⟨const (OrderedElements.fibrePoint (level n) ⟨∅, fun _ h => h.elim⟩), hom_fibre_eq hn _ _,
      CartesianMonoidalCategory.hom_ext _ _
        (LastVertexMaps.hom_fibre_eq (fun _ _ _ h => h) _ _) (hom_fibre_eq zero_le_one _ _)⟩
  exact @isEquivalence_of_isIso _ _ _ hi
    (@quasicategory_fibre _ _ _ (OrderedElements.isCoCartesianFibration_nerveMap_π sets).1 _)

/-- The Segal condition of a left action on a point holds for `n ≤ 1`. -/
theorem segal {n : ℕ} (hn : n ≤ 1) :
    ∃ F : (fibre (proj ≫ 𝟙 _) (NDelta.pt fun _ => ⦋n⦌) : SSet.{0}) ⟶
        tensoredUnderlying (𝟙 _) proj,
      IsAssociatedFunctor (proj ≫ 𝟙 _)
          (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) F ∧
        IsEquivalence (lift (fibreMap proj rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) :=
  segal_of_eq hn (Category.comp_id _) rfl

/-- The Segal condition fails for `n = 2`, for any map that is the projection: there are two sets
of increasing triples. -/
theorem not_isEquivalence_two_of_eq {q : nerve (OrderedElements sets) ⟶ NDelta.{0} 1}
    (hq : q = proj) (h : proj ≫ 𝟙 _ = q)
    (F : (fibre q (nerveEquiv.symm (level 2)) : SSet.{0}) ⟶ fibre q (nerveEquiv.symm (level 0))) :
    ¬ IsEquivalence (lift (fibreMap proj h (nerveEquiv.symm (level 2))) F) := by
  subst hq
  rintro ⟨-, -, G, hG, -⟩
  let v (R : sets.obj (level 2)) : (fibre proj (nerveEquiv.symm (level 2)) : SSet.{0}) _⦋0⦌ :=
    OrderedElements.fibrePoint (level 2) R
  have hv (R R' : sets.obj (level 2)) : v R = v R' := by
    have hc : const (X := Δ[0]) (v R) ≫ lift (fibreMap proj h (nerveEquiv.symm (level 2))) F =
        const (v R') ≫ lift (fibreMap proj h (nerveEquiv.symm (level 2))) F :=
      CartesianMonoidalCategory.hom_ext _ _
        (LastVertexMaps.hom_fibre_eq (fun _ _ _ h => h) _ _) (hom_fibre_eq zero_le_one _ _)
    have h₁ := congrArg (fun φ : Δ[0] ⟶ _ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hc
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, const_app_vertex, const_app_vertex] at h₁
    exact (OrderedElements.app_eq_of_areNaturallyEquivalent sets hG (v R)).trans
      ((congrArg (G.app (op ⦋0⦌)) h₁).trans
        (OrderedElements.app_eq_of_areNaturallyEquivalent sets hG (v R')).symm)
  have h₂ := (OrderedElements.fibrePoint_bijective sets (level 2)).1
    (hv ⟨∅, fun _ h => h.elim⟩ ⟨{(0, 1, 2)}, fun t ht => by
      obtain rfl := Set.mem_singleton_iff.1 ht
      decide⟩)
  exact (congrArg (fun R : sets.obj (level 2) =>
    ((0, 1, 2) : Vertices (level 2) × Vertices (level 2) × Vertices (level 2)) ∈ R.1) h₂).mpr rfl

/-- The Segal condition of a left action on a point fails for `n = 2`. -/
theorem not_isEquivalence_two
    (F : (fibre (proj ≫ 𝟙 _) (NDelta.pt fun _ : Fin 1 => ⦋2⦌) : SSet.{0}) ⟶
      tensoredUnderlying (𝟙 _) proj) :
    ¬ IsEquivalence (lift (fibreMap proj rfl (NDelta.pt fun _ : Fin 1 => ⦋2⦌)) F) :=
  not_isEquivalence_two_of_eq (Category.comp_id _) rfl F

end IncreasingTriples

end InfinityCat
