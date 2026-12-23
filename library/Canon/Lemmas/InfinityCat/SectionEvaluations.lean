import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace

/-!
# Evaluations are the only natural maps out of section spaces

Families of sections of a map `q : X ⟶ K` with parameters in `T` are the maps `K ⊗ T ⟶ X` over
`K`.  So a map from the section spaces to the total spaces that is natural in `q` is determined by
its value at the tautological family of the projection from `K ⊗ T`, and it is the evaluation at a
vertex of `K`.

## Main definitions and results

* `InfinityCat.sectionSpace.map`: the map of section spaces of a map over `K`, with
  `InfinityCat.sectionSpace.map_eval`.
* `InfinityCat.sectionSpace.existsUnique_eq_eval`: a natural map is the evaluation at one vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.sectionSpace

variable {K X Y : SSet.{u}}

/-- Families over the projection to `K` are families of sections. -/
theorem range_curry_le {T : SSet.{u}} {q : X ⟶ K} {H : K ⊗ T ⟶ X} (h : H ≫ q = fst K T) :
    Subcomplex.range (curry H) ≤ sectionSpace q := by
  rintro d _ ⟨t, rfl⟩
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨d.unop.const ⦋0⦌ 0, ?_⟩
  have e : curry H ≫ (ihom K).map q = SSet.const (homVertexEquiv K K (𝟙 K)) := by
    rw [← MonoidalClosed.curry_natural_right, h, CatTransfer.curry_fst_eq_const]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d) t).symm

/-- The evaluation of all sections lies over the base. -/
theorem uncurry_ι_comp (q : X ⟶ K) : uncurry (sectionSpace q).ι ≫ q = fst K _ := by
  rw [← MonoidalClosed.uncurry_natural_right, CatTransfer.sectionSpace_ι_comp,
    MonoidalClosed.uncurry_curry]

/-- The family of sections that a map from `K ⊗ T` over `K` is. -/
def ofFamily {T : SSet.{u}} {q : X ⟶ K} (H : K ⊗ T ⟶ X) (h : H ≫ q = fst K T) :
    T ⟶ (sectionSpace q : SSet.{u}) :=
  Subcomplex.lift (curry H) (range_curry_le h)

/-- The map of section spaces of a map over `K`. -/
def map {q : X ⟶ K} {q' : Y ⟶ K} (f : X ⟶ Y) (hf : f ≫ q' = q) :
    (sectionSpace q : SSet.{u}) ⟶ (sectionSpace q' : SSet.{u}) :=
  ofFamily (uncurry (sectionSpace q).ι ≫ f) (by rw [Category.assoc, hf, uncurry_ι_comp])

theorem ofFamily_ι {T : SSet.{u}} {q : X ⟶ K} (H : K ⊗ T ⟶ X) (h : H ≫ q = fst K T) :
    ofFamily H h ≫ (sectionSpace q).ι = curry H :=
  Subcomplex.lift_ι _ _

theorem map_ι {q : X ⟶ K} {q' : Y ⟶ K} (f : X ⟶ Y) (hf : f ≫ q' = q) :
    map f hf ≫ (sectionSpace q').ι = (sectionSpace q).ι ≫ (ihom K).map f := by
  rw [map, ofFamily_ι, MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]

/-- The evaluation of a family of sections is its restriction to the vertex. -/
theorem ofFamily_eval {T : SSet.{u}} {q : X ⟶ K} (H : K ⊗ T ⟶ X) (h : H ≫ q = fst K T)
    (k : K _⦋0⦌) : ofFamily H h ≫ eval q k = lift (SSet.const k) (𝟙 T) ≫ H := by
  have e : lift (SSet.const k) (ofFamily H h) =
      lift (SSet.const k) (𝟙 T) ≫ K ◁ ofFamily H h := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [eval, ← Category.assoc, comp_lift, comp_const, Category.comp_id, e, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, ofFamily_ι, MonoidalClosed.uncurry_curry]

/-- Evaluation at a vertex is natural. -/
theorem map_eval {q : X ⟶ K} {q' : Y ⟶ K} (f : X ⟶ Y) (hf : f ≫ q' = q) (k : K _⦋0⦌) :
    map f hf ≫ eval q' k = eval q k ≫ f := by
  rw [map, ofFamily_eval, eval, Category.assoc]

/-- **Evaluations are the only natural maps.**  A map from the section space of every map to `K` to
its total space that is natural for maps over `K` is the evaluation at exactly one vertex. -/
theorem existsUnique_eq_eval (τ : ∀ (X : SSet.{u}) (q : X ⟶ K), (sectionSpace q : SSet.{u}) ⟶ X)
    (hτ : ∀ {X Y : SSet.{u}} {q : X ⟶ K} {q' : Y ⟶ K} (f : X ⟶ Y) (hf : f ≫ q' = q),
      map f hf ≫ τ Y q' = τ X q ≫ f) :
    ∃! k : K _⦋0⦌, ∀ (X : SSet.{u}) (q : X ⟶ K), τ X q = sectionSpace.eval q k := by
  -- the value at the tautological family, natural in the parameters
  obtain ⟨c, hdef⟩ : ∃ c : ∀ T : SSet.{u}, T ⟶ K ⊗ T, ∀ T : SSet.{u},
      ofFamily (𝟙 (K ⊗ T)) (Category.id_comp _) ≫ τ _ (fst K T) = c T := ⟨_, fun _ => rfl⟩
  have hc {S T : SSet.{u}} (g : S ⟶ T) : c S ≫ K ◁ g = g ≫ c T := by
    have h : ofFamily (𝟙 (K ⊗ S)) (Category.id_comp _) ≫ map (K ◁ g) (whiskerLeft_fst K g) =
        g ≫ ofFamily (𝟙 (K ⊗ T)) (Category.id_comp (fst K T)) := by
      rw [← cancel_mono (sectionSpace (fst K T)).ι, Category.assoc, map_ι, ← Category.assoc,
        ofFamily_ι, Category.assoc, ofFamily_ι, ← MonoidalClosed.curry_natural_right,
        ← MonoidalClosed.curry_natural_left, Category.id_comp, Category.comp_id]
    rw [← hdef, ← hdef, Category.assoc, ← hτ (K ◁ g) (whiskerLeft_fst K g), ← Category.assoc, h,
      Category.assoc]
  let k : K _⦋0⦌ := SSet.yonedaEquiv (c Δ[0] ≫ fst _ _)
  have hfst (T : SSet.{u}) : c T ≫ fst _ _ = SSet.const k := by
    have h := congrArg (· ≫ fst _ _) (hc (stdSimplex.isTerminalObj₀.from T))
    simp only [Category.assoc, whiskerLeft_fst] at h
    rw [h, ← comp_const (stdSimplex.isTerminalObj₀.from T)]
    congr 1
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const]
  have hn {S T : SSet.{u}} (g : S ⟶ T) : (c S ≫ snd _ _) ≫ g = g ≫ c T ≫ snd _ _ := by
    rw [← Category.assoc g, ← hc g, Category.assoc, Category.assoc, whiskerLeft_snd]
  have hv (T : SSet.{u}) (v : T _⦋0⦌) : (c T ≫ snd _ _).app _ v = v := by
    have h := congrArg SSet.yonedaEquiv (hn (SSet.yonedaEquiv.symm v))
    rw [stdSimplex.isTerminalObj₀.hom_ext (c Δ[0] ≫ snd _ _) (𝟙 _), Category.id_comp,
      Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h.symm
  have hΔ (n : ℕ) : c Δ[n] ≫ snd _ _ = 𝟙 Δ[n] := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    let φ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop i).op
    have h := (NatTrans.naturality_apply (c Δ[n] ≫ snd _ _) φ y).symm.trans (hv _ _)
    exact congrArg (fun z => stdSimplex.asOrderHom z 0) h
  have hsnd (T : SSet.{u}) : c T ≫ snd _ _ = 𝟙 T := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    obtain ⟨⟨n⟩⟩ := d
    have h := congrArg SSet.yonedaEquiv (hn (SSet.yonedaEquiv.symm y))
    rw [hΔ, Category.id_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at h
    exact h.symm
  have hcT (T : SSet.{u}) : c T = lift (SSet.const k) (𝟙 T) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [hfst, lift_fst]) (by rw [hsnd, lift_snd])
  refine ⟨k, fun X q => ?_, fun k' hk' => ?_⟩
  · have h : ofFamily (𝟙 (K ⊗ (sectionSpace q : SSet.{u}))) (Category.id_comp _) ≫
        map (uncurry (sectionSpace q).ι) (uncurry_ι_comp q) = 𝟙 _ := by
      rw [← cancel_mono (sectionSpace q).ι, Category.assoc, map_ι, ← Category.assoc, ofFamily_ι,
        ← MonoidalClosed.curry_natural_right, Category.id_comp, MonoidalClosed.curry_uncurry,
        Category.id_comp]
    rw [← Category.id_comp (τ X q), ← h, Category.assoc, hτ, ← Category.assoc, hdef, hcT]
    rfl
  · have h := congrArg (· ≫ fst _ _) ((hdef Δ[0]).trans (hcT _))
    rw [hk', ofFamily_eval, Category.comp_id] at h
    simp only [lift_fst] at h
    rw [← SSet.yonedaEquiv_const k', h, SSet.yonedaEquiv_const]

end InfinityCat.sectionSpace
