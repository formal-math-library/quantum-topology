/-
Homeomorphisms of a cylinder that are products on the boundary.
-/
import Canon.Lemmas.StatementNotions.OneBall.Maps
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Intervals
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses
import Canon.FurtherNotions.BlobComplex.Evaluation

/-!
# Homeomorphisms of a cylinder that are products on the boundary

Every family of homeomorphisms of the unit interval has a product with `Y`, which is a family of
homeomorphisms of the cylinder `Y × [0, 1]`.  The families that are products on the boundary are
such products, composed with families of homeomorphisms that fix the boundary.

## Main definitions

* `FurtherNotions.BlobComplex.cylinderHomeos.mk`: the simplex given by a piecewise-linear family.
* `FurtherNotions.BlobComplex.cylinderHomeos.product`: the product of `Y` with a family of
  homeomorphisms of the interval.

## Main results

* `FurtherNotions.BlobComplex.exists_isProductFamily`, `FurtherNotions.BlobComplex.IsProductFamily.unique`:
  a family of homeomorphisms of the interval has exactly one product with `Y`.
* `FurtherNotions.BlobComplex.homeoSimplices_le`, `FurtherNotions.BlobComplex.homeoSimplices_eq`: the
  homeomorphisms that fix the boundary are products there; if `Y` has no boundary, these are all.
* `FurtherNotions.BlobComplex.exists_retraction`: the decomposition.
-/

open CategoryTheory Function Set Simplicial
open PLBlob

noncomputable section

namespace FurtherNotions.BlobComplex

variable {k : ℕ} {Y : Manifold k} {j : SimplexCategoryᵒᵖ}

namespace cylinderHomeos

theorem isPLFamily_eval (τ : (cylinderHomeos Y).obj j) : IsPLFamily (eval τ) := τ.2.1

theorem bijective_eval (τ : (cylinderHomeos Y).obj j) (t) : Bijective (eval τ t) :=
  ⟨(TopCat.toSSetObjEquiv _ j τ.1 t).1.2.injective, (TopCat.toSSetObjEquiv _ j τ.1 t).2⟩

theorem exists_eval_incl (τ : (cylinderHomeos Y).obj j) (t) : ∃ f : OneBall.unit ⟶ .unit,
    ∀ x, eval τ t (Manifold.incl _ x) = Y.cylinderHomeo f (Manifold.incl _ x) := τ.2.2 t

theorem ext {τ τ' : (cylinderHomeos Y).obj j} (h : eval τ = eval τ') : τ = τ' :=
  Subtype.ext <| (TopCat.toSSetObjEquiv _ j).injective <| ContinuousMap.ext fun t =>
    Subtype.ext <| Subtype.ext <| DFunLike.coe_injective (congrFun h t)

/-- The simplex given by a piecewise-linear family of bijections that are products on the
boundary. -/
def mk (f : stdSimplex ℝ (Fin (j.unop.len + 1)) → Y.cylinder .unit → Y.cylinder .unit)
    (hf : IsPLFamily f) (hb : ∀ t, Bijective (f t)) (h : ∀ t, ∃ g : OneBall.unit ⟶ .unit,
      ∀ x, f t (Manifold.incl _ x) = Y.cylinderHomeo g (Manifold.incl _ x)) :
    (cylinderHomeos Y).obj j :=
  have := isCompact_iff_compactSpace.1 (Y.cylinder .unit).isCompact
  have hc (t) : Continuous (f t) := hf.continuous_uncurry.comp (.prodMk_right t)
  ⟨(TopCat.toSSetObjEquiv _ j).symm
    ⟨fun t => ⟨⟨⟨f t, hc t⟩, (Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ (hb t))
        (hc t)).isOpenEmbedding⟩, (hb t).2⟩,
      .subtype_mk (.subtype_mk
        (ContinuousMap.continuous_of_continuous_uncurry _ hf.continuous_uncurry) _) _⟩,
    by simpa using hf, by simpa using h⟩

/-- The products of `Y` with a piecewise-linear family of maps of the interval. -/
theorem isPLFamily_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Set V}
    {f : T → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hf : IsPLFamily f) :
    IsPLFamily fun t (q : Y.cylinder .unit) => (⟨Fin.cons (f t (Y.cylinderHeight .unit q)).1
      (Y.cylinderProj .unit q).1, (f t (Y.cylinderHeight .unit q)).2, (Y.cylinderProj .unit q).2⟩ :
        Y.cylinder .unit) :=
  isPL_cons (IsPL.comp hf (isPL_prod_fst.prodMk ((Y.isPL_cylinderHeight .unit).comp isPL_prod_snd)))
    ((Y.isPL_cylinderProj .unit).comp isPL_prod_snd) fun _ => rfl

/-- An embedding of the interval that fixes the ends is a homeomorphism. -/
theorem exists_hom (σ : (embeddings {0, 1}).obj j) (t) :
    ∃ f : OneBall.unit ⟶ .unit, ⇑f.1 = σ.1 t :=
  (OneBall.exists_hom zero_lt_one zero_lt_one (σ.1 t) (σ.2.1.isPL t) (σ.2.2.1 t)
    (congrArg Subtype.val (σ.2.2.2 t 0 (.inl rfl)))
      (congrArg Subtype.val (σ.2.2.2 t 1 (.inr rfl)))).imp fun _ => funext

/-- The **product** of `Y` with a family of homeomorphisms of the interval. -/
def product (σ : (embeddings {0, 1}).obj j) : (cylinderHomeos Y).obj j :=
  mk _ (isPLFamily_product σ.2.1)
    (fun t => by
      obtain ⟨f, hf⟩ := exists_hom σ t
      simp only [← hf]
      exact EquivLike.bijective (Y.cylinderHomeo f))
    fun t => (exists_hom σ t).imp fun f hf x => by
      simp only [← hf]
      rfl

end cylinderHomeos

open cylinderHomeos

/-- A family of homeomorphisms of the interval has at most one product with `Y`. -/
theorem IsProductFamily.unique {m : ℕ} {σ : (embeddings ∅) _⦋m⦌}
    {τ τ' : (cylinderHomeos Y : SSet) _⦋m⦌} (h : IsProductFamily σ τ) (h' : IsProductFamily σ τ') :
    τ = τ' :=
  cylinderHomeos.ext <| funext₂ fun t q => Manifold.cylinder_ext
    (((h t).2 q).2.trans ((h' t).2 q).2.symm) (((h t).2 q).1.trans ((h' t).2 q).1.symm)

/-- A family of embeddings of the interval that are onto fixes the ends. -/
theorem exists_eq_of_surjective {m : ℕ} {σ : (embeddings ∅) _⦋m⦌} (h : ∀ t, Surjective (σ.1 t)) :
    ∃ σ' : (embeddings {0, 1}) _⦋m⦌, σ'.1 = σ.1 := by
  refine ⟨⟨σ.1, σ.2.1, σ.2.2.1, ?_⟩, rfl⟩
  rintro t x hx
  have hm := (σ.2.2.1 t).monotone
  obtain ⟨y, hy⟩ := h t x
  obtain rfl | rfl := hx
  · exact le_antisymm ((hm y.2.1).trans_eq hy) (σ.1 t 0).2.1
  · exact le_antisymm (σ.1 t 1).2.2 (hy.ge.trans (hm y.2.2))

/-- Every family of homeomorphisms of the interval has a product with `Y`. -/
theorem exists_isProductFamily {m : ℕ} {σ : (embeddings ∅) _⦋m⦌} (hσ : ∀ t, Surjective (σ.1 t)) :
    ∃ τ : (cylinderHomeos Y : SSet) _⦋m⦌, IsProductFamily σ τ := by
  obtain ⟨σ', h⟩ := exists_eq_of_surjective hσ
  exact ⟨product σ', fun t => ⟨hσ t, fun q => ⟨rfl, congrFun₂ h t _⟩⟩⟩

/-- A homeomorphism of the cylinder that fixes the boundary is a product there. -/
theorem homeoSimplices_le :
    homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 ≤ cylinderHomeos Y := fun _ _ hσ =>
  ⟨hσ.1, fun t => ⟨𝟙 _, fun x => (hσ.2 t x).trans (Y.cylinderHomeo_id _ _).symm⟩⟩

/-- If `Y` has no boundary, then a product fixes the boundary of the cylinder. -/
theorem cylinderHomeo_incl [IsEmpty Y.bdry] (f : OneBall.unit ⟶ .unit) (x) :
    Y.cylinderHomeo f (Manifold.incl _ x) = Manifold.incl _ x := by
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, -⟩ := Y.mem_range_cylinder_incl.1 ⟨x, rfl⟩
  · exact hy ▸ congrFun (Y.cylinderHomeo_comp_start f) y
  · exact hy ▸ congrFun (Y.cylinderHomeo_comp_end f) y
  · exact isEmptyElim (Y.bdry.cylinderProj _ y)

/-- If `Y` has no boundary, then the homeomorphisms of the cylinder that are products on the
boundary are those that fix the boundary. -/
theorem homeoSimplices_eq [IsEmpty Y.bdry] :
    homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 = cylinderHomeos Y :=
  le_antisymm homeoSimplices_le fun _ _ hτ => ⟨hτ.1, fun t x =>
    let ⟨f, hf⟩ := hτ.2 t
    (hf x).trans (cylinderHomeo_incl f x)⟩

/-- The homeomorphisms of the cylinder that are products on the boundary agree there with products
that depend on them piecewise linearly. -/
theorem exists_side (Y : Manifold k) :
    ∃ f : (Y.cylinder .unit → Y.cylinder .unit) → (OneBall.unit ⟶ OneBall.unit),
      ∀ {j} (τ : (cylinderHomeos Y).obj j), (∀ t x, eval τ t (Manifold.incl _ x) =
        Y.cylinderHomeo (f (eval τ t)) (Manifold.incl _ x)) ∧
          IsPLFamily fun t => (f (eval τ t)).1 := by
  classical
  rcases isEmpty_or_nonempty Y.bdry with hY | ⟨⟨y₀⟩⟩
  · refine ⟨fun _ => 𝟙 _, fun τ => ⟨fun t x => ?_, isPL_id.isPLFamily⟩⟩
    obtain ⟨f, hf⟩ := exists_eval_incl τ t
    rw [hf, cylinderHomeo_incl, cylinderHomeo_incl]
  · let p (s : Icc (0 : ℝ) 1) : Y.cylinder .unit :=
      Y.cylinderSide .unit ⟨Fin.cons s.1 y₀.1, s.2, y₀.2⟩
    have hp : IsPL p := isPL_cons isPL_id (isPL_const _) fun _ => rfl
    have h {j} (τ : (cylinderHomeos Y).obj j) (t) := exists_eval_incl τ t
    refine ⟨fun g => if h : ∃ f : OneBall.unit ⟶ OneBall.unit, ∀ x, g (Manifold.incl _ x) =
      Y.cylinderHomeo f (Manifold.incl _ x) then h.choose else 𝟙 _, fun τ => ?_⟩
    simp only [dif_pos (h τ _)]
    refine ⟨fun t => (h τ t).choose_spec, ?_⟩
    have key : (fun t => ⇑(h τ t).choose.1) = fun t s => Y.cylinderHeight .unit (eval τ t (p s)) :=
      funext₂ fun t s => by
        obtain ⟨x, hx⟩ : p s ∈ range (Manifold.incl _) :=
          Y.mem_range_cylinder_incl.2 (.inr (.inr ⟨_, rfl⟩))
        rw [← hx, (h τ t).choose_spec, hx]
        rfl
    rw [key]
    exact (Y.isPL_cylinderHeight .unit).isPLFamily.comp ((isPLFamily_eval τ).comp hp.isPLFamily)

/-- A homeomorphism of the cylinder that is a product on the boundary is this product, composed with
a homeomorphism that fixes the boundary.  The latter depends on it piecewise linearly. -/
theorem exists_retraction (Y : Manifold k) : ∃ r : (cylinderHomeos Y : SSet) ⟶
    (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1 : SSet),
      ∀ {j} (τ : (cylinderHomeos Y).obj j) t, ∃ f : OneBall.unit ⟶ .unit,
        ∀ q, eval τ t q = Y.cylinderHomeo f (homeoSimplices.eval (r.app j τ) t q) := by
  obtain ⟨f, hf⟩ := exists_side Y
  refine ⟨⟨fun j => TypeCat.ofHom fun τ => homeoSimplices.mk
    (fun t => (Y.cylinderHomeo (f (eval τ t))).symm ∘ eval τ t) ?_ ?_ ?_, fun _ _ _ => rfl⟩,
      fun τ t => ⟨f (eval τ t), fun q => (PLHomeo.apply_symm_apply _ _).symm⟩⟩
  · exact ((isPLFamily_product (hf τ).2).inverse
      (fun t => (Y.cylinderHomeo (f (eval τ t))).symm_apply_apply)
        fun t => (Y.cylinderHomeo (f (eval τ t))).apply_symm_apply).comp (isPLFamily_eval τ)
  · exact fun t => (EquivLike.bijective _).comp (bijective_eval τ t)
  · exact fun t x => (congrArg _ ((hf τ).1 t x)).trans (PLHomeo.symm_apply_apply _ _)

end FurtherNotions.BlobComplex

end
