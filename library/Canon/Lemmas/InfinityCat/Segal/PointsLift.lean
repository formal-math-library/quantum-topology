import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension
import Canon.Lemmas.InfinityCat.Segal.StarSegal

/-!
# Evaluations of sections over a star from extension of marked maps

If marked maps extend stably from finitely many vertices of a star, the evaluations of the
coCartesian sections at these vertices together are a trivial fibration.

## Main results

* `InfinityCat.Star.exists_lift_of_isStablyExtendable`
* `InfinityCat.Star.trivialFibrations_evalLeaves_of_isStablyExtendable`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat

namespace Star

variable {n : ℕ} {X S : SSet.{u}} {p : X ⟶ S} {w : Star.{u} n ⟶ S}

/-- A family of maps indexed by distinct vertices is a map out of the product with the union of
the vertices. -/
theorem exists_points_desc {I : Type} {v : I → (Star.{u} n) _⦋0⦌} (hv : Function.Injective v)
    {T Y : SSet.{u}} (b : I → (T ⟶ Y)) :
    ∃ k : (points v : SSet.{u}) ⊗ T ⟶ Y, ∀ (j : I) (Δ : SimplexCategoryᵒᵖ)
      (x : (points v : SSet.{u}).obj Δ) (t : T.obj Δ),
      x.1 ∈ (Subcomplex.ofSimplex (v j)).obj Δ → k.app Δ (x, t) = (b j).app Δ t := by
  obtain ⟨k, hk⟩ := exists_desc_iSup (fun j => Subcomplex.ofSimplex (v j))
    (fun j => MonoidalClosed.curry (fst T (Subcomplex.ofSimplex (v j) : SSet.{u}) ≫ b j))
    fun i j Δ x hi hj => by
      obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
      obtain ⟨θ', hθ'⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hj
      obtain rfl : i = j := hv (by
        have h0 : ∀ (θ : Δ.unop ⟶ ⦋0⦌) (z : (Star.{u} n) _⦋0⦌),
            (Star.{u} n).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
              ((Star.{u} n).map θ.op z) = z := fun θ z => by
          rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ θ) (𝟙 ⦋0⦌), op_id,
            Functor.map_id_apply]
        have := congrArg ((Star.{u} n).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op) hθ'
        exact ((h0 θ' (v j)).symm.trans (this.trans (h0 θ (v i)))).symm)
      rfl
  refine ⟨lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry k, fun j Δ x t hx => ?_⟩
  have hk' : Subcomplex.homOfLE (le_iSup (fun j => Subcomplex.ofSimplex (v j)) j) ≫ k =
      MonoidalClosed.curry (fst T (Subcomplex.ofSimplex (v j) : SSet.{u}) ≫ b j) := by
    ext Δ y
    exact hk j Δ y.1 y.2 _
  have := congrArg MonoidalClosed.uncurry hk'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at this
  exact ConcreteCategory.congr_hom (NatTrans.congr_app this Δ)
    ((t, ⟨x.1, hx⟩) : (T ⊗ (Subcomplex.ofSimplex (v j) : SSet.{u})).obj Δ)

/-- Stable extendability from distinct vertices gives the lifting property of the evaluations
there. -/
theorem exists_lift_of_isStablyExtendable [Quasicategory S] (hp : InnerFibration p) {I : Type}
    {v : I → (Star.{u} n) _⦋0⦌} (hv : Function.Injective v)
    (h : IsStablyExtendable p (points v) Set.univ w) {T : SSet.{u}} (T' : T.Subcomplex)
    (a : (T' : SSet.{u}) ⟶ sections p w) (b : ∀ j, T ⟶ (fibre p (w.app _ (v j)) : SSet.{u}))
    (hab : ∀ j, a ≫ evalVertex p w (v j) = T'.ι ≫ b j) :
    ∃ l : T ⟶ sections p w, T'.ι ≫ l = a ∧ ∀ j, l ≫ evalVertex p w (v j) = b j := by
  obtain ⟨k, hk⟩ := exists_points_desc hv fun j => b j ≫ (fibre p (w.app _ (v j))).ι
  have hmem : ∀ {Δ} (x : (points v : SSet.{u}).obj Δ),
      ∃ j, x.1 = (Star.{u} n).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (v j) ∧
        x.1 ∈ (Subcomplex.ofSimplex (v j)).obj Δ := fun {Δ} x => by
    obtain ⟨j, hj⟩ : ∃ j, x.1 ∈ (Subcomplex.ofSimplex (v j)).obj Δ := by
      simpa [points, Subfunctor.iSup_obj] using x.2
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hj
    exact ⟨j, by rw [← hθ, Subsingleton.elim θ (SimplexCategory.const Δ.unop ⦋0⦌ 0)], hj⟩
  have hw : (points v).ι ▷ (T' : SSet.{u}) ≫ family a = (points v : SSet.{u}) ◁ T'.ι ≫ k := by
    ext Δ ⟨x, t⟩
    obtain ⟨j, hj, hj'⟩ := hmem x
    have := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((comp_evalVertex_ι a (v j)).symm.trans
        ((reassoc_of% hab j) (fibre p _).ι)) Δ) t
    refine Eq.trans ?_ (hk j Δ x t.1 hj').symm
    refine Eq.trans ?_ this
    exact congrArg (fun z => (family a).app Δ (z, t)) hj
  let u := (Subcomplex.unionProd.isPushout (points v) T').desc (family a) k hw
  obtain ⟨F, hF, hFp, hFM⟩ := h T T' u
    (by
      apply (Subcomplex.unionProd.isPushout (points v) T').hom_ext
      · rw [IsPushout.inl_desc_assoc, family_comp, Subcomplex.unionProd.ι₁_ι_assoc,
          whiskerLeft_fst_assoc]
      · rw [IsPushout.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]
        ext Δ ⟨x, t⟩
        obtain ⟨j, hj, hj'⟩ := hmem x
        refine (congrArg (fun z => p.app Δ z) (hk j Δ x t hj')).trans ?_
        refine (ConcreteCategory.congr_hom
          (NatTrans.congr_app (fibre_ι_comp p (w.app _ (v j))) Δ) ((b j).app Δ t)).trans ?_
        change S.map _ (w.app _ (v j)) = w.app Δ x.1
        rw [hj, NatTrans.naturality_apply])
    (by
      rintro ⟨⟨x, t⟩, hxt⟩ (⟨-, s, hs⟩ | h)
      · obtain rfl : t = T.σ 0 s := hs
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hxt with ht | hx
        · have key : u.app _ ⟨(x, T.σ 0 s), hxt⟩ = (family a).app _ (x, ⟨T.σ 0 s, ht⟩) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app
              ((Subcomplex.unionProd.isPushout (points v) T').inl_desc _ _ hw) _)
                ((x, ⟨T.σ 0 s, ht⟩) : (Star.{u} n ⊗ (T' : SSet.{u})) _⦋1⦌)
          have hs' : s ∈ T'.obj (op ⦋0⦌) :=
            (δ_comp_σ_self_apply (i := 0) s : T.δ 0 (T.σ 0 s) = s) ▸ T'.map _ ht
          rw [key]
          change IsCoCartesianEdge p
            ((familiesMap p _).app _ (x, a.app _ ((T' : SSet.{u}).σ 0 ⟨s, hs'⟩)))
          rw [show a.app _ ((T' : SSet.{u}).σ 0 ⟨s, hs'⟩) = (sections p w).σ 0 (a.app _ ⟨s, hs'⟩)
            from σ_naturality_apply a 0 (⟨s, hs'⟩ : (T' : SSet.{u}) _⦋0⦌)]
          exact isCoCartesianEdge_familiesMap _ _
        · have key : u.app _ ⟨(x, T.σ 0 s), hxt⟩ = k.app _ (⟨x, hx⟩, T.σ 0 s) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app
              ((Subcomplex.unionProd.isPushout (points v) T').inr_desc _ _ hw) _)
              (((⟨x, hx⟩ : (points v : SSet.{u}) _⦋1⦌), T.σ 0 s) :
                ((points v : SSet.{u}) ⊗ T) _⦋1⦌)
          obtain ⟨j, -, hj'⟩ := hmem ⟨x, hx⟩
          rw [key, hk j _ ⟨x, hx⟩ _ hj', σ_naturality_apply]
          exact isCoCartesianEdge_σ hp _
      · exact absurd h.1 (Set.notMem_empty _))
  obtain ⟨l, hl⟩ := exists_sections_hom hp F hFp fun i t => by
    rw [component_alongRay]
    exact hFM _ (Or.inl ⟨Set.mem_univ _, t, rfl⟩)
  refine ⟨l, sections_hom_ext ?_, fun j => ?_⟩
  · rw [family_precomp, hl, ← Subcomplex.unionProd.ι₁_ι_assoc, hF, IsPushout.inl_desc]
  · rw [← cancel_mono (fibre p _).ι, Category.assoc, comp_evalVertex_ι, hl]
    have hv' : Subcomplex.range (SSet.const (v j) : T ⟶ Star.{u} n) ≤ points v := by
      rintro Δ _ ⟨t, rfl⟩
      exact le_iSup (fun j => Subcomplex.ofSimplex (v j)) j Δ
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩)
    ext Δ t
    refine Eq.trans ?_ (hk j Δ ⟨_, hv' Δ ⟨t, rfl⟩⟩ t
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ)
      ((Subcomplex.unionProd.ι₂ (points v) T').app Δ
        ((⟨_, hv' Δ ⟨t, rfl⟩⟩, t) : ((points v : SSet.{u}) ⊗ T).obj Δ))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((Subcomplex.unionProd.isPushout (points v) T').inr_desc _ _ hw) Δ)
            ((⟨_, hv' Δ ⟨t, rfl⟩⟩, t) : ((points v : SSet.{u}) ⊗ T).obj Δ))

/-- The leaves are distinct. -/
theorem leaf_injective : Function.Injective (leaf.{u} (n := n)) := fun i j h => by
  have := congrArg (fun x => vertexAt x 0) h
  exact congrArg ULift.down (Option.some.inj (this :
    (some ⟨i⟩ : Option (ULift.{u} (Fin n))) = some ⟨j⟩))

/-- Stable extendability from the leaves makes evaluation at the leaves a trivial fibration. -/
theorem trivialFibrations_evalLeaves_of_isStablyExtendable [Quasicategory S]
    (hp : InnerFibration p) (h : IsStablyExtendable p (points leaf) Set.univ w) :
    trivialFibrations (evalLeaves p w) := by
  have hlift : (monomorphisms SSet.{u}).rlp (evalLeaves p w) := by
    rw [rlp_monomorphisms]
    rintro A B _ ⟨m⟩
    refine ⟨fun {a τ} sq => ?_⟩
    obtain ⟨l, hl, hlb⟩ := exists_lift_of_isStablyExtendable hp leaf_injective h ∂Δ[m] a
      (fun i => τ ≫ Pi.π _ i) fun i => by
        rw [← Pi.lift_π (fun i => evalVertex p w (leaf i)) i, ← Category.assoc, ← evalLeaves,
          sq.w, Category.assoc]
    refine ⟨⟨⟨l, hl, Pi.hom_ext _ _ fun i => ?_⟩⟩⟩
    rw [evalLeaves, Category.assoc, Pi.lift_π, hlb]
  exact hlift

end Star

end InfinityCat
