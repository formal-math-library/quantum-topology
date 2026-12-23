import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.ShapeSpace
import Canon.Lemmas.InfinityTwo.BisimplicialLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Extension of maps of bisimplicial sets from a corner

For a simplicial object `H` in simplicial sets, lifting against the restriction of maps out of
simplicial sets is extension of maps of bisimplicial sets to `H` from a corner of a product. This
property passes from `H` to the internal homs to `H`.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.ExtendsFromCorner`
* `AdditionalLemmas.InfinityTwo.hasLiftingProperty_res_iff_extendsFromCorner`
* `AdditionalLemmas.InfinityTwo.extendsFromCorner_functorHom`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet HigherFusion

namespace AdditionalLemmas.InfinityTwo

variable {L B : SSet.{u}} {H : SimplicialObject SSet.{u}}

/-- The bisimplicial set of pairs of a simplex of `L` and a simplex of `B`. -/
def box (L B : SSet.{u}) : BiIndex ⥤ Type u where
  obj c := L.obj c.1 × B.obj c.2
  map f := ↾fun x => (L.map f.1 x.1, B.map f.2 x.2)

/-- A pair of simplices. -/
abbrev pair {c : BiIndex} (l : L.obj c.1) (v : B.obj c.2) : (box L B).obj c := (l, v)

/-- The pairs with one entry in given subcomplexes. -/
def corner (K : L.Subcomplex) (A : B.Subcomplex) : Subfunctor (box L B) where
  obj c := {x | x.1 ∈ K.obj c.1 ∨ x.2 ∈ A.obj c.2}
  map f _ := Or.imp (fun h => K.map f.1 h) fun h => A.map f.2 h

/-- Maps from the corner to the bisimplicial set `F` extend to all pairs. -/
def ExtendsFromCorner (F : BiIndex ⥤ Type u) (K : L.Subcomplex) (A : B.Subcomplex) : Prop :=
  ∀ φ : (corner K A).toFunctor ⟶ F, ∃ ψ : box L B ⟶ F, (corner K A).ι ≫ ψ = φ

/-- Maps to the simplicial set of maps out of a shape are maps out of the pairs. -/
def boxEquiv (L B : SSet.{u}) (H : SimplicialObject SSet.{u}) :
    (B ⟶ shapeSpace L H) ≃ (box L B ⟶ Functor.uncurry.obj H) where
  toFun f :=
    { app := fun c => ↾fun x => shapeSpace.value (f.app c.2 x.2) x.1
      naturality := fun c d θ => by
        ext x
        have h₁ := NatTrans.naturality_apply (f.app c.2 x.2 : L ⟶ H.flip.obj c.2) θ.1 x.1
        have h₂ := congrArg (fun s : (shapeSpace L H).obj d.2 => shapeSpace.value s (L.map θ.1 x.1))
          (NatTrans.naturality_apply f θ.2 x.2)
        exact h₂.trans (congrArg ((H.obj d.1).map θ.2) h₁) }
  invFun ψ :=
    { app := fun q => ↾fun v =>
        { app := fun a => ↾fun l => ψ.app (a, q) (pair l v)
          naturality := fun a a' θ => by
            ext l
            have := NatTrans.naturality_apply ψ ((θ, 𝟙 q) : (a, q) ⟶ (a', q)) (pair l v)
            change ψ.app (a', q) (pair (L.map θ l) v) = _
            refine Eq.trans ?_ (this.trans (Functor.map_id_apply (H.obj a') _ _))
            exact congrArg (fun w => ψ.app (a', q) (pair (L.map θ l) w))
              (Functor.map_id_apply B _ v).symm }
      naturality := fun q q' θ => by
        refine ConcreteCategory.hom_ext _ _ fun v => shapeSpace.hom_ext fun a l => ?_
        have := NatTrans.naturality_apply ψ ((𝟙 a, θ) : (a, q) ⟶ (a, q')) (pair l v)
        refine Eq.trans ?_ (this.trans (congrArg ((H.obj a).map θ) ?_))
        · exact congrArg (fun w => ψ.app (a, q') (pair w (B.map θ v)))
            (Functor.map_id_apply L _ l).symm
        · exact congrArg (fun t : H.obj a ⟶ H.obj a => t.app q (ψ.app (a, q) (pair l v)))
            (H.map_id a) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A natural family on the corner from its values on the two parts. -/
theorem exists_corner_hom {K : L.Subcomplex} {A : B.Subcomplex} {F : BiIndex ⥤ Type u}
    (f : box K B ⟶ F) (g : box L A ⟶ F)
    (h : ∀ c (l : (K : SSet.{u}).obj c.1) (v : (A : SSet.{u}).obj c.2),
      f.app c (pair l v.1) = g.app c (pair l.1 v)) :
    ∃ φ : (corner K A).toFunctor ⟶ F,
      (∀ c l v, φ.app c ⟨pair l.1 v, Or.inl l.2⟩ = f.app c (pair l v)) ∧
      ∀ c l v, φ.app c ⟨pair l v.1, Or.inr v.2⟩ = g.app c (pair l v) := by
  have key : ∀ (c : BiIndex) (l : L.obj c.1) (v : B.obj c.2), l ∈ K.obj c.1 ∨ v ∈ A.obj c.2 →
      ∃ y : F.obj c, (∀ hl : l ∈ K.obj c.1, y = f.app c (pair ⟨l, hl⟩ v)) ∧
        ∀ hv : v ∈ A.obj c.2, y = g.app c (pair l ⟨v, hv⟩) := by
    rintro c l v (hl | hv)
    · exact ⟨f.app c (pair ⟨l, hl⟩ v), fun _ => rfl, fun hv => h c ⟨l, hl⟩ ⟨v, hv⟩⟩
    · exact ⟨g.app c (pair l ⟨v, hv⟩), fun hl => (h c ⟨l, hl⟩ ⟨v, hv⟩).symm, fun _ => rfl⟩
  choose r hr₁ hr₂ using key
  refine ⟨{ app := fun c => ↾fun x => r c x.1.1 x.1.2 x.2, naturality := fun c d θ => ?_ },
    fun c l v => hr₁ c _ _ _ l.2, fun c l v => hr₂ c _ _ _ v.2⟩
  ext ⟨⟨l, v⟩, hx⟩
  change r d (L.map θ.1 l) (B.map θ.2 v) _ = F.map θ (r c l v _)
  obtain hl | hv := id hx
  · exact (hr₁ d _ _ _ (K.map θ.1 hl)).trans ((NatTrans.naturality_apply f θ
      (pair (L := K) (B := B) ⟨l, hl⟩ v)).trans (congrArg (F.map θ) (hr₁ c l v hx hl).symm))
  · exact (hr₂ d _ _ _ (A.map θ.2 hv)).trans ((NatTrans.naturality_apply g θ
      (pair (L := L) (B := A) l ⟨v, hv⟩)).trans (congrArg (F.map θ) (hr₂ c l v hx hv).symm))

variable (K : L.Subcomplex) (A : B.Subcomplex)

/-- Extension from the corner is a lifting property of the restriction of maps out of shapes. -/
theorem hasLiftingProperty_res_iff_extendsFromCorner :
    HasLiftingProperty A.ι (shapeSpace.res K.ι H) ↔
      ExtendsFromCorner (Functor.uncurry.obj H) K A := by
  constructor
  · intro h φ
    let f : box L A ⟶ Functor.uncurry.obj H :=
      { app := fun c => ↾fun x => φ.app c ⟨pair x.1 x.2.1, Or.inr x.2.2⟩
        naturality := fun c d θ => by
          ext x
          exact NatTrans.naturality_apply φ θ ⟨pair x.1 x.2.1, Or.inr x.2.2⟩ }
    let g : box K B ⟶ Functor.uncurry.obj H :=
      { app := fun c => ↾fun x => φ.app c ⟨pair x.1.1 x.2, Or.inl x.1.2⟩
        naturality := fun c d θ => by
          ext x
          exact NatTrans.naturality_apply φ θ ⟨pair x.1.1 x.2, Or.inl x.1.2⟩ }
    have sq : CommSq ((boxEquiv L A H).symm f) A.ι (shapeSpace.res K.ι H)
      ((boxEquiv K B H).symm g) := ⟨(boxEquiv K A H).injective rfl⟩
    refine ⟨boxEquiv L B H sq.lift, ?_⟩
    have h₁ := congrArg (boxEquiv L A H) sq.fac_left
    have h₂ := congrArg (boxEquiv K B H) sq.fac_right
    ext c ⟨⟨l, v⟩, hl | hv⟩
    · exact congrArg (fun t : box K B ⟶ _ => t.app c (pair ⟨l, hl⟩ v)) h₂
    · exact congrArg (fun t : box L A ⟶ _ => t.app c (pair l ⟨v, hv⟩)) h₁
  · refine fun h => ⟨fun {f g} sq => ?_⟩
    obtain ⟨φ, hφ₁, hφ₂⟩ := exists_corner_hom (boxEquiv K B H g) (boxEquiv L A H f) fun c l v =>
      (congrArg (fun t => (boxEquiv K A H t).app c (pair l v)) sq.w).symm
    obtain ⟨ψ, rfl⟩ := h φ
    refine CommSq.HasLift.mk' ⟨(boxEquiv L B H).symm ψ, (boxEquiv L A H).injective ?_,
      (boxEquiv K B H).injective ?_⟩
    · ext c x
      exact hφ₂ c x.1 x.2
    · ext c x
      exact hφ₁ c x.1 x.2

/-- Restriction of the maps out of a bisimplicial set to a part of it. -/
def restrictHom {Q : BiIndex ⥤ Type u} (R : Subfunctor Q) (F : BiIndex ⥤ Type u) :
    Q.functorHom F ⟶ R.toFunctor.functorHom F where
  app c := ↾fun x =>
    { app := fun d f => R.ι.app d ≫ x.app d f
      naturality := fun {d e} g f => by
        rw [← Category.assoc, R.ι.naturality, Category.assoc, Category.assoc, x.naturality] }

/-- The values of the image of a map under an operator. -/
theorem functorHom_map_app {Q F : BiIndex ⥤ Type u} {c d e : BiIndex} (f : c ⟶ d) (g : d ⟶ e)
    (x : (Q.functorHom F).obj c) : ((Q.functorHom F).map f x).app e g = x.app e (f ≫ g) :=
  rfl

/-- Restriction to the corner lifts against the boundaries of the products of two simplices when
maps extend from the corners of the products with these simplices. -/
theorem liftsBoundaries_restrictHom (F : BiIndex ⥤ Type u)
    (h : ∀ k m : ℕ, ExtendsFromCorner F (∂Δ[k].unionProd K) (∂Δ[m].unionProd A)) :
    LiftsBoundaries (restrictHom (corner K A) F) := by
  intro c y v hv hy
  obtain ⟨k, m, rfl⟩ : ∃ k m, c = (op ⦋k⦌, op ⦋m⦌) := ⟨_, _, rfl⟩
  -- the value of a pair
  have key : ∀ d (f : ((op ⦋k⦌, op ⦋m⦌) : BiIndex) ⟶ d) (x : (box L B).obj d),
      ¬ IsOnto f ∨ x ∈ (corner K A).obj d → ∃ z : F.obj d,
        (∀ hf : ¬ IsOnto f, z = (v d f hf).app d (𝟙 d) x) ∧
          ∀ hx : x ∈ (corner K A).obj d, z = y.app d f ⟨x, hx⟩ := by
    have agree : ∀ d f hf x (hx : x ∈ (corner K A).obj d),
        (v d f hf).app d (𝟙 d) x = y.app d f ⟨x, hx⟩ := fun d f hf x hx => by
      have := congrArg (fun z : ((corner K A).toFunctor.functorHom F).obj d =>
        z.app d (𝟙 d) ⟨x, hx⟩) (hy d f hf)
      refine this.trans ?_
      exact congrArg (fun g => y.app d g ⟨x, hx⟩) (Category.comp_id f)
    rintro d f x (hf | hx)
    · exact ⟨(v d f hf).app d (𝟙 d) x, fun _ => rfl, agree d f hf x⟩
    · exact ⟨y.app d f ⟨x, hx⟩, fun hf => (agree d f hf x hx).symm, fun _ => rfl⟩
  choose r hr₁ hr₂ using key
  have nat : ∀ d e (f : ((op ⦋k⦌, op ⦋m⦌) : BiIndex) ⟶ d) (g : d ⟶ e) x hx hx',
      r e (f ≫ g) ((box L B).map g x) hx' = F.map g (r d f x hx) := fun d e f g x hx hx' => by
    obtain hf | hx₁ := id hx
    · have hfg := not_isOnto_comp hf g
      rw [hr₁ e _ _ hx' hfg, hr₁ d f x hx hf, ← hv d e f g hf hfg]
      refine Eq.trans ?_ (congrArg (fun t => t x) ((v d f hf).naturality g (𝟙 d)))
      exact congrArg (fun k => (v d f hf).app e k ((box L B).map g x))
        ((Category.comp_id g).trans (Category.id_comp g).symm)
    · rw [hr₂ e _ _ hx' ((corner K A).map g hx₁), hr₂ d f x hx hx₁]
      exact congrArg (fun t => t ⟨x, hx₁⟩) (y.naturality g f)
  -- the family on the corner
  let toHom : ∀ {d : BiIndex}, (Δ[k] : SSet.{u}).obj d.1 → (Δ[m] : SSet.{u}).obj d.2 →
    (((op ⦋k⦌, op ⦋m⦌) : BiIndex) ⟶ d) := fun s t =>
      ((stdSimplex.objEquiv s).op, (stdSimplex.objEquiv t).op)
  have hcorner : ∀ d (x : (box (Δ[k] ⊗ L) (Δ[m] ⊗ B)).obj d),
      x ∈ (corner (∂Δ[k].unionProd K) (∂Δ[m].unionProd A)).obj d →
        ¬ IsOnto (toHom x.1.1 x.2.1) ∨
          (pair x.1.2 x.2.2 : (box L B).obj d) ∈ (corner K A).obj d := by
    rintro d x ((⟨-, h⟩ | ⟨h, -⟩) | (⟨-, h⟩ | ⟨h, -⟩))
    · exact Or.inr (Or.inl h)
    · exact Or.inl fun hs => h hs.1
    · exact Or.inr (Or.inr h)
    · exact Or.inl fun hs => h hs.2
  let φ : (corner (∂Δ[k].unionProd K) (∂Δ[m].unionProd A)).toFunctor ⟶ F :=
    { app := fun d => ↾fun x => r d _ _ (hcorner d x.1 x.2)
      naturality := fun d e g => by
        ext x
        exact nat d e (toHom x.1.1.1 x.1.2.1) g (pair x.1.1.2 x.1.2.2) (hcorner d x.1 x.2)
          (hcorner e _ ((corner (∂Δ[k].unionProd K) (∂Δ[m].unionProd A)).map g x.2)) }
  obtain ⟨ψ, hψ⟩ := h k m φ
  let el : ∀ {d : BiIndex}, (((op ⦋k⦌, op ⦋m⦌) : BiIndex) ⟶ d) → (box L B).obj d →
    (box (Δ[k] ⊗ L) (Δ[m] ⊗ B)).obj d := fun f x =>
      ((stdSimplex.objEquiv.symm f.1.unop, x.1), (stdSimplex.objEquiv.symm f.2.unop, x.2))
  have hel : ∀ d f x (hx : ¬ IsOnto f ∨ x ∈ (corner K A).obj d),
      ψ.app d (el f x) = r d f x hx := fun d f x hx => by
    have : el f x ∈ (corner (∂Δ[k].unionProd K) (∂Δ[m].unionProd A)).obj d := by
      obtain hf | hx | hx := id hx
      · obtain hf | hf := not_and_or.1 hf
        · exact Or.inl (Or.inr ⟨hf, trivial⟩)
        · exact Or.inr (Or.inr ⟨hf, trivial⟩)
      · exact Or.inl (Or.inl ⟨trivial, hx⟩)
      · exact Or.inr (Or.inl ⟨trivial, hx⟩)
    exact congrArg (fun t => t.app d ⟨el f x, this⟩) hψ
  refine ⟨
    { app := fun d f => ↾fun x => ψ.app d (el f x)
      naturality := fun {d e} g f => by
        ext x
        exact NatTrans.naturality_apply ψ g (el f x) }, ?_, fun d f hf => ?_⟩
  · refine Functor.functorHom_ext fun d f => ?_
    ext x
    exact (hel d f x.1 (Or.inr x.2)).trans (hr₂ d f x.1 (Or.inr x.2) x.2)
  · refine Functor.functorHom_ext fun e g => ?_
    ext x
    have hfg := not_isOnto_comp hf g
    refine (hel e (f ≫ g) x (Or.inl hfg)).trans ((hr₁ e (f ≫ g) x (Or.inl hfg) hfg).trans ?_)
    rw [← hv d e f g hf hfg]
    exact congrArg (fun k => (v d f hf).app e k x) (Category.comp_id g)

/-- The two variables of a map to a bisimplicial set of maps change places. -/
def swapHom {Q S F : BiIndex ⥤ Type u} (φ : Q ⟶ S.functorHom F) : S ⟶ Q.functorHom F where
  app c := ↾fun s =>
    { app := fun d f => ↾fun r => (φ.app d r).app d (𝟙 d) (S.map f s)
      naturality := fun {d e} g f => by
        ext r
        have h₁ := congrArg (fun t : (S.functorHom F).obj e => t.app e (𝟙 e) (S.map (f ≫ g) s))
          (NatTrans.naturality_apply φ g r)
        have h₂ := congrArg (fun t => t (S.map f s)) ((φ.app d r).naturality g (𝟙 d))
        refine h₁.trans (Eq.trans ?_ h₂)
        refine Eq.trans (congrArg (fun k => (φ.app d r).app e k (S.map (f ≫ g) s))
          ((Category.comp_id g).trans (Category.id_comp g).symm)) ?_
        exact congrArg (fun t : S.obj e => (φ.app d r).app e (𝟙 d ≫ g) t)
          (Functor.map_comp_apply S f g s) }
  naturality c d f := by
    ext s e g r
    exact congrArg (fun t : S.obj e => (φ.app e r).app e (𝟙 e) t)
      (Functor.map_comp_apply S f g s).symm

/-- **Extension from the corner passes to the bisimplicial sets of maps.** -/
theorem extendsFromCorner_functorHom (S F : BiIndex ⥤ Type u)
    (h : ∀ k m : ℕ, ExtendsFromCorner F (∂Δ[k].unionProd K) (∂Δ[m].unionProd A)) :
    ExtendsFromCorner (S.functorHom F) K A := by
  intro φ
  obtain ⟨l, hl⟩ := exists_lift_of_liftsBoundaries (liftsBoundaries_restrictHom K A F h)
    (swapHom φ)
  refine ⟨swapHom l, ?_⟩
  ext c x d f s
  have h₁ := congrArg (fun t : S ⟶ (corner K A).toFunctor.functorHom F =>
    (t.app d s).app d (𝟙 d) ((corner K A).toFunctor.map f x)) hl
  refine h₁.trans ?_
  have h₂ := congrArg (fun t : (S.functorHom F).obj d => t.app d (𝟙 d) s)
    (NatTrans.naturality_apply φ f x)
  refine Eq.trans ?_ (h₂.trans (congrArg (fun k => (φ.app c x).app d k s) (Category.comp_id f)))
  exact congrArg (fun t : S.obj d =>
    (φ.app d ((corner K A).toFunctor.map f x)).app d (𝟙 d) t) (Functor.map_id_apply S d s)

end AdditionalLemmas.InfinityTwo
