import Canon.Lemmas.InfinityCat.TruthValuesFibration
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# The symmetric monoidal infinity-category of truth values

The propositions, ordered by implication, with disjunction as tensor product, form a symmetric
monoidal poset.  We show that the nerve of its category of operators, the category
`PropFam` of finite families of propositions, with its map `PropFam.proj` to the nerve of
pointed finite sets, is a symmetric monoidal infinity-category in the sense of
`InfinityCat.IsSymmetricMonoidal`.

The fibre of `PropFam.proj` over `{*, 1, …, n}` is the nerve of the poset of families of `n`
propositions; the pushforward of a family along a pointed map `α`, whose member at `b` is the
disjunction of the members at the points sent to `b`, gives the coCartesian edges and the
functors associated to the edges of the nerve of pointed finite sets.

## Main definitions and results

* `InfinityCat.PropFam.Fibre n`: the category of families of `n` propositions, and
  `InfinityCat.PropFam.fibreIso n`: its nerve is the fibre of `PropFam.proj` over
  `{*, 1, …, n}`.
* `InfinityCat.PropFam.pushMap α`: pushforward as a map between fibres, and
  `InfinityCat.PropFam.isAssociatedFunctor_pushMap`: it is a functor associated to the edge
  of `α`; `InfinityCat.PropFam.isAssociatedFunctor_iff`: it is the only one.
* `InfinityCat.PropFam.isSymmetricMonoidal_proj`: `PropFam.proj` is a symmetric monoidal
  infinity-category.
-/

universe v u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### Generic lemmas -/

section Generic

variable {J E B : Type u} [Category.{v} J] [Category.{v} E] [Category.{v} B]

/-- The nerve of a composite of functors is the composite of the nerves. -/
theorem nerveMap_comp' {J' : Type u} [Category.{v} J'] (Φ : J ⥤ J') (G : J' ⥤ E) :
    nerveMap (Φ ⋙ G) = nerveMap Φ ≫ nerveMap G :=
  rfl

/-- If a natural transformation `θ` between functors to `E` becomes, after a functor
`P : E ⥤ B`, the constant transformation given by a morphism `f` of `B`, then the map of
`θ` out of the cylinder, followed by the nerve of `P`, is the projection to `Δ[1]` followed by
the edge of `f`. -/
theorem nerveHomotopy_comp_nerveMap {G₀ G₁ : J ⥤ E} (θ : G₀ ⟶ G₁) (P : E ⥤ B)
    {b b' : B} (f : b ⟶ b')
    (h : transformationFunctor θ ⋙ P =
      CategoryTheory.Prod.fst (Fin 2) J ⋙ ComposableArrows.mk₁ f) :
    nerveHomotopy θ ≫ nerveMap P =
      snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : (nerve B) _⦋1⦌) := by
  ext d ⟨σ, t⟩
  exact (congrArg (fun X =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ X) h).trans rfl

/-- Functors associated to an edge of the nerve of `B`, for the nerve of a functor
`P : E ⥤ B`: if the fibres of the nerve of `P` over `b` and `b'` are the nerves of categories
`J` and `J'` through functors `G` and `G'` to `E`, and `θ` is a natural transformation from
`G` to `Φ ⋙ G'` lying over `f : b ⟶ b'` whose components give coCartesian edges, then the
nerve of `Φ` is a functor associated to the edge of `f`. -/
theorem isAssociatedFunctor_of_transformation (P : E ⥤ B) {b b' : B} (f : b ⟶ b')
    {J' : Type u} [Category.{v} J'] {G : J ⥤ E} {G' : J' ⥤ E} (Φ : J ⥤ J')
    (θ : G ⟶ Φ ⋙ G')
    (e : nerve J ≅ (fibre (nerveMap P) (nerveEquiv.symm b) : SSet.{max u v}))
    (he : e.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b)).ι = nerveMap G)
    (e' : nerve J' ≅ (fibre (nerveMap P) (nerveEquiv.symm b') : SSet.{max u v}))
    (he' : e'.hom ≫ (fibre (nerveMap P) (nerveEquiv.symm b')).ι = nerveMap G')
    (h : transformationFunctor θ ⋙ P =
      CategoryTheory.Prod.fst (Fin 2) J ⋙ ComposableArrows.mk₁ f)
    (hco : ∀ j, IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ (θ.app j))) :
    IsAssociatedFunctor (nerveMap P) (nerve.edgeMk f) (e.inv ≫ nerveMap Φ ≫ e'.hom) := by
  refine ⟨(e.inv ▷ Δ[1]) ≫ nerveHomotopy θ, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, nerveHomotopy_comp_nerveMap θ P f h, whiskerRight_snd_assoc]
    rfl
  · have hk : lift (const k) (𝟙 Δ[1]) ≫ (e.inv ▷ Δ[1]) ≫ nerveHomotopy θ =
        lift (const (nerveEquiv.symm (nerveEquiv (e.inv.app _ k)))) (𝟙 Δ[1]) ≫
          nerveHomotopy θ := by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
      exact congrArg (fun x => lift (const x) (𝟙 Δ[1]) ≫ nerveHomotopy θ)
        (nerveEquiv.symm_apply_apply _).symm
    rw [hk, component_nerveHomotopy]
    exact hco _
  · rw [← Category.assoc, ι₀_comp, Category.assoc, ι₀_nerveHomotopy, ← he,
      Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, ι₁_nerveHomotopy, nerveMap_comp',
      ← he']
    simp only [Category.assoc]

end Generic

namespace PropFam

/-- The functor from finite families of propositions to pointed finite sets is faithful. -/
instance faithful_index : index.{w}.Faithful where
  map_injective h := Subtype.ext h

/-- A family with `n` members is the family of its members, reindexed by `Fin n`. -/
theorem of_cast_mem (X : PropFam.{w}) {n : ℕ} (h : X.card = n) :
    PropFam.of (fun a => X.mem (Fin.cast h.symm a)) = X := by
  obtain ⟨⟨m, q⟩⟩ := X
  change m = n at h
  subst h
  rfl

/-- The fibre of the category of finite families of propositions over `{*, 1, …, n}`: the
families of `n` propositions. -/
@[ext]
structure Fibre (n : ℕ) : Type w where
  /-- The members of the family. -/
  mem : Fin n → Prop

/-- The category of families of `n` propositions: there is a morphism from `p` to `q` when
each member of `p` implies the corresponding member of `q`. -/
instance Fibre.category (n : ℕ) : Category.{0} (Fibre.{w} n) where
  Hom p q := PLift (∀ a, p.mem a → q.mem a)
  id _ := ⟨fun _ h => h⟩
  comp f g := ⟨fun a h => g.down a (f.down a h)⟩

/-- There is at most one morphism between two families of `n` propositions. -/
instance Fibre.subsingleton_hom {n : ℕ} (p q : Fibre.{w} n) : Subsingleton (p ⟶ q) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- The inclusion of the families of `n` propositions in all finite families. -/
def fibreIncl (n : ℕ) : Fibre.{w} n ⥤ PropFam.{w} where
  obj p := PropFam.of p.mem
  map f := ⟨some, fun a b h ha => Option.some_injective _ h ▸ f.down a ha⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (by funext a; rfl)

/-- The inclusion of the families of `n` propositions is injective on objects. -/
theorem fibreIncl_obj_injective (n : ℕ) : Function.Injective (fibreIncl.{w} n).obj := by
  rintro ⟨p⟩ ⟨q⟩ h
  have h' := congrArg ULift.down h
  exact congrArg Fibre.mk (eq_of_heq (Sigma.mk.inj h').2)

/-- The families of `n` propositions lie over `{*, 1, …, n}`. -/
theorem nerveMap_fibreIncl_comp_proj (n : ℕ) :
    nerveMap (fibreIncl.{w} n) ≫ proj = const (NFin.pt n) :=
  nerveMap_const (J := Fibre.{w} n) (FinPtd.of.{w} n)

/-- The map from the nerve of the category of families of `n` propositions to the fibre over
`{*, 1, …, n}` of the nerve of the category of finite families of propositions. -/
def toFibre (n : ℕ) : nerve (Fibre.{w} n) ⟶ (fibre proj.{w} (NFin.pt n) : SSet.{w}) :=
  Subcomplex.lift (nerveMap (fibreIncl n))
    (range_le_fibre _ _ _ (nerveMap_fibreIncl_comp_proj n))

/-- A chain of finite families of propositions lying over the constant chain at
`{*, 1, …, n}` is a chain of families of `n` propositions. -/
theorem exists_fibre_functor {d : ℕ} (n : ℕ) (s : ComposableArrows PropFam.{w} d)
    (hs : s ⋙ index = (Functor.const _).obj (FinPtd.of n)) :
    ∃ τ : ComposableArrows (Fibre.{w} n) d, τ ⋙ fibreIncl n = s := by
  have hcard : ∀ i, (s.obj i).card = n := fun i => congrArg ULift.down (Functor.congr_obj hs i)
  have hidx : ∀ {i j : Fin (d + 1)} (f : i ⟶ j), index.map (s.map f) =
      eqToHom ((Functor.congr_obj hs i).trans (Functor.congr_obj hs j).symm) := by
    intro i j f
    simpa using Functor.congr_hom hs f
  have hmap : ∀ {i j : Fin (d + 1)} (f : i ⟶ j) (x : Fin (s.obj i).card),
      (s.map f).1 x = some (Fin.cast ((hcard i).trans (hcard j).symm) x) := by
    intro i j f x
    exact (congrFun (hidx f) x).trans
      (FinPtd.eqToHom_apply (m := (s ⋙ index).obj i) (n := (s ⋙ index).obj j) _ x)
  let τ : ComposableArrows (Fibre.{w} n) d :=
    { obj := fun i => ⟨fun a => (s.obj i).mem (Fin.cast (hcard i).symm a)⟩
      map := fun {i j} f => ⟨fun a ha => (s.map f).2 (Fin.cast (hcard i).symm a)
        (Fin.cast (hcard j).symm a) (hmap f _) ha⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hobj : ∀ i, (τ ⋙ fibreIncl n).obj i = s.obj i :=
    fun i => of_cast_mem (s.obj i) (hcard i)
  refine ⟨τ, CategoryTheory.Functor.ext hobj (fun i j f => ?_)⟩
  apply index.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hidx, eqToHom_trans,
    eqToHom_trans]
  rfl

/-- The map from the nerve of the category of families of `n` propositions to the fibre over
`{*, 1, …, n}` is bijective on simplices. -/
theorem toFibre_app_bijective (n : ℕ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toFibre.{w} n).app Δ) := by
  constructor
  · intro σ τ h
    have h' : σ ⋙ fibreIncl n = τ ⋙ fibreIncl n := congrArg Subtype.val h
    exact CategoryTheory.Functor.ext
      (fun i => fibreIncl_obj_injective n (Functor.congr_obj h' i))
      (fun i j f => Subsingleton.elim _ _)
  · rintro ⟨s, hs⟩
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
    obtain ⟨τ, hτ⟩ := exists_fibre_functor n s hφ.symm
    exact ⟨τ, Subtype.ext hτ⟩

/-- The map from the nerve of the category of families of `n` propositions to the fibre over
`{*, 1, …, n}` is an isomorphism. -/
instance isIso_toFibre (n : ℕ) : IsIso (toFibre.{w} n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  exact (isIso_iff_bijective _).2 (toFibre_app_bijective n Δ)

/-- The fibre over `{*, 1, …, n}` of the nerve of the category of finite families of
propositions is the nerve of the category of families of `n` propositions. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fibre.{w} n) ≅ (fibre proj.{w} (NFin.pt n) : SSet.{w}) :=
  asIso (toFibre n)

/-- The isomorphism onto the fibre is the nerve of the inclusion of the families of `n`
propositions. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso.{w} n).hom ≫ (fibre proj.{w} (NFin.pt n)).ι = nerveMap (fibreIncl n) :=
  Subcomplex.lift_ι _ (range_le_fibre _ _ _ (nerveMap_fibreIncl_comp_proj n))

/-- The image in the fibre over `{*, 1, …, n}` of a vertex of the nerve of the category of
families of `n` propositions is that family. -/
theorem nerveEquiv_fibreIso_hom_app {n : ℕ} (σ : (nerve (Fibre.{w} n)) _⦋0⦌) :
    nerveEquiv ((fibreIso.{w} n).hom.app _ σ).1 = PropFam.of (nerveEquiv σ).mem :=
  congrArg (fun φ : nerve (Fibre.{w} n) ⟶ nerve PropFam.{w} => nerveEquiv (φ.app _ σ))
    (fibreIso_hom_ι n)

/-- Pushforward along a pointed map `α`, as a functor between categories of families. -/
def pushFunctor {m k : ℕ} (α : Fin m → Option (Fin k)) : Fibre.{w} m ⥤ Fibre.{w} k where
  obj p := ⟨push α p.mem⟩
  map f := ⟨fun _ ⟨a, h, ha⟩ => ⟨a, h, f.down a ha⟩⟩

/-- The morphisms from the families of `m` propositions to their pushforwards along `α` form
a natural transformation. -/
def pushTransformation {m k : ℕ} (α : Fin m → Option (Fin k)) :
    fibreIncl.{w} m ⟶ pushFunctor α ⋙ fibreIncl k where
  app p := toPush.{w} α p.mem
  naturality _ _ _ := Subtype.ext (funext fun a => (Option.bind_fun_some (α a)).symm)

/-- The natural transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pushTransformation_comp_index {m k : ℕ}
    (α : Fin m → Option (Fin k)) :
    transformationFunctor (pushTransformation.{w} α) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fibre.{w} m) ⋙
        ComposableArrows.mk₁ (show FinPtd.of.{w} m ⟶ FinPtd.of k from α) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, p⟩
    fin_cases i <;> rfl
  · rintro ⟨i, p⟩ ⟨j, q⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (α a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The pushforward along the map `ρ^i` of a family of `n` propositions is its member at
`i`. -/
theorem push_rho {n : ℕ} (i : Fin n) (p : Fin n → Prop) (b : Fin 1) :
    push (FinPtd.rho.{w} n i) p b ↔ p i := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  constructor
  · rintro ⟨a, ha, hp⟩
    by_cases h : a = i
    · exact h ▸ hp
    · rw [FinPtd.rho, if_neg h] at ha
      exact absurd ha (by simp)
  · intro hp
    exact ⟨i, if_pos rfl, hp⟩

/-- The map between the fibres of the nerve of the category of finite families of
propositions given by pushforward along a pointed map `α`. -/
noncomputable def pushMap {m k : ℕ} (α : Fin m → Option (Fin k)) :
    (fibre proj.{w} (NFin.pt m) : SSet.{w}) ⟶ fibre proj.{w} (NFin.pt k) :=
  (fibreIso m).inv ≫ nerveMap (pushFunctor α) ≫ (fibreIso k).hom

/-- Pushforward along `α` is a functor associated to the edge of `α`. -/
theorem isAssociatedFunctor_pushMap {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor proj.{w} (nerve.edgeMk α) (pushMap α) :=
  isAssociatedFunctor_of_transformation index α (pushFunctor α) (pushTransformation α)
    (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun p => isCoCartesianEdge_toPush α p.mem)

/-- Pushforward along a pointed map `α` is the only functor associated to the edge of `α`:
the fibres are nerves of partial orders, so that the functor associated to an edge is unique
on the nose and not merely up to natural equivalence. -/
theorem isAssociatedFunctor_iff {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k)
    (F : (fibre proj.{w} (NFin.pt m) : SSet.{w}) ⟶ fibre proj.{w} (NFin.pt k)) :
    IsAssociatedFunctor proj.{w} (nerve.edgeMk α) F ↔ F = pushMap α := by
  refine ⟨fun hF => ?_, fun h => h ▸ isAssociatedFunctor_pushMap α⟩
  have key : ∀ x, F.app _ x = (pushMap α).app _ x := fun x => by
    obtain ⟨q, hq⟩ := exists_nerveEquiv_eq_of x
    exact Subtype.ext (nerveEquiv.injective
      ((nerveEquiv_app_of_isAssociatedFunctor α hF x hq).trans
        (nerveEquiv_app_of_isAssociatedFunctor α (isAssociatedFunctor_pushMap α) x hq).symm))
  have : Quiver.IsThin (Fibre.{w} k) := fun _ _ => inferInstance
  rw [← cancel_mono (fibreIso k).inv]
  exact nerve_hom_ext_of_isThin fun x => congrArg ((fibreIso k).inv.app _) (key x)

/-- The functor taking the member at `i` of a family of `n` propositions: the pushforward
along the pointed map `ρ^i`. -/
abbrev memberFunctor (n : ℕ) (i : Fin n) : Fibre.{w} n ⥤ Fibre.{w} 1 :=
  pushFunctor (FinPtd.rho.{w} n i)

/-- The Segal map of the nerves of the categories of families: the map from families of `n`
propositions to `n`-tuples of families of one proposition is bijective on simplices. -/
theorem segal_app_bijective (n : ℕ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Bijective
      ((Pi.lift fun i : Fin n => nerveMap (memberFunctor.{w} n i)).app Δ) := by
  have hπ : ∀ (i : Fin n) (σ : (nerve (Fibre.{w} n)).obj Δ),
      (Pi.π (fun _ : Fin n => nerve (Fibre.{w} 1)) i).app Δ
        ((Pi.lift fun i : Fin n => nerveMap (memberFunctor.{w} n i)).app Δ σ) =
        σ ⋙ memberFunctor n i := fun i σ =>
    congrArg (fun φ => φ.app Δ σ)
      (Pi.lift_π (fun i : Fin n => nerveMap (memberFunctor.{w} n i)) i)
  constructor
  · intro σ τ h
    have h' : ∀ i, σ ⋙ memberFunctor n i = τ ⋙ memberFunctor n i :=
      fun i => by rw [← hπ, ← hπ, h]
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => Subsingleton.elim _ _)
    ext a
    have := congrArg (fun q : Fibre.{w} 1 => q.mem 0) (Functor.congr_obj (h' a) j)
    exact (push_rho a _ 0).symm.trans ((iff_of_eq this).trans (push_rho a _ 0))
  · intro z
    let zc : Fin n → ComposableArrows (Fibre.{w} 1) Δ.unop.len := fun i =>
      (Pi.π (fun _ : Fin n => nerve (Fibre.{w} 1)) i).app Δ z
    let σ : ComposableArrows (Fibre.{w} n) Δ.unop.len :=
      { obj := fun j => ⟨fun i => ((zc i).obj j).mem 0⟩
        map := fun f => ⟨fun i h => ((zc i).map f).down 0 h⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨σ, pi_obj_ext _ _ _ fun i => (hπ i σ).trans ?_⟩
    refine CategoryTheory.Functor.ext (fun j => ?_) (fun i j f => Subsingleton.elim _ _)
    ext b
    obtain rfl : b = 0 := Subsingleton.elim _ _
    exact push_rho i _ 0

/-- The nerve of the category of finite families of propositions, with its map to the nerve
of pointed finite sets, is a symmetric monoidal infinity-category: the propositions with
disjunction as tensor product. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal proj.{w} where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => pushMap.{w} (m := n) (k := 1) (FinPtd.rho.{w} n i),
      fun i => isAssociatedFunctor_pushMap _, ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n => nerveMap (memberFunctor.{w} n i)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro Δ
      exact (isIso_iff_bijective _).2 (segal_app_bijective n Δ)
    have h2 : (Pi.lift fun i : Fin n => pushMap.{w} (m := n) (k := 1) (FinPtd.rho.{w} n i)) =
        (fibreIso n).inv ≫ (Pi.lift fun i : Fin n => nerveMap (memberFunctor.{w} n i)) ≫
          Limits.Pi.map (fun _ : Fin n => (fibreIso.{w} 1).hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp [pushMap]
    rw [h2]
    have : InnerFibration proj.{w} := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

end PropFam

end InfinityCat
