import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerve

/-!
# The simplicial replacement of a contravariant diagram

For a presheaf `P` of simplicial sets on a category `J`, an `n`-simplex of the simplicial
replacement is a chain of `n` maps in `J` with an `n`-simplex of the value at its last object.
It models the colimit of `P` up to homotopy (Bousfield–Kan, *Homotopy limits, completions and
localizations*, XII.2), and maps out of it are the compatible families of maps out of the values
indexed by the chains, so sections over it are the limit of those over the values.

## Main definitions and results

* `InfinityCat.replacement P`, `replacement.proj`, `replacement.desc`, `replacement.map`.
* `InfinityCat.replacement.exists_homotopy`: homotopies from natural transformations.
* `InfinityCat.replacement.descends_of_shift`: the split case of descent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- A simplex of the replacement: a chain and a simplex of the value at its last object. -/
@[ext]
structure ReplacementSimplex (P : Jᵒᵖ ⥤ SSet.{u}) (n : SimplexCategory) : Type u where
  /-- The chain in the index category. -/
  chain : ComposableArrows J n.len
  /-- The simplex of the value at the last object. -/
  value : (P.obj (op (chain.obj (Fin.last n.len)))).obj (op n)

/-- The face of a simplex of the replacement. -/
def ReplacementSimplex.face {P : Jᵒᵖ ⥤ SSet.{u}} {n m : SimplexCategory}
    (s : ReplacementSimplex P n) (φ : m ⟶ n) : ReplacementSimplex P m where
  chain := s.chain.whiskerLeft φ.toOrderHom.monotone.functor
  value := (P.map (s.chain.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last m.len))))).op).app
    (op m) ((P.obj _).map φ.op s.value)

/-- The simplicial replacement of a contravariant diagram. -/
def replacement (P : Jᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj n := ReplacementSimplex P n.unop
  map {n m} φ := ↾fun s ↦ (show ReplacementSimplex P n.unop from s).face φ.unop
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    obtain ⟨c, x⟩ := (show ReplacementSimplex P n.unop from s)
    refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
    change (P.map (c.map (homOfLE _)).op).app n ((P.obj _).map (𝟙 n) x) = x
    rw [Functor.map_id_apply, show homOfLE (Fin.le_last (Fin.last n.unop.len)) = 𝟙 _ from rfl,
      c.map_id, op_id, P.map_id]
    rfl
  map_comp {n m l} φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    obtain ⟨c, x⟩ := (show ReplacementSimplex P n.unop from s)
    refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
    change (P.map (c.map (homOfLE _)).op).app l ((P.obj _).map (φ ≫ ψ) x) =
      (P.map (c.map (homOfLE _)).op).app l ((P.obj _).map ψ
        ((P.map (c.map (homOfLE _)).op).app m ((P.obj _).map φ x)))
    rw [← NatTrans.naturality_apply (P.map _) ψ, ← Functor.map_comp_apply]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (P.map_comp (c.map (homOfLE _)).op (c.map (homOfLE _)).op) l) _)
    rw [← op_comp, ← Functor.map_comp]
    rfl

namespace replacement

variable {P : Jᵒᵖ ⥤ SSet.{u}} {Q : Iᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}

/-- The chain of a simplex. -/
def proj (P : Jᵒᵖ ⥤ SSet.{u}) : replacement P ⟶ nerve J where
  app n := ↾fun s ↦ (show ReplacementSimplex P n.unop from s).chain
  naturality _ _ _ := rfl

/-- Simplices over the same chain are equal when their values are. -/
theorem simplex_ext {n : SimplexCategory} {s t : ReplacementSimplex P n} (h : s.chain = t.chain)
    (hv : (P.map (eqToHom (Functor.congr_obj h (Fin.last n.len)).symm).op).app (op n) s.value =
      t.value) : s = t :=
  ReplacementSimplex.ext h
    ((relativeContravariantNerve.map_eqToHom_heq P (Functor.congr_obj h (Fin.last n.len))
      _).symm.trans (heq_of_eq hv))

/-- A cone under `P` with vertex `K` gives a map to `K`. -/
def desc (ε : P ⟶ (Functor.const Jᵒᵖ).obj K) : replacement P ⟶ K where
  app n := ↾fun s ↦ (ε.app _).app n (show ReplacementSimplex P n.unop from s).value
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality _) m) _).trans
      (NatTrans.naturality_apply (ε.app _) φ _)

/-- Functoriality along a functor of index categories and a transformation of diagrams. -/
def map (F : J ⥤ I) (α : P ⟶ F.op ⋙ Q) : replacement P ⟶ replacement Q where
  app n := ↾fun s ↦
    { chain := (show ReplacementSimplex P n.unop from s).chain ⋙ F
      value := (α.app _).app n (show ReplacementSimplex P n.unop from s).value }
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) m) _).trans ?_
    exact congrArg ((Q.map _).app m) (NatTrans.naturality_apply (α.app _) φ _)

theorem map_proj (F : J ⥤ I) (α : P ⟶ F.op ⋙ Q) :
    map F α ≫ proj Q = proj P ≫ nerveMap F := rfl

theorem map_desc (F : J ⥤ I) (α : P ⟶ F.op ⋙ Q) (ε : Q ⟶ (Functor.const Iᵒᵖ).obj K)
    (ε' : P ⟶ (Functor.const Jᵒᵖ).obj K) (h : ∀ i, α.app i ≫ ε.app (F.op.obj i) = ε'.app i) :
    map F α ≫ desc ε = desc ε' := by
  ext n s
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h _) n) _

/-- The inclusion of a value, over a constant chain. -/
def inclusion (P : Jᵒᵖ ⥤ SSet.{u}) (j : J) : P.obj (op j) ⟶ replacement P where
  app n := ↾fun x ↦ { chain := (Functor.const _).obj j, value := x }
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
    change (P.obj (op j)).map φ x = (P.map (𝟙 j).op).app m ((P.obj (op j)).map φ x)
    rw [op_id, P.map_id]
    rfl

theorem inclusion_desc (ε : P ⟶ (Functor.const Jᵒᵖ).obj K) (j : J) :
    inclusion P j ≫ desc ε = ε.app (op j) := rfl

/-- The map induced by the identities is the identity. -/
theorem map_id (P : Jᵒᵖ ⥤ SSet.{u}) : map (Q := P) (𝟭 J) (𝟙 P) = 𝟙 (replacement P) := rfl

/-- The map that pushes all values to one of them along a section of the cone. -/
theorem map_const (ε : P ⟶ (Functor.const Jᵒᵖ).obj K) (j₀ : J) (σ : K ⟶ P.obj (op j₀))
    (α : P ⟶ ((Functor.const J).obj j₀).op ⋙ P) (hα : ∀ i, α.app i = ε.app i ≫ σ) :
    map ((Functor.const J).obj j₀) α = desc ε ≫ σ ≫ inclusion P j₀ := by
  ext n s
  refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine eq_of_heq ((relativeContravariantNerve.map_eqToHom_heq P rfl _).trans (heq_of_eq ?_))
    exact congrArg (fun f => f.app n (show ReplacementSimplex P n.unop from s).value) (hα _)

/-- The product with the interval, as the replacement over the product with the interval. -/
def cylinder (P : Jᵒᵖ ⥤ SSet.{u}) : replacement P ⊗ Δ[1] ⟶
    replacement ((CategoryTheory.Prod.fst J (AsSmall.{u} (Fin 2))).op ⋙ P) where
  app n := ↾fun x ↦
    { chain := (show ReplacementSimplex P n.unop from x.1).chain.prod'
        ((stdSimplex.asOrderHom x.2).monotone.functor ⋙ AsSmall.up)
      value := (show ReplacementSimplex P n.unop from x.1).value }
  naturality _ _ _ := rfl

variable {F₀ F₁ : J ⥤ I}

/-- **A natural transformation gives a homotopy** of maps of replacements, constant under
compatible cones. -/
theorem exists_homotopy (η : F₀ ⟶ F₁) (α₀ : P ⟶ F₀.op ⋙ Q) (α₁ : P ⟶ F₁.op ⋙ Q)
    (h : ∀ i, α₁.app i ≫ Q.map (η.app i.unop).op = α₀.app i)
    (ε : Q ⟶ (Functor.const Iᵒᵖ).obj K) (ε' : P ⟶ (Functor.const Jᵒᵖ).obj K)
    (hε : ∀ i, α₁.app i ≫ ε.app (F₁.op.obj i) = ε'.app i) :
    ∃ H : replacement P ⊗ Δ[1] ⟶ replacement Q,
      ι₀ ≫ H = map F₀ α₀ ∧ ι₁ ≫ H = map F₁ α₁ ∧ H ≫ desc ε = fst _ _ ≫ desc ε' := by
  have hε₀ : ∀ i, α₀.app i ≫ ε.app (F₀.op.obj i) = ε'.app i := fun i => by
    rw [← h, Category.assoc]
    refine Eq.trans ?_ (hε i)
    congr 1
    exact (ε.naturality (η.app i.unop).op).trans (Category.comp_id _)
  refine ⟨cylinder P ≫ map (relativeContravariantNerve.interval η)
    (relativeContravariantNerve.intervalTransformation η α₀ α₁ h), ?_, ?_, ?_⟩
  · ext n s
    refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) ?_
    · change F₀.map _ ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact eq_of_heq ((relativeContravariantNerve.map_eqToHom_heq Q rfl _).trans HEq.rfl)
  · ext n s
    refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) ?_
    · change F₁.map _ ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact eq_of_heq ((relativeContravariantNerve.map_eqToHom_heq Q rfl _).trans HEq.rfl)
  · rw [Category.assoc, map_desc _ _ ε (Functor.whiskerLeft
      (CategoryTheory.Prod.fst J (AsSmall.{u} (Fin 2))).op ε') ?_]
    · rfl
    · rintro ⟨i, ⟨t⟩⟩
      fin_cases t
      · exact hε₀ (op i)
      · exact hε (op i)

variable {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- **The split case.** CoCartesian sections descend along the map to `K` of the replacement of
a diagram over `K`, if the cone has a section at one object and the diagram shifts compatibly
towards it. -/
theorem descends_of_shift (hq : InnerFibration q) (v : K ⟶ S)
    (ε : P ⟶ (Functor.const Jᵒᵖ).obj K) (D : J ⥤ J) (η : 𝟭 J ⟶ D) {j₀ : J}
    (η₀ : (Functor.const J).obj j₀ ⟶ D) (c : P ⟶ D.op ⋙ P) (σ : K ⟶ P.obj (op j₀))
    (hσ : σ ≫ ε.app (op j₀) = 𝟙 K) (hη : ∀ i, c.app i ≫ P.map (η.app i.unop).op = 𝟙 _)
    (hη₀ : ∀ i, c.app i ≫ P.map (η₀.app i.unop).op = ε.app i ≫ σ)
    (hc : ∀ i, c.app i ≫ ε.app (D.op.obj i) = ε.app i) :
    MarkedPair.Descends q v (desc ε) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy η (Q := P) (𝟙 P) c hη ε ε hc
  obtain ⟨α, hα⟩ : ∃ α : P ⟶ ((Functor.const J).obj j₀).op ⋙ P, ∀ i, α.app i = ε.app i ≫ σ := by
    refine ⟨{ app := fun i => ε.app i ≫ σ, naturality := fun i j f => ?_ }, fun i => rfl⟩
    change P.map f ≫ ε.app j ≫ σ = (ε.app i ≫ σ) ≫ P.map (𝟙 _)
    rw [P.map_id, Category.comp_id, ← Category.assoc, ε.naturality]
    rfl
  obtain ⟨H', h₀', h₁', hH'⟩ :=
    exists_homotopy η₀ α c (fun i => (hη₀ i).trans (hα i).symm) ε ε hc
  refine MarkedPair.descends_of_section hq _ (σ ≫ inclusion P j₀) ?_ (map D c) H H' ?_ ?_
    (h₀.trans (map_id P)) h₁ (h₀'.trans (map_const ε j₀ σ α hα)) h₁'
  · rw [Category.assoc, inclusion_desc, hσ]
  · rw [reassoc_of% hH]
  · rw [reassoc_of% hH']

end replacement

end InfinityCat
