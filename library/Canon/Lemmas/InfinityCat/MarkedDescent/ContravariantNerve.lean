import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The relative nerve of a contravariant diagram

For a presheaf `P` of simplicial sets on a category `I`, an `n`-simplex of the contravariant
relative nerve is a chain of `n` maps in `I` with compatible simplices of the values at the first
objects of the sub-chains (dual to Lurie, *Higher topos theory*, Definition 3.2.5.2).  A natural
transformation of the index functors gives a homotopy.

## Main definitions and results

* `InfinityCat.relativeContravariantNerve P`, `relativeContravariantNerve.proj`, `relativeContravariantNerve.desc`.
* `InfinityCat.relativeContravariantNerve.map`: functoriality.
* `InfinityCat.relativeContravariantNerve.exists_homotopy`: homotopies from natural transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- A simplex of the contravariant relative nerve: a chain in `I` and, for each sub-chain, a
simplex of the value at its first object, compatibly. -/
@[ext]
structure ContravariantNerveSimplex (P : Iᵒᵖ ⥤ SSet.{u}) (n : SimplexCategory) : Type u where
  /-- The chain in the index category. -/
  chain : ComposableArrows I n.len
  /-- The simplices in the values at the first object of each sub-chain. -/
  family : ∀ (k : SimplexCategory) (θ : k ⟶ n),
    (P.obj (op (chain.obj (θ.toOrderHom 0)))).obj (op k)
  compat : ∀ (k l : SimplexCategory) (ψ : l ⟶ k) (θ : k ⟶ n),
    (P.map (chain.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))).op).app
        (op l) (family l (ψ ≫ θ)) =
      (P.obj (op (chain.obj (θ.toOrderHom 0)))).map ψ.op (family k θ)

/-- The relative nerve of a contravariant diagram of simplicial sets. -/
noncomputable def relativeContravariantNerve (P : Iᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj n := ContravariantNerveSimplex P n.unop
  map {n m} φ := ↾fun s ↦
    { chain := s.chain.whiskerLeft φ.unop.toOrderHom.monotone.functor
      family := fun k θ ↦ s.family k (θ ≫ φ.unop)
      compat := fun k l ψ θ ↦ s.compat k l ψ (θ ≫ φ.unop) }
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ContravariantNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_)
      exact eq_of_heq (congr_arg_heq (s.family k) (Category.comp_id θ))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ContravariantNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_)
      exact eq_of_heq (congr_arg_heq (s.family k) (Category.assoc θ g.unop f.unop).symm)

namespace relativeContravariantNerve

variable {P : Iᵒᵖ ⥤ SSet.{u}} {Q : Jᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}

/-- The chain of a simplex. -/
noncomputable def proj (P : Iᵒᵖ ⥤ SSet.{u}) : relativeContravariantNerve P ⟶ nerve I where
  app n := ↾fun s ↦ (show ContravariantNerveSimplex P n.unop from s).chain
  naturality _ _ _ := rfl

/-- A value transported along an equality of objects is the same value. -/
theorem map_eqToHom_heq (P : Iᵒᵖ ⥤ SSet.{u}) {i j : I} (h : i = j) {k : SimplexCategoryᵒᵖ}
    (x : (P.obj (op i)).obj k) : (P.map (eqToHom h.symm).op).app k x ≍ x := by
  subst h
  rw [eqToHom_refl, op_id, P.map_id]
  rfl

/-- Simplices over the same chain are equal when their families are. -/
theorem simplex_ext {n : SimplexCategory} {s t : ContravariantNerveSimplex P n}
    (h : s.chain = t.chain)
    (hf : ∀ (k : SimplexCategory) (θ : k ⟶ n),
      (P.map (eqToHom (Functor.congr_obj h (θ.toOrderHom 0)).symm).op).app (op k)
          (s.family k θ) = t.family k θ) : s = t := by
  refine ContravariantNerveSimplex.ext h (Function.hfunext rfl fun k k' hk => ?_)
  cases eq_of_heq hk
  refine Function.hfunext rfl fun θ θ' hθ => ?_
  cases eq_of_heq hθ
  exact (map_eqToHom_heq P (Functor.congr_obj h (θ.toOrderHom 0)) _).symm.trans
    (heq_of_eq (hf k θ))

/-- The family at the whole simplex, transported to the first object, restricts to the others. -/
theorem compat_id {n : SimplexCategory} (s : ContravariantNerveSimplex P n) {m : SimplexCategory}
    (φ : m ⟶ n) :
    (P.map (s.chain.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))).op).app (op m) (s.family m φ) =
      (P.obj (op (s.chain.obj 0))).map φ.op (s.family n (𝟙 n)) := by
  have h := s.compat n m φ (𝟙 n)
  have e := Category.comp_id φ
  refine Eq.trans ?_ h
  congr 2
  exact e.symm

/-- A cone under `P` with vertex `K` gives a map to `K`. -/
noncomputable def desc (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) : relativeContravariantNerve P ⟶ K where
  app n := ↾fun s ↦ (ε.app _).app n
    ((show ContravariantNerveSimplex P n.unop from s).family n.unop (𝟙 _))
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have h := compat_id (show ContravariantNerveSimplex P n.unop from s) φ.unop
    refine Eq.trans ?_ ((congrArg ((ε.app _).app m) h).trans
      (NatTrans.naturality_apply (ε.app _) φ _))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ε.naturality _) m) _).symm
    change (ε.app _).app m ((show ContravariantNerveSimplex P n.unop from s).family m.unop
      (𝟙 _ ≫ φ.unop)) = _
    congr 1
    exact eq_of_heq (congr_arg_heq ((show ContravariantNerveSimplex P n.unop from s).family m.unop)
      (Category.id_comp φ.unop))

/-- Functoriality along a functor of index categories and a transformation of diagrams. -/
noncomputable def map (F : I ⥤ J) (α : P ⟶ F.op ⋙ Q) :
    relativeContravariantNerve P ⟶ relativeContravariantNerve Q where
  app n := ↾fun s ↦
    { chain := (show ContravariantNerveSimplex P n.unop from s).chain ⋙ F
      family := fun k θ ↦ (α.app _).app (op k)
        ((show ContravariantNerveSimplex P n.unop from s).family k θ)
      compat := fun k l ψ θ ↦ by
        have h := (show ContravariantNerveSimplex P n.unop from s).compat k l ψ θ
        refine Eq.trans ?_ ((congrArg ((α.app _).app (op l)) h).trans
          (NatTrans.naturality_apply (α.app _) ψ.op _))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) (op l)) _).symm }
  naturality _ _ _ := rfl

theorem map_proj (F : I ⥤ J) (α : P ⟶ F.op ⋙ Q) :
    map F α ≫ proj Q = proj P ≫ nerveMap F := rfl

theorem map_desc (F : I ⥤ J) (α : P ⟶ F.op ⋙ Q) (ε : Q ⟶ (Functor.const Jᵒᵖ).obj K)
    (ε' : P ⟶ (Functor.const Iᵒᵖ).obj K) (h : ∀ i, α.app i ≫ ε.app (F.op.obj i) = ε'.app i) :
    map F α ≫ desc ε = desc ε' := by
  ext n s
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h _) n) _

variable {F₀ F₁ : I ⥤ J}

/-- A natural transformation as a functor on the product with the interval. -/
def interval (η : F₀ ⟶ F₁) : I × AsSmall.{u} (Fin 2) ⥤ J :=
  Functor.prod (𝟭 I) AsSmall.down ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η).flip

/-- The cylinder maps to the diagram pulled back along the interval. -/
def intervalTransformation (η : F₀ ⟶ F₁) (α₀ : P ⟶ F₀.op ⋙ Q) (α₁ : P ⟶ F₁.op ⋙ Q)
    (h : ∀ i, α₁.app i ≫ Q.map (η.app i.unop).op = α₀.app i) :
    (CategoryTheory.Prod.fst I (AsSmall.{u} (Fin 2))).op ⋙ P ⟶ (interval η).op ⋙ Q where
  app x := match x with
    | ⟨(i, ⟨0⟩)⟩ => α₀.app (op i)
    | ⟨(i, ⟨1⟩)⟩ => α₁.app (op i)
  naturality := by
    rintro ⟨i, ⟨t⟩⟩ ⟨j, ⟨t'⟩⟩ ⟨f, ⟨g⟩⟩
    have := leOfHom g
    fin_cases t <;> fin_cases t'
    · change P.map f.op ≫ α₀.app (op j) = α₀.app (op i) ≫ Q.map (F₀.map f ≫ 𝟙 _).op
      rw [Category.comp_id]
      exact α₀.naturality f.op
    · exact absurd (Fin.le_def.1 (leOfHom g)) (Nat.not_succ_le_zero 0)
    · change P.map f.op ≫ α₀.app (op j) = α₁.app (op i) ≫ Q.map (F₀.map f ≫ η.app i).op
      rw [op_comp, Q.map_comp, ← Category.assoc]
      exact (α₀.naturality f.op).trans (congrArg (· ≫ _) (h (op i)).symm)
    · change P.map f.op ≫ α₁.app (op j) = α₁.app (op i) ≫ Q.map (F₁.map f ≫ 𝟙 _).op
      rw [Category.comp_id]
      exact α₁.naturality f.op

/-- The product with the interval, as the relative nerve over the product with the interval. -/
noncomputable def cylinder (P : Iᵒᵖ ⥤ SSet.{u}) : relativeContravariantNerve P ⊗ Δ[1] ⟶
    relativeContravariantNerve ((CategoryTheory.Prod.fst I (AsSmall.{u} (Fin 2))).op ⋙ P) where
  app n := ↾fun x ↦
    { chain := (show ContravariantNerveSimplex P n.unop from x.1).chain.prod'
        ((stdSimplex.asOrderHom x.2).monotone.functor ⋙ AsSmall.up)
      family := fun k θ ↦ (show ContravariantNerveSimplex P n.unop from x.1).family k θ
      compat := fun k l ψ θ ↦ (show ContravariantNerveSimplex P n.unop from x.1).compat k l ψ θ }
  naturality _ _ _ := rfl

/-- **A natural transformation gives a homotopy** of maps of relative nerves, constant under
compatible cones. -/
theorem exists_homotopy (η : F₀ ⟶ F₁) (α₀ : P ⟶ F₀.op ⋙ Q) (α₁ : P ⟶ F₁.op ⋙ Q)
    (h : ∀ i, α₁.app i ≫ Q.map (η.app i.unop).op = α₀.app i)
    (ε : Q ⟶ (Functor.const Jᵒᵖ).obj K) (ε' : P ⟶ (Functor.const Iᵒᵖ).obj K)
    (hε : ∀ i, α₁.app i ≫ ε.app (F₁.op.obj i) = ε'.app i) :
    ∃ H : relativeContravariantNerve P ⊗ Δ[1] ⟶ relativeContravariantNerve Q,
      ι₀ ≫ H = map F₀ α₀ ∧ ι₁ ≫ H = map F₁ α₁ ∧ H ≫ desc ε = fst _ _ ≫ desc ε' := by
  have hε₀ : ∀ i, α₀.app i ≫ ε.app (F₀.op.obj i) = ε'.app i := fun i => by
    rw [← h, Category.assoc]
    refine Eq.trans ?_ (hε i)
    congr 1
    exact (ε.naturality (η.app i.unop).op).trans (Category.comp_id _)
  refine ⟨cylinder P ≫ map (interval η) (intervalTransformation η α₀ α₁ h), ?_, ?_, ?_⟩
  · ext n s
    refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) fun k θ => ?_
    · change F₀.map _ ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact eq_of_heq ((map_eqToHom_heq Q rfl _).trans HEq.rfl)
  · ext n s
    refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) fun k θ => ?_
    · change F₁.map _ ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact eq_of_heq ((map_eqToHom_heq Q rfl _).trans HEq.rfl)
  · rw [Category.assoc, map_desc _ _ ε (Functor.whiskerLeft
      (CategoryTheory.Prod.fst I (AsSmall.{u} (Fin 2))).op ε') ?_]
    · rfl
    · rintro ⟨i, ⟨t⟩⟩
      fin_cases t
      · exact hε₀ (op i)
      · exact hε (op i)

/-- The inclusion of a value, over a constant chain. -/
noncomputable def inclusion (P : Iᵒᵖ ⥤ SSet.{u}) (i : I) :
    P.obj (op i) ⟶ relativeContravariantNerve P where
  app n := ↾fun x ↦
    { chain := (Functor.const _).obj i
      family := fun _ θ ↦ (P.obj (op i)).map θ.op x
      compat := fun k l ψ θ ↦ by
        change (P.map (𝟙 i).op).app (op l) ((P.obj (op i)).map (θ.op ≫ ψ.op) x) = _
        rw [op_id, P.map_id]
        exact Functor.map_comp_apply (P.obj (op i)) θ.op ψ.op x }
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine ContravariantNerveSimplex.ext rfl (heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_))
    exact (Functor.map_comp_apply (P.obj (op i)) φ θ.op x).symm

theorem inclusion_desc (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) (i : I) :
    inclusion P i ≫ desc ε = ε.app (op i) := by
  ext n x
  exact congrArg ((ε.app (op i)).app n) (Functor.map_id_apply (P.obj (op i)) _ x)

/-- The map induced by the identities is the identity. -/
theorem map_id (P : Iᵒᵖ ⥤ SSet.{u}) : map (Q := P) (𝟭 I) (𝟙 P) = 𝟙 (relativeContravariantNerve P) := rfl

/-- The map that pushes all values to one of them along a section of the cone. -/
theorem map_const (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) (i₀ : I) (σ : K ⟶ P.obj (op i₀))
    (α : P ⟶ ((Functor.const I).obj i₀).op ⋙ P) (hα : ∀ i, α.app i = ε.app i ≫ σ) :
    map ((Functor.const I).obj i₀) α = desc ε ≫ σ ≫ inclusion P i₀ := by
  ext n s
  refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) fun k θ => ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine eq_of_heq ((map_eqToHom_heq P rfl _).trans (heq_of_eq ?_))
    let t : ContravariantNerveSimplex P n.unop := s
    have h := congrArg (fun x => σ.app _ ((ε.app _).app (op k) x)) (compat_id t θ)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (ε.naturality (t.chain.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).op) (op k))
        (t.family k θ)
    refine (congrArg (fun f => f.app (op k) (t.family k θ)) (hα (op _))).trans ?_
    refine (congrArg (σ.app (op k)) h₁).symm.trans (h.trans ?_)
    exact (congrArg (σ.app (op k)) (NatTrans.naturality_apply (ε.app _) θ.op _)).trans
      (NatTrans.naturality_apply σ θ.op _)

variable {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- **The split case.** CoCartesian sections descend along the map to `K` of the contravariant
relative nerve of a diagram over `K`, if the cone has a section at one object and the diagram
shifts compatibly towards it. -/
theorem descends_of_shift (hq : InnerFibration q) (v : K ⟶ S)
    (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) (D : I ⥤ I) (η : 𝟭 I ⟶ D) {i₀ : I}
    (η₀ : (Functor.const I).obj i₀ ⟶ D) (c : P ⟶ D.op ⋙ P) (σ : K ⟶ P.obj (op i₀))
    (hσ : σ ≫ ε.app (op i₀) = 𝟙 K) (hη : ∀ i, c.app i ≫ P.map (η.app i.unop).op = 𝟙 _)
    (hη₀ : ∀ i, c.app i ≫ P.map (η₀.app i.unop).op = ε.app i ≫ σ)
    (hc : ∀ i, c.app i ≫ ε.app (D.op.obj i) = ε.app i) :
    MarkedPair.Descends q v (desc ε) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy η (Q := P) (𝟙 P) c hη ε ε hc
  obtain ⟨α, hα⟩ : ∃ α : P ⟶ ((Functor.const I).obj i₀).op ⋙ P, ∀ i, α.app i = ε.app i ≫ σ := by
    refine ⟨{ app := fun i => ε.app i ≫ σ, naturality := fun i j f => ?_ }, fun i => rfl⟩
    change P.map f ≫ ε.app j ≫ σ = (ε.app i ≫ σ) ≫ P.map (𝟙 _)
    rw [P.map_id, Category.comp_id, ← Category.assoc, ε.naturality]
    rfl
  obtain ⟨H', h₀', h₁', hH'⟩ :=
    exists_homotopy η₀ α c (fun i => (hη₀ i).trans (hα i).symm) ε ε hc
  refine MarkedPair.descends_of_section hq _ (σ ≫ inclusion P i₀) ?_ (map D c) H H' ?_ ?_
    (h₀.trans (map_id P)) h₁ (h₀'.trans (map_const ε i₀ σ α hα)) h₁'
  · rw [Category.assoc, inclusion_desc, hσ]
  · rw [reassoc_of% hH]
  · rw [reassoc_of% hH']

end relativeContravariantNerve

end InfinityCat
