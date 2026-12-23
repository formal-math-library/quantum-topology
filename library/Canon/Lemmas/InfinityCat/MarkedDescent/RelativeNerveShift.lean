import Canon.Export.Higher.RelativeNerve
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerve

/-!
# Descent along the relative nerve of a split diagram

The homotopies of relative nerves given by natural transformations of the index functors, and the
descent of coCartesian sections along the map to `K` of the relative nerve of a diagram over `K`
that shifts towards a section; for the Čech nerve of a split map this is the extra degeneracy.

## Main results

* `InfinityCat.RelativeNerveShift.exists_homotopy`.
* `InfinityCat.RelativeNerveShift.descends_of_shift`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Export (RelativeNerveSimplex relativeNerve)
open InfinityCat.relativeContravariantNerve (interval)
open InfinityCat.Monadicity (simplex_ext map_eqToHom_heq)

namespace InfinityCat.RelativeNerveShift

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {P : I ⥤ SSet.{u}} {Q : J ⥤ SSet.{u}}
  {K : SSet.{u}}

/-- The component at a face pushed to the last object is the face of the whole family's. -/
theorem compat_id {n : SimplexCategory} (s : RelativeNerveSimplex P n) {m : SimplexCategory}
    (φ : m ⟶ n) :
    (P.map (s.chain.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last m.len)))))).app (op m)
        (s.family m φ) =
      (P.obj (s.chain.obj (Fin.last n.len))).map φ.op (s.family n (𝟙 n)) := by
  have h := s.compat n m φ (𝟙 n)
  refine Eq.trans ?_ h
  congr 2
  exact (Category.comp_id φ).symm

/-- A cocone under `P` with vertex `K` gives a map to `K`. -/
noncomputable def desc (ε : P ⟶ (Functor.const I).obj K) : relativeNerve P ⟶ K where
  app n := ↾fun s ↦ (ε.app _).app n
    ((show RelativeNerveSimplex P n.unop from s).family n.unop (𝟙 _))
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have h := compat_id (show RelativeNerveSimplex P n.unop from s) φ.unop
    refine Eq.trans ?_ ((congrArg ((ε.app _).app m) h).trans
      (NatTrans.naturality_apply (ε.app _) φ _))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ε.naturality _) m) _).symm
    change (ε.app _).app m ((show RelativeNerveSimplex P n.unop from s).family m.unop
      (𝟙 _ ≫ φ.unop)) = _
    congr 1
    exact eq_of_heq (congr_arg_heq ((show RelativeNerveSimplex P n.unop from s).family m.unop)
      (Category.id_comp φ.unop))

/-- Functoriality along a functor of index categories and a transformation of diagrams. -/
noncomputable def map (F : I ⥤ J) (α : P ⟶ F ⋙ Q) : relativeNerve P ⟶ relativeNerve Q where
  app n := ↾fun s ↦
    { chain := (show RelativeNerveSimplex P n.unop from s).chain ⋙ F
      family := fun k θ ↦ (α.app _).app (op k)
        ((show RelativeNerveSimplex P n.unop from s).family k θ)
      compat := fun k l ψ θ ↦ by
        have h := (show RelativeNerveSimplex P n.unop from s).compat k l ψ θ
        refine Eq.trans ?_ ((congrArg ((α.app _).app (op l)) h).trans
          (NatTrans.naturality_apply (α.app _) ψ.op _))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) (op l)) _).symm }
  naturality _ _ _ := rfl

theorem map_desc (F : I ⥤ J) (α : P ⟶ F ⋙ Q) (ε : Q ⟶ (Functor.const J).obj K)
    (ε' : P ⟶ (Functor.const I).obj K) (h : ∀ i, α.app i ≫ ε.app (F.obj i) = ε'.app i) :
    map F α ≫ desc ε = desc ε' := by
  ext n s
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h _) n) _

variable {F₀ F₁ : I ⥤ J}

/-- The cylinder maps to the diagram pulled back along the interval. -/
def intervalTransformation (η : F₀ ⟶ F₁) (α₀ : P ⟶ F₀ ⋙ Q) (α₁ : P ⟶ F₁ ⋙ Q)
    (h : ∀ i, α₀.app i ≫ Q.map (η.app i) = α₁.app i) :
    CategoryTheory.Prod.fst I (AsSmall.{u} (Fin 2)) ⋙ P ⟶ interval η ⋙ Q where
  app x := match x with
    | ⟨i, ⟨0⟩⟩ => α₀.app i
    | ⟨i, ⟨1⟩⟩ => α₁.app i
  naturality := by
    rintro ⟨i, ⟨t⟩⟩ ⟨j, ⟨t'⟩⟩ ⟨f, ⟨g⟩⟩
    fin_cases t <;> fin_cases t'
    · change P.map f ≫ α₀.app j = α₀.app i ≫ Q.map (F₀.map f ≫ 𝟙 _)
      rw [Category.comp_id]
      exact α₀.naturality f
    · change P.map f ≫ α₁.app j = α₀.app i ≫ Q.map (F₀.map f ≫ η.app j)
      rw [Q.map_comp, ← Category.assoc]
      refine ((congrArg (P.map f ≫ ·) (h j)).symm.trans ?_)
      rw [← Category.assoc]
      exact congrArg (· ≫ _) (α₀.naturality f)
    · exact absurd (Fin.le_def.1 (leOfHom g)) (Nat.not_succ_le_zero 0)
    · change P.map f ≫ α₁.app j = α₁.app i ≫ Q.map (F₁.map f ≫ 𝟙 _)
      rw [Category.comp_id]
      exact α₁.naturality f

/-- The product with the interval, as the relative nerve over the product with the interval. -/
noncomputable def cylinder (P : I ⥤ SSet.{u}) : relativeNerve P ⊗ Δ[1] ⟶
    relativeNerve (CategoryTheory.Prod.fst I (AsSmall.{u} (Fin 2)) ⋙ P) where
  app n := ↾fun x ↦
    { chain := (show RelativeNerveSimplex P n.unop from x.1).chain.prod'
        ((stdSimplex.asOrderHom x.2).monotone.functor ⋙ AsSmall.up)
      family := fun k θ ↦ (show RelativeNerveSimplex P n.unop from x.1).family k θ
      compat := fun k l ψ θ ↦ (show RelativeNerveSimplex P n.unop from x.1).compat k l ψ θ }
  naturality _ _ _ := rfl

/-- A natural transformation gives a homotopy of maps of relative nerves, constant under
compatible cocones. -/
theorem exists_homotopy (η : F₀ ⟶ F₁) (α₀ : P ⟶ F₀ ⋙ Q) (α₁ : P ⟶ F₁ ⋙ Q)
    (h : ∀ i, α₀.app i ≫ Q.map (η.app i) = α₁.app i)
    (ε : Q ⟶ (Functor.const J).obj K) (ε' : P ⟶ (Functor.const I).obj K)
    (hε : ∀ i, α₀.app i ≫ ε.app (F₀.obj i) = ε'.app i) :
    ∃ H : relativeNerve P ⊗ Δ[1] ⟶ relativeNerve Q,
      ι₀ ≫ H = map F₀ α₀ ∧ ι₁ ≫ H = map F₁ α₁ ∧ H ≫ desc ε = fst _ _ ≫ desc ε' := by
  have hε₁ : ∀ i, α₁.app i ≫ ε.app (F₁.obj i) = ε'.app i := fun i => by
    rw [← h, Category.assoc]
    refine Eq.trans ?_ (hε i)
    congr 1
    exact (ε.naturality (η.app i)).trans (Category.comp_id _)
  refine ⟨cylinder P ≫ map (interval η) (intervalTransformation η α₀ α₁ h), ?_, ?_, ?_⟩
  · ext n s
    refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) fun k θ => ?_
    · change F₀.map _ ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact eq_of_heq (map_eqToHom_heq Q rfl _)
  · ext n s
    refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) fun k θ => ?_
    · change F₁.map _ ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
      exact (Category.comp_id _).symm
    · exact eq_of_heq (map_eqToHom_heq Q rfl _)
  · rw [Category.assoc, map_desc _ _ ε (Functor.whiskerLeft
      (CategoryTheory.Prod.fst I (AsSmall.{u} (Fin 2))) ε') ?_]
    · rfl
    · rintro ⟨i, ⟨t⟩⟩
      fin_cases t
      · exact hε i
      · exact hε₁ i

/-- The inclusion of a value, over a constant chain. -/
noncomputable def inclusion (P : I ⥤ SSet.{u}) (i : I) : P.obj i ⟶ relativeNerve P where
  app n := ↾fun x ↦
    { chain := (Functor.const _).obj i
      family := fun _ θ ↦ (P.obj i).map θ.op x
      compat := fun k l ψ θ ↦ by
        change (P.map (𝟙 i)).app (op l) ((P.obj i).map (θ.op ≫ ψ.op) x) = _
        rw [P.map_id]
        exact Functor.map_comp_apply (P.obj i) θ.op ψ.op x }
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_))
    exact (Functor.map_comp_apply (P.obj i) φ θ.op x).symm

theorem inclusion_desc (ε : P ⟶ (Functor.const I).obj K) (i : I) :
    inclusion P i ≫ desc ε = ε.app i := by
  ext n x
  exact congrArg ((ε.app i).app n) (Functor.map_id_apply (P.obj i) _ x)

/-- The map that pushes all values to one of them along a section of the cocone. -/
theorem map_const (ε : P ⟶ (Functor.const I).obj K) (i₀ : I) (σ : K ⟶ P.obj i₀)
    (α : P ⟶ (Functor.const I).obj i₀ ⋙ P) (hα : ∀ i, α.app i = ε.app i ≫ σ) :
    map ((Functor.const I).obj i₀) α = desc ε ≫ σ ≫ inclusion P i₀ := by
  ext n s
  refine simplex_ext (CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_) fun k θ => ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine eq_of_heq ((map_eqToHom_heq P rfl _).trans (heq_of_eq ?_))
    let t : RelativeNerveSimplex P n.unop := s
    have h := congrArg (fun x => σ.app _ ((ε.app _).app (op k) x)) (compat_id t θ)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (ε.naturality (t.chain.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k.len)))))) (op k))
        (t.family k θ)
    refine (congrArg (fun f => f.app (op k) (t.family k θ)) (hα _)).trans ?_
    refine (congrArg (σ.app (op k)) h₁).symm.trans (h.trans ?_)
    exact (congrArg (σ.app (op k)) (NatTrans.naturality_apply (ε.app _) θ.op _)).trans
      (NatTrans.naturality_apply σ θ.op _)

variable {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- **The split case.** CoCartesian sections descend along the map to `K` of the relative nerve
of a diagram over `K`, if the cocone has a section at one object and the diagram shifts
compatibly towards it. -/
theorem descends_of_shift (hq : InnerFibration q) (v : K ⟶ S)
    (ε : P ⟶ (Functor.const I).obj K) (D : I ⥤ I) (η : D ⟶ 𝟭 I) {i₀ : I}
    (η₀ : D ⟶ (Functor.const I).obj i₀) (c : P ⟶ D ⋙ P) (σ : K ⟶ P.obj i₀)
    (hσ : σ ≫ ε.app i₀ = 𝟙 K) (hη : ∀ i, c.app i ≫ P.map (η.app i) = 𝟙 _)
    (hη₀ : ∀ i, c.app i ≫ P.map (η₀.app i) = ε.app i ≫ σ)
    (hc : ∀ i, c.app i ≫ ε.app (D.obj i) = ε.app i) :
    MarkedPair.Descends q v (desc ε) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy η (Q := P) c (𝟙 P) hη ε ε hc
  obtain ⟨α, hα⟩ : ∃ α : P ⟶ (Functor.const I).obj i₀ ⋙ P, ∀ i, α.app i = ε.app i ≫ σ := by
    refine ⟨{ app := fun i => ε.app i ≫ σ, naturality := fun i j f => ?_ }, fun i => rfl⟩
    change P.map f ≫ ε.app j ≫ σ = (ε.app i ≫ σ) ≫ P.map (𝟙 _)
    rw [P.map_id, Category.comp_id, ← Category.assoc, ε.naturality]
    rfl
  obtain ⟨H', h₀', h₁', hH'⟩ :=
    exists_homotopy η₀ c α (fun i => (hη₀ i).trans (hα i).symm) ε ε hc
  refine MarkedPair.descends_of_section_of_span hq _ (σ ≫ inclusion P i₀) ?_ (map D c) H H'
    ?_ ?_ h₀ h₁ h₀' (h₁'.trans (map_const ε i₀ σ α hα))
  · rw [Category.assoc, inclusion_desc, hσ]
  · rw [reassoc_of% hH]
  · rw [reassoc_of% hH']

end InfinityCat.RelativeNerveShift
