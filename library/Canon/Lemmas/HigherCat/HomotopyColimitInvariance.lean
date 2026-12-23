import Canon.HigherCat.HomotopyColimit
import Canon.Lemmas.HigherCat.LiftCells
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.ObjectwiseFactorization

/-!
# Homotopy invariance of the homotopy colimit

A natural transformation of diagrams of simplicial sets that is a monomorphism and a weak
homotopy equivalence at every object induces a weak homotopy equivalence of homotopy colimits:
over the nerve of the index category the homotopy colimit is built by attaching, for every
nondegenerate chain `j₀ ⟶ ⋯ ⟶ j_n`, the product of the value at `j₀` with `Δ[n]` along its part
over the boundary. Factorisation through mapping cylinders removes the hypothesis that the map is
a monomorphism.

## Main results

* `HigherCat.isWeakEquivalence_homotopyColimit_map_of_mono`
* `HigherCat.isWeakEquivalence_homotopyColimit_map`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

variable {J : Type u} [SmallCategory J]

namespace homotopyColimit

/-- The chain of the index category under a simplex of the homotopy colimit. -/
def toNerve (F : J ⥤ SSet.{u}) : (homotopyColimit J).obj F ⟶ nerve J where
  app k := ↾fun c => (c : ComposableArrows _ _) ⋙ CategoryOfElements.π (F.flip.obj k)

/-- A chain of elements is determined by its chain of objects and its first element. -/
theorem elements_chain_ext {P : J ⥤ Type u} {n : ℕ} (c c' : Fin (n + 1) ⥤ P.Elements)
    (hπ : c ⋙ CategoryOfElements.π P = c' ⋙ CategoryOfElements.π P)
    (h₀ : c.obj 0 = c'.obj 0) : c = c' := by
  have key : ∀ {a a' : P.Elements} {b b' : J} (f : a.1 ⟶ b) (f' : a'.1 ⟶ b') (p : a = a')
      (q : b = b'), f = eqToHom (congrArg Sigma.fst p) ≫ f' ≫ eqToHom q.symm →
      (⟨b, P.map f a.2⟩ : P.Elements) = ⟨b', P.map f' a'.2⟩ := by
    rintro a a' b b' f f' rfl rfl e
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
    rw [e]
  have self : ∀ {a b : P.Elements} (f : a ⟶ b), b = ⟨b.1, P.map f.1 a.2⟩ := fun f =>
    Sigma.ext rfl (heq_of_eq f.2.symm)
  have hobj : ∀ i, c.obj i = c'.obj i := fun i =>
    (self (c.map (homOfLE (Fin.zero_le i)))).trans
      ((key (c.map (homOfLE (Fin.zero_le i))).1 (c'.map (homOfLE (Fin.zero_le i))).1 h₀
        (Functor.congr_obj hπ i) (Functor.congr_hom hπ (homOfLE (Fin.zero_le i)))).trans
      (self (c'.map (homOfLE (Fin.zero_le i)))).symm)
  refine CategoryTheory.Functor.ext hobj fun i i' f => ?_
  apply (CategoryOfElements.π P).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hπ f

section Cell

variable (F : J ⥤ SSet.{u}) {n : ℕ} (σ : ComposableArrows J n)

/-- The chain of elements over a chain of the index category that starts at a given simplex of
the value at its first object. -/
def pushChain (k : SimplexCategoryᵒᵖ) (s : (F.obj (σ.obj 0)).obj k) :
    Fin (n + 1) ⥤ (F.flip.obj k).Elements where
  obj i := ⟨σ.obj i, (F.map (σ.map (homOfLE (Fin.zero_le i)))).app k s⟩
  map {i i'} f := ⟨σ.map f, by
    have h : F.map (σ.map (homOfLE (Fin.zero_le i))) ≫ F.map (σ.map f) =
        F.map (σ.map (homOfLE (Fin.zero_le i'))) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl
    exact congrArg (fun φ : F.obj (σ.obj 0) ⟶ F.obj (σ.obj i') => φ.app k s) h⟩
  map_id i := Subtype.ext (σ.map_id i)
  map_comp f g := Subtype.ext (σ.map_comp f g)

/-- The cell of a chain of the index category: the product of the value at its first object with
the standard simplex. -/
def cell : F.obj (σ.obj 0) ⊗ Δ[n] ⟶ (homotopyColimit J).obj F where
  app k := ↾fun z =>
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv z.2)).toFunctor ⋙ pushChain F σ k z.1
  naturality k k' θ := by
    ext z
    refine elements_chain_ext _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))
    exact NatTrans.naturality_apply (F.map (σ.map (homOfLE (Fin.zero_le
      ((SSet.stdSimplex.objEquiv z.2).toOrderHom (θ.unop.toOrderHom 0)))))) θ z.1

theorem toNerve_cell (k : SimplexCategoryᵒᵖ) (z : (F.obj (σ.obj 0) ⊗ Δ[n] : SSet.{u}).obj k) :
    (toNerve F).app k ((cell F σ).app k z) =
      (nerve J).map (SSet.stdSimplex.objEquiv z.2).op σ :=
  rfl

end Cell

variable {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F')

theorem cell_map {n : ℕ} (σ : ComposableArrows J n) :
    φ.app (σ.obj 0) ▷ Δ[n] ≫ cell F' σ = cell F σ ≫ (homotopyColimit J).map φ := by
  ext k z
  refine elements_chain_ext _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact congrArg (fun ψ : F.obj (σ.obj 0) ⟶ F'.obj _ => ψ.app k z.1) (φ.naturality _).symm

/-- The homotopy colimit of a levelwise monomorphism is a monomorphism. -/
theorem mono_map [∀ j, Mono (φ.app j)] : Mono ((homotopyColimit J).map φ) := by
  have : ∀ k, Mono (((homotopyColimit J).map φ).app k) := fun k => by
    rw [mono_iff_injective]
    intro c c' e
    let c₁ : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements := c
    let c₂ : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements := c'
    have hπ : c₁ ⋙ CategoryOfElements.π _ = c₂ ⋙ CategoryOfElements.π _ :=
      congrArg (fun d : Fin (k.unop.len + 1) ⥤ (F'.flip.obj k).Elements =>
        d ⋙ CategoryOfElements.π _) e
    refine elements_chain_ext c₁ c₂ hπ ?_
    have key : ∀ a b : (F.flip.obj k).Elements,
        (⟨a.1, (φ.app a.1).app k a.2⟩ : (F'.flip.obj k).Elements) = ⟨b.1, (φ.app b.1).app k b.2⟩ →
          a = b := by
      rintro ⟨j, x⟩ ⟨j', x'⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      exact Sigma.ext rfl
        (heq_of_eq ((mono_iff_injective ((φ.app j).app k)).1 inferInstance (eq_of_heq h)))
    exact key _ _ (Functor.congr_obj
      (e : (c₁ ⋙ NatTrans.mapElements (((flipFunctor J SimplexCategoryᵒᵖ (Type u)).map φ).app k) :
        Fin (k.unop.len + 1) ⥤ (F'.flip.obj k).Elements) = c₂ ⋙ _) 0)
  exact NatTrans.mono_of_mono_app _

/-- The first vertex of the domain of an epimorphism of simplices goes to the first vertex. -/
theorem toOrderHom_zero_of_epi {k n : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) [Epi f] : f.toOrderHom 0 = 0 := by
  obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.1 (inferInstance : Epi f) 0
  exact le_antisymm (hi ▸ f.toOrderHom.monotone (Fin.zero_le i)) (Fin.zero_le _)

/-- The elements under a chain of objects that starts at a simplex agree at the beginning. -/
theorem pushChain_obj_of_eq_zero (F : J ⥤ SSet.{u}) {n : ℕ} (σ : ComposableArrows J n)
    {k : SimplexCategoryᵒᵖ} (s : (F.obj (σ.obj 0)).obj k) {i : Fin (n + 1)} (hi : i = 0) :
    (pushChain F σ k s).obj i = ⟨σ.obj 0, s⟩ := by
  subst hi
  have h : (F.map (σ.map (homOfLE (Fin.zero_le 0)))) = 𝟙 _ := by
    rw [Subsingleton.elim (homOfLE (Fin.zero_le 0)) (𝟙 (0 : Fin (n + 1))), σ.map_id,
      CategoryTheory.Functor.map_id]
  exact Sigma.ext rfl (heq_of_eq
    (congrArg (fun ψ : F.obj (σ.obj 0) ⟶ F.obj (σ.obj 0) => ψ.app k s) h))

/-- A simplex over a degeneracy of a chain lies in the cell of the chain. -/
theorem exists_cell_eq {n k : ℕ} (σ : ComposableArrows J n)
    (x : ((homotopyColimit J).obj F) _⦋k⦌) (f : ⦋k⦌ ⟶ ⦋n⦌) [Epi f]
    (e : (toNerve F).app (op ⦋k⦌) x = (nerve J).map (X := op ⦋n⦌) f.op σ) :
    ∃ z, (cell F σ).app _ z = x := by
  let x₁ : Fin (k + 1) ⥤ (F.flip.obj (op ⦋k⦌)).Elements := x
  have hx₀ : (x₁.obj 0).1 = σ.obj (f.toOrderHom 0) := Functor.congr_obj e 0
  have hx₁ : (x₁.obj 0).1 = σ.obj 0 := hx₀.trans (congrArg σ.obj (toOrderHom_zero_of_epi f))
  refine ⟨((F.flip.obj (op ⦋k⦌)).map (eqToHom hx₁) (x₁.obj 0).2,
    (SSet.stdSimplex.objEquiv.{u}).symm f), ?_⟩
  refine elements_chain_ext (P := F.flip.obj (op ⦋k⦌)) _ x₁ ?_ ?_
  · exact (congrArg (fun g : ⦋k⦌ ⟶ ⦋n⦌ => (nerve J).map (X := op ⦋n⦌) g.op σ)
      ((SSet.stdSimplex.objEquiv.{u}).apply_symm_apply f)).trans e.symm
  · have key : ∀ (a : (F.flip.obj (op ⦋k⦌)).Elements) {b : J} (h : a.1 = b),
        (⟨b, (F.flip.obj (op ⦋k⦌)).map (eqToHom h) a.2⟩ : (F.flip.obj (op ⦋k⦌)).Elements) = a := by
      rintro a b rfl
      exact Sigma.ext rfl (heq_of_eq
        (ConcreteCategory.congr_hom ((F.flip.obj (op ⦋k⦌)).map_id a.1) a.2))
    refine (pushChain_obj_of_eq_zero F σ _ ?_).trans (key (x₁.obj 0) hx₁)
    exact (congrArg (fun g : ⦋k⦌ ⟶ ⦋n⦌ => g.toOrderHom 0)
      ((SSet.stdSimplex.objEquiv.{u}).apply_symm_apply f)).trans (toOrderHom_zero_of_epi f)

/-- A cell is injective on its simplices that lie outside the earlier stage. -/
theorem cell_injective {n k : ℕ} (σ : (nerve J).nonDegenerate n)
    (M : ((homotopyColimit J).obj F).Subcomplex)
    (z z' : (F.obj (σ.1.obj 0) ⊗ Δ[n] : SSet.{u}) _⦋k⦌)
    (hz : (cell F σ.1).app _ z ∉ (cellStage (toNerve F) M n).obj _)
    (e : (cell F σ.1).app _ z = (cell F σ.1).app _ z') : z = z' := by
  have hπ : (nerve J).map (SSet.stdSimplex.objEquiv z.2).op σ.1 =
      (nerve J).map (SSet.stdSimplex.objEquiv z'.2).op σ.1 :=
    congrArg ((toNerve F).app (op ⦋k⦌)) e
  have := epi_of_notMem_cellStage _ _ σ.1 _ (toNerve_cell F σ.1 (op ⦋k⦌) z) hz
  have e₂ : z.2 = z'.2 := SSet.stdSimplex.objEquiv.injective
    (SSet.unique_nonDegenerate_map _ _ _ σ rfl _ σ hπ)
  obtain ⟨s, t⟩ := z
  obtain ⟨s', t'⟩ := z'
  obtain rfl : t = t' := e₂
  have h₀ := toOrderHom_zero_of_epi (SSet.stdSimplex.objEquiv t)
  have h₁ := ((pushChain_obj_of_eq_zero F σ.1 s h₀).symm.trans
    (Functor.congr_obj (e : ((cell F σ.1).app _ (s, t) : Fin (k + 1) ⥤ _) = _) 0)).trans
      (pushChain_obj_of_eq_zero F σ.1 s' h₀)
  exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2) rfl

/-- The part of a cell in the earlier stage is the union of the part over the boundary and the
part in the image of the map of diagrams. -/
theorem preimage_cellStage_cell {n : ℕ} (σ : (nerve J).nonDegenerate n) :
    (cellStage (toNerve F') (SSet.Subcomplex.range ((homotopyColimit J).map φ)) n).preimage
        (cell F' σ.1) =
      (SSet.Subcomplex.range (φ.app (σ.1.obj 0))).unionProd ∂Δ[n] := by
  ext k z
  induction k using Opposite.rec with | _ k => ?_
  induction k using SimplexCategory.rec with | _ k => ?_
  refine Iff.trans ?_ (SSet.Subcomplex.mem_unionProd_iff _ _ z).symm
  constructor
  · intro hz
    by_cases hep : Epi (SSet.stdSimplex.objEquiv z.2)
    · refine Or.inr ?_
      obtain ⟨x, hx⟩ | hx := hz
      · let x₁ : Fin (k + 1) ⥤ (F.flip.obj (op ⦋k⦌)).Elements := x
        have key : ∀ e : (F.flip.obj (op ⦋k⦌)).Elements,
            (⟨e.1, (φ.app e.1).app _ e.2⟩ : (F'.flip.obj (op ⦋k⦌)).Elements) =
              ⟨σ.1.obj 0, z.1⟩ →
            z.1 ∈ (SSet.Subcomplex.range (φ.app (σ.1.obj 0))).obj _ := by
          rintro ⟨j, v⟩ he
          obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
          exact ⟨v, eq_of_heq he⟩
        exact key (x₁.obj 0) ((Functor.congr_obj (hx :
          (((homotopyColimit J).map φ).app _ x : Fin (k + 1) ⥤ _) = _) 0).trans
            (pushChain_obj_of_eq_zero F' σ.1 z.1
              (toOrderHom_zero_of_epi (SSet.stdSimplex.objEquiv z.2))))
      · exfalso
        have : IsSplitEpi (SSet.stdSimplex.objEquiv z.2) := isSplitEpi_of_epi _
        have h' : (nerve J).map (section_ (SSet.stdSimplex.objEquiv z.2)).op
            ((nerve J).map (SSet.stdSimplex.objEquiv z.2).op σ.1) ∈
              ((nerve J).skeleton n).obj _ :=
          ((nerve J).skeleton n).map _ hx
        rw [← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
          Functor.map_id_apply] at h'
        exact lt_irrefl n (((nerve J).mem_skeleton_obj_iff_of_nonDegenerate σ n).1 h')
    · exact Or.inl fun hs => hep (SimplexCategory.epi_iff_surjective.2 hs)
  · rintro (hz | ⟨v, hv⟩)
    · by_contra hx
      have := epi_of_notMem_cellStage _ _ σ.1 _ (toNerve_cell F' σ.1 (op ⦋k⦌) z) hx
      exact hz (SimplexCategory.epi_iff_surjective.1 this)
    · refine Or.inl ⟨(cell F σ.1).app _ (v, z.2), ?_⟩
      exact (congrArg (fun ψ : F.obj _ ⊗ Δ[n] ⟶ (homotopyColimit J).obj F' =>
          ψ.app (op ⦋k⦌) (v, z.2)) (cell_map φ σ.1)).symm.trans
        (congrArg (fun w => (cell F' σ.1).app (op ⦋k⦌) (w, z.2)) hv)

end homotopyColimit

open homotopyColimit in
/-- The homotopy colimit takes a map of diagrams that is a monomorphism and a weak homotopy
equivalence at every object to a weak homotopy equivalence. -/
theorem isWeakEquivalence_homotopyColimit_map_of_mono {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F')
    [∀ j, Mono (φ.app j)] (h : ∀ j, IsWeakEquivalence (φ.app j)) :
    IsWeakEquivalence ((homotopyColimit J).map φ) := by
  have := mono_map φ
  refine isWeakEquivalence_of_hasLiftingProperty_pre fun {A K} i _ W _ => ?_
  have hM : HasLiftingProperty (SSet.Subcomplex.range ((homotopyColimit J).map φ)).ι
      ((MonoidalClosed.pre i).app W) := by
    refine hasLiftingProperty_ι_of_cells (toNerve F') _
      (Z := fun {n} σ => F'.obj (σ.1.obj 0) ⊗ Δ[n]) (fun {n} σ => cell F' σ.1) _
      (fun {n} σ {k} z => ⟨_, toNerve_cell F' σ.1 (op ⦋k⦌) z⟩)
      (fun {n} σ {k} x f _ e => exists_cell_eq σ.1 x f e)
      (fun {n} σ {k} z z' hz e => cell_injective σ _ z z' hz e) fun {n} σ => ?_
    have hS : IsWeakEquivalence (SSet.Subcomplex.range (φ.app (σ.1.obj 0))).ι := by
      refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange _)).of_comp_left ?_
      rw [SSet.Subcomplex.toRange_ι]
      exact h _
    rw [preimage_cellStage_cell]
    exact (hS.unionProd_ι _).hasLiftingProperty_pre i W
  have e : Arrow.mk (SSet.Subcomplex.range ((homotopyColimit J).map φ)).ι ≅
      Arrow.mk ((homotopyColimit J).map φ) :=
    Arrow.isoMk (asIso (SSet.Subcomplex.toRange _)).symm (Iso.refl _) (by simp)
  exact HasLiftingProperty.of_arrow_iso_left e ((MonoidalClosed.pre i).app W)

/-- A natural transformation of diagrams of simplicial sets that is a weak homotopy equivalence
at every object induces a weak homotopy equivalence of homotopy colimits. -/
theorem isWeakEquivalence_homotopyColimit_map {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F')
    (h : ∀ j, IsWeakEquivalence (φ.app j)) :
    IsWeakEquivalence ((homotopyColimit J).map φ) :=
  isWeakEquivalence_map_of_objectwise _
    (fun φ _ hφ => isWeakEquivalence_homotopyColimit_map_of_mono φ hφ) φ h

end HigherCat
