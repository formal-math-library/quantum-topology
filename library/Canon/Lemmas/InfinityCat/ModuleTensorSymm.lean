import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.SplitOperadicColimit
import Canon.Lemmas.InfinityCat.TwoPointedCofinal

/-!
# The tensor product of modules is symmetric

Reversing the order of the points of all pointed finite sets is an automorphism of their category.
It acts on the modules over a commutative algebra, fixes the modules and exchanges the two members
of a pair.  On the injective maps out of `⟨2⟩` it exchanges the marked points, which is an
equivalence.  So the diagrams of a pair and of the reversed pair have the same operadic colimits,
and these are those of the bar constructions.

## Main results

* `InfinityCat.IsModuleTensor.symm`: a module that is `M ⊗_A N` is `N ⊗_A M`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace FinPtd

/-- The permutation of the points of a pointed finite set that reverses their order. -/
def rev (m : FinPtd.{u}) : m ⟶ m := fun i => some i.rev

/-- Reversing twice changes nothing. -/
@[reassoc (attr := simp)]
theorem rev_comp_rev (m : FinPtd.{u}) : rev m ≫ rev m = 𝟙 m :=
  funext fun i => congrArg some (Fin.rev_rev i)

/-- The reversal of one point is the identity. -/
theorem rev_eq_id {m : FinPtd.{u}} (h : m = of 1) : rev m = 𝟙 m := by
  subst h
  exact funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- The automorphism of the category of pointed finite sets that reverses the orders of their
points. -/
def reversal : FinPtd.{u} ⥤ FinPtd.{u} where
  obj m := m
  map f := rev _ ≫ f ≫ rev _

/-- Reversing a map twice changes nothing. -/
theorem reversal_map_reversal_map {m n : FinPtd.{u}} (f : m ⟶ n) :
    reversal.map (reversal.map f) = f := by
  simp [reversal]

/-- The reversal of a map from two points to one. -/
theorem reversal_map_eq {f g : FinPtd.of.{u} 2 ⟶ FinPtd.of 1} (h₀ : f (1 : Fin 2) = g (0 : Fin 2))
    (h₁ : f (0 : Fin 2) = g (1 : Fin 2)) : reversal.map f = g := by
  have h : rev (of 2) ≫ f = g := funext fun i => by
    match i with
    | (0 : Fin 2) => exact h₀
    | (1 : Fin 2) => exact h₁
  change rev (of 2) ≫ f ≫ rev (of 1) = g
  rw [rev_eq_id rfl, Category.comp_id, h]

/-- Reversing twice changes nothing. -/
theorem reversal_comp_reversal : reversal.{u} ⋙ reversal = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (reversal_map_reversal_map f)

/-- The functor on semi-inert maps that reverses the order of the points of the source. -/
def SemiInertArrow.reverseSource : SemiInertArrow.{u} ⥤ SemiInertArrow.{u} where
  obj P := .mk (rev P.obj.left ≫ P.obj.hom) fun i i' h hi => Fin.rev_injective (P.property _ _ h hi)
  map u := ObjectProperty.homMk (Arrow.homMk (reversal.map u.hom.left) u.hom.right
    (by simp [reversal]))
  map_id _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (reversal.map_id _) rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (reversal.map_comp _ _) rfl)

/-- Reversing the order of the points of the source twice changes nothing. -/
theorem SemiInertArrow.reverseSource_comp_reverseSource :
    SemiInertArrow.reverseSource.{u} ⋙ SemiInertArrow.reverseSource = 𝟭 _ := by
  have h : ∀ P : SemiInertArrow.{u},
      SemiInertArrow.reverseSource.obj (SemiInertArrow.reverseSource.obj P) = P := fun P =>
    ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk (rev_comp_rev_assoc _ P.obj.hom))
  exact CategoryTheory.Functor.hext h fun P Q u => SemiInertArrow.heq (h P) (h Q)
    (heq_of_eq (reversal_map_reversal_map u.hom.left)) HEq.rfl

end FinPtd

open FinPtd

/-- The reversal of the orders of the points on chains of pointed finite sets. -/
def NFin.reverse : NFin.{u} ⟶ NFin.{u} :=
  nerveMap reversal

/-- Reversing twice changes nothing. -/
theorem NFin.reverse_comp_reverse : NFin.reverse.{u} ≫ NFin.reverse = 𝟙 _ :=
  congrArg nerveMap reversal_comp_reversal

/-- Semi-inert maps out of one point do not change. -/
theorem nerveMap_reverseSource_of_source {Δ : SimplexCategoryᵒᵖ} {s : semiInertArrows.{u}.obj Δ}
    (h : semiInertArrows.source.app Δ s =
      (SSet.const (NFin.pt 1) : semiInertArrows ⟶ NFin.{u}).app Δ s) :
    (nerveMap SemiInertArrow.reverseSource).app Δ s = s := by
  have hs : ∀ i, ((s : ComposableArrows SemiInertArrow.{u} Δ.unop.len).obj i).obj.left = of 1 :=
    fun i => congrArg (fun F : ComposableArrows FinPtd.{u} Δ.unop.len => F.obj i) h
  have ho : ∀ i, SemiInertArrow.reverseSource.obj
      ((s : ComposableArrows SemiInertArrow.{u} Δ.unop.len).obj i) =
        (s : ComposableArrows SemiInertArrow.{u} Δ.unop.len).obj i := fun i =>
    ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk
      ((congrArg (· ≫ _) (rev_eq_id (hs i))).trans (Category.id_comp _)))
  refine CategoryTheory.Functor.hext ho fun i j f =>
    SemiInertArrow.heq (ho i) (ho j) (heq_of_eq ?_) HEq.rfl
  exact (congrArg₂ (fun a b => a ≫ _ ≫ b) (rev_eq_id (hs i)) (rev_eq_id (hs j))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The semi-inert maps out of the members of a reversed chain, as maps out of those of the
chain. -/
def reversePairs {X : SSet.{u}} (c : X ⟶ NFin.{u}) :
    (matchedPairs (c ≫ NFin.reverse) semiInertArrows.source : SSet.{u}) ⟶
      matchedPairs c semiInertArrows.source :=
  Subcomplex.lift ((matchedPairs (c ≫ NFin.reverse) semiInertArrows.source).ι ≫
    X ◁ nerveMap SemiInertArrow.reverseSource) (by
      rintro Δ _ ⟨p, rfl⟩
      have h : NFin.reverse.app Δ (c.app Δ p.1.1) = semiInertArrows.source.app Δ p.1.2 := p.2
      exact (ConcreteCategory.congr_hom (congr_app NFin.reverse_comp_reverse Δ)
        (c.app Δ p.1.1)).symm.trans (congrArg (NFin.reverse.app Δ) h))

/-- A simplex of modules with the orders of the points reversed. -/
noncomputable def CommutativeModuleSimplex.reverse {n : SimplexCategory}
    (x : CommutativeModuleSimplex q n) : CommutativeModuleSimplex q n where
  chain := x.chain ≫ NFin.reverse
  algebra := x.algebra
  map := reversePairs x.chain ≫ x.map
  map_proj := (Category.assoc _ _ _).trans (congrArg (reversePairs x.chain ≫ ·) x.map_proj)
  map_null Δ p hp := x.map_null Δ ((reversePairs x.chain).app Δ p) fun i _ => hp i _
  map_inert v p hv hp := x.map_inert v ((reversePairs x.chain).app _ p) hv hp

/-- The values of a reversed simplex. -/
theorem CommutativeModuleSimplex.reverse_map_app {n : SimplexCategory}
    (x : CommutativeModuleSimplex q n) {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs x.reverse.chain semiInertArrows.source : SSet.{u}).obj Δ)
    (p' : (matchedPairs x.chain semiInertArrows.source : SSet.{u}).obj Δ)
    (hp : (p.1.1, (nerveMap SemiInertArrow.reverseSource).app Δ p.1.2) = p'.1) :
    x.reverse.map.app Δ p = x.map.app Δ p' :=
  congrArg (x.map.app Δ) (Subtype.ext hp)

variable (q) (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The reversal of the orders of the points on all modules. -/
noncomputable def commutativeModules.reverse : commutativeModules q ⟶ commutativeModules q where
  app _ := TypeCat.ofHom CommutativeModuleSimplex.reverse
  naturality m n α := by
    refine ConcreteCategory.hom_ext _ _ fun x => CommutativeModuleSimplex.ext
      (Category.assoc _ _ _) rfl fun Δ p p' h => ?_
    exact congrArg (CommutativeModuleSimplex.map (q := q) x |>.app Δ) (Subtype.ext
      (congrArg (fun t : (SSet.stdSimplex.obj n.unop ⊗ semiInertArrows : SSet.{u}).obj Δ =>
        ((SSet.stdSimplex.map α.unop).app Δ t.1,
        (nerveMap SemiInertArrow.reverseSource).app Δ t.2)) h))

namespace commutativeModulesOver

/-- The reversal of the orders of the points on the modules over `A`. -/
noncomputable def reverse :
    (commutativeModulesOver q A : SSet.{u}) ⟶ (commutativeModulesOver q A : SSet.{u}) :=
  Subcomplex.lift ((commutativeModulesOver q A).ι ≫ commutativeModules.reverse q)
    (range_le_fibre _ A _ (fibre_ι_comp (commutativeModules.toAlgebras q) A))

/-- It lies over the reversal of pointed finite sets. -/
theorem reverse_comp_proj : reverse q A ≫ proj q A = proj q A ≫ NFin.reverse :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => SSet.yonedaEquiv_comp _ _

/-- Reversing twice changes nothing. -/
theorem reverse_comp_reverse : reverse q A ≫ reverse q A = 𝟙 _ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  refine CommutativeModuleSimplex.ext ?_ rfl fun Δ p p' h => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (CommutativeModuleSimplex.chain (q := q) x.1 ≫ ·)
      NFin.reverse_comp_reverse).trans (Category.comp_id _))
  · refine congrArg (CommutativeModuleSimplex.map (q := q) x.1 |>.app Δ) (Subtype.ext ?_)
    refine Eq.trans ?_ h
    exact Prod.ext rfl (congrArg (fun F : SemiInertArrow.{u} ⥤ SemiInertArrow.{u} =>
      (nerveMap F).app Δ p.1.2) SemiInertArrow.reverseSource_comp_reverseSource)

variable {q A}

/-- Modules do not change. -/
theorem reverse_underlying (Y : (underlying (proj q A) : SSet.{u}) _⦋0⦌) :
    (reverse q A).app _ Y.1 = Y.1 := by
  have hY : CommutativeModuleSimplex.chain (q := q) Y.1.1 = SSet.const (NFin.pt 1) :=
    yonedaEquiv.injective (((vertex_mem_fibre_iff _ _ _).1 Y.2).trans (yonedaEquiv_const _).symm)
  refine Subtype.ext (CommutativeModuleSimplex.ext ?_ rfl fun Δ p p' h => ?_)
  · refine (congrArg (· ≫ NFin.reverse) hY).trans ((SSet.const_comp _ _).trans
      (Eq.trans (congrArg SSet.const ?_) hY.symm))
    exact ComposableArrows.ext₀ rfl
  · refine congrArg (CommutativeModuleSimplex.map (q := q) Y.1.1 |>.app Δ) (Subtype.ext ?_)
    refine (congrArg (fun t : (SSet.stdSimplex.obj ⦋0⦌ ⊗ semiInertArrows : SSet.{u}).obj Δ =>
      (t.1, (nerveMap SemiInertArrow.reverseSource).app Δ t.2)) h).trans (Prod.ext rfl ?_)
    exact nerveMap_reverseSource_of_source
      (p'.2.symm.trans (ConcreteCategory.congr_hom (congr_app hY Δ) p'.1.1))

/-- A reversed object over a pointed finite set lies over the same set. -/
theorem reverse_mem_fibre {X : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌} {n : ℕ}
    (hX : X ∈ (fibre (proj q A) (NFin.pt n)).obj (op ⦋0⦌)) :
    (reverse q A).app _ X ∈ (fibre (proj q A) (NFin.pt n)).obj (op ⦋0⦌) := by
  have h := ConcreteCategory.congr_hom (congr_app (reverse_comp_proj q A) (op ⦋0⦌)) X
  have h' := congrArg (NFin.reverse.app (op ⦋0⦌)) ((vertex_mem_fibre_iff _ _ _).1 hX)
  exact (vertex_mem_fibre_iff _ _ _).2 (h.trans (h'.trans (ComposableArrows.ext₀ rfl)))

/-- CoCartesian edges stay coCartesian. -/
theorem isCoCartesianEdge_reverse {e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (proj q A) e) :
    IsCoCartesianEdge (proj q A) ((reverse q A).app _ e) := by
  have hr := reverse_comp_reverse q A
  have : IsIso (reverse q A) := ⟨_, hr, hr⟩
  have : IsIso NFin.reverse.{u} := ⟨_, NFin.reverse_comp_reverse, NFin.reverse_comp_reverse⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_horiz_isIso ⟨reverse_comp_proj q A⟩) ?_
  have h := ConcreteCategory.congr_hom (congr_app hr (op ⦋1⦌)) e
  exact (congrArg (IsCoCartesianEdge (proj q A)) h).mpr he

variable {X : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
  {M : (underlying (proj q A) : SSet.{u}) _⦋0⦌} (e : Edge X M.1)

/-- A reversed edge to a module. -/
noncomputable def reverseEdge : Edge ((reverse q A).app _ X) M.1 :=
  Edge.mk ((reverse q A).app _ e.edge) (e.map (reverse q A)).src_eq
    ((e.map (reverse q A)).tgt_eq.trans (reverse_underlying M))

/-- It lies over the reversed map. -/
theorem proj_reverseEdge {f g : FinPtd.of.{u} 2 ⟶ FinPtd.of 1}
    (he : (proj q A).app _ e.edge = (nerve.edgeMk f).edge) (h : reversal.map f = g) :
    (proj q A).app _ (reverseEdge e).edge = (nerve.edgeMk g).edge := by
  refine (ConcreteCategory.congr_hom (congr_app (reverse_comp_proj q A) _) e.edge).trans
    ((congrArg (NFin.reverse.app _) he).trans ?_)
  exact (nerveMap_app_mk₁ reversal f).trans (congrArg ComposableArrows.mk₁ h)

end commutativeModulesOver

namespace TwoPointed

/-- The functor that exchanges the two marked points. -/
def swap : TwoPointed.{u} ⥤ TwoPointed.{u} where
  obj P := MorphismProperty.Under.mk active (rev (of 2) ≫ P.hom)
    ⟨fun i => P.prop.1 (Fin.rev i), fun _ _ h => Fin.rev_injective (P.prop.2 h)⟩
  map {P Q} u := MorphismProperty.Under.homMk u.right
    ((Category.assoc _ _ _).trans (congrArg (rev (of 2) ≫ ·) (MorphismProperty.Under.w u)))
    u.prop_hom_right

/-- The exchange of the marked points is adjoint to itself. -/
def swapAdjunction : swap.{u} ⊣ swap :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q =>
        { toFun := fun u => MorphismProperty.Under.homMk u.right
            ((rev_comp_rev_assoc (of 2) _).symm.trans (congrArg (rev (of 2) ≫ ·)
              ((Category.assoc _ _ _).symm.trans (MorphismProperty.Under.w u))))
            u.prop_hom_right
          invFun := fun u => MorphismProperty.Under.homMk u.right
            ((Category.assoc _ _ _).trans ((congrArg (rev (of 2) ≫ ·)
              (MorphismProperty.Under.w u)).trans (rev_comp_rev_assoc (of 2) _)))
            u.prop_hom_right } }

/-- The exchange of the marked points reverses the semi-inert maps. -/
theorem swap_comp_toSemiInert :
    swap.{u} ⋙ toSemiInert = toSemiInert ⋙ SemiInertArrow.reverseSource :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (reversal.map_id _).symm rfl))

/-- The squares to the identity of `⟨1⟩` do not see the order of the marked points. -/
theorem nerveCocone_toPoint_comp_reverseSource :
    nerveCocone toPoint.{u} ≫ nerveMap SemiInertArrow.reverseSource =
      nerveMap swap ▷ Δ[1] ≫ nerveCocone toPoint := by
  refine (nerveHomotopy_whiskerRight _ _).trans (Eq.trans ?_
    (nerveMap_whiskerRight_nerveHomotopy _ _).symm)
  have hpt : SemiInertArrow.reverseSource.obj toPoint.{u}.pt = toPoint.pt :=
    ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk
      ((congrArg (· ≫ _) (rev_eq_id rfl)).trans (Category.id_comp _)))
  refine nerveHomotopy_congr swap_comp_toSemiInert.symm
    (CategoryTheory.Functor.hext (fun _ => hpt) fun _ _ _ => ?_) fun P => ?_
  · exact SemiInertArrow.heq hpt hpt (heq_of_eq (reversal.map_id _)) HEq.rfl
  · exact SemiInertArrow.heq rfl hpt (heq_of_eq (funext fun _ =>
      congrArg some (Subsingleton.elim (α := Fin 1) _ _))) HEq.rfl

end TwoPointed

open commutativeModulesOver

variable {q A} {X : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
  {Y : (underlying (proj q A) : SSet.{u}) _⦋0⦌} (f : Edge X Y.1)
  (hf : (proj q A).app _ f.edge = (NFin.fold 2).edge)

/-- The cocone of a reversed edge is that of the edge with the marked points exchanged. -/
theorem modulePairCocone_reverseEdge
    (hf' : (proj q A).app _ (reverseEdge f).edge = (NFin.fold 2).edge) :
    modulePairCocone q A (reverseEdge f) hf' =
      nerveMap TwoPointed.swap ▷ Δ[1] ≫ modulePairCocone q A f hf := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine CommutativeModuleSimplex.reverse_map_app f.edge.1 _ _ ?_
  have hz := ConcreteCategory.congr_hom
    (congr_app TwoPointed.nerveCocone_toPoint_comp_reverseSource d) z
  exact congrArg (Prod.mk z.2) hz

/-- The bar construction has the operadic colimits of the whole diagram of a pair. -/
theorem isOperadicColimit_cuts_iff [IsSymmetricMonoidal q] :
    IsOperadicColimit (nerveMap TwoPointed.cuts ≫ ι₀ ≫ modulePairCocone q A f hf)
        (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) ↔
      IsOperadicColimit (ι₀ ≫ modulePairCocone q A f hf) (modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) :=
  isOperadicColimit_whiskerRight_iff TwoPointed.isCofinal_nerveMap_cuts _
    (ι₁_modulePairCocone f hf Y.2)

/-- The bar constructions of a pair and of the reversed pair have the same operadic colimits. -/
theorem isOperadicColimit_reverseEdge [IsSymmetricMonoidal q]
    (hf' : (proj q A).app _ (reverseEdge f).edge = (NFin.fold 2).edge)
    (h : IsOperadicColimit (nerveMap TwoPointed.cuts ≫ ι₀ ≫ modulePairCocone q A f hf)
        (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y)) :
    IsOperadicColimit (nerveMap TwoPointed.cuts ≫ ι₀ ≫ modulePairCocone q A (reverseEdge f) hf')
        (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A (reverseEdge f) hf')
        ((moduleForget q A).app _ Y) := by
  refine (isOperadicColimit_cuts_iff (reverseEdge f) hf').2 ?_
  rw [modulePairCocone_reverseEdge f hf hf', ι₀_comp_assoc]
  exact (isOperadicColimit_whiskerRight_iff
    (isCofinal_nerveMap_of_adjunction TwoPointed.swapAdjunction) _
      (ι₁_modulePairCocone f hf Y.2)).2 ((isOperadicColimit_cuts_iff f hf).1 h)

/-- **The tensor product of modules is symmetric.**  A module that is `M ⊗_A N` is `N ⊗_A M`. -/
theorem IsModuleTensor.symm {M N : (underlying (proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) : IsModuleTensor q A N M Y := by
  obtain ⟨hq, X, e₀, e₁, f, hf, h₀, c₀, h₁, c₁, h⟩ := h
  have hf' : (proj q A).app _ (reverseEdge f).edge = (NFin.fold 2).edge :=
    proj_reverseEdge f hf (reversal_map_eq rfl rfl)
  have h₀' : (proj q A).app _ (reverseEdge e₁).edge = (NFin.rho 2 0).edge :=
    proj_reverseEdge e₁ h₁ (reversal_map_eq rfl rfl)
  have h₁' : (proj q A).app _ (reverseEdge e₀).edge = (NFin.rho 2 1).edge :=
    proj_reverseEdge e₀ h₀ (reversal_map_eq rfl rfl)
  have hX := reverse_mem_fibre X.2
  have h' := isOperadicColimit_reverseEdge f hf hf' (by rwa [ι₀_modulePairCocone f hf X.2])
  rw [ι₀_modulePairCocone (reverseEdge f) hf' hX] at h'
  exact ⟨hq, ⟨_, hX⟩, reverseEdge e₁, reverseEdge e₀, reverseEdge f, hf', h₀',
    isCoCartesianEdge_reverse c₁, h₁', isCoCartesianEdge_reverse c₀, h'⟩

end InfinityCat
