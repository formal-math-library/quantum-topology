import Canon.InfinityCat.OppositeEdge
import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveOp

/-!
# Functors of several variables between nerves of orders

A monotone function of two variables is a functor of two variables between the nerves.  It
preserves small colimits in each variable when it preserves least upper bounds in each.  In a
nerve of an order, and in its opposite, a mapping space has at most one point, so an edge is a
universal arrow exactly when enough edges exist.

## Main definitions and results

* `InfinityCat.pairNerve`: the functor of two variables of a monotone function.
* `InfinityCat.isUniversalArrow_iff_of_hom_ext`: universal arrows when mapping spaces have at
  most one point.
* `InfinityCat.preservesColimitsInEachVariable_pairNerve`: preservation of colimits in each variable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section Thin

variable {C D : SSet.{u}}

/-- If maps out of cylinders are determined by their ends then an edge is a universal arrow as
soon as every edge out of its source into a value of the functor comes from an edge out of `d`,
and conversely. -/
theorem isUniversalArrow_iff_of_hom_ext [C.Quasicategory]
    (hC : ∀ {K : SSet.{u}} (f g : K ⊗ Δ[1] ⟶ C), ι₀ ≫ f = ι₀ ≫ g → ι₁ ≫ f = ι₁ ≫ g → f = g)
    (hD : ∀ {K : SSet.{u}} (f g : K ⊗ Δ[1] ⟶ D), ι₀ ≫ f = ι₀ ≫ g → ι₁ ≫ f = ι₁ ≫ g → f = g)
    (G : D ⟶ C) {c : C _⦋0⦌} {d : D _⦋0⦌} (e : Edge c (G.app _ d)) :
    IsUniversalArrow G e ↔ ∀ y : D _⦋0⦌, Nonempty (Edge c (G.app _ y)) → Nonempty (Edge d y) := by
  have huniq : ∀ {X : SSet.{u}} (_ : ∀ {K : SSet.{u}} (f g : K ⊗ Δ[1] ⟶ X),
      ι₀ ≫ f = ι₀ ≫ g → ι₁ ≫ f = ι₁ ≫ g → f = g) (a b : X _⦋0⦌) (M : SSet.{u})
      (φ ψ : M ⟶ SSet.mapSpace X a b), φ = ψ := by
    intro X hX a b M φ ψ
    have h : MapSpace.family φ = MapSpace.family ψ :=
      hX _ _ (by rw [MapSpace.ι₀_family, MapSpace.ι₀_family])
        (by rw [MapSpace.ι₁_family, MapSpace.ι₁_family])
    refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine MonoidalClosed.uncurry_injective ?_
    ext m p
    exact congrArg (fun f => f.app m (p.2, p.1)) h
  constructor
  · intro he y ⟨f⟩
    obtain ⟨φ, -, g, -⟩ := he y
    obtain ⟨v, -⟩ := MapSpace.exists_vertexEdge_eq f
    exact ⟨MapSpace.vertexEdge (g.app _ v)⟩
  · intro h y
    by_cases hv : Nonempty (Edge d y)
    · obtain ⟨g⟩ := hv
      obtain ⟨v, rfl⟩ := MapSpace.exists_vertexEdge_eq g
      obtain ⟨f, ⟨s⟩⟩ : ∃ f, Nonempty (Edge.CompStruct e ((MapSpace.vertexEdge v).map G) f) :=
        exists_compStruct e ((MapSpace.vertexEdge v).map G)
      obtain ⟨w, rfl⟩ := MapSpace.exists_vertexEdge_eq f
      refine ⟨SSet.const w, ⟨snd _ _ ≫ yonedaEquiv.symm s.simplex, ?_, ?_, ?_⟩, SSet.const v,
        ⟨?_⟩, ⟨?_⟩⟩
      · rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
      · refine hC _ _ ?_ ?_ <;> simp [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
        · exact congrArg SSet.const (Edge.yonedaEquiv_symm_app_zero ((MapSpace.vertexEdge v).map G))
        · exact congrArg SSet.const (Edge.yonedaEquiv_symm_app_one ((MapSpace.vertexEdge v).map G))
      · refine hC _ _ ?_ ?_ <;> simp [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
        · exact congrArg SSet.const (Edge.yonedaEquiv_symm_app_zero (MapSpace.vertexEdge w))
        · exact congrArg SSet.const (Edge.yonedaEquiv_symm_app_one (MapSpace.vertexEdge w))
      · rw [huniq hD _ _ _ (SSet.const w ≫ SSet.const v) (𝟙 _)]
        exact SSet.RelativeMorphism.Homotopy.refl _
      · rw [huniq hC _ _ _ (SSet.const v ≫ SSet.const w) (𝟙 _)]
        exact SSet.RelativeMorphism.Homotopy.refl _
    · have hc : ¬ Nonempty (Edge c (G.app _ y)) := fun hf => hv (h y hf)
      have hd' : ∀ {m} (x : (SSet.mapSpace D d y).obj m), False := fun {m} x =>
        hv ⟨MapSpace.vertexEdge ((SSet.mapSpace D d y).map
          (SimplexCategory.const ⦋0⦌ m.unop 0).op x)⟩
      have hc' : ∀ {m} (x : (SSet.mapSpace C c (G.app _ y)).obj m), False := fun {m} x =>
        hc ⟨MapSpace.vertexEdge ((SSet.mapSpace C c (G.app _ y)).map
          (SimplexCategory.const ⦋0⦌ m.unop 0).op x)⟩
      refine ⟨{ app := fun m => ↾fun x => (hd' x).elim
                naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun x => (hd' x).elim },
        ⟨{ app := fun m => ↾fun x => (hd' x.1).elim
           naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun x => (hd' x.1).elim },
          ?_, ?_, ?_⟩,
        { app := fun m => ↾fun x => (hc' x).elim
          naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun x => (hc' x).elim },
        ⟨?_⟩, ⟨?_⟩⟩
      · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => (hd' x.1).elim
      · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => (hd' x.1).elim
      · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => (hd' x.1).elim
      · rw [huniq hD _ _ _ (_ ≫ _) (𝟙 _)]
        exact SSet.RelativeMorphism.Homotopy.refl _
      · rw [huniq hC _ _ _ (_ ≫ _) (𝟙 _)]
        exact SSet.RelativeMorphism.Homotopy.refl _

end Thin

section Orders

variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- The functor of two variables between nerves that a monotone function of two variables
gives. -/
def pairNerve {f : P → Q → R} (hf : Monotone fun z : P × Q => f z.1 z.2) :
    nerve P ⊗ nerve Q ⟶ nerve R where
  app n := ↾fun σ => Monotone.functor
    (f := fun i : Fin (n.unop.len + 1) => f (σ.1.obj i) (σ.2.obj i))
    fun a b h => hf (show (σ.1.obj a, σ.2.obj a) ≤ (σ.1.obj b, σ.2.obj b) from
      ⟨leOfHom (σ.1.map (homOfLE h)), leOfHom (σ.2.map (homOfLE h))⟩)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

variable {f : P → Q → R} (hf : Monotone fun z : P × Q => f z.1 z.2)

/-- The value of the functor of two variables at a pair of vertices. -/
theorem nerveEquiv_pairNerve (x : (nerve P) _⦋0⦌) (y : (nerve Q) _⦋0⦌) :
    nerveEquiv ((pairNerve hf).app (op ⦋0⦌) (x, y)) = f (nerveEquiv x) (nerveEquiv y) :=
  rfl

/-- Maps from a cylinder into the nerve of an order are determined by their ends. -/
theorem nerve_cylinder_ext_of_ends {K : SSet.{u}} (g h : K ⊗ Δ[1] ⟶ nerve P)
    (h₀ : ι₀ ≫ g = ι₀ ≫ h) (h₁ : ι₁ ≫ g = ι₁ ≫ h) : g = h := by
  refine nerve_hom_ext_of_vertices fun ⟨k, t⟩ => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact congrArg (fun g => g.app (op ⦋0⦌) k) h₀
  · exact congrArg (fun g => g.app (op ⦋0⦌) k) h₁

/-- The same for the opposite of the nerve. -/
theorem nerve_op_cylinder_ext {K : SSet.{u}} (g h : K ⊗ Δ[1] ⟶ (nerve P).op)
    (h₀ : ι₀ ≫ g = ι₀ ≫ h) (h₁ : ι₁ ≫ g = ι₁ ≫ h) : g = h :=
  (cancel_mono (nerveOpIso P).hom).1 (nerve_cylinder_ext_of_ends _ _
    (by rw [← Category.assoc, h₀, Category.assoc]) (by rw [← Category.assoc, h₁, Category.assoc]))

/-- Edges of the opposite of the nerve go down. -/
theorem nonempty_edge_nerve_op_iff (x y : (nerve P).op _⦋0⦌) :
    Nonempty (Edge x y) ↔ nerveEquiv (opObjEquiv y) ≤ nerveEquiv (opObjEquiv x) := by
  constructor
  · rintro ⟨e⟩
    exact OrderDual.toDual_le_toDual.1 (leOfHom (nerve.homEquiv (e.map (nerveOpIso P).hom)))
  · intro h
    have f := opEdge (nerve.edgeMk (homOfLE h))
    exact ⟨Edge.mk f.edge (f.src_eq.trans ((congrArg opObjEquiv.symm (nerveEquiv.symm_apply_apply _)).trans
      (Equiv.symm_apply_apply _ _))) (f.tgt_eq.trans ((congrArg opObjEquiv.symm
        (nerveEquiv.symm_apply_apply _)).trans (Equiv.symm_apply_apply _ _)))⟩

/-- A functor of two variables between nerves of orders preserves small colimits in each of them
when it preserves least upper bounds in each. -/
theorem preservesColimitsInEachVariable_pairNerve
    (h₁ : ∀ (q : Q) (s : Set P) (a : P), IsLUB s a → IsLUB ((f · q) '' s) (f a q))
    (h₂ : ∀ (p : P) (s : Set Q) (a : Q), IsLUB s a → IsLUB (f p '' s) (f p a)) :
    PreservesColimitsInEachVariable.{w} (pairNerve hf) := by
  refine ⟨fun q K _ p c hc => ?_, fun p K _ q c hc => ?_⟩ <;>
    rw [mapsToColimit_nerve_iff_isLUB] <;>
    have hl := (isColimitCocone_nerve_iff_isLUB _ c).1 hc
  · convert h₁ (nerveEquiv q) _ _ hl using 1
    · rw [← Set.range_comp]; rfl
    · rfl
  · convert h₂ (nerveEquiv p) _ _ hl using 1
    · rw [← Set.range_comp]; rfl
    · rfl

/-- A functor of orders with a transformation to itself that stays put. -/
theorem isInvertibleTransformation_fst_comp {K : SSet.{u}} (g : K ⟶ nerve P) :
    IsInvertibleTransformation (fst K Δ[1] ≫ g) := fun k =>
  isInvertibleEdge_of_edge_eq (f := Edge.id (g.app _ k)) (component_fst_comp g k).symm
    (isInvertibleEdge_id _)

end Orders

end InfinityCat
