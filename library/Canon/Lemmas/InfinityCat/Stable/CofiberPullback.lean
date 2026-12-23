import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.VertexSubcomplex
import Canon.Lemmas.InfinityCat.CoherentBox
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.EdgeFields

/-!
# Cofibre squares are pullback squares when the suspension is an equivalence

A family of squares over a fixed cospan whose last member is a cofibre square is compared with
the family of cofibre squares on its spans.  The right edges of the latter move, through
invertible edges only at the last member, to the fixed right edge, and lift to cofibre squares
over the whole simplex; moving them along gives an extension of the given family.  So cofibre
squares are pullback squares (Lurie, *Higher algebra*, proof of Proposition 1.4.2.11).

## Main results

* `InfinityCat.isPullbackSquare_of_fillers`: pullback squares from fillers over the constant
  cospan.
* `InfinityCat.isPullbackSquare_of_cofiberSquare`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

/-- The cospan of the square: the points on its right or on its lower side. -/
def squareCospan : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | (∀ l, stdSimplex.asOrderHom x.1 l = 1) ∨ ∀ l, stdSimplex.asOrderHom x.2 l = 1}
  map φ _ hx := hx.imp (fun h l => h (φ.unop.toOrderHom l)) fun h l => h (φ.unop.toOrderHom l)

/-- The right arm of the cospan. -/
def cospanRightSide : (squareCospan.{u} : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.1.1 l = 1}
  map φ _ hx := fun l => hx (φ.unop.toOrderHom l)

/-- The right side, inside the cospan. -/
def toCospan : (Δ[1] : SSet.{u}) ⟶ (squareCospan.{u} : SSet.{u}) :=
  Subcomplex.lift squareRightSide (by
    rintro d _ ⟨x, rfl⟩
    exact Or.inl fun _ => rfl)

/-- The right arm of the cospan is the right side of the square. -/
theorem cospanRightSide_ι_comp :
    cospanRightSide.{u}.ι ≫ squareCospan.ι =
      cospanRightSide.ι ≫ squareCospan.ι ≫ snd _ _ ≫ squareRightSide := by
  ext d x
  · exact SSet.stdSimplex.ext _ _ fun l => x.2 l
  · rfl

/-- A point of the prism on the square, reversed: the corner `(i, j)` goes to `(1 - j, 1 - i)`. -/
def prismReverse (n : ℕ) :
    (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n] : SSet.{u}) ⟶ (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n]).op :=
  lift (fst _ _ ≫ lift (snd _ _ ≫ intervalReverse) (fst _ _ ≫ intervalReverse) ≫ opPair _ _)
    (snd _ _ ≫ (stdSimplexOpIso n).inv) ≫ opPair _ _

/-- Reversing twice gives the point back. -/
theorem prismReverse_prismReverse (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n] : SSet.{u}).obj d) :
    opObjEquiv ((prismReverse n).app d (opObjEquiv ((prismReverse n).app d x))) = x := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    exact SSet.stdSimplex.ext _ _ fun l => (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))

/-- Reversal exchanges the span and the cospan. -/
theorem prismReverse_mem_squareSpan (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n] : SSet.{u}).obj d) (hx : x.1 ∈ squareCospan.obj d) :
    (opObjEquiv ((prismReverse n).app d x)).1 ∈ squareSpan.obj d :=
  hx.symm.imp (fun h l => (congrArg Fin.rev (h l.rev)).trans rfl)
    fun h l => (congrArg Fin.rev (h l.rev)).trans rfl

/-- Reversal exchanges the cospan and the span. -/
theorem prismReverse_mem_squareCospan (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n] : SSet.{u}).obj d) (hx : x.1 ∈ squareSpan.obj d) :
    (opObjEquiv ((prismReverse n).app d x)).1 ∈ squareCospan.obj d :=
  hx.symm.imp (fun h l => (congrArg Fin.rev (h l.rev)).trans rfl)
    fun h l => (congrArg Fin.rev (h l.rev)).trans rfl

/-- Reversal keeps the boundary of the simplex. -/
theorem prismReverse_mem_boundary (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n] : SSet.{u}).obj d)
    (hx : x.2 ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d) :
    (opObjEquiv ((prismReverse n).app d x)).2 ∈
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d := by
  refine fun h => hx fun i => ?_
  obtain ⟨j, hj⟩ := h i.rev
  exact ⟨j.rev, Fin.rev_injective hj⟩

/-- The cospan part of the boundary of the prism, reversed. -/
def unionProdReverse (n : ℕ) :
    (squareCospan.{u}.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (squareSpan.{u}.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}).op where
  app d := ↾fun x => opObjEquiv.symm
    (⟨opObjEquiv ((prismReverse n).app d x.1), (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 x.2).imp (prismReverse_mem_boundary n d x.1)
        (prismReverse_mem_squareSpan n d x.1))⟩ :
      (squareSpan.{u}.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}).obj d)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x => congrArg opObjEquiv.symm
    (Subtype.ext (congrArg opObjEquiv (NatTrans.naturality_apply (prismReverse n) φ x.1)))

variable {C : SSet.{u}} [Quasicategory C]

/-- A square is a pullback square when the boundaries of squares over its constant cospan, with
the square at the last vertex, fill. -/
theorem isPullbackSquare_of_fillers (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : ∀ (n : ℕ) (f : (squareCospan.unionProd
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C),
      Subcomplex.unionProd.ι₂ _ _ ≫ f = fst _ _ ≫ squareCospan.ι ≫ z →
        lift (𝟙 _) (const (boundaryVertex n (Fin.last (n + 1)))) ≫
            Subcomplex.unionProd.ι₁ _ _ ≫ f = z →
          ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] ⟶ C, Subfunctor.ι _ ≫ F = f) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare]
  refine isPushoutSquare_of_fillers _ fun n f' hf₂ hf₀ => ?_
  obtain ⟨F, hF⟩ := h n
    (unionProdReverse (n + 1) ≫ opFunctor.map f' ≫ opFunctorCompOpFunctorIso.hom.app C) (by
      ext d ⟨b, y⟩
      have e := congrArg (fun φ : (squareSpan : SSet.{u}) ⊗ Δ[n + 1] ⟶ C.op => φ.app d
        (⟨_, prismReverse_mem_squareSpan (n + 1) d (b.1, y) b.2⟩,
          (opObjEquiv ((prismReverse (n + 1)).app d (b.1, y))).2)) hf₂
      exact (congrArg opObjEquiv e).trans
        (congrArg (z.app d) (congrArg Prod.fst (prismReverse_prismReverse (n + 1) d (b.1, y))))) (by
      ext d b
      let last := (const (boundaryVertex n (Fin.last (n + 1))) :
        (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (∂Δ[n + 1] : SSet.{u})).app d b
      let first := (const (boundaryVertex n 0) :
        (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (∂Δ[n + 1] : SSet.{u})).app d b
      let r := opObjEquiv ((prismReverse (n + 1)).app d (b, last.1))
      have hr : r.2 = first.1 := SSet.stdSimplex.ext _ _ fun l => Fin.rev_last _
      have hm : r ∈ (squareSpan.{u}.unionProd
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
          (prismReverse_mem_boundary (n + 1) d (b, last.1) last.2))
      have e₁ : (⟨r, hm⟩ : (squareSpan.{u}.unionProd
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) =
          (Subcomplex.unionProd.ι₁ squareSpan
            (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).app d (r.1, first) :=
        Subtype.ext (Prod.ext rfl hr)
      have e := congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C.op => φ.app d r.1) hf₀
      exact ((congrArg (fun x => opObjEquiv (f'.app d x)) e₁).trans (congrArg opObjEquiv e)).trans
        (congrArg (z.app d) (congrArg Prod.fst
          (prismReverse_prismReverse (n + 1) d (b, last.1)))))
  refine ⟨prismReverse (n + 1) ≫ opFunctor.map F, ?_⟩
  ext d x
  have hy : opObjEquiv ((prismReverse (n + 1)).app d x.1) ∈ (squareCospan.{u}.unionProd
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).obj d :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 x.2).imp
      (prismReverse_mem_boundary (n + 1) d x.1) (prismReverse_mem_squareCospan (n + 1) d x.1))
  refine (congrArg opObjEquiv.symm
    (congrArg (fun φ => φ.app d ⟨_, hy⟩) hF)).trans ?_
  exact (Equiv.symm_apply_apply _ _).trans
    (congrArg (f'.app d) (Subtype.ext (prismReverse_prismReverse (n + 1) d x.1)))

omit [Quasicategory C] in
/-- Edges over degenerate edges into the members of a family, out of vertices that are initial
over the base, form a family of edges. -/
theorem exists_family_of_edges {Z S K : SSet.{u}} (π : Z ⟶ S) (σ : K ⟶ Z)
    (ε : K _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ Z))
    (hε₁ : ∀ k, (ε k).app _ (stdSimplex.obj₀Equiv.symm 1) = σ.app _ k)
    (hεπ : ∀ k, ε k ≫ π = const (π.app _ (σ.app _ k)))
    (hinit : ∀ k, IsInitialOver π ((ε k).app _ (stdSimplex.obj₀Equiv.symm 0))) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ K ⟶ Z,
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ H = σ ∧
        H ≫ π = snd _ _ ≫ σ ≫ π ∧ ∀ k, lift (𝟙 (Δ[1] : SSet.{u})) (const k) ≫ H = ε k := by
  obtain ⟨m, hm⟩ := exists_hom_vertexSubcomplex fun k : K _⦋0⦌ => homVertexEquiv _ Z (ε k)
  let V := vertexSubcomplex K
  have hmV : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) (k : K _⦋0⦌),
      (MonoidalClosed.uncurry m).app d (t, (V : SSet.{u}).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨k, mem_vertexSubcomplex k⟩) =
          (ε k).app d t := by
    intro d t k
    have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry m
      (⟨k, mem_vertexSubcomplex k⟩ : (V : SSet.{u}) _⦋0⦌)
    rw [hm, Equiv.symm_apply_apply] at h
    exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Z => φ.app d t) h).symm
  let L : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 1]
  have hcompat : L.ι ▷ (V : SSet.{u}) ≫ MonoidalClosed.uncurry m =
      (L : SSet.{u}) ◁ V.ι ≫ snd _ _ ≫ σ := by
    ext d ⟨t, y⟩
    obtain ⟨k, rfl⟩ := exists_eq_map_const y
    refine (hmV t.1 k).trans ?_
    have e : t.1 = (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 1) :=
      SSet.stdSimplex.ext _ _ fun l => (CoherentNerve.Chains.mem_horn_one_iff 1 t.1).1 t.2 l
    rw [e, NatTrans.naturality_apply, hε₁]
    exact (NatTrans.naturality_apply σ _ k).symm
  let G : (L.unionProd V : SSet.{u}) ⟶ Z :=
    (Subcomplex.unionProd.isPushout L V).desc (MonoidalClosed.uncurry m) (snd _ _ ≫ σ) hcompat
  have hGV : Subcomplex.unionProd.ι₁ L V ≫ G = MonoidalClosed.uncurry m :=
    (Subcomplex.unionProd.isPushout L V).inl_desc _ _ _
  have hGσ : Subcomplex.unionProd.ι₂ L V ≫ G = snd _ _ ≫ σ :=
    (Subcomplex.unionProd.isPushout L V).inr_desc _ _ _
  have hVall : ∀ b : ((Δ[1] : SSet.{u}) ⊗ K) _⦋0⦌, b ∈ (L.unionProd V).obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (mem_vertexSubcomplex b.2))
  have hV₀ : ∀ (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj d) (k : K _⦋0⦌),
      π.app d ((ε k).app d t) = π.app d (σ.app d (K.map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op k)) := fun d t k => by
    refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ S => φ.app d t) (hεπ k)).trans ?_
    exact (NatTrans.naturality_apply (σ ≫ π) (SimplexCategory.const d.unop ⦋0⦌ 0).op k).symm
  have hGπ : G ≫ π = (L.unionProd V).ι ≫ snd _ _ ≫ σ ≫ π := by
    refine (Subcomplex.unionProd.isPushout L V).hom_ext ?_ ?_
    · rw [← Category.assoc, hGV]
      ext d ⟨t, y⟩
      obtain ⟨k, rfl⟩ := exists_eq_map_const y
      exact (congrArg (π.app d) (hmV t k)).trans (hV₀ d t k)
    · rw [← Category.assoc, hGσ]
      rfl
  obtain ⟨H, hH, hHπ⟩ := IsInitialOver.exists_extension (π := π) (L.unionProd V) hVall G
    (snd _ _ ≫ σ ≫ π) hGπ fun j b _ hb => by
      have h₁ : SSet.stdSimplex.asOrderHom b.1 0 = 0 := by
        by_contra h
        refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_))
        refine (CoherentNerve.Chains.mem_horn_one_iff 1 b.1).2 fun l => ?_
        exact (by decide : ∀ c c' : Fin 2, c ≠ 0 → c ≤ c' → c' = 1) _ _ h
          ((SSet.stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l))
      let k := K.map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b.2
      have hval : G.app _ ⟨((Δ[1] : SSet.{u}) ⊗ K).map
          (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b, hVall _⟩ =
            (ε k).app _ (stdSimplex.obj₀Equiv.symm 0) := by
        have h := congrArg (fun φ => φ.app (op ⦋0⦌)
          ((stdSimplex.obj₀Equiv.symm 0, ⟨k, mem_vertexSubcomplex k⟩) :
            ((Δ[1] : SSet.{u}) ⊗ (V : SSet.{u})) _⦋0⦌)) hGV
        refine Eq.trans (Eq.trans ?_ h) ?_
        · refine congrArg (G.app _) (Subtype.ext (Prod.ext ?_ rfl))
          exact SSet.stdSimplex.ext _ _ fun _ => h₁
        · refine Eq.trans (congrArg (fun y => (MonoidalClosed.uncurry m).app _ (_, y)) ?_)
            (hmV _ k)
          exact ((congrArg (fun φ => (V : SSet.{u}).map (Quiver.Hom.op φ) _)
            (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
              ((V : SSet.{u}).map_id_apply _ _)).symm
      rw [hval]
      exact hinit k
  refine ⟨H, ?_, hHπ, fun k => ?_⟩
  · have h₁ : ∀ d, (endSimplex d 1 : (Δ[1] : SSet.{u}).obj d) ∈ L.obj d := fun d =>
      (CoherentNerve.Chains.mem_horn_one_iff 1 _).2 fun _ => rfl
    ext d y
    refine (congrArg (fun φ : (L.unionProd V : SSet.{u}) ⟶ Z => φ.app d
      ((Subcomplex.unionProd.ι₂ L V).app d (⟨_, h₁ d⟩, y))) hH).trans ?_
    exact congrArg (fun φ : (L : SSet.{u}) ⊗ K ⟶ Z => φ.app d (⟨_, h₁ d⟩, y)) hGσ
  · ext d t
    exact ((congrArg (fun φ : (L.unionProd V : SSet.{u}) ⟶ Z => φ.app d
      ((Subcomplex.unionProd.ι₁ L V).app d (t, (V : SSet.{u}).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨k, mem_vertexSubcomplex k⟩))) hH).trans
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ (V : SSet.{u}) ⟶ Z => φ.app d (t, _)) hGV)).trans
        (hmV t k)

/-- Squares with zero lower left corners receive edges over their spans from cofibre squares, in
families, and a degenerate one where the square is already a cofibre square. -/
theorem exists_family_from_cofiberSquares (h₀ : ∃ c, IsZeroVertex C c)
    (hcof : ∀ {x'' x : C _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {K : SSet.{u}} (σ : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (hσ : ∀ k, IsZeroVertex C (squareCorner C (σ.app _ k) 0 1)) (k₀ : K _⦋0⦌)
    (hk₀ : IsCoexactTriangle C (σ.app _ k₀)) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ H = σ ∧
        (∀ k, IsCoexactTriangle C
          ((lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H).app _ k)) ∧
        H ≫ (MonoidalClosed.pre squareSpan.ι).app C =
          snd _ _ ≫ σ ≫ (MonoidalClosed.pre squareSpan.ι).app C ∧
        lift (𝟙 (Δ[1] : SSet.{u})) (const k₀) ≫ H = const (σ.app _ k₀) := by
  classical
  let Fun := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
  let π : Fun ⟶ _ := (MonoidalClosed.pre squareSpan.ι).app C
  have hinit : ∀ F : Fun _⦋0⦌, IsCoexactTriangle C F → IsInitialOver π F := fun F hF => by
    obtain ⟨w, rfl⟩ := (homVertexEquiv _ C).surjective F
    have hpo := hF.2
    rw [show homOfVertex (homVertexEquiv _ C w) = w from
      (homVertexEquiv _ C).symm_apply_apply w] at hpo
    exact (isPushoutSquare_iff_isInitialExtension w).1 hpo
  have hedge : ∀ k : K _⦋0⦌, ∃ ε : (Δ[1] : SSet.{u}) ⟶ Fun,
      IsCoexactTriangle C (ε.app _ (stdSimplex.obj₀Equiv.symm 0)) ∧
        ε.app _ (stdSimplex.obj₀Equiv.symm 1) = σ.app _ k ∧
        ε ≫ π = const (π.app _ (σ.app _ k)) ∧ (k = k₀ → ε = const (σ.app _ k₀)) := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      exact ⟨const (σ.app _ k), by rwa [SSet.const_app_vertex], SSet.const_app_vertex _ _,
        const_comp _ _, fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := (homVertexEquiv _ C).surjective (σ.app _ k)
      have hw₀ := hσ k
      rw [← hw, squareCorner, show homOfVertex (homVertexEquiv _ C w) = w from
        (homVertexEquiv _ C).symm_apply_apply w] at hw₀
      obtain ⟨z, hz, hpo⟩ := exists_cofiberSquare_of_span h₀ hcof (squareSpan.ι ≫ w) hw₀
      have ez : homOfVertex (homVertexEquiv _ C z) = z := (homVertexEquiv _ C).symm_apply_apply z
      have hπ : π.app _ (homVertexEquiv _ C z) = π.app _ (σ.app _ k) := by
        rw [← hw, pre_app_homVertexEquiv, pre_app_homVertexEquiv, hz]
      have hzQ : IsCoexactTriangle C (homVertexEquiv _ C z) := by
        refine ⟨?_, by rw [ez]; exact hpo⟩
        rw [squareCorner, ez]
        exact (congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ C =>
          φ.app _ spanLowerVertex) hz).symm ▸ hw₀
      obtain ⟨e, he⟩ := (hinit _ hzQ).exists_edge (z' := σ.app _ k)
        (Edge.mk (Edge.id (π.app _ (σ.app _ k))).edge
          ((Edge.id _).src_eq.trans hπ.symm) (Edge.id _).tgt_eq)
      refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, ?_, fun h => absurd h hk⟩
      · refine cast (congrArg (IsCoexactTriangle C) ?_) hzQ
        refine e.src_eq.symm.trans ?_
        rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply]
      · refine Eq.trans ?_ e.tgt_eq
        rw [← δ_zero_yonedaEquiv, Equiv.apply_symm_apply]
      · refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he]
        refine (Edge.id_edge _).trans ?_
        exact (congrArg (fun φ => ((ihom (squareSpan : SSet.{u})).obj C).map (Quiver.Hom.op φ)
          (π.app _ (σ.app _ k))) (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1))
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
  choose ε hε₀ hε₁ hεπ hεk using hedge
  obtain ⟨H, hH₁, hHπ, hHε⟩ :=
    exists_family_of_edges π σ ε hε₁ hεπ fun k => hinit _ (hε₀ k)
  refine ⟨H, hH₁, fun k => ?_, hHπ, (hHε k₀).trans (hεk k₀ rfl)⟩
  refine cast (congrArg (IsCoexactTriangle C) ?_) (hε₀ k)
  refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Fun =>
    φ.app _ (stdSimplex.obj₀Equiv.symm 0)) (hHε k)).symm.trans ?_
  exact congrArg (H.app _) (Prod.ext rfl
    (SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) k (stdSimplex.obj₀Equiv.symm 0)))

/-- Families of cospans with zero lower left corners extend over a given family of right arms. -/
theorem exists_cospan_extension {X : SSet.{u}} (U : X.Subcomplex)
    (hU : ∀ v : X _⦋0⦌, v ∈ U.obj (op ⦋0⦌))
    (u : (U : SSet.{u}) ⟶ (ihom (squareCospan : SSet.{u})).obj C)
    (hu : ∀ v, IsZeroVertex C ((homOfVertex (u.app _ v)).app _
      ⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩))
    (W : X ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (huW : u ≫ (MonoidalClosed.pre toCospan).app C = U.ι ≫ W) :
    ∃ K : X ⟶ (ihom (squareCospan : SSet.{u})).obj C, U.ι ≫ K = u := by
  let Warm : X ⟶ (ihom (cospanRightSide : SSet.{u})).obj C :=
    W ≫ (MonoidalClosed.pre (cospanRightSide.ι ≫ squareCospan.ι ≫ snd _ _)).app C
  obtain ⟨f₃, hf₁, hf₂⟩ := exists_uncurried_pair (S := cospanRightSide.{u}) U u Warm (by
    rw [← Category.assoc, ← huW, Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    refine congrArg (fun φ => u ≫ (MonoidalClosed.pre φ).app C) ?_
    rw [← cancel_mono squareCospan.ι]
    exact cospanRightSide_ι_comp.trans (by simp only [Category.assoc]; rfl))
  obtain ⟨K₀, hK₀, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (stdSimplex.isTerminalObj₀.from C) (A := cospanRightSide.unionProd U)
    (fun v => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hU _)))
    f₃ (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun j b _ hb a _ ha => by
      obtain ⟨-, hbS⟩ := not_or.1 fun h =>
        hb ((Subcomplex.mem_unionProd_iff cospanRightSide U b).2 h)
      let ε : ⦋0⦌ ⟶ ⦋j + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0
      let y : (U : SSet.{u}) _⦋0⦌ := ⟨X.map ε.op b.2, hU _⟩
      have hv : (squareCospan : SSet.{u}).map ε.op b.1 =
          ⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩ := by
        obtain ⟨i, hi⟩ := not_forall.1 hbS
        have h₁ : stdSimplex.asOrderHom b.1.1.1 0 = 0 :=
          (by decide : ∀ c c' : Fin 2, c ≤ c' → c' ≠ 1 → c = 0) _ _
            ((stdSimplex.asOrderHom b.1.1.1).monotone (Fin.zero_le i)) hi
        have h₂ : stdSimplex.asOrderHom b.1.1.2 0 = 1 :=
          b.1.2.elim (fun h => absurd (h i) hi) fun h => h _
        exact Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => h₁)
          (SSet.stdSimplex.ext _ _ fun _ => h₂))
      have hz : IsZeroVertex C (a.app _ (boundaryVertex j 0)) := by
        refine cast (congrArg (IsZeroVertex C) ?_) (hu y)
        refine ((ha 0).trans ((congrArg (fun φ => φ.app _
          (((squareCospan : SSet.{u}).map ε.op b.1, y) :
            ((squareCospan : SSet.{u}) ⊗ (U : SSet.{u})) _⦋0⦌)) hf₁).trans ?_)).symm
        rw [homOfVertex_app_eq, hv]
        exact congrArg (fun z => (MonoidalClosed.uncurry u).app _
          (((⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩ :
            (squareCospan : SSet.{u}) _⦋0⦌), z)))
          (SSet.const_app_vertex (Z := (squareCospan : SSet.{u})) y
            ⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩).symm
      obtain ⟨τ, hτ⟩ := isStronglyInitial_of_isHomInitial hz.1 j a rfl
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨MonoidalClosed.curry K₀, (lift_of_uncurried_extension hf₁ hf₂ hK₀).1⟩

/-- A simplex of squares moves along a family over the boundary with invertible upper left edges
and a family of cospans. -/
theorem exists_moved_simplex {n : ℕ} (D : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (hD : ∀ v, v ∈ D.obj (op ⦋0⦌))
    (H : (Δ[1] : SSet.{u}) ⊗ (D : SSet.{u}) ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (hH : ∀ k, C.IsInvertibleEdge (SSet.yonedaEquiv
      (lift (𝟙 _) (const k) ≫ H ≫ evalAt C (unitSquareVertex 0 0))))
    (l : Δ[n + 1] ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (hl : D.ι ≫ l = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H)
    (K : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (squareCospan : SSet.{u})).obj C)
    (hKD : D.ι ▷ Δ[1] ≫ K = (β_ _ _).hom ≫ H ≫ (MonoidalClosed.pre squareCospan.ι).app C)
    (hK₀ : ι₀ ≫ K = l ≫ (MonoidalClosed.pre squareCospan.ι).app C) :
    ∃ l' : Δ[n + 1] ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C,
      D.ι ≫ l' = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H ∧
        l' ≫ (MonoidalClosed.pre squareCospan.ι).app C = ι₁ ≫ K := by
  let A := squareCospan.{u}.unionProd D
  let p₁ : Δ[1] ⊗ (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (D : SSet.{u})) ⟶ C :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ MonoidalClosed.uncurry H
  let p₂ : Δ[1] ⊗ ((squareCospan : SSet.{u}) ⊗ Δ[n + 1]) ⟶ C :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ MonoidalClosed.uncurry K
  have hp : squareCospan.ι ▷ (D : SSet.{u}) ≫ MonoidalClosed.curry p₁ =
      (squareCospan : SSet.{u}) ◁ D.ι ≫ MonoidalClosed.curry p₂ := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    have h := congrArg MonoidalClosed.uncurry hKD
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      uncurry_comp_pre] at h
    ext d ⟨t, b, y⟩
    exact (congrArg (fun φ => φ.app d ((b, (y, t)) :
      ((squareCospan : SSet.{u}) ⊗ ((D : SSet.{u}) ⊗ Δ[1])).obj d)) h).symm
  let g : Δ[1] ⊗ (A : SSet.{u}) ⟶ C := MonoidalClosed.uncurry
    ((Subcomplex.unionProd.isPushout squareCospan D).desc (MonoidalClosed.curry p₁)
      (MonoidalClosed.curry p₂) hp)
  have hg₁ : (Δ[1] : SSet.{u}) ◁ Subcomplex.unionProd.ι₁ squareCospan D ≫ g = p₁ := by
    rw [← MonoidalClosed.uncurry_natural_left, IsPushout.inl_desc, MonoidalClosed.uncurry_curry]
  have hg₂ : (Δ[1] : SSet.{u}) ◁ Subcomplex.unionProd.ι₂ squareCospan D ≫ g = p₂ := by
    rw [← MonoidalClosed.uncurry_natural_left, IsPushout.inr_desc, MonoidalClosed.uncurry_curry]
  have hgw : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A : SSet.{u})) ≫ g =
      A.ι ≫ MonoidalClosed.uncurry l := by
    refine (Subcomplex.unionProd.isPushout squareCospan D).hom_ext ?_ ?_
    · refine Eq.trans (congrArg (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) hg₁) ?_
      have h := congrArg MonoidalClosed.uncurry hl
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left] at h
      exact h.symm
    · refine Eq.trans (congrArg (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) hg₂) ?_
      have h := congrArg MonoidalClosed.uncurry hK₀
      rw [MonoidalClosed.uncurry_natural_left, uncurry_comp_pre] at h
      exact h
  obtain ⟨M, hM, -⟩ := exists_extension_zero_of_invertible A
    (fun v => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hD _))) g
    (MonoidalClosed.uncurry l) hgw fun j b _ hb => by
      obtain ⟨-, hbC⟩ := not_or.1 fun h =>
        hb ((Subcomplex.mem_unionProd_iff squareCospan D b).2 h)
      obtain ⟨hb₁, hb₂⟩ := not_or.1 hbC
      have h00 : ∀ x : (Δ[1] : SSet.{u}) _⦋j + 1⦌,
          (¬ ∀ l, SSet.stdSimplex.asOrderHom x l = 1) → SSet.stdSimplex.asOrderHom x 0 = 0 :=
        fun x hx => by
          obtain ⟨i, hi⟩ := not_forall.1 hx
          exact (by decide : ∀ c c' : Fin 2, c ≤ c' → c' ≠ 1 → c = 0) _ _
            ((SSet.stdSimplex.asOrderHom x).monotone (Fin.zero_le i)) hi
      let k : (D : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b.2, hD _⟩
      have h : lift (𝟙 (Δ[1] : SSet.{u}))
          (const ((unitSquareVertex 0 0, k) :
            (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (D : SSet.{u})) _⦋0⦌)) ≫ p₁ =
          lift (𝟙 _) (const k) ≫ H ≫ evalAt C (unitSquareVertex 0 0) := by
        rw [comp_evalAt]
        rfl
      have hinv := hH k
      rw [← h, ← hg₁, ← Category.assoc] at hinv
      refine cast (congrArg (fun v => C.IsInvertibleEdge (SSet.yonedaEquiv (v ≫ g))) ?_) hinv
      rw [lift_whiskerLeft]
      refine congrArg (lift (𝟙 _)) ((const_comp _ _).trans ?_)
      refine congrArg SSet.const (Subtype.ext (Prod.ext (Prod.ext ?_ ?_) rfl))
      · exact SSet.stdSimplex.ext _ _ fun _ => (h00 _ hb₁).symm
      · exact SSet.stdSimplex.ext _ _ fun _ => (h00 _ hb₂).symm
  refine ⟨MonoidalClosed.curry (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ M), ?_, ?_⟩
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left]
    refine Eq.trans (congrArg (fun φ => lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (Δ[1] : SSet.{u}) ◁ Subcomplex.unionProd.ι₁ squareCospan D ≫ φ) hM) ?_
    rw [hg₁]
    rfl
  · refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
    refine Eq.trans (congrArg (fun φ => lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (Δ[1] : SSet.{u}) ◁ Subcomplex.unionProd.ι₂ squareCospan D ≫ φ) hM) ?_
    rw [hg₂]
    rfl

omit [Quasicategory C] in
/-- The lower left corner of the cospan of a square. -/
theorem isZeroVertex_cospanCorner (F : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌)
    (hF : IsZeroVertex C (squareCorner C F 0 1)) :
    IsZeroVertex C ((homOfVertex (((MonoidalClosed.pre squareCospan.ι).app C).app _ F)).app _
      ⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩) := by
  rw [homOfVertex_pre_app_vertex]
  exact hF

omit [Quasicategory C] in
/-- The lower left corner of a constant family of cospans. -/
theorem isZeroVertex_curry_cospanCorner {Y : SSet.{u}} (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hq : IsZeroVertex C (q.app _ (unitSquareVertex 0 1))) (y : Y _⦋0⦌) :
    IsZeroVertex C ((homOfVertex ((MonoidalClosed.curry
      (fst _ Y ≫ squareCospan.ι ≫ q)).app _ y)).app _
        ⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩) := by
  rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
  exact hq

/-- The boundaries of squares over the cospan of a cofibre square, with that square at the last
vertex, fill when taking the right edge of cofibre squares is a trivial fibration. -/
theorem exists_filler_of_cofiberSquare (h₀ : ∃ c, IsZeroVertex C c)
    (hcof : ∀ {x'' x : C _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hR : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj C) {F | IsCoexactTriangle C F}).ι ≫
        (MonoidalClosed.pre squareRightSide).app C))
    (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hq₀ : IsZeroVertex C (q.app _ (unitSquareVertex 0 1)))
    (hq : IsPushoutSquare ((unitSquareTriangle 0 1).map q) ((unitSquareTriangle 1 0).map q))
    (n : ℕ) (f : (squareCospan.unionProd
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C)
    (hf₂ : Subcomplex.unionProd.ι₂ _ _ ≫ f = fst _ _ ≫ squareCospan.ι ≫ q)
    (hlast : lift (𝟙 _) (const (boundaryVertex n (Fin.last (n + 1)))) ≫
      Subcomplex.unionProd.ι₁ _ _ ≫ f = q) :
    ∃ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] ⟶ C, Subfunctor.ι _ ≫ F = f := by
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let Fun := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
  let σ : (D : SSet.{u}) ⟶ Fun := MonoidalClosed.curry (Subcomplex.unionProd.ι₁ _ _ ≫ f)
  let last : (D : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let gC := (MonoidalClosed.pre squareCospan.{u}.ι).app C
  let qc : Δ[n + 1] ⟶ (ihom (squareCospan : SSet.{u})).obj C :=
    MonoidalClosed.curry (fst _ _ ≫ squareCospan.ι ≫ q)
  have hD : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ D.obj (op ⦋0⦌) :=
    fun v => by simp [D, boundary_obj_eq_univ]
  have hσq : σ.app _ last = homVertexEquiv _ C q := by
    refine (homVertexEquiv _ C).symm.injective ?_
    rw [Equiv.symm_apply_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
    exact hlast
  have hcos : σ ≫ gC = D.ι ≫ qc := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry, ← hf₂]
    rfl
  have hσ₀ : ∀ k : (D : SSet.{u}) _⦋0⦌, IsZeroVertex C (squareCorner C (σ.app _ k) 0 1) :=
    fun k => by
      have h := congrArg (fun φ => (homOfVertex (φ.app _ k)).app _
        (⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩ : (squareCospan : SSet.{u}) _⦋0⦌)) hcos
      simp only [comp_app, ConcreteCategory.comp_apply] at h
      rw [homOfVertex_pre_app_vertex] at h
      refine cast (congrArg (IsZeroVertex C) h.symm) ?_
      rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
      exact hq₀
  have hlastQ : IsCoexactTriangle C (σ.app _ last) := by
    have e : homOfVertex (homVertexEquiv _ C q) = q := (homVertexEquiv _ C).symm_apply_apply q
    rw [hσq]
    exact ⟨by rw [squareCorner, e]; exact hq₀, by rw [e]; exact hq⟩
  obtain ⟨H, hH₁, hH₀, hHπ, hHlast⟩ :=
    exists_family_from_cofiberSquares h₀ hcof σ hσ₀ last hlastQ
  let g := (MonoidalClosed.pre squareRightSide).app C
  have hg : gC ≫ (MonoidalClosed.pre toCospan).app C = g := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    rfl
  obtain ⟨W, hW, hW₁⟩ := exists_cylinder_extension D hD ((β_ _ _).hom ≫ H ≫ g)
    (qc ≫ (MonoidalClosed.pre toCospan).app C) (by
      rw [← Category.assoc D.ι, ← hcos, Category.assoc, hg, ← hH₁, Category.assoc]
      exact lift_braiding_hom_assoc _ _ _)
    fun j b _ hbD => by
      let k : (D : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ (Fin.last _)).op b, hD _⟩
      have hk : k = last := by
        obtain ⟨l, hl⟩ := not_not.1 hbD (Fin.last (n + 1))
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _) ?_)
        exact hl.ge.trans ((SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last l))
      refine ⟨(Edge.InvStruct.invStructId (g.app _ (σ.app _ last))).ofEq ?_⟩
      change _ = SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ H ≫ g)
      rw [show lift (const k) (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ _ _).hom ≫ H ≫ g =
        (lift (𝟙 (Δ[1] : SSet.{u})) (const k) ≫ H) ≫ g from
          (lift_braiding_hom_assoc _ _ _).trans (Category.assoc _ _ _).symm, hk, hHlast, const_comp,
        Edge.id_edge]
      exact congrArg (fun φ => ((ihom (Δ[1] : SSet.{u})).obj C).map (Quiver.Hom.op φ) _)
        (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  let Q := fullSubcomplex Fun {F | IsCoexactTriangle C F}
  let H₀ : (D : SSet.{u}) ⟶ (Q : SSet.{u}) :=
    Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H)
      (range_le_fullSubcomplex (P := {F | IsCoexactTriangle C F}) _ hH₀)
  have sq : CommSq H₀ D.ι (Q.ι ≫ g) (ι₀ ≫ W) := ⟨by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, ← ι₀_comp_assoc, hW]
    exact (lift_braiding_hom_assoc _ _ _).symm⟩
  have := hR (n + 1)
  have hl₁ : D.ι ≫ sq.lift = H₀ := sq.fac_left
  have hl₂ : sq.lift ≫ Q.ι ≫ g = ι₀ ≫ W := sq.fac_right
  let l := sq.lift ≫ Q.ι
  have hl : D.ι ≫ l = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H := by
    rw [← Category.assoc, hl₁, Subcomplex.lift_ι]
  obtain ⟨u, hu₀, hu₁, huD⟩ := exists_glueEnds D ((β_ _ _).hom ≫ H ≫ gC) (l ≫ gC) qc
    (by
      rw [← Category.assoc D.ι, hl, Category.assoc]
      exact lift_braiding_hom_assoc _ _ _)
    (by
      rw [← hcos, ← hH₁, Category.assoc]
      exact lift_braiding_hom_assoc _ _ _)
  let U := D.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hend : ∀ (i : Fin 2) d (y : (Δ[n + 1] : SSet.{u}).obj d),
      ((y, endSimplex d i) : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj d) ∈ U.obj d := fun i d y =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hu : u ≫ (MonoidalClosed.pre toCospan).app C = U.ι ≫ W := by
    ext d ⟨⟨y, t⟩, hy⟩
    change ((MonoidalClosed.pre toCospan).app C).app d (u.app d ⟨(y, t), hy⟩) = W.app d (y, t)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with ht | hy'
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · refine (congrArg (((MonoidalClosed.pre toCospan).app C).app d)
          (hu₀ d ⟨(y, endSimplex d 0), hy⟩ rfl)).trans ?_
        refine Eq.trans ?_ (congrArg (fun φ : Δ[n + 1] ⟶ _ => φ.app d y) hl₂)
        exact congrArg (fun φ => φ.app d (l.app d y)) hg
      · refine (congrArg (((MonoidalClosed.pre toCospan).app C).app d)
          (hu₁ d ⟨(y, endSimplex d 1), hy⟩ rfl)).trans ?_
        exact (congrArg (fun φ : Δ[n + 1] ⟶ _ => φ.app d y) hW₁).symm
    · refine (congrArg (((MonoidalClosed.pre toCospan).app C).app d)
        (huD d ⟨(y, t), hy⟩ hy')).trans ?_
      refine Eq.trans ?_ (congrArg (fun φ : (D : SSet.{u}) ⊗ Δ[1] ⟶ _ =>
        φ.app d (⟨y, hy'⟩, t)) hW).symm
      exact congrArg (fun φ => φ.app d (H.app d (t, ⟨y, hy'⟩))) hg
  have huz : ∀ v : (U : SSet.{u}) _⦋0⦌, IsZeroVertex C ((homOfVertex (u.app _ v)).app _
      ⟨unitSquareVertex 0 1, Or.inr fun _ => rfl⟩) := by
    intro v
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1.2
    have hv : v.1.2 = endSimplex (op ⦋0⦌) i :=
      hi.symm.trans (SSet.stdSimplex.ext _ _ fun _ => rfl)
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · rw [hu₀ (op ⦋0⦌) v hv]
      exact isZeroVertex_cospanCorner _ ((vertex_mem_fullSubcomplex_iff
        (P := {F | IsCoexactTriangle C F}) _).1 (sq.lift.app _ v.1.1).2).1
    · rw [hu₁ (op ⦋0⦌) v hv]
      exact isZeroVertex_curry_cospanCorner q hq₀ v.1.1
  obtain ⟨K, hK⟩ := exists_cospan_extension U
    (fun v => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hD _))) u huz W hu
  have hKu : ∀ d (x : (U : SSet.{u}).obj d), K.app d x.1 = u.app d x := fun d x =>
    congrArg (fun φ : (U : SSet.{u}) ⟶ _ => φ.app d x) hK
  obtain ⟨l', hl'D, hl'K⟩ := exists_moved_simplex D hD H (fun k => by
      let v : (squareSpan : SSet.{u}) _⦋0⦌ := ⟨unitSquareVertex 0 0, Or.inl fun _ => rfl⟩
      have he : (MonoidalClosed.pre squareSpan.ι).app C ≫ evalAt C v =
          evalAt C (unitSquareVertex 0 0) := by
        rw [comp_evalAt, MonoidalClosed.uncurry_pre, lift_whiskerRight_assoc, evalAt]
        exact congrArg
          (fun φ => lift φ (𝟙 ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)) ≫ (ihom.ev _).app C)
          (const_comp v squareSpan.ι)
      rw [← he, reassoc_of% hHπ, ← Category.assoc (lift (𝟙 _) (const k)), lift_snd, const_comp]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg (fun φ => C.map (Quiver.Hom.op φ) _)
        (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1))
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))⟩) l hl K (by
      ext d ⟨y, t⟩
      have hy : ((y.1, t) : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj d) ∈ U.obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2)
      exact (hKu d ⟨_, hy⟩).trans (huD d ⟨_, hy⟩ y.2)) (by
      ext d y
      exact (hKu d ⟨_, hend 0 d y⟩).trans (hu₀ d ⟨_, hend 0 d y⟩ rfl))
  refine ⟨MonoidalClosed.uncurry l', ?_⟩
  refine (Subcomplex.unionProd.isPushout squareCospan D).hom_ext ?_ ?_
  · have h := congrArg MonoidalClosed.uncurry (hl'D.trans hH₁)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at h
    exact h
  · have h₁ : ι₁ ≫ K = qc := by
      ext d y
      exact (hKu d ⟨_, hend 1 d y⟩).trans (hu₁ d ⟨_, hend 1 d y⟩ rfl)
    have h := congrArg MonoidalClosed.uncurry (hl'K.trans h₁)
    rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry] at h
    exact h.trans hf₂.symm

/-- **Cofibre squares are pullback squares when the suspension is an equivalence.** -/
theorem isPullbackSquare_of_cofiberSquare (h₀ : ∃ c, IsZeroVertex C c)
    (hcof : ∀ {x'' x : C _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hS : IsEquivalence ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)))
    (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hq₀ : IsZeroVertex C (q.app _ (unitSquareVertex 0 1)))
    (hq : IsPushoutSquare ((unitSquareTriangle 0 1).map q) ((unitSquareTriangle 1 0).map q)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map q) ((unitSquareTriangle 1 0).map q) :=
  isPullbackSquare_of_fillers q (exists_filler_of_cofiberSquare h₀ hcof
    (hasLiftingProperty_rightSide h₀ hcof hS) q hq₀ hq)

end InfinityCat
