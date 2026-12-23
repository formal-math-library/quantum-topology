import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.PointedSpaces
import Canon.Lemmas.InfinityCat.TerminalTransformation
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Pointed objects have a zero object

For a terminal object `t` of a quasicategory `C`, the degenerate edge at `t` is a zero object of
the quasicategory `C_*` of pointed objects (Lurie, *Higher topos theory*, Lemma 7.2.2.8).  It is
terminal since a boundary that ends at it extends, all the new simplices ending at `t`.  It is
initial since it maps to the identity of `C_*`: the source of a pointed object is terminal, so
the constant map at `t` has a transformation to the source, which is composed with the arrow.

## Main results

* `InfinityCat.exists_extension_of_isStronglyFinal`: maps extend along simplices that end at
  strongly final vertices.
* `InfinityCat.isZeroVertex_constPointedObject`: the zero object of pointed objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- A map given on a simplicial subset with all the vertices extends when the last vertex of
every nondegenerate simplex outside the subset goes to a strongly final vertex. -/
theorem exists_extension_of_isStronglyFinal {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ X)
    (hf : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      IsStronglyFinal
        (f.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩)) :
    ∃ F : B ⟶ X, A.ι ≫ F = f := by
  have hT := fun (Y : SSet.{u}) (φ ψ : Y ⟶ Δ[0]) ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext φ ψ
  obtain ⟨F, hF, -⟩ := IsFinalOver.exists_extension
    (π := SSet.stdSimplex.isTerminalObj₀.from X) A hA f
    (SSet.stdSimplex.isTerminalObj₀.from B) (hT _ _ _) fun n b hb hbA m σ τ _ hσ ↦ by
      obtain ⟨l, hl⟩ := hf n b hb hbA m σ hσ
      exact ⟨l, hl, hT _ _ _⟩
  exact ⟨F, hF⟩

variable {C : SSet.{u}}

/-- A vertex of `Fun(Δ¹, C)` is a pointed object when the source of its arrow is terminal. -/
theorem mem_pointedObjectCategory_iff (f : ((ihom Δ[1]).obj C) _⦋0⦌) :
    f ∈ (pointedObjectCategory C).obj (op ⦋0⦌) ↔
      IsHomTerminal C ((homOfVertex f).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
  vertex_mem_fullSubcomplex_iff_pred
    (fun g : ((ihom Δ[1]).obj C) _⦋0⦌ ↦
      IsHomTerminal C ((homOfVertex g).app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) f

/-- The degenerate edge at `t`, as a vertex of `Fun(Δ¹, C)`, lies in the pointed objects when `t`
is terminal. -/
theorem constArrow_mem_pointedObjectCategory {t : C _⦋0⦌} (ht : IsHomTerminal C t) :
    diagramVertex (SSet.const t : Δ[1] ⟶ C) ∈ (pointedObjectCategory C).obj (op ⦋0⦌) := by
  rw [mem_pointedObjectCategory_iff, homOfVertex_diagramVertex_eq, InitialVertex.const_app_zero]
  exact ht

/-- The pointed object `t = t` of a terminal object `t`. -/
noncomputable def constPointedObject {t : C _⦋0⦌} (ht : IsHomTerminal C t) :
    (pointedObjectCategory C : SSet.{u}) _⦋0⦌ :=
  ⟨_, constArrow_mem_pointedObjectCategory ht⟩

/-- The source of a pointed object is terminal. -/
theorem isHomTerminal_evalAt_zero (f : (pointedObjectCategory C : SSet.{u}) _⦋0⦌) :
    IsHomTerminal C ((evalAt C (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f.1) := by
  rw [evalAt_app_eq_homOfVertex_app]
  exact (mem_pointedObjectCategory_iff _).1 f.2

/-- Evaluation at a pair of vertices. -/
theorem ev_app_vertex {K : SSet.{u}} (k : K _⦋0⦌) (F : ((ihom K).obj C) _⦋0⦌) :
    ((ihom.ev K).app C).app (op ⦋0⦌) (k, F) = (homOfVertex F).app _ k := by
  rw [← evalAt_app_eq_homOfVertex_app]
  change _ = ((ihom.ev K).app C).app (op ⦋0⦌)
    ((SSet.const k : (ihom K).obj C ⟶ K).app _ F, F)
  rw [InitialVertex.const_app_zero]

/-- The last vertex of a simplex outside `∂Δ[n + 1]` is the last vertex. -/
theorem last_of_notMem_boundary {n m : ℕ} (c : (Δ[n + 1] : SSet.{u}) _⦋m⦌)
    (hc : c ∉ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    SSet.stdSimplex.asOrderHom c (Fin.last m) = Fin.last (n + 1) := by
  have hs : Function.Surjective (SSet.stdSimplex.asOrderHom c) := by
    by_contra h
    exact hc h
  obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
  exact le_antisymm (Fin.le_last _)
    (hi.symm.le.trans ((SSet.stdSimplex.asOrderHom c).monotone (Fin.le_last i)))

/-- The projection of `A × Y`, as a simplicial subset of `B × Y`, to the product. -/
noncomputable def prodTopProj {B Y : SSet.{u}} (A : B.Subcomplex) :
    (A.prod (⊤ : Y.Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u}) ⊗ Y where
  app _ := ↾fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2)
  naturality _ _ _ := rfl

variable [Quasicategory C] {t : C _⦋0⦌}

/-- The degenerate edge at a terminal object is strongly final among pointed objects. -/
theorem isStronglyFinal_constPointedObject (ht : IsHomTerminal C t) :
    IsStronglyFinal (constPointedObject ht) := by
  intro n σ hσ
  let P := pointedObjectCategory C
  have hbd : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun b ↦ by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  let G : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (snd _ _) (fst _ _ ≫ σ ≫ P.ι) ≫ (ihom.ev Δ[1]).app C
  have hG : ∀ z k, G.app (op ⦋0⦌) (z, k) = (homOfVertex (σ.app _ z).1).app _ k :=
    fun z k ↦ ev_app_vertex k _
  let A : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).prod ⊤
  obtain ⟨F, hF⟩ := exists_extension_of_isStronglyFinal A (fun b ↦ ⟨hbd b.1, trivial⟩)
      (prodTopProj _ ≫ G) fun m b _ hbA ↦ by
    have hb : b.1 ∉ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) :=
      fun h ↦ hbA ⟨h, trivial⟩
    refine (isStronglyFinal_iff_isHomTerminal _).2 ?_
    let v := (Δ[n + 1] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1
    let k := (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2
    have hv : (⟨v, hbd v⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ last_of_notMem_boundary b.1 hb)
    refine Eq.mpr (congrArg (IsHomTerminal C) ((hG ⟨v, hbd v⟩ k).trans
      (congrArg (fun z ↦ (homOfVertex (σ.app _ z).1).app _ k) hv))) ?_
    rw [hσ]
    change IsHomTerminal C ((homOfVertex (diagramVertex (SSet.const t : Δ[1] ⟶ C))).app _ k)
    rw [homOfVertex_diagramVertex_eq, InitialVertex.const_app_zero]
    exact ht
  let τ : (Δ[n + 1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C :=
    curry (lift (snd _ _) (fst _ _) ≫ F)
  have hτ : ∂Δ[n + 1].ι ≫ τ = σ ≫ P.ι := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_eq]
    ext k x
    exact congrArg (fun φ ↦ φ.app k
      (⟨(x.2.1, x.1), x.2.2, trivial⟩ : (A : SSet.{u}).obj k)) hF
  have hτP : Subcomplex.range τ ≤ P := by
    rintro k _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    generalize (Δ[n + 1] : SSet.{u}).map v.op x = y
    have e := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (⟨y, hbd y⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)) hτ
    change τ.app _ y = _ at e
    rw [e]
    exact (mem_pointedObjectCategory_iff _).1 (σ.app _ _).2
  exact ⟨Subcomplex.lift τ hτP, by rw [← cancel_mono P.ι]; exact hτ⟩

/-- The map of `Δ¹ × Δ¹` to `Δ²` that sends `(s, a)` to `0` for `s = 0` and to `a + 1` for
`s = 1`. -/
def cornerToTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app m := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun i := if (SSet.stdSimplex.objEquiv x.1).toOrderHom i = 0 then 0
        else ((SSet.stdSimplex.objEquiv x.2).toOrderHom i).succ
      monotone' i j hij := by
        have h₁ := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hij
        have h₂ := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (hj ▸ h₁) (Fin.zero_le _)) hi
        · exact Fin.succ_le_succ_iff.2 h₂ })
  naturality _ _ _ := rfl

/-- Two maps give a map on the two ends of the cylinder. -/
theorem exists_hom_boundaryInterval {Q Y : SSet.{u}} (e₀ e₁ : Q ⟶ Y) :
    ∃ f : Q ⊗ (∂Δ[1] : SSet.{u}) ⟶ Y, ∀ k x, f.app k x =
      if SSet.stdSimplex.asOrderHom x.2.1 0 = 0 then e₀.app k x.1 else e₁.app k x.1 := by
  classical
  have hconst : ∀ {k : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj k),
      ∀ i j, SSet.stdSimplex.asOrderHom s.1 i = SSet.stdSimplex.asOrderHom s.1 j := by
    intro k s i j
    by_contra h
    apply s.2
    intro y
    rcases (show y = SSet.stdSimplex.asOrderHom s.1 i ∨ y = SSet.stdSimplex.asOrderHom s.1 j
      by omega) with hy | hy
    · exact ⟨i, hy.symm⟩
    · exact ⟨j, hy.symm⟩
  refine ⟨{
    app := fun k ↦ ↾fun x ↦ if SSet.stdSimplex.asOrderHom x.2.1 0 = 0
      then e₀.app k x.1 else e₁.app k x.1
    naturality := fun k l φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ }, fun k x ↦ rfl⟩
  have h : SSet.stdSimplex.asOrderHom ((Q ⊗ (∂Δ[1] : SSet.{u})).map φ x).2.1 0 =
      SSet.stdSimplex.asOrderHom x.2.1 0 := hconst x.2 (φ.unop.toOrderHom 0) 0
  simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, h, apply_ite (Y.map φ)]
  congr 1
  · exact NatTrans.naturality_apply e₀ φ x.1
  · exact NatTrans.naturality_apply e₁ φ x.1

/-- The constant map at a terminal object has a transformation to any map all whose values on
vertices are terminal. -/
theorem exists_transformation_const_of_isHomTerminal {Q : SSet.{u}} (ht : IsHomTerminal C t)
    (e : Q ⟶ C) (he : ∀ q, IsHomTerminal C (e.app (op ⦋0⦌) q)) :
    ∃ H : Q ⊗ Δ[1] ⟶ C, ι₀ ≫ H = SSet.const t ∧ ι₁ ≫ H = e := by
  let A : (Q ⊗ Δ[1]).Subcomplex :=
    (⊤ : Q.Subcomplex).prod (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hA : ∀ b : (Q ⊗ Δ[1]) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b ↦ ⟨trivial, by
    rw [boundary_obj_eq_univ 0 1 Nat.one_pos]
    exact Set.mem_univ _⟩
  obtain ⟨g, hg⟩ := exists_hom_boundaryInterval (SSet.const t : Q ⟶ C) e
  obtain ⟨f, hf⟩ : ∃ f : (A : SSet.{u}) ⟶ C, ∀ k x, f.app k x =
      if SSet.stdSimplex.asOrderHom x.1.2 0 = 0
        then (SSet.const t : Q ⟶ C).app k x.1.1 else e.app k x.1.1 :=
    ⟨lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _)
      (by rintro k _ ⟨x, rfl⟩; exact x.2.2)) ≫ g, fun k x ↦ hg k (x.1.1, ⟨x.1.2, x.2.2⟩)⟩
  obtain ⟨H, hH⟩ := exists_extension_of_isStronglyFinal A hA f fun m b _ _ ↦ by
    refine (isStronglyFinal_iff_isHomTerminal _).2 ?_
    refine Eq.mpr (congrArg (IsHomTerminal C) (hf _ _)) ?_
    split_ifs
    · rw [InitialVertex.const_app_zero]
      exact ht
    · exact he _
  refine ⟨H, ?_, ?_⟩
  · ext k q
    let s₀ := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Q ⟶ Δ[1]).app k q
    have hs : s₀ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k := fun h ↦ by
      obtain ⟨i, hi⟩ := h 1
      exact absurd hi Fin.zero_ne_one
    have h₁ : H.app k (q, s₀) = f.app k ⟨(q, s₀), trivial, hs⟩ :=
      congrArg (fun φ : (A : SSet.{u}) ⟶ C ↦ φ.app k ⟨(q, s₀), trivial, hs⟩) hH
    exact (h₁.trans (hf _ _)).trans (if_pos rfl)
  · ext k q
    let s₁ := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Q ⟶ Δ[1]).app k q
    have hs : s₁ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k := fun h ↦ by
      obtain ⟨i, hi⟩ := h 0
      exact absurd hi Fin.zero_ne_one.symm
    have h₁ : H.app k (q, s₁) = f.app k ⟨(q, s₁), trivial, hs⟩ :=
      congrArg (fun φ : (A : SSet.{u}) ⟶ C ↦ φ.app k ⟨(q, s₁), trivial, hs⟩) hH
    exact (h₁.trans (hf _ _)).trans (if_neg Fin.zero_ne_one.symm)

/-- Two transformations whose ends meet are two faces of a family of triangles. -/
theorem exists_triangle_of_transformations {Q : SSet.{u}} (H K : Q ⊗ Δ[1] ⟶ C)
    (h : ι₁ ≫ H = ι₀ ≫ K) :
    ∃ σ : Q ⊗ Δ[2] ⟶ C, Q ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = H ∧
      Q ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = K := by
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (S := (ihom Q).obj C)
    (n := 2) (i := 1) (by decide) (by decide)
    (horn₂₁.isPushout.desc (curry H) (curry K) (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      have e₀ : Q ◁ SSet.stdSimplex.δ (0 : Fin 2) = fst _ _ ≫ ι₁ := by
        ext k x
        · rfl
        · refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
          change (0 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom x.2 i) = 1
          rw [Fin.fin_one_eq_zero (SSet.stdSimplex.asOrderHom x.2 i)]
          rfl
      have e₁ : Q ◁ SSet.stdSimplex.δ (1 : Fin 2) = fst _ _ ≫ ι₀ := by
        ext k x
        · rfl
        · refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
          change (1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom x.2 i) = 0
          rw [Fin.fin_one_eq_zero (SSet.stdSimplex.asOrderHom x.2 i)]
          rfl
      rw [e₀, e₁, Category.assoc, Category.assoc, h]))
  refine ⟨uncurry σ, ?_, ?_⟩
  · rw [← uncurry_natural_left]
    refine (congrArg uncurry ?_).trans (uncurry_curry H)
    have h := congrArg (horn₂₁.ι₀₁ ≫ ·) hσ
    simp only [IsPushout.inl_desc, horn.ι_ι_assoc] at h
    exact h.symm
  · rw [← uncurry_natural_left]
    refine (congrArg uncurry ?_).trans (uncurry_curry K)
    have h := congrArg (horn₂₁.ι₁₂ ≫ ·) hσ
    simp only [IsPushout.inr_desc, horn.ι_ι_assoc] at h
    exact h.symm

/-- The constant map at the degenerate edge at a terminal object `t` has a transformation to the
identity of pointed objects. -/
theorem exists_transformation_constPointedObject (ht : IsHomTerminal C t) :
    ∃ H : (pointedObjectCategory C : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjectCategory C : SSet.{u}),
      ι₀ ≫ H = SSet.const (constPointedObject ht) ∧
        ι₁ ≫ H = 𝟙 (pointedObjectCategory C : SSet.{u}) := by
  let P := pointedObjectCategory C
  let e0 : (P : SSet.{u}) ⟶ C := P.ι ≫ evalAt C (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨H₀, h₀, h₁⟩ :=
    exists_transformation_const_of_isHomTerminal ht e0 fun q ↦ isHomTerminal_evalAt_zero q
  let ev : (P : SSet.{u}) ⊗ Δ[1] ⟶ C := lift (snd _ _) (fst _ _ ≫ P.ι) ≫ (ihom.ev Δ[1]).app C
  have hev : ι₀ ≫ ev = e0 := by
    ext k x
    exact congrArg (fun z ↦ ((ihom.ev Δ[1]).app C).app k (z, x.1))
      (SSet.stdSimplex.ext _ _ fun i ↦ rfl)
  obtain ⟨σ, h01, h12⟩ := exists_triangle_of_transformations H₀ ev (h₁.trans hev.symm)
  let L : (P : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Δ[1]).obj C :=
    curry (lift (snd _ _ ≫ fst _ _)
      (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ cornerToTriangle) ≫ σ)
  have hL₀ : ι₀ ≫ L = SSet.const (diagramVertex (SSet.const t : Δ[1] ⟶ C)) := by
    apply uncurry_injective
    have hcst : uncurry (SSet.const (diagramVertex (SSet.const t : Δ[1] ⟶ C)) :
        (P : SSet.{u}) ⟶ (ihom Δ[1]).obj C) = SSet.const t := by
      have : (SSet.const (diagramVertex (SSet.const t : Δ[1] ⟶ C)) :
          (P : SSet.{u}) ⟶ (ihom Δ[1]).obj C) = SSet.stdSimplex.isTerminalObj₀.from _ ≫
            curry (fst _ _ ≫ (SSet.const t : Δ[1] ⟶ C)) := by
        rw [← yonedaEquiv.symm_apply_apply (curry _), yonedaEquiv_symm_zero, comp_const]
        rfl
      rw [this, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc, comp_const]
    rw [uncurry_natural_left, uncurry_curry, hcst]
    ext k x
    obtain ⟨a, p⟩ := x
    let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    have e := congrArg (fun φ ↦ φ.app k (p, (SSet.const v₀ : (P : SSet.{u}) ⟶ Δ[1]).app k p)) h01
    have e' := congrArg (fun φ ↦ φ.app k p) h₀
    refine Eq.trans ?_ (e.trans e')
    exact congrArg (fun z ↦ σ.app k (p, z)) (SSet.stdSimplex.ext _ _ fun i ↦ rfl)
  have hL₁ : ι₁ ≫ L = P.ι := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_eq]
    ext k x
    obtain ⟨a, p⟩ := x
    refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app k (p, a)) h12)
    exact congrArg (fun z ↦ σ.app k (p, z)) (SSet.stdSimplex.ext _ _ fun i ↦ rfl)
  have hLP : Subcomplex.range L ≤ P := by
    rintro k _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    generalize ((P : SSet.{u}) ⊗ Δ[1]).map v.op x = y
    obtain ⟨p, s⟩ := y
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
    apply (mem_pointedObjectCategory_iff _).1
    fin_cases i
    · have e := congrArg (fun φ ↦ φ.app (op ⦋0⦌) p) hL₀
      change L.app _ (p, SSet.stdSimplex.obj₀Equiv.symm 0) = _ at e
      erw [e, InitialVertex.const_app_zero]
      exact constArrow_mem_pointedObjectCategory ht
    · have e := congrArg (fun φ ↦ φ.app (op ⦋0⦌) p) hL₁
      change L.app _ (p, SSet.stdSimplex.obj₀Equiv.symm 1) = _ at e
      erw [e]
      exact p.2
  refine ⟨Subcomplex.lift L hLP, ?_, ?_⟩
  · rw [← cancel_mono P.ι, Category.assoc, Subcomplex.lift_ι, hL₀, const_comp]
    rfl
  · rw [← cancel_mono P.ι, Category.assoc, Subcomplex.lift_ι, hL₁, Category.id_comp]

/-- A vertex that is strongly final in the opposite is strongly initial. -/
theorem isStronglyInitial_of_isStronglyFinal_op {x : X _⦋0⦌}
    (h : IsStronglyFinal (X := X.op) (opObjEquiv.symm x)) : IsStronglyInitial x := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := h n (boundaryReverse σ) (by
    rw [boundaryReverse_app_vertex, Fin.rev_last, hσ])
  refine ⟨simplexReverse τ ≫ opFunctorCompOpFunctorIso.hom.app X, ?_⟩
  rw [← Category.assoc, boundary_ι_comp_simplexReverse, hτ, boundaryReverse_boundaryReverse]

/-- A transformation gives one of the opposite, in the other direction. -/
theorem exists_transformation_op (H : X ⊗ Δ[1] ⟶ X) :
    ∃ H' : X.op ⊗ Δ[1] ⟶ X.op,
      (∀ m x, (ι₀ ≫ H').app m x = opObjEquiv.symm ((ι₁ ≫ H).app _ (opObjEquiv x))) ∧
        ∀ m x, (ι₁ ≫ H').app m x = opObjEquiv.symm ((ι₀ ≫ H).app _ (opObjEquiv x)) := by
  refine ⟨(X.op ◁ (stdSimplexOpIso 1).inv) ≫ SSet.opFunctor.map H, fun m x ↦ ?_, fun m x ↦ ?_⟩
  · exact congrArg (fun z ↦ opObjEquiv.symm (H.app _ (opObjEquiv x, z)))
      (SSet.stdSimplex.ext _ _ fun i ↦ rfl)
  · exact congrArg (fun z ↦ opObjEquiv.symm (H.app _ (opObjEquiv x, z)))
      (SSet.stdSimplex.ext _ _ fun i ↦ rfl)

/-- The degenerate edge at a terminal object of a quasicategory is a zero object of its pointed
objects. -/
theorem isZeroVertex_constPointedObject (ht : IsHomTerminal C t) :
    IsZeroVertex (pointedObjectCategory C : SSet.{u}) (constPointedObject ht) := by
  have : Quasicategory (pointedObjectCategory C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have : Quasicategory (pointedObjectCategory C : SSet.{u}).op :=
    SSet.JoyalHorn.quasicategory_op
  have hT := (isStronglyFinal_iff_isHomTerminal _).1 (isStronglyFinal_constPointedObject ht)
  obtain ⟨H, h₀, h₁⟩ := exists_transformation_constPointedObject ht
  obtain ⟨H', hH₀, hH₁⟩ := exists_transformation_op H
  refine ⟨IsStronglyInitial.isHomInitial (isStronglyInitial_of_isStronglyFinal_op
    ((isStronglyFinal_iff_isHomTerminal _).2 ?_)), hT⟩
  refine isHomTerminal_of_isHomInitial_of_transformation
    ((isHomTerminal_iff_isHomInitial_op _ _).1 hT) H' ?_ ?_
  · ext m x
    refine (hH₀ m x).trans ?_
    rw [h₁]
    rfl
  · ext m x
    refine (hH₁ m x).trans ?_
    rw [h₀]
    rfl

end InfinityCat
