import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Lifting arrows with a prescribed end along fibrations

For a map `q : X ⟶ Y`, maps into the arrows of `X` with prescribed image in the arrows of `Y`
and prescribed end extend along inner anodyne inclusions if `q` is an inner fibration, and from
the start of an edge along edges out of its ends, the one out of its start invertible.

## Main results

* `InfinityCat.exists_lift_arrows_inner`
* `InfinityCat.exists_lift_arrow_square`
* `InfinityCat.isCoCartesianEdge_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X Y : SSet.{u}} {q : X ⟶ Y}

/-- A family of arrows of `X` on an inner anodyne subcomplex extends over a family of arrows of
`Y` and a family of ends. -/
theorem exists_lift_arrows_inner [InnerFibration q] {K : SSet.{u}} (A : K.Subcomplex)
    (hA : innerAnodyneExtensions A.ι) (g : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ X) (t : K ⟶ X)
    (h : Δ[1] ⊗ K ⟶ Y)
    (hgt : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ g = A.ι ≫ t)
    (hgh : g ≫ q = Δ[1] ◁ A.ι ≫ h)
    (hth : t ≫ q = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ h) :
    ∃ l : Δ[1] ⊗ K ⟶ X, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ l = t ∧ l ≫ q = h := by
  obtain ⟨u, hu₁, hu₂, huq⟩ := exists_desc_unionProd A 1 horn_one_one_ι g t h hgt hgh hth
  have := innerAnodyneExtensions_unionProd_ι (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex) A hA q
    (mem_innerFibrations q)
  have sq : CommSq u ((Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd A).ι q h := ⟨huq⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc, sq.fac_left, hu₁]
  · have e := lift (SSet.const hornOneVertex) (𝟙 K) ≫= hu₂
    rw [lift_snd_assoc, Category.id_comp, ← sq.fac_left] at e
    refine Eq.trans ?_ e
    ext d z
    rfl

/-- An arrow of `X` moves along edges out of its ends: over a square of `Y`, an edge out of
its end and an invertible edge out of its start are the sides of a square out of the arrow. -/
theorem exists_lift_arrow_square [InnerFibration q] [Quasicategory Y]
    (α : (Δ[1] : SSet.{u}) ⟶ X) (h : Δ[1] ⊗ Δ[1] ⟶ Y) (ε' ε : (Δ[1] : SSet.{u}) ⟶ X)
    (hα : α ≫ q = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h)
    (hε'₀ : ε'.app _ (stdSimplex.obj₀Equiv.symm 0) = α.app _ (stdSimplex.obj₀Equiv.symm 0))
    (hε₀ : ε.app _ (stdSimplex.obj₀Equiv.symm 0) = α.app _ (stdSimplex.obj₀Equiv.symm 1))
    (hε' : ε' ≫ q = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ h)
    (hεh : ε ≫ q = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ h)
    (hinv : X.IsInvertibleEdge (SSet.yonedaEquiv ε')) :
    ∃ l : Δ[1] ⊗ Δ[1] ⟶ X, l ≫ q = h ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l = α ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ l = ε' ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ l = ε := by
  obtain ⟨J⟩ := hinv
  have hi : InnerFibration q := ‹_›
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  -- the two sides over the ends of the arrow
  let W : SSet.{u} := Δ[1] ⊗ Δ[1]
  let P : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 1}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let Q : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 0}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  obtain ⟨G, hGP, hGQ⟩ := exists_glue P Q (P ⊔ Q) le_rfl (P.ι ≫ fst _ _ ≫ ε')
    (Q.ι ≫ fst _ _ ≫ ε) (fun d z hP hQ => absurd (hQ 0) (by
      have := hP 0
      generalize stdSimplex.asOrderHom z.2 0 = w at this ⊢
      fin_cases w <;> simp_all))
  let R : SSet.{u} := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hbd : ∀ d (z : ((Δ[1] : SSet.{u}) ⊗ R).obj d),
      ((z.1, z.2.1) : W.obj d) ∈ (P ⊔ Q).obj d := fun d z => by
    have hz : ¬ Function.Surjective (stdSimplex.asOrderHom z.2.1) := z.2.2
    obtain ⟨c, hc⟩ := not_forall.1 hz
    fin_cases c
    · exact Or.inr fun l h => hc ⟨l, h⟩
    · exact Or.inl fun l h => hc ⟨l, h⟩
  let g : Δ[1] ⊗ R ⟶ X :=
    Subcomplex.lift (Δ[1] ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι)
      (by rintro d _ ⟨z, rfl⟩; exact hbd d z) ≫ G
  have hcase : ∀ d (z : ((Δ[1] : SSet.{u}) ⊗ R).obj d),
      (z.2.1 = (SSet.const (v 0) : (Δ[1] : SSet.{u}) ⟶ _).app d z.1 ∧
          g.app d z = ε'.app d z.1) ∨
        (z.2.1 = (SSet.const (v 1) : (Δ[1] : SSet.{u}) ⟶ _).app d z.1 ∧
          g.app d z = ε.app d z.1) := fun d z => by
    rcases hbd d z with hP | hQ
    · refine Or.inl ⟨stdSimplex.ext _ _ fun l => ?_, hGP d _ _ hP⟩
      have := hP l
      change stdSimplex.asOrderHom z.2.1 l = (0 : Fin 2)
      revert this
      change stdSimplex.asOrderHom z.2.1 l ≠ 1 → _
      generalize stdSimplex.asOrderHom z.2.1 l = w
      fin_cases w <;> simp
    · refine Or.inr ⟨stdSimplex.ext _ _ fun l => ?_, hGQ d _ _ hQ⟩
      have := hQ l
      change stdSimplex.asOrderHom z.2.1 l = (1 : Fin 2)
      revert this
      change stdSimplex.asOrderHom z.2.1 l ≠ 0 → _
      generalize stdSimplex.asOrderHom z.2.1 l = w
      fin_cases w <;> simp
  have hgq : g ≫ q = Δ[1] ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ h := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    change q.app d (g.app d z) = h.app d (z.1, z.2.1)
    rcases hcase d z with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₂, h₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hε' d) z.1
    · rw [h₂, h₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hεh d) z.1
  have hg₀ : lift (SSet.const (v 0)) (𝟙 R) ≫ g = (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ α := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    change g.app d ((SSet.const (v 0) : R ⟶ _).app d z, z) = α.app d z.1
    rcases hcase d ((SSet.const (v 0) : R ⟶ _).app d z, z) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₂, show z.1 = (SSet.const (v 0) : R ⟶ _).app d z from h₁]
      have e₀ : SSet.const (v 0) ≫ ε' = (SSet.const (v 0) ≫ α : R ⟶ X) := by
        rw [SSet.const_comp, SSet.const_comp, hε'₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e₀ d) z
    · rw [h₂, show z.1 = (SSet.const (v 1) : R ⟶ _).app d z from h₁]
      have e₁ : SSet.const (v 0) ≫ ε = (SSet.const (v 1) ≫ α : R ⟶ X) := by
        rw [SSet.const_comp, SSet.const_comp, hε₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ d) z
  have hside : ∀ (k : (∂Δ[1] : SSet.{u}) _⦋0⦌) (i : Fin 2) (ζ : (Δ[1] : SSet.{u}) ⟶ X),
      k.1 = v i → (∀ d (z : (Δ[1] : SSet.{u}).obj d),
        g.app d (z, (SSet.const k : (Δ[1] : SSet.{u}) ⟶ R).app d z) = ζ.app d z) →
      lift (𝟙 Δ[1]) (SSet.const k) ≫ g = ζ := fun k i ζ _ h =>
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => h d z)
  obtain ⟨l, hlA, hl₀, hlq⟩ := exists_lift_homotopy_zero (p := q) ∂Δ[1]
    (fun y => by rw [boundary_obj_eq_univ 0 1 Nat.one_pos]; exact Set.mem_univ y)
    g α h hg₀ hgq hα
    (fun m c hc hcA => by
      -- the edge over the first vertex is the invertible start side
      let k : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op c,
          by rw [boundary_obj_eq_univ 0 1 Nat.one_pos]; exact Set.mem_univ _⟩
      have hk : k.1 = v 0 := by
        refine stdSimplex.ext _ _ fun i => ?_
        change c 0 = (0 : Fin 2)
        obtain ⟨j, hj⟩ : ∃ j, stdSimplex.asOrderHom c j = (0 : Fin 2) := Classical.not_not.1 hcA 0
        exact le_antisymm ((stdSimplex.monotone_apply c (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
      refine (congrArg (IsCoCartesianEdge q) ?_).mp
        (isCoCartesianEdge_of_isInvertibleEdge hi (Edge.mk' (SSet.yonedaEquiv ε')) ⟨J.ofEq rfl⟩)
      rw [hside k 0 ε' hk fun d z => ?_]
      rotate_left
      rcases hcase d (z, (SSet.const k : (Δ[1] : SSet.{u}) ⟶ R).app d z) with ⟨-, h₂⟩ | ⟨h₁, -⟩
      · exact h₂
      · exfalso
        have h' := congrArg (fun w => stdSimplex.asOrderHom w 0) h₁
        have h'' : stdSimplex.asOrderHom k.1 0 = (1 : Fin 2) := h'
        rw [hk] at h''
        exact absurd h'' (by decide : ¬ (0 : Fin 2) = 1)
      rfl)
  have hstart : ∀ (i : Fin 2) (ζ : (Δ[1] : SSet.{u}) ⟶ X),
      (∀ d (z : ((Δ[1] : SSet.{u}) ⊗ R).obj d),
        z.2.1 = (SSet.const (v i) : (Δ[1] : SSet.{u}) ⟶ _).app d z.1 → g.app d z = ζ.app d z.1) →
      lift (𝟙 _) (SSet.const (v i)) ≫ l = ζ := fun i ζ hζ => by
    let k : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      ⟨v i, by rw [boundary_obj_eq_univ 0 1 Nat.one_pos]; exact Set.mem_univ _⟩
    rw [← show (lift (𝟙 Δ[1]) (SSet.const k) ≫ Δ[1] ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ l
      = _ from congrArg (· ≫ l) (by rw [lift_whiskerLeft, SSet.const_comp]; rfl), Category.assoc,
      hlA]
    exact hside k i ζ rfl fun d z => hζ d _ rfl
  have hne : ∀ d (z : (Δ[1] : SSet.{u}).obj d),
      (SSet.const (v 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d z ≠
        (SSet.const (v 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app d z := fun d z h =>
    absurd (congrArg (fun w => stdSimplex.asOrderHom w 0) h) (show ¬ (0 : Fin 2) = 1 by decide)
  have h₀ : lift (𝟙 _) (SSet.const (v 0)) ≫ l = ε' := hstart 0 ε' fun d z hz => by
    rcases hcase d z with ⟨-, h₂⟩ | ⟨h₁, -⟩
    · exact h₂
    · exact absurd (hz.symm.trans h₁) (hne d z.1)
  have h₁ : lift (𝟙 _) (SSet.const (v 1)) ≫ l = ε := hstart 1 ε fun d z hz => by
    rcases hcase d z with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact absurd (h₁.symm.trans hz) (hne d z.1)
    · exact h₂
  exact ⟨l, hlq, hl₀, h₀, h₁⟩

/-- In a square over a quasicategory whose two sides out of the first vertex and whose side after
the first of them are coCartesian, the fourth side is coCartesian. -/
theorem isCoCartesianEdge_square [Quasicategory Y] (hq : InnerFibration q)
    (l : Δ[1] ⊗ Δ[1] ⟶ X)
    (h₀ : IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l)))
    (h' : IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ l)))
    (h : IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ l))) :
    IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l)) := by
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let σ₀ : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 0)
  let σ₁ : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 1)
  let T₁ : X _⦋2⦌ := l.app _ ((σ₀, σ₁) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋2⦌))
  let T₂ : X _⦋2⦌ := l.app _ ((σ₁, σ₀) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋2⦌))
  have hface : ∀ (g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])
      (t : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌) (j : Fin 3),
      (∀ c, stdSimplex.asOrderHom t.1 (j.succAbove c) =
          stdSimplex.asOrderHom (g ≫ fst _ _ |>.app _ (SSet.yonedaEquiv (𝟙 _))) c ∧
        stdSimplex.asOrderHom t.2 (j.succAbove c) =
          stdSimplex.asOrderHom (g ≫ snd _ _ |>.app _ (SSet.yonedaEquiv (𝟙 _))) c) →
      X.δ j (l.app _ t) = SSet.yonedaEquiv (g ≫ l) := fun g t j hc => by
    rw [← δ_naturality_apply, SSet.yonedaEquiv_comp]
    refine congrArg (l.app _) (Prod.ext ?_ ?_)
    · exact stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => (hc c).1)))
    · exact stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => (hc c).2)))
  let dg : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 _) (𝟙 _)
  have e₁₁ := hface dg (σ₀, σ₁) 1 (by decide)
  have hdg : IsCoCartesianEdge q (SSet.yonedaEquiv (dg ≫ l)) := by
    rw [← e₁₁]
    refine IsCoCartesianEdge.long_of_triangle hq T₁ ?_ ?_
    · rw [hface (lift (SSet.const (v 0)) (𝟙 _)) (σ₀, σ₁) 2 (by decide)]; exact h₀
    · rw [hface (lift (𝟙 _) (SSet.const (v 1))) (σ₀, σ₁) 0 (by decide)]; exact h
  rw [← hface (lift (SSet.const (v 1)) (𝟙 _)) (σ₁, σ₀) 0 (by decide)]
  refine IsCoCartesianEdge.second_of_triangle hq T₂ ?_ ?_
  · rw [hface (lift (𝟙 _) (SSet.const (v 0))) (σ₁, σ₀) 2 (by decide)]; exact h'
  · rw [hface dg (σ₁, σ₀) 1 (by decide)]; exact hdg

end InfinityCat
