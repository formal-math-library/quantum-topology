import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit

/-!
# Limits of functors keep products

Let `C` be a quasicategory in which diagrams on a discrete shape have limits.  If every map of a
diagram of functors `I ⟶ C` takes given edges out of a vertex to a product, then so does a limit
of the diagram that is taken vertex by vertex (Lurie, *Higher topos theory*, Lemma 5.5.2.3,
dualised).

## Main results

* `InfinityCat.DiscreteDiagram.isHomotopyProduct_map_of_isFinalCone`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.DiscreteDiagram

open MapEdge (cls mapVertex mapEdge component)

variable {S : Type u} {I L C : SSet.{u}}

/-- The value at `l` of the transformation along an edge is the value of the functor at `l`. -/
theorem evalAt_funSimplex (q : L ⟶ (ihom I).obj C) (ε : Δ[1] ⟶ I) (l : L _⦋0⦌) (σ : I _⦋1⦌)
    (hσ : SSet.yonedaEquiv ε = σ) :
    (SSet.evalAt C l).app _
        (TwoCells.funSimplex (lift (snd L Δ[1] ≫ ε) (fst L Δ[1] ≫ q) ≫ (ihom.ev I).app C)) =
      (SSet.homOfVertex (q.app _ l)).app _ σ := by
  subst hσ
  refine congrArg (fun z => ((ihom.ev I).app C).app (op ⦋1⦌) (SSet.yonedaEquiv ε, z)) ?_
  exact NatTrans.naturality_apply q (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op l

variable [Quasicategory C]

/-- **A limit taken vertex by vertex of functors that take edges to a product does so too.** -/
theorem isHomotopyProduct_map_of_isFinalCone
    (hC : ∀ p : sset S ⟶ C, ∃ (c : sset S ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y)
    {h : L ⊗ Δ[1] ⟶ (ihom I).obj C} {x : ((ihom I).obj C) _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const x)
    (hk : ∀ k : I _⦋0⦌, IsFinalCone (h ≫ SSet.evalAt C k) ((SSet.evalAt C k).app _ x))
    {c : I _⦋0⦌} {a : S → I _⦋0⦌} (e : ∀ s, Edge c (a s))
    (hq : ∀ l : L _⦋0⦌,
      IsHomotopyProduct fun s => (e s).map (SSet.homOfVertex ((ι₁ ≫ h).app _ l))) :
    IsHomotopyProduct fun s => (e s).map (SSet.homOfVertex x) := by
  let ev : I ⊗ (ihom I).obj C ⟶ C := (ihom.ev I).app C
  let ε : ∀ s, Δ[1] ⟶ I := fun s => SSet.yonedaEquiv.symm (e s).edge
  let D : I _⦋0⦌ → (L ⟶ C) := fun k => ι₁ ≫ h ≫ SSet.evalAt C k
  have hε : ∀ s, (ε s).app _ (stdSimplex.obj₀Equiv.symm 0) = c ∧
      (ε s).app _ (stdSimplex.obj₀Equiv.symm 1) = a s := fun s =>
    ⟨(δ_one_yonedaEquiv _).symm.trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (e s).src_eq), (δ_zero_yonedaEquiv _).symm.trans
        ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (e s).tgt_eq)⟩
  -- the square of a cone and an edge
  let φ : ∀ s, (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := fun s => lift (snd _ _ ≫ ε s) (fst _ _ ≫ h) ≫ ev
  let d : ∀ s, L ⊗ Δ[1] ⟶ C := fun s => lift (snd _ _ ≫ ε s) (fst _ _ ≫ ι₁ ≫ h) ≫ ev
  have hφ : ∀ s (i : Fin 2) (k : I _⦋0⦌), (ε s).app _ (stdSimplex.obj₀Equiv.symm i) = k →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ φ s = h ≫ SSet.evalAt C k := by
    intro s i k hik
    rw [SSet.evalAt, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, lift_fst, ← Category.assoc, lift_snd, const_comp, hik, comp_const]
    · rw [lift_snd, lift_snd, ← Category.assoc, lift_fst, Category.id_comp, Category.comp_id]
  have hd : ∀ s (i : Fin 2) (k : I _⦋0⦌), (ε s).app _ (stdSimplex.obj₀Equiv.symm i) = k →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ d s = D k := by
    intro s i k hik
    dsimp only [d, D, ev]
    rw [SSet.evalAt, ← Category.assoc, ← Category.assoc ι₁ h,
      ← Category.assoc (ι₁ ≫ h), comp_lift, comp_lift]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, lift_fst, ← Category.assoc, lift_snd, const_comp, hik, comp_const]
    · rw [lift_snd, lift_snd, ← Category.assoc, lift_fst, Category.id_comp, Category.comp_id]
  have d₀ : ∀ s, ι₀ ≫ d s = D c := fun s => hd s 0 c (hε s).1
  have d₁ : ∀ s, ι₁ ≫ d s = D (a s) := fun s => hd s 1 (a s) (hε s).2
  let ex : ∀ s, Edge ((SSet.evalAt C c).app _ x) ((SSet.evalAt C (a s)).app _ x) := fun s =>
    ((e s).map (SSet.homOfVertex x)).ofEq (evalAt_app_eq_homOfVertex_app x c).symm
      (evalAt_app_eq_homOfVertex_app x (a s)).symm
  suffices hex : IsHomotopyProduct ex from
    hex.congr (evalAt_app_eq_homOfVertex_app x c).symm
      (fun s => (evalAt_app_eq_homOfVertex_app x (a s)).symm) fun s => rfl
  have hx₀ : ∀ k, ι₀ ≫ h ≫ SSet.evalAt C k = SSet.const ((SSet.evalAt C k).app _ x) := fun k => by
    rw [← Category.assoc, h₀, const_comp]
  -- the two ways around
  have key : ∀ s, cls (h ≫ SSet.evalAt C c) (hx₀ c) rfl ≫ cls (d s) (d₀ s) (d₁ s) =
      constCls L (ex s) ≫ cls (h ≫ SSet.evalAt C (a s)) (hx₀ (a s)) rfl := by
    intro s
    refine MapEdge.cls_square (φ s) _ _ (constEdge L (ex s)) _ (hx₀ c) rfl (d₀ s) (d₁ s)
      (ι₀_constEdge _) (ι₁_constEdge _) (hx₀ (a s)) rfl ?_ ?_ ?_ ?_
    · exact hφ s 0 c (hε s).1
    · ext n ⟨l, t⟩
      rfl
    · ext n ⟨l, t⟩
      have hl : h.app n ((ι₀ : L ⟶ L ⊗ Δ[1]).app n l) =
          (SSet.const x : L ⟶ (ihom I).obj C).app n l :=
        congrArg (fun ψ : L ⟶ (ihom I).obj C => ψ.app n l) h₀
      refine (congrArg (fun z => ev.app n ((ε s).app n t, z)) hl).trans ?_
      change _ = (SSet.yonedaEquiv.symm ((SSet.homOfVertex x).app _ (e s).edge)).app n t
      rw [← SSet.yonedaEquiv_symm_comp]
      rfl
    · exact hφ s 1 (a s) (hε s).2
  -- the diagrams at `c` and at the targets form a product
  let V : I _⦋0⦌ → ((ihom L).obj C) _⦋0⦌ := fun k => mapVertex (D k)
  let E : ∀ s, SSet.Edge (V c) (V (a s)) := fun s => mapEdge (d s) (d₀ s) (d₁ s)
  obtain ⟨H, H₀, H₁, hH⟩ := exists_cone E
  have hE : IsHomotopyProduct E := by
    refine isHomotopyProduct_of_isFinalCone hH (isFinalCone_of_evalAt fun l => ?_)
    let W : I _⦋0⦌ → C _⦋0⦌ := fun k => (SSet.evalAt C l).app _ (V k)
    have H₀' : ι₀ ≫ H ≫ SSet.evalAt C l = SSet.const (W c) := by
      rw [← Category.assoc, H₀, const_comp]
    have H₁' : ι₁ ≫ H ≫ SSet.evalAt C l = hom fun s => W (a s) := by
      rw [← Category.assoc, H₁]
      refine hom_ext fun s => ?_
      rw [NatTrans.comp_app]
      exact (congrArg ((SSet.evalAt C l).app _) (hom_app_zero (fun s => V (a s)) s)).trans
        (hom_app_zero (fun s => W (a s)) s).symm
    obtain ⟨g, y, g₁, g₀, hg⟩ := hC (hom fun s => W (a s))
    refine isFinalCone_of_isHomotopyProduct (h₀ := H₀') (h₁ := H₁')
      (e := fun s => (E s).map (SSet.evalAt C l)) (fun s => ?_) ?_ g₁ g₀ hg
    · refine Eq.trans ?_ (congrArg ((SSet.evalAt C l).app _) (hH s))
      exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)
    have hval : ∀ k, W k = (SSet.homOfVertex ((ι₁ ≫ h).app _ l)).app _ k := fun k =>
      (evalAt_mapVertex (D k) l).trans
        (evalAt_app_eq_homOfVertex_app ((ι₁ ≫ h).app (op ⦋0⦌) l) k)
    refine (hq l).congr (hval c) (fun s => hval (a s)) fun s => ?_
    exact evalAt_funSimplex (ι₁ ≫ h) (ε s) l (e s).edge (Equiv.apply_symm_apply _ _)
  -- morphisms into the values of the limit
  intro w
  have inj : ∀ k (u u' : Edge w ((SSet.evalAt C k).app _ x)),
      constCls L u ≫ cls (h ≫ SSet.evalAt C k) (hx₀ k) rfl =
        constCls L u' ≫ cls (h ≫ SSet.evalAt C k) (hx₀ k) rfl →
      Truncated.HomotopyCategory.homMk u.toTruncated =
        Truncated.HomotopyCategory.homMk u'.toTruncated := fun k u u' huu =>
    (hk k).homMk_eq_of_constCls_comp_eq (hx₀ k) rfl u u' huu
  -- composing with `ex s` is composing with `d s` after the cone
  have compat : ∀ s (u : Edge w ((SSet.evalAt C c).app _ x))
      (v : Edge w ((SSet.evalAt C (a s)).app _ x)),
      Truncated.HomotopyCategory.homMk u.toTruncated ≫
          Truncated.HomotopyCategory.homMk (ex s).toTruncated =
        Truncated.HomotopyCategory.homMk v.toTruncated ↔
      (constCls L u ≫ cls (h ≫ SSet.evalAt C c) (hx₀ c) rfl) ≫ cls (d s) (d₀ s) (d₁ s) =
        constCls L v ≫ cls (h ≫ SSet.evalAt C (a s)) (hx₀ (a s)) rfl := by
    intro s u v
    obtain ⟨z, ⟨σ⟩⟩ := exists_compStruct u (ex s)
    rw [Category.assoc, key, ← Category.assoc, constCls_comp σ]
    refine ⟨fun huv => ?_, fun huv => ?_⟩
    · rw [constCls_eq_of_homMk_eq L
        ((Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated).symm.trans huv)]
    · exact (Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated).trans (inj (a s) z v huv)
  constructor
  · intro v v' hv
    obtain ⟨u, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨u', rfl⟩ := TwoCells.exists_homMk_eq v'
    refine inj c u u' ((hE (mapVertex (SSet.const w))).1 (funext fun s => ?_))
    obtain ⟨z, hz⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk u.toTruncated ≫
      Truncated.HomotopyCategory.homMk (ex s).toTruncated)
    exact ((compat s u z).1 hz.symm).trans
      ((compat s u' z).1 ((congrFun hv s).symm.trans hz.symm)).symm
  · intro m
    choose v hv using fun s => TwoCells.exists_homMk_eq (m s)
    obtain ⟨M, hM⟩ := (hE (mapVertex (SSet.const w))).2
      fun s => constCls L (v s) ≫ cls (h ≫ SSet.evalAt C (a s)) (hx₀ (a s)) rfl
    obtain ⟨u, hu⟩ := (hk c).exists_constCls_comp_cls_eq (hx₀ c) rfl M
    refine ⟨Truncated.HomotopyCategory.homMk u.toTruncated, funext fun s => ?_⟩
    refine ((compat s u (v s)).2 ?_).trans (hv s)
    rw [hu]
    exact congrFun hM s

end InfinityCat.DiscreteDiagram

end
