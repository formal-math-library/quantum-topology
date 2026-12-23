import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionAssembly
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionExtension

/-!
# Restriction edges are Cartesian

An edge of modules over `⟨1⟩` with invertible image in `C` is Cartesian over commutative algebras
(Lurie, *Higher algebra*, Corollary 3.4.3.4).  A horn at the last vertex with such a last edge
`(j, n)` is pushed along the retraction `Δ[n] ⊗ Δ[1] ⟶ Δ[n]` that sends `(j, 1)` to `n`: the
result on the level `1` lies in the horn, on the sets marked at the base point it is given by the
algebras, and such families extend relative to the horn.

## Main results

* `InfinityCat.commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPointed

open KanExtension

section HornRetraction

variable (n : ℕ)

/-- The values of the retraction: at the time `1` the vertex before the last goes to the last. -/
def pushLast (k : Fin 2) (a : Fin (n + 3)) : Fin (n + 3) :=
  if k = 1 ∧ a = (Fin.last (n + 1)).castSucc then Fin.last (n + 2) else a

/-- The retraction is monotone. -/
theorem pushLast_mono {k k' : Fin 2} {a a' : Fin (n + 3)} (hk : k ≤ k') (ha : a ≤ a') :
    pushLast n k a ≤ pushLast n k' a' := by
  have h₂ := Fin.le_last a'
  simp only [pushLast, Fin.ext_iff, Fin.le_def, Fin.val_last, Fin.val_castSucc] at *
  split_ifs <;> simp_all <;> omega

/-- The retraction of `Δ[n + 2] ⊗ Δ[1]` that pushes the vertex before the last to the last. -/
def hornRetraction : (Δ[n + 2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 2] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun l ↦ pushLast n (stdSimplex.asOrderHom x.2 l) (stdSimplex.asOrderHom x.1 l),
      fun _ _ h ↦ pushLast_mono n ((stdSimplex.asOrderHom x.2).monotone h)
        ((stdSimplex.asOrderHom x.1).monotone h)⟩)
  naturality _ _ _ := rfl

/-- The retraction is the identity at the time `0`. -/
theorem ι₀_hornRetraction : ι₀ ≫ hornRetraction.{u} n = 𝟙 _ :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ SSet.stdSimplex.ext _ _ fun l ↦ by
    change pushLast n 0 (stdSimplex.asOrderHom x l) = _
    rw [pushLast, if_neg fun h ↦ absurd h.1 (by decide)]
    rfl

/-- The retraction keeps the horn at the last vertex. -/
theorem hornRetraction_mem {d : SimplexCategoryᵒᵖ} (x : (Δ[n + 2] : SSet.{u}).obj d)
    (k : (Δ[1] : SSet.{u}).obj d) (hx : x ∈ Λ[n + 2, Fin.last (n + 2)].obj d) :
    (hornRetraction n).app d (x, k) ∈ Λ[n + 2, Fin.last (n + 2)].obj d := by
  refine fun h ↦ hx (Set.eq_univ_iff_forall.2 fun i ↦ ?_)
  by_contra hi
  rw [Set.mem_union, not_or, Set.mem_singleton_iff] at hi
  rcases Set.eq_univ_iff_forall.1 h i with ⟨l, hl⟩ | hl
  · change pushLast n _ _ = i at hl
    rw [pushLast] at hl
    split_ifs at hl
    · exact hi.2 hl.symm
    · exact hi.1 ⟨l, hl⟩
  · exact hi.2 hl

/-- At the time `1` the retraction misses the vertex before the last. -/
theorem ι₁_hornRetraction_mem {d : SimplexCategoryᵒᵖ} (x : (Δ[n + 2] : SSet.{u}).obj d) :
    (ι₁ ≫ hornRetraction n).app d x ∈ Λ[n + 2, Fin.last (n + 2)].obj d := by
  have hne : (Fin.last (n + 1)).castSucc ≠ Fin.last (n + 2) :=
    (Fin.castSucc_lt_last _).ne
  intro h
  rcases Set.eq_univ_iff_forall.1 h (Fin.last (n + 1)).castSucc with ⟨l, hl⟩ | hl
  · change pushLast n 1 (stdSimplex.asOrderHom x l) = _ at hl
    rw [pushLast] at hl
    split_ifs at hl with hc
    · exact hne hl.symm
    · exact hc ⟨rfl, hl⟩
  · exact hne hl

/-- The retraction on the horn. -/
noncomputable def hornPush :
    (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⊗ Δ[1] ⟶ Λ[n + 2, Fin.last (n + 2)] :=
  Subcomplex.lift (Λ[n + 2, Fin.last (n + 2)].ι ▷ Δ[1] ≫ hornRetraction n) (by
    rintro d _ ⟨⟨x, k⟩, rfl⟩
    exact hornRetraction_mem n x.1 k x.2)

/-- The simplex at the time `1`, in the horn. -/
noncomputable def hornTop : (Δ[n + 2] : SSet.{u}) ⟶ Λ[n + 2, Fin.last (n + 2)] :=
  Subcomplex.lift (ι₁ ≫ hornRetraction n) (by
    rintro d _ ⟨x, rfl⟩
    exact ι₁_hornRetraction_mem n x)

end HornRetraction

/-- At the level `1` the level is constant. -/
theorem level_of_level_one (d : SimplexCategoryᵒᵖ) (z : (nerve WithLevel.{u}).obj d)
    (h : ∀ i, ((z : ComposableArrows WithLevel.{u} d.unop.len).obj i).2 = 1)
    {X : SSet.{u}} (w : X.obj d) :
    level.app d z = (const (stdSimplex.obj₀Equiv.symm 1) : X ⟶ Δ[1]).app d w :=
  SSet.stdSimplex.ext _ _ fun i ↦ (h i).trans rfl

/-- An edge at a single level has a constant level. -/
theorem level_of_eq (e : (nerve WithLevel.{u}) _⦋1⦌)
    (he : ((e : ComposableArrows WithLevel.{u} 1).obj 0).2 =
      ((e : ComposableArrows WithLevel.{u} 1).obj 1).2) :
    level.app _ e = (Δ[1] : SSet.{u}).map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm ((e : ComposableArrows WithLevel.{u} 1).obj 0).2) := by
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  · rfl
  · exact he.symm

/-- A map of the parameters and the times, at a parameter and a single level. -/
theorem app_const_level {K X : SSet.{u}} (a : K ⊗ Δ[1] ⟶ X) (t : K _⦋0⦌)
    (e : (nerve WithLevel.{u}) _⦋1⦌)
    (he : ((e : ComposableArrows WithLevel.{u} 1).obj 0).2 =
      ((e : ComposableArrows WithLevel.{u} 1).obj 1).2) :
    a.app _ ((const t : nerve WithLevel.{u} ⟶ K).app _ e, level.app _ e) =
      X.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op (a.app (op ⦋0⦌) (t,
        SSet.stdSimplex.obj₀Equiv.symm ((e : ComposableArrows WithLevel.{u} 1).obj 0).2)) := by
  rw [level_of_eq e he]
  exact NatTrans.naturality_apply a ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((t, _) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌)

/-- A map of the parameters, at a constant edge. -/
theorem app_const_edge {K L X : SSet.{u}} (f : K ⟶ L) (t : K _⦋0⦌) (x : X _⦋1⦌) :
    f.app _ ((const t : X ⟶ K).app _ x) =
      L.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op (f.app _ t) :=
  NatTrans.naturality_apply f ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op t

/-- An algebra varying in a family carries the inert arrows at a single level to coCartesian
edges at every parameter. -/
theorem algebraEval_levelwiseInert {C : SSet.{u}} {q : C ⟶ NFin.{u}} {K : SSet.{u}}
    (a : K ⊗ Δ[1] ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (t : K _⦋0⦌)
    (e : (nerve WithLevel.{u}) _⦋1⦌)
    (he : ((e : ComposableArrows WithLevel.{u} 1).obj 0).2 =
      ((e : ComposableArrows WithLevel.{u} 1).obj 1).2)
    (hi : NFin.IsInertEdge (levelTarget.app _ e)) :
    IsCoCartesianEdge q ((algebraEval q).app _
      (a.app _ ((const t : nerve WithLevel.{u} ⟶ K).app _ e, level.app _ e),
        levelTarget.app _ e)) := by
  rw [app_const_level a t e he]
  exact ((isOperadMap_algebraSection q _).2 (levelTarget.app _ e)
    ⟨hi, fun n σ₀ τ h _ ↦ ⟨τ, h.symm.trans (Category.comp_id σ₀), Category.comp_id τ⟩⟩).2

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {n : ℕ}

/-- A family on a horn, pushed by the retraction on the two levels. -/
noncomputable def hornFamily (n : ℕ)
    (H₀ : nerve MarkedPointed.{u} ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ C) :
    nerve WithLevel.{u} ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ C :=
  lift (fst _ _ ≫ nerveMap (CategoryTheory.Prod.fst _ _))
    (lift (snd _ _) (fst _ _ ≫ level) ≫ hornPush n) ≫ H₀

/-- Values at a constant parameter. -/
theorem isCoCartesianEdge_of_const {K : SSet.{u}} {H : nerve MarkedPointed.{u} ⊗ K ⟶ C}
    (hi : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H)) (v : K _⦋0⦌)
    {x : (nerve MarkedPointed.{u}) _⦋1⦌} (hx : NFin.IsInertEdge (target.app _ x)) {w : K _⦋1⦌}
    (hw : w = K.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op v) :
    IsCoCartesianEdge q (H.app (op ⦋1⦌) (x, w)) := by
  subst hw
  have h := hi v x hx
  refine Eq.mp (congrArg (fun z ↦ IsCoCartesianEdge q (H.app (op ⦋1⦌) (x, z))) ?_) h
  exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) v)
    (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

variable {φ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ commutativeModules q}
  {τ : Δ[n + 2] ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})}
  {H₀ : nerve MarkedPointed.{u} ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ C}

/-- On the level `1` the retraction is its value at the time `1`. -/
theorem hornTop_eq (d : SimplexCategoryᵒᵖ) (z : (nerve WithLevel.{u}).obj d)
    (k : (Δ[n + 2] : SSet.{u}).obj d) (hz : z ∈ levelOne.obj d) :
    ((hornTop n).app d k).1 = (hornRetraction n).app d (k, level.app d z) :=
  congrArg (fun w ↦ (hornRetraction n).app d (k, w)) (level_of_level_one d z hz k).symm

/-- **The values on the given part.**  A horn of modules and a simplex of algebras give them. -/
theorem exists_horn_given
    (hτ : φ ≫ commutativeModules.toAlgebras q = Λ[n + 2, Fin.last (n + 2)].ι ≫ τ)
    (hH₀ : H₀ ≫ q = fst _ _ ≫ target)
    (hH₀n : ∀ d x k, x ∈ null.obj d → H₀.app d (x, k) = (algebraEval q).app d
      ((φ ≫ commutativeModules.toAlgebras q).app d k, target.app d x))
    (hH₀i : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H₀)) :
    ∃ g : (chainsIn IsGivenPart.{u} : SSet.{u}) ⊗ Δ[n + 2] ⟶ C,
      g ≫ q = fst _ _ ≫ (chainsIn IsGivenPart.{u}).ι ≫ levelTarget ∧
        (∀ t, IsLevelwiseInert q (chainsIn IsGivenPart.{u}).ι (lift (𝟙 _) (const t) ≫ g)) ∧
        (chainsIn IsGivenPart.{u}).ι ▷ _ ≫ hornFamily n H₀ =
          (chainsIn IsGivenPart.{u} : SSet.{u}) ◁ Λ[n + 2, Fin.last (n + 2)].ι ≫ g ∧
        ∀ d z (k : (Δ[n + 2] : SSet.{u}).obj d),
          (nerveMap (CategoryTheory.Prod.fst _ _)).app d z.1 ∈ null.obj d →
            g.app d (z, k) = (algebraEval q).app d
              (τ.app d ((hornRetraction n).app d (k, level.app d z.1)),
                levelTarget.app d z.1) := by
  let pr : nerve WithLevel.{u} ⟶ nerve MarkedPointed.{u} :=
    nerveMap (CategoryTheory.Prod.fst _ _)
  let one : nerve WithLevel.{u} ⊗ Δ[n + 2] ⟶ C :=
    pr ▷ _ ≫ nerve MarkedPointed.{u} ◁ hornTop n ≫ H₀
  let zero : nerve WithLevel.{u} ⊗ Δ[n + 2] ⟶ C :=
    lift (lift (snd _ _) (fst _ _ ≫ level) ≫ hornRetraction n ≫ τ) (fst _ _ ≫ levelTarget) ≫
      algebraEval q
  have hzq : zero ≫ q = fst _ _ ≫ levelTarget := by
    rw [Category.assoc, algebraEval_comp, lift_snd]
  have hoq : one ≫ q = fst _ _ ≫ levelTarget := by
    rw [Category.assoc, Category.assoc, hH₀, whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
    rfl
  obtain ⟨g, hone, hzero⟩ := exists_glue_two ((chainsIn IsGivenPart.{u}).ι ▷ Δ[n + 2]) one zero
    (levelOne.preimage (fst _ _)) (null.preimage (fst _ _ ≫ pr))
    (fun d z ↦ level_eq_one_or_isNull _ z.1.2)
    (fun d z hP hN ↦ by
      refine (hH₀n d _ _ hN).trans (congrArg (fun w ↦ (algebraEval q).app d (w, _)) ?_)
      refine (congrArg (fun ψ ↦ ψ.app d ((hornTop n).app d z.2)) hτ).trans ?_
      exact congrArg (τ.app d) (hornTop_eq d z.1 z.2 hP))
  refine ⟨g, ?_, fun t e he hi ↦ ?_, ?_, fun d z k h ↦ hzero d (z, k) h⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    rcases level_eq_one_or_isNull _ z.1.2 with h | h
    · exact (congrArg (q.app d) (hone d z h)).trans
        (congrArg (fun ψ ↦ ψ.app d (z.1.1, z.2)) hoq)
    · exact (congrArg (q.app d) (hzero d z h)).trans
        (congrArg (fun ψ ↦ ψ.app d (z.1.1, z.2)) hzq)
  · let k := (const t : (chainsIn IsGivenPart.{u} : SSet.{u}) ⟶ Δ[n + 2]).app _ e
    rcases level_eq_one_or_isNull _ e.2 with h | h
    · have e₁ : g.app (op ⦋1⦌) (e, k) =
          H₀.app (op ⦋1⦌) (pr.app _ e.1, (hornTop n).app _ k) := hone _ (e, k) h
      exact Eq.mp (congrArg (IsCoCartesianEdge q) e₁.symm)
        (isCoCartesianEdge_of_const hH₀i _ (x := pr.app _ e.1) hi
          (app_const_edge (hornTop n) t e))
    · refine Eq.mp (congrArg (IsCoCartesianEdge q) (hzero _ (e, k) h).symm) ?_
      exact algebraEval_levelwiseInert (hornRetraction n ≫ τ) t e.1 he hi
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, k⟩ ↦ ?_
    rcases level_eq_one_or_isNull _ z.2 with h | h
    · refine Eq.trans (congrArg (fun w ↦ H₀.app d (pr.app d z.1, w)) ?_) (hone d (z, k.1) h).symm
      exact Subtype.ext (hornTop_eq d z.1 k.1 h).symm
    · refine Eq.trans ?_ (hzero d (z, k.1) h).symm
      refine (hH₀n d (pr.app d z.1) ((hornPush n).app d (k, level.app d z.1)) h).trans
        (congrArg (fun w ↦ (algebraEval q).app d (w, levelTarget.app d z.1)) ?_)
      exact congrArg (fun ψ ↦ ψ.app d ((hornPush n).app d (k, level.app d z.1))) hτ

/-- The pushed family gives restrictions at every vertex if the last edge is invertible. -/
theorem hornFamily_mem (hφ : φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1))
    (hH₀i : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H₀))
    (hH₀f : IsFamilyOf φ H₀)
    (hlast : IsInvertibleEdge (Edge.mk' ((φ ≫ commutativeModules.forget q).app _
      (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        (Fin.le_last _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          exact Finset.card_le_two.trans (by omega))))))
    (t : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (const t) ≫ hornFamily n H₀ ∈ restrictionFamilies q := by
  refine ⟨fun e he hi ↦ isCoCartesianEdge_of_const hH₀i _
    (x := (nerveMap (CategoryTheory.Prod.fst _ _)).app _ e) hi
    (app_const_level (hornPush n) t e he), ?_⟩
  let w : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋1⦌ := (hornPush n).app _
    ((const t : nerve WithLevel.{u} ⟶ _).app _ levelEdge, level.app _ levelEdge)
  have e₀ : (lift (𝟙 (nerve WithLevel.{u})) (const t) ≫ hornFamily n H₀).app _ levelEdge =
      (φ ≫ commutativeModules.forget q).app _ w := by
    rw [hH₀f.forget hφ]
    refine congrArg (H₀.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    exact ComposableArrows.ext₁ rfl rfl rfl
  refine Eq.mp (congrArg (fun z ↦ IsInvertibleEdge (Edge.mk' z)) e₀.symm) ?_
  by_cases ht : t.1 0 = (Fin.last (n + 1)).castSucc
  · refine Eq.mp (congrArg (fun z ↦ IsInvertibleEdge (Edge.mk'
      ((φ ≫ commutativeModules.forget q).app _ z))) ?_) hlast
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
    fin_cases i
    · change (Fin.last (n + 1)).castSucc = pushLast n 0 (t.1 0)
      rw [pushLast, if_neg fun h ↦ absurd h.1 (by decide)]
      exact ht.symm
    · change Fin.last (n + 2) = pushLast n 1 (t.1 0)
      rw [pushLast, if_pos ⟨rfl, ht⟩]
  · refine isInvertibleEdge_of_edge_eq
      (f := Edge.id ((φ ≫ commutativeModules.forget q).app _ t)) ?_ (isInvertibleEdge_id _)
    refine (Edge.id_edge _).trans ((NatTrans.naturality_apply (φ ≫ commutativeModules.forget q)
      (SimplexCategory.σ 0).op t).symm.trans (congrArg _ ?_))
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
    fin_cases i
    · change t.1 0 = pushLast n 0 (t.1 0)
      rw [pushLast, if_neg fun h ↦ ht h.2]
    · change t.1 0 = pushLast n 1 (t.1 0)
      rw [pushLast, if_neg fun h ↦ ht h.2]

/-- **Horns with an invertible last edge fill over algebras.** -/
theorem exists_horn_filler [hq : IsSymmetricMonoidal q]
    (φ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ commutativeModules q)
    (hφ : φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1))
    (τ : Δ[n + 2] ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (hτ : φ ≫ commutativeModules.toAlgebras q = Λ[n + 2, Fin.last (n + 2)].ι ≫ τ)
    (hlast : IsInvertibleEdge (Edge.mk' ((φ ≫ commutativeModules.forget q).app _
      (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        (Fin.le_last _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          exact Finset.card_le_two.trans (by omega)))))) :
    ∃ ψ : Δ[n + 2] ⟶ commutativeModules q,
      ψ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1) ∧
        ψ ≫ commutativeModules.toAlgebras q = τ ∧ Λ[n + 2, Fin.last (n + 2)].ι ≫ ψ = φ := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  let iL := (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
  obtain ⟨H₀, hH₀, hH₀n, hH₀i, hH₀f⟩ := exists_toFamily φ hφ
  obtain ⟨g, hg, hgi, hG₀, hgnull⟩ := exists_horn_given hτ hH₀ hH₀n hH₀i
  have hG₀q : hornFamily n H₀ ≫ q = fst _ _ ≫ levelTarget := by
    rw [hornFamily, Category.assoc, hH₀, lift_fst_assoc, Category.assoc]
    rfl
  obtain ⟨G, hGg, hGq, hGgood, hGL⟩ := exists_family_extension_of_mono (Y := IsGivenPart.{u})
    (Good := restrictionFamilies q) {g | IsLevelwiseInert q (chainsIn IsGivenPart.{u}).ι g}
    (fun _ hG hGq b _ ↦ isColimitOver_outsideCone hG hGq b) exists_mem_restrictionFamilies
    iL g hg hgi (hornFamily n H₀) hG₀ hG₀q (hornFamily_mem hφ hH₀i hH₀f hlast)
  let z₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let low : nerve MarkedPointed.{u} ⟶ nerve WithLevel.{u} :=
    lift (𝟙 _) (const z₀) ≫ timesJoin MarkedPointed.{u} 1
  have hlow : low ≫ level = const z₀ :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      congrArg (fun ψ ↦ (ψ.app d (x, (const z₀ : nerve MarkedPointed.{u} ⟶ Δ[1]).app d x)).2)
        (timesJoin_timesSplit (Q := MarkedPointed.{u}) 1)
  let H : nerve MarkedPointed.{u} ⊗ Δ[n + 2] ⟶ C := low ▷ _ ≫ G
  have hH : H ≫ q = fst _ _ ≫ target := by
    rw [Category.assoc, hGq, whiskerRight_fst_assoc]
    rfl
  have hlev : ∀ d x (k : (Δ[n + 2] : SSet.{u}).obj d),
      (hornRetraction n).app d (k, level.app d (low.app d x)) = k := fun d x k ↦ by
    refine (congrArg (fun w ↦ (hornRetraction n).app d (k, w))
      (congrArg (fun ψ ↦ ψ.app d x) hlow)).trans ?_
    exact congrArg (fun ψ ↦ ψ.app d k) (ι₀_hornRetraction n)
  have hnull : ∀ d x k, x ∈ null.obj d →
      H.app d (x, k) = (algebraEval q).app d (τ.app d k, target.app d x) := fun d x k hx ↦ by
    let z : (chainsIn IsGivenPart.{u} : SSet.{u}).obj d :=
      ⟨low.app d x, fun i ↦ Or.inr (hx i)⟩
    refine (congrArg (fun ψ ↦ ψ.app d (z, k)) hGg).trans ((hgnull d z k hx).trans ?_)
    exact congrArg (fun w ↦ (algebraEval q).app d (τ.app d w, target.app d x)) (hlev d x k)
  have hinert : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H) := fun t e he ↦
    (hGgood t).1 (low.app _ e) rfl he
  obtain ⟨ψ, hψa, hψp, hψf⟩ := exists_ofFamily τ H hH hnull hinert
  refine ⟨ψ, hψp, hψa, ?_⟩
  have e : nerve MarkedPointed.{u} ◁ iL ≫ H = H₀ := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, k⟩ ↦ ?_
    refine (congrArg (fun ψ ↦ ψ.app d (low.app d x, k)) hGL).trans ?_
    exact congrArg (fun w ↦ H₀.app d (x, w)) (Subtype.ext (hlev d x k.1))
  refine (e ▸ hψf.comp iL).unique hH₀f ?_ hφ ?_
  · rw [Category.assoc, hψp, comp_const]
  · rw [Category.assoc, hψa, hτ]

end InfinityCat.MarkedPointed

namespace InfinityCat.commutativeModules

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})

/-- The modules over commutative algebras that lie over `⟨1⟩`, over the algebras. -/
noncomputable abbrev pointToAlgebras :
    (fibre (toFinPointed q) (NFin.pt 1) : SSet.{u}) ⟶
      (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
  (fibre (toFinPointed q) (NFin.pt 1)).ι ≫ toAlgebras q

/-- **Restriction edges are Cartesian.**  An edge of modules over `⟨1⟩` with invertible image in
`C` is Cartesian over the algebras. -/
theorem isCartesianEdge_of_isInvertibleEdge_forget [IsSymmetricMonoidal q]
    (e : (fibre (toFinPointed q) (NFin.pt 1) : SSet.{u}) _⦋1⦌)
    (he : IsInvertibleEdge (Edge.mk' ((forget q).app _ e.1))) :
    SSet.IsCartesianEdge (pointToAlgebras q) e := by
  intro n σ τ hσe sq
  obtain ⟨ψ, hψp, hψa, hψ⟩ := MarkedPointed.exists_horn_filler
    (σ ≫ (fibre (toFinPointed q) (NFin.pt 1)).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const]) τ
    (by rw [Category.assoc]; exact sq.w)
    (Eq.mp (congrArg (fun z ↦ IsInvertibleEdge (Edge.mk' ((forget q).app _ z.1))) hσe.symm) he)
  refine ⟨⟨⟨Subcomplex.lift ψ (range_le_fibre _ _ _ hψp), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre (toFinPointed q) (NFin.pt 1)).ι, Category.assoc, Subcomplex.lift_ι,
      hψ]
  · rw [pointToAlgebras, ← Category.assoc, Subcomplex.lift_ι, hψa]

end InfinityCat.commutativeModules
