import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.Operators.Pointwise

/-!
# The coCartesian edge of modules over an inert map

Along an inert map of pointed finite sets a module over a commutative algebra pushes forward by
precomposition: the semi-inert maps out of the target are semi-inert out of the source, and the
values there form an edge of modules over the identity of the algebra, which is coCartesian
(compare Lurie, *Higher algebra*, Proposition 3.3.3.18).

## Main definitions and results

* `InfinityCat.SemiInertOver.toStart`
* `InfinityCat.commutativeModules.exists_coCartesian_edge_of_isInert`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace SemiInertOver

/-- The chain that stays at the start of a step. -/
abbrev startChain (σ : ComposableArrows FinPtd.{u} 1) : ComposableArrows FinPtd.{u} 0 :=
  (Functor.const _).obj (σ.obj 0)

variable (σ : ComposableArrows FinPtd.{u} 1)

/-- The map from the start to a position. -/
def fromStart (l : Fin (1 + 1)) : σ.obj 0 ⟶ σ.obj l :=
  σ.map (homOfLE (Fin.zero_le l))

/-- It is compatible with the maps of the chain. -/
theorem fromStart_map {l l' : Fin (1 + 1)} (g : l ⟶ l') :
    fromStart σ l ≫ σ.map g = fromStart σ l' := by
  unfold fromStart
  rw [← σ.map_comp]
  exact congrArg σ.map (Subsingleton.elim _ _)

variable {σ}

/-- Behind an inert step the semi-inert maps over the step are semi-inert out of the start. -/
theorem isSemiInert_fromStart
    (hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (1 + 1))))))
    (a : SemiInertOver σ) : FinPtd.IsSemiInert (fromStart σ a.obj.left ≫ a.obj.hom) := by
  obtain ⟨⟨l, T, m⟩, hm⟩ := a
  have key : ∀ {l l' : Fin (1 + 1)} (g : l ⟶ l'), (l = l' ∨ l = 0 ∧ l' = 1) →
      ∀ {T : FinPtd.{u}} (β : σ.obj l' ⟶ T), FinPtd.IsSemiInert β →
        FinPtd.IsSemiInert (σ.map g ≫ β) := by
    rintro l l' g (rfl | ⟨rfl, rfl⟩) T β hβ
    · rwa [Subsingleton.elim g (𝟙 l), σ.map_id, Category.id_comp]
    · rw [Subsingleton.elim g (homOfLE (Fin.zero_le _))]
      exact hφ.isSemiInert_comp hβ
  refine key _ ?_ m hm
  rcases Fin.eq_zero_or_eq_succ l with h | ⟨j, h⟩
  · exact Or.inl h.symm
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Or.inr ⟨rfl, h⟩

variable (σ) in
/-- The semi-inert maps over an inert step, behind the start. -/
def toStart (hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (1 + 1)))))) :
    SemiInertOver σ ⥤ SemiInertOver (startChain σ) where
  obj a := ⟨{ left := 0, right := a.obj.right, hom := fromStart σ a.obj.left ≫ a.obj.hom },
    isSemiInert_fromStart hφ a⟩
  map {a b} g := ObjectProperty.homMk
    { left := 𝟙 _
      right := g.hom.right
      w := by
        refine (Category.id_comp _).trans ?_
        refine (congrArg (· ≫ b.obj.hom) (fromStart_map σ g.hom.left).symm).trans ?_
        refine (Category.assoc _ _ _).trans
          ((congrArg (fromStart σ a.obj.left ≫ ·) g.hom.w).trans ?_)
        exact (Category.assoc _ _ _).symm }

/-- At the start it changes nothing. -/
theorem reindex_comp_toStart (hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (1 + 1))))))
    (a : SemiInertOver (startChain σ))
    (b : SemiInertOver σ) (hl : b.obj.left = 0) (hr : b.obj.right = a.obj.right)
    (hh : HEq b.obj.hom a.obj.hom) : (toStart σ hφ).obj b = a := by
  obtain ⟨⟨l, T, m⟩, hm⟩ := a
  obtain ⟨⟨l', T', m'⟩, hm'⟩ := b
  change l' = 0 at hl
  change T' = T at hr
  subst hl hr
  obtain rfl : m' = m := eq_of_heq hh
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine ObjectProperty.FullSubcategory.ext (congrArg (Comma.mk _ _) ?_)
  refine (congrArg (· ≫ m') ((congrArg σ.map (Subsingleton.elim _ (𝟙 _))).trans (σ.map_id _))).trans
    (Category.id_comp _)

/-- An arrow between equal maps which is the identity at the targets is degenerate. -/
theorem mk₁_eq_σ {n : ℕ} {τ : ComposableArrows FinPtd.{u} n} {a b : SemiInertOver τ} (g : a ⟶ b)
    (h : b = a) (hr : HEq g.hom.right (𝟙 a.obj.right)) :
    (ComposableArrows.mk₁ g : (nerve (SemiInertOver τ)) _⦋1⦌) =
      (nerve (SemiInertOver τ)).σ 0 (nerveEquiv.symm a) := by
  subst h
  obtain rfl : g = 𝟙 _ :=
    ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (eq_of_heq hr))
  exact (nerve.σ₀_mk₀_eq _).symm

end SemiInertOver

namespace commutativeModules

open SemiInertOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **Inert maps push modules forward by precomposition.** -/
theorem exists_coCartesian_edge_of_isInert [InnerFibration q]
    (σ : ComposableArrows FinPtd.{u} 1)
    (hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (1 + 1))))))
    (x : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌)
    (hx : CommutativeModuleSimplex.chain x.1 = SSet.yonedaEquiv.symm (startChain σ)) :
    ∃ (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
      (he : CommutativeModuleSimplex.chain e.1 = SSet.yonedaEquiv.symm σ),
      (commutativeModulesOver q A : SSet.{u}).δ 1 e = x ∧
      IsCoCartesianEdge (commutativeModulesOver.proj q A) e ∧
      CommutativeModuleSimplex.toNerve e.1 he =
        nerveMap (toStart σ hφ) ≫ CommutativeModuleSimplex.toNerve x.1 hx := by
  let X := CommutativeModuleSimplex.toNerve x.1 hx
  have hX : IsInertPreserving (startChain σ) q X :=
    CommutativeModuleSimplex.isInertPreserving_toNerve x.1 hx
  let G : nerve (SemiInertOver σ) ⟶ C := nerveMap (toStart σ hφ) ≫ X
  have hG : IsInertPreserving σ q G := by
    refine ⟨?_, fun a b g _ hg ↦ ?_⟩
    · rw [Category.assoc, hX.1]
      rfl
    · refine (congrArg (fun w ↦ IsCoCartesianEdge q (X.app (op ⦋1⦌) w))
        (nerveMap_app_mk₁ (toStart σ hφ) g)).mpr ?_
      exact hX.2 ((toStart σ hφ).obj a) ((toStart σ hφ).obj b) ((toStart σ hφ).map g) rfl hg
  let alg : (Δ[1] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ CommutativeModuleSimplex.algebra x.1
  have hnull : ∀ m (z : (nerve (SemiInertOver σ)).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) →
        G.app m z = (algebraPart (σ := σ) alg).app m z := by
    intro m z hz
    let w : ComposableArrows (SemiInertOver (startChain σ)) m.unop.len :=
      (z : ComposableArrows (SemiInertOver σ) m.unop.len) ⋙ toStart σ hφ
    refine (CommutativeModuleSimplex.toNerve_of_isNull x.1 hx w fun t ↦
      FinPtd.IsNull.comp_left (hz t)).trans ?_
    refine congrArg (fun v ↦ (algebraEval q).app m
      ((CommutativeModuleSimplex.algebra x.1).app m v, (SemiInertOver.target σ).app m z)) ?_
    induction m using Opposite.rec with | op k =>
    induction k using SimplexCategory.rec with | _ l =>
    exact SSet.stdSimplex.ext _ _ fun t ↦ Subsingleton.elim (α := Fin 1) _ _
  let e₁ : (commutativeModules q) _⦋1⦌ := CommutativeModuleSimplex.ofNerve alg G hG hnull
  have he₁G : CommutativeModuleSimplex.toNerve e₁ rfl = G :=
    CommutativeModuleSimplex.toNerve_ofNerve _ _ hG hnull
  have hA : (toAlgebras q).app _ e₁ = (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A := by
    refine Eq.trans ?_ (congrArg ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0)
      ((vertex_mem_fibre_iff _ _ _).1 x.2))
    exact (yonedaEquiv_naturality (SimplexCategory.σ 0) (CommutativeModuleSimplex.algebra x.1)).symm
  let e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌ := ⟨e₁, edge_mem_commutativeModulesOver hA⟩
  have hsrc : (commutativeModules q).δ 1 e₁ = x.1 := by
    let τ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
    have hch : CommutativeModuleSimplex.chain x.1 =
        SSet.yonedaEquiv.symm (τ.toOrderHom.monotone.functor ⋙ σ) :=
      hx.trans (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
    refine CommutativeModuleSimplex.eq_of_toNerve_eq (CommutativeModuleSimplex.chain_map e₁ rfl τ)
      hch ?_ ?_
    · change SSet.stdSimplex.map τ ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ _ = _
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ CommutativeModuleSimplex.algebra x.1)
        ((SSet.stdSimplex.{u}.map_comp τ (SimplexCategory.σ 0)).symm.trans
          ((congrArg SSet.stdSimplex.{u}.map (Subsingleton.elim _ (𝟙 _))).trans
            (SSet.stdSimplex.{u}.map_id _)))).trans (Category.id_comp _)
    · refine (CommutativeModuleSimplex.toNerve_map e₁ rfl τ).trans ?_
      rw [he₁G]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      refine congrArg (x.1.map.app m) (Subtype.ext (Prod.ext ?_ ?_))
      · induction m using Opposite.rec with | op k =>
        induction k using SimplexCategory.rec with | _ l =>
        exact SSet.stdSimplex.ext _ _ fun t ↦ Subsingleton.elim (α := Fin 1) _ _
      · have hobj : ∀ (T : FinPtd.{u}) (m : σ.obj 0 ⟶ T), fromStart σ 0 ≫ m = m := fun T m ↦
          (congrArg (· ≫ m) ((congrArg σ.map (Subsingleton.elim _ (𝟙 _))).trans
            (σ.map_id _))).trans (Category.id_comp _)
        refine congrArg (fun Φ ↦ (nerveMap Φ).app m z)
          (a₁ := reindex σ τ.toOrderHom ⋙ toStart σ hφ ⋙ toArrows (startChain σ))
          (a₂ := toArrows (τ.toOrderHom.monotone.functor ⋙ σ)) ?_
        have key : ∀ {c d c' d' : FinPtd.SemiInertArrow.{u}} (f : c ⟶ d) (f' : c' ⟶ d'),
            c = c' → d = d' → HEq f.hom.left f'.hom.left → HEq f.hom.right f'.hom.right →
              HEq f f' := by
          rintro c d c' d' f f' rfl rfl h h'
          exact heq_of_eq (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (eq_of_heq h)
            (eq_of_heq h')))
        refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b g ↦ ?_
        · obtain ⟨⟨l, T, m⟩, hm⟩ := a
          obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk (hobj T m))
        · obtain ⟨⟨l, T, m⟩, hm⟩ := a
          obtain ⟨⟨l', T', m'⟩, hm'⟩ := b
          obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : l' = 0 := Subsingleton.elim (α := Fin 1) _ _
          refine key _ _ (ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk (hobj T m)))
            (ObjectProperty.FullSubcategory.ext (congrArg Arrow.mk (hobj T' m'))) (heq_of_eq ?_)
            HEq.rfl
          exact ((congrArg σ.map (Subsingleton.elim _ (𝟙 _))).trans (σ.map_id _)).symm
  refine ⟨e, rfl, Subtype.ext hsrc, ?_, he₁G⟩
  refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A) ?_
  refine isCoCartesianEdge_proj_of_inert e₁ ?_ fun s h ⟨T, hT⟩ ↦ ?_
  · have hp : (toFinPointed q).app _ e₁ = σ := Equiv.apply_symm_apply _ _
    exact (congrArg NFin.IsInertEdge hp).mpr hφ
  · obtain ⟨z, hz, hv⟩ := CommutativeModuleSimplex.exists_toNerve_eq e₁ (σ := σ) rfl
      ⟨((SSet.stdSimplex.objEquiv.symm (𝟙 (op ⦋1⦌).unop) : (Δ[1] : SSet.{u}).obj (op ⦋1⦌)), s), h⟩
    refine (congrArg (IsCoCartesianEdge q) hv).mpr ?_
    rw [he₁G]
    obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective z
    have ht : Arrow.mk g.hom.right = Arrow.mk (𝟙 (nerveEquiv T)) :=
      ((congrArg (fun w : ComposableArrows FinPtd.{u} 1 ↦ Arrow.mk w.hom)
        ((congrArg (semiInertArrows.target.app _) (congrArg Prod.snd hz)).trans hT)).trans
        (congrArg Arrow.mk ((T : ComposableArrows FinPtd.{u} 0).map_id 0)) :)
    have hE : (nerveMap (toStart σ hφ)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
        (nerve (SemiInertOver (startChain σ))).σ 0
          (nerveEquiv.symm ((toStart σ hφ).obj a)) := by
      obtain ⟨⟨l, T₁, m⟩, hm⟩ := a
      obtain ⟨⟨l', T₂, m'⟩, hm'⟩ := b
      obtain ⟨⟨gl, gr, gw⟩⟩ := g
      obtain ⟨hT₁, hT₂, hh⟩ := (Arrow.mk_eq_mk_iff _ _).1 ht
      change T₁ = _ at hT₁
      change T₂ = _ at hT₂
      subst hT₁ hT₂
      obtain rfl : gr = 𝟙 _ := hh.trans (by simp)
      have hobj : (toStart σ hφ).obj ⟨⟨l', _, m'⟩, hm'⟩ = (toStart σ hφ).obj ⟨⟨l, _, m⟩, hm⟩ := by
        refine ObjectProperty.FullSubcategory.ext (congrArg (Comma.mk _ _) ?_)
        exact ((congrArg (· ≫ m') (fromStart_map σ gl).symm).trans (Category.assoc _ _ _)).trans
          (congrArg (fromStart σ l ≫ ·) (gw.trans (Category.comp_id m)))
      exact (nerveMap_app_mk₁ (toStart σ hφ) _).trans (mk₁_eq_σ _ hobj HEq.rfl)
    refine (congrArg (fun w ↦ IsCoCartesianEdge q (X.app _ w)) hE).mpr ?_
    exact (congrArg (IsCoCartesianEdge q) (SSet.σ_naturality_apply X 0 _)).mpr
      (isCoCartesianEdge_σ ‹InnerFibration q› _)

end commutativeModules

end InfinityCat
