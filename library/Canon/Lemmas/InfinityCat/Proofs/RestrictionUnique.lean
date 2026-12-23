import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCone
import Canon.Lemmas.InfinityCat.KanExtension.RightUnique
import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct

/-!
# Restrictions of modules are unique

Two edges of modules over `⟨1⟩` with the same algebras and the same end whose underlying edges
are invertible have equivalent starts in `Mod_A(C)`: their families are right Kan extensions
with the same given values, so there is a homotopy between them with invertible components, and
an edge of modules over an identity with invertible values is invertible (Lurie, *Higher
algebra*, Corollary 3.4.3.4).

## Main results

* `InfinityCat.MarkedPointed.exists_isInvertibleEdge_start`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.KanExtension InfinityCat.commutativeModules

noncomputable section

namespace InfinityCat.MarkedPointed

/-- The chain that stays at `⟨1⟩`. -/
abbrev pointChain (n : ℕ) : ComposableArrows FinPtd.{u} n :=
  (Functor.const _).obj (FinPtd.of 1)

/-- Marked pointed sets with a level, as semi-inert maps over the constant chain. -/
def toPointChain : WithLevel.{u} ⥤ SemiInertOver (pointChain.{u} 1) where
  obj a := ⟨{ left := a.2, right := a.1.right, hom := a.1.hom }, isSemiInert_hom a.1⟩
  map g := ObjectProperty.homMk
    { left := g.2
      right := g.1.right
      w := (Category.id_comp _).trans (Under.w g.1).symm }

/-- Semi-inert maps over the constant chain as marked pointed sets at the level `0`, with their
position as time. -/
def toTimes : SemiInertOver (pointChain.{u} 1) ⥤ WithLevel.{u} × Fin (1 + 1) where
  obj a := ((Under.mk a.obj.hom, 0), a.obj.left)
  map g := Prod.mkHom (Prod.mkHom (Under.homMk g.hom.right
    (g.hom.w.symm.trans (Category.id_comp _))) (𝟙 _)) g.hom.left

/-- Maps over the constant chain at `⟨1⟩` with the same position, target and map agree. -/
theorem semiInertOver_ext {n : ℕ} {a b : SemiInertOver (pointChain.{u} n)}
    (hl : a.obj.left = b.obj.left) (hr : a.obj.right = b.obj.right)
    (hh : HEq a.obj.hom b.obj.hom) : a = b := by
  obtain ⟨⟨l, T, m⟩, hm⟩ := a
  obtain ⟨⟨l', T', m'⟩, hm'⟩ := b
  change l = l' at hl
  change T = T' at hr
  subst hl hr
  cases hh
  rfl

/-- Functors to maps over the constant chain agree when they do on objects and targets. -/
theorem functor_ext {J : Type*} [Category J] {n : ℕ} {Φ Ψ : J ⥤ SemiInertOver (pointChain.{u} n)}
    (ho : ∀ j, Φ.obj j = Ψ.obj j) (hm : ∀ {i j : J} (g : i ⟶ j),
      HEq (Φ.map g).hom.right (Ψ.map g).hom.right) : Φ = Ψ := by
  refine CategoryTheory.Functor.hext ho fun i j g ↦ ?_
  have key : ∀ {a b a' b' : SemiInertOver (pointChain.{u} n)} (f : a ⟶ b) (f' : a' ⟶ b'),
      a = a' → b = b' → HEq f.hom.right f'.hom.right → HEq f f' := by
    rintro a b a' b' f f' rfl rfl h
    exact heq_of_eq (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (eq_of_heq h)))
  exact key _ _ (ho i) (ho j) (hm g)

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The values of an edge of modules over `⟨1⟩` on marked pointed sets with a level. -/
abbrev edgeValues (e : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1)) :
    nerve WithLevel.{u} ⟶ C :=
  nerveMap toPointChain.{u} ≫ CommutativeModuleSimplex.toNerve e he

/-- They lie over the targets and are inert preserving at each level. -/
theorem edgeValues_spec (e : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1)) :
    edgeValues e he ≫ q = levelTarget ∧ IsLevelwiseInert q (𝟙 _) (edgeValues e he) := by
  have hG := CommutativeModuleSimplex.isInertPreserving_toNerve e he
  refine ⟨?_, fun z hz hzi ↦ ?_⟩
  · rw [edgeValues, Category.assoc, hG.1]
    rfl
  · obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective z
    have h := hG.2 (toPointChain.{u}.obj a) (toPointChain.{u}.obj b) (toPointChain.{u}.map g) hz hzi
    refine (congrArg (IsCoCartesianEdge q) (congrArg
      ((CommutativeModuleSimplex.toNerve e he).app (op ⦋1⦌)) ?_)).mpr h
    exact nerveMap_app_mk₁ toPointChain.{u} g

/-- The family of an edge of modules over `⟨1⟩` with invertible underlying edge gives a
restriction. -/
theorem edgeValues_mem_restrictionFamilies (e : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (hi : IsInvertibleEdge (Edge.mk' ((forget q).app _ e))) :
    edgeValues e he ∈ restrictionFamilies q := by
  refine ⟨(edgeValues_spec e he).2, ?_⟩
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' ((forget q).app _ e)) ?_ hi
  refine congrArg (e.map.app _) (Subtype.ext (Prod.ext ?_ ?_))
  · refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    fin_cases t <;> rfl
  · refine (congrArg (semiInertArrows.diagonal.app _)
      ((congrArg SSet.yonedaEquiv he).trans (Equiv.apply_symm_apply _ _))).trans ?_
    exact ComposableArrows.ext₁ rfl rfl rfl

/-- Edges with the same start have the same values at the position `0`, and those with the same
end at the position `1`. -/
theorem toNerve_eq_of_δ_eq (e e' : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (he' : CommutativeModuleSimplex.chain e' = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (h₀ : (commutativeModules q).δ 0 e = (commutativeModules q).δ 0 e') (d : SimplexCategoryᵒᵖ)
    (c : ComposableArrows (SemiInertOver (pointChain.{u} 1)) d.unop.len)
    (hz : ∀ i, (c.obj i).obj.left = 1) :
    (CommutativeModuleSimplex.toNerve e he).app d c =
      (CommutativeModuleSimplex.toNerve e' he').app d c := by
  let τ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0
  let z₀ : ComposableArrows (SemiInertOver (τ.toOrderHom.monotone.functor ⋙ pointChain.{u} 1))
      d.unop.len :=
    { obj := fun i ↦ ⟨{ left := 0, right := (c.obj i).obj.right, hom := (c.obj i).obj.hom },
        (c.obj i).property⟩
      map := fun g ↦ ObjectProperty.homMk
        { left := 𝟙 _
          right := (c.map g).hom.right
          w := (c.map g).hom.w }
      map_id := fun i ↦ ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (congrArg (fun g ↦ g.hom.right) (c.map_id i)))
      map_comp := fun f g ↦ ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (congrArg (fun g ↦ g.hom.right) (c.map_comp f g))) }
  have hz₀ : (nerveMap (SemiInertOver.reindex (pointChain.{u} 1) τ.toOrderHom)).app d z₀ = c :=
    functor_ext (fun i ↦ semiInertOver_ext (hz i).symm rfl HEq.rfl) fun g ↦ HEq.rfl
  have key : ∀ {σ₀ : ComposableArrows FinPtd.{u} 0} (x y : CommutativeModuleSimplex q ⦋0⦌),
      x = y → ∀ (hx : x.chain = SSet.yonedaEquiv.symm σ₀) (hy : y.chain = SSet.yonedaEquiv.symm σ₀)
        (w : (nerve (SemiInertOver σ₀)).obj d),
          (x.toNerve hx).app d w = (y.toNerve hy).app d w := by
    rintro _ x y rfl hx hy w
    rfl
  have r : ∀ (x : (commutativeModules q) _⦋1⦌)
      (hx : CommutativeModuleSimplex.chain x = SSet.yonedaEquiv.symm (pointChain.{u} 1)),
      (CommutativeModuleSimplex.toNerve ((commutativeModules q).map τ.op x)
        (CommutativeModuleSimplex.chain_map x hx τ)).app d z₀ =
          (CommutativeModuleSimplex.toNerve x hx).app d c := fun x hx ↦
    (congrArg (fun φ ↦ φ.app d z₀) (CommutativeModuleSimplex.toNerve_map x hx τ)).trans
      (congrArg ((CommutativeModuleSimplex.toNerve x hx).app d) hz₀)
  exact (r e he).symm.trans ((key _ _ h₀ _ _ z₀).trans (r e' he'))

variable [IsSymmetricMonoidal q]

/-- The values are right Kan extensions from the given part. -/
theorem isRightKanExtension_edgeValues (e : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (hi : IsInvertibleEdge (Edge.mk' ((forget q).app _ e))) :
    IsRightKanExtension q (fun a : WithLevel.{u} ↦ IsGivenPart (op a)) (edgeValues e he) := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  intro b _
  refine (congrArg (fun Φ ↦ NerveCone.IsColimitOver (opFunctor.map q)
    (nerveMap Φ ≫ dual (𝟭 _) (edgeValues e he)))
      (outsideCone_eq_cone (P := fun a : WithLevel.{u} ↦ IsGivenPart (op a)) b)).mp ?_
  exact isColimitOver_outsideCone (edgeValues_mem_restrictionFamilies e he hi)
    (edgeValues_spec e he).1 b

/-- A homotopy of families, constant on the given part, with invertible components. -/
theorem exists_homotopy_edgeValues (e e' : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (he' : CommutativeModuleSimplex.chain e' = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (ha : CommutativeModuleSimplex.algebra e' = CommutativeModuleSimplex.algebra e)
    (h₀ : (commutativeModules q).δ 0 e = (commutativeModules q).δ 0 e')
    (hi : IsInvertibleEdge (Edge.mk' ((forget q).app _ e)))
    (hi' : IsInvertibleEdge (Edge.mk' ((forget q).app _ e'))) :
    ∃ Φ : nerve (WithLevel.{u} × Fin (1 + 1)) ⟶ C,
      Φ ≫ q = nerveMap (CategoryTheory.Prod.fst WithLevel.{u} (Fin (1 + 1))) ≫ levelTarget ∧
        (∀ d x, x ∈ (within (fun a : WithLevel.{u} ↦ IsGivenPart (op a)) 1).obj d →
          Φ.app d x = (edgeValues e he).app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)) ∧
        (∀ d y, Φ.app d ((slice _ 0).app d y) = (edgeValues e he).app d y) ∧
        (∀ d y, Φ.app d ((slice _ 1).app d y) = (edgeValues e' he').app d y) ∧
        ∀ a, Nonempty (Edge.mk' (Φ.app _
          (timeEdge a (Fin.zero_le (1 : Fin (1 + 1)))))).InvStruct := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  let P : WithLevel.{u} → Prop := fun a ↦ IsGivenPart (op a)
  let F := edgeValues e he
  let F' := edgeValues e' he'
  have hFv : F ≫ q = levelTarget := (edgeValues_spec e he).1
  have hF'v : F' ≫ q = levelTarget := (edgeValues_spec e' he').1
  have hK : IsRightKanExtension q P F := isRightKanExtension_edgeValues e he hi
  have hK' : IsRightKanExtension q P F' := isRightKanExtension_edgeValues e' he' hi'
  have heq : ∀ d (z : (nerve WithLevel.{u}).obj d),
      (∀ i, P ((z : ComposableArrows WithLevel.{u} d.unop.len).obj i)) →
        F.app d z = F'.app d z := fun d z hz ↦ by
    let c : ComposableArrows (SemiInertOver (pointChain.{u} 1)) d.unop.len :=
      (z : ComposableArrows WithLevel.{u} d.unop.len) ⋙ toPointChain.{u}
    rcases level_eq_one_or_isNull (z : ComposableArrows WithLevel.{u} d.unop.len) hz with h | h
    · exact toNerve_eq_of_δ_eq e e' he he' h₀ d c h
    · exact ((CommutativeModuleSimplex.toNerve_of_isNull e he c h).trans (congrArg
        (fun a ↦ (SemiInertOver.algebraPart (σ := pointChain.{u} 1) a).app d c) ha.symm)).trans
        (CommutativeModuleSimplex.toNerve_of_isNull e' he' c h).symm
  obtain ⟨Φ, hΦv, hΦP, hΦ₀, hΦ₁⟩ := exists_homotopy_times hFv hF'v hK' heq
  obtain ⟨Φ', hΦ'v, hΦ'P, hΦ'₀, hΦ'₁⟩ := exists_homotopy_times hF'v hFv hK
    fun d z h ↦ (heq d z h).symm
  refine ⟨Φ, hΦv, hΦP, hΦ₀, hΦ₁, fun a ↦ ?_⟩
  obtain ⟨z, hz₂, hz₀, hz₁⟩ := exists_triangle hFv hK Φ Φ' hΦv hΦ'v hΦP
    (fun d y h ↦ (hΦ'P d y h).trans (heq d _ fun i ↦ h i).symm) hΦ₀ hΦ₁ hΦ'₀ hΦ'₁ a
  obtain ⟨z', hz'₂, hz'₀, hz'₁⟩ := exists_triangle hF'v hK' Φ' Φ hΦ'v hΦv hΦ'P
    (fun d y h ↦ (hΦP d y h).trans (heq d _ fun i ↦ h i)) hΦ'₀ hΦ'₁ hΦ₀ hΦ₁ a
  have hsrc : ∀ (Θ : nerve (WithLevel.{u} × Fin (1 + 1)) ⟶ C) (ε : Fin 2)
      (G : nerve WithLevel.{u} ⟶ C), (∀ d y, Θ.app d ((slice _ ε).app d y) = G.app d y) →
      C.δ (Fin.rev ε) (Θ.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1))))) =
        G.app (op ⦋0⦌) (nerveEquiv.symm a) := fun Θ ε G h ↦ by
    rw [← SSet.δ_naturality_apply]
    refine (congrArg (Θ.app _) ?_).trans (h _ _)
    fin_cases ε <;> exact ComposableArrows.ext₀ rfl
  let e₁ : Edge (F.app _ (nerveEquiv.symm a)) (F'.app _ (nerveEquiv.symm a)) :=
    Edge.mk (Φ.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1))))) (hsrc Φ 0 F hΦ₀)
      (hsrc Φ 1 F' hΦ₁)
  let e₂ : Edge (F'.app _ (nerveEquiv.symm a)) (F.app _ (nerveEquiv.symm a)) :=
    Edge.mk (Φ'.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1))))) (hsrc Φ' 0 F' hΦ'₀)
      (hsrc Φ' 1 F hΦ'₁)
  have I : e₁.InvStruct :=
    { inv := e₂
      homInvId := Edge.CompStruct.mk z hz₂ hz₀ hz₁
      invHomId := Edge.CompStruct.mk z' hz'₂ hz'₀ hz'₁ }
  exact ⟨I.ofEq rfl⟩

/-- A chain at one time is in the slice, on edges. -/
theorem toTimes_edge_eq {a b : SemiInertOver (pointChain.{u} 1)} (g : a ⟶ b)
    (hab : a.obj.left = b.obj.left) :
    (nerveMap toTimes.{u}).app (op ⦋1⦌) (nerve.edgeMk g).edge =
      (slice WithLevel.{u} a.obj.left).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (toTimes.{u}.map g).1) := by
  refine (eq_slice (t := a.obj.left) fun i ↦ ?_).trans (congrArg
    ((slice WithLevel.{u} a.obj.left).app (op ⦋1⦌)) ?_)
  · fin_cases i
    · rfl
    · exact hab.symm
  · exact (congrArg ((nerveMap (CategoryTheory.Prod.fst _ _)).app (op ⦋1⦌))
      (nerveMap_app_mk₁ toTimes.{u} g)).trans (nerveMap_app_mk₁ _ _)

/-- An arrow over the constant chain from the position `0` to `1` which is the identity at the
targets is the edge between the times at its start. -/
theorem toTimes_edge_eq_timeEdge {a b : SemiInertOver (pointChain.{u} 1)} (g : a ⟶ b)
    (ha : a.obj.left = 0) (hb : b.obj.left = 1) {T : FinPtd.{u}}
    (ht : Arrow.mk g.hom.right = Arrow.mk (𝟙 T)) :
    (nerveMap toTimes.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      timeEdge ((Under.mk a.obj.hom, (0 : Fin (1 + 1))) : WithLevel.{u})
        (Fin.zero_le (1 : Fin (1 + 1))) := by
  obtain ⟨⟨l, T₁, m⟩, hm⟩ := a
  obtain ⟨⟨l', T₂, m'⟩, hm'⟩ := b
  obtain ⟨⟨gl, gr, gw⟩⟩ := g
  change l = 0 at ha
  change l' = 1 at hb
  subst ha hb
  obtain ⟨hT₁, hT₂, hh⟩ := (Arrow.mk_eq_mk_iff _ _).1 ht
  change T₁ = T at hT₁
  change T₂ = T at hT₂
  subst hT₁ hT₂
  obtain rfl : gr = 𝟙 _ := hh.trans (by simp)
  obtain rfl : m' = m := ((Category.id_comp m').symm.trans gw).trans (Category.comp_id m)
  exact nerveMap_app_mk₁ toTimes.{u} _

omit [IsSymmetricMonoidal q] in
/-- A homotopy of families, constant on the given part, as an edge of modules. -/
theorem exists_edge_of_homotopy [InnerFibration q] (e : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (e' : (commutativeModules q) _⦋1⦌)
    (he' : CommutativeModuleSimplex.chain e' = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (Φ : nerve (WithLevel.{u} × Fin (1 + 1)) ⟶ C)
    (hΦv : Φ ≫ q = nerveMap (CategoryTheory.Prod.fst WithLevel.{u} (Fin (1 + 1))) ≫ levelTarget)
    (hΦP : ∀ d x, x ∈ (within (fun a : WithLevel.{u} ↦ IsGivenPart (op a)) 1).obj d →
      Φ.app d x = (edgeValues e he).app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x))
    (hΦ₀ : ∀ d y, Φ.app d ((slice _ 0).app d y) = (edgeValues e he).app d y)
    (hΦ₁ : ∀ d y, Φ.app d ((slice _ 1).app d y) = (edgeValues e' he').app d y) :
    ∃ (c : (commutativeModules q) _⦋1⦌)
      (hc : CommutativeModuleSimplex.chain c = SSet.yonedaEquiv.symm (pointChain.{u} 1)),
      CommutativeModuleSimplex.algebra c = CommutativeModuleSimplex.algebra
        ((commutativeModules q).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op e) ∧
      CommutativeModuleSimplex.toNerve c hc = nerveMap toTimes.{u} ≫ Φ := by
  let τ₀ : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0
  let d₀ : (commutativeModules q) _⦋1⦌ := (commutativeModules q).map τ₀.op e
  let Gc : nerve (SemiInertOver (pointChain.{u} 1)) ⟶ C := nerveMap toTimes.{u} ≫ Φ
  have hGc : SemiInertOver.IsInertPreserving (pointChain.{u} 1) q Gc := by
    refine ⟨?_, fun a b g hab hg ↦ ?_⟩
    · rw [Category.assoc, hΦv]
      rfl
    · refine (congrArg (fun w ↦ IsCoCartesianEdge q (Φ.app (op ⦋1⦌) w))
        (toTimes_edge_eq g hab)).mpr ?_
      have hl : a.obj.left = 0 ∨ a.obj.left = 1 := by
        rcases Fin.eq_zero_or_eq_succ a.obj.left with h | ⟨j, h⟩
        · exact Or.inl h
        · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact Or.inr h
      rcases hl with h | h <;> rw [h]
      · exact (congrArg (IsCoCartesianEdge q) (hΦ₀ _ _)).mpr ((edgeValues_spec e he).2 _ rfl hg)
      · exact (congrArg (IsCoCartesianEdge q) (hΦ₁ _ _)).mpr ((edgeValues_spec e' he').2 _ rfl hg)
  have hnull : ∀ m (z : (nerve (SemiInertOver (pointChain.{u} 1))).obj m),
      (∀ t, SemiInertOver.IsNull ((z : ComposableArrows (SemiInertOver (pointChain.{u} 1))
        m.unop.len).obj t)) →
        Gc.app m z = (SemiInertOver.algebraPart (σ := pointChain.{u} 1)
          (CommutativeModuleSimplex.algebra d₀)).app m z := by
    intro m z hz
    let w : ComposableArrows (WithLevel.{u} × Fin (1 + 1)) m.unop.len :=
      (z : ComposableArrows (SemiInertOver (pointChain.{u} 1)) m.unop.len) ⋙ toTimes.{u}
    refine (hΦP m w fun i ↦ Or.inr (hz i :)).trans ?_
    let c' : ComposableArrows (SemiInertOver (pointChain.{u} 1)) m.unop.len :=
      (w ⋙ CategoryTheory.Prod.fst _ _) ⋙ toPointChain.{u}
    refine (CommutativeModuleSimplex.toNerve_of_isNull e he c' hz).trans ?_
    refine congrArg (fun v ↦ (algebraEval q).app m ((CommutativeModuleSimplex.algebra e).app m v,
      (SemiInertOver.target _).app m z)) ?_
    induction m using Opposite.rec with | op k =>
    induction k using SimplexCategory.rec with | _ l =>
    exact SSet.stdSimplex.ext _ _ fun t ↦ rfl
  exact ⟨CommutativeModuleSimplex.ofNerve (CommutativeModuleSimplex.algebra d₀) Gc hGc hnull, rfl,
    rfl, CommutativeModuleSimplex.toNerve_ofNerve _ _ hGc hnull⟩

omit [IsSymmetricMonoidal q] in
/-- The ends of such an edge. -/
theorem δ_eq_of_homotopy (c f : (commutativeModules q) _⦋1⦌)
    (hc : CommutativeModuleSimplex.chain c = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (hf : CommutativeModuleSimplex.chain f = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (Φ : nerve (WithLevel.{u} × Fin (1 + 1)) ⟶ C) (ε : Fin 2)
    (hcG : CommutativeModuleSimplex.toNerve c hc = nerveMap toTimes.{u} ≫ Φ)
    (hΦf : ∀ d y, Φ.app d ((slice _ ε).app d y) = (edgeValues f hf).app d y)
    (halg : (toAlgebras q).app _ ((commutativeModules q).δ ε.rev c) =
      (toAlgebras q).app _ ((commutativeModules q).δ 1 f)) :
    (commutativeModules q).δ ε.rev c = (commutativeModules q).δ 1 f := by
  let τ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ ε.rev
  refine CommutativeModuleSimplex.eq_of_toNerve_eq (CommutativeModuleSimplex.chain_map c hc τ)
    (CommutativeModuleSimplex.chain_map f hf (SimplexCategory.δ 1))
    (SSet.yonedaEquiv.injective halg) ?_
  refine (CommutativeModuleSimplex.toNerve_map c hc τ).trans
    (Eq.trans ?_ (CommutativeModuleSimplex.toNerve_map f hf (SimplexCategory.δ 1)).symm)
  rw [hcG]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let w : ComposableArrows WithLevel.{u} m.unop.len :=
    (z : ComposableArrows (SemiInertOver (pointChain.{u} 0)) m.unop.len) ⋙
      SemiInertOver.reindex (pointChain.{u} 1) τ.toOrderHom ⋙ toTimes.{u} ⋙
        CategoryTheory.Prod.fst _ _
  refine Eq.trans (congrArg (Φ.app m) (a₂ := (slice _ ε).app m w) ?_) ((hΦf m w).trans ?_)
  · refine chain_ext (fun i ↦ ?_) fun _ _ _ ↦ rfl
    have key : ∀ l : Fin (0 + 1), (SimplexCategory.δ ε.rev).toOrderHom l = ε := fun l ↦ by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      fin_cases ε <;> rfl
    exact key _
  · refine congrArg ((CommutativeModuleSimplex.toNerve f hf).app m) ?_
    refine functor_ext (fun i ↦ semiInertOver_ext ?_ rfl HEq.rfl) fun g ↦ HEq.rfl
    have key : ∀ l : Fin (0 + 1), (0 : Fin (1 + 1)) = (SimplexCategory.δ 1).toOrderHom l :=
      fun l ↦ by
        obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    exact key _

/-- **Restrictions are unique.** -/
theorem exists_isInvertibleEdge_start {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    (e e' : (commutativeModules q) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (he' : CommutativeModuleSimplex.chain e' = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (ha : CommutativeModuleSimplex.algebra e' = CommutativeModuleSimplex.algebra e)
    (h₀ : (commutativeModules q).δ 0 e = (commutativeModules q).δ 0 e')
    (hi : IsInvertibleEdge (Edge.mk' ((forget q).app _ e)))
    (hi' : IsInvertibleEdge (Edge.mk' ((forget q).app _ e')))
    (x x' : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)
    (hx : x.1.1 = (commutativeModules q).δ 1 e) (hx' : x'.1.1 = (commutativeModules q).δ 1 e') :
    ∃ v : Edge x x', IsInvertibleEdge v := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  obtain ⟨Φ, hΦv, hΦP, hΦ₀, hΦ₁, hcomp⟩ := exists_homotopy_edgeValues e e' he he' ha h₀ hi hi'
  obtain ⟨c, hcc, hcalg, hcG⟩ := exists_edge_of_homotopy e he e' he' Φ hΦv hΦP hΦ₀ hΦ₁
  let S : SSet.{u} := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
  have hA : (toAlgebras q).app _ ((commutativeModules q).δ 1 e) = A :=
    (congrArg ((toAlgebras q).app _) hx).symm.trans ((vertex_mem_fibre_iff _ _ _).1 x.1.2)
  have hA' : (toAlgebras q).app _ ((commutativeModules q).δ 1 e') = A :=
    (congrArg ((toAlgebras q).app _) hx').symm.trans ((vertex_mem_fibre_iff _ _ _).1 x'.1.2)
  have hca : (toAlgebras q).app _ c = S.σ 0 A := by
    refine (congrArg SSet.yonedaEquiv hcalg).trans ?_
    rw [← hA, ← SSet.σ_naturality_apply]
    refine congrArg ((toAlgebras q).app _) (Eq.trans ?_
      (CategoryTheory.Functor.map_comp_apply (commutativeModules q) (SimplexCategory.δ 1).op
        (SimplexCategory.σ 0).op e))
    exact congrArg (fun β ↦ (commutativeModules q).map β e)
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ by fin_cases i <;> rfl))))
  have hcp : (toFinPointed q).app _ c = pointChain.{u} 1 :=
    (congrArg SSet.yonedaEquiv hcc).trans (Equiv.apply_symm_apply _ _)
  have hc₁ : (commutativeModules q).δ 1 c = x.1.1 := (δ_eq_of_homotopy c e hcc he Φ 0 hcG hΦ₀ (by
    rw [hA, δ_naturality_apply, hca]
    exact δ_comp_σ_succ_apply (0 : Fin 1) A)).trans hx.symm
  have hc₀ : (commutativeModules q).δ 0 c = x'.1.1 :=
    (δ_eq_of_homotopy c e' hcc he' Φ 1 hcG hΦ₁ (by
      rw [hA', δ_naturality_apply, hca]
      exact δ_comp_σ_self_apply (0 : Fin 1) A)).trans hx'.symm
  let c' : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌ := ⟨c, edge_mem_commutativeModulesOver hca⟩
  have hc'p : (commutativeModulesOver.proj q A).app _ c' = NFin.{u}.σ 0 (NFin.pt 1) :=
    hcp.trans (ComposableArrows.ext₁ rfl rfl rfl)
  let v : Edge x x' := Edge.mk
    ⟨c', (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hc'p.symm⟩⟩
    (Subtype.ext (Subtype.ext hc₁)) (Subtype.ext (Subtype.ext hc₀))
  have hco : IsCoCartesianEdge (commutativeModulesOver.proj q A) v.edge.1 := by
    refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A) ?_
    refine isCoCartesianEdge_proj_of_inert c ?_ fun s h ⟨T, hT⟩ ↦ ?_
    · exact (congrArg NFin.IsInertEdge hcp).mpr fun i ↦ ⟨i, rfl, fun j hj ↦ Option.some.inj hj⟩
    · obtain ⟨z, hz, hv⟩ := CommutativeModuleSimplex.exists_toNerve_eq c (σ := pointChain.{u} 1)
        hcc ⟨((stdSimplex.objEquiv.symm (𝟙 (op ⦋1⦌).unop) : (Δ[1] : SSet.{u}).obj (op ⦋1⦌)), s), h⟩
      refine (congrArg (IsCoCartesianEdge q) hv).mpr ?_
      rw [hcG]
      obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective z
      have h₁ := (congrArg (semiInertArrows.target.app _) (congrArg Prod.snd hz)).trans hT
      refine (congrArg (fun w ↦ IsCoCartesianEdge q (Φ.app _ w)) (toTimes_edge_eq_timeEdge g
        (congrArg (fun t ↦ SSet.stdSimplex.asOrderHom t 0) (congrArg Prod.fst hz))
        (congrArg (fun t ↦ SSet.stdSimplex.asOrderHom t 1) (congrArg Prod.fst hz))
        (T := nerveEquiv T)
        ((congrArg (fun w : ComposableArrows FinPtd.{u} 1 ↦ Arrow.mk w.hom) h₁).trans
          (congrArg Arrow.mk ((T : ComposableArrows FinPtd.{u} 0).map_id 0)) :))).mpr ?_
      exact isCoCartesianEdge_of_invStruct q (hcomp _)
  have : InnerFibration (commutativeModulesOver.proj q A) :=
    ⟨MorphismProperty.of_isPullback (commutativeModulesOver.isPullback_proj q A)
      (innerFibration_proj q).mem⟩
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre v hco
  exact ⟨v, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat.MarkedPointed
