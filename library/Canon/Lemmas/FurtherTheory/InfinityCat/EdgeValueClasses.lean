import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.InfinityCat.ClassifyingEdgeValue
import Canon.Lemmas.InfinityCat.CoreKanComplex

/-!
# Classes of arrows in a classifying diagram

In a simplicial space in which paths at the two ends of an arrow extend to a path of arrows,
every point of a space of arrows is equivalent to one with constant paths.  The classifying
diagram of a quasicategory has this property, and there an endomorphism homotopic to the edge of
an arrow is the edge of an arrow in the same component.

## Main results

* `FurtherTheory.exists_π₀_mk_point_eq`: the first statement.
* `FurtherTheory.exists_lift_ends_classifying`: the lifting property of a classifying diagram.
* `FurtherTheory.exists_point_classifying`: its consequence for spaces of arrows.
* `FurtherTheory.exists_point_of_homMk_eq`: the last statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.NUpleSimplicialSpace InfinityCat
open SSet.Truncated.HomotopyCategory (homMk homMk_id homMk_comp_homMk)

namespace FurtherTheory

/-- When paths at both ends of an arrow always extend to a path of arrows, every point of a
space of arrows is in the component of an arrow with constant paths. -/
theorem exists_π₀_mk_point_eq (Z : SimplicialObject SSet.{u}) [SSet.KanComplex (Z _⦋1⦌)]
    [SSet.KanComplex (Z _⦋0⦌)]
    (hlift : ∀ (a : (Z _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ Z _⦋0⦌),
      intervalVertex 0 ≫ p = SSet.const (edgeSource Z a) →
      intervalVertex 0 ≫ q = SSet.const (edgeTarget Z a) →
      ∃ σ : Δ[1] ⟶ Z _⦋1⦌, intervalVertex 0 ≫ σ = SSet.const a ∧
        σ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = p ∧
        σ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = q)
    {x y : (Z _⦋0⦌) _⦋0⦌} (l : (mapSpace Z x y) _⦋0⦌) :
    ∃ (g : (Z _⦋1⦌) _⦋0⦌) (hs : edgeSource Z g = x) (ht : edgeTarget Z g = y),
      SSet.π₀.mk l = SSet.π₀.mk (mapSpace.point Z g hs ht) := by
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, hl⟩ :=
    mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm l)
  obtain ⟨σ, hσ, hσp, hσq⟩ := hlift a p q hp₀ hq₀
  obtain ⟨g, hg⟩ : ∃ g, intervalVertex 1 ≫ σ = SSet.const g :=
    ⟨_, eq_const_yonedaEquiv _⟩
  have hgx : edgeSource Z g = x := by
    have h := hp₁
    rw [← hσp, ← Category.assoc, hg, SSet.const_comp] at h
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  have hgy : edgeTarget Z g = y := by
    have h := hq₁
    rw [← hσq, ← Category.assoc, hg, SSet.const_comp] at h
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  refine ⟨g, hgx, hgy, ?_⟩
  subst hgx hgy
  rw [(Equiv.eq_symm_apply _).1 hl.symm |>.symm, ← mapSpace.pathEquiv_mk_ofEdge Z a p q]
  have hγ : lift p q = σ ≫ lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    rw [comp_lift, hσp, hσq]
  unfold mapSpace.pathEquiv
  simp only [hγ]
  exact hoPullback.pathEquiv_mk_lift _ σ hσ hg _ _ (mapSpace.ofEdge_comm Z a)
    (mapSpace.ofEdge_comm Z g)

variable {T : SSet.{u}}

/-- The spaces of a classifying diagram of a quasicategory are Kan complexes. -/
theorem kanComplex_classifying [Quasicategory T] (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((classifyingSegalSpace.obj T).obj K) :=
  kanComplex_core_of_innerHorns _

/-- In the classifying diagram of a quasicategory paths at both ends of an arrow extend to a
path of arrows. -/
theorem exists_lift_ends_classifying [Quasicategory T]
    (a : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ (classifyingSegalSpace.obj T).zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p =
      SSet.const (edgeSource (classifyingSegalSpace.obj T).zeroSlice a))
    (hq : intervalVertex 0 ≫ q =
      SSet.const (edgeTarget (classifyingSegalSpace.obj T).zeroSlice a)) :
    ∃ σ : Δ[1] ⟶ (classifyingSegalSpace.obj T).zeroSlice _⦋1⦌,
      intervalVertex 0 ≫ σ = SSet.const a ∧
      σ ≫ (classifyingSegalSpace.obj T).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = p ∧
      σ ≫ (classifyingSegalSpace.obj T).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = q := by
  obtain ⟨g, s, -, -, -, hs, ht, -⟩ := classifyingSegalSpace.exists_path_of_ends a
    ((edgeOfEndpoints p hp (eq_const_yonedaEquiv _)).ofEq (SSet.yonedaEquiv_const _) rfl)
    ((edgeOfEndpoints q hq (eq_const_yonedaEquiv _)).ofEq (SSet.yonedaEquiv_const _) rfl)
  refine ⟨SSet.yonedaEquiv.symm s.edge, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    refine Eq.trans ?_ s.src_eq
    rw [show intervalVertex 0 = (SSet.stdSimplex.{u}.δ (1 : Fin 2)) from
      SSet.stdSimplex.δ_one_eq_const.symm, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hs
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ht

/-- In the classifying diagram of a quasicategory every point of a space of arrows is in the
component of an arrow with constant paths. -/
theorem exists_point_classifying [Quasicategory T]
    {x y : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋0⦌}
    (l : (mapSpace (classifyingSegalSpace.obj T).zeroSlice x y) _⦋0⦌) :
    ∃ (g : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource (classifyingSegalSpace.obj T).zeroSlice g = x)
      (ht : edgeTarget (classifyingSegalSpace.obj T).zeroSlice g = y),
      SSet.π₀.mk l =
        SSet.π₀.mk (mapSpace.point (classifyingSegalSpace.obj T).zeroSlice g hs ht) := by
  have : SSet.KanComplex ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) := kanComplex_classifying _
  have : SSet.KanComplex ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) := kanComplex_classifying _
  exact exists_π₀_mk_point_eq _ exists_lift_ends_classifying l

/-- An endomorphism homotopic to the edge of an arrow is the edge of an arrow between the same
objects and in the same component of the space of arrows. -/
theorem exists_point_of_homMk_eq [Quasicategory T]
    {x y : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋0⦌}
    (g : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource (classifyingSegalSpace.obj T).zeroSlice g = x)
    (ht : edgeTarget (classifyingSegalSpace.obj T).zeroSlice g = y)
    {v w : T _⦋0⦌} (e e' : SSet.Edge v w)
    (he : e.edge = SSet.yonedaEquiv ((homVertexEquiv _ T).symm g.1))
    (h : homMk e.toTruncated = homMk e'.toTruncated) :
    ∃ (g' : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌)
      (hs' : edgeSource (classifyingSegalSpace.obj T).zeroSlice g' = x)
      (ht' : edgeTarget (classifyingSegalSpace.obj T).zeroSlice g' = y),
      e'.edge = SSet.yonedaEquiv ((homVertexEquiv _ T).symm g'.1) ∧
      SSet.π₀.mk (mapSpace.point (classifyingSegalSpace.obj T).zeroSlice g hs ht) =
        SSet.π₀.mk (mapSpace.point (classifyingSegalSpace.obj T).zeroSlice g' hs' ht') := by
  subst hs ht
  let Z := (classifyingSegalSpace.obj T).zeroSlice
  let ev := (InfinityCat.core _).ι ≫
    SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have hv : ev.app (op ⦋0⦌) (edgeSource Z g) = v :=
    (classifyingSegalSpace.evalAt_edgeSource g).trans ((congrArg (T.δ 1) he.symm).trans e.src_eq)
  have hw : ev.app (op ⦋0⦌) (edgeTarget Z g) = w :=
    (classifyingSegalSpace.evalAt_edgeTarget g).trans ((congrArg (T.δ 0) he.symm).trans e.tgt_eq)
  have comm : homMk e.toTruncated ≫ homMk (SSet.Edge.id w).toTruncated =
      homMk (SSet.Edge.id v).toTruncated ≫ homMk e'.toTruncated := by
    rw [show homMk (SSet.Edge.id w).toTruncated = 𝟙 _ from homMk_id (V := (truncation 2).obj T) w,
      show homMk (SSet.Edge.id v).toTruncated = 𝟙 _ from homMk_id (V := (truncation 2).obj T) v,
      Category.comp_id, Category.id_comp, h]
  obtain ⟨z, htop, hright, hleft, hbot⟩ := exists_square_of_homMk_eq e (SSet.Edge.id w)
    (SSet.Edge.id v) e' comm
  let σ : (Z _⦋1⦌) _⦋1⦌ := ⟨SSet.yonedaEquiv (MonoidalClosed.curry z),
    classifyingSegalSpace.curry_mem_core z
      (hleft ▸ ⟨(Edge.InvStruct.invStructId v).ofEq rfl⟩)
      (hright ▸ ⟨(Edge.InvStruct.invStructId w).ofEq rfl⟩)⟩
  have hσ : ∀ (j : Fin 2) (c : (Z _⦋0⦌) _⦋0⦌),
      T.σ 0 (ev.app (op ⦋0⦌) c) =
        z.app _ (unitSquareEdge.{u} j 0 j 1 le_rfl (Fin.zero_le _)).edge →
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋1⦌) σ = (Z _⦋0⦌).σ 0 c := by
    intro j c hc
    refine Subtype.ext (classifyingSegalSpace.evalAt_app_injective ?_)
    refine (classifyingSegalSpace.evalAt_pre_curry z j).trans ?_
    exact hc.symm.trans (σ_naturality_apply _ 0 c).symm
  have h₀ : (Z _⦋1⦌).δ 1 σ = g := Subtype.ext (InfinityCat.ihom_vertex_ext
    ((classifyingSegalSpace.yonedaEquiv_δ_curry z).1.trans (htop.trans he)))
  have hσ₀ := hσ 0 (edgeSource Z g) ((congrArg (T.σ 0) hv).trans hleft.symm)
  have hσ₁ := hσ 1 (edgeTarget Z g) ((congrArg (T.σ 0) hw).trans hright.symm)
  have hs' : edgeSource Z ((Z _⦋1⦌).δ 0 σ) = edgeSource Z g :=
    (δ_naturality_apply _ 0 σ).trans ((congrArg ((Z _⦋0⦌).δ 0) hσ₀).trans
      (SSet.Edge.id (edgeSource Z g)).tgt_eq)
  have ht' : edgeTarget Z ((Z _⦋1⦌).δ 0 σ) = edgeTarget Z g :=
    (δ_naturality_apply _ 0 σ).trans ((congrArg ((Z _⦋0⦌).δ 0) hσ₁).trans
      (SSet.Edge.id (edgeTarget Z g)).tgt_eq)
  refine ⟨_, hs', ht', hbot.symm.trans (classifyingSegalSpace.yonedaEquiv_δ_curry z).2.symm, ?_⟩
  let E : SSet.Edge g ((Z _⦋1⦌).δ 0 σ) := SSet.Edge.mk σ h₀ rfl
  let F : Δ[1] ⟶ Z _⦋1⦌ := SSet.yonedaEquiv.symm E.edge
  have hF : F ≫ lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫
        lift (SSet.const (edgeSource Z g)) (SSet.const (edgeTarget Z g)) := by
    ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd, SSet.comp_const] <;>
      apply SSet.yonedaEquiv.injective <;>
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const_one]
    exacts [hσ₀, hσ₁]
  have hl : ∀ (i : Fin 2) (a : (Z _⦋1⦌) _⦋0⦌) (ha : edgeSource Z a = edgeSource Z g)
      (ha' : edgeTarget Z a = edgeTarget Z g), (Z _⦋1⦌).δ i σ = a →
      (mapSpace Z _ _).δ i ((hoPullback.lift hF).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))) =
        mapSpace.point Z a ha ha' := by
    intro i a ha ha' hi
    refine (δ_naturality_apply _ i _).symm.trans ?_
    refine (congrArg _ (SSet.stdSimplex.yonedaEquiv_δ_comp (𝟙 Δ[1]) i).symm).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [Category.comp_id]
    refine (hoPullback.comp_lift hF _).trans
      (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact hi
  exact SSet.π₀.sound (SSet.Edge.mk _ (hl 1 g rfl rfl h₀) (hl 0 _ hs' ht' rfl))

end FurtherTheory
