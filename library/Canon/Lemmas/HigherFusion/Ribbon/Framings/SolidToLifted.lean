import Canon.Lemmas.HigherCat.DeformationEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.Framings.BentFramings
import Canon.Lemmas.HigherFusion.Ribbon.Framings.ChainFramings
import Canon.Lemmas.HigherFusion.Ribbon.Framings.WallDataFamilies
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceTime

/-!
# Solid framings and lifts of the tangent functor

A solid framing of a constructible bundle gives a lift of its tangent functor to the vector spaces
with an injection to `ℝ³`.  Such a lift is a framing of the strata: at the walls it says nothing
about the normal directions.  Wall data deform it to a solid framing, along a straight segment, and
wall data over the boundary of a simplex extend to the simplex.  So the constructible bundles with
solid framings and those with lifts are weakly equivalent.

## Main definitions

* `HigherFusion.WalledBundle.wallChains`: the bundles with lifts and wall data.

## Main results

* `HigherFusion.WalledBundle.rlp_monomorphisms_wallToLifted`: wall data exist.
* `HigherFusion.isWeakEquivalence_solidToLifted`
-/

open CategoryTheory Set HigherCat HigherBord
open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion

open ConstructibleBundle (isSmooth_pullParam)
open ParameterSpace (cube simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)

namespace WalledBundle

variable {P Q R : ParameterSpace} {l n q : ℕ}

/-- A chain of isomorphisms with lifts of the tangent functors, and wall data for the lift of its
first bundle. -/
structure WallChain (P : ParameterSpace) (q n : ℕ) where
  /-- The chain with its lifts. -/
  chain : LiftedChain P q n
  /-- The linear maps of the tangent spaces. -/
  map : ∀ j : Fin (n + 1), (P.prod (cube j)).Points ((chain.chain.bundle 0).unzip j).dim ×
    (Fin ((chain.chain.bundle 0).unzip j).dim → ℝ) → Fin 3 → ℝ
  /-- The matrices that are projections on the walls. -/
  proj : ∀ j : Fin (n + 1), (P.prod (cube j)).Points ((chain.chain.bundle 0).unzip j).dim →
    Matrix (Fin 3) (Fin 3) ℝ
  /-- The functions that vanish on the walls. -/
  dist : ∀ j : Fin (n + 1), (P.prod (cube j)).Points ((chain.chain.bundle 0).unzip j).dim → ℝ
  isWallData : IsWallData (chain.framing.framing 0) univ map proj dist
  isTangentMap : ∀ j, ((chain.chain.bundle 0).unzip j).IsTangentMap (map j)
  eq_zero : ∀ j, ∀ w ∉ ((chain.chain.bundle 0).unzip j).space, proj j w = 0 ∧ dist j w = 0

namespace WallChain

/-- The chain over the parameters `P` given by one over `Q`. -/
def pull (c : WallChain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : WallChain P q n where
  chain := c.chain.pull g hg
  map j x := c.map j ((x.1.1, g x.1.2.1, x.1.2.2), x.2)
  proj j w := c.proj j (w.1, g w.2.1, w.2.2)
  dist j w := c.dist j (w.1, g w.2.1, w.2.2)
  isWallData := c.isWallData.pull hg
  isTangentMap j := (c.isTangentMap j).pull (isSmooth_pullParam hg j)
  eq_zero j _ hw := c.eq_zero j _ hw

/-- Chains pull back along equal maps to equal chains. -/
theorem pull_congr (c : WallChain Q q n) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

/-- Equal wall data give equal chains. -/
theorem mk_congr {c : LiftedChain P q n} {E S h E' S' h'} {H₁ H₂ H₃ H₁' H₂' H₃'} (hE : E = E')
    (hS : S = S') (hh : h = h') :
    WallChain.mk c E S h H₁ H₂ H₃ = ⟨c, E', S', h', H₁', H₂', H₃'⟩ := by
  subst hE hS hh
  rfl

/-- The wall data are determined by the chain, also if it is pulled back in two steps. -/
theorem eq_of_pull_eq (c : LiftedChain R q n) {f : Q.Point → R.Point} {g : P.Point → Q.Point}
    {k : P.Point → R.Point} (e : f ∘ g = k) {hf : IsSmooth f} {hg : IsSmooth g} {hk : IsSmooth k}
    {E S h E' S' h'} {H₁ H₂ H₃ H₁' H₂' H₃'}
    (H : (WallChain.mk (c.pull f hf) E S h H₁ H₂ H₃).pull g hg =
      ⟨c.pull k hk, E', S', h', H₁', H₂', H₃'⟩) :
    (fun j x => E j ((x.1.1, g x.1.2.1, x.1.2.2), x.2)) = E' ∧
      (fun j w => S j (w.1, g w.2.1, w.2.2)) = S' ∧
        (fun j w => h j (w.1, g w.2.1, w.2.2)) = h' := by
  subst e
  obtain ⟨-, h₁, h₂, h₃⟩ := WallChain.mk.inj H
  exact ⟨eq_of_heq h₁, eq_of_heq h₂, eq_of_heq h₃⟩

end WallChain

/-- The simplicial set of the chains of `a` isomorphisms of families over simplices of constructible
bundles over the `n`-simplex, with lifts of their tangent functors and with wall data. -/
def wallChains (a n : ℕ) : SSet.{0} where
  obj L := WallChain (simplex L.unop.len) a n
  map α := TypeCat.ofHom fun c => c.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
  map_id L := by
    ext c : 3
    exact c.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _)
  map_comp α β := by
    ext c : 3
    exact c.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _))

/-- The map that forgets the wall data. -/
def wallToLifted (a n : ℕ) : wallChains a n ⟶ liftedChains a n where
  app _ := TypeCat.ofHom WallChain.chain
  naturality _ _ _ := rfl

/-- **Every chain with lifts has wall data**, also with given ones over the boundary. -/
theorem rlp_monomorphisms_wallToLifted (a n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (wallToLifted a n) := by
  refine FaceRetraction.rlp_monomorphisms_of_extension fun l y x hx hxx => ?_
  have hx' (α : FaceRetraction l) : ∃ E S h H₁ H₂ H₃, x α =
      ⟨LiftedChain.pull y (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _), E, S, h, H₁, H₂,
        H₃⟩ := by
    have h : (x α).chain = LiftedChain.pull y (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _) :=
      hx α
    rw [← h]
    exact ⟨_, _, _, _, _, _, rfl⟩
  choose E S h H₁ H₂ H₃ hxα using hx'
  obtain ⟨E', S', h', H₁', H₂', H₃', H⟩ := exists_isWallData_of_faceRetraction
    (B := y.chain.bundle 0) (φ := y.framing.framing 0) H₁ H₂ H₃ fun α γ e => by
      have h : (x α).pull (simplexMap γ.1.toOrderHom) (isSmooth_simplexMap _) = x γ := hxx α γ e
      rw [hxα α, hxα γ] at h
      have e' : γ.1.toOrderHom = α.1.toOrderHom.comp γ.1.toOrderHom :=
        congrArg SimplexCategory.Hom.toOrderHom e.symm
      exact WallChain.eq_of_pull_eq y
        ((simplexMap_comp α.1.toOrderHom γ.1.toOrderHom).symm.trans (congrArg simplexMap e'.symm)) h
  refine ⟨⟨y, E', S', h', H₁', H₂', H₃'⟩, rfl, fun α => .trans ?_ (hxα α).symm⟩
  exact WallChain.mk_congr (H α).1 (H α).2.1 (H α).2.2

/-- The segment between two framings is natural in the parameters. -/
theorem segment_comap {B : WalledBundle Q n} {φ ψ : B.frames.Framing 3} (h : IsJoined φ ψ)
    {g : P.Point → Q.Point} (hg : IsSmooth g) (t : C(Q.Point, I))
    {ψ' : (B.pull g hg).frames.Framing 3} (h' : IsJoined (φ.comap (B.pullFrames hg)) ψ')
    (e : ψ' = ψ.comap (B.pullFrames hg)) : (segment h t).comap (B.pullFrames hg) =
      segment h' (t.comp ⟨g, hg.continuous⟩) := by
  subst e
  rfl

/-- The framing of a chain is given by that of the first bundle. -/
theorem Chain.Framing.ofZero_framing {c : Chain P q n} (φ : c.Framing) :
    .ofZero c (φ.framing 0) = φ :=
  Chain.Framing.ext (funext fun a => φ.comap_isoFrames a 0)

/-- The lifts of a chain with the solid framing given by one of the first bundle. -/
theorem SolidChain.toLifted_ofZero {c : Chain P q n} (F : (c.bundle 0).SolidFraming)
    (h : ∀ a, (c.bundle a).HasConstructibleLinks) :
    (SolidChain.mk c (.ofZero c F) h).toLifted = ⟨c, .ofZero c F.toFraming, h⟩ :=
  congrArg (fun φ => LiftedChain.mk c φ h)
    (Chain.Framing.ext (funext fun a => Chain.SolidFraming.toFraming_ofZero c F a))

/-- Solidly framed chains with the same lifts are equal. -/
theorem SolidChain.toLifted_injective :
    Function.Injective (SolidChain.toLifted (P := P) (q := q) (n := n)) := by
  rintro ⟨c, φ, hc⟩ ⟨c', φ', hc'⟩ h
  obtain ⟨h₁, h₂⟩ := LiftedChain.mk.inj h
  obtain rfl : c = c' := h₁
  obtain rfl : φ = φ' := Chain.SolidFraming.ext (funext fun a =>
    SolidFraming.toFraming_injective (congrFun (congrArg Chain.Framing.framing (eq_of_heq h₂)) a))
  rfl

namespace WallChain

/-- The wall data bend the lift of the first bundle. -/
theorem isBend (c : WallChain P q n) : IsBend (c.chain.framing.framing 0)
    (fun j x => singularPart (c.proj j x.1) *ᵥ c.map j x) fun z => c.dist z.1 z.2.1 :=
  c.isWallData.isBend fun j => (c.isTangentMap j).eq_zero

/-- The solid framing of the first bundle to which the wall data bend its lift. -/
def bent (c : WallChain P q n) : (c.chain.chain.bundle 0).SolidFraming :=
  c.isBend.exists_isBent.choose

theorem isBent_bent (c : WallChain P q n) : IsBent (c.chain.framing.framing 0)
    (fun j x => singularPart (c.proj j x.1) *ᵥ c.map j x) (fun z => c.dist z.1 z.2.1) c.bent :=
  c.isBend.exists_isBent.choose_spec

/-- The bent solid framings are natural in the parameters. -/
theorem toFraming_bent_pull (c : WallChain Q q n) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (c.pull g hg).bent.toFraming =
      c.bent.toFraming.comap ((c.chain.chain.bundle 0).pullFrames hg) := by
  have h : (c.bent.pull g hg).toFraming = (c.pull g hg).bent.toFraming :=
    IsBent.toFraming_eq (c.pull g hg).isBend (fun y hy D hD u => c.isBent_bent
      (((c.chain.chain.bundle 0).pullFrames hg).map _ y) hy D hD u) (c.pull g hg).isBent_bent
  refine h.symm.trans (VectInj.FrameSpace.Framing.ext fun m y => Subtype.ext
    (ContinuousLinearMap.ext fun v => ?_))
  exact ((c.bent.pull g hg).toFraming_apply y v).trans
    (c.bent.toFraming_apply (((c.chain.chain.bundle 0).pullFrames hg).map m y) v).symm

/-- The chain with the lifts that are reached at the time `t` on the way to solid framings. -/
def segment (c : WallChain P q n) (t : C(P.Point, I)) : LiftedChain P q n where
  chain := c.chain.chain
  framing := .ofZero _ (WalledBundle.segment (IsBent.isJoined c.isBend c.isBent_bent) t)
  hasConstructibleLinks := c.chain.hasConstructibleLinks

/-- At the time `0` this is the given chain. -/
theorem segment_zero (c : WallChain P q n) : c.segment 0 = c.chain :=
  congrArg (fun φ => LiftedChain.mk c.chain.chain φ c.chain.hasConstructibleLinks)
    ((congrArg (Chain.Framing.ofZero _) (WalledBundle.segment_zero _)).trans
      c.chain.framing.ofZero_framing)

/-- At the time `1` the lifts are given by solid framings. -/
theorem segment_one (c : WallChain P q n) : ∃ d : SolidChain P q n, d.toLifted = c.segment 1 :=
  ⟨_, (SolidChain.toLifted_ofZero c.bent c.chain.hasConstructibleLinks).trans
    (congrArg (fun φ => LiftedChain.mk c.chain.chain (.ofZero _ φ) c.chain.hasConstructibleLinks)
      (WalledBundle.segment_one _).symm)⟩

/-- Lifts given by solid framings remain so. -/
theorem exists_toLifted_eq_segment (c : WallChain P q n) {d : SolidChain P q n}
    (h : d.toLifted = c.chain) (t : C(P.Point, I)) :
    ∃ d' : SolidChain P q n, d'.toLifted = c.segment t := by
  obtain ⟨c, E, S, f, H₁, H₂, H₃⟩ := c
  obtain rfl : d.toLifted = c := h
  let c : WallChain P q n := ⟨d.toLifted, E, S, f, H₁, H₂, H₃⟩
  have hJ : IsJoined (d.framing.framing 0).toFraming c.bent.toFraming :=
    IsBent.isJoined c.isBend c.isBent_bent
  exact ⟨_, (SolidChain.toLifted_ofZero (SolidFraming.segment hJ t) d.hasConstructibleLinks).trans
    (congrArg (fun φ => LiftedChain.mk d.chain (.ofZero _ φ) d.hasConstructibleLinks)
      (SolidFraming.toFraming_segment hJ t))⟩

/-- The chains on the way to solid framings are natural in the parameters. -/
theorem segment_pull (c : WallChain Q q n) {g : P.Point → Q.Point} (hg : IsSmooth g)
    (t : C(Q.Point, I)) : (c.segment t).pull g hg =
      (c.pull g hg).segment (t.comp ⟨g, hg.continuous⟩) :=
  congrArg (fun φ => LiftedChain.mk (c.chain.chain.pull g hg) (.ofZero _ φ)
    fun a => (c.chain.hasConstructibleLinks a).pull hg)
      (segment_comap _ hg t _ (c.toFraming_bent_pull hg))

end WallChain

end WalledBundle

open WalledBundle

/-- The time of a deformation with values at the vertices of a simplex. -/
def vertexTime {l : ℕ} (τ : Fin (l + 1) → ℝ) : C((simplex l).Point, I) :=
  ⟨fun s => ⟨HigherTangle.Bridge.moveTime τ s, HigherTangle.Bridge.moveTime_mem τ s⟩, by
    obtain ⟨f, hf, h⟩ := HigherTangle.Bridge.isSmooth_moveTime τ
    exact ((hf.continuous.comp continuous_subtype_val).congr h).subtype_mk _⟩

/-- The time restricts along the maps of simplices. -/
theorem vertexTime_comp {l l' : ℕ} (τ : Fin (l + 1) → ℝ) (f : Fin (l' + 1) →o Fin (l + 1)) :
    (vertexTime τ).comp ⟨simplexMap f, (isSmooth_simplexMap f).continuous⟩ = vertexTime (τ ∘ f) :=
  ContinuousMap.ext fun s => Subtype.ext (HigherTangle.Bridge.moveTime_map τ f s)

/-- **Solid framings are the lifts of the tangent functor, up to weak equivalence**, in families of
constructible bundles and for chains of isomorphisms. -/
theorem isWeakEquivalence_solidToLifted (N A : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((solidToLifted.app N).app A) := by
  have : Mono ((solidToLifted.app N).app A) := (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (mono_iff_injective _).2 SolidChain.toLifted_injective
  refine isWeakEquivalence_of_rlp_of_cylinder
    (rlp_monomorphisms_wallToLifted A.unop.len N.unop.len)
    (fun L c τ => WallChain.segment c (vertexTime τ)) (fun f c τ => ?_) (fun L c => ?_)
      (fun L c => ?_) fun L c τ ⟨d, hd⟩ => WallChain.exists_toLifted_eq_segment c hd _
  · exact (WallChain.segment_pull c (isSmooth_simplexMap f.unop.toOrderHom) _).trans
      (congrArg (WallChain.segment _) (vertexTime_comp τ f.unop.toOrderHom))
  · have h : vertexTime (fun _ : Fin (L.unop.len + 1) => 0) = 0 := ContinuousMap.ext fun s =>
      Subtype.ext (HigherTangle.Bridge.moveTime_frameTime_of_zero s fun _ => rfl).1
    exact (congrArg (WallChain.segment c) h).trans (WallChain.segment_zero c)
  · have h : vertexTime (fun _ : Fin (L.unop.len + 1) => 1) = 1 := ContinuousMap.ext fun s =>
      Subtype.ext (HigherTangle.Bridge.moveTime_frameTime_of_one s fun _ => rfl).1
    exact h ▸ WallChain.segment_one c

end HigherFusion
