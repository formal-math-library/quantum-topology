import Canon.Lemmas.HigherCat.DeltaPowerElements
import Canon.Lemmas.HigherCat.DeltaPowerMap
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.TruthValuesPairs

/-!
# The powers of the truth values as pullbacks

For every number `n` of tensor products, the `m`-th power of the truth values is the pullback
of the truth values along the nerve of the functor sending an object `I` of the opposite of
`Δⁿ` to the smash product of `⟨m⟩` with the cells of `I`: a section over the pointed finite
sets under `⟨m⟩` made of coCartesian edges is determined by its member at the identity.  In
particular the first power is the pullback along the cut functor, the truth values with `n`
compatible tensor products.

## Main results

* `InfinityCat.PropFam.isPullback_nerveMap_pairFam`: the nerve of the category of pairs is a
  pullback of the truth values.
* `InfinityCat.PropFam.deltaPower_hom_ext`: maps to a power are determined by their values at
  the identity of `⟨m⟩`.
* `InfinityCat.PropFam.isPullback_deltaPower`: the powers as pullbacks, by evaluation at the
  identity.
* `InfinityCat.PropFam.pairToPower_comp_deltaPowerMap`: the maps between the powers push the
  families forward.
* `InfinityCat.PropFam.exists_isPullback_deltaPower`: the powers as pullbacks along isomorphic
  functors.
* `InfinityCat.PropFam.exists_isPullback_deltaPower_one`: the first power.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Prod

namespace InfinityCat

namespace PropFam

/-! ### The nerve of the pairs is a pullback -/

section Pairs

variable {B : Type u} [Category.{0} B] (Φ : B ⥤ FinPtd.{u})

/-- The functor that keeps the family of a pair. -/
def pairFam : Pair Φ ⥤ PropFam.{u} :=
  famFunctor (Φ := Φ) (Pair.forget Φ) (fun x => x.fam) fun f => f.2

/-- A chain of families of truth values over a chain of pointed finite sets consists of
families indexed by the pointed sets of the chain, monotone along its maps. -/
theorem exists_fam_of_comp_index {J : Type} [Category.{0} J] (F : J ⥤ PropFam.{u})
    (F' : J ⥤ FinPtd.{u}) (h : F ⋙ index = F') :
    ∃ fam : ∀ j, Fin (F'.obj j).card → Prop,
      (∀ {j j' : J} (f : j ⟶ j') (a a'), F'.map f a = some a' → fam j a → fam j' a') ∧
        ∀ j, F.obj j = PropFam.of (fam j) := by
  subst h
  exact ⟨fun j => (F.obj j).mem, fun f => (F.map f).2, fun j => rfl⟩

/-- The nerve of the category of pairs is a pullback of the truth values along the nerve of
`Φ`. -/
theorem isPullback_nerveMap_pairFam :
    IsPullback (nerveMap (pairFam Φ)) (nerveMap (Pair.forget Φ)) proj.{u} (baseMap Φ) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro s s' ⟨h₁, h₂⟩
    change ComposableArrows (Pair Φ) Δ.unop.len at s s'
    change s ⋙ pairFam Φ = s' ⋙ pairFam Φ at h₁
    change s ⋙ Pair.forget Φ = s' ⋙ Pair.forget Φ at h₂
    have hobj : ∀ i, s.obj i = s'.obj i := fun i => by
      have hb := Functor.congr_obj h₂ i
      have hf := Functor.congr_obj h₁ i
      change (s.obj i).base = (s'.obj i).base at hb
      change PropFam.of (s.obj i).fam = PropFam.of (s'.obj i).fam at hf
      generalize s.obj i = x at hb hf
      generalize s'.obj i = y at hb hf
      obtain ⟨b, q⟩ := x
      obtain ⟨b', q'⟩ := y
      obtain rfl : b = b' := hb
      exact congrArg (Pair.mk b) (eq_of_heq (Sigma.mk.inj (congrArg ULift.down hf)).2)
    refine CategoryTheory.Functor.ext hobj fun i j f => Subtype.ext ?_
    have := Functor.congr_hom h₂ f
    refine this.trans ?_
    simp only [← eqToHom_map (Pair.forget Φ) (hobj i),
      ← eqToHom_map (Pair.forget Φ) (hobj j).symm, Functor.comp_map, ← Functor.map_comp]
    rfl
  · intro σ τ h
    change ComposableArrows PropFam.{u} Δ.unop.len at σ
    change ComposableArrows B Δ.unop.len at τ
    change σ ⋙ index = τ ⋙ Φ at h
    obtain ⟨fam, hfam, hobj⟩ := exists_fam_of_comp_index σ (τ ⋙ Φ) h
    let l : ComposableArrows (Pair Φ) Δ.unop.len :=
      { obj := fun j => ⟨τ.obj j, fam j⟩
        map := fun f => ⟨τ.map f, hfam f⟩
        map_id := fun j => Subtype.ext (τ.map_id j)
        map_comp := fun f g => Subtype.ext (τ.map_comp f g) }
    refine ⟨l, ?_, ?_⟩
    swap
    · change l ⋙ Pair.forget Φ = τ
      rfl
    change l ⋙ pairFam Φ = σ
    exact composableArrows_ext (h ▸ rfl) fun i => (hobj i).symm

variable {Φ}

/-- The functor between categories of pairs given by a natural transformation: the family is
pushed forward along its component. -/
def Pair.reindex {Φ' : B ⥤ FinPtd.{u}} (α : Φ ⟶ Φ') : Pair Φ ⥤ Pair Φ' :=
  Pair.lift (Pair.forget Φ) (fun x => push (α.app x.base) x.fam) fun {x y} f a a' h => by
    rintro ⟨a₀, h₀, hx⟩
    obtain ⟨b, hb, hba'⟩ := Option.bind_eq_some_iff.1
      (((congrFun (α.naturality f.1) a₀).trans
        (Option.bind_eq_some_iff.2 ⟨a, h₀, h⟩ : (α.app x.base ≫ Φ'.map f.1) a₀ = some a')))
    exact ⟨b, hba', f.2 a₀ b hb hx⟩

/-- Pushing forward along an isomorphism and back gives the pair. -/
theorem Pair.reindex_hom_inv {Φ' : B ⥤ FinPtd.{u}} (θ : Φ ≅ Φ') :
    Pair.reindex θ.hom ⋙ Pair.reindex θ.inv = 𝟭 _ := by
  have hobj : ∀ x : Pair Φ, (Pair.reindex θ.hom ⋙ Pair.reindex θ.inv).obj x = x := fun x => by
    obtain ⟨b, q⟩ := x
    exact congrArg (Pair.mk b) (((push_comp _ _ q).symm.trans
      (congrArg (fun g => push g q) (θ.hom_inv_id_app b))).trans (push_id _ q))
  refine CategoryTheory.Functor.ext hobj fun x y f => Subtype.ext ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ f.1 ≫ b)
    (eqToHom_map (Pair.forget Φ) (hobj x)).symm
    (eqToHom_map (Pair.forget Φ) (hobj y).symm).symm)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Pairs

/-! ### Maps to a power -/

section Power

variable (n : ℕ) (m : HigherCat.SegalGamma)

/-- Two sections over the pointed finite sets under `⟨m⟩` with the same image in the nerve of
pointed finite sets that send every edge to a coCartesian edge and have the same value at the
identity are equal. -/
theorem section_hom_ext {M M' : gammaUnder.{u}.obj (op m) ⟶ nerve PropFam.{u}}
    (h : M ≫ proj = M' ≫ proj)
    (hM : ∀ e, IsCoCartesianEdge proj.{u} (M.app (op ⦋1⦌) e))
    (hM' : ∀ e, IsCoCartesianEdge proj.{u} (M'.app (op ⦋1⦌) e))
    (h0 : M.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))) =
      M'.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))))) :
    M = M' := by
  refine pull_hom_ext isPullback_id_proj.{u} h fun k => ?_
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective k
  let e : (gammaUnder.{u}.obj (op m)) _⦋1⦌ := ComposableArrows.mk₁ (underInitHom m a)
  have h1 : (gammaUnder.{u}.obj (op m)).δ 1 e =
      nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))) := ComposableArrows.ext₀ rfl
  have h2 : (gammaUnder.{u}.obj (op m)).δ 0 e = ComposableArrows.mk₀ a :=
    ComposableArrows.ext₀ rfl
  obtain ⟨b, q, hq⟩ := exists_eq_pullVertex isPullback_id_proj.{u}
    (M.app _ ((gammaUnder.{u}.obj (op m)).δ 1 e))
  obtain ⟨b₁, f₁, q₁, hf₁, he₁, hq₁⟩ := exists_eq_pullVertex_of_isCoCartesianEdge
    isPullback_id_proj.{u} _ (hM e) ((δ_naturality_apply M 1 e).symm.trans hq)
  obtain ⟨b₂, f₂, q₂, hf₂, he₂, hq₂⟩ := exists_eq_pullVertex_of_isCoCartesianEdge
    isPullback_id_proj.{u} _ (hM' e)
    ((δ_naturality_apply M' 1 e).symm.trans
      ((by rw [h1]; exact h0.symm : M'.app _ _ = M.app _ _).trans hq))
  have hf : ComposableArrows.mk₁ f₁ = ComposableArrows.mk₁ f₂ :=
    hf₁.symm.trans ((congrArg (fun φ => φ.app (op ⦋1⦌) e) h).trans hf₂)
  obtain rfl : b₁ = b₂ := congrArg (fun s : ComposableArrows FinPtd.{u} 1 => s.obj 1) hf
  obtain rfl : f₁ = f₂ := by
    obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 hf
    simpa using h'
  obtain rfl : q₁ = q₂ := funext fun a' => propext ((hq₁ a').trans (hq₂ a').symm)
  rw [← h2, δ_naturality_apply, δ_naturality_apply, he₁, he₂]

variable {n m}

/-- The section of a vertex of the power, obtained from the map of two variables of a map to
the power. -/
theorem isCoCartesianEdge_lift_const_comp_uncurry {Z : SSet.{u}}
    (k : Z ⟶ (deltaPower proj.{u} n m : SSet.{u})) (z : Z _⦋0⦌)
    (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌) :
    IsCoCartesianEdge proj.{u}
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫
        MonoidalClosed.uncurry (k ≫ (deltaPower proj.{u} n m).ι ≫ fst _ _)).app _ e) := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 (k.app _ z).2.2 e
  rwa [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]

/-- Maps to a power of the truth values with the same projection and the same member at the
identity of `⟨m⟩` are equal. -/
theorem deltaPower_hom_ext {Z : SSet.{u}} {k k' : Z ⟶ (deltaPower proj.{u} n m : SSet.{u})}
    (hp : k ≫ deltaPower.proj proj.{u} n m = k' ≫ deltaPower.proj proj.{u} n m)
    (h0 : k ≫ (deltaPower proj.{u} n m).ι ≫ fst _ _ ≫ evAt (underIdPt.{u} m) (nerve PropFam.{u}) =
      k' ≫ (deltaPower proj.{u} n m).ι ≫ fst _ _ ≫ evAt (underIdPt.{u} m) (nerve PropFam.{u})) :
    k = k' := by
  have hbase : ∀ l : Z ⟶ (deltaPower proj.{u} n m : SSet.{u}),
      MonoidalClosed.uncurry (l ≫ (deltaPower proj.{u} n m).ι ≫ fst _ _) ≫ proj.{u} =
        (gammaUnder.{u}.obj (op m) ◁ (l ≫ deltaPower.proj proj.{u} n m)) ≫
          gammaBase.{u} n m := fun l => by
    have e : (l ≫ (deltaPower proj.{u} n m).ι ≫ fst _ _) ≫
        (ihom (gammaUnder.{u}.obj (op m))).map proj.{u} =
        (l ≫ deltaPower.proj proj.{u} n m) ≫ MonoidalClosed.curry (gammaBase.{u} n m) := by
      simp only [Category.assoc, deltaPower_ι_fst_comp, deltaPower.proj]
    rw [← MonoidalClosed.uncurry_natural_right, e, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
  rw [← cancel_mono (deltaPower proj.{u} n m).ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    refine pull_hom_ext isPullback_id_proj.{u}
      ((hbase k).trans (Eq.trans (by rw [hp]) (hbase k').symm)) ?_
    rintro ⟨a, z⟩
    rw [app_mk_eq_lift_id_const_comp_app, app_mk_eq_lift_id_const_comp_app]
    refine congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ nerve PropFam.{u} => φ.app _ a)
      (section_hom_ext m ?_ (isCoCartesianEdge_lift_const_comp_uncurry k z)
        (isCoCartesianEdge_lift_const_comp_uncurry k' z) ?_)
    · rw [Category.assoc, Category.assoc, hbase, hbase, hp]
    · have key : ∀ g : Z ⟶ (ihom (gammaUnder.{u}.obj (op m))).obj (nerve PropFam.{u}),
          (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const z) ≫ MonoidalClosed.uncurry g).app (op ⦋0⦌)
              (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))) =
            (g ≫ evAt (underIdPt.{u} m) (nerve PropFam.{u})).app (op ⦋0⦌) z := fun g => by
        rw [← MonoidalClosed.curry_uncurry g, curry_comp_evAt, MonoidalClosed.curry_uncurry]
        exact congrArg ((MonoidalClosed.uncurry g).app (op ⦋0⦌))
          (Prod.ext (underIdPt_app m).symm (const_app_vertex z
            (X := gammaUnder.{u}.obj (op m))
            (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))))))
      rw [key, key]
      simp only [Category.assoc]
      rw [h0]
  · simp only [Category.assoc]
    exact hp

end Power

/-! ### The powers as pullbacks -/

section Pullback

variable (n : ℕ) (m : HigherCat.SegalGamma)

/-- The functor sending a pointed map `g` from `a` to `⟨k⟩` and a family over
`a ∧ cells of I` to its pushforward along `g ∧ cells of I`. -/
def powerPairEval (a : FinPtd.{u}) : Under a × Pair (cutSmash n a) ⥤ PropFam.{u} where
  obj gx := PropFam.of (push
    (FinPtd.smash.map (gx.1.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj gx.2.base))) gx.2.fam)
  map {gx gx'} uf := ⟨FinPtd.smash.map (uf.1.right ×ₘ (DeltaN.cut.{u} n).map uf.2.1), by
    intro c c' h hc
    have key : FinPtd.smash.map (gx.1.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj gx.2.base)) ≫
        FinPtd.smash.map (uf.1.right ×ₘ (DeltaN.cut.{u} n).map uf.2.1) =
        (cutSmash n a).map uf.2.1 ≫
          FinPtd.smash.map (gx'.1.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj gx'.2.base)) := by
      change _ = FinPtd.smash.map (𝟙 a ×ₘ (DeltaN.cut.{u} n).map uf.2.1) ≫ _
      rw [← FinPtd.smash.map_comp, ← FinPtd.smash.map_comp, prod_comp, prod_comp]
      dsimp only
      rw [Under.w uf.1, Category.id_comp, Category.id_comp, Category.comp_id]
    obtain ⟨c₀, h₀, hx⟩ := hc
    obtain ⟨b, hb, hbc⟩ := Option.bind_eq_some_iff.1
      ((congrFun key c₀).symm.trans (Option.bind_eq_some_iff.2 ⟨c, h₀, h⟩))
    exact ⟨b, hbc, uf.2.2 c₀ b hb hx⟩⟩
  map_id gx := index_map_injective (by
    change FinPtd.smash.map (𝟙 gx.1.right ×ₘ (DeltaN.cut.{u} n).map (𝟙 gx.2.base)) = 𝟙 _
    rw [(DeltaN.cut.{u} n).map_id]
    exact FinPtd.smash.map_id _)
  map_comp {gx gy gz} uf vf := index_map_injective (by
    change FinPtd.smash.map ((uf.1.right ≫ vf.1.right) ×ₘ
        (DeltaN.cut.{u} n).map (uf.2.1 ≫ vf.2.1)) =
      FinPtd.smash.map (uf.1.right ×ₘ (DeltaN.cut.{u} n).map uf.2.1) ≫
        FinPtd.smash.map (vf.1.right ×ₘ (DeltaN.cut.{u} n).map vf.2.1)
    rw [(DeltaN.cut.{u} n).map_comp, ← FinPtd.smash.map_comp]
    rfl)

/-- The map of two variables sending a pointed map from `⟨m⟩` and a family to its
pushforward. -/
def powerPairEvalMap : gammaUnder.{u}.obj (op m) ⊗
    nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) ⟶ nerve PropFam.{u} :=
  nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) ≫
    nerveMap (powerPairEval n (FinPtd.ofGamma.{u}.obj m))

/-- The projection from the nerve of the pairs to the nerve of the opposite of `Δⁿ`. -/
def pairProj : nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) ⟶ NDelta.{u} n :=
  nerveMap (Pair.forget (cutSmash n (FinPtd.ofGamma.{u}.obj m)))

/-- The pushforwards lie over the smash products with the cells. -/
theorem powerPairEvalMap_comp :
    powerPairEvalMap.{u} n m ≫ proj =
      (gammaUnder.{u}.obj (op m) ◁ pairProj n m) ≫ gammaBase.{u} n m := by
  rfl

/-- Over the identity of `⟨m⟩`, pushing forward does nothing. -/
theorem underIdPt_powerPairEvalMap :
    (λ_ _).inv ≫ underIdPt.{u} m ▷ _ ≫ powerPairEvalMap n m =
      nerveMap (pairFam (cutSmash n (FinPtd.ofGamma.{u}.obj m))) := by
  refine pull_hom_ext isPullback_id_proj.{u} ?_ fun s => ?_
  · ext Δ t
    rfl
  · obtain ⟨⟨b, q⟩, rfl⟩ := ComposableArrows.mk₀_surjective s
    refine ComposableArrows.ext₀ (congrArg PropFam.of ?_)
    exact (congrArg (fun g => push g q) (FinPtd.smash.map_id _)).trans (push_id _ q)

/-- Restricted to a pair, the map of two variables sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_powerPairEvalMap
    (v : (nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m)))) _⦋0⦌)
    (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌) :
    IsCoCartesianEdge proj.{u}
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) ≫ powerPairEvalMap n m).app _ e) := by
  obtain ⟨a, a', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨⟨b, q⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
  let x : Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m)) := ⟨b, q⟩
  let G : Under (FinPtd.ofGamma.{u}.obj m) ⥤ PropFam.{u} :=
    Functor.prod' (𝟭 _) ((Functor.const _).obj x) ⋙ powerPairEval n (FinPtd.ofGamma.{u}.obj m)
  have hG : CartesianMonoidalCategory.lift (𝟙 (gammaUnder.{u}.obj (op m)))
      (SSet.const (ComposableArrows.mk₀ x)) ≫ powerPairEvalMap n m = nerveMap G := by
    ext Δ σ
    rfl
  refine ((congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ nerve PropFam.{u} =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hG).trans (nerveMap_app_mk₁ G f)) ▸
      (isCoCartesianEdge_iff _).2 ?_
  intro c'
  have key : FinPtd.smash.map (a'.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj b)) =
      FinPtd.smash.map (a.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj b)) ≫
        FinPtd.smash.map (f.right ×ₘ (DeltaN.cut.{u} n).map (𝟙 b)) := by
    rw [(DeltaN.cut.{u} n).map_id, ← FinPtd.smash.map_comp, prod_comp]
    dsimp only
    rw [Under.w f, Category.comp_id]
  change push (FinPtd.smash.map (a'.hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj b))) q c' ↔ _
  rw [key]
  exact iff_of_eq (congrFun (push_comp _ _ q) c')

/-- The section of the pushforwards of a pair sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_curry_powerPairEvalMap
    (y : ((ihom (gammaUnder.{u}.obj (op m))).obj (nerve PropFam.{u})) _⦋0⦌)
    (v : (nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m)))) _⦋0⦌)
    (e : (gammaUnder.{u}.obj (op m)) _⦋1⦌)
    (hy : y = (MonoidalClosed.curry (powerPairEvalMap n m)).app (op ⦋0⦌) v) :
    IsCoCartesianEdge proj.{u} (((homVertexEquiv _ _).symm y).app _ e) := by
  subst hy
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  exact isCoCartesianEdge_powerPairEvalMap n m v e

/-- The pushforwards of a family form a simplex of the power. -/
theorem range_powerPairAmbient_le :
    Subcomplex.range (CartesianMonoidalCategory.lift
      (MonoidalClosed.curry (powerPairEvalMap.{u} n m)) (pairProj n m)) ≤
      deltaPower proj.{u} n m := by
  rintro Δ _ ⟨s, rfl⟩
  refine ⟨?_, fun v e => ?_⟩
  · change (CartesianMonoidalCategory.lift (MonoidalClosed.curry (powerPairEvalMap n m))
        (pairProj n m) ≫ fst _ _ ≫
        (ihom (gammaUnder.{u}.obj (op m))).map proj.{u}).app Δ s =
      (CartesianMonoidalCategory.lift (MonoidalClosed.curry (powerPairEvalMap n m))
        (pairProj n m) ≫ snd _ _ ≫
        MonoidalClosed.curry (gammaBase.{u} n m)).app Δ s
    rw [lift_fst_assoc, lift_snd_assoc, ← MonoidalClosed.curry_natural_right]
    have hc := (congrArg MonoidalClosed.curry (powerPairEvalMap_comp.{u} n m)).trans
      (MonoidalClosed.curry_natural_left _ _)
    exact congrArg (fun g : nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) ⟶
      (ihom (gammaUnder.{u}.obj (op m))).obj NFin.{u} => g.app Δ s) hc
  · refine isCoCartesianEdge_curry_powerPairEvalMap n m _ ((nerve (Pair _)).map v.op s) e ?_
    have h1 : (SemiCartesianMonoidalCategory.fst ((ihom (gammaUnder.{u}.obj (op m))).obj (nerve PropFam.{u}))
        (NDelta.{u} n)).app Δ ((CartesianMonoidalCategory.lift
        (MonoidalClosed.curry (powerPairEvalMap n m)) (pairProj n m)).app Δ s) =
        (MonoidalClosed.curry (powerPairEvalMap n m)).app Δ s :=
      congrArg (fun φ : nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) ⟶
        (ihom (gammaUnder.{u}.obj (op m))).obj (nerve PropFam.{u}) => φ.app Δ s) (lift_fst _ _)
    erw [h1]
    rw [NatTrans.naturality_apply]

/-- The map from the nerve of the pairs to the power: a family goes to its pushforwards. -/
noncomputable def pairToPower :
    nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) ⟶
      (deltaPower proj.{u} n m : SSet.{u}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (MonoidalClosed.curry (powerPairEvalMap n m))
    (pairProj n m)) (range_powerPairAmbient_le n m)

/-- The value at the identity of `⟨m⟩` of the pushforwards of a family is the family. -/
theorem pairToPower_evAt :
    pairToPower.{u} n m ≫ (deltaPower proj.{u} n m).ι ≫ fst _ _ ≫
        evAt (underIdPt.{u} m) (nerve PropFam.{u}) =
      nerveMap (pairFam (cutSmash n (FinPtd.ofGamma.{u}.obj m))) := by
  rw [pairToPower, Subcomplex.lift_ι_assoc, lift_fst_assoc, curry_comp_evAt,
    underIdPt_powerPairEvalMap]

/-- The pushforwards lie over the projection of the pairs. -/
theorem pairToPower_proj :
    pairToPower.{u} n m ≫ deltaPower.proj proj.{u} n m = pairProj n m := by
  rw [pairToPower, deltaPower.proj, Subcomplex.lift_ι_assoc, lift_snd]

/-- The value at the identity of `⟨m⟩` lies over the smash products with the cells. -/
theorem deltaPower_evAt_proj :
    ((deltaPower proj.{u} n m).ι ≫ fst _ _ ≫
      evAt (underIdPt.{u} m) (nerve PropFam.{u})) ≫ proj =
      deltaPower.proj proj.{u} n m ≫ baseMap (cutSmash n (FinPtd.ofGamma.{u}.obj m)) := by
  have h1 : ((deltaPower proj.{u} n m).ι ≫ fst _ _ ≫
      evAt (underIdPt.{u} m) (nerve PropFam.{u})) ≫ proj =
      ((deltaPower proj.{u} n m).ι ≫ fst _ _ ≫
        (ihom (gammaUnder.{u}.obj (op m))).map proj.{u}) ≫
          evAt (underIdPt.{u} m) NFin.{u} := by
    simp only [Category.assoc, ihom_map_comp_evAt]
  rw [h1, deltaPower_ι_fst_comp, Category.assoc, Category.assoc, curry_comp_evAt,
    underIdPt_gammaBase, deltaPower.proj]
  rfl

/-- The `m`-th power of the truth values is the nerve of the pairs of an object `I` and a family
over the smash product of `⟨m⟩` with the cells of `I`. -/
noncomputable def powerPairIso :
    (deltaPower proj.{u} n m : SSet.{u}) ≅
      nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) :=
  let h₀ := isPullback_nerveMap_pairFam (cutSmash n (FinPtd.ofGamma.{u}.obj m))
  have hev := deltaPower_evAt_proj n m
  { hom := h₀.lift _ _ hev
    inv := pairToPower n m
    hom_inv_id := deltaPower_hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (h₀.lift _ _ hev ≫ ·)
        (pairToPower_proj n m)).trans ((h₀.lift_snd _ _ hev).trans (Category.id_comp _).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (h₀.lift _ _ hev ≫ ·)
        (pairToPower_evAt n m)).trans ((h₀.lift_fst _ _ hev).trans (Category.id_comp _).symm)))
    inv_hom_id := h₀.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (pairToPower n m ≫ ·)
        (h₀.lift_fst _ _ hev)).trans ((pairToPower_evAt n m).trans (Category.id_comp _).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (pairToPower n m ≫ ·)
        (h₀.lift_snd _ _ hev)).trans ((pairToPower_proj n m).trans
          (Category.id_comp _).symm))) }

/-- Evaluation at the identity of `⟨m⟩` makes the `m`-th power of the truth values their pullback
along the smash products of `⟨m⟩` with the cells. -/
theorem isPullback_deltaPower :
    IsPullback ((deltaPower proj.{u} n m).ι ≫ fst _ _ ≫
        evAt (underIdPt.{u} m) (nerve PropFam.{u}))
      (deltaPower.proj proj.{u} n m) proj.{u}
      (baseMap (cutSmash n (FinPtd.ofGamma.{u}.obj m))) := by
  have h₀ := isPullback_nerveMap_pairFam (cutSmash n (FinPtd.ofGamma.{u}.obj m))
  have left : IsPullback (powerPairIso n m).hom (deltaPower.proj proj.{u} n m)
      (nerveMap (Pair.forget (cutSmash n (FinPtd.ofGamma.{u}.obj m)))) (𝟙 (NDelta.{u} n)) :=
    @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (powerPairIso n m).isIso_hom
      (Iso.refl (NDelta.{u} n)).isIso_hom
      ⟨(h₀.lift_snd _ _ (deltaPower_evAt_proj n m)).trans (Category.comp_id _).symm⟩
  have h := left.paste_horiz h₀
  have e : (powerPairIso n m).hom ≫ nerveMap (pairFam (cutSmash n (FinPtd.ofGamma.{u}.obj m))) =
      (deltaPower proj.{u} n m).ι ≫ fst _ _ ≫ evAt (underIdPt.{u} m) (nerve PropFam.{u}) :=
    h₀.lift_fst _ _ (deltaPower_evAt_proj n m)
  rw [e] at h
  exact (Category.id_comp (baseMap (cutSmash n (FinPtd.ofGamma.{u}.obj m)))) ▸ h

/-- The map of the pairs to the pullback is the map of pushforwards. -/
theorem pairMap_isPullback_deltaPower :
    pairMap (isPullback_deltaPower.{u} n m) = pairToPower n m :=
  (isPullback_deltaPower n m).hom_ext
    ((pullMap_comp_fst _ (Pair.forget _) (fun x => x.fam) fun f => f.2).trans
      (pairToPower_evAt n m).symm)
    ((pairMap_comp_snd _).trans (pairToPower_proj n m).symm)

variable {n m} in
/-- The maps between the powers push the families forward along the smash products. -/
theorem pairToPower_comp_deltaPowerMap {m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    pairToPower.{u} n m ≫ deltaPowerMap proj.{u} n f =
      nerveMap (Pair.reindex (Functor.whiskerLeft (DeltaN.cut.{u} n)
        ((Functor.curry.obj FinPtd.smash.{u}).map (FinPtd.ofGamma.{u}.map f)))) ≫
          pairToPower n m' := by
  refine deltaPower_hom_ext ?_ ?_
  · rw [Category.assoc, deltaPowerMap_proj, pairToPower_proj, Category.assoc, pairToPower_proj]
    rfl
  · rw [Category.assoc, Category.assoc, pairToPower_evAt, deltaPowerMap_ι_assoc,
      whiskerRight_fst_assoc, pairToPower, Subcomplex.lift_ι_assoc, lift_fst_assoc,
      ← Category.assoc (MonoidalClosed.curry _), MonoidalClosed.curry_pre_app, curry_comp_evAt]
    refine pull_hom_ext isPullback_id_proj.{u} ?_ fun s => ?_
    · ext Δ t
      rfl
    · obtain ⟨⟨b, q⟩, rfl⟩ := ComposableArrows.mk₀_surjective s
      refine ComposableArrows.ext₀ (congrArg PropFam.of ?_)
      exact congrArg (fun g => push (FinPtd.smash.map (g ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj b))) q)
        (Category.comp_id (FinPtd.ofGamma.{u}.map f))

/-- The `m`-th power of the truth values is a pullback of the truth values along the nerve of
every functor isomorphic to `I ↦ ⟨m⟩ ∧ cells of I`. -/
theorem exists_isPullback_deltaPower {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}}
    (θ : cutSmash n (FinPtd.ofGamma.{u}.obj m) ≅ Φ) :
    ∃ t, IsPullback t (deltaPower.proj proj.{u} n m) proj.{u} (baseMap Φ) := by
  let h₀ := isPullback_nerveMap_pairFam (cutSmash n (FinPtd.ofGamma.{u}.obj m))
  let i := powerPairIso.{u} n m
  let j : nerve (Pair (cutSmash n (FinPtd.ofGamma.{u}.obj m))) ≅ nerve (Pair Φ) :=
    { hom := nerveMap (Pair.reindex θ.hom)
      inv := nerveMap (Pair.reindex θ.inv)
      hom_inv_id := congrArg nerveMap (Pair.reindex_hom_inv θ)
      inv_hom_id := congrArg nerveMap (Pair.reindex_hom_inv θ.symm) }
  have hk : (i ≪≫ j).hom ≫ nerveMap (Pair.forget Φ) = deltaPower.proj proj.{u} n m :=
    (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·)
      (show j.hom ≫ nerveMap (Pair.forget Φ) =
        nerveMap (Pair.forget (cutSmash n (FinPtd.ofGamma.{u}.obj m))) from rfl)).trans
        (h₀.lift_snd _ _ (deltaPower_evAt_proj n m)))
  have left : IsPullback (i ≪≫ j).hom (deltaPower.proj proj.{u} n m)
      (nerveMap (Pair.forget Φ)) (Iso.refl (nerve (DeltaN.{u} n)ᵒᵖ)).hom := by
    refine @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (i ≪≫ j).isIso_hom
      (Iso.refl _).isIso_hom ⟨hk.trans (Category.comp_id _).symm⟩
  refine ⟨(i ≪≫ j).hom ≫ nerveMap (pairFam Φ), ?_⟩
  have h := left.paste_horiz (isPullback_nerveMap_pairFam Φ)
  have e : (Iso.refl (nerve (DeltaN.{u} n)ᵒᵖ)).hom ≫ baseMap Φ = baseMap Φ := Category.id_comp _
  exact e ▸ h

/-- The first power of the truth values is the truth values with `n` compatible tensor
products: their pullback along the nerve of the cut functor. -/
theorem exists_isPullback_deltaPower_one :
    ∃ t, IsPullback t (deltaPower.proj proj.{u} n (1 : ℕ)) proj.{u} (NDelta.cut.{u} n) :=
  exists_isPullback_deltaPower n (1 : ℕ) (Φ := DeltaN.cut n)
    (Functor.isoWhiskerLeft (DeltaN.cut.{u} n) FinPtd.oneSmashIso.{u} ≪≫ Functor.rightUnitor _)

end Pullback

end PropFam

end InfinityCat
