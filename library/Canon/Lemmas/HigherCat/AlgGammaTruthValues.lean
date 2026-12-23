import Canon.Lemmas.HigherCat.AlgGammaNerve
import Canon.Lemmas.HigherCat.DeltaPowerPullback
import Canon.Lemmas.HigherCat.SplitChainEmbedding
import Canon.Lemmas.InfinityCat.TruthValuesSplitMonoidal

/-!
# The `Γ`-object of composite algebras of the truth values

The smash product of `⟨m⟩` with the cells of an object is split into `m` copies of the cells, so
the composite algebras of the `m`-th power of the truth values with disjunction are families of
`m` composite monotone predicates, and the maps between the powers take disjunctions over
fibres.  So the `Γ`-object of families of chains of predicates, with discrete levels, is the
`Γ`-object of composite algebras of the truth values.

## Main results

* `InfinityCat.PropFam.isAlgGamma_chainGamma`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HigherCat
open CategoryTheory.Prod

namespace InfinityCat.PropFam

variable (n : ℕ)

/-- The smash product with the cells of an object splits into copies of the cells. -/
def cutSmashSplit (a : FinPtd.{u}) : Split (cutSmash n a) (DeltaN.cut.{u} n) a.card where
  equiv b := finProdFinEquiv
  map_equiv f β c := by
    change ((some (finProdFinEquiv.symm (finProdFinEquiv (β, c))).1).bind fun x =>
      ((DeltaN.cut.{u} n).map f (finProdFinEquiv.symm (finProdFinEquiv (β, c))).2).map
        fun y => finProdFinEquiv (x, y)) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The disjunctions over fibres of the components are the pushforward along the smash product
of a map with the cells. -/
theorem join_fibre_eq_push {a b : FinPtd.{u}} (φ : a ⟶ b) (x : (DeltaN.{u} n)ᵒᵖ)
    (q : Fin a.card → Fin ((DeltaN.cut.{u} n).obj x).card → Prop) :
    (cutSmashSplit n b).join (b := x) (fun j c => ∃ i, φ i = some j ∧ q i c) =
      push (((Functor.curry.obj FinPtd.smash.{u}).map φ).app ((DeltaN.cut.{u} n).obj x))
        ((cutSmashSplit n a).join (b := x) q) := by
  funext a'
  refine propext ⟨fun ⟨i, hi, hq⟩ => ⟨finProdFinEquiv (i, (finProdFinEquiv.symm a').2), ?_, ?_⟩,
    fun ⟨a₀, h₀, hq⟩ => ?_⟩
  · change ((φ (finProdFinEquiv.symm (finProdFinEquiv (i, _))).1).bind fun z =>
      (some (finProdFinEquiv.symm (finProdFinEquiv (i, _))).2).map
        fun y => finProdFinEquiv (z, y)) = _
    rw [Equiv.symm_apply_apply]
    change (φ i).bind _ = _
    rw [show φ i = _ from hi]
    exact congrArg some (finProdFinEquiv.apply_symm_apply a')
  · change q (finProdFinEquiv.symm (finProdFinEquiv (i, (finProdFinEquiv.symm a').2))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, (finProdFinEquiv.symm a').2))).2
    rw [Equiv.symm_apply_apply]
    exact hq
  · obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective a₀
    obtain ⟨z, hz, hz'⟩ := Option.bind_eq_some_iff.1 h₀
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz'
    obtain rfl : (finProdFinEquiv.symm (finProdFinEquiv (i, c))).2 = y := Option.some.inj hy
    change q (finProdFinEquiv.symm (finProdFinEquiv (i, c))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, c))).2 at hq
    rw [Equiv.symm_apply_apply] at hq
    change ∃ i', φ i' = some (finProdFinEquiv.symm (finProdFinEquiv (z, _))).1 ∧
      q i' (finProdFinEquiv.symm (finProdFinEquiv (z, _))).2
    exact ⟨_, hz.trans (congrArg some (by rw [Equiv.symm_apply_apply])),
      by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hq⟩

variable {m m' : SegalGamma} (f : m ⟶ m')

/-- The pushforward of the map of two variables of a family of chains is that of the family of
disjunctions over fibres. -/
theorem chainPairing_comp_deltaPowerMap (K : Fin (n + 1) → SimplexCategory)
    (c : Fin (FinPtd.ofGamma.{u}.obj m).card → (chainType.{u} n).obj (op K)) :
    (cutSmashSplit n _).chainPairing (isPullback_deltaPower n m) ((initFunctor n).obj K)
        (m := (K (Fin.last n)).len) c ≫ deltaPowerMap proj.{u} n f =
      (cutSmashSplit n _).chainPairing (isPullback_deltaPower n m') ((initFunctor n).obj K)
        (m := (K (Fin.last n)).len)
        (((chainFamilies n).map (FinPtd.ofGamma.{u}.map f)).app (op K) c) := by
  let G : Fin ((K (Fin.last n)).len + 1) × (Over (DeltaN.of.{u} ((initFunctor n).obj K)))ᵒᵖ ⥤
      (DeltaN.{u} n)ᵒᵖ :=
    CategoryTheory.Prod.snd _ _ ⋙ (Over.forget (DeltaN.of.{u} ((initFunctor n).obj K))).op
  let F := (cutSmashSplit n _).chainPair ((initFunctor n).obj K) c
  let F' := (cutSmashSplit n _).chainPair ((initFunctor n).obj K) (m := (K (Fin.last n)).len)
    (((chainFamilies n).map (FinPtd.ofGamma.{u}.map f)).app (op K) c)
  let R := Pair.reindex (Functor.whiskerLeft (DeltaN.cut.{u} n)
    ((Functor.curry.obj FinPtd.smash.{u}).map (FinPtd.ofGamma.{u}.map f)))
  have e : F ⋙ R = F' := by
    refine Pair.lift_congr (G := G) (fam := fun rx => (R.obj (F.obj rx)).fam)
      (fam' := fun rx => (F'.obj rx).fam) (funext fun rx => ?_)
      (fun g => ((F ⋙ R).map g).2) (fun g => (F'.map g).2)
    exact (join_fibre_eq_push n (FinPtd.ofGamma.{u}.map f) (G.obj rx)
      fun β => boxFam ((initFunctor n).obj K) ((c β).obj rx.1).down.1 rx.2).symm
  have e' : nerveChain F ≫ nerveMap R = nerveChain F' := e ▸ rfl
  refine (Category.assoc _ _ _).trans ((congrArg (fun φ => nerveChain F ≫ φ ≫ _)
    (pairMap_isPullback_deltaPower n m)).trans ((congrArg (nerveChain F ≫ ·)
      (pairToPower_comp_deltaPowerMap f)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pairToPower n m') e').trans
          (congrArg (nerveChain F' ≫ ·) (pairMap_isPullback_deltaPower n m').symm)))))

/-- The embeddings of families of chains into all maps to the powers commute with the maps of
`Γ`. -/
theorem chainEmbedding_comp_deltaPowerMap :
    (cutSmashSplit n _).chainEmbedding (isPullback_deltaPower n m) ≫
        (algAmbient n).map (deltaPowerMap proj.{u} n f) =
      Functor.whiskerRight ((chainFamilies n).map (FinPtd.ofGamma.{u}.map f)) discrete ≫
        (cutSmashSplit n _).chainEmbedding (isPullback_deltaPower n m') := by
  refine NatTrans.ext (funext fun K => discrete_source_hom_ext fun c => ?_)
  let S := cutSmashSplit n (FinPtd.ofGamma.{u}.obj m)
  let S' := cutSmashSplit n (FinPtd.ofGamma.{u}.obj m')
  have h2 : (((algAmbient n).map (deltaPowerMap proj.{u} n f)).app K).app (op ⦋0⦌)
      (S.chainVertex (isPullback_deltaPower n m) K.unop c) =
      S'.chainVertex (isPullback_deltaPower n m') K.unop
        (((chainFamilies n).map (FinPtd.ofGamma.{u}.map f)).app K c) :=
    (homVertexEquiv_comp _ _).symm.trans (congrArg (homVertexEquiv _ _)
      ((MonoidalClosed.curry_natural_right _ _).symm.trans
        (congrArg MonoidalClosed.curry (chainPairing_comp_deltaPowerMap n f K.unop c))))
  exact (congrArg ((((algAmbient n).map (deltaPowerMap proj.{u} n f)).app K).app (op ⦋0⦌))
    (discreteVertexMap_app_zero _ _)).trans (h2.trans (discreteVertexMap_app_zero _ _).symm)

/-- The map from the families of chains to all maps into the simplicial sets containing the
powers. -/
noncomputable def chainGammaMap :
    chainGamma.{u} n ⟶ gammaAmbient (nerve PropFam.{u}) n where
  app m := (cutSmashSplit n _).chainEmbedding (isPullback_deltaPower n m) ≫
    (algAmbient n).map (deltaPower proj.{u} n m).ι
  naturality m m' f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (algAmbient n).map (deltaPower proj n m').ι)
      (chainEmbedding_comp_deltaPowerMap n f).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg ((cutSmashSplit n _).chainEmbedding (isPullback_deltaPower n m) ≫ ·)
          (((algAmbient n).map_comp _ _).symm.trans ((congrArg (algAmbient n).map
            (deltaPowerMap_ι proj n f)).trans ((algAmbient n).map_comp _ _)))).trans
              (Category.assoc _ _ _).symm)))

/-- The families of chains of composite monotone predicates, with discrete levels, form the
`Γ`-object of composite algebras of the truth values with disjunction. -/
theorem isAlgGamma_chainGamma : IsAlgGamma proj.{u} n (chainGamma.{u} n) := by
  refine ⟨chainGammaMap n, fun m K => ?_⟩
  have sq := isPullback_deltaPower.{u} n m
  obtain ⟨hm, hr⟩ := (cutSmashSplit n _).isAlgEmbedding_chainEmbedding sq
    (isPullback_deltaProj n) ((cutSmashSplit n _).isDeltaMonoidal sq)
    (fun i D r hr => (cutSmashSplit n _).hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal sq hr)
    K
  have hmono := mono_algAmbient_map_app (deltaPower proj.{u} n m).ι (op K)
  exact ⟨@mono_comp _ _ _ _ _ _ hm _ hmono, (Subcomplex.range_comp _ _).trans
    (congrArg (fun S => Subcomplex.image S
      (((algAmbient n).map (deltaPower proj n m).ι).app (op K))) hr)⟩

end InfinityCat.PropFam
