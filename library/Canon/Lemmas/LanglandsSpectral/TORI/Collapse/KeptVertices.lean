import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces

/-!
# The points with colours as outputs come from the local spaces

A point of the global spaces over the parts of a chain all of whose outputs are colours is one of
a chain on discs: it comes from the points of the local spaces over the value of the chain at
colours.

## Main results

* `LanglandsSpectral.mem_range_keep_of_root_mem`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsSpectral

/-- A chain in the image of a fully faithful functor comes from a chain. -/
theorem exists_comp_eq_of_forall_obj {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (J : A ⥤ B) [J.Full] [J.Faithful] (F : C ⥤ B) (h : ∀ i, ∃ a, J.obj a = F.obj i) :
    ∃ G : C ⥤ A, G ⋙ J = F := by
  choose a ha using h
  refine ⟨{ obj := a
            map := fun {i j} f => J.preimage (eqToHom (ha i) ≫ F.map f ≫ eqToHom (ha j).symm)
            map_id := fun i => J.map_injective (by simp)
            map_comp := fun f g => J.map_injective (by simp) },
    CategoryTheory.Functor.ext ha fun i j f => ?_⟩
  simp

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- A chain over an operation with a colour as output is one on discs. -/
theorem exists_colourChain_eq (c : HeckeChain χ hχ)
    (h : ((HeckeChain.toBase χ hχ).obj c).1.root ∈
      Set.range (algebraEmbedding.toFun ((HeckeChain.toBase χ hχ).obj c).1.tgt)) :
    ∃ B, (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight (P := partMaps χ hχ)).obj B = c := by
  obtain ⟨b, hb⟩ := h
  rcases c with A | B | s
  · have h' := congrArg Fin.val hb
    have hb' : (b : ℕ) < A.chain.operation.tgt.points.index.card := b.isLt
    change (b : ℕ) = A.chain.operation.tgt.points.index.card + A.chain.operation.tgt.scalars.card
      at h'
    omega
  · exact ⟨B, rfl⟩
  · have h' := congrArg Fin.val hb
    have hb' : (b : ℕ) < s.1.tgt.points.index.card := b.isLt
    change (b : ℕ) = s.1.tgt.points.index.card + (s.1.root : ℕ) at h'
    omega

/-- **The points with colours as outputs are kept.** -/
theorem mem_range_keep_of_root_mem {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    {d : SimplexCategoryᵒᵖ} (x : (partPoints (globalOperations χ hχ) σ).obj d)
    (h : ∀ j, (partAt (globalOperations χ hχ) σ x j).root ∈ Set.range (algebraEmbedding.toFun
      (σ.obj (partAt (globalOperations χ hχ) σ x j).last))) :
    x ∈ Set.range ((partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) σ).app d) := by
  have : (SubOperation.keep algebraEmbedding σ).Full := ⟨fun {p q} f =>
    ⟨⟨f.first_le, f.level_le, f.last_le, by
      obtain ⟨a, ha, hq⟩ := (algebraEmbedding.map_eq_some _ _ _).1 f.map_root
      obtain rfl := (algebraEmbedding.strictMono _).injective ha
      exact hq⟩, Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩⟩
  have : (SubOperation.keep algebraEmbedding σ).Faithful :=
    ⟨fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩
  let P := (pullback.fst (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app d x
  -- the parts
  obtain ⟨P', hP'⟩ : ∃ P' : ComposableArrows _ d.unop.len,
      P' ⋙ SubOperation.keep algebraEmbedding σ = P := by
    refine exists_comp_eq_of_forall_obj _ _ fun j => ?_
    obtain ⟨b, hb⟩ := h j
    exact ⟨⟨(P.obj j).first, (P.obj j).level, (P.obj j).last, (P.obj j).first_le, (P.obj j).le_last,
      b⟩, congrArg (SubOperation.mk (σ := σ) _ _ _ _ _) hb⟩
  let κ : ComposableArrows ColourOperation.{u + 1} d.unop.len :=
    P' ⋙ SubOperation.toKeptOperation algebraEmbedding σ
  let y := (pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app d x
  let g := (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app d y
  let R := (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app d y
  let a := (globalAutomorphicPoints.toAlgebras χ hχ).app d g
  let c := (globalAutomorphicPoints.toChains χ hχ).app d g
  have hbase := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d) g
  have hop : (globalAutomorphicPoints.toOperation χ hχ).app d g =
      κ ⋙ KeptOperation.toWhole algebraEmbedding := by
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := globalOperations χ hχ)) d)
        x).symm).trans ?_
    exact congrArg (· ⋙ SubOperation.toOperation σ) hP'.symm
  -- the chains
  have hc₁ : c ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
      κ ⋙ KeptOperation.toWhole algebraEmbedding :=
    (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.fst _ _) hbase).symm.trans hop
  let J := CategoryTheory.Sum.inl_ (RootedColourChain.{u, u + 1} k H X) (ScalarPoint k) ⋙
    Collage.inclRight (P := partMaps χ hχ)
  have hJ : J.Faithful := ⟨fun {_ _} f g e => congrArg ULift.down e⟩
  have hJ' : J.Full := ⟨fun {_ _} f => ⟨f.down, rfl⟩⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ComposableArrows (RootedColourChain.{u, u + 1} k H X) d.unop.len,
      c' ⋙ J = c := exists_comp_eq_of_forall_obj J c fun j => by
    refine exists_colourChain_eq χ hχ (c.obj j) ?_
    have e : ((HeckeChain.toBase χ hχ).obj (c.obj j)).1 =
        (KeptOperation.toWhole algebraEmbedding).obj (κ.obj j) := congrArg (fun z => z.obj j) hc₁
    exact (congrArg (fun o : HeckeOperation.{u} =>
      o.root ∈ Set.range (algebraEmbedding.toFun o.tgt)) e).mpr ⟨_, rfl⟩
  have hκ : c' ⋙ RootedColourChain.toOperation k H X = κ := by
    have : (KeptOperation.toWhole algebraEmbedding.{u + 1}).Faithful := ⟨fun e => e⟩
    refine comp_injective_of_faithful (KeptOperation.toWhole algebraEmbedding.{u + 1}) ?_
      (Eq.trans ?_ ((congrArg (· ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _) hc').trans
        hc₁))
    · rintro ⟨s, t, f, r⟩ ⟨s', t', f', r'⟩ e
      obtain ⟨hs, ht, hf, hr⟩ := InfinityCat.Operation.mk.inj e
      cases hs
      cases ht
      obtain rfl : f = f' := eq_of_heq hf
      obtain rfl : r = r' := (algebraEmbedding.strictMono _).injective (eq_of_heq hr)
      rfl
    · rfl
  -- the point of the local spaces
  let cp : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) d.unop.len :=
    c' ⋙ RootedColourChain.toPoint k H X
  have hop' : cp ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toOperation =
      κ ⋙ ColourOperation.toFactorisation := by
    refine Eq.trans ?_ (congrArg (· ⋙ ColourOperation.toFactorisation) hκ)
    refine CategoryTheory.Functor.ext (fun i => (c'.obj i).operation_eq) fun i j f => ?_
    have key : ∀ {a a' b b' : FactorisationOperation.{u + 1}} (M : a ⟶ b) (N : a' ⟶ b')
        (p : a = a') (q : b = b'), eqToHom p.symm ≫ M ≫ eqToHom q = N →
          M = eqToHom p ≫ N ≫ eqToHom q.symm := by
      intro a a' b b' M N p q e
      subst p q
      simpa using e
    exact key _ _ (c'.obj i).operation_eq (c'.obj j).operation_eq
      (RootedColourChain.Hom.operation_eq (c'.map f))
  have halg : (animatedAlgebras.reducedPiZero k).app d a =
      cp ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra := by
    refine (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.snd _ _) hbase).trans ?_
    refine (congrArg (· ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _) hc'.symm).trans ?_
    rfl
  let o : ComposableArrows FactorisationOperation.{u + 1} d.unop.len :=
    κ ⋙ ColourOperation.toFactorisation
  obtain ⟨q, hq₁, hq₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (reducedChains (k := k)) (nerveMap (RootedChainPoint.toBase k H X)))
    ((o, a) : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).obj d) cp
    ((congrArg₂ (fun u v => Functor.prod' u v) hop'.symm halg).trans rfl)
  obtain ⟨w, hw₁, hw₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (automorphicPoints.toAlgebras k H X) (toAnimated k)) q R
    ((congrArg Prod.snd hq₁).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) d) y))
  let ω' := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (nerveMap (SubOperation.toOperation (σ ⋙ algebraPart))) ω') P' w (by
      refine Eq.trans ?_ ((congrArg ((automorphicPoints.toOperation k H X).app d) hw₁).trans
        (congrArg Prod.fst hq₁)).symm
      exact (congrArg (P' ⋙ ·)
        (SubOperation.toKeptOperation_toKept algebraEmbedding σ)).symm)
  refine ⟨b, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ) d) b).trans ?_
    exact (congrArg ((nerveMap (SubOperation.keep algebraEmbedding σ)).app d) hb₁).trans hP'
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_snd algebraEmbedding
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ) d) b).trans ?_
  let v := (partPoints.toKept algebraEmbedding σ).app d b
  have hv₁ : (pullback.fst (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})) ω').app d v =
      κ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (show partPoints.toKept algebraEmbedding σ ≫
      pullback.fst (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})) ω' =
        pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation algebraEmbedding σ) from
          pullback.lift_fst _ _ _) d) b).trans
      (congrArg ((nerveMap (SubOperation.toKeptOperation algebraEmbedding σ)).app d) hb₁)
  have hv₂ : (pullback.snd (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})) ω').app d v =
      w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (show partPoints.toKept algebraEmbedding σ ≫
      pullback.snd (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})) ω' =
        pullback.snd _ _ from pullback.lift_snd _ _ _) d) b).trans hb₂
  let j : pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})) ω' ⟶
      pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hu₁ : (pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).app d (j.app d v) = κ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (show j ≫ pullback.fst _ _ = _ from
      pullback.lift_fst _ _ _) d) v).trans hv₁
  have hu₂ : (pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).app d (j.app d v) = q :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (show j ≫ pullback.snd _ _ = _ from
      pullback.lift_snd _ _ _) d) v).trans ((congrArg _ hv₂).trans hw₁)
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show keptColourDgPoints χ hχ ≫
      pullback.fst _ _ = j ≫ globalAutomorphicPoints.keptColour χ hχ from
        pullback.lift_fst _ _ _) d) v).trans ?_
    change (globalAutomorphicPoints.keptColour χ hχ).app d (j.app d v) = g
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        globalAutomorphicPoints.keptColour χ hχ ≫ pullback.fst _ _ =
          lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole algebraEmbedding.{u + 1}))
            (pullback.snd _ _ ≫ automorphicPoints.toAlgebras k H X) from
          pullback.lift_fst _ _ _) d) (j.app d v)).trans ?_
      refine Prod.ext ?_ ?_
      · exact (congrArg (fun z : ComposableArrows ColourOperation.{u + 1} _ =>
          z ⋙ KeptOperation.toWhole algebraEmbedding) hu₁).trans hop.symm
      · exact (congrArg ((automorphicPoints.toAlgebras k H X).app d) hu₂).trans
          (congrArg Prod.snd hq₁)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        globalAutomorphicPoints.keptColour χ hχ ≫ globalAutomorphicPoints.toChains χ hχ =
          keptColourChains k H X ≫ nerveMap J from pullback.lift_snd _ _ _) d) (j.app d v)).trans ?_
      refine Eq.trans ?_ hc'
      refine congrArg (· ⋙ J) ?_
      have key : ∀ {τ : ComposableArrows ColourOperation.{u + 1} d.unop.len}
          {z : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) d.unop.len}
          (_ : τ = c' ⋙ RootedColourChain.toOperation k H X) (_ : z = cp) (hz),
          RootedColourChain.ofChains τ z hz = c' := by
        rintro _ _ rfl rfl _
        rfl
      exact key (hu₁.trans hκ.symm) ((congrArg _ hu₂).trans hq₂)
        (keptColourChains_compat k H X d (j.app d v))
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show keptColourDgPoints χ hχ ≫
      pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ from
        pullback.lift_snd _ _ _) d) v).trans ?_
    exact (congrArg _ hv₂).trans hw₂

end LanglandsSpectral

end
