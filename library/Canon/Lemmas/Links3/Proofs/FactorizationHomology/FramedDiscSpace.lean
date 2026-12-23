/-
The space of framed embeddings of discs in a framed manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Compatibility
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscImages
import Canon.Published3.FactorizationHomology.FramedDiscs

/-!
# Framed embeddings of discs in a framed manifold

In the proofs a simplex of the space of framed embeddings of `k` discs in a framed submanifold is a
family, `Canon.FramedEmbeddingFamily`, of embeddings and homotopies of framings all of whose
derivatives are continuous in the parameter.  Officially (`Published3.framedDiscSpace`) it is a
continuous family of morphisms of `FactorizationHomology.FrFam`.

## Main results

* `Published3.Links.FramedDiscSpace.exists_isWeakEquivalence`: the simplicial set of the families
  is weakly equivalent to the official space, by a map which is bijective on points.
-/

noncomputable section

namespace Published3.Links.FramedDiscSpace

open CategoryTheory Opposite Canon TopologicalSpace
open FactorizationHomology (FrFam FramedManifold toInf)

variable {n r k l : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Canon.FramedSubmanifold n E}

section Discs

/-- One disc of a family of framed embeddings. -/
def oneDisc (j : FramedEmbeddingFamily M k l) (i : Fin k) : FramedEmbeddingFamily M 1 l where
  toFun _ := j.toFun i
  homotopy := j.homotopy.comp ⟨fun q => (((i, q.1.1.2), q.1.2), q.2), by fun_prop⟩
  smooth _ := j.smooth i
  injective s p q h := Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (congrArg Prod.snd (j.injective s (a₁ := (i, p.2)) (a₂ := (i, q.2)) h) :)
  det_ne_zero _ := j.det_ne_zero _
  homotopy_zero _ := j.homotopy_zero _
  homotopy_one _ := j.homotopy_one i

/-- A family of framed embeddings of `k` discs as a family of discs in the whole manifold. -/
def toDiscs (j : FramedEmbeddingFamily M k l) :
    DiscsInOpens M (SegalGamma.mk k) (OpenTuple.one (⊤ : Opens M.carrier)) l where
  map := SegalGamma.sumMap k
  disc i _ := oneDisc j i
  inside _ _ _ _ _ _ := trivial
  disjoint i i' _ _ hne _ x y s h :=
    hne (congrArg Prod.fst (j.injective s (a₁ := (i, x)) (a₂ := (i', y)) h))

/-- Discs in the whole manifold, none of them omitted, as a family of framed embeddings. -/
def ofDiscs (d : DiscsInOpens M (SegalGamma.mk k) (OpenTuple.one (⊤ : Opens M.carrier)) l)
    (hd : ∀ i, d.map.toFun i ≠ none) : FramedEmbeddingFamily M k l where
  toFun i := (d.disc i (hd i)).toFun 0
  homotopy := ⟨fun q => (d.disc q.1.1.1 (hd _)).homotopy (((0, q.1.1.2), q.1.2), q.2),
    (continuous_prod_of_discrete_left (f := fun p : Fin k × ((Disc n × TopologicalSimplex l) ×
      unitInterval) => (d.disc p.1 (hd _)).homotopy (((0, p.2.1.1), p.2.1.2), p.2.2))).2
      (fun i => (d.disc i (hd i)).homotopy.continuous.comp (by fun_prop)) |>.comp
      (f := fun q : ((Fin k × Disc n) × TopologicalSimplex l) × unitInterval =>
        (q.1.1.1, ((q.1.1.2, q.1.2), q.2))) (by fun_prop)⟩
  smooth i := (d.disc i (hd i)).smooth 0
  injective s p q h := by
    obtain ⟨i, x⟩ := p
    obtain ⟨i', y⟩ := q
    by_cases hi : i = i'
    · subst hi
      exact Prod.ext rfl (congrArg Prod.snd ((d.disc i (hd i)).injective s (a₁ := (0, x))
        (a₂ := (0, y)) h) :)
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hd i)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hd i')
      exact absurd h (d.disjoint i i' (hd i) (hd i') hi (by
        rw [ha, hb]
        exact congrArg some (Subsingleton.elim (α := Fin 1) a b)) x y s)
  det_ne_zero _ := (d.disc _ (hd _)).det_ne_zero _
  homotopy_zero _ := (d.disc _ (hd _)).homotopy_zero _
  homotopy_one i := (d.disc i (hd i)).homotopy_one 0

/-- Families of framed embeddings of `k` discs are families of discs in the whole manifold none of
which is omitted. -/
def discsEquiv : FramedEmbeddingFamily M k l ≃
    {d : DiscsInOpens M (SegalGamma.mk k) (OpenTuple.one (⊤ : Opens M.carrier)) l //
      ∀ i, d.map.toFun i ≠ none} where
  toFun j := ⟨toDiscs j, fun _ => Option.some_ne_none _⟩
  invFun d := ofDiscs d.1 d.2
  left_inv _ := rfl
  right_inv d := Subtype.ext (DiscsInOpens.ext
    (SegalGamma.Hom.ext (funext fun i => by
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (d.2 i)
      exact (congrArg some (Subsingleton.elim (α := Fin 1) _ a)).trans ha.symm))
    fun i _ _ => FramedEmbeddingFamily.ext
      (funext fun a => by rw [Subsingleton.elim (α := Fin 1) a 0]; rfl)
      (ContinuousMap.ext fun ⟨⟨⟨a, x⟩, s⟩, t⟩ => by
        obtain rfl : a = 0 := Subsingleton.elim _ _
        rfl))

end Discs

section Continuous

variable {X : SegalGamma} {U : OpenTuple M.carrier} (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ))
  (hL : Function.Injective L)

/-- A continuous family of discs in open subsets, none of them omitted, as a continuous family of
framed embeddings. -/
def toEmbeddings (d : {d : ContinuousDiscs M X U l // ∀ i, d.map.toFun i ≠ none}) :
    C(TopologicalSimplex l, FramedEmbeddings (SegalGamma.balls n X) (U.pieces L hL)) :=
  ⟨fun s => ⟨d.1.homAt L hL s, fun i => by rw [d.1.index_homAt]; exact d.2 i⟩,
    (d.1.continuous_homAt L hL).subtype_mk _⟩

theorem bijective_toEmbeddings :
    Function.Bijective (toEmbeddings (X := X) (U := U) (l := l) L hL) := by
  constructor
  · exact fun d d' h => Subtype.ext (ContinuousDiscs.homFamily_injective L hL _ _
      (ContinuousMap.ext fun s => congrArg Subtype.val (DFunLike.congr_fun h s)))
  · intro c
    obtain ⟨d, hd⟩ := ContinuousDiscs.homFamily_surjective L hL X U (l := l)
      ⟨fun s => (c s).1, continuous_subtype_val.comp c.continuous⟩
    have h := (c (stdSimplex.vertex 0)).2
    rw [← show d.homAt L hL (stdSimplex.vertex 0) = (c (stdSimplex.vertex 0)).1 from
      DFunLike.congr_fun hd _, d.index_homAt] at h
    exact ⟨⟨d, h⟩, ContinuousMap.ext fun s => Subtype.ext (DFunLike.congr_fun hd s)⟩

end Continuous

variable (k M) (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- Families of framed embeddings of `k` discs as families of discs in the whole manifold. -/
def discsIso : FramedEmbeddingFamily.space M k ≅ DiscsInOpens.space M (SegalGamma.mk k)
    (OpenTuple.one (⊤ : Opens M.carrier)) fun m => ∀ i, m.toFun i ≠ none :=
  NatIso.ofComponents (fun _ => discsEquiv.toIso) fun _ => rfl

/-- Continuous families of discs in open subsets as singular simplices. -/
def embeddingsIso (X : SegalGamma) (U : OpenTuple M.carrier) :
    (ContinuousDiscs.space M X U fun m => ∀ i, m.toFun i ≠ none) ≅
      TopCat.toSSet.obj (TopCat.of (FramedEmbeddings (SegalGamma.balls n X) (U.pieces L hL))) :=
  NatIso.ofComponents (fun K => ((Equiv.ofBijective _ (bijective_toEmbeddings L hL)).trans
    (TopCat.toSSetObjEquiv (TopCat.of
      (FramedEmbeddings (SegalGamma.balls n X) (U.pieces L hL))) K).symm).toIso)
    fun {_ K'} _ => ConcreteCategory.hom_ext _ _ fun _ =>
      (TopCat.toSSetObjEquiv _ K').injective (ContinuousMap.ext fun _ => rfl)

/-- Families of framed embeddings of `k` discs in `M` as singular simplices. -/
def toSimplices : FramedEmbeddingFamily.space M k ⟶ TopCat.toSSet.obj (TopCat.of
    (FramedEmbeddings (SegalGamma.balls n (SegalGamma.mk k))
      ((OpenTuple.one (⊤ : Opens M.carrier)).pieces L hL))) :=
  (discsIso k M).hom ≫ DiscsInOpens.toContinuousMap M _ _ _ ≫ (embeddingsIso M L hL _ _).hom

theorem isWeakEquivalence_toSimplices : IsWeakEquivalence (toSimplices k M L hL) :=
  (IsWeakEquivalence.of_isIso _).comp ((DiscsInOpens.isWeakEquivalence_toContinuousMap M _ _ _).comp
    (IsWeakEquivalence.of_isIso _))

theorem bijective_toSimplices_zero :
    Function.Bijective ((toSimplices k M L hL).app (op (.mk 0))) := by
  refine ((CategoryTheory.isIso_iff_bijective ((embeddingsIso M L hL (SegalGamma.mk k)
    (OpenTuple.one ⊤)).hom.app _)).1 inferInstance).comp (Function.Bijective.comp
      (g := (DiscsInOpens.toContinuousMap M (SegalGamma.mk k) (OpenTuple.one ⊤) _).app _)
      ⟨fun d d' h => Subtype.ext (DiscsInOpens.toContinuous_injective (congrArg Subtype.val h)),
        fun d => ?_⟩ discsEquiv.bijective)
  have hs : ∀ i h, (d.1.disc i h).IsSmooth := fun i h => by
    have he : (d.1.disc i h).extend = fun q => (d.1.disc i h).extend (q.1, stdSimplex.vertex 0) :=
      funext fun q => congrArg (fun s => (d.1.disc i h).extend (q.1, s)) (Subsingleton.elim _ _)
    rw [ContinuousDisc.IsSmooth, he]
    exact Bordism.isSmoothAlongFibres_iff_forall.2 fun m =>
      .of_contDiffOn Metric.isOpen_ball (((d.1.disc i h).smooth _).of_le (mod_cast le_top))
  exact ⟨⟨DiscsInOpens.ofContinuous d.1 hs, d.2⟩,
    Subtype.ext (DiscsInOpens.toContinuous_ofContinuous d.1 hs)⟩

theorem ball_eq_openDisc (n : ℕ) : FramedManifold.ball n = openDisc n := by
  have h : {y : FactorizationHomology.Inf n | y.2 ∈ FactorizationHomology.flatBall n} =
      {y | ‖WithLp.toLp 2 y.2‖ < 1} := Set.ext fun _ => mem_ball_zero_iff
  unfold FramedManifold.ball openDisc
  congr 1

/-- **Framed embeddings of discs in a framed manifold.**  The simplicial set of the families of
framed embeddings of `k` discs in `M` used in the proofs has a weak equivalence to the official
space, bijective on points.  The embedding of a disc is that of the family, and its homotopy of
framings is given by the matrices of the family. -/
theorem exists_isWeakEquivalence :
    ∃ f : FramedEmbeddingFamily.space M k ⟶ framedDiscSpace (M.toFramedManifold L hL) k,
      IsWeakEquivalence f ∧ Function.Bijective (f.app (op (.mk 0))) ∧
      ∀ (l : ℕ) (j : FramedEmbeddingFamily M k l) (s : TopologicalSimplex l) (i : Fin k),
        ∃ e, (TopCat.toSSetObjEquiv _ _ (f.app (op (.mk l)) j) s).1.1 i = Sum.inr ⟨0, e⟩ ∧
          ∀ (p : (openDisc n).support) (x : Disc n), p.1.2 = x.1.ofLp →
            (e.map p).1 = toInf r n (L (j.toFun i x s)) ∧
              ∀ t v, (e.path (p, t)).1 v = (j.homotopy (((i, x), s), t)).mulVec v := by
  unfold framedDiscSpace discFamily
  rw [← M.openPiece_top L hL, ← ball_eq_openDisc]
  refine ⟨toSimplices k M L hL, isWeakEquivalence_toSimplices k M L hL,
    bijective_toSimplices_zero k M L hL, fun l j s i => ⟨_, ContinuousDiscs.homAt_eq_inr L hL
      (toDiscs j).toContinuous i s (0 : Fin 1) rfl, fun p x h => ?_⟩⟩
  obtain rfl : (FactorizationHomology.ballHomeomorph n).symm p = x := Subtype.ext (by
    rw [FactorizationHomology.ballHomeomorph_symm_coe, h]
    rfl)
  exact ⟨rfl, fun t v => FactorizationHomology.matrixUnit_apply _ (FramedDisc.det_ne_zero _ _) v⟩

end Published3.Links.FramedDiscSpace

end
