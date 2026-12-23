/-
Two closed oriented manifolds side by side as a pair of structured bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.FusionFieldTheory.Closed.Manifold

/-!
# A disjoint union as the fold of a pair

Let a closed oriented manifold `S` be covered by the images of two closed oriented manifolds `M`
and `N` under disjoint orientation-preserving embeddings of the same dimension.  Then some pair of
disjoint structured bordisms is `M` and `N` in its two entries and `S` in their union, and, lying
strictly between its intervals, it has the faces of an empty pair.

## Main results

* `FusionFieldTheory.exists_pairVertex`: the pair.
-/

open Bundle Module Set Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

omit [NeZero n] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The entry of the image of a tuple under a Segal morphism. -/
theorem gamma_segalMorphism_entry {m : ℕ} {k : Fin n → ℕ} (β : Fin m)
    (c : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k 0) (j : Fin 1) :
    (c.gamma (SegalGamma.segalMorphism m β).hom.toFun).1.2 j = c.1.2 β := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  change (⋃ β' : Fin m, ⋃ (_ : (SegalGamma.segalMorphism m β).hom.toFun β'.succ = Fin.succ 0),
    c.1.2 β') = c.1.2 β
  ext x
  simp only [mem_iUnion, SegalGamma.segalMorphism, InducedCategory.homMk_hom, exists_prop]
  constructor
  · rintro ⟨β', h, hx⟩
    by_cases hb : β' = β
    · exact hb ▸ hx
    · simp [Fin.val_inj, hb] at h
  · exact fun hx => ⟨β, by simp, hx⟩

omit [NeZero n] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The entry of the image of a pair under the fold map is the union of the two. -/
theorem gamma_fold_entry {k : Fin n → ℕ}
    (c : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 2 k 0) (j : Fin 1) :
    (c.gamma SegalGamma.fold.hom.toFun).1.2 j = c.1.2 0 ∪ c.1.2 1 := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  change (⋃ β : Fin 2, ⋃ (_ : SegalGamma.fold.hom.toFun β.succ = Fin.succ 0), c.1.2 β) = _
  ext x
  simp [SegalGamma.fold, Fin.exists_fin_two]

variable {M N S : Type}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [BoundarylessManifold (𝓡∂ n) M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [BoundarylessManifold (𝓡∂ n) N]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S] [BoundarylessManifold (𝓡∂ n) S]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [BoundarylessManifold (𝓡∂ n) S] in
/-- An orientation-preserving map carries positive frames of a structured bordism on its source to
positive frames on its target. -/
theorem exists_positive_basis_of_preservesAt {o : Manifold.Orientation (𝓡∂ n) M}
    {oS : Manifold.Orientation (𝓡∂ n) S} {i : M → S} {m : M}
    (hi : o.PreservesAt oS i m)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) m))
    (hb : b.orientation = o.toFun m) :
    ∃ b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡∂ n) (i m)),
      b'.orientation = oS.toFun (i m) ∧ ∀ k, b' k = mfderiv (𝓡∂ n) (𝓡∂ n) i m (b k) := by
  obtain ⟨A, hA, hor⟩ := hi
  refine ⟨b.map A, ?_, fun k => (Basis.map_apply _ _ _).trans (hA _)⟩
  rw [Basis.orientation_map, hb, ← hor]
  change _ = _root_.Orientation.reindex ℝ _ (Equiv.refl (Fin _)) _
  rw [_root_.Orientation.reindex_refl]
  rfl

/-- **A disjoint union as the fold of a pair.** If `S` is covered by the disjoint images of `M`
and `N` under orientation-preserving embeddings, some pair of structured bordisms has `M` and `N`
as its entries and `S` as its fold, and has the faces of an empty pair. -/
theorem exists_pairVertex
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (oM : Manifold.Orientation (𝓡∂ n) M) (oN : Manifold.Orientation (𝓡∂ n) N)
    (oS : Manifold.Orientation (𝓡∂ n) S) (iM : M → S) (iN : N → S)
    (hM : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ iM) (hN : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ iN)
    (hoM : oM.Preserves oS iM) (hoN : oN.Preserves oS iN)
    (injM : Function.Injective iM) (injN : Function.Injective iN)
    (hdisj : Disjoint (range iM) (range iN)) (hcov : range iM ∪ range iN = univ) :
    ∃ c : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (2 : ℕ)).obj
        (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌,
      PBordStrGamma.IsClosedOrientedManifold pr φ
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
            (SegalGamma.segalMorphism 2 0)).app _).app (op ⦋0⦌) c) M oM ∧
        PBordStrGamma.IsClosedOrientedManifold pr φ
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
            (SegalGamma.segalMorphism 2 1)).app _).app (op ⦋0⦌) c) N oN ∧
        PBordStrGamma.IsClosedOrientedManifold pr φ
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map SegalGamma.fold).app _).app
            (op ⦋0⦌) c) S oS ∧
        ∀ (k' : Fin n → ℕ) (g : ∀ i : Fin n, Fin (k' i + 1) →o Fin (1 + 1)),
          (∃ i, ∀ a b, g i a = g i b) → ∀ β : Fin 2,
            (StableStrTuple.reindex g (c : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 2
              (fun _ => 1) 0)).1.2 β = ∅ := by
  classical
  obtain ⟨r, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := S)
  let Λ : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.prod 0
  have hΛ : Function.Injective Λ := fun a b h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  let j : S → (Fin r → ℝ) × (Fin n → ℝ) := fun m => Λ (e m)
  have hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j := Λ.contMDiff.comp he
  have hinj : Function.Injective j := hΛ.comp hemb.injective
  have hd : ∀ m, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m) := by
    intro m
    change Function.Injective (mfderiv (𝓡∂ n) _ (Λ ∘ e) m)
    rw [mfderiv_comp m Λ.differentiableAt.mdifferentiableAt (he.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, Λ.fderiv]
    exact hΛ.comp (hde m)
  have hbtw : ∀ m i, (aroundZero (n := n) i).b 0 (ExtSimplex.vertex 0) < (j m).2 i ∧
      (j m).2 i < (aroundZero (n := n) i).a 1 (ExtSimplex.vertex 0) := fun m i => by
    simp [j, Λ, aroundZero, IntSimplex.constPair]
  -- the structured bordism on either part
  have part : ∀ (A : Type) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
      [CompactSpace A] [ChartedSpace (EuclideanHalfSpace n) A] [IsManifold (𝓡∂ n) ∞ A]
      [BoundarylessManifold (𝓡∂ n) A] (o : Manifold.Orientation (𝓡∂ n) A) (i : A → S),
      ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ i → Function.Injective i → o.Preserves oS i →
      ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n (fun _ => 1) 0, σ.I = aroundZero ∧
        GraphInf.support (EuclideanSpace ℝ (Fin n)) E σ.graphInf =
          (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) '' range i ∧
        PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ
          (⟨(σ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩,
            fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩) o (j ∘ i) ∧
        ∀ a, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
            (TangentSpace (𝓡∂ n) (i a))) (q : Q), b.orientation = oS.toFun (i a) ∧
          ∀ l, ((Total.toInf ((j (i a)).1, (j (i a)).2, ExtSimplex.vertex 0),
              (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (i a) (b l)).1,
                (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (i a) (b l)).2)),
              (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin l)⟩ :
                TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
    intro A _ _ _ _ _ _ _ o i hi hii hio
    have hji : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (j ∘ i) := hj.comp hi
    have hjinj : Function.Injective (j ∘ i) := hinj.comp hii
    have hcomp : ∀ a, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ i) a =
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (i a)).comp
          (mfderiv (𝓡∂ n) (𝓡∂ n) i a) := fun a =>
      mfderiv_comp a (hj.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
    have hjd : ∀ a, Function.Injective
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ i) a) := fun a => by
      rw [hcomp]
      obtain ⟨L, hL, -⟩ := hio a
      exact (hd (i a)).comp fun v w h => L.injective ((hL v).trans (h.trans (hL w).symm))
    obtain ⟨τ, hτI, hτM⟩ := exists_pBordSimplex_range_of_cuts hji hjinj hjd
      (aroundZero (n := n))
      (fun a l => ⟨((aroundZero l).lt 0 _).trans (hbtw (i a) l).1,
        (hbtw (i a) l).2.trans ((aroundZero l).lt (Fin.last 1) _)⟩) fun a l t h1 h2 => by
      exfalso
      fin_cases t
      · exact not_le.2 (hbtw (i a) l).1 h2
      · exact not_le.2 (hbtw (i a) l).2 h1
    obtain ⟨σ, hσI, hσM, hσ⟩ := exists_strSimplex_range hφ o hji hjinj hjd τ hτM
    refine ⟨σ, hσI.trans hτI, hσM.trans (by rw [← range_comp]; rfl),
      ⟨hji, hjinj, hjd, hσM, ?_, hσ⟩, fun a => ?_⟩
    · intro a l
      change (σ.I l).b 0 _ < _ ∧ _ < (σ.I l).a 1 _
      rw [hσI, hτI]
      exact hbtw (i a) l
    · obtain ⟨b, q, hb, hbq⟩ := hσ a
      obtain ⟨b', hb', hbb'⟩ := exists_positive_basis_of_preservesAt (hio a) b hb
      refine ⟨b', q, hb', fun l => ?_⟩
      have hl := hbq l
      rw [hcomp] at hl
      rw [hbb']
      exact hl
  obtain ⟨σM, hIM, hsM, heM, hfM⟩ := part M oM iM hM injM hoM
  obtain ⟨σN, hIN, hsN, heN, hfN⟩ := part N oN iN hN injN hoN
  have hj' : Function.Injective fun m : S =>
      (Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex (0 : Fin 1)) : TotalInf n 0) :=
    fun a b h => hinj (Prod.ext (extendZero_injective r (congrArg Prod.fst h))
      (congrArg (fun z : TotalInf n 0 => z.2.1) h))
  let c : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 2 (fun _ => 1) 0 :=
    ⟨(aroundZero, ![σM.graphInf, σN.graphInf]),
      ⟨r, Fin.forall_fin_two.2 ⟨⟨σM, hIM, rfl⟩, ⟨σN, hIN, rfl⟩⟩⟩, by
      intro β β' hne
      have hD : Disjoint (GraphInf.support (EuclideanSpace ℝ (Fin n)) E σM.graphInf)
          (GraphInf.support (EuclideanSpace ℝ (Fin n)) E σN.graphInf) := by
        rw [hsM, hsN]
        exact (disjoint_image_iff hj').2 hdisj
      fin_cases β <;> fin_cases β'
      · exact absurd rfl hne
      · exact hD
      · exact hD.symm
      · exact absurd rfl hne⟩
  have hc0 : (c.gamma (SegalGamma.segalMorphism 2 0).hom.toFun).1.2 0 = σM.graphInf :=
    gamma_segalMorphism_entry 0 c 0
  have hc1 : (c.gamma (SegalGamma.segalMorphism 2 1).hom.toFun).1.2 0 = σN.graphInf :=
    gamma_segalMorphism_entry 1 c 0
  have hcF : (c.gamma SegalGamma.fold.hom.toFun).1.2 0 = σM.graphInf ∪ σN.graphInf :=
    gamma_fold_entry c 0
  have hembM : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
        (SegalGamma.segalMorphism 2 0)).app _).app (op ⦋0⦌) c) oM (j ∘ iM) := by
    have heq : c.gamma (SegalGamma.segalMorphism 2 0).hom.toFun =
        (⟨(σM.I, fun _ => σM.graphInf), ⟨r, fun _ => ⟨σM, rfl, rfl⟩⟩,
          fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩ :
            StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0) :=
      Subtype.ext (Prod.ext hIM.symm (funext fun l : Fin 1 => by
        obtain rfl : l = 0 := Subsingleton.elim l 0
        exact hc0))
    change PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ
      (c.gamma (SegalGamma.segalMorphism 2 0).hom.toFun) oM (j ∘ iM)
    exact heq ▸ heM
  have hembN : PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
        (SegalGamma.segalMorphism 2 1)).app _).app (op ⦋0⦌) c) oN (j ∘ iN) := by
    have heq : c.gamma (SegalGamma.segalMorphism 2 1).hom.toFun =
        (⟨(σN.I, fun _ => σN.graphInf), ⟨r, fun _ => ⟨σN, rfl, rfl⟩⟩,
          fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩ :
            StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0) :=
      Subtype.ext (Prod.ext hIN.symm (funext fun l : Fin 1 => by
        obtain rfl : l = 0 := Subsingleton.elim l 0
        exact hc1))
    change PBordStrGamma.IsClosedOrientedManifold.IsEmbedding φ
      (c.gamma (SegalGamma.segalMorphism 2 1).hom.toFun) oN (j ∘ iN)
    exact heq ▸ heN
  refine ⟨c, ⟨hφ, r, _, hembM⟩, ⟨hφ, r, _, hembN⟩,
    ⟨hφ, r, j, hj, hinj, hd, ?_, fun m l => hbtw m l, fun m => ?_⟩, fun k' g hg β => ?_⟩
  · change GraphInf.support (EuclideanSpace ℝ (Fin n)) E
      ((c.gamma SegalGamma.fold.hom.toFun).1.2 0) = _
    rw [hcF]
    refine (image_union _ _ _).trans ?_
    rw [← image_univ, ← hcov, image_union, ← hsM, ← hsN]
    rfl
  · change ∃ (b : Basis _ ℝ _) (q : Q), b.orientation = oS.toFun m ∧
      ∀ l, _ ∈ (c.gamma SegalGamma.fold.hom.toFun).1.2 0
    rw [hcF]
    have hm : m ∈ range iM ∪ range iN := hcov ▸ mem_univ m
    rcases hm with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨b, q, hb, hbq⟩ := hfM a
      exact ⟨b, q, hb, fun l => Or.inl (hbq l)⟩
    · obtain ⟨b, q, hb, hbq⟩ := hfN a
      exact ⟨b, q, hb, fun l => Or.inr (hbq l)⟩
  · obtain ⟨i, hi⟩ := hg
    fin_cases β
    · have h := hembM.reindex_eq_empty g i hi
      change ((c.gamma (SegalGamma.segalMorphism 2 0).hom.toFun).reindex g).1.2 0 = ∅ at h
      rw [← StableStrTuple.gamma_reindex, gamma_segalMorphism_entry] at h
      exact h
    · have h := hembN.reindex_eq_empty g i hi
      change ((c.gamma (SegalGamma.segalMorphism 2 1).hom.toFun).reindex g).1.2 0 = ∅ at h
      rw [← StableStrTuple.gamma_reindex, gamma_segalMorphism_entry] at h
      exact h

end FusionFieldTheory
