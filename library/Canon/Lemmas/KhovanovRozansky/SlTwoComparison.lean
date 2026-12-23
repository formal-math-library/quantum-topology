import Canon.Lemmas.KhovanovRozansky.SlTwoCube
import Canon.Lemmas.KhovanovRozansky.LabelRange
import Canon.Lemmas.KhovanovRozansky.LabelClass
import Canon.Lemmas.Khovanov.CubeComparison
import Canon.Lemmas.MatrixFactorization.SplittingHomology
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.CircleCard

/-!
# The complex of a planar link diagram for `n = 2` and the Khovanov bracket of the mirror image

The complex of rational vector spaces of a planar link diagram for `n = 2` is split over the
cube whose vertices are the states of the mirror image together with the labellings of the
circles without crossings. The cohomology classes at a vertex are functions on the labellings
of the circles of the state, and the matrix of the differential consists of non-zero multiples
of the edge maps of the Khovanov cube. Hence, in one parity, the homology of the complex is the
homology of the Khovanov bracket of the mirror image, and in the other parity it vanishes
(`KhovanovRozansky.exists_parity_homology_linkComplex`).
-/

namespace KhovanovRozansky

open complex MatrixFactorization MatrixFactorization.GradedFactorization CategoryTheory

/-- Changing the potential along an equality keeps the cohomology cyclic, for the same ideal
and generator. -/
theorem _root_.MatrixFactorization.GradedFactorization.IsCyclicCohomology.ofEq {ι : Type} {n : ℕ}
    {w w' : MvPolynomial ι ℚ} {X : GradedFactorization ι n w} {I : Ideal (MvPolynomial ι ℚ)}
    {g : X.Gen} (hX : X.IsCyclicCohomology I g) (h : w = w') :
    (X.ofEq h).IsCyclicCohomology I g :=
  hX

section linkSplitting

variable (n : ℕ) (D : Diagram.PD) (o : D.Orientation) (ε : ZMod 2) (j : ℤ) {T : Type} [Fintype T]
  (S : Splitting (complex.Piece.tensorList (complex.pieces n (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)))).2 T)

/-- A vanishing matrix entry of the tensor product of the pieces gives a vanishing matrix entry
of the complex of the link diagram. -/
theorem linkSplitting_mat_eq_zero {t t' : T} (h : S.mat t t' = 0) :
    (linkSplitting n D o ε j S).mat t t' = 0 := by
  refine (Splitting.map_mat _ _ _ _).trans ?_
  rw [Splitting.map_mat, Splitting.map_mat, h, Functor.map_zero]
  exact (congrArg (cohomologyFunctor ε j).map (Functor.map_zero _ _ _)).trans
    (Functor.map_zero _ _ _)

/-- The summands of the complex of a link diagram are the cohomology spaces of the summands of
the tensor product of the pieces, by linear isomorphisms under which a matrix entry of the
differential sends the class of a homogeneous cocycle to the class of its image under the
matrix entry of the tensor product. -/
theorem exists_linkSplitting_linearEquiv :
    ∃ e : ∀ t, ↥((linkSplitting n D o ε j S).obj t) ≃ₗ[ℚ]
        (((S.obj t).ofEq (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).restrict
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))).cohomology ε j,
      ∀ (t t' : T) (w : ↥((linkSplitting n D o ε j S).obj t)) (x : (S.obj t).carrier)
        (hx : ((S.obj t).ofEq (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).IsHomogeneous ε j x)
        (hd : (S.obj t).d x = 0), e t w = closedClass x hx hd →
        ∃ (hx' : ((S.obj t').ofEq (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode D)
            (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).IsHomogeneous ε j
              ((S.mat t t').1 x))
          (hd' : (S.obj t').d ((S.mat t t').1 x) = 0),
          e t' (((linkSplitting n D o ε j S).mat t t').hom w)
            = closedClass ((S.mat t t').1 x) hx' hd' := by
  obtain ⟨e, he⟩ : ∃ e : ∀ t, ↥((linkSplitting n D o ε j S).obj t) ≃ₗ[ℚ]
        (((S.obj t).ofEq (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).restrict
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))).cohomology ε j,
      ∀ t t' w, e t' (((linkSplitting n D o ε j S).mat t t').hom w)
        = cohomologyMap (restrictMap
          ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
          ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
            (linkOrientation D o))
          ((ofEqFunctor (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode D)
            (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).map (S.mat t t'))) ε j
          (e t w) := by
    refine ⟨fun t => (LinearEquiv.refl ℚ ↥((linkSplitting n D o ε j S).obj t) :
      ↥((linkSplitting n D o ε j S).obj t) ≃ₗ[ℚ]
        ↥(ModuleCat.of ℚ ((((S.obj t).ofEq (complex.tensorList_pieces_fst n
          (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).restrict
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))).cohomology ε j))), fun t t' w => ?_⟩
    rw [linkSplitting_mat]
    rfl
  refine ⟨e, fun t t' w x hx hd hw => ?_⟩
  have key := cohomologyMap_closedClass
    (hf := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
      (linkOrientation D o))
    ((ofEqFunctor (complex.tensorList_pieces_fst n
    (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D))
    (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).map (S.mat t t'))
    (ε := ε) (j := j) x hx hd
  exact ⟨_, _, ((he t t' w).trans (congrArg _ hw)).trans key⟩

end linkSplitting

/-- Changing a coordinate of a vertex of a cube from `false` to `true` raises the number of
coordinates `true` by one. -/
theorem card_filter_update_true {n : ℕ} (s : Fin n → Bool) (c : Fin n) (hc : s c = false) :
    (Finset.univ.filter fun c' => Function.update s c true c' = true).card
      = (Finset.univ.filter fun c' => s c' = true).card + 1 := by
  have h : (Finset.univ.filter fun c' => Function.update s c true c' = true)
      = insert c (Finset.univ.filter fun c' => s c' = true) := by
    ext c'
    by_cases hcc : c' = c
    · subst hcc
      simp
    · simp [hcc]
  rw [h, Finset.card_insert_of_notMem]
  simp [hc]

variable (D : Diagram.PD) (o : D.Orientation)

/-- The Khovanov–Rozansky homology of a planar link diagram for `n = 2`, parity by parity: in
one parity `ε₀` the homology of the complex in the degree `-j - n₊ + 2 n₋` is the homology of
the Khovanov bracket of the mirror image in the degree `j`, with the height shifted by `n₋`,
and in the other parity the homology vanishes. Here `n₊` and `n₋` count the crossings that are
positive and negative in the convention of Khovanov and Rozansky. -/
theorem exists_parity_homology_linkComplex (hD : D.IsPlanar) :
    ∃ ε₀ : ZMod 2,
      (∀ i j : ℤ, Nonempty ((linkComplex 2 D o ε₀
          (-j - ((Finset.univ.filter fun c : Fin D.numCrossings =>
              isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
            + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
              isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
          ).homology i ≃ₗ[ℚ]
        KhovanovB.bracketHomology ℚ D.mirror
          (i + ((Finset.univ.filter fun c : Fin D.numCrossings =>
              isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
          j)) ∧
      ∀ i j : ℤ, Subsingleton ((linkComplex 2 D o (ε₀ + 1) j).homology i) := by
  obtain ⟨η, hη, hηc⟩ := exists_checkerboard_sign D o hD
  obtain ⟨S, hSdeg, hV, hzero, hedge⟩ := exists_splitting_mirror D o η hη hηc
  choose G T hT hcyc hker hdegG hparG using hV
  have hD' : D.mirror.IsPlanar := (Diagram.PD.mirror_isPlanar_iff D).2 hD
  have hη' : ∀ e, η e ≠ 0 := fun e h0 => by
    have := hη e
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  -- the parity of the generators does not depend on the vertex
  have hpar : ∀ t t', (S.obj t).parity (G t) = (S.obj t').parity (G t') := by
    intro t t'
    rw [hparG, hparG]
    have h := hD'.numCircles_add_card_mod_two t.1 t'.1
    rw [← D.mirror.card_circle, ← D.mirror.card_circle] at h
    refine (ZMod.natCast_eq_natCast_iff' _ _ 2).2 ?_
    omega
  obtain ⟨ε₀, hε⟩ : ∃ ε₀ : ZMod 2, ∀ t, (S.obj t).parity (G t) = ε₀ :=
    ⟨_, fun t => hpar t ((fun _ => false), fun _ => false)⟩
  refine ⟨ε₀, fun i j => ?_, fun i j => ?_⟩
  · -- the isomorphisms of the summands with the cohomology spaces, for every degree
    choose e he using fun j' : ℤ => exists_linkSplitting_linearEquiv 2 D o ε₀
      (-j' - ((Finset.univ.filter fun c : Fin D.numCrossings =>
          isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
        + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
          isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ)) S
    -- the cohomology classes as functions on labellings
    choose Θ hΘinj hΘrange hΘclass using fun (j' : ℤ)
        (t : D.mirror.State × (Fin D.mirror.loops → Bool)) =>
      IsCyclicCohomology.exists_labelMap
        (f := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        (hf := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))
        (M := (S.obj t).ofEq (complex.tensorList_pieces_fst 2 (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)))
        ((hcyc t).ofEq _) (hT t) rfl (D.mirror.circleOf t.1) η hη' (markEdge D o)
        (loopEdges D.mirror t.2) (hker t) (injOn_circleOf_loopEdges D t.1 t.2)
        (circleOf_markEdge_ne_of_mem_loopEdges D o t.1 t.2) (hε t)
        (-j' - ((Finset.univ.filter fun c : Fin D.numCrossings =>
            isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
          + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
            isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
    -- the scalars of the edges
    have hE : ∀ (t : D.mirror.State × (Fin D.mirror.loops → Bool)) (c : D.mirror.Crossing),
        t.1 c = false → ∃ α : ℚ, α ≠ 0 ∧ ∀ z, (S.obj t).d z = 0 →
          ∀ (Q : MvPolynomial D.mirror.Edge ℚ)
            (ℓ' : D.mirror.Circle (Function.update t.1 c true) → Bool),
          labelCoeff (labelHom (D.mirror.circleOf (Function.update t.1 c true)) η
              (MvPolynomial.rename (markEdge D o)
                ((S.obj (Function.update t.1 c true, t.2)).basis.repr
                  ((S.mat t (Function.update t.1 c true, t.2)).1 z)
                  (G (Function.update t.1 c true, t.2))) * Q)) ℓ'
            = α * ∑ ℓ : D.mirror.Circle t.1 → Bool,
              labelCoeff (labelHom (D.mirror.circleOf t.1) η
                (MvPolynomial.rename (markEdge D o) ((S.obj t).basis.repr z (G t)) * Q)) ℓ *
              (KhovanovB.CubeCommutes.edgeCoeff (D.mirror.circleOf t.1)
                (D.mirror.circleOf (Function.update t.1 c true)) (D.mirror.edgeOf (c, 0))
                (D.mirror.edgeOf (c, 2)) KhovanovB.mulCoeff KhovanovB.comulCoeff ℓ ℓ' : ℚ) := by
      intro t c hc
      obtain ⟨l, l', hl⟩ := hedge t c hc
      refine exists_edge_scalar_crossing D o hD η hη hηc t.1 c hc
        (S.mat t (Function.update t.1 c true, t.2)) hl (hT t) (hcyc t)
        (hcyc (Function.update t.1 c true, t.2)) (hker t)
        (hker (Function.update t.1 c true, t.2)) ?_
      rw [hdegG t, hdegG (Function.update t.1 c true, t.2)]
      have h1 := card_filter_update_true t.1 c hc
      push_cast [h1]
      ring
    choose! α hα hαz using hE
    have hedge' : ∀ (j' : ℤ) (t : D.mirror.State × (Fin D.mirror.loops → Bool))
        (c : D.mirror.Crossing), t.1 c = false →
        ∀ (w : ↥((linkSplitting 2 D o ε₀
          (-j' - ((Finset.univ.filter fun c : Fin D.numCrossings =>
              isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
            + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
              isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
          S).obj t)) (ℓ' : D.mirror.Circle (Function.update t.1 c true) → Bool),
        Θ j' (Function.update t.1 c true, t.2) (e j' (Function.update t.1 c true, t.2)
          (((linkSplitting 2 D o ε₀ _ S).mat t (Function.update t.1 c true, t.2)).hom w)) ℓ'
          = α t c * ∑ ℓ : D.mirror.Circle t.1 → Bool, Θ j' t (e j' t w) ℓ *
            (KhovanovB.CubeCommutes.edgeCoeff (D.mirror.circleOf t.1)
              (D.mirror.circleOf (Function.update t.1 c true)) (D.mirror.edgeOf (c, 0))
              (D.mirror.edgeOf (c, 2)) KhovanovB.mulCoeff KhovanovB.comulCoeff ℓ ℓ' : ℚ) := by
      intro j' t c hc w ℓ'
      obtain ⟨x, hx, hd, hw⟩ := exists_closedClass_eq (e j' t w)
      obtain ⟨hx', hd', hcl⟩ := he j' t (Function.update t.1 c true, t.2) w x hx hd hw.symm
      rw [hcl, ← hw]
      refine (congrFun (hΘclass j' (Function.update t.1 c true, t.2) _ hx' hd') ℓ').trans ?_
      refine (hαz t c hc x hd _ ℓ').trans ?_
      rw [hΘclass j' t x hx hd]
      rfl
    obtain ⟨φ⟩ := KhovanovB.nonempty_subquotient_linearEquiv_bracketHomology D.mirror
      (KhovanovB.isMergeSplit_of_isPlanar hD')
      ((Finset.univ.filter fun c : Fin D.numCrossings =>
        isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ)
      (fun j' t => ↥((linkSplitting 2 D o ε₀
        (-j' - ((Finset.univ.filter fun c : Fin D.numCrossings =>
            isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
          + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
            isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
        S).obj t))
      (fun j' t t' => ((linkSplitting 2 D o ε₀
        (-j' - ((Finset.univ.filter fun c : Fin D.numCrossings =>
            isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
          + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
            isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
        S).mat t t').hom)
      (fun j' x => (linkSplitting 2 D o ε₀ _ S).total_total x)
      S.deg hSdeg
      (fun j' t => (Θ j' t).comp (e j' t).toLinearMap)
      (fun j' t => (hΘinj j' t).comp (e j' t).injective)
      (fun j' t F => by
        rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), hΘrange j' t F]
        exact forall_congr' fun ℓ => imp_congr Iff.rfl
          (labelRange_iff D o t.1 t.2 ℓ j' _ _ _ (hdegG t)))
      (fun s u c => α (s, u) c)
      (fun s u c hc => hα (s, u) c hc)
      (fun j' t t' H => by
        rw [linkSplitting_mat_eq_zero 2 D o _ _ S (hzero t t' H)]
        rfl)
      (fun j' t c hc w ℓ' => hedge' j' t c hc w ℓ')
      i j
    exact ⟨((linkSplitting 2 D o _ _ S).homologyEquiv i).trans φ⟩
  · have hsub : ∀ t, Subsingleton ↥((linkSplitting 2 D o (ε₀ + 1) j S).obj t) := by
      intro t
      obtain ⟨e, -⟩ := exists_linkSplitting_linearEquiv 2 D o (ε₀ + 1) j S
      have hne : ((S.obj t).ofEq (complex.tensorList_pieces_fst 2 (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).parity (G t) ≠ ε₀ + 1 := by
        intro h
        have h' := (hε t).symm.trans h
        simp at h'
      have := IsCyclicCohomology.subsingleton_cohomology
        (f := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
        (hf := (Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
          (linkOrientation D o))
        (M := (S.obj t).ofEq (complex.tensorList_pieces_fst 2 (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
          (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))) ((hcyc t).ofEq _) hne j
      exact (e t).toEquiv.subsingleton
    have h1 : Subsingleton (∀ t, ↥((linkSplitting 2 D o (ε₀ + 1) j S).obj t)) := inferInstance
    exact ((linkSplitting 2 D o _ j S).homologyEquiv i).toEquiv.subsingleton

end KhovanovRozansky
