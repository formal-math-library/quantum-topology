/-
Ribbon graphs in the connecting manifold of a world sheet.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.FlatSquares
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.SpaceBasis

/-!
# Ribbon graphs in a connecting manifold

Three ways to get a ribbon graph in the connecting manifold of a double: from a draft whose ribbons
lie there, and from a square or a framed arc embedded there.

## Main definitions

* `FurtherTheory.ConnectingGraph.ofDraft`: the ribbon graph of a draft.
* `FurtherTheory.ConnectingGraph.ofSquare`: an embedded square as a coupon without ribbons.
* `FurtherTheory.ConnectingGraph.ofArc`: a framed arc as a ribbon without coupons.

## Main results

* `FurtherTheory.ConnectingGraph.exists_basis`: positive triples of `X × ℝ` are recognised by a
  determinant.
-/

open CategoryTheory MonoidalCategory Set Module DefectTQFT DefectTQFT.FRS
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FurtherTheory.ConnectingGraph

section Surface

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

theorem spaceSquareDeriv_zero (g : ℝ × ℝ → X) (q v : ℝ × ℝ) :
    spaceSquareDeriv g (fun _ => 0) q v = (squareDeriv g q v, 0) := by
  simp [spaceSquareDeriv]

/-- The derivative of a square of `X × ℝ`. -/
theorem mfderivWithin_square {g : ℝ × ℝ → X} {t : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g unitSquare)
    (ht : ContDiffWithinAt ℝ ∞ t unitSquare q) (v : ℝ × ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => (g q, t q)) unitSquare q v =
      spaceSquareDeriv g t q v := by
  have h1 := (hg q hq).mdifferentiableWithinAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 := ht.contMDiffWithinAt.mdifferentiableWithinAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [(h1.hasMFDerivWithinAt.prodMk h2.hasMFDerivWithinAt).mfderivWithin
    (FlatDisc.uniqueDiff_square hq).uniqueMDiffWithinAt, spaceSquareDeriv,
    ← mfderivWithin_eq_fderivWithin]
  rfl

/-- A linear map of the plane is injective if it is regular on the two axes. -/
theorem injective_iff_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (L : ℝ × ℝ →ₗ[ℝ] V) :
    Function.Injective L ↔ LinearIndependent ℝ ![L (1, 0), L (0, 1)] := by
  rw [LinearIndependent.pair_iff, injective_iff_map_eq_zero]
  refine ⟨fun h a b hab => ?_, fun h q hq => ?_⟩
  · exact Prod.mk.inj (h (a, b) (by rw [← hab, ← map_smul, ← map_smul, ← map_add]; simp))
  · obtain ⟨h1, h2⟩ := h q.1 q.2 (by rw [← hq, ← map_smul, ← map_smul, ← map_add]; simp)
    exact Prod.ext h1 h2

variable [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {p : X × ℝ}

/-- In the basis made of a positive pair of the surface and the upward vector, positive triples are
recognised by their determinant. -/
theorem exists_basis {u v : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair o p.1 u v) :
    ∃ c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ), ⇑c = ![(u, 0), (v, 0), (0, 1)] ∧
      ∀ x y z, IsPositiveTriple o p x y z ↔ 0 < c.det ![x, y, z] := by
  obtain ⟨c, hc, hp⟩ := exists_spaceBasis h
  refine ⟨c, hc, fun x y z => ⟨fun ⟨b, hb, ho⟩ => ?_, fun h0 => ?_⟩⟩
  · exact ((hp b).1 ho).trans_eq (congrArg c.det (funext fun i => hb _))
  · obtain ⟨hli, hsp⟩ := c.is_basis_iff_det.2 (Ne.isUnit h0.ne')
    let b := (Basis.mk hli hsp.ge).reindex (finCongr finrank_space.symm)
    have hb (i) : b i = ![x, y, z] (Fin.cast finrank_space i) :=
      ((Basis.mk hli hsp.ge).reindex_apply _ i).trans (congrFun (Basis.coe_mk hli hsp.ge) _)
    exact ⟨b, hb, (hp b).2 (h0.trans_eq
      (congrArg c.det (funext fun i => (hb (Fin.cast finrank_space.symm i)).symm)))⟩

/-- The front side of a square in a slice with its white side up is the upper one. -/
theorem isPositiveTriple_iff {u v : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair o p.1 u v)
    (w : EuclideanSpace ℝ (Fin 2) × ℝ) : IsPositiveTriple o p (u, 0) (v, 0) w ↔ 0 < w.2 := by
  obtain ⟨c, hc, hp⟩ := exists_basis h
  have h1 : ![(u, (0 : ℝ)), (v, 0), w] = ![c 0, c 1, w] := by rw [hc]; rfl
  have h2 : w.2 = c.repr w 2 := by
    conv_lhs => rw [← c.sum_repr w, Fin.sum_univ_three, hc]
    simp
  rw [hp, h1, h2, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]

/-- The front side of a standing square whose lower edge runs along `v` is that of `u`. -/
theorem isPositiveTriple_side {u v : EuclideanSpace ℝ (Fin 2)} (h : IsPositivePair o p.1 u v)
    {b : ℝ} (hb : 0 < b) : IsPositiveTriple o p (v, 0) (0, b) (u, 0) := by
  obtain ⟨c, hc, hp⟩ := exists_basis h
  refine (hp _ _ _).2 ?_
  have h1 : ![(v, (0 : ℝ)), (0, b), (u, 0)] = ![c 1, b • c 2, c 0] := by
    rw [hc]
    ext i <;> fin_cases i <;> simp
  rw [h1, Basis.det_apply, Matrix.det_fin_three]
  simpa [Basis.toMatrix_apply] using hb

/-- What is attached to a square in the slice `t = 0` is attached to it in space. -/
theorem isAttachedOver_zero {f : ℝ → X × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {g : ℝ × ℝ → X} {e top : Bool} {x : ℝ} (h : IsAttachedAt f ν g e top x)
    (hg : IsPositivePair o (g (x, level top)) (squareDeriv g (x, level top) (1, 0))
      (squareDeriv g (x, level top) (0, 1))) :
    IsAttachedOver o f ν g (fun _ => 0) e top x := by
  obtain ⟨h1, ⟨a, β, hβ, h2⟩, h3⟩ := h
  refine ⟨h1, ⟨a, β, hβ, h2.trans ?_⟩, ?_⟩
  · simp only [spaceSquareDeriv_zero]
    exact Prod.ext rfl (by simp)
  · simp only [spaceSquareDeriv_zero]
    rw [h3]
    exact (isPositiveTriple_iff hg _).2 one_pos

end Surface

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- A draft whose ribbons lie in the connecting manifold of `D`, their free ends alone on its
boundary, as a ribbon graph there. -/
def ofDraft (N : Network X) (D : Double X) (h : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (N.strand r s).2 ^ 2 ≤ D.height (N.strand r s).1 ∧
      ((N.strand r s).2 ^ 2 = D.height (N.strand r s).1 ↔
        ∃ e, s = level e ∧ N.graph.IsFree (r, e))) : Network X (some D) where
  graph := N.graph
  colouring := N.colouring
  kind _ _ := 0
  strand := N.strand
  framing := N.framing
  plaque := N.plaque
  dir_eq := N.dir_eq
  annular_eq := N.annular_eq
  strand_contMDiffOn := N.strand_contMDiffOn
  framing_continuousOn := N.framing_continuousOn
  framing_independent r s hs := ⟨N.framing_independent r s hs, h r s hs⟩
  plaque_contMDiffOn := N.plaque_contMDiffOn
  plaque_interior := N.plaque_interior
  plaque_positive c q hq := by
    refine ⟨contDiffWithinAt_const, ?_, ?_⟩
    · have h1 := LinearIndependent.pair_iff.1
        (linearIndependent_of_isPositivePair (N.plaque_positive c q hq))
      exact LinearIndependent.pair_iff.2 fun a b hab => h1 a b (congrArg Prod.fst hab)
    · show (0 : ℝ) ^ 2 < _
      rw [zero_pow two_ne_zero]
      have h0 := N.plaque_interior c q hq
      rw [← ModelWithCorners.compl_boundary] at h0
      exact (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h1 =>
        h0 ((D.isBoundaryDefining.eq_zero_iff _).1 h1)
  plaque_injective c c' q hq q' hq' e := N.plaque_injective c c' q hq q' hq' e.1
  strand_injective := N.strand_injective
  strand_plaque := N.strand_plaque
  legs_attached c top := by
    obtain ⟨xs, hs, hI, hF⟩ := N.legs_attached c top
    refine ⟨xs, hs, hI, List.forall₂_iff_get.2 ⟨hF.length_eq, fun i hi hi' => ?_⟩⟩
    refine isAttachedOver_zero (List.Forall₂.get hF hi hi') (N.plaque_positive c _ ?_)
    have := hI _ (List.getElem_mem hi')
    cases top <;> simp [unitSquare, level, this.1.le, this.2.le]

/-- A square embedded in the connecting manifold of `D`, as a coupon without ribbons. -/
def ofSquare (D : Double X) (g : ℝ × ℝ → X.carrier) (t : ℝ × ℝ → ℝ)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g unitSquare) (ht : ContDiffOn ℝ ∞ t unitSquare)
    (hr : ∀ q ∈ unitSquare,
      LinearIndependent ℝ ![spaceSquareDeriv g t q (1, 0), spaceSquareDeriv g t q (0, 1)])
    (hi : InjOn (fun q => (g q, t q)) unitSquare)
    (hD : ∀ q ∈ unitSquare, t q ^ 2 < D.height (g q)) : Network X (some D) where
  graph :=
    { ribbons := 0, coupons := 1, dir := fun _ => true, annular := fun _ => false
      legs := fun _ _ => []
      legs_nodup := fun _ _ => List.nodup_nil
      legs_disjoint := fun _ _ _ _ _ => List.disjoint_nil_left _
      annular_not_leg := fun r => isEmptyElim r }
  colouring := ⟨isEmptyElim, fun _ => 𝟙 (𝟙_ C)⟩
  kind _ := t
  strand := isEmptyElim
  framing := isEmptyElim
  plaque _ := g
  dir_eq := isEmptyElim
  annular_eq := isEmptyElim
  strand_contMDiffOn r := isEmptyElim r
  framing_continuousOn r := isEmptyElim r
  framing_independent r := isEmptyElim r
  plaque_contMDiffOn _ := hg
  plaque_interior _ q hq := by
    have h0 := (sq_nonneg (t q)).trans_lt (hD q hq)
    rw [← ModelWithCorners.compl_boundary]
    exact fun h => h0.ne' ((D.isBoundaryDefining.eq_zero_iff _).2 h)
  plaque_positive _ q hq := ⟨ht q hq, hr q hq, hD q hq⟩
  plaque_injective c c' q hq q' hq' e :=
    ⟨Subsingleton.elim (α := Fin 1) c c', hi hq hq' (Prod.ext e.1 e.2)⟩
  strand_injective r := isEmptyElim r
  strand_plaque r := isEmptyElim r
  legs_attached _ _ := ⟨[], List.sortedLT_iff_pairwise.2 .nil, by simp, .nil⟩

/-- A single ribbon with two free ends. -/
abbrev arcGraph : RibbonGraphB where
  ribbons := 1
  coupons := 0
  dir _ := true
  annular _ := false
  legs := isEmptyElim
  legs_nodup c := isEmptyElim c
  legs_disjoint c := isEmptyElim c
  annular_not_leg _ _ c := isEmptyElim c

theorem exists_end_iff {G : RibbonGraphB} {r : Fin G.ribbons} (h : ∀ e, G.IsFree (r, e)) (s : ℝ) :
    (∃ e, s = level e ∧ G.IsFree (r, e)) ↔ s = 0 ∨ s = 1 := by
  simp [h, level]

/-- A framed arc across the connecting manifold of `D`, as a ribbon coloured `A`. -/
def ofArc (D : Double X) (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) (hi : InjOn f (Icc 0 1))
    (hν : ContinuousOn (fun s => (⟨f s, ν s⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s])
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, (f s).2 ^ 2 ≤ D.height (f s).1 ∧
      ((f s).2 ^ 2 = D.height (f s).1 ↔ s = 0 ∨ s = 1)) : Network X (some D) where
  graph := arcGraph
  colouring := ⟨fun _ => A, fun c => isEmptyElim c⟩
  kind := isEmptyElim
  strand _ := f
  framing _ := ν
  plaque := isEmptyElim
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn _ := hf
  framing_continuousOn _ := hν
  framing_independent _ s hs := ⟨hl s hs, (hD s hs).1, (hD s hs).2.trans
    (exists_end_iff (G := arcGraph) (fun _ => ⟨rfl, fun c => isEmptyElim c⟩) s).symm⟩
  plaque_contMDiffOn c := isEmptyElim c
  plaque_interior c := isEmptyElim c
  plaque_positive c := isEmptyElim c
  plaque_injective c := isEmptyElim c
  strand_injective r r' _ hs _ hs' e := ⟨Subsingleton.elim (α := Fin 1) r r', hi hs hs' e⟩
  strand_plaque _ c := isEmptyElim c
  legs_attached c := isEmptyElim c

end FurtherTheory.ConnectingGraph
