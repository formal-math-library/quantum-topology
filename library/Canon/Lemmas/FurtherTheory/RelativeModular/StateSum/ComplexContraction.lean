/-
The contraction of the modified 6j-symbols of a complex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ComplexLabelling
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Contraction
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.GluedMaps

/-!
# The contraction of the symbols of a complex

Coherent labelled graphs with generic simple colours give one number: the modified 6j-symbols
contracted along the faces by dual systems of vectors at the frames. Any dual system computes it
and isomorphisms of the ends that respect the evaluations and agree across the faces keep it.

## Main definitions

* `SpineCalculus.TetComplex.frameForm`: the symbol as a form in the vectors at the frame.
* `SpineCalculus.TetComplex.sidePairing`: the pairing of the two sides of a face.
* `SpineCalculus.TetComplex.labelledContraction`: the contracted number.

## Main results

* `SpineCalculus.TetComplex.labelledContraction_eq_sum`: any symmetrised dual system computes it.
* `SpineCalculus.TetComplex.labelledContraction_congr`: isomorphisms of the ends keep it.
-/

open CategoryTheory MonoidalCategory StringDiagram
open scoped Classical

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TetrahedralLabelling

namespace TetComplex

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}
  (hC : IsAmbidextrousSpherical k 𝒞 X d) {K : TetComplex} {L : K.Tet → TetrahedralLabelling C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The frame at a vertex starts at it. -/
theorem frame_apply_zero : ∀ a : Fin 4, (frame a).1 0 = a := by decide

variable (hL : ∀ t a b h, IsGenericSimple k 𝒞 X ((L t).edgeEnd a b h).1)

/-- The modified 6j-symbol of a tetrahedron as a form in the vectors at the frame. -/
noncomputable def frameForm (t : K.Tet) :
    MultilinearMap k (fun a => (L t).multiplicitySpace (frame a)) k :=
  (hC.isTrivalentAmbidextrous.exists_multilinearMap_frame (L t) (hL t)).choose

/-- The form at the values of a family is the symbol. -/
theorem frameForm_apply (t : K.Tet) (x : ∀ τ, (L t).multiplicitySpace τ) :
    frameForm hC hL t (fun a => x (frame a)) = (L t).modifiedSixJ k (IsGenericSimple k 𝒞 X) d x :=
  ((hC.isTrivalentAmbidextrous.exists_multilinearMap_frame (L t) (hL t)).choose_spec x).symm

variable (hco : K.IsCoherent L)

/-- The pairing of the vectors at the frames of the two sides of a face. -/
noncomputable def sidePairing (f : K.Face) :
    (L (K.side (f, false)).1).multiplicitySpace (frame (K.side (f, false)).2) →ₗ[k]
      (L (K.side (f, true)).1).multiplicitySpace (frame (K.side (f, true)).2) →ₗ[k] k :=
  (thetaPairingLinearMap hC (hL _ _ _ _)).compl₂
    ((Linear.rightComp k _ (eqToHom (congrArg (fun l => rowObj (endRow id l))
        (ends_partnerFirstEdge (K.sign_perm f) (hco f) _ (frame_apply_zero _))))).comp
      ((L (K.side (f, true)).1).carry (frame (K.side (f, true)).2)
        (partnerFirstEdge (K.perm f) (K.sign_perm f) (frame (K.side (f, false)).2))
        (by
          change K.perm f ((frame (K.side (f, false)).2).1 0) = _
          rw [frame_apply_zero, frame_apply_zero, K.perm_apex])))

/-- On symmetrised families the pairing of a face is that of the glued vertices at any first
edge. -/
theorem sidePairing_eq_vertexPairing (f : K.Face)
    {x : ∀ τ, (L (K.side (f, false)).1).multiplicitySpace τ}
    {y : ∀ τ, (L (K.side (f, true)).1).multiplicitySpace τ}
    (hx : (L (K.side (f, false)).1).IsSymmetrized x) (hy : (L (K.side (f, true)).1).IsSymmetrized y)
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = (K.side (f, false)).2) :
    sidePairing hC hL hco f (x (frame (K.side (f, false)).2)) (y (frame (K.side (f, true)).2)) =
      vertexPairing (IsGenericSimple k 𝒞 X) d (K.sign_perm f) (hco f) x y τ hτ := by
  refine Eq.trans ?_ (vertexPairing_eq_of_apply_zero_eq (K.sign_perm f) (hco f)
    hC.isTrivalentAmbidextrous (fun b hb => hL _ _ b hb) hx hy τ _ hτ (frame_apply_zero _))
  unfold vertexPairing
  refine congrArg (fun z => thetaPairing k _ d (x (frame (K.side (f, false)).2))
    (z ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
        (ends_partnerFirstEdge (K.sign_perm f) (hco f) _ (frame_apply_zero _))))) ?_
  exact (hy.eq_carry _ _ _).symm

/-- Some dual system of vectors at the frames exists. -/
theorem exists_isDualSystem :
    ∃ (n : K.Face → ℕ) (vec : ∀ t a, ℕ → (L t).multiplicitySpace (frame a)),
      IsDualSystem K.side (sidePairing hC hL hco) n vec := by
  choose n x y hx hy hxs hys hxy using fun f => exists_vertexDualFamilies (K.sign_perm f) (hco f)
    hC fun b hb => hL _ _ b hb
  let V : K.Face × Bool → Type v := fun p =>
    ℕ → (L (K.side p).1).multiplicitySpace (frame (K.side p).2)
  let w : ∀ p, V p := fun p => match p with
    | (f, false) => fun i => if h : i < n f then x f ⟨i, h⟩ (frame _) else 0
    | (f, true) => fun i => if h : i < n f then y f ⟨i, h⟩ (frame _) else 0
  let vec : ∀ t a, ℕ → (L t).multiplicitySpace (frame a) := fun t a i =>
    (congrArg (fun q : K.Tet × Fin 4 => (L q.1).multiplicitySpace (frame q.2))
      (K.side.apply_symm_apply (t, a))).mp (w (K.side.symm (t, a)) i)
  have hvec : ∀ p i, vec (K.side p).1 (K.side p).2 i = w p i := by
    intro p i
    have key : ∀ (q : K.Face × Bool) (h : q = p)
        (e : (L (K.side q).1).multiplicitySpace (frame (K.side q).2) =
          (L (K.side p).1).multiplicitySpace (frame (K.side p).2)),
        e.mp (w q i) = w p i := by
      intro q h e
      subst h
      rfl
    exact key _ (K.side.symm_apply_apply p) _
  refine ⟨n, vec, fun f i hi j hj => ?_, fun t a v => ?_⟩
  · rw [hvec (f, false), hvec (f, true)]
    simp only [w, dif_pos hi, dif_pos hj]
    rw [sidePairing_eq_vertexPairing hC hL hco f (hx f ⟨i, hi⟩) (hy f ⟨j, hj⟩) _
      (frame_apply_zero _)]
    refine (hxy f _ _ _ _).trans ?_
    simp [Fin.ext_iff]
  · obtain ⟨⟨f, s⟩, hp⟩ := K.side.surjective (t, a)
    obtain rfl : (K.side (f, s)).1 = t := congrArg Prod.fst hp
    obtain rfl : (K.side (f, s)).2 = a := congrArg Prod.snd hp
    obtain ⟨z, hz, rfl⟩ := exists_symmetrized k (L (K.side (f, s)).1) _ v
    cases s
    · obtain ⟨c, hc⟩ := hxs f z hz
      refine ⟨fun i => if h : i < n f then c ⟨i, h⟩ else 0, ?_⟩
      simp only [Prod.mk.eta, Equiv.symm_apply_apply, hvec (f, false)]
      rw [hc _ (frame_apply_zero _), Finset.sum_range]
      simp [w]
    · obtain ⟨c, hc⟩ := hys f z hz
      refine ⟨fun i => if h : i < n f then c ⟨i, h⟩ else 0, ?_⟩
      simp only [Prod.mk.eta, Equiv.symm_apply_apply, hvec (f, true)]
      rw [hc _ ((frame_apply_zero _).trans (K.perm_apex f).symm), Finset.sum_range]
      simp [w]

/-- The modified 6j-symbols of the tetrahedra contracted along the faces. -/
noncomputable def labelledContraction : k :=
  contract K.side (frameForm hC hL) (exists_isDualSystem hC hL hco).choose
    (exists_isDualSystem hC hL hco).choose_spec.choose

/-- Any dual system computes the contraction. -/
theorem labelledContraction_eq {n : K.Face → ℕ}
    {vec : ∀ t a, ℕ → (L t).multiplicitySpace (frame a)}
    (h : IsDualSystem K.side (sidePairing hC hL hco) n vec) :
    labelledContraction hC hL hco = contract K.side (frameForm hC hL) n vec :=
  h.contract_eq _ (exists_isDualSystem hC hL hco).choose_spec.choose_spec

/-- Symmetrised families that form a dual system at the frames give the contraction as a sum of
products of symbols. -/
theorem labelledContraction_eq_sum {n : K.Face → ℕ}
    {x : ∀ t, Fin 4 → ℕ → ∀ τ, (L t).multiplicitySpace τ}
    (hx : IsDualSystem K.side (sidePairing hC hL hco) n fun t a i => x t a i (frame a)) :
    labelledContraction hC hL hco =
      ∑ r ∈ Fintype.piFinset fun f => Finset.range (n f),
        ∏ t, (L t).modifiedSixJ k (IsGenericSimple k 𝒞 X) d fun τ =>
          x t (τ.1 0) (r (K.faceOf t (τ.1 0))) τ := by
  refine (labelledContraction_eq hC hL hco hx).trans (Finset.sum_congr ?_ fun r _ =>
    Finset.prod_congr rfl fun t _ => ?_)
  · congr
  rw [← frameForm_apply hC hL t]
  refine congrArg _ (funext fun a => ?_)
  rw [frame_apply_zero]
  rfl

variable {L' : K.Tet → TetrahedralLabelling C}
  (hL' : ∀ t a b h, IsGenericSimple k 𝒞 X ((L' t).edgeEnd a b h).1) (hco' : K.IsCoherent L')

attribute [local instance] edgePairing

/-- Isomorphisms of the ends that respect the evaluations and agree across the faces keep the
contraction. -/
theorem labelledContraction_congr (u : ∀ t a b h, (L t).edgeObj a b h ≅ (L' t).edgeObj a b h)
    (hu : ∀ t a b (h : a ≠ b), ((u t a b h).hom ⊗ₘ (u t b a h.symm).hom) ≫
      ε_ ((L' t).edgeObj b a h.symm) ((L' t).edgeObj a b h) =
        ε_ ((L t).edgeObj b a h.symm) ((L t).edgeObj a b h))
    (hglue : ∀ f b (h : (K.side (f, false)).2 ≠ b),
      (u (K.side (f, true)).1 (K.perm f (K.side (f, false)).2) (K.perm f b)
          ((K.perm f).injective.ne h)).hom =
        eqToHom (congrArg (signedEnd id) (edgeEnd_glued (hco f) b h)) ≫
          (u (K.side (f, false)).1 b (K.side (f, false)).2 h.symm).hom ≫
            eqToHom (congrArg (signedEnd id) (edgeEnd_glued (hco' f) b h).symm)) :
    labelledContraction hC hL' hco' = labelledContraction hC hL hco := by
  obtain ⟨n, vec, hvec⟩ := exists_isDualSystem hC hL hco
  obtain ⟨n', vec', hvec'⟩ := exists_isDualSystem hC hL' hco'
  rw [labelledContraction_eq hC hL hco hvec, labelledContraction_eq hC hL' hco' hvec']
  refine hvec.contract_map _ hvec' (fun t a => vertexMapLinearMap (u t) (frame a))
    (fun t a => surjective_vertexMap (u t) (frame a)) (fun f v w => ?_) fun t v => ?_
  · obtain ⟨x, hx, rfl⟩ := exists_symmetrized k (L (K.side (f, false)).1) _ v
    obtain ⟨y, hy, rfl⟩ := exists_symmetrized k (L (K.side (f, true)).1) _ w
    rw [sidePairing_eq_vertexPairing hC hL hco f hx hy _ (frame_apply_zero _)]
    exact (sidePairing_eq_vertexPairing hC hL' hco' f (isSymmetrized_vertexMap (u _) hx)
      (isSymmetrized_vertexMap (u _) hy) _ (frame_apply_zero _)).trans
        (vertexPairing_vertexMap hC (K.sign_perm f) (hco f) (hco' f) (fun b hb => hL _ _ b hb)
          (fun b hb => hL' _ _ b hb) (u _) (u _) (hu _) (hglue f) x y _ (frame_apply_zero _))
  · obtain ⟨⟨x, hx⟩, hxv⟩ := ((L t).bijective_symmetrized (k := k) frame frame_apply_zero).2 v
    subst hxv
    rw [frameForm_apply hC hL t x]
    refine (frameForm_apply hC hL' t fun τ => vertexMap (u t) τ (x τ)).trans
      (modifiedSixJ_vertexMap (u t) (hL t 2 0 _) (hL' t 2 0 _) ?_ (hu t) x)
    rw [← (isGenericSimple_signedEnd hC _ (hL t 2 0 (vertex_ne rfl))).2,
      ← (isGenericSimple_signedEnd hC _ (hL' t 2 0 (vertex_ne rfl))).2]
    exact hC.dim_eq_of_iso _ _ (isGenericSimple_signedEnd hC _ (hL t 2 0 _)).1
      (isGenericSimple_signedEnd hC _ (hL' t 2 0 _)).1 (u t 2 0 _)

end TetComplex

end SpineCalculus
