/-
Ideal triangulations with vertex orders that agree on the faces, as decorated cycles.
-/
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Comparison
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Ideal triangulations with agreeing vertex orders

If the orders of the vertices of the tetrahedra agree on the faces, the lifts of the tetrahedra in
these orders are a decorated cycle themselves, without a subdivision.  So the signed sum of the
values of its tetrahedra is that of an ordered triangulation, for every function that satisfies the
lifted five-term relation.

## Main results

* `FurtherNotions.UnorderedGluing.IsCompleted.isDecoratedCycle_order`
* `FurtherNotions.UnorderedGluing.IsCompleted.relativeClass_order`
* `FurtherNotions.UnorderedGluing.IsLifted.sum_order`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp Hyperbolic Hyperbolic.CompleteStructure DecoratedSimplex
  TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping QuantumHyperbolic
open scoped MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

/-! ### Permutations of the vertices -/

/-- The affine map of the tetrahedron that permutes its vertices. -/
def permCell (π : Equiv.Perm (Fin 4)) : C(Splx 3, Splx 3) :=
  ⟨stdSimplex.map π, stdSimplex.continuous_map _⟩

theorem permCell_injective (π : Equiv.Perm (Fin 4)) : Function.Injective (permCell π) :=
  fun x y h => by
    ext k
    have e : stdSimplex.map π x (π k) = stdSimplex.map π y (π k) :=
      congrArg (fun z : Splx 3 => z (π k)) h
    rwa [map_perm_apply, map_perm_apply, Equiv.symm_apply_apply] at e

/-- The same map in coordinates. -/
def permMap (π : Equiv.Perm (Fin 4)) (u : E3) : E3 :=
  ofBary fun k => bary u (π.symm k)

theorem bary_permMap (π : Equiv.Perm (Fin 4)) (u : E3) :
    bary (permMap π u) = fun k => bary u (π.symm k) :=
  bary_ofBary ((Equiv.sum_comp π.symm (Hyperbolic.bary u)).trans (by
    simp [Hyperbolic.bary, Fin.sum_univ_succ]))

theorem permMap_mul (π π' : Equiv.Perm (Fin 4)) : permMap (π * π') = permMap π ∘ permMap π' :=
  funext fun u => by
    rw [Function.comp_apply, permMap, permMap, bary_permMap]
    rfl

theorem permMap_mem {π : Equiv.Perm (Fin 4)} {u : E3} (hu : u ∈ Hyperbolic.openSimplex) :
    permMap π u ∈ Hyperbolic.openSimplex :=
  mem_openSimplex_iff.2 fun k => by
    rw [bary_permMap]
    exact mem_openSimplex_iff.1 hu _

theorem simplexRetract_permMap {π : Equiv.Perm (Fin 4)} {u : E3} (hu : u ∈ Hyperbolic.openSimplex) :
    simplexRetract (permMap π u) = permCell π (simplexRetract u) := by
  ext k
  rw [simplexRetract_eq_bary (permMap_mem hu), bary_permMap]
  exact ((map_perm_apply π _ k).trans (simplexRetract_eq_bary hu _)).symm

/-- **The degree of a permutation of the vertices** is its sign. -/
theorem carries_permMap (π : Equiv.Perm (Fin 4)) (u : E3) :
    Carries stdClass ((Equiv.Perm.sign π : ℤ) • stdClass) (permMap π) u := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hπ using Submonoid.closure_induction generalizing u with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have h := carries_swapMap j u
    dsimp only
    rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := j)).ne]
    exact h
  | one =>
    rw [show permMap 1 = id from funext fun u => PiLp.ext fun _ => rfl]
    simpa using Carries.self stdClass u
  | mul x y _ _ hx hy =>
    rw [permMap_mul, Equiv.Perm.sign_mul, Units.val_mul, mul_comm]
    exact carries_comp_degree (hy u) (hx _)

/-! ### Vertex orders that agree on the faces -/

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {b : T.Tet → Equiv.Perm (Fin 4)}

/-- The orders agree on both sides of a face. -/
theorem lt_iff_of_isBranching (hb : IsBranching T b) (t : T.Tet) {i c d : Fin 4} (hc : c ≠ i)
    (hd : d ≠ i) : b (T.neighbourSide t i).1 (T.gluingPerm t i c) <
      b (T.neighbourSide t i).1 (T.gluingPerm t i d) ↔ b t c < b t d := by
  obtain ⟨⟨f, s⟩, hf⟩ := T.side.surjective (t, i)
  obtain rfl : (T.side (f, s)).1 = t := congrArg Prod.fst hf
  obtain rfl : (T.side (f, s)).2 = i := congrArg Prod.snd hf
  cases s with
  | false =>
    rw [gluingPerm_side_false, neighbourSide_side_false]
    exact hb f c d hc hd
  | true =>
    have h : ∀ {c}, c ≠ (T.side (f, true)).2 → (T.perm f).symm c ≠ (T.side (f, false)).2 :=
      fun hc e => hc (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
    have h' := hb f _ _ (h hc) (h hd)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    rw [gluingPerm_side_true, neighbourSide_side_true]
    exact h'.symm

/-- The place in the other tetrahedron of a vertex of a side. -/
theorem apply_gluingPerm_of_isBranching (hb : IsBranching T b) (t : T.Tet) (i : Fin 4)
    (n : Fin 3) :
    b (T.neighbourSide t ((b t).symm i)).1
        (T.gluingPerm t ((b t).symm i) ((b t).symm (i.succAbove n))) =
      (b (T.neighbourSide t ((b t).symm i)).1
        (T.neighbourSide t ((b t).symm i)).2).succAbove n := by
  have key : ∀ (i' : Fin 4) (f : Fin 3 → Fin 4), (∀ n n', n < n' → f n < f n') →
      (∀ n, f n ≠ i') → ∀ n, f n = i'.succAbove n := by
    decide +kernel
  have hne : ∀ n, (b t).symm (i.succAbove n) ≠ (b t).symm i := fun n =>
    (b t).symm.injective.ne (Fin.succAbove_ne i n)
  refine key _ (fun n => b (T.neighbourSide t ((b t).symm i)).1
    (T.gluingPerm t ((b t).symm i) ((b t).symm (i.succAbove n)))) (fun n n' h => ?_) (fun n => ?_) n
  · refine (lt_iff_of_isBranching hb t (hne n) (hne n')).2 ?_
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Fin.succAbove_lt_succAbove_iff.2 h
  · rw [← gluingPerm_apply_self]
    exact (b _).injective.ne ((T.gluingPerm t _).injective.ne (hne n))

/-- The signs of the orders on both sides of a face. -/
theorem sign_mul_of_isBranching (hb : IsBranching T b) (hT : T.IsOrientedIdeal) (t : T.Tet)
    (i : Fin 4) :
    (Equiv.Perm.sign (b (T.neighbourSide t ((b t).symm i)).1) : ℤ) *
        (-1) ^ (b (T.neighbourSide t ((b t).symm i)).1 (T.neighbourSide t ((b t).symm i)).2 : ℕ) =
      -((Equiv.Perm.sign (b t) : ℤ) * (-1) ^ (i : ℕ)) := by
  have key : ∀ (P : Equiv.Perm (Fin 4)) (i : Fin 4),
      (∀ n : Fin 3, P (i.succAbove n) = (P i).succAbove n) →
        (Equiv.Perm.sign P : ℤ) = (-1) ^ (i : ℕ) * (-1) ^ (P i : ℕ) := by
    decide +kernel
  set i' := b (T.neighbourSide t ((b t).symm i)).1 (T.neighbourSide t ((b t).symm i)).2
  let P := b (T.neighbourSide t ((b t).symm i)).1 * T.gluingPerm t ((b t).symm i) * (b t)⁻¹
  have hP : P i = i' := congrArg (b _) (gluingPerm_apply_self _ _ _)
  have h := key P i fun n => hP ▸ apply_gluingPerm_of_isBranching hb t i n
  rw [hP, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, hT.sign_gluingPerm, Equiv.Perm.sign_inv] at h
  have h1 : ∀ k : ℕ, ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := fun k => by rw [← mul_pow]; simp
  have h2 : ((Equiv.Perm.sign (b t) : ℤ)) * Equiv.Perm.sign (b t) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (b t)) with e | e <;> rw [e] <;> rfl
  push_cast at h
  linear_combination (-(Equiv.Perm.sign (b t) : ℤ) * (-1) ^ (i' : ℕ)) * h +
    (-(-1) ^ (i : ℕ) * (Equiv.Perm.sign (b t) : ℤ)) * h1 i' +
    (-(Equiv.Perm.sign (b (T.neighbourSide t ((b t).symm i)).1) : ℤ) * (-1) ^ (i' : ℕ)) * h2

/-- The sides in common, by the places of their opposite vertices. -/
def orderPair (b : T.Tet → Equiv.Perm (Fin 4)) (f : T.Tet × Fin 4) : T.Tet × Fin 4 :=
  ((T.neighbourSide f.1 ((b f.1).symm f.2)).1,
    b (T.neighbourSide f.1 ((b f.1).symm f.2)).1 (T.neighbourSide f.1 ((b f.1).symm f.2)).2)

theorem orderPair_orderPair (f : T.Tet × Fin 4) : orderPair b (orderPair b f) = f := by
  have h := T.neighbourSide_neighbourSide f.1 ((b f.1).symm f.2)
  simp only [orderPair, Equiv.symm_apply_apply, h, Equiv.apply_symm_apply]

variable {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a a' : Fin k → ℂ}
  {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a a'} {p : T.Tet → Fin 4 → S.Cusp}
  {L : letI := cuspAction hΓ; T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)}

/-- **The ordered lifts form a decorated cycle.** -/
theorem IsCompleted.isDecoratedCycle_order (hb : IsBranching T b) (hT : T.IsOrientedIdeal)
    (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q) (hp : ∀ t a, (p t a).1 = q t a)
    {v : S.Cusp → SignedVec}
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    {D : T.Tet → Simplex 4} (hDv : ∀ t a, (D t).vertex a = v (p t a))
    (hDl : ∀ t i c d, c ≠ i → d ≠ i → (D (T.neighbourSide t i).1).len (T.gluingPerm t i c)
      (T.gluingPerm t i d) = (D t).len c d) :
    letI := cuspAction hΓ
    IsDecoratedCycle (h.ballSystem hΓ) (lift hΓ) v (fun t => (L t).comp (permCell (b t).symm))
      (fun t => permute (b t).symm (D t)) fun t => Equiv.Perm.sign (b t) := by
  let _ := cuspAction hΓ
  refine ⟨fun t => ⟨fun x hx => ?_, fun i p' hp' => ?_⟩, orderPair b, orderPair_orderPair,
    fun f => sign_mul_of_isBranching hb hT f.1 f.2, fun f => ?_⟩
  · obtain ⟨e, e', hee, he, he'⟩ := hx
    refine ⟨_, (hC.of_ne t _ (map_perm_ne_one (fun a ha => ?_) _)).symm⟩
    rw [eq_vertex_of_eq_one ha, stdSimplex.vertex_coe, Pi.single_apply] at he he'
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at he he'
    exact hee (he.trans he'.symm)
  · have h1 : L t (stdSimplex.vertex ((b t).symm i)) = (h.ballSystem hΓ).ideal p' := by
      rw [← hp']
      exact congrArg (L t) (stdSimplex.map_vertex _ _).symm
    rw [hC.vertex] at h1
    exact (hDv _ _).trans (congrArg v (Sum.inr_injective h1))
  · obtain ⟨γ, hγ⟩ := hC.exists_smul_eq hL hp f.1 ((b f.1).symm f.2)
    have hpos : ∀ n : Fin 3, T.gluingPerm f.1 ((b f.1).symm f.2)
        ((b f.1).symm (f.2.succAbove n)) =
          (b (orderPair b f).1).symm ((orderPair b f).2.succAbove n) := fun n => by
      rw [Equiv.eq_symm_apply]
      exact apply_gluingPerm_of_isBranching hb f.1 f.2 n
    have hne : ∀ n : Fin 3, (b f.1).symm (f.2.succAbove n) ≠ (b f.1).symm f.2 := fun n =>
      (b f.1).symm.injective.ne (Fin.succAbove_ne f.2 n)
    refine ⟨γ, ContinuousMap.ext fun x => ?_, Simplex.ext (funext fun n => ?_) fun n n' hn => ?_⟩
    · refine (hγ (permCell (b f.1).symm (SingularSubdivision.face 2 f.2 x)) ?_).trans
        (congrArg (L _) ?_)
      · rw [permCell, ContinuousMap.coe_mk, map_perm_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply, face_apply_self]
      · simp only [permCell, SingularSubdivision.face, ContinuousMap.coe_mk,
          stdSimplex.map_comp_apply]
        exact congrArg (fun φ => stdSimplex.map φ x) (funext hpos)
    · have e := hγ (stdSimplex.vertex ((b f.1).symm (f.2.succAbove n))) (by
        rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne (hne n).symm])
      rw [stdSimplex.map_vertex, hpos, hC.vertex, hC.vertex] at e
      have e' : γ • p f.1 ((b f.1).symm (f.2.succAbove n)) = _ := Sum.inr_injective e
      show (lift hΓ).toFun γ • (D f.1).vertex ((b f.1).symm (f.2.succAbove n)) =
        (D (orderPair b f).1).vertex ((b (orderPair b f).1).symm ((orderPair b f).2.succAbove n))
      rw [hDv, hDv, ← hv, e']
      rfl
    · have e := hDl f.1 _ _ _ (hne n) (hne n')
      rw [hpos, hpos] at e
      exact e.symm

/-- **The class of the ordered lifts** when the lifts reverse the orientation. -/
theorem IsCompleted.relativeClass_order (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q)
    (hdeg : ∀ t, ∀ u ∈ Hyperbolic.openSimplex, Carries stdClass (-stdClass) (liftCoord (str t)) u)
    {c : ℤ} (hc : ∀ u ∈ Hyperbolic.openSimplex, simplexClass u = c • stdClass u)
    {ν : ClassFamily 3 (CuspCompactification S.Γ)}
    (hν : ∀ p : Hyperbolic.UpperHalfSpace,
      Carries stdClass ν (AdmissibleData.projCoord S) p.coordinates)
    (hfam : IsFamilyOn ν
      (range fun p => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)))
    (hz : letI := cuspAction hΓ; sbdry (CuspCompactification S.Γ) 2 (push (h.hatProj hΓ) 3
      (∑ t, single ((L t).comp (permCell (b t).symm)) (Equiv.Perm.sign (b t) : ℤ))) = 0)
    (x : Hyperbolic.UpperHalfSpace) :
    letI := cuspAction hΓ
    relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)}ᶜ : Set _)
        (push (h.hatProj hΓ) 3
          (∑ t, single ((L t).comp (permCell (b t).symm)) (Equiv.Perm.sign (b t) : ℤ))) =
      (-c) • ν (CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) := by
  let _ := cuspAction hΓ
  obtain ⟨t, -, -⟩ := exists_interiorPoint_eq hI (S.proj x)
  obtain ⟨u, hu, -⟩ := exists_mem_openSimplex (x := stdSimplex.barycenter) fun k => by
    show (0 : ℝ) < (Fintype.card (Fin 4) : ℝ)⁻¹
    simp
  have hfu := permMap_mem (π := (b t).symm) hu
  -- the point
  set y := h.hatProj hΓ (L t (permCell (b t).symm (simplexRetract u)))
  have hpos : ∀ a, permCell (b t).symm (simplexRetract u) a ≠ 0 := fun a => by
    rw [← simplexRetract_permMap hu]
    exact (simplexRetract_pos' hfu a).ne'
  have honly : ∀ (j : T.Tet) z, h.hatProj hΓ (L j (permCell (b j).symm z)) = y →
      j = t ∧ z = simplexRetract u := fun j z e => by
    obtain ⟨rfl, h2⟩ := hC.eq_of_hatProj_eq hL hpos e
    exact ⟨rfl, permCell_injective _ h2⟩
  have hval : ∀ w ∈ Hyperbolic.openSimplex,
      h.hatProj hΓ (L t (permCell (b t).symm (simplexRetract w))) =
        AdmissibleData.projCoord S (liftCoord (str t) (permMap (b t).symm w)) := fun w hw => by
    rw [liftCoord_apply _ (permMap_mem hw), AdmissibleData.projCoord_apply,
      ← simplexRetract_permMap hw,
      hC.of_ne t _ (simplexRetract_ne_one (permMap_mem hw))]
    rfl
  -- the class of the tetrahedron through the point
  have hcar : Carries stdClass ((Equiv.Perm.sign (b t) : ℤ) • -ν)
      (((h.hatProj hΓ).comp ((L t).comp (permCell (b t).symm))).comp simplexRetract) u := by
    have h1 := carries_permMap (b t).symm u
    rw [Equiv.Perm.sign_symm] at h1
    refine ((h1.comp (Carries.zsmul (hdeg t _ hfu) _)).comp (g := AdmissibleData.projCoord S)
      (Carries.zsmul (Carries.neg ?_) _)).congr ?_
    · rw [Function.comp_apply, liftCoord_apply _ hfu]
      exact hν _
    · filter_upwards [isOpen_openSimplex.mem_nhds hu] with w hw
      exact (hval w hw).symm
  have hone := relativeClass_single_of_carries
    ((h.hatProj hΓ).comp ((L t).comp (permCell (b t).symm))) hu (fun z e => (honly t z e).2)
    (hc u hu) hcar
  have hsum : ∀ s : ℤ, relativeClass ({y}ᶜ : Set _) (∑ t, single
      ((h.hatProj hΓ).comp ((L t).comp (permCell (b t).symm))) (s * Equiv.Perm.sign (b t))) =
        relativeClass ({y}ᶜ : Set _) (single ((h.hatProj hΓ).comp ((L t).comp
          (permCell (b t).symm))) (s * Equiv.Perm.sign (b t))) := fun s =>
    relativeClass_sum_eq fun j z e => ⟨(honly j z e).1, fun i => by
      rw [(honly j z e).2]
      exact (simplexRetract_pos' hu i).ne'⟩
  have hcl : relativeClass ({y}ᶜ : Set _) (push (h.hatProj hΓ) 3
      (∑ t, single ((L t).comp (permCell (b t).symm)) (Equiv.Perm.sign (b t) : ℤ))) =
        (-c) • ν y := by
    simp only [map_sum, push_single] at hz ⊢
    rcases Int.units_eq_one_or (Equiv.Perm.sign (b t)) with hs | hs
    · have e := hsum 1
      simp only [one_mul] at e
      rw [e, hs]
      refine hone.trans ?_
      rw [hs]
      simp [y]
    · have e := hsum (-1)
      simp only [neg_one_mul, single_neg, Finset.sum_neg_distrib] at e
      rw [relativeClass_neg ((map_sum _ _ _).trans hz), hs] at e
      refine neg_injective (e.trans ?_)
      simp only [Units.val_neg, Units.val_one, single_neg, neg_neg]
      refine hone.trans ?_
      rw [hs]
      simp [y]
  have hy := hval u hu
  rw [liftCoord_apply _ hfu, AdmissibleData.projCoord_apply] at hy
  exact h.relativeClass_eq_smul_of_eq hΓ hz hfam (-c) ⟨_, hy.symm⟩ ⟨x, rfl⟩ hcl

/-- **The values of the two kinds of triangulations are opposite.** -/
theorem IsLifted.sum_order {M : Type*} [AddCommGroup M] {Φ : ℂ → ℤ → ℤ → M}
    (hΦ : ∀ x p q, IsFiveTerm x p q → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0)
    (hb : IsBranching T b) (hT : T.IsOrientedIdeal) (hL : IsLifted hT.1 S str q)
    (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a a')
    (hdeg : ∀ t, ∀ u ∈ Hyperbolic.openSimplex,
      Carries stdClass (-stdClass) (liftCoord (str t)) u) {v : S.Cusp → SignedVec}
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) (hp : ∀ t a, (p t a).1 = q t a) {D : T.Tet → Simplex 4}
    (hDv : ∀ t a, (D t).vertex a = v (p t a))
    (hDl : ∀ t i c d, c ≠ i → d ≠ i → (D (T.neighbourSide t i).1).len (T.gluingPerm t i c)
      (T.gluingPerm t i d) = (D t).len c d)
    {K : OrderedGluing} {ε : Fin K.numTet → ℤ} {φ : C(K.Space, CuspCompactification S.Γ)}
    (hφ : HasDegreeOne K ε φ) (I : IdealizationData S.Γ K φ)
    {F : Fin K.numTet → FlattenedBloch.Flattening} (hF : ∀ t, (F t).z = I.shape t)
    (hs : FlattenedBloch.IsStrongFlattening K ε F) :
    ∑ t, ε t • Φ (F t).z.1 (F t).p (F t).q =
      -∑ t, (Equiv.Perm.sign (b t) : ℤ) • tetValue Φ (permute (b t).symm (D t)) := by
  let _ := cuspAction hΓ
  obtain ⟨p', L, hp', hC⟩ := hL.exists_isCompleted hΓ h
  obtain rfl : p' = p := funext fun t => funext fun a => Subtype.ext ((hp' t a).trans (hp t a).symm)
  have hcyc := hC.isDecoratedCycle_order hb hT hL hp hv hDv hDl
  obtain ⟨D₀, hD₀, hcyc₀⟩ :=
    exists_isDecoratedCycle hΓ h hv hvp φ.continuous I hφ.isOrientation hF hs
  -- the classes at a point off the ends
  obtain ⟨V, -, ⟨y, hy⟩, hV⟩ := h.exists_isOpen_disjoint_ends hΓ
  obtain ⟨x, rfl⟩ := S.proj_surj y
  obtain ⟨c, -, hc⟩ := exists_simplexClass
  obtain ⟨ν, hν, hfam⟩ := AdmissibleData.exists_pointClass (S := S) hΓ
  have h1 := hC.relativeClass_order hL hdeg hc hν hfam hcyc.sbdry_eq_zero x
  have h2 := relativeClass_hatLift hΓ h hφ I hc hν x
  have hval := hcyc₀.sum_eq hv hcyc.neg Φ hΦ (disjoint_left.1 hV hy) ?_
  · have h₀ : ∀ t, Φ (F t).z.1 (F t).p (F t).q = tetValue Φ (D₀ t) := fun t => by
      rw [← hD₀]
      rfl
    simp only [h₀]
    rw [← Finset.sum_neg_distrib]
    exact hval.trans (Finset.sum_congr rfl fun j _ => neg_smul _ _)
  · rw [h2, show (∑ t, single ((L t).comp (permCell (b t).symm)) (-(Equiv.Perm.sign (b t) : ℤ))) =
        -∑ t, single ((L t).comp (permCell (b t).symm)) (Equiv.Perm.sign (b t) : ℤ) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => single_neg _ _, map_neg,
      relativeClass_neg hcyc.sbdry_eq_zero, h1, neg_zsmul, neg_neg]

end FurtherNotions.UnorderedGluing

end
