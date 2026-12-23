/-
The colours of the legs of a realised tripod.
-/
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceLoops
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport
import Canon.Lemmas.FurtherTheory.ClasperOrientation.Atlases
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The colours of the legs of a realised tripod

In a Lagrangian cobordism the classes of the curves of the colours are independent.  So the colour
of a leg, and the sense of its leaf, are read off from the core of the leaf, whatever the charts,
and the colours of a tripod which a clasper realises are known up to a rotation.

## Main results

* `FurtherTheory.eq_of_homotopic_colourCircle`: the curves of different colours are not homotopic.
* `FurtherTheory.isTopologicalRealisation_tripod_iff`: the colourings of the tripod which one
  clasper realises.
-/

open Set Function Topology Clasper FiniteTypeFoundations SingularHomology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory

variable {g f : ℕ}

/-- The curve of a colour as a map of the circle. -/
theorem exists_colourCircle (x : Fin g ⊕ Fin f) :
    ∃ y : C(Circle, modelSurface g f), ∀ t, y (Circle.exp t) = colourCurve x t := by
  have hc : Continuous (colourCurve (g := g) (f := f) x) := by
    rcases x with j | j
    · exact (modelTop g f).continuous.comp ((continuous_parallelPoint j).subtype_mk _)
    · exact (modelBottom g f).continuous.comp ((continuous_meridianPoint j).subtype_mk _)
  have hq : IsQuotientMap Circle.exp := Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap
  have h : FactorsThrough (⟨_, hc⟩ : C(ℝ, modelSurface g f)) Circle.exp := fun s t e => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 e
    have hs := Real.sin_add_int_mul_two_pi t m
    have hk := Real.cos_add_int_mul_two_pi t m
    rcases x with j | j <;> apply Subtype.ext <;>
      simp [colourCurve, modelTop, modelBottom, parallelPoint, meridianPoint, hs, hk]
  exact ⟨hq.lift _ h, DFunLike.congr_fun (hq.lift_comp _ h)⟩

open Windings HandleTwist in
/-- The class in a cobordism of a circle running along the curve of a colour. -/
theorem map_colourCircle {M : Cobordism g f} {x : Fin g ⊕ Fin f} {a : C(Circle, M.carrier)}
    (ha : ∀ t, a (Circle.exp t) = M.param (colourCurve x t)) :
    integralH1.map a (loopClassInt (Circle.loop 0 1)) = M.meridianClass x := by
  have h : ∀ s, a (Circle.loop 0 1 s) = M.param (colourCurve x (2 * Real.pi * s)) := fun s => by
    rw [← ha]
    refine congrArg (fun t => a (Circle.exp t)) ?_
    push_cast
    ring
  refine (firstHomologyMap_loopClassInt a (Circle.loop 0 1)).trans ?_
  rcases x with j | j
  · have e : parallelClass j = loopClassInt (betaLoop j) := sub_eq_zero.1 (eq_zero_of_windings
      (fun k => by simp [core_parallelClass, core_betaLoop])
      fun k => by simp [along_parallelClass, along_betaLoop])
    refine Eq.trans ?_ (congrArg (firstHomologyMap M.top) e)
    exact (firstHomologyMap_loopClassInt_of_forall M.top fun s => (h s).symm).symm
  · have e : meridianClass j = loopClassInt (alphaLoop j) := sub_eq_zero.1 (eq_zero_of_windings
      (fun k => by simp [core_meridianClass, core_alphaLoop])
      fun k => by simp [along_meridianClass, along_alphaLoop])
    refine Eq.trans ?_ (congrArg (firstHomologyMap M.bottom) e)
    exact (firstHomologyMap_loopClassInt_of_forall M.bottom fun s => (h s).symm).symm

/-- In a Lagrangian cobordism a circle along the curve of a colour is homotopic to one along the
curve of a colour, run `n` times, only if the colours agree and `n` is one. -/
theorem eq_of_homotopic_colourCircle {M : Cobordism g f} (hM : M.IsLagrangian)
    {x x' : Fin g ⊕ Fin f} {n : ℤ} {a a' : C(Circle, M.carrier)}
    (ha : ∀ t, a (Circle.exp t) = M.param (colourCurve x t))
    (ha' : ∀ t, a' (Circle.exp t) = M.param (colourCurve x' t))
    (h : a.Homotopic (a'.comp (Circle.zpowMap n))) : x = x' ∧ n = 1 := by
  obtain ⟨T, hT, hTM⟩ := hM.exists_presents_isHomologyCube
  have hn : firstHomologyMap (Circle.zpowMap n) (loopClassInt (Circle.loop 0 1)) =
      n • loopClassInt (Circle.loop 0 1) := by
    rw [← loopClassInt_circleLoop]
    refine firstHomologyMap_loopClassInt_of_forall _ fun s => ?_
    show Circle.exp _ ^ n = Circle.exp _
    rw [← Circle.exp_zsmul]
    congr 1
    push_cast
    ring
  have e : M.meridianClass x = n • M.meridianClass x' := by
    refine (map_colourCircle ha).symm.trans (Eq.trans ?_ (congrArg (n • ·) (map_colourCircle ha')))
    refine (LinearMap.congr_fun (integralH1.map_eq_of_homotopic h) _).trans
      ((integralH1.map_comp_apply _ _ _).trans ?_)
    exact (congrArg (firstHomologyMap a') hn).trans (map_zsmul (firstHomologyMap a') _ _)
  have hs : ∀ (y : Fin g ⊕ Fin f) (k : ℤ),
      ∑ a, (Pi.single y k : Fin g ⊕ Fin f → ℤ) a • M.meridianClass a = k • M.meridianClass y :=
    fun y k => by
      rw [Finset.sum_eq_single y (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_zsmul])
        (by simp), Pi.single_eq_same]
  have h0 := hTM.meridianClass_independent hT (Pi.single x 1 - Pi.single x' n) (by
    refine (Finset.sum_congr rfl fun a _ => sub_zsmul _ _ _).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hs, hs, e, one_zsmul, add_neg_cancel]) x
  by_cases hx : x = x'
  · subst hx
    simp at h0
    exact ⟨rfl, by omega⟩
  · simp [hx] at h0

/-- The core of a push-off, run clockwise, moves in the collar to the curve of its colour. -/
theorem exists_core_homotopic {M : Cobordism g f} {P : Cobordism.InteriorPiece M}
    {c : modelSurface g f × ℝ → M.carrier} {d : ℝ} {x : Fin g ⊕ Fin f} {χ : ℝ × ℂ → P.space.carrier}
    (hc : IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c)) (hc0 : ∀ y, c (y, 0) = M.param y)
    (hd : d ∈ Ioo (0 : ℝ) 1) (h : IsPushOff P c d (colourCurve x) χ) :
    ∃ a a₀ : C(Circle, M.carrier), (∀ z : Circle, a z = P.map (χ (0, (z : ℂ)⁻¹))) ∧
      (∀ t, a₀ (Circle.exp t) = M.param (colourCurve x t)) ∧ a.Homotopic a₀ := by
  obtain ⟨y, hy⟩ := exists_colourCircle x
  have hmem : ∀ p : I × Circle,
      (y p.2, (p.1 : ℝ) * d) ∈ (univ : Set (modelSurface g f)) ×ˢ Ico (0 : ℝ) 1 := fun p =>
    ⟨mem_univ _, mul_nonneg p.1.2.1 hd.1.le, (mul_le_of_le_one_left hd.1.le p.1.2.2).trans_lt hd.2⟩
  let H : C(I × Circle, M.carrier) :=
    ⟨fun p => c (y p.2, (p.1 : ℝ) * d), hc.continuous.comp
      (Continuous.subtype_mk (by fun_prop : Continuous fun p : I × Circle => (y p.2, (p.1 : ℝ) * d))
        hmem)⟩
  refine ⟨H.comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)), M.param.comp y,
    fun z => ?_, fun t => congrArg M.param (hy t), .symm ⟨⟨H, fun z => ?_, fun z => rfl⟩⟩⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Circle.coe_exp, ← Complex.exp_neg, (h t).1, ← hy]
    show c (y (Circle.exp t), (1 : ℝ) * d) = _
    rw [one_mul]
  · simp [H, hc0]

/-- **The colourings of the tripod which one clasper realises** in a Lagrangian cobordism arise from
one of them by rotating the legs. -/
theorem isTopologicalRealisation_tripod_iff {M : Cobordism g f} (hM : M.IsLagrangian)
    {col col' : Fin 3 → Fin g ⊕ Fin f} {P : Cobordism.InteriorPiece M}
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (h : IsTopologicalRealisation Jacobi.Diagram.tripod col P C) :
    IsTopologicalRealisation Jacobi.Diagram.tripod col' P C ↔ ∃ r, ∀ i, col' i = col (i + r) := by
  obtain ⟨node, ends, χ, hD, h0, hat, leaf, c, d, he, hc, hc0, hdi, hd, hleg⟩ := h
  have hw : ∀ (e : Fin 1 ≃ Fin C.numNodes) w, w = e 0 := fun e w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [Subsingleton.elim v 0]
  constructor
  · rintro ⟨node', ends', χ', -, -, hat', leaf', c', d', he', hc', hc0', -, hd', hleg'⟩
    have hends : ∀ i, (ends (Sum.inl (leaf i))).1 = (ends (Sum.inr (Sum.inr (node 0, i)))).1 :=
      fun i => he (Sum.inr i)
    have hends' : ∀ i, (ends' (Sum.inl (leaf' i))).1 = (ends' (Sum.inr (Sum.inr (node 0, i)))).1 :=
      fun i => by rw [hw node' (node 0)]; exact he' (Sum.inr i)
    obtain ⟨T, r, hal, heT, htw⟩ := exists_aligned_turn hat hat'
    have hT : ∀ i, T (Sum.inl (leaf' i)) = T (Sum.inr (Sum.inr (node 0))) := fun i => by
      have := turnTwist_eq ends' (fun _ => false) T (x := Sum.inl (leaf' i))
        (y := Sum.inr (Sum.inr (node 0, i))) (by simp) (hends' i)
      rw [congrFun htw] at this
      simpa [endConstituent] using this.symm
    have key : ∀ i j, leaf j = leaf' i → col j = col' i ∧ T (Sum.inl (leaf' i)) = false :=
      fun i j hij => by
      obtain ⟨a, a₀, ha, ha₀, haa⟩ := exists_core_homotopic hc hc0 (hd j) (hleg j)
      obtain ⟨b, b₀, hb, hb₀, hbb⟩ := exists_core_homotopic hc' hc0' (hd' i) (hleg' i)
      rw [hij] at ha
      -- the cores run clockwise in both atlases
      have h1 := (homotopic_core_of_aligned (hal (Sum.inl (leaf' i))) (j := P.map)
        (a := a.comp (Circle.zpowMap (-1)))
        (b := b.comp (Circle.zpowMap (if T (Sum.inl (leaf' i)) then 1 else -1))) ?_
        (fun z => ?_) fun z => ?_).comp (.refl (Circle.zpowMap (-1)))
      · have e : ∀ (u : C(Circle, M.carrier)) (n : ℤ),
            (u.comp (Circle.zpowMap n)).comp (Circle.zpowMap (-1)) = u.comp (Circle.zpowMap (-n)) :=
          fun u n => ContinuousMap.ext fun z => by simp [Circle.zpowMap]
        rw [e, e, neg_neg, show a.comp (Circle.zpowMap 1) = a from
          ContinuousMap.ext fun z => by simp [Circle.zpowMap]] at h1
        obtain ⟨h2, h3⟩ := eq_of_homotopic_colourCircle hM ha₀ hb₀
          (haa.symm.trans (h1.trans (hbb.comp (ContinuousMap.Homotopic.refl _))))
        refine ⟨h2, ?_⟩
        by_contra hb
        rw [if_pos (Bool.eq_true_of_not_eq_false hb)] at h3
        omega
      · exact P.isOrientedPiece.1.continuous.comp_continuousOn ((hat.1 _).continuousOn.comp
          (by fun_prop) fun z hz => stdPiece_subset_chartDomain _ ((mem_stdPiece_iff _ (0, z)).2
            ⟨rfl, hz⟩))
      · simp [ha, Circle.zpowMap]
      · rw [ContinuousMap.comp_apply, hb, comp_apply,
          show rotateAt r (Sum.inl (leaf' i)) = 0 from rfl, slotRot_zero]
        cases T (Sum.inl (leaf' i)) <;>
          simp [turn, turnOver, Circle.zpowMap, ← Circle.coe_inv_eq_conj]
    have hu : ∀ w, T (Sum.inr (Sum.inr w)) = false := fun w => by
      obtain ⟨j, hj⟩ := leaf.surjective (leaf' 0)
      rw [hw node w, ← hT 0, (key 0 j hj).2]
    have he' : ∀ x, (ends' (rotatePlace r x)).1 = (ends x).1 := fun x => by
      rw [← heT x]
      rcases x with l | e | ⟨w, k⟩ <;> simp [turnPlace, rotatePlace, hu]
    refine ⟨-r (node 0), fun i => ?_⟩
    obtain ⟨j, hj⟩ := leaf.surjective (leaf' i)
    obtain rfl : i = r (node 0) + j := by
      set x := ends' (Sum.inl (leaf' i)) with hx
      have h1 : (ends' (Sum.inr (Sum.inr (node 0, i)))).1 = x.1 := (hends' i).symm
      have h2 : (ends' (Sum.inr (Sum.inr (node 0, r (node 0) + j)))).1 = x.1 :=
        (he' (Sum.inr (Sum.inr (node 0, j)))).trans ((hends j).symm.trans
          (by rw [hj]; exact (he' (Sum.inl (leaf' i))).symm))
      have hne : ∀ k, (ends' (Sum.inr (Sum.inr (node 0, k)))).1 = x.1 →
          (ends' (Sum.inr (Sum.inr (node 0, k)))).2 = !x.2 := fun k hk =>
        Bool.eq_not_of_ne fun e => by simpa using ends'.injective (Prod.ext hk e)
      simpa using ends'.injective
        (Prod.ext (h1.trans h2.symm) ((hne _ h1).trans (hne _ h2).symm))
    rw [← (key _ j hj).1]
    congr 1
    abel
  · rintro ⟨r, hr⟩
    refine ⟨node, (rotatePlace fun _ => r).trans ends,
      fun k => χ k ∘ slotRot (rotateAt (fun _ => r) k), hD, h0, hat.rotate fun _ => r,
      (Equiv.addRight r).trans leaf, c, fun i => d (i + r), ?_, hc, hc0,
      hdi.comp (add_left_injective r), fun i => hd _, fun i => ?_⟩
    · have key : ∀ i, (ends (Sum.inl (leaf (i + r)))).1 =
          (ends (Sum.inr (Sum.inr (node 0, r + i)))).1 := fun i => by
        rw [add_comm r i]
        exact he (Sum.inr (i + r))
      rintro (⟨v, i⟩ | i)
      · obtain rfl : v = 0 := Subsingleton.elim _ _
        exact (key i).symm
      · exact key i
    · rw [hr]
      show IsPushOff P c _ _ (χ _ ∘ slotRot 0)
      rw [show slotRot 0 = id from funext slotRot_zero, comp_id]
      exact hleg (i + r)

end FurtherTheory

end
