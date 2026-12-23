/-
Complexes of closed smoothings whose summands are the states of a link diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CubeCoordinates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PlanarChains
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StateComparison

/-!
# Complexes of closed smoothings with the states of a diagram

The summands of a complex of closed smoothings are the smoothings of the crossings of a link
diagram, and its entries go along the edges of the cube of these states, commute with the dots and
do not vanish.  Over a field of characteristic zero such a complex is Khovanov's.

## Main definitions

* `FoamCat.IsCodeCube`: such complexes.

## Main results

* `FoamCat.IsCodeCube.exists_stateComparison`
-/

open CategoryTheory BarNatan KhovanovB Function
open Canon (LinkDiagram)
open Canon.LinkHomology (MarkedPoint markedCircle)
open Diagram.PD (ofUnoriented trueSet trueSet_injective trueSet_update circleEquivOfUnoriented)

noncomputable section

namespace FoamCat

variable {k : Type}

/-! ### Chains of one degree in all summands -/

/-- A sum over the summands of a complex that is supported in one degree. -/
theorem sum_eq_sum_degree {A ι : Type*} [AddCommMonoid A] [Fintype ι] {κ : ℤ → Type*}
    [∀ j, Fintype (κ j)] (e : ι ≃ Σ j, κ j) (j : ℤ) (F : (Σ j, κ j) → A)
    (hF : ∀ z, z.1 ≠ j → F z = 0) : ∑ t, F (e t) = ∑ y, F ⟨j, y⟩ := by
  refine (Fintype.sum_of_injective (fun y => e.symm ⟨j, y⟩) (fun y y' h => ?_) _ _ (fun t ht => ?_)
    fun y => by rw [e.apply_symm_apply]).symm
  · exact sigma_mk_injective (e.symm.injective h)
  · refine hF _ fun h => ht ⟨h ▸ (e t).2, e.symm_apply_eq.2 ?_⟩
    exact Sigma.ext h.symm (eqRec_heq _ _)

section Chains

variable [CommRing k] {K : TangleKom k 0}

/-- The differential of a chain of one degree. -/
theorem sum_comp_d_hom (i : ℤ) (v : EmptyChains K i) (j : ℤ) (y : (K.1.X j).ι) :
    ∑ x, v x ≫ (K.1.d i j x y).hom =
      (Pi.single (i + 1) (emptyMap (K.1.d i (i + 1)) v) : ∀ i, EmptyChains K i) j y := by
  by_cases hj : j = i + 1
  · subst hj
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hj]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 := congrFun (congrFun (K.1.shape i j (Ne.symm hj)) x) y
    exact (congrArg (fun f : (K.1.X i).X x ⟶ (K.1.X j).X y => v x ≫ f.hom) h0).trans
      Limits.comp_zero

/-- A dot on a chain of one degree. -/
theorem single_spotMap (A : SpotDot K) (i : ℤ) (v : EmptyChains K i) (j : ℤ) (y : (K.1.X j).ι) :
    (Pi.single i (spotMap A i v) : ∀ i, EmptyChains K i) j y =
      (Pi.single i v : ∀ i, EmptyChains K i) j y ≫ Cob3Dotl.homMk k (A j y) := by
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    exact Limits.zero_comp.symm

/-- The quantum degree of a chain of one degree. -/
theorem HasDegree.single_mem {i m : ℤ} {v : EmptyChains K i} (hv : HasDegree v m) (j : ℤ)
    (y : (K.1.X j).ι) : (Pi.single i v : ∀ i, EmptyChains K i) j y ∈
      Cob3Dotl.homDeg k (Smoothing.circles 0) ((K.1.X j).X y).smoothing
        (m - ((K.1.X j).X y).shift) := by
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same]
    exact hv y
  · rw [Pi.single_eq_of_ne hj]
    exact zero_mem _

open scoped Classical in
/-- A chain at one summand vanishes at the others. -/
theorem single_single_of_ne {i : ℤ} {x : (K.1.X i).ι}
    (v : Cob3Dotl.of k (Smoothing.circles 0) ⟶ Cob3Dotl.of k ((K.1.X i).X x).smoothing)
    (z : Σ i, (K.1.X i).ι) (hz : z ≠ ⟨i, x⟩) :
    (Pi.single i (Pi.single x v : EmptyChains K i) : ∀ i, EmptyChains K i) z.1 z.2 = 0 := by
  obtain ⟨j, y⟩ := z
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_of_ne fun h => hz (congrArg (Sigma.mk j) h)]
  · rw [Pi.single_eq_of_ne hj]
    rfl

end Chains

/-! ### Complexes with the states of a diagram -/

/-- The crossings that have the second smoothing at a summand. -/
def stateSet [CommRing k] {N : ℕ} {K : TangleKom k N} {m : ℕ} (s : Fin m → SpotState K) (i : ℤ)
    (x : (K.1.X i).ι) : Finset (Fin m) :=
  Finset.univ.filter fun c => s c i x = true

/-- **The summands of the complex are the states of the diagram** `D`, moved by `h` and `q`: `s c`
is the smoothing of the crossing `c` and `P p` the dot on the circle through the point `p`. -/
structure IsCodeCube [CommRing k] {N : ℕ} (K : TangleKom k N) (D : LinkDiagram)
    (s : Fin D.numCrossings → SpotState K)
    (P : MarkedPoint D.toUnorientedDiagram → SpotDot K) (h q : ℤ) : Prop where
  existsUnique : ∀ B : Finset (Fin D.numCrossings),
    ∃! x : Σ i, (K.1.X i).ι, stateSet s x.1 x.2 = B
  degree : ∀ i x, i = (stateSet s i x).card + h
  shift : ∀ i x, ((K.1.X i).X x).shift = (stateSet s i x).card + q
  circles : ∀ i x, ∃ e : ((K.1.X i).X x).smoothing.Loop ≃
      D.toUnorientedDiagram.Circle (stateSet s i x),
    ∀ p l, e l = markedCircle p (stateSet s i x) → P p i x = dotAt _ (.inr (.inl l))
  edge : ∀ i j x y, K.1.d i j x y ≠ 0 →
    ∃ c, c ∉ stateSet s i x ∧ stateSet s j y = insert c (stateSet s i x)
  pass : ∀ p i j x y, Cob3Dotl.homMk k (P p i x) ≫ (K.1.d i j x y).hom =
    (K.1.d i j x y).hom ≫ Cob3Dotl.homMk k (P p j y)
  split : ∀ c i j x y, c ∉ stateSet s i x → stateSet s j y = insert c (stateSet s i x) →
    ∃ (p p' : MarkedPoint D.toUnorientedDiagram)
      (g : Cob3Dotl.of k ((K.1.X j).X y).smoothing ⟶ Cob3Dotl.of k ((K.1.X i).X x).smoothing),
      (K.1.d i j x y).hom ≫ g = Cob3Dotl.homMk k (P p i x) + Cob3Dotl.homMk k (P p' i x)

namespace IsCodeCube

section Moved

variable [CommRing k] {D : LinkDiagram} {h q : ℤ}

/-- The same complex moved. -/
theorem shiftBy {N : ℕ} {K : TangleKom k N} {s : Fin D.numCrossings → SpotState K}
    {P : MarkedPoint D.toUnorientedDiagram → SpotDot K} (H : IsCodeCube K D s P h q) (a b : ℤ) :
    IsCodeCube (K.shift a b) D (fun c => (s c).shift a b) (fun p => (P p).shift a b) (h + a)
      (q + b) where
  existsUnique B := by
    obtain ⟨⟨i, x⟩, hx, hu⟩ := H.existsUnique B
    obtain ⟨i, rfl⟩ : ∃ j, j - a = i := ⟨i + a, add_sub_cancel_right i a⟩
    refine ⟨⟨i, x⟩, hx, fun ⟨j, y⟩ hy => ?_⟩
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (hu ⟨j - a, y⟩ hy)
    obtain rfl : j = i := sub_left_injective h1
    exact congrArg (Sigma.mk j) (eq_of_heq h2)
  degree i x := by
    have := H.degree (i - a) x
    exact (sub_eq_iff_eq_add.1 this).trans (add_assoc _ _ _)
  shift i x := (congrArg (· + b) (H.shift (i - a) x)).trans (add_assoc _ _ _)
  circles i x := H.circles (i - a) x
  edge i j x y hd := H.edge (i - a) (j - a) x y fun h0 => hd
    ((congrArg (ShiftedDotted.shiftBy k N b).map h0).trans (Functor.map_zero _ _ _))
  pass p i j x y := H.pass p (i - a) (j - a) x y
  split c i j x y := H.split c (i - a) (j - a) x y

/-- The same complex with its number of points renamed. -/
theorem castTop {m n n' : ℕ} (e : n = n') {K : TangleKom k (m + n)}
    {s : Fin D.numCrossings → SpotState K}
    {P : MarkedPoint D.toUnorientedDiagram → SpotDot K} (H : IsCodeCube K D s P h q) :
    IsCodeCube (castTop e K) D (fun c => (s c).castTop e) (fun p => (P p).castTop e) h q := by
  subst e
  exact H

end Moved

section Ring

variable [CommRing k] {K : TangleKom k 0} {D : LinkDiagram} {s : Fin D.numCrossings → SpotState K}
  {P : MarkedPoint D.toUnorientedDiagram → SpotDot K} {h q : ℤ}

/-- Every state is that of one summand. -/
theorem bijective (H : IsCodeCube K D s P h q) :
    Bijective fun (x : Σ i, (K.1.X i).ι) c => s c x.1 x.2 := by
  refine ⟨fun x y h => (H.existsUnique (stateSet s x.1 x.2)).unique rfl
    (congrArg trueSet h).symm, fun t => ?_⟩
  obtain ⟨x, hx, -⟩ := H.existsUnique (trueSet t)
  exact ⟨x, trueSet_injective hx⟩

/-- The circles of a summand are those of its state, with the dots at the marked points. -/
theorem exists_loopEquiv (H : IsCodeCube K D s P h q) (hD : D.IsPlanar) (i : ℤ) (x : (K.1.X i).ι)
    {t : (ofUnoriented D.toUnorientedDiagram hD).State} (ht : stateSet s i x = trueSet t) :
    ∃ e : ((K.1.X i).X x).smoothing.Loop ≃ (ofUnoriented D.toUnorientedDiagram hD).Circle t,
      ∀ p, P p i x = dotAt _ (.inr (.inl (e.symm
        ((ofUnoriented D.toUnorientedDiagram hD).circleOf t (pointEdge D hD p))))) := by
  obtain ⟨e, he⟩ := ht ▸ H.circles i x
  refine ⟨e.trans (circleEquivOfUnoriented D.toUnorientedDiagram hD t).symm, fun p => he p _ ?_⟩
  exact (e.apply_symm_apply _).trans (circleEquivOfUnoriented_pointEdge D hD p t)

end Ring

/-- **A complex whose summands are the states of a planar diagram is Khovanov's.** -/
theorem exists_stateComparison [Field k] [CharZero k] {K : TangleKom k 0} {D : LinkDiagram}
    (hD : D.IsPlanar) {s : Fin D.numCrossings → SpotState K}
    {P : MarkedPoint D.toUnorientedDiagram → SpotDot K} {q : ℤ}
    (H : IsCodeCube K D s P (-D.numNegative) q) :
    ∃ φ : ∀ i, EmptyChains K i →ₗ[k] Canon.LinkHomology.Chains k D,
      IsStateComparison K D (D.numPositive - 2 * D.numNegative - q) φ ∧
        (∀ c, IsCrossingAt φ (s c) c) ∧ ∀ p, IsPointUnder φ (P p) p := by
  classical
  let Q := ofUnoriented D.toUnorientedDiagram hD
  -- the summands `X t` of the states `t`, with the maps `d` between them
  let pt : Q.State ≃ Σ i, (K.1.X i).ι := (Equiv.ofBijective _ H.bijective).symm
  have hpt : ∀ t, stateSet s (pt t).1 (pt t).2 = trueSet (n := D.numCrossings) t := fun t =>
    congrArg trueSet (pt.symm_apply_apply t)
  have hmem : ∀ (t : Q.State) c, c ∉ stateSet s (pt t).1 (pt t).2 ↔ t c = false := fun t c => by
    rw [hpt]
    simp [trueSet]
  choose e he using fun t => H.exists_loopEquiv hD (pt t).1 (pt t).2 (hpt t)
  let X : Q.State → ShiftedDotted k 0 := fun t => (K.1.X (pt t).1).X (pt t).2
  let d : ∀ t u, X t ⟶ X u := fun t u => K.1.d (pt t).1 (pt u).1 (pt t).2 (pt u).2
  have hX : ∀ t, (X t).shift = stateHeight t + q := fun t =>
    (H.shift _ _).trans (by rw [hpt]; rfl)
  obtain ⟨μ, hμ⟩ := exists_cubeCoordinates e hX d
    (fun t u h => by
      obtain ⟨c, hc, hu⟩ := H.edge _ _ _ _ h
      rw [hpt, hpt] at hu
      exact ⟨c, (hmem t c).1 hc, trueSet_injective (hu.trans (trueSet_update t c).symm)⟩)
    (fun t u a => by
      obtain ⟨p, rfl⟩ : ∃ p, pointEdge D hD p = a := by
        induction a using Q.edge_cases with
        | dart d => exact ⟨.inl d, rfl⟩
        | loop l => exact ⟨.inr l, rfl⟩
      have := H.pass p _ _ (pt t).2 (pt u).2
      rw [he t p, he u p] at this
      exact this)
    (fun t c hc => by
      obtain ⟨p, p', g, hg⟩ := H.split c _ _ (pt t).2 (pt (update t c true)).2 ((hmem t c).2 hc)
        (by rw [hpt, hpt]; exact trueSet_update t c)
      rw [he t p, he t p'] at hg
      exact ⟨_, _, g, hg⟩)
    (fun t u => by
      refine (sum_eq_sum_degree pt ((pt t).1 + 1) (fun z => K.1.d (pt t).1 z.1 (pt t).2 z.2 ≫
        K.1.d z.1 (pt u).1 z.2 (pt u).2) fun z hz => ?_).trans ?_
      · have h0 := congrFun (congrFun (K.1.shape (pt t).1 z.1 (Ne.symm hz)) (pt t).2) z.2
        exact (congrArg (· ≫ _) h0).trans Limits.zero_comp
      · exact congrFun (congrFun (K.1.d_comp_d (pt t).1 ((pt t).1 + 1) (pt u).1) (pt t).2) (pt u).2)
  -- the chains of all summands together
  let B := fun t => labelBasis k (X t).smoothing (e t)
  let Φ := ((stateCoordinates B).trans (vertexScaling μ)).trans (planarChains k D hD)
  have hΦ : ∀ u (x : EnhancedState Q), Φ u (generatorEquiv _ hD x) = 0 ↔
      (B x.state).repr (u x.state) x.label = 0 := fun u x => by
    have h1 : Φ u (generatorEquiv _ hD x) =
      stateTwist _ hD x * (μ x.state * (B x.state).repr (u x.state) x.label) :=
        planarChains_generatorEquiv k D hD _ x
    rw [h1]
    simp [show (stateTwist _ hD x : k) ≠ 0 from
      left_ne_zero_of_mul_eq_one (stateTwist_mul_self k D hD x)]
  have hB : ∀ t ℓ, (B t).repr 0 ℓ = 0 := fun t ℓ => by rw [map_zero]; rfl
  -- the chains of one degree
  let V := fun z : Σ i, (K.1.X i).ι =>
    Cob3Dotl.of k (Smoothing.circles 0) ⟶ Cob3Dotl.of k ((K.1.X z.1).X z.2).smoothing
  let E : ∀ i, EmptyChains K i →ₗ[k] ∀ t, V (pt t) := fun i =>
    { toFun v t := (Pi.single i v : ∀ i, EmptyChains K i) (pt t).1 (pt t).2
      map_add' v w := funext fun t => congrFun (congrFun (Pi.single_add i v w) (pt t).1) (pt t).2
      map_smul' r v :=
        funext fun t => congrFun (congrFun (Pi.single_smul i r v) (pt t).1) (pt t).2 }
  have hE : ∀ i v t, (pt t).1 ≠ i → E i v t = 0 := fun i v t h =>
    congrFun (Pi.single_eq_of_ne h v) (pt t).2
  have hdeg : ∀ x : EnhancedState Q, (generatorEquiv _ hD x).homologicalDegree = (pt x.state).1 :=
    fun x => by
      rw [H.degree (pt x.state).1 (pt x.state).2, hpt]
      rfl
  refine ⟨fun i => Φ.toLinearMap ∘ₗ E i, ⟨fun i => Φ.injective.comp fun v w h => ?_, fun i => ?_,
    fun i v => ?_, fun i j v hv g hg => ?_⟩, fun c i x v g hg => ?_, fun p i v => ?_⟩
  · have h1 : ∀ z : Σ i, (K.1.X i).ι, (Pi.single i v : ∀ i, EmptyChains K i) z.1 z.2 =
        (Pi.single i w : ∀ i, EmptyChains K i) z.1 z.2 := fun z => by
      obtain ⟨t, rfl⟩ := pt.surjective z
      exact congrFun h t
    exact funext fun x => by simpa using h1 ⟨i, x⟩
  · refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, rfl⟩ g hg
      obtain ⟨x, rfl⟩ := (generatorEquiv _ hD).surjective g
      exact (hΦ _ x).2 ((congrArg (fun f => (B x.state).repr f x.label)
        (hE i v _ fun h => hg ((hdeg x).trans h))).trans (hB _ _))
    · have hu : ∀ t, (pt t).1 ≠ i → Φ.symm w t = 0 := fun t ht =>
        (B t).ext_elem fun ℓ => ((hΦ (Φ.symm w) ⟨t, ℓ⟩).1 (by
          rw [Φ.apply_symm_apply]
          exact hw _ fun h => ht ((hdeg _).symm.trans h))).trans (hB _ _).symm
      let u := LinearEquiv.piCongrLeft k V pt (Φ.symm w)
      have hu' : ∀ t, u (pt t) = Φ.symm w t := fun t => Equiv.piCongrLeft_apply_apply V pt _ t
      refine ⟨fun x => u ⟨i, x⟩, (Φ.symm_apply_eq.1 (funext fun t => ?_)).symm⟩
      by_cases ht : (pt t).1 = i
      · rw [← hu' t]
        change _ = (Pi.single i (fun x => u ⟨i, x⟩) : ∀ i, EmptyChains K i) (pt t).1 (pt t).2
        generalize pt t = z at ht ⊢
        obtain ⟨j, y⟩ := z
        obtain rfl : j = i := ht
        exact (congrArg (fun f : EmptyChains K j => f y)
          (Pi.single_eq_same (M := EmptyChains K) j fun x => u ⟨j, x⟩)).symm
      · exact (hu t ht).trans (hE i _ t ht).symm
  · refine (khovanovDifferential_planarChains k D hD _).trans (congrArg (planarChains k D hD)
      ((hμ _).trans (congrArg (fun u => vertexScaling μ (stateCoordinates B u))
        (funext fun t => ?_))))
    refine (sum_eq_sum_degree pt i (fun z => (Pi.single i v : ∀ i, EmptyChains K i) z.1 z.2 ≫
      (K.1.d z.1 (pt t).1 z.2 (pt t).2).hom) fun z hz => ?_).trans ?_
    · exact (congrArg (fun u : EmptyChains K z.1 => u z.2 ≫ _)
        (Pi.single_eq_of_ne (M := EmptyChains K) hz v)).trans Limits.zero_comp
    · exact (Finset.sum_congr rfl fun y _ => congrArg (fun u : EmptyChains K i => u y ≫
        (K.1.d i (pt t).1 y (pt t).2).hom) (Pi.single_eq_same (M := EmptyChains K) i v)).trans
        (sum_comp_d_hom i v (pt t).1 (pt t).2)
  · obtain ⟨x, rfl⟩ := (generatorEquiv _ hD).surjective g
    have h1 : ((Finset.univ.filter fun C => x.label C = false).card : ℤ) -
        (Finset.univ.filter fun C => x.label C = true).card = j - (X x.state).shift :=
      by_contra fun hne => hg ((hΦ _ x).2 (repr_eq_zero_of_iSupIndep (B x.state)
        (Cob3Dotl.homDeg k (Smoothing.circles 0) (X x.state).smoothing)
        (Cob3Dotl.iSupIndep_homDeg k _ _) _ (labelBasis_mem _ _)
        (hv.single_mem (pt x.state).1 (pt x.state).2) hne))
    have h2 : x.qDegree = stateHeight x.state + (j - (X x.state).shift) := by
      rw [← h1, EnhancedState.qDegree, EnhancedState.height, stateHeight]
      ring
    rw [Canon.LinkHomology.KhovanovGenerator.quantumDegree, bracketDegree_generatorEquiv, h2,
      hX]
    ring
  · obtain ⟨y, rfl⟩ := (generatorEquiv _ hD).surjective g
    have hy : pt y.state = ⟨i, x⟩ := by_contra fun hne => hg ((hΦ _ y).2 ((congrArg
      (fun f => (B y.state).repr f y.label) (single_single_of_ne v _ hne)).trans (hB _ _)))
    have h1 : trueSet (n := D.numCrossings) y.state = stateSet s i x :=
      (hpt _).symm.trans (by rw [hy])
    exact (Finset.ext_iff.1 h1 c).trans (by simp [stateSet])
  · refine Eq.trans (congrArg (planarChains k D hD) (funext fun x => ?_))
      (pointDot_planarChains k D hD p _).symm
    have h1 := single_spotMap (P p) i v (pt x.state).1 (pt x.state).2
    rw [he x.state p] at h1
    have h2 := (actsByMarking_labelBasis e x.state).repr_apply (pointEdge D hD p)
      (E i v x.state) x.label
    rw [basepointMap_apply]
    refine (congrArg (fun f => (μ x.state : k) * (B x.state).repr f x.label) h1).trans
      ((congrArg ((μ x.state : k) * ·) h2).trans ?_)
    rw [mul_ite, mul_zero]
    rfl

end IsCodeCube

end FoamCat

end
