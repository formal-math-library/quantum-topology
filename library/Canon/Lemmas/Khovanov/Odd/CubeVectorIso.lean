/-
Isomorphisms of odd Khovanov complexes from isomorphisms of the circle vectors.
-/
import Canon.Khovanov.Odd.SignAssignment
import Canon.Lemmas.Homology.Subquotient
import Canon.Lemmas.Khovanov.Odd.ArrowVectors
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Complexes with isomorphic circle vectors

Let the crossings of two codes correspond, and let, for every state, an integral isomorphism
carry the free group on the circles of one code to that of the other, arrows to arrows, commuting
with the transfer along every edge up to multiples of the vector of that edge.  Then the exterior
powers of these maps carry one odd Khovanov complex to the other, over every ring.

* `KhovanovOdd.CubeVectorIso`: the data.
* `KhovanovOdd.CubeVectorIso.exists_isAnticommuting_homology`: the two homologies.
-/

namespace KhovanovOdd

open Diagram OddKhovanov Function

universe u

variable (R : Type u) [CommRing R] {A B C : Type*}

/-- Integral vectors as vectors over a ring. -/
noncomputable def castVec : (A →₀ ℤ) →+ (A →₀ R) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom R)

/-- The value on a multiple of a basis vector. -/
theorem castVec_single (a : A) (n : ℤ) :
    castVec R (Finsupp.single a n) = Finsupp.single a (n : R) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- An integral linear map over a ring. -/
noncomputable def castMap (L : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)) : (A →₀ R) →ₗ[R] (B →₀ R) :=
  Finsupp.linearCombination R fun a => castVec R (L (Finsupp.single a 1))

/-- The map over the ring extends the integral map. -/
theorem castMap_castVec (L : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)) (v : A →₀ ℤ) :
    castMap R L (castVec R v) = castVec R (L v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a n =>
    rw [castVec_single, castMap, Finsupp.linearCombination_single, ← Finsupp.smul_single_one a n,
      map_smul, map_zsmul, Int.cast_smul_eq_zsmul]

/-- Composites over the ring. -/
theorem castMap_comp (L : (B →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ)) (M : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)) :
    castMap R (L ∘ₗ M) = castMap R L ∘ₗ castMap R M := by
  refine Finsupp.lhom_ext fun a r => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.comp_apply,
    show (Finsupp.single a (1 : R)) = castVec R (Finsupp.single a (1 : ℤ)) by
      rw [castVec_single, Int.cast_one],
    castMap_castVec, castMap_castVec, castMap_castVec, LinearMap.comp_apply]

/-- The identity over the ring. -/
theorem castMap_id : castMap R (LinearMap.id : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ)) = LinearMap.id := by
  refine Finsupp.lhom_ext fun a r => ?_
  rw [castMap, Finsupp.linearCombination_single, LinearMap.id_apply, castVec_single, Int.cast_one,
    Finsupp.smul_single_one, LinearMap.id_apply]

/-- A map induced by a map of bases, over the ring. -/
theorem castMap_lmapDomain (g : A → B) :
    castMap R (Finsupp.lmapDomain ℤ ℤ g) = Finsupp.lmapDomain R R g := by
  refine Finsupp.lhom_ext fun a r => ?_
  rw [castMap, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single, castVec_single,
    Int.cast_one, Finsupp.smul_single_one]

/-- An integral isomorphism over the ring. -/
noncomputable def castEquiv (L : (A →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ)) : (A →₀ R) ≃ₗ[R] (B →₀ R) :=
  LinearEquiv.ofLinearMap (castMap R L.toLinearMap) (castMap R L.symm.toLinearMap)
    (by rw [← castMap_comp, LinearEquiv.comp_symm, castMap_id])
    (by rw [← castMap_comp, LinearEquiv.symm_comp, castMap_id])

/-- An isomorphism of modules on their exterior algebras. -/
noncomputable def exteriorEquiv (L : (A →₀ R) ≃ₗ[R] (B →₀ R)) :
    ExteriorAlgebra R (A →₀ R) ≃ₐ[R] ExteriorAlgebra R (B →₀ R) :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map L.toLinearMap) (ExteriorAlgebra.map L.symm.toLinearMap)
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.comp_symm, ExteriorAlgebra.map_id])
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp, ExteriorAlgebra.map_id])

/-- The isomorphism keeps every exterior power. -/
theorem map_exteriorPower (L : (A →₀ R) ≃ₗ[R] (B →₀ R)) (k : ℕ) :
    (⋀[R]^k (A →₀ R)).map (exteriorEquiv R L).toAlgHom.toLinearMap = ⋀[R]^k (B →₀ R) := by
  unfold ExteriorAlgebra.exteriorPower
  rw [Submodule.map_pow]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨L v, (ExteriorAlgebra.map_apply_ι _ v).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨L.symm w, rfl⟩, (ExteriorAlgebra.map_apply_ι _ _).trans
      (congrArg _ (L.apply_symm_apply w))⟩

variable {R} {D D' : PD}

/-- The arrow vector at the end of its edge is the difference of the split. -/
theorem castVec_arrowVec (a : Arrows D) {t : D.State} {c : D.Crossing} (ht : t c = true) :
    castVec R (arrowVec a t c) = arrowDiff R a t c := by
  rw [arrowVec, if_pos ht, if_pos ht, map_sub, castVec_single, castVec_single, Int.cast_one]
  rfl

/-- Before the change an arrow vanishes exactly if the edge splits. -/
theorem arrowVec_eq_zero_iff (a : Arrows D) {s : D.State} {c : D.Crossing} (hc : s c = false) :
    arrowVec a s c = 0 ↔ D.dartCircle s (c, 0) = D.dartCircle s (c, 2) := by
  rw [arrowVec, hc, sub_eq_zero, Finsupp.single_left_inj one_ne_zero]
  simp only [Bool.false_eq_true, if_false, Arrows.tail, Arrows.head]
  cases a c
  · rfl
  · exact eq_comm

/-- After a merge the arrow of the edge vanishes. -/
theorem arrowVec_update_of_merge (a : Arrows D) {s : D.State} {c : D.Crossing}
    (hc : s c = false) (h : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) :
    arrowVec a (update s c true) c = 0 := by
  have e : D.dartCircle (update s c true) (a.turnedTail c) =
      D.dartCircle (update s c true) (a.turnedHead c) := by
    rw [turnedTail_eq_turnedHead_iff]
    have e0 := ((D.isPlanar.mergeOrSplit_dart s c hc 0).merge
      (by rwa [zero_add, D.circleOf_edgeOf, D.circleOf_edgeOf])).2.1
    rwa [zero_add, D.circleOf_edgeOf, D.circleOf_edgeOf] at e0
  rw [arrowVec, update_self, if_pos rfl, if_pos rfl, e, sub_self]

variable (R) in
/-- The factor of an edge. -/
noncomputable def edgeMultiplier (a : Arrows D) (s t : D.State) (c : D.Crossing) :
    CircleExterior R D t :=
  if D.dartCircle s (c, 0) = D.dartCircle s (c, 2) then
    ExteriorAlgebra.ι R (castVec R (arrowVec a t c)) else 1

/-- The map of an edge on a chain at its source. -/
theorem edgeHom_single (a : Arrows D) {s t : D.State} {c : D.Crossing} (hc : s c = false)
    (ht : t = update s c true) (x : CircleExterior R D s) :
    edgeHom R a ⟨(s, c), hc⟩ (Pi.single s x) =
      Pi.single t (edgeMultiplier R a s t c * transferHom R D s t x) := by
  subst ht
  show LinearMap.single R (CircleExterior R D) _
    (edgeMap R a ⟨(s, c), hc⟩ ((Pi.single s x : ∀ u, CircleExterior R D u) s)) = _
  rw [Pi.single_eq_same, LinearMap.single_apply]
  congr 1
  by_cases h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · rw [edgeMap_of_eq a hc h, edgeMultiplier, if_pos h, castVec_arrowVec a (update_self ..)]
  · rw [edgeMap_of_ne a hc h, edgeMultiplier, if_neg h, one_mul]

/-- An edge vanishes off its source. -/
theorem edgeHom_single_of_ne (a : Arrows D) (e : OddKhovanov.Edge D) {s : D.State}
    (h : e.source ≠ s) (x : CircleExterior R D s) : edgeHom R a e (Pi.single s x) = 0 := by
  show LinearMap.single R (CircleExterior R D) _
    (edgeMap R a e ((Pi.single s x : ∀ u, CircleExterior R D u) e.source)) = 0
  rw [Pi.single_eq_of_ne h, map_zero, map_zero]

/-- Isomorphisms of the circle vectors of two cubes: for every state one that carries arrows to
arrows and commutes with the edges modulo their vectors. -/
structure CubeVectorIso (a : Arrows D) (a' : Arrows D') where
  /-- The correspondence of crossings. -/
  crossing : D.Crossing ≃ D'.Crossing
  /-- The isomorphism at each state. -/
  vec : ∀ s : D.State,
    (D.Circle s →₀ ℤ) ≃ₗ[ℤ] (D'.Circle (crossing.arrowCongr (Equiv.refl Bool) s) →₀ ℤ)
  /-- Arrows go to arrows. -/
  arrow : ∀ s c, vec s (arrowVec a s c) = arrowVec a' _ (crossing c)
  /-- Edges commute modulo their vectors. -/
  transfer : ∀ (s : D.State) (c : D.Crossing), s c = false → ∀ v,
    vec (update s c true) (Finsupp.lmapDomain ℤ ℤ (circleTransfer D s (update s c true)) v) -
      Finsupp.lmapDomain ℤ ℤ (circleTransfer D'
        (crossing.arrowCongr (Equiv.refl Bool) s)
        (crossing.arrowCongr (Equiv.refl Bool) (update s c true))) (vec s v) ∈
      Submodule.span ℤ
        {arrowVec a' (crossing.arrowCongr (Equiv.refl Bool) (update s c true)) (crossing c)}

namespace CubeVectorIso

variable {a : Arrows D} {a' : Arrows D'} (I : CubeVectorIso a a')

/-- The corresponding state. -/
abbrev state : D.State ≃ D'.State := I.crossing.arrowCongr (Equiv.refl Bool)

/-- Its value at a corresponding crossing. -/
theorem state_apply (s : D.State) (c : D.Crossing) : I.state s (I.crossing c) = s c := by
  simp [state]

/-- Changing a crossing commutes with the correspondence of states. -/
theorem state_update (s : D.State) (c : D.Crossing) (b : Bool) :
    I.state (update s c b) = update (I.state s) (I.crossing c) b := by
  funext x
  obtain ⟨x, rfl⟩ := I.crossing.surjective x
  rw [I.state_apply]
  by_cases h : x = c
  · subst h
    rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne (I.crossing.injective.ne h), I.state_apply]

/-- The correspondence of edges. -/
def edgeEquiv : OddKhovanov.Edge D ≃ OddKhovanov.Edge D' :=
  (Equiv.prodCongr I.state I.crossing).subtypeEquiv fun p => by simp [I.state_apply]

variable (R) in
/-- The isomorphism of chain groups. -/
noncomputable def chainEquiv :
    (∀ s : D.State, CircleExterior R D s) ≃ₗ[R] (∀ s : D'.State, CircleExterior R D' s) :=
  (LinearEquiv.piCongrRight fun s =>
    (exteriorEquiv R (castEquiv R (I.vec s))).toLinearEquiv).trans
      (LinearEquiv.piCongrLeft R (CircleExterior R D') I.state)

/-- The value of the isomorphism at a corresponding state. -/
theorem chainEquiv_apply (f : ∀ s : D.State, CircleExterior R D s) (s : D.State) :
    I.chainEquiv R f (I.state s) = exteriorEquiv R (castEquiv R (I.vec s)) (f s) :=
  Equiv.piCongrLeft_apply_apply (CircleExterior R D') I.state _ s

/-- The isomorphism on a chain at one state. -/
theorem chainEquiv_single (s : D.State) (x : CircleExterior R D s) :
    I.chainEquiv R (Pi.single s x) =
      Pi.single (I.state s) (exteriorEquiv R (castEquiv R (I.vec s)) x) := by
  funext u
  obtain ⟨u, rfl⟩ := I.state.surjective u
  rw [chainEquiv_apply]
  by_cases h : u = s
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (I.state.injective.ne h), map_zero]

/-- An edge splits exactly if the corresponding edge splits. -/
theorem split_iff {s : D.State} {c : D.Crossing} (hc : s c = false) :
    D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ↔
      D'.dartCircle (I.state s) (I.crossing c, 0) =
        D'.dartCircle (I.state s) (I.crossing c, 2) := by
  rw [← arrowVec_eq_zero_iff a hc,
    ← arrowVec_eq_zero_iff a' ((I.state_apply s c).trans hc), ← I.arrow]
  exact (I.vec s).map_eq_zero_iff.symm

/-- **The edges commute with the isomorphism.** -/
theorem chainEquiv_edgeHom (e : OddKhovanov.Edge D) (f : ∀ s : D.State, CircleExterior R D s) :
    I.chainEquiv R (edgeHom R a e f) = edgeHom R a' (I.edgeEquiv e) (I.chainEquiv R f) := by
  suffices h : (I.chainEquiv R).toLinearMap ∘ₗ edgeHom R a e =
      edgeHom R a' (I.edgeEquiv e) ∘ₗ (I.chainEquiv R).toLinearMap from LinearMap.congr_fun h f
  refine LinearMap.pi_ext fun s x => ?_
  obtain ⟨⟨u, c⟩, hc⟩ := e
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, chainEquiv_single]
  by_cases hs : u = s
  · subst hs
    set t := update u c true with ht
    have hc' : I.state u (I.crossing c) = false := (I.state_apply u c).trans hc
    rw [edgeHom_single a hc ht, chainEquiv_single]
    show _ = edgeHom R a' ⟨(I.state u, I.crossing c), hc'⟩ _
    rw [edgeHom_single a' hc' (I.state_update u c true)]
    congr 1
    set δ := arrowVec a' (I.state t) (I.crossing c) with hδ
    have hdiff : ∀ v : D.Circle u →₀ R, ∃ r : R,
        (castMap R (I.vec t).toLinearMap ∘ₗ Finsupp.lmapDomain R R (circleTransfer D u t)) v -
          (Finsupp.lmapDomain R R (circleTransfer D' (I.state u) (I.state t)) ∘ₗ
            castMap R (I.vec u).toLinearMap) v = r • castVec R δ := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add f g hf hg =>
        obtain ⟨r, hr⟩ := hf
        obtain ⟨r', hr'⟩ := hg
        exact ⟨r + r', by rw [map_add, map_add, add_sub_add_comm, hr, hr', add_smul]⟩
      | single C r =>
        obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1
          (I.transfer u c hc (Finsupp.single C 1))
        refine ⟨r * n, ?_⟩
        rw [← castMap_lmapDomain (R := R) (circleTransfer D u t),
          ← castMap_lmapDomain (R := R) (circleTransfer D' (I.state u) (I.state t)),
          ← castMap_comp, ← castMap_comp,
          ← Finsupp.smul_single_one C r, map_smul, map_smul, ← smul_sub, mul_smul,
          show (Finsupp.single C (1 : R)) = castVec R (Finsupp.single C (1 : ℤ)) by
            rw [castVec_single, Int.cast_one],
          castMap_castVec, castMap_castVec, ← map_sub, Int.cast_smul_eq_zsmul, ← map_zsmul]
        congr 2
        exact hn.symm
    show exteriorEquiv R _ (edgeMultiplier R a u t c * transferHom R D u t x) =
      edgeMultiplier R a' (I.state u) (I.state t) (I.crossing c) *
        transferHom R D' (I.state u) (I.state t) (exteriorEquiv R _ x)
    rw [map_mul]
    unfold transferHom exteriorEquiv
    simp only [AlgEquiv.ofAlgHom_apply]
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ExteriorAlgebra.map_comp_map]
    by_cases h : D.dartCircle u (c, 0) = D.dartCircle u (c, 2)
    · have hP : ExteriorAlgebra.map (castEquiv R (I.vec t)).toLinearMap (edgeMultiplier R a u t c) =
          edgeMultiplier R a' (I.state u) (I.state t) (I.crossing c) := by
        rw [edgeMultiplier, edgeMultiplier, if_pos h, if_pos ((I.split_iff hc).1 h),
          ExteriorAlgebra.map_apply_ι]
        congr 1
        exact (castMap_castVec R _ _).trans (congrArg _ (I.arrow t c))
      rw [hP, edgeMultiplier, if_pos ((I.split_iff hc).1 h)]
      refine ExteriorAlgebra.mul_map_eq_mul_map
        (fun w => ExteriorAlgebra.ι_mul_ι_eq_neg _ w) (fun v => ?_) x
      obtain ⟨r, hr⟩ := hdiff v
      refine (congrArg (fun w => ExteriorAlgebra.ι R (castVec R δ) * ExteriorAlgebra.ι R w)
        hr).trans ?_
      rw [map_smul, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]
    · rw [edgeMultiplier, edgeMultiplier, if_neg h, if_neg fun h' => h ((I.split_iff hc).2 h'),
        map_one,
        one_mul, one_mul]
      congr 2
      ext1 C
      refine LinearMap.ext fun r => ?_
      obtain ⟨n, hn⟩ := hdiff (Finsupp.single C r)
      rw [show δ = 0 from (I.arrow t c).symm.trans
        ((congrArg _ (arrowVec_update_of_merge a hc h)).trans (map_zero _)), map_zero, smul_zero,
        sub_eq_zero] at hn
      exact hn
  · rw [edgeHom_single_of_ne a ⟨(u, c), hc⟩ hs, map_zero, edgeHom_single_of_ne a']
    exact I.state.injective.ne hs

/-- The isomorphism carries each bidegree onto the same bidegree. -/
theorem map_chainPiece (o : D.Orientation) (o' : D'.Orientation)
    (hsign : ∀ c, D'.sign o' (I.crossing c) = D.sign o c) (i j : ℤ) :
    (chainPiece R D o i j).map (I.chainEquiv R).toLinearMap = chainPiece R D' o' i j := by
  have hfilter : ∀ (p : D.Crossing → Prop) (q : D'.Crossing → Prop) [DecidablePred p]
      [DecidablePred q], (∀ c, p c ↔ q (I.crossing c)) →
      (Finset.univ.filter q).card = (Finset.univ.filter p).card := by
    intro p q _ _ h
    exact (Finset.card_equiv I.crossing fun c => by simp [h]).symm
  have hcard : ∀ s, Fintype.card (D'.Circle (I.state s)) = Fintype.card (D.Circle s) := fun s => by
    have := (I.vec s).finrank_eq
    rwa [Module.finrank_finsupp_self, Module.finrank_finsupp_self, eq_comm] at this
  ext g
  obtain ⟨f, rfl⟩ := (I.chainEquiv R).surjective g
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  simp only [chainPiece, Submodule.mem_pi, Set.mem_univ, true_implies]
  rw [I.state.symm.forall_congr_left]
  refine forall_congr' fun s => ?_
  rw [Equiv.symm_symm, chainEquiv_apply]
  simp only [hcard, hfilter (fun c => s c = true) (fun c => I.state s c = true)
      fun c => by rw [I.state_apply],
    hfilter (fun c => D.sign o c = -1) (fun c => D'.sign o' c = -1) fun c => by rw [hsign],
    hfilter (fun c => D.sign o c = 1) (fun c => D'.sign o' c = 1) fun c => by rw [hsign]]
  simp only [← map_exteriorPower R (castEquiv R (I.vec s)), ← Submodule.map_iSup]
  exact (Function.Injective.mem_set_image
    (f := exteriorEquiv R (castEquiv R (I.vec s))) (AlgEquiv.injective _)).symm

/-- The differentials commute with the isomorphism, the signs carried along. -/
theorem chainEquiv_differential (ε : OddKhovanov.Edge D → ℤˣ)
    (f : ∀ s : D.State, CircleExterior R D s) :
    differential R a' (ε ∘ I.edgeEquiv.symm) (I.chainEquiv R f) =
      I.chainEquiv R (differential R a ε f) := by
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    I.chainEquiv_edgeHom, Function.comp_apply]
  exact (I.edgeEquiv.sum_comp fun e => ((ε (I.edgeEquiv.symm e) : ℤ) : R) •
    edgeHom R a' e (I.chainEquiv R f)).symm.trans (by simp)

/-- Anticommuting signs go to anticommuting signs. -/
theorem isAnticommuting {ε : OddKhovanov.Edge D → ℤˣ} (hε : IsAnticommuting a ε) :
    IsAnticommuting a' (ε ∘ I.edgeEquiv.symm) := by
  intro g
  obtain ⟨s, hs⟩ := I.state.surjective g.source
  obtain ⟨c, hc⟩ := I.crossing.surjective g.fst
  obtain ⟨b, hb⟩ := I.crossing.surjective g.snd
  have hne : c ≠ b := fun h => g.fst_ne_snd (by rw [← hc, ← hb, h])
  have hsc : s c = false := by rw [← I.state_apply s c, hs, hc, g.source_fst]
  have hsb : s b = false := by rw [← I.state_apply s b, hs, hb, g.source_snd]
  have key : ∀ {p : D.State × D.Crossing} (hp : p.1 p.2 = false)
      {q : D'.State × D'.Crossing} (hq : q.1 q.2 = false),
      I.state p.1 = q.1 → I.crossing p.2 = q.2 → I.edgeEquiv ⟨p, hp⟩ = ⟨q, hq⟩ :=
    fun _ _ _ h1 h2 => Subtype.ext (Prod.ext h1 h2)
  -- the square over `g`, whose two crossings may come in either order
  obtain ⟨d₁, d₂, d₃, d₄, e1, e2, e3, e4, hsum⟩ : ∃ d₁ d₂ d₃ d₄ : OddKhovanov.Edge D,
      I.edgeEquiv d₁ = g.edge₁ ∧ I.edgeEquiv d₂ = g.edge₂ ∧ I.edgeEquiv d₃ = g.edge₃ ∧
        I.edgeEquiv d₄ = g.edge₄ ∧
        ((ε d₁ * ε d₂ : ℤˣ) : ℤ) • (edgeHom ℤ a d₂ ∘ₗ edgeHom ℤ a d₁) +
          ((ε d₃ * ε d₄ : ℤˣ) : ℤ) • (edgeHom ℤ a d₄ ∘ₗ edgeHom ℤ a d₃) = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · let f : Face D := ⟨s, c, b, hlt, hsc, hsb⟩
      exact ⟨f.edge₁, f.edge₂, f.edge₃, f.edge₄, key _ _ hs hc,
        key _ _ (by rw [I.state_update, hs, hc]) hb, key _ _ hs hb,
        key _ _ (by rw [I.state_update, hs, hb]) hc, hε f⟩
    · let f : Face D := ⟨s, b, c, hlt, hsb, hsc⟩
      exact ⟨f.edge₃, f.edge₄, f.edge₁, f.edge₂, key _ _ hs hc,
        key _ _ (by rw [I.state_update, hs, hc]) hb, key _ _ hs hb,
        key _ _ (by rw [I.state_update, hs, hb]) hc, (add_comm _ _).trans (hε f)⟩
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (I.chainEquiv ℤ).surjective x
  have h := congrArg (I.chainEquiv ℤ) (LinearMap.congr_fun hsum x)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    LinearMap.comp_apply, map_add, map_smul, map_zero, I.chainEquiv_edgeHom, e1, e2,
    e3, e4] at h
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Face.path,
    Face.path', LinearMap.comp_apply, Function.comp_apply, ← e1, ← e2, ← e3, ← e4,
    Equiv.symm_apply_apply] using h

include I in
/-- **Isomorphic circle vectors give isomorphic homology**, for signs carried along, which again
make every face anticommute. -/
theorem exists_isAnticommuting_homology (o : D.Orientation) (o' : D'.Orientation)
    (hsign : ∀ c, D'.sign o' (I.crossing c) = D.sign o c) {ε : OddKhovanov.Edge D → ℤˣ}
    (hε : IsAnticommuting a ε) :
    ∃ ε', IsAnticommuting a' ε' ∧ ∀ i j : ℤ,
      Nonempty (homology R D o a ε i j ≃ₗ[R] homology R D' o' a' ε' i j) := by
  refine ⟨_, I.isAnticommuting hε, fun i j => ?_⟩
  obtain ⟨e⟩ := Submodule.nonempty_subquotient_linearEquiv_of_injective
    (differential R a' (ε ∘ I.edgeEquiv.symm)) (differential R a ε)
    (I.chainEquiv R).toLinearMap (I.chainEquiv R).injective (I.chainEquiv_differential ε)
    (chainPiece R D o i j) (chainPiece R D o (i - 1) j)
  rw [I.map_chainPiece o o' hsign, I.map_chainPiece o o' hsign] at e
  exact ⟨e⟩

end CubeVectorIso

end KhovanovOdd
