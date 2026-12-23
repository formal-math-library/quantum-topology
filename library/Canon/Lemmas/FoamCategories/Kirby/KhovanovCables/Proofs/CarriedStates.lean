/-
Chain maps of closed smoothings as maps of labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StateComparison

/-!
# Chain maps on labelled states

Comparisons of two complexes of closed smoothings with the labelled states of diagrams carry a chain
map of the complexes to a linear map of the labelled states.  It respects the differentials, the
degrees, and the crossings and points that the chain map keeps.

## Main definitions

* `FoamCat.carryStates`: the map of labelled states.

## Main results

* `FoamCat.carryStates_apply`: it follows the comparisons.
* `FoamCat.khovanovDifferential_comp_carryStates`: it is a chain map.
* `FoamCat.degree_of_carryStates_ne_zero`, `FoamCat.mem_state_iff_of_carryStates_ne_zero`: it keeps
  the degrees and the crossings.
* `FoamCat.pointDot_comp_carryStates`: it commutes with dots.
-/

open CategoryTheory BarNatan
open Canon.LinkHomology

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {K K' K'' : TangleKom k 0} {D D' D'' : Canon.LinkDiagram}
  {d d' d'' : ℤ}

/-! ### Matrices of cobordisms -/

section Entries

variable {n : ℕ} {M N P : Mat_ (ShiftedDotted k n)}

/-- The entries of a composite. -/
theorem cobEntry_comp (f : M ⟶ N) (g : N ⟶ P) (x : M.ι) (z : P.ι) :
    cobEntry (f ≫ g) x z = ∑ y, cobEntry f x y ≫ cobEntry g y z :=
  (ShiftedDotted.forget k n).map_sum _ _

/-- The entries have the degrees of the shifts. -/
theorem cobEntry_mem_homDeg (f : M ⟶ N) (x : M.ι) (y : N.ι) :
    cobEntry f x y ∈ Cob3Dotl.homDeg k (M.X x).smoothing (N.X y).smoothing
      ((M.X x).shift - (N.X y).shift) := by
  rw [← Cob3Dotl.homogeneous_eq_homDeg]
  exact (f x y).property

end Entries

/-- The composite of matrices acts by the composite of their actions. -/
theorem emptyMap_comp {i j l : ℤ} (f : K.1.X i ⟶ K'.1.X j) (g : K'.1.X j ⟶ K''.1.X l)
    (v : EmptyChains K i) : emptyMap (f ≫ g) v = emptyMap g (emptyMap f v) := funext fun z => by
  simp only [emptyMap, LinearMap.coe_mk, AddHom.coe_mk, cobEntry_comp, Preadditive.comp_sum,
    Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_comm

/-- The identity acts as the identity. -/
theorem emptyMap_id {i : ℤ} (v : EmptyChains K i) : emptyMap (𝟙 (K.1.X i)) v = v :=
  funext fun y => by
    classical
    refine (Finset.sum_eq_single y (fun x _ hx => ?_) fun h => absurd (Finset.mem_univ y) h).trans
      ?_
    · have e : cobEntry (𝟙 (K.1.X i)) x y = 0 :=
        congrArg InducedWideCategory.Hom.hom (Mat_.id_apply_of_ne _ _ _ hx)
      rw [e, Limits.comp_zero]
    · have e : cobEntry (𝟙 (K.1.X i)) y y = 𝟙 _ :=
        congrArg (ShiftedDotted.forget k 0).map (Mat_.id_apply_self (K.1.X i) y)
      rw [e, Category.comp_id]

/-- Matrices keep the quantum degree. -/
theorem HasDegree.emptyMap {i i' j : ℤ} {v : EmptyChains K i} (hv : HasDegree v j)
    (f : K.1.X i ⟶ K'.1.X i') : HasDegree (emptyMap f v) j := fun y => by
  refine Submodule.sum_mem _ fun x _ => ?_
  have h := Cob3Dotl.comp_mem_homDeg k (hv x) (cobEntry_mem_homDeg f x y)
  rwa [sub_add_sub_cancel] at h

/-- The part of a chain in one quantum degree. -/
def emptyPart (j : ℤ) {i : ℤ} : EmptyChains K i →ₗ[k] EmptyChains K i :=
  LinearMap.pi fun x => Cob3Dotl.degPart k (j - ((K.1.X i).X x).shift) ∘ₗ LinearMap.proj x

/-- The part in the degree `j` has the degree `j`. -/
theorem hasDegree_emptyPart (j : ℤ) {i : ℤ} (v : EmptyChains K i) : HasDegree (emptyPart j v) j :=
  fun _ => Cob3Dotl.degPart_mem k _ _

/-! ### Chains over labelled states -/

variable {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D} {φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k D'}
  {φ'' : ∀ i, EmptyChains K'' i →ₗ[k] Chains k D''}

open scoped Classical in
/-- The parts of a chain are compared with the parts of its labelled states. -/
theorem IsStateComparison.apply_emptyPart (h : IsStateComparison K D d φ) {i : ℤ} (j : ℤ)
    (v : EmptyChains K i) (g : KhovanovGenerator D.toUnorientedDiagram) :
    φ i (emptyPart j v) g = if g.quantumDegree = j + d then φ i v g else 0 := by
  let L : EmptyChains K i →ₗ[k] k := LinearMap.proj g ∘ₗ φ i
  let c : k := if g.quantumDegree = j + d then 1 else 0
  have key : L ∘ₗ emptyPart j = c • L := by
    refine LinearMap.pi_ext fun x w => ?_
    refine Cob3Dotl.hom_induction_homDeg k (P := fun w =>
      (L ∘ₗ emptyPart j) (Pi.single x w) = (c • L) (Pi.single x w)) ?_ (fun e f hf => ?_)
      (fun f f' hf hf' => ?_) w
    · simp
    · have hdeg : HasDegree (K := K) (i := i) (Pi.single x f) (e + ((K.1.X i).X x).shift) := by
        intro y
        by_cases hy : y = x
        · subst hy
          simpa using hf
        · rw [Pi.single_eq_of_ne hy]
          exact zero_mem _
      have hL : L (Pi.single x f) ≠ 0 → g.quantumDegree = e + ((K.1.X i).X x).shift + d :=
        fun h0 => h.quantumDegree i _ _ hdeg g h0
      have e1 : emptyPart j (Pi.single x f) =
          (Pi.single x (Cob3Dotl.degPart k (j - ((K.1.X i).X x).shift) f) : EmptyChains K i) := by
        funext y
        by_cases hy : y = x
        · subst hy
          simp [emptyPart]
        · simp [emptyPart, Pi.single_eq_of_ne hy]
      rw [LinearMap.comp_apply, e1, LinearMap.smul_apply]
      by_cases he : e = j - ((K.1.X i).X x).shift
      · rw [Cob3Dotl.degPart_of_mem k (he ▸ hf)]
        by_cases h0 : L (Pi.single x f) = 0
        · rw [h0, smul_zero]
        · have := hL h0
          simp only [c]
          rw [if_pos (by omega), one_smul]
      · rw [Cob3Dotl.degPart_of_mem_of_ne k hf he, Pi.single_zero, map_zero]
        by_cases h0 : L (Pi.single x f) = 0
        · rw [h0, smul_zero]
        · have := hL h0
          simp only [c]
          rw [if_neg (by omega), zero_smul]
    · rw [Pi.single_add, map_add, map_add, hf, hf']
  have := LinearMap.congr_fun key v
  simp only [L, c, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply] at this
  rw [this]
  split_ifs <;> simp

open scoped Classical in
/-- A labelled state comes from a chain of its degrees. -/
theorem IsStateComparison.exists_apply_eq_single (h : IsStateComparison K D d φ)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    ∃ v, HasDegree v (g.quantumDegree - d) ∧ φ g.homologicalDegree v = Pi.single g 1 := by
  obtain ⟨v, hv⟩ : Pi.single g (1 : k) ∈ LinearMap.range (φ g.homologicalDegree) := by
    rw [h.range_eq]
    exact fun g' hg' => Pi.single_eq_of_ne
      (fun e : g' = g => hg' (congrArg KhovanovGenerator.homologicalDegree e)) _
  refine ⟨_, hasDegree_emptyPart (g.quantumDegree - d) v, funext fun g' => ?_⟩
  rw [h.apply_emptyPart, hv]
  split_ifs with hg
  · rfl
  · exact (Pi.single_eq_of_ne (M := fun _ => k) (fun e : g' = g => hg (e ▸ by ring)) 1).symm

/-- A chain over a labelled state, of its degrees. -/
def IsStateComparison.lift (h : IsStateComparison K D d φ)
    (g : KhovanovGenerator D.toUnorientedDiagram) : EmptyChains K g.homologicalDegree :=
  (h.exists_apply_eq_single g).choose

open scoped Classical in
/-- It is over the labelled state. -/
theorem IsStateComparison.apply_lift (h : IsStateComparison K D d φ)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    φ g.homologicalDegree (h.lift g) = Pi.single g 1 :=
  (h.exists_apply_eq_single g).choose_spec.2

/-- It has the degree of the labelled state. -/
theorem IsStateComparison.hasDegree_lift (h : IsStateComparison K D d φ)
    (g : KhovanovGenerator D.toUnorientedDiagram) : HasDegree (h.lift g) (g.quantumDegree - d) :=
  (h.exists_apply_eq_single g).choose_spec.1

/-- Linear maps that agree on the states of all chains are equal. -/
theorem IsStateComparison.hom_ext (h : IsStateComparison K D d φ) {M : Type*} [AddCommGroup M]
    [Module k M] {E E' : Chains k D →ₗ[k] M} (hE : ∀ i v, E (φ i v) = E' (φ i v)) : E = E' := by
  classical
  refine (Pi.basisFun k _).ext fun g => ?_
  have e := hE _ (h.lift g)
  rw [h.apply_lift] at e
  rw [Pi.basisFun_apply]
  convert e

/-! ### Carried maps -/

variable {s : ℤ → ℤ}

/-- **The map of labelled states** of maps between the chain objects, under comparisons. -/
def carryStates (h : IsStateComparison K D d φ)
    (φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k D') (F : ∀ i, K.1.X i ⟶ K'.1.X (s i)) :
    Chains k D →ₗ[k] Chains k D' :=
  (Pi.basisFun k _).constr k fun g => φ' _ (emptyMap (F _) (h.lift g))

open scoped Classical in
/-- The map of labelled states on one of them. -/
theorem carryStates_single (h : IsStateComparison K D d φ) (F : ∀ i, K.1.X i ⟶ K'.1.X (s i))
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    carryStates h φ' F (Pi.single g 1) = φ' _ (emptyMap (F _) (h.lift g)) := by
  have := (Pi.basisFun k (KhovanovGenerator D.toUnorientedDiagram)).constr_basis k
    (fun g => φ' _ (emptyMap (F _) (h.lift g))) g
  rwa [Pi.basisFun_apply] at this

/-- **The map of labelled states follows the comparisons.** -/
theorem carryStates_apply (h : IsStateComparison K D d φ) (F : ∀ i, K.1.X i ⟶ K'.1.X (s i)) (i : ℤ)
    (v : EmptyChains K i) : carryStates h φ' F (φ i v) = φ' _ (emptyMap (F i) v) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, φ i w = φ i v ∧
      carryStates h φ' F (φ i v) = φ' _ (emptyMap (F i) w) := by
    have hz : φ i v ∈ heightChains k D i := h.range_eq i ▸ LinearMap.mem_range_self _ v
    generalize φ i v = z at hz
    have hsum : z = ∑ g, z g • (Pi.single g 1 : Chains k D) := by
      funext g
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Finset.sum_induction _ (fun z => ∃ w, φ i w = z ∧
      carryStates h φ' F z = φ' _ (emptyMap (F i) w)) ?_ ⟨0, by simp, by simp⟩ fun g _ => ?_
    · rintro _ _ ⟨y, rfl, hy⟩ ⟨y', rfl, hy'⟩
      exact ⟨y + y', map_add _ _ _, by rw [map_add, hy, hy', map_add, map_add]⟩
    · by_cases hg : g.homologicalDegree = i
      · subst hg
        refine ⟨z g • h.lift g, ?_, ?_⟩
        · rw [map_smul, h.apply_lift]
        · rw [map_smul, carryStates_single, map_smul, map_smul]
      · rw [hz g hg, zero_smul]
        exact ⟨0, by simp, by simp⟩
  rw [hw.2, h.injective i hw.1]

/-- **The map of labelled states of a chain map is a chain map.** -/
theorem khovanovDifferential_comp_carryStates (h : IsStateComparison K D d φ)
    (h' : IsStateComparison K' D' d' φ') (F : K.1 ⟶ K'.1) :
    khovanovDifferential k D' ∘ₗ carryStates h φ' F.f =
      carryStates h φ' F.f ∘ₗ khovanovDifferential k D :=
  h.hom_ext fun i v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, carryStates_apply, h'.comm, h.comm,
      carryStates_apply, ← emptyMap_comp, ← emptyMap_comp, F.comm]

/-- The map of labelled states of a composite. -/
theorem carryStates_comp (h : IsStateComparison K D d φ) (h' : IsStateComparison K' D' d' φ')
    (F : K.1 ⟶ K'.1) (G : K'.1 ⟶ K''.1) :
    carryStates h φ'' (F ≫ G).f = carryStates h' φ'' G.f ∘ₗ carryStates h φ' F.f :=
  h.hom_ext fun i v => by
    rw [carryStates_apply, LinearMap.comp_apply, carryStates_apply, carryStates_apply,
      HomologicalComplex.comp_f, emptyMap_comp]

open scoped Classical in
/-- The map of labelled states keeps the homological degree, and the quantum degree up to the shifts
of the comparisons. -/
theorem degree_of_carryStates_ne_zero (h : IsStateComparison K D d φ)
    (h' : IsStateComparison K' D' d' φ') (F : K.1 ⟶ K'.1)
    {g : KhovanovGenerator D.toUnorientedDiagram} {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : carryStates h φ' F.f (Pi.single g 1) g' ≠ 0) :
    g'.homologicalDegree = g.homologicalDegree ∧
      g'.quantumDegree = g.quantumDegree + (d' - d) := by
  rw [carryStates_single] at hg
  refine ⟨by_contra fun hne => hg ?_, ?_⟩
  · have := LinearMap.mem_range_self (φ' g.homologicalDegree)
      (emptyMap (F.f g.homologicalDegree) (h.lift g))
    rw [h'.range_eq] at this
    exact this g' hne
  · rw [h'.quantumDegree _ _ _ ((h.hasDegree_lift g).emptyMap _) g' hg]
    ring

open scoped Classical in
/-- A chain with a labelled state has one already on a summand. -/
theorem exists_apply_single_ne_zero {i : ℤ} {v : EmptyChains K i}
    {g : KhovanovGenerator D.toUnorientedDiagram} (hv : φ i v g ≠ 0) :
    ∃ x, φ i (Pi.single x (v x)) g ≠ 0 := by
  rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply] at hv
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  exact ⟨x, hx⟩

/-- A chain over a labelled state lives on the summands with its smoothing at a crossing. -/
theorem IsCrossingAt.mem_state_iff (h : IsStateComparison K D d φ) {t : SpotState K}
    {c : Fin D.numCrossings} (hc : IsCrossingAt φ t c)
    {g : KhovanovGenerator D.toUnorientedDiagram} {x} (hx : h.lift g x ≠ 0) :
    c ∈ g.state ↔ t _ x = true := by
  classical
  let v : EmptyChains K g.homologicalDegree := fun x =>
    if c ∈ g.state ↔ t _ x = true then h.lift g x else 0
  have hv : v = h.lift g := h.injective _ (funext fun g' => by
    by_cases hg : c ∈ g'.state ↔ c ∈ g.state
    · rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
      by_contra h0
      obtain ⟨y, hy⟩ := exists_apply_single_ne_zero h0
      by_cases hyg : c ∈ g.state ↔ t _ y = true
      · exact hy (by simp [v, hyg])
      · exact hyg (hg.symm.trans (hc _ _ _ _ hy))
    · rw [h.apply_lift, Pi.single_eq_of_ne (M := fun _ => k) (fun e : g' = g => hg (by rw [e]))]
      by_contra h0
      obtain ⟨y, hy⟩ := exists_apply_single_ne_zero h0
      by_cases hyg : c ∈ g.state ↔ t _ y = true
      · exact hg ((hc _ _ _ _ hy).trans hyg.symm)
      · exact hy (by simp [v, hyg]))
  by_contra hne
  exact hx (by rw [← hv]; exact if_neg hne)

open scoped Classical in
/-- **The map of labelled states keeps the crossings** that the chain map keeps. -/
theorem mem_state_iff_of_carryStates_ne_zero (h : IsStateComparison K D d φ) {F : K.1 ⟶ K'.1}
    {t : SpotState K} {t' : SpotState K'} (hF : KeepsState F t t') {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (hc : IsCrossingAt φ t c) (hc' : IsCrossingAt φ' t' c')
    {g : KhovanovGenerator D.toUnorientedDiagram} {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (hg : carryStates h φ' F.f (Pi.single g 1) g' ≠ 0) : c ∈ g.state ↔ c' ∈ g'.state := by
  rw [carryStates_single] at hg
  obtain ⟨y, hy⟩ := exists_apply_single_ne_zero hg
  have hy0 : emptyMap (F.f _) (h.lift g) y ≠ 0 := fun e => hy (by
    rw [e, Pi.single_zero, map_zero]
    rfl)
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy0
  rw [hc.mem_state_iff h (x := x) fun e => hx (by rw [e, Limits.zero_comp]), hc' _ _ _ _ hy,
    hF _ x y fun e => hx ?_]
  have e' : cobEntry (F.f g.homologicalDegree) x y = 0 := congrArg InducedWideCategory.Hom.hom e
  rw [e', Limits.comp_zero]

/-- **The map of labelled states commutes with the dots** with which the chain map commutes. -/
theorem pointDot_comp_carryStates (h : IsStateComparison K D d φ) {F : K.1 ⟶ K'.1}
    {A : SpotDot K} {A' : SpotDot K'} (hF : CarriesDot F A A')
    {q : MarkedPoint D.toUnorientedDiagram} {q' : MarkedPoint D'.toUnorientedDiagram}
    (hq : IsPointUnder φ A q) (hq' : IsPointUnder φ' A' q') :
    pointDot k D' q' ∘ₗ carryStates h φ' F.f = carryStates h φ' F.f ∘ₗ pointDot k D q :=
  h.hom_ext fun i v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, carryStates_apply, ← hq', ← hq,
      carryStates_apply]
    refine congrArg _ (funext fun y => ?_)
    simp only [emptyMap, spotMap, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.sum_comp,
      Category.assoc]
    exact Finset.sum_congr rfl fun x _ => congrArg (v x ≫ ·) (hF i x y).symm

end FoamCat

end
