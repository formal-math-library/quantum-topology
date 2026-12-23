import Canon.Lemmas.FoundationalLemmas.SAlgebra.ActionLaws
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeMonoid

/-!
# The predicate `StaysOff` and the map `staysOffHom`

The unit map `λ : S ∧_𝕃 M → M` is an isomorphism only because the maps out of `S ∧_𝕃 M` are
balanced over both copies of `ℒ(1)`.
-/

universe u

open CategoryTheory OnePoint CoordinateFree

noncomputable section

namespace FoundationalLemmas.SAlgebra

open CoordinateFree.IndexingSet (mapIsometry zeroLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The point `x` of `X_V` stays away from the base point along `z`: its translate by `z` is not
the base point at any level that contains `z`. -/
def StaysOff (X : Prespectrum.{u, u} (allLevels U)) (V : allLevels U) (x : X.space V) (z : U) :
    Prop :=
  ∀ (L : allLevels U) (h : V.1 ≤ L.1) (a : ↥(L.1 ⊓ V.1ᗮ)), (a : U) = z →
    X.structureMap V L h (x, OnePoint.some a) ≠ X.base L

/-- Translating a point translates the vectors along which it stays off the base point. -/
theorem staysOff_structureMap_iff (X : Prespectrum.{u, u} (allLevels U)) {V W : allLevels U}
    (h : V.1 ≤ W.1) (x : X.space V) (a : ↥(W.1 ⊓ V.1ᗮ)) {z : U} (hz : z ∈ W.1ᗮ) :
    StaysOff X W (X.structureMap V W h (x, OnePoint.some a)) z ↔ StaysOff X V x (a + z) := by
  constructor
  · intro H L hVL c hc hbase
    have : FiniteDimensional ℝ L.1 := L.2
    have : FiniteDimensional ℝ W.1 := W.2
    let L' : allLevels U := ⟨L.1 ⊔ W.1, show FiniteDimensional ℝ ↥(L.1 ⊔ W.1) from inferInstance⟩
    have hz' : z ∈ L'.1 := by
      rw [show z = c - a by rw [hc, add_sub_cancel_left]]
      exact sub_mem (Submodule.mem_sup_left c.2.1) (Submodule.mem_sup_right a.2.1)
    refine H L' le_sup_right ⟨z, hz', hz⟩ rfl ?_
    rw [X.structureMap_trans]
    refine Eq.trans ?_ (X.structureMap_base L L' le_sup_left
      (OnePoint.some ⟨0, zero_mem _, zero_mem _⟩))
    rw [← hbase, X.structureMap_trans]
    refine congrArg (fun d => X.structureMap V L' _ (x, OnePoint.some d)) (Subtype.ext ?_)
    change (a : U) + z = (c : U) + 0
    rw [hc, add_zero]
  · intro H L hWL b hb hbase
    rw [X.structureMap_trans] at hbase
    exact H L (h.trans hWL) _ (congrArg (fun w => (a : U) + w) hb) hbase

/-- The base point stays off the base point along no orthogonal vector. -/
theorem not_staysOff_base (X : Prespectrum.{u, u} (allLevels U)) {V : allLevels U} {z : U}
    (hz : z ∈ V.1ᗮ) : ¬ StaysOff X V (X.base V) z := fun H => by
  have : FiniteDimensional ℝ V.1 := V.2
  let L : allLevels U :=
    ⟨V.1 ⊔ Submodule.span ℝ {z}, show FiniteDimensional ℝ ↥(V.1 ⊔ _) from inferInstance⟩
  exact H L le_sup_left ⟨z, Submodule.mem_sup_right (Submodule.mem_span_singleton_self z), hz⟩
    rfl (X.structureMap_base _ _ _ _)

open Classical in
/-- The indicator of the vectors along which a point stays off the base point. -/
def staysOffLevel (X : Prespectrum.{u, u} (allLevels U)) {V : allLevels U} (x : X.space V) :
    CofreeMonoid.Level ℕ V where
  val z := if z ∈ V.1ᗮ ∧ StaysOff X V x z then 1 else 0
  eq_zero _ hz := if_neg fun h => hz h.1

open Classical in
/-- The map of a spectrum to the cofree spectrum on `ℕ` by these indicators. -/
def staysOffHom (X : Spectrum.{u, u} (allLevels U)) : X ⟶ CofreeMonoid.spectrum ℕ :=
  ObjectProperty.homMk
    { map := fun V => ⟨fun x => staysOffLevel X.obj x, continuous_top⟩
      map_base := fun V => CofreeMonoid.Level.ext (funext fun z => if_neg fun h =>
        not_staysOff_base X.obj h.1 h.2)
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          change staysOffLevel X.obj (X.obj.structureMap V W h (x, ∞)) = CofreeMonoid.Level.zero W
          rw [X.obj.structureMap_infty]
          exact CofreeMonoid.Level.ext (funext fun z => if_neg fun h =>
            not_staysOff_base X.obj h.1 h.2)
        | coe a =>
          refine CofreeMonoid.Level.ext (funext fun z => ?_)
          change (staysOffLevel X.obj (X.obj.structureMap V W h (x, OnePoint.some a))).val z =
            ((staysOffLevel X.obj x).shift W a.1).val z
          by_cases hz : z ∈ W.1ᗮ
          · rw [CofreeMonoid.Level.shift_val_of_mem _ hz]
            refine if_congr ?_ rfl rfl
            rw [staysOff_structureMap_iff X.obj h x a hz]
            exact ⟨fun q => ⟨add_mem a.2.2 (Submodule.orthogonal_le h hz), q.2⟩,
              fun q => ⟨hz, q.2⟩⟩
          · rw [CofreeMonoid.Level.shift_val_of_notMem _ hz]
            exact if_neg fun q => hz q.1 }

/-- Over an infinite dimensional `U` every finite dimensional subspace has a nonzero orthogonal
vector. -/
theorem exists_orthogonal_ne_zero (hU : ¬ FiniteDimensional ℝ U) (L : allLevels U) :
    ∃ b ∈ L.1ᗮ, b ≠ 0 := by
  have : FiniteDimensional ℝ L.1 := L.2
  refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => hU ?_
  have hL : L.1 = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal L.1, h, Submodule.bot_orthogonal_eq_top]
  exact Module.Finite.equiv (LinearEquiv.ofTop L.1 hL)

/-- An injective unit sends `0` to a point that stays off the base point along `0`. -/
theorem staysOff_unit (hU : ¬ FiniteDimensional ℝ U) {X : Prespectrum.{u, u} (allLevels U)}
    (η : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) X)
    (hinj : ∀ V, Function.Injective fun v : V.1 => η.map V (OnePoint.some v, OnePoint.some 0)) :
    StaysOff X zeroLevel (η.map zeroLevel (OnePoint.some 0, OnePoint.some 0)) 0 := by
  intro L hL a ha hbase
  have hzero : η.map L (OnePoint.some 0, OnePoint.some 0) = X.base L := by
    refine Eq.trans ?_ hbase
    refine Eq.trans ?_ (η.map_structureMap zeroLevel L hL 0 a (OnePoint.some 0))
    exact congrArg (fun v : L.1 => η.map L (OnePoint.some v, OnePoint.some 0))
      (Subtype.ext (by simp [ha]))
  obtain ⟨b, hb, hb0⟩ := exists_orthogonal_ne_zero hU L
  have : FiniteDimensional ℝ L.1 := L.2
  let L' : allLevels U :=
    ⟨L.1 ⊔ Submodule.span ℝ {b}, show FiniteDimensional ℝ ↥(L.1 ⊔ _) from inferInstance⟩
  have key : ∀ c : ↥(L'.1 ⊓ L.1ᗮ),
      η.map L' (OnePoint.some ⟨c.1, c.2.1⟩, OnePoint.some 0) = X.base L' := fun c => by
    refine Eq.trans ?_ (X.structureMap_base L L' le_sup_left (OnePoint.some c))
    rw [← hzero]
    refine Eq.trans ?_ (η.map_structureMap L L' le_sup_left 0 c (OnePoint.some 0))
    exact congrArg (fun v : L'.1 => η.map L' (OnePoint.some v, OnePoint.some 0))
      (Subtype.ext (zero_add (c : U)).symm)
  have hbL : b ∈ L'.1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)
  exact hb0 (congrArg Subtype.val
    (hinj L' ((key ⟨b, hbL, hb⟩).trans (key ⟨0, zero_mem _, zero_mem _⟩).symm)))

variable {𝕃 : LinearIsometriesMonad.{u, u} U} {M : LSpectrum 𝕃}
  (η : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) M.A.obj)

end FoundationalLemmas.SAlgebra
