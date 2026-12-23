import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.SSet.RealizationVertex

/-!
# Eilenberg–MacLane spectra of abelian groups

The realised cocycle spectrum of an abelian group `A` is an Eilenberg–MacLane spectrum of `A`. Its
space of level zero is the discrete space `A`, and suspending the points twice gives a bijection of
`A` with `π_0`, natural in `A`. It is a homomorphism, as the functor `π_0` takes the two projections
of `A × A` to homomorphisms that are jointly injective, and the sum `A × A → A` to a homomorphism.

## Main results

* `FurtherNotions.CharacterDual.bijective_suspendLoop`: suspension in a spectrum whose adjoint maps are
  weak homotopy equivalences.
* `FurtherNotions.CharacterDual.exists_isEilenbergMacLane`: every abelian group has an
  Eilenberg–MacLane spectrum.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite CobordismProgram
open FoundationalLemmas.EilenbergMacLaneSpectrum
open FoundationalLemmas.OmegaExamples (toLoops)
open SSet (cocycleSpace)
open scoped unitInterval Topology

namespace FurtherNotions.CharacterDual

section Suspension

variable (X : SequentialSpectrum.{0})

/-- The rotation of coordinates that moves the first one to the end. -/
def frontToLast (m : ℕ) : C(Fin (m + 1) → I, Fin (m + 1) → I) :=
  ⟨fun y => Fin.snoc (Fin.tail y) (y 0), continuous_pi fun i => by
    induction i using Fin.lastCases with
    | last => simpa using continuous_apply 0
    | cast j => simpa [Fin.tail] using continuous_apply j.succ⟩

/-- The rotation keeps the boundary of the cube. -/
theorem frontToLast_mem_boundary {m : ℕ} {y : Fin (m + 1) → I}
    (hy : y ∈ Cube.boundary (Fin (m + 1))) : frontToLast m y ∈ Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi⟩ := hy
  induction i using Fin.cases with
  | zero => exact ⟨Fin.last m, by simpa [frontToLast] using hi⟩
  | succ j => exact ⟨j.castSucc, by simpa [frontToLast, Fin.tail] using hi⟩

/-- The two rotations of coordinates are inverse to each other. -/
theorem lastToFront_frontToLast {m : ℕ} (y : Fin (m + 1) → I) :
    lastToFront m (frontToLast m y) = y := by
  simp [lastToFront, frontToLast]

/-- **Suspension in an Ω-spectrum**: the classes of the cubes of the space `X_k` are those of the
cubes of one more dimension of `X_{k+1}`, in all dimensions. -/
theorem bijective_suspendLoop {k : ℕ} (h : (toLoops X k).IsWeakHomotopyEquiv) (m : ℕ) :
    Function.Bijective
      (Quotient.map (X.suspendLoop k m) fun _ _ h => X.suspendLoop_homotopic k m h :
        HomotopyGroup (Fin m) (X.space k) (X.base k) →
          HomotopyGroup (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1))) := by
  constructor
  · rintro ⟨p⟩ ⟨q⟩ hpq
    refine (bijective_adjointClass X h m).1 ((cubesOfLoops _ m).injective (Quotient.sound ?_))
    obtain ⟨H⟩ := Quotient.exact hpq
    exact ⟨{
      toFun := fun tz => H (tz.1, lastToFront m tz.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk ((lastToFront m).continuous.comp continuous_snd))
      map_zero_left := fun z => ContinuousMap.HomotopyWith.apply_zero H _
      map_one_left := fun z => ContinuousMap.HomotopyWith.apply_one H _
      prop' := fun t z hz => H.eq_fst t (lastToFront_mem_boundary hz) }⟩
  · rintro ⟨δ⟩
    let δ' : GenLoop (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)) :=
      ⟨δ.1.comp (lastToFront m), fun z hz => δ.2 _ (lastToFront_mem_boundary hz)⟩
    obtain ⟨x, hx⟩ := ((cubesOfLoops (X.base (k + 1)) m).bijective.comp
      (bijective_adjointClass X h m)).2 ⟦δ'⟧
    obtain ⟨γ⟩ := x
    obtain ⟨H⟩ := Quotient.exact hx
    have h0 (y : Fin (m + 1) → I) :
        toLoops X k (γ (Fin.init (frontToLast m y))) (frontToLast m y (Fin.last m)) =
          X.structMap k (y 0, γ (Fin.tail y)) := by
      simp only [frontToLast, ContinuousMap.coe_mk, Fin.init_snoc, Fin.snoc_last]
      rfl
    refine ⟨⟦γ⟧, Quotient.sound ⟨{
      toFun := fun ty => H (ty.1, frontToLast m ty.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk ((frontToLast m).continuous.comp continuous_snd))
      map_zero_left := fun y => (ContinuousMap.HomotopyWith.apply_zero H _).trans (h0 y)
      map_one_left := fun y => (ContinuousMap.HomotopyWith.apply_one H _).trans
        (congrArg δ (lastToFront_frontToLast y))
      prop' := fun t y hy => (H.eq_fst t (frontToLast_mem_boundary hy)).trans (h0 y) }⟩⟩

end Suspension

section Coefficients

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)

/-- The coboundary commutes with homomorphisms of the coefficients. -/
theorem coboundary_comp {X : SSet.{0}} {n : ℕ} (c : X _⦋n⦌ → A) :
    SSet.coboundary (φ ∘ c) = φ ∘ SSet.coboundary c := by
  funext x
  simp [SSet.coboundary]

/-- The cone of a cochain commutes with homomorphisms of the coefficients. -/
theorem coneCochain_comp {X : SSet.{0}} {n : ℕ} (c : X _⦋n⦌ → A) :
    SSet.coneCochain (φ ∘ c) = φ ∘ SSet.coneCochain c := by
  funext x
  change (if _ then _ else _) = φ (if _ then _ else _)
  rw [apply_ite φ, map_zero]
  rfl

/-- The map of the cocycles of degree `n` of a homomorphism of the coefficients. -/
def cocycleMap (n : ℕ) : cocycleSpace A n ⟶ cocycleSpace B n :=
  cocycleSpace.lift (φ ∘ cocycleSpace.gen) (by
    rw [coboundary_comp, cocycleSpace.coboundary_gen]
    exact funext fun _ => map_zero φ)

/-- The tautological cocycle goes to its image under the homomorphism of the coefficients. -/
theorem pullCochain_cocycleMap (n : ℕ) :
    SSet.pullCochain (cocycleMap φ n) cocycleSpace.gen = φ ∘ cocycleSpace.gen :=
  cocycleSpace.pullCochain_lift _ _

/-- The map of cocycle spectra of a homomorphism of the coefficients. -/
def spectrumMap : spectrumOf A ⟶ spectrumOf B :=
  spectrumRealisation.map (X := cocycleSpectrum A) (Y := cocycleSpectrum B)
    ⟨cocycleMap φ, fun n => cocycleSpace.hom_ext (by
      change φ ∘ SSet.pullCochain (cocycleSpace.base A n) cocycleSpace.gen =
        SSet.pullCochain (cocycleSpace.base B n) cocycleSpace.gen
      rw [cocycleSpace.base, cocycleSpace.base, cocycleSpace.pullCochain_lift,
        cocycleSpace.pullCochain_lift]
      exact funext fun _ => map_zero φ),
    fun n => cocycleSpace.hom_ext (by
      change SSet.pullCochain (cocycleSpace.σ A n ≫ _) _ =
        SSet.pullCochain (_ ▷ _ ≫ cocycleSpace.σ B n) _
      rw [SSet.pullCochain_comp, pullCochain_cocycleMap, SSet.pullCochain_comp,
        cocycleSpace.pullCochain_σ, ← SSet.coboundary_pullCochain,
        SSet.pullCochain_whiskerRight_coneCochain, pullCochain_cocycleMap, coneCochain_comp,
        coboundary_comp, ← cocycleSpace.pullCochain_σ]
      rfl)⟩

/-- The point of the space of level zero of an element of the coefficients. -/
def levelPoint (a : A) : (spectrumOf A).space 0 :=
  (cocycleSpace A 0).toTopVertex ((cocycleSpace.ofConst A).app (op ⦋0⦌) a)

/-- Every point of level zero comes from one element of the coefficients. -/
theorem bijective_levelPoint : Function.Bijective (levelPoint (A := A)) := by
  refine Function.Bijective.comp ⟨fun v w h => eq_of_π₀_mk_eq A ?_, toTopVertex_surjective A⟩
    ((cocycleSpace.zeroIso A).app (op ⦋0⦌)).toEquiv.symm.bijective
  rw [← SSet.toTopToπ₀_toTopVertex, h, SSet.toTopToπ₀_toTopVertex]

/-- The points of level zero are natural in the coefficients. -/
theorem spectrumMap_levelPoint (a : A) :
    SequentialSpectrum.Hom.app (spectrumMap φ) 0 (levelPoint a) = levelPoint (φ a) :=
  (SSet.toTop_map_toTopVertex (cocycleMap φ 0) _).trans
    (congrArg _ (toConst_injective B _ rfl))

/-- The cube of dimension zero of an element of the coefficients. -/
def pointLoop (a : A) : GenLoop (Fin 0) ((spectrumOf A).space 0) ((spectrumOf A).base 0) :=
  ⟨ContinuousMap.const _ (levelPoint a), fun _ ⟨i, _⟩ => i.elim0⟩

/-- The class in `π_0` of an element of the coefficients: its point of level zero, suspended
twice. -/
def classOf (a : A) : (spectrumOf A).homotopyGroup 0 :=
  (spectrumOf A).homotopyGroupOf 0 0
    (Quotient.mk _ ((spectrumOf A).suspendLoop 1 1 ((spectrumOf A).suspendLoop 0 0 (pointLoop a))))

/-- The classes in `π_0` are natural in the coefficients. -/
theorem spectrumMap_classOf (a : A) :
    (spectrumMap φ).homotopyGroupMap 0 (classOf a) = classOf (φ a) := by
  refine congrArg (fun γ => (spectrumOf B).homotopyGroupOf 0 0 (Quotient.mk _ γ))
    (((spectrumMap φ).mapLoop_suspendLoop 1 1 _).trans
      (congrArg ((spectrumOf B).suspendLoop 1 1)
        (((spectrumMap φ).mapLoop_suspendLoop 0 0 _).trans
          (congrArg ((spectrumOf B).suspendLoop 0 0) ?_))))
  exact GenLoop.ext _ _ fun _ => spectrumMap_levelPoint φ a

variable (A) in
/-- The bonding maps of the cocycle spectrum are surjective. -/
theorem bonding_surjective (a b : ℕ) {i j : ℕ} (h : i ≤ j) :
    Function.Surjective ((spectrumOf A).bonding a b i j h) := by
  induction j, h using Nat.le_induction with
  | base => exact fun x => ⟨x, (spectrumOf A).bonding_self a b i x⟩
  | succ j h ih =>
    intro x
    obtain ⟨y, rfl⟩ := (bijective_suspendLoop _ (isWeakHomotopyEquiv_toLoops A _) _).2 x
    obtain ⟨z, rfl⟩ := ih y
    exact ⟨z, (spectrumOf A).bonding_succ a b h z⟩

variable (A) in
/-- The elements of the coefficients are those of `π_0`. -/
theorem bijective_classOf : Function.Bijective (classOf (A := A)) := by
  have h₀ : Function.Bijective fun a : A =>
      (Quotient.mk _ (pointLoop a) :
        HomotopyGroup (Fin 0) ((spectrumOf A).space 0) ((spectrumOf A).base 0)) := by
    constructor
    · intro a b hab
      obtain ⟨H⟩ := Quotient.exact hab
      have := discreteTopology_zero A
      have hc := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
        (H.continuous.comp (continuous_id.prodMk continuous_const)) (x := 0) (y := 1)
        (f := fun t => H (t, default))
      exact bijective_levelPoint.1 ((ContinuousMap.HomotopyWith.apply_zero H _).symm.trans
        (hc.trans (ContinuousMap.HomotopyWith.apply_one H _)))
    · rintro ⟨γ⟩
      obtain ⟨a, ha⟩ := bijective_levelPoint.2 (γ default)
      exact ⟨a, congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y =>
        ha.trans (congrArg γ (Subsingleton.elim _ _)))⟩
  refine Function.Bijective.comp (g := (spectrumOf A).homotopyGroupOf 0 0)
    ⟨homotopyGroupOf_zero_injective A, fun z => ?_⟩
    ((bijective_suspendLoop _ (isWeakHomotopyEquiv_toLoops A 1) 1).comp
      ((bijective_suspendLoop _ (isWeakHomotopyEquiv_toLoops A 0) 0).comp h₀))
  obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf 0 z
  obtain ⟨y, rfl⟩ := bonding_surjective A _ _ (Nat.zero_le j) x
  exact ⟨y, ((spectrumOf A).homotopyGroupOf_bonding 0 (Nat.zero_le j) y).symm⟩

end Coefficients

section Additivity

variable {A : Type} [AddCommGroup A]

/-- The class of zero is the unit. -/
theorem classOf_zero : classOf (0 : A) = 1 := by
  obtain ⟨a, ha⟩ := (bijective_classOf A).2 1
  have h := spectrumMap_classOf (0 : A →+ A) a
  rw [ha, map_one] at h
  exact h.symm

/-- The class of a sum is the product of the classes. -/
theorem classOf_add (a b : A) : classOf (a + b) = classOf a * classOf b := by
  have h : classOf (a, b) = classOf (a, (0 : A)) * classOf ((0 : A), b) := by
    obtain ⟨⟨x, y⟩, hxy⟩ := (bijective_classOf (A × A)).2
      (classOf (a, (0 : A)) * classOf ((0 : A), b))
    have hx := congrArg ((spectrumMap (AddMonoidHom.fst A A)).homotopyGroupMap 0) hxy
    have hy := congrArg ((spectrumMap (AddMonoidHom.snd A A)).homotopyGroupMap 0) hxy
    simp only [map_mul, spectrumMap_classOf, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
      classOf_zero, mul_one, one_mul] at hx hy
    rw [← hxy, (bijective_classOf A).1 hx, (bijective_classOf A).1 hy]
  have h' := congrArg ((spectrumMap (AddMonoidHom.coprod (.id A) (.id A))).homotopyGroupMap 0) h
  simpa only [map_mul, spectrumMap_classOf, AddMonoidHom.coprod_apply, AddMonoidHom.id_apply,
    add_zero, zero_add] using h'

variable (A) in
/-- **Every abelian group has an Eilenberg–MacLane spectrum.** -/
theorem exists_isEilenbergMacLane : ∃ (H : SequentialSpectrum.{0})
    (θ : H.homotopyGroup 0 →* Multiplicative A), H.IsEilenbergMacLane θ := by
  let f : Multiplicative A →* (spectrumOf A).homotopyGroup 0 :=
    MonoidHom.mk' (fun a => classOf a.toAdd) fun a b => classOf_add a.toAdd b.toAdd
  let e := MulEquiv.ofBijective f ((bijective_classOf A).comp Multiplicative.toAdd.bijective)
  exact ⟨spectrumOf A, e.symm.toMonoidHom, e.symm.bijective,
    fun k hk => subsingleton_homotopyGroup A hk⟩

end Additivity

end FurtherNotions.CharacterDual
