import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.OmegaStages
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.SSet.CofreeCochains
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# An Eilenberg–MacLane sequential spectrum

The simplicial sets of cocycles with their coboundary structure maps realise to a sequential
spectrum. For the coefficients `ℤ/2` its only nontrivial homotopy group is `π_0`, of order two, so
it is an Eilenberg–MacLane spectrum of `ℤ/2`.

## Main definitions

* `FoundationalLemmas.EilenbergMacLaneSpectrum.spectrumOf A`: the realised cocycle spectrum.

## Main results

* `FoundationalLemmas.EilenbergMacLaneSpectrum.subsingleton_homotopyGroup`: no homotopy outside
  degree `0`.
* `FoundationalLemmas.EilenbergMacLaneSpectrum.exists_isEilenbergMacLane_zmod_two`: an
  Eilenberg–MacLane spectrum of `ℤ/2` exists.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite CobordismProgram
open SSet (cocycleSpace)
open scoped unitInterval Topology

namespace FoundationalLemmas.EilenbergMacLaneSpectrum

variable (A : Type) [AddCommGroup A]

/-- The cocycle spectrum in simplicial sets. -/
def cocycleSpectrum : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (cocycleSpace A) (cocycleSpace.base A) (cocycleSpace.σ A)
    (fun _ => cocycleSpace.base_whiskerRight_σ) (fun _ => cocycleSpace.whiskerLeft_boundary_σ)

/-- The realised cocycle spectrum. -/
def spectrumOf : SequentialSpectrum.{0} := spectrumRealisation.obj (cocycleSpectrum A)

/-- Its adjoint maps are weak homotopy equivalences. -/
theorem isWeakHomotopyEquiv_toLoops (n : ℕ) :
    (OmegaExamples.toLoops (spectrumOf A) n).IsWeakHomotopyEquiv :=
  OmegaExamples.isWeakHomotopyEquiv_toLoops (cocycleSpectrum A)
    (fun m => cocycleSpace.kanComplex A m)
    (fun m => (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      (cocycleSpace.isWeakEquivalence_adjoint A m)) n

/-- The value of a simplex of `0`-cocycles: its class of components takes no other. -/
theorem toConst_vertex {k : SimplexCategory} (x : (cocycleSpace A 0).obj (op k))
    (i : Fin (k.len + 1)) :
    (cocycleSpace.toConst A).app (op ⦋0⦌) (HigherCat.vertex x i) =
      (cocycleSpace.toConst A).app (op k) x :=
  NatTrans.naturality_apply (cocycleSpace.toConst A) _ x

/-- The value of a `0`-cocycle determines it. -/
theorem toConst_injective (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((cocycleSpace.toConst A).app k) :=
  ((mono_iff_injective _).1 (inferInstanceAs (Mono ((cocycleSpace.zeroIso A).hom.app k))))

/-- Components of `0`-cocycles are single vertices. -/
theorem eq_of_π₀_mk_eq {v w : (cocycleSpace A 0) _⦋0⦌}
    (h : SSet.π₀.mk v = SSet.π₀.mk w) : v = w := by
  apply toConst_injective A
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b e =>
    obtain ⟨e⟩ := e
    refine (congrArg _ e.src_eq.symm).trans (Eq.trans ?_ (congrArg _ e.tgt_eq))
    exact (NatTrans.naturality_apply (cocycleSpace.toConst A) (SimplexCategory.δ 1).op e.edge).trans
      (NatTrans.naturality_apply (cocycleSpace.toConst A) (SimplexCategory.δ 0).op e.edge).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every point of the realised `0`-cocycles is a vertex. -/
theorem toTopVertex_surjective :
    Function.Surjective ((cocycleSpace A 0).toTopVertex) := by
  intro p
  obtain ⟨k, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq p
  let f : k ⟶ ⦋0⦌ := SimplexCategory.const k ⦋0⦌ 0
  let v := HigherCat.vertex x 0
  refine ⟨v, ?_⟩
  have hx : x = (cocycleSpace A 0).map f.op v := toConst_injective A _
    ((toConst_vertex A x 0).symm.trans
      (NatTrans.naturality_apply (cocycleSpace.toConst A) f.op v).symm)
  rw [hx, SSet.toTopSimplexMap_map, SSet.toTopVertex_eq]
  exact congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _)

/-- The realised `0`-cocycles map injectively to the discrete space of their components. -/
theorem toTopToπ₀_injective : Function.Injective (SSet.toTopToπ₀ (cocycleSpace A 0)) := by
  intro p q h
  obtain ⟨v, rfl⟩ := toTopVertex_surjective A p
  obtain ⟨w, rfl⟩ := toTopVertex_surjective A q
  rw [SSet.toTopToπ₀_toTopVertex, SSet.toTopToπ₀_toTopVertex] at h
  rw [eq_of_π₀_mk_eq A h]

/-- The level `0` is discrete. -/
theorem discreteTopology_zero : DiscreteTopology ((spectrumOf A).space 0) := by
  refine discreteTopology_iff_forall_isOpen.2 fun s => ?_
  have h := ((isOpen_discrete (SSet.toTopToπ₀ (cocycleSpace A 0) '' s)).preimage
    (SSet.toTopToπ₀ (cocycleSpace A 0)).hom.continuous)
  exact (toTopToπ₀_injective A).preimage_image s ▸ h

/-- The points of the level `0` are the coefficients. -/
theorem nonempty_equiv_zero : Nonempty (A ≃ (spectrumOf A).space 0) :=
  ⟨((cocycleSpace.zeroIso A).app (op ⦋0⦌)).toEquiv.symm.trans
    (Equiv.ofBijective ((cocycleSpace A 0).toTopVertex)
      ⟨fun v w h => eq_of_π₀_mk_eq A (by
        rw [← SSet.toTopToπ₀_toTopVertex, h, SSet.toTopToπ₀_toTopVertex]),
        toTopVertex_surjective A⟩)⟩

/-- The higher levels are path connected. -/
theorem pathConnectedSpace_succ (m : ℕ) : PathConnectedSpace ((spectrumOf A).space (m + 1)) := by
  refine SSet.pathConnectedSpace_toTop (v := (cocycleSpace.base A (m + 1)).app _ PUnit.unit)
    fun w => ?_
  obtain ⟨e, he⟩ := SSet.exists_coboundary_eq_of_stdSimplex w.1 (by
    have h := w.2
    rwa [AddMonoidHom.mem_ker, SSet.coboundaryHom_apply] at h)
  let G : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ cocycleSpace A (m + 1) :=
    cocycleSpace.lift (SSet.coboundary (SSet.coneCochain e)) (SSet.coboundary_coboundary _)
  have h₁ : SSet.ι₁ ≫ G = SSet.yonedaEquiv.symm w := cocycleSpace.hom_ext (by
    rw [SSet.pullCochain_comp, cocycleSpace.pullCochain_lift, ← SSet.coboundary_pullCochain,
      SSet.pullCochain_ι₁_coneCochain, he]
    exact funext fun s => by
      obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
      exact (cocycleSpace.gen_map w φ).symm)
  have h₀ : SSet.ι₀ ≫ G = toUnit _ ≫ cocycleSpace.base A (m + 1) := by
    rw [cocycleSpace.toUnit_base]
    refine cocycleSpace.hom_ext ?_
    rw [SSet.pullCochain_comp, cocycleSpace.pullCochain_lift, ← SSet.coboundary_pullCochain,
      SSet.pullCochain_ι₀_coneCochain, SSet.coboundary_zero, cocycleSpace.pullCochain_lift]
  let d : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine ⟨G.app _ ((Δ[0] : SSet.{0}).σ 0 d, SSet.stdSimplex.objEquiv.symm (𝟙 _)), ?_, ?_⟩
  · refine (SSet.δ_naturality_apply G 1 _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun F : (Δ[0] : SSet.{0}) ⟶ cocycleSpace A (m + 1) =>
      F.app _ d) h₀)
    exact congrArg _ (Prod.ext
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      (SSet.stdSimplex.obj₀Equiv.injective rfl))
  · refine (SSet.δ_naturality_apply G 0 _).symm.trans ?_
    refine Eq.trans ?_ ((congrArg (fun F : (Δ[0] : SSet.{0}) ⟶ cocycleSpace A (m + 1) =>
      F.app _ d) h₁).trans ((congrArg (fun x => x) ?_)))
    · exact congrArg _ (Prod.ext
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      (SSet.stdSimplex.obj₀Equiv.injective rfl))
    · exact SSet.yonedaEquiv_symm_app_objEquiv_symm w (𝟙 _) |>.trans (by simp)

/-- The cube of dimension `i + r` at the level `j + r` counts as that of dimension `i` at `j`. -/
theorem nonempty_levelEquiv (i j r : ℕ) :
    Nonempty (HomotopyGroup (Fin (i + r)) ((spectrumOf A).space (j + r))
      ((spectrumOf A).base (j + r)) ≃
        HomotopyGroup (Fin i) ((spectrumOf A).space j) ((spectrumOf A).base j)) := by
  induction r with
  | zero => exact ⟨Equiv.refl _⟩
  | succ r ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨f⟩ := nonempty_stageEquiv (spectrumOf A) (k := j + r)
      (isWeakHomotopyEquiv_toLoops A _) (i + r)
    exact ⟨f.trans e⟩

/-- A level has no homotopy outside the degree of its index, in positive degrees. -/
theorem subsingleton_level {p q : ℕ} (hp : 1 ≤ p) (h : p ≠ q) :
    Subsingleton (HomotopyGroup (Fin p) ((spectrumOf A).space q) ((spectrumOf A).base q)) := by
  rcases lt_or_gt_of_ne h with hpq | hpq
  · obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 + p := ⟨q - p - 1, by omega⟩
    obtain ⟨e⟩ := nonempty_levelEquiv A 0 (d + 1) p
    have := pathConnectedSpace_succ A d
    have hz : Subsingleton (ZerothHomotopy ((spectrumOf A).space (d + 1))) := ⟨by
      rintro ⟨x⟩ ⟨y⟩
      exact Quotient.sound (PathConnectedSpace.joined x y)⟩
    have h0 : Subsingleton (HomotopyGroup (Fin 0) ((spectrumOf A).space (d + 1))
        ((spectrumOf A).base (d + 1))) :=
      HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    rw [Nat.zero_add] at e
    exact e.subsingleton
  · obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 + q := ⟨p - q - 1, by omega⟩
    obtain ⟨e⟩ := nonempty_levelEquiv A (d + 1) 0 q
    have := discreteTopology_zero A
    have h0 := HomotopyGroup.subsingleton_of_totallyDisconnected (N := Fin (d + 1))
      ((spectrumOf A).base 0)
    rw [Nat.zero_add] at e
    exact e.subsingleton

/-- The group `π_q` of the level `q` has the size of the coefficients. -/
theorem natCard_level (q : ℕ) :
    Nat.card (HomotopyGroup (Fin q) ((spectrumOf A).space q) ((spectrumOf A).base q)) =
      Nat.card A := by
  obtain ⟨e⟩ := nonempty_levelEquiv A 0 0 q
  obtain ⟨c⟩ := nonempty_equiv_zero A
  rw [Nat.zero_add] at e
  rw [Nat.card_congr e, Nat.card_congr HomotopyGroup.pi0EquivZerothHomotopy, Nat.card_congr c]
  have := discreteTopology_zero A
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.mk (pathSetoid ((spectrumOf A).space 0)))
    ⟨fun x y hxy => ?_, Quot.mk_surjective⟩)).symm
  obtain ⟨γ⟩ := Quotient.exact hxy
  have hc := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
    (x := 0) (y := 1)
  rwa [γ.source, γ.target] at hc

/-- **The cocycle spectrum has no homotopy outside degree `0`.** -/
theorem subsingleton_homotopyGroup {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((spectrumOf A).homotopyGroup n) := by
  have key : ∀ z : (spectrumOf A).homotopyGroup n, z = 1 := fun z => by
    obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf n z
    have := subsingleton_level A (p := n.toNat + 2 + j) (q := (-n).toNat + 2 + j) (by omega)
      (by omega)
    rw [Subsingleton.elim x 1, map_one]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- The bonding maps of the cocycle spectrum are injective. -/
theorem bonding_injective (a b : ℕ) {i j : ℕ} (h : i ≤ j) :
    Function.Injective ((spectrumOf A).bonding a b i j h) := by
  induction j, h using Nat.le_induction with
  | base => exact fun x y e => by simpa using e
  | succ j h ih =>
    intro x y e
    rw [SequentialSpectrum.bonding_succ _ a b h, SequentialSpectrum.bonding_succ _ a b h] at e
    exact ih (suspensionHom_injective _ (isWeakHomotopyEquiv_toLoops A _) _ e)

/-- The class map of the first stage is injective. -/
theorem homotopyGroupOf_zero_injective :
    Function.Injective ((spectrumOf A).homotopyGroupOf 0 0) := fun x y h => by
  obtain ⟨l, hi, _, e⟩ := (SequentialSpectrum.homotopyGroupOf_eq_iff 0 x y).1 h
  exact bonding_injective A _ _ hi e

/-- For finite coefficients `π_0` has as many elements as the coefficients. -/
theorem natCard_homotopyGroup_zero [Finite A] :
    Nat.card ((spectrumOf A).homotopyGroup 0) = Nat.card A := by
  have hfin : ∀ j : ℕ, Finite ((spectrumOf A).Stage (0 : ℤ).toNat ((-(0 : ℤ)).toNat + 2) j) :=
    fun j => by
      refine Nat.finite_of_card_ne_zero ((natCard_level A (2 + j)).trans_ne ?_)
      exact Nat.card_pos.ne'
  refine (Nat.card_eq_of_bijective _ ⟨homotopyGroupOf_zero_injective A, fun z => ?_⟩).symm.trans
    (natCard_level A 2)
  obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf (0 : ℤ) z
  have := hfin j
  obtain ⟨y, rfl⟩ := ((Nat.bijective_iff_injective_and_card _).2
    ⟨bonding_injective A (0 : ℤ).toNat ((-(0 : ℤ)).toNat + 2) (Nat.zero_le j),
      (natCard_level A (2 + 0)).trans (natCard_level A (2 + j)).symm⟩).2 x
  exact ⟨y, ((spectrumOf A).homotopyGroupOf_bonding 0 (Nat.zero_le j) y).symm⟩

/-- **An Eilenberg–MacLane sequential spectrum of `ℤ/2` exists.** -/
theorem exists_isEilenbergMacLane_zmod_two :
    ∃ (H : SequentialSpectrum.{0}) (θ : H.homotopyGroup 0 →* Multiplicative (ZMod 2)),
      H.IsEilenbergMacLane θ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : (spectrumOf (ZMod 2)).homotopyGroup 0 ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (p := 2) ((natCard_homotopyGroup_zero (ZMod 2)).trans (Nat.card_zmod 2))
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))
  exact ⟨spectrumOf (ZMod 2), e.toMonoidHom, e.bijective,
    fun k hk => subsingleton_homotopyGroup (ZMod 2) hk⟩

end FoundationalLemmas.EilenbergMacLaneSpectrum
