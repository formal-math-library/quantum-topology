/-
Turaev's torsion of an Euler structure: the two versions of the library agree.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerReading
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.Lemmas.EulerStructure.IntegralityCore
import Canon.Lemmas.EulerStructure.TorsionFieldMap
import Canon.Lemmas.Links3.Proofs.EulerStructure.Combinatorial
import Canon.Lemmas.Links3.Proofs.EulerStructure.HomologyOrientation

/-!
# Turaev's torsion: two versions

Let `X` be a finite connected CW complex.  `Canon.IsTuraevTorsion` and
`Topology.CWComplex.IsEulerTorsion` both describe Turaev's torsion `τ^φ(X, e, ω)` of a
combinatorial Euler structure `e` and a homology orientation `ω`.  The first uses the abelianised
fundamental group, spiders and complexes given by matrices, the second the first homology,
fundamental families of cells and complexes of vector spaces.  With the Hurewicz isomorphism and
the bijections of Euler structures and of homology orientations the two relations agree, for
every field, and so do the two versions of the maximal abelian torsion.

A finite CW complex is connected exactly when it is path-connected; the hypothesis is stated in
the second form.

## Main definitions

* `Published3.Links.EulerTorsion.hurewiczEquiv`: the Hurewicz isomorphism.
* `Published3.Links.EulerTorsion.fractionEquiv`: the rings of fractions of the two group rings.

## Main results

* `Published3.Links.EulerTorsion.isEulerTorsion_iff`: the torsions agree.
* `Published3.Links.EulerTorsion.isMaximalAbelianTorsion_iff`: the maximal abelian torsions agree.
-/

open CategoryTheory AlgebraicTopology Module Set

noncomputable section

namespace Published3.Links.EulerTorsion

open Published3.Links.EulerStructure Published3.Links.HomologyOrientation

variable {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (univ : Set X)]
  [Topology.RelCWComplex.Finite (univ : Set X)]

/-- The total real homology of a finite CW complex is finite dimensional. -/
instance finite_totalRealHomology : Module.Finite ℝ (Canon.TotalRealHomology X) := by
  obtain ⟨k, h, hk⟩ := Topology.CWComplex.IsEulerTorsion.exists_gradedBasis (X := X)
  have : Finite {i | k i ≠ 0} := hk
  have : Finite (Σ i : ℕ, Fin (k i)) :=
    Finite.of_injective (β := Σ i : {i | k i ≠ 0}, Fin (k i))
      (fun x => ⟨⟨x.1, fun h0 => (Fin.cast h0 x.2).elim0⟩, x.2⟩) fun x y hxy => by
        obtain ⟨i, a⟩ := x
        obtain ⟨j, b⟩ := y
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hxy
        obtain rfl : i = j := congrArg Subtype.val h1
        exact Sigma.ext rfl h2
  let B : Basis (Σ i : ℕ, Fin (k i)) ℝ (Canon.TotalRealHomology X) :=
    DFinsupp.basis fun i => (h i).map (homologyCopy ℝ (Homeomorph.refl X) i).symm
  exact Module.Finite.of_basis B

omit [T2Space X] [Topology.RelCWComplex.Finite (univ : Set X)] in
/-- The cells of a complex correspond to themselves. -/
theorem isCellCopy_refl : Topology.CWComplex.IsCellCopy (Homeomorph.refl X)
    fun n => Equiv.refl (Topology.RelCWComplex.cell (univ : Set X) n) :=
  fun _ _ _ => rfl

open Canon.BasedChainComplex in
/-- A value of the torsion of one version is a value of the torsion of the other. -/
theorem isEulerTorsion_of_isTuraevTorsion [ConnectedSpace X] [PathConnectedSpace X] {x : X}
    {F : Type} [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) →+* F)
    (φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)
    (hφ : ∀ g, φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) =
      φ' (MonoidAlgebra.of ℤ _ (Canon.copyHomologyEquiv (Homeomorph.refl X) x g).toMul))
    {e : Canon.EulerStructure X} {ω : Canon.HomologyOrientation X} {t : F}
    (ht : Canon.IsTuraevTorsion φ' e ω t) :
    Topology.CWComplex.IsEulerTorsion φ (eulerStructureEquiv X e) (orientationEquiv X ω) t := by
  obtain ⟨P, x₀, s, K, rfl, hlift, hdisj⟩ := ht
  have hκ := isCellCopy_refl (X := X)
  obtain ⟨E, _, _, p, q, hp, hq, hvadd⟩ := P.exists_copy (Homeomorph.refl X)
  obtain ⟨c, hc, hd⟩ := Topology.CWComplex.exists_basis_twisted_copy K q hq hp.1
    (Canon.copyHomologyEquiv (Homeomorph.refl X) x) hvadd φ φ' hφ hκ
  let f := Topology.CWComplex.copyFamily K q hp.1.toMultiplicative.isCoveringMap hq hκ
  let ξ := eulerChainEquiv X s.toEulerChain
  have hfam : Topology.CWComplex.IsEulerTorsion.IsFamilyOf f
      (Topology.CWComplex.EulerStructure.mk ξ) :=
    Topology.CWComplex.isFamilyOf_copyFamily K q _ hq hκ x₀ s hlift s rfl ξ
      (fun a => (s.arc a).out) (fun a => Quotient.out_eq _) (by
        refine (chainEquiv_sum _).trans (congrArg _ (funext fun a => (chainEquiv_chain _).trans ?_))
        exact congrArg simplexChain (ContinuousMap.ext fun _ => rfl))
  obtain ⟨cR, hcR, hdR⟩ := Topology.CWComplex.exists_basis_real_copy K hκ
  have hcR' : ∀ n j, cR n j =
      (((Topology.CWComplex.copySign (fun n => Equiv.refl _) K n
        (Topology.CWComplex.copyOrder (fun n => Equiv.refl _) K n j) : ℤˣ) : ℤ) : ℝ) •
        Topology.RelCWComplex.cellClass ℝ (id : X → X) (univ : Set X) n
          (p.comp (f.lift n
            (Topology.CWComplex.copyOrder (fun n => Equiv.refl _) K n j))) := fun n j => by
    rw [Topology.CWComplex.copySign_copyOrder]
    exact hcR n j _ fun v => f.apply_lift n _ v
  have hbound : ∀ n, K.complex.rank n ≠ 0 → n ∈ Finset.Iic K.complex.length := fun n hn =>
    Finset.mem_Iic.2 (not_lt.1 fun hlt => hn (K.complex.rank_eq_zero n hlt))
  have htor : f.IsTorsion hp.1.toMultiplicative φ
      (Topology.CWComplex.copySign (fun n => Equiv.refl _) K)
      (Topology.CWComplex.copyOrder (fun n => Equiv.refl _) K)
      (Torsion.acyclicTorsion _ c) := ⟨c, hc, rfl⟩
  refine ⟨E, inferInstance, inferInstance, p, hp, f, K.complex.rank,
    Topology.CWComplex.copyOrder (fun n => Equiv.refl _) K,
    Topology.CWComplex.copySign (fun n => Equiv.refl _) K, cR, ?_⟩
  rcases hdisj with ⟨hna, rfl⟩ | ⟨ha, hb, ⟨hN, b, rfl, hbasis⟩, rfl⟩
  · obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, k, -, hS, -, -, -, -, -, -, hpos, -, -⟩, -⟩ :=
      Topology.CWComplex.IsEulerTorsion.existsUnique φ (Topology.CWComplex.EulerStructure.mk ξ)
        (orientationEquiv X ω)
    choose hR hhR using fun n =>
      Topology.RelCWComplex.exists_basis_isCellularRepresentative_id ℝ n (hS n)
    refine ⟨k, hR, hS, K.complex.length, _, hfam, htor, hcR', hhR, hpos, hbound, ?_⟩
    have h0 : Torsion.acyclicTorsion _ c = 0 :=
      dif_neg fun hC => hna ((Coordinates.acyclic_iff hd).1 hC)
    rw [h0, mul_zero]
  · let hR := fun n => (hb n).map (Coordinates.homologyEquiv hdR n)
    choose L hL using fun n =>
      Topology.RelCWComplex.exists_linearEquiv_isCellularRepresentative_id ℝ (X := X) n
    let hS := fun n => (hR n).map (L n)
    have hrep : ∀ n j, Topology.RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n
        (hR n j) (hS n j) :=
      fun n j => (hL n _ _).2 (Basis.map_apply _ _ _).symm
    have hpos : (orientationEquiv X b.orientation).IsPositive hS := by
      refine isPositive_orientationEquiv hS b fun i j a ha => ?_
      have hi : i < K.realComplex.length + 1 := by
        by_contra hi
        have h1 := K.realComplex.rank_eq i
        have h2 := K.realComplex.rank_eq_zero i (by omega)
        exact absurd j.2 (by omega)
      obtain ⟨z, c₀, hz, hrepz, hbij⟩ := hbasis ⟨i, hi⟩ j
      have ha' : a = finCongr hN (finSigmaFinEquiv ⟨⟨i, hi⟩, j⟩) := Fin.ext <| by
        rw [ha, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
        exact congrArg (· + (j : ℕ)) (Fin.sum_univ_eq_sum_range K.realComplex.betti i).symm
      rw [ha']
      refine hbij.trans (congrArg (DirectSum.of _ (i : ℕ)) ?_)
      refine (LinearEquiv.eq_symm_apply _).2 ?_
      refine ((hL i _ _).1 ?_).symm
      refine Eq.mpr (congrArg (Topology.RelCWComplex.IsCellularRepresentative ℝ (id : X → X)
        (i : ℕ) · _) ((Basis.map_apply _ _ _).trans (congrArg _ hz.symm))) ?_
      exact Topology.CWComplex.isCellularRepresentative_of_represents K hκ hcR hdR z c₀ hrepz
    refine ⟨K.realComplex.betti, hR, hS, K.complex.length, _, hfam, htor, hcR', hrep, hpos,
      hbound, ?_⟩
    have hsr : Torsion.signRefinedTorsion K.complex.length _ cR hR =
        K.realComplex.signRefinedTorsion hb := by
      rw [Torsion.signRefinedTorsion, if_pos K.complex.rank_eq_zero]
      refine congrArg (_ * ·) ((Coordinates.torsion_map hdR hb)) |>.trans ?_
      rfl
    rw [hsr, SignType.intCast_cast]
    exact congrArg (_ * ·) (Coordinates.acyclicTorsion_eq hd ha).symm

omit [T2Space X] [Topology.CWComplex (univ : Set X)]
  [Topology.RelCWComplex.Finite (univ : Set X)] in
/-- The two versions of the Hurewicz map agree. -/
theorem copyHomologyEquiv_symm_eq [PathConnectedSpace X] (x : X)
    (a : Canon.AbelianizedFundamentalGroup X x) :
    (Canon.copyHomologyEquiv (Homeomorph.refl X) x).symm a =
      homologyEquiv X (Canon.hurewiczHom x a) := by
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨z, hz, hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex
    (⟨fun s => γ (stdSimplexHomeomorphUnitInterval s), by fun_prop⟩ : C(stdSimplex ℝ (Fin 2), X))
    γ (fun t => by simp)
  refine (Canon.copyHomologyEquiv_symm_of _ _ _).trans (Eq.symm ?_)
  refine (homologyEquiv_cycleClass_iff _ _).2 ⟨z, hz.trans ?_, hzc.trans ?_⟩
  · refine Eq.symm ((chainEquiv_chain _).trans (congrArg simplexChain ?_))
    exact ContinuousMap.ext fun _ => rfl
  · rfl

/-- The Hurewicz isomorphism from the abelianised fundamental group to the first homology. -/
def hurewiczEquiv [PathConnectedSpace X] (x : X) : Abelianization (FundamentalGroup X x) ≃*
    Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) where
  toFun a := Multiplicative.ofAdd (homologyEquiv X (Canon.hurewiczHom x (Additive.ofMul a)))
  invFun h := (Canon.copyHomologyEquiv (Homeomorph.refl X) x h.toAdd).toMul
  left_inv a := by
    simp [← copyHomologyEquiv_symm_eq]
  right_inv h := by
    simp [← copyHomologyEquiv_symm_eq]
  map_mul' a b := by
    simp

universe v

/-- **Turaev's torsion**: a value of the torsion of an Euler structure and a homology orientation
in one version is a value, in the other, for the corresponding structure, orientation and ring
homomorphism. -/
theorem isEulerTorsion_iff [PathConnectedSpace X] (x : X) {F : Type v} [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) →+* F)
    (e : Canon.EulerStructure X) (ω : Canon.HomologyOrientation X) (t : F) :
    Topology.CWComplex.IsEulerTorsion φ (eulerStructureEquiv X e) (orientationEquiv X ω) t ↔
      Canon.IsTuraevTorsion
        (φ.comp (MonoidAlgebra.mapDomainRingHom ℤ (hurewiczEquiv x).toMonoidHom)) e ω t := by
  -- the homomorphism factors through a field of the lowest universe
  let A := MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let K := FractionRing (A ⧸ RingHom.ker φ)
  let φ₀ : A →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk (RingHom.ker φ))
  let ι : K →+* F := IsFractionRing.lift (RingHom.kerLift_injective φ)
  have hι : ι.comp φ₀ = φ := RingHom.ext fun a =>
    IsFractionRing.lift_algebraMap (RingHom.kerLift_injective φ) _
  obtain ⟨t₀, ht₀⟩ := Canon.exists_isTuraevTorsion
    (φ₀.comp (MonoidAlgebra.mapDomainRingHom ℤ (hurewiczEquiv x).toMonoidHom)) e ω
  have h₁ := (isEulerTorsion_of_isTuraevTorsion φ₀ _ (fun g => congrArg φ₀ (by
    refine Eq.symm ((MonoidAlgebra.mapDomain_single ..).trans ?_)
    exact congrArg (MonoidAlgebra.single · 1)
      ((hurewiczEquiv x).apply_symm_apply (Multiplicative.ofAdd g)))) ht₀).map ι
  have h₂ := ht₀.comp ι
  rw [← RingHom.comp_assoc] at h₂
  rw [hι] at h₁ h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rwa [(Topology.CWComplex.IsEulerTorsion.existsUnique φ _ _).unique h h₁]
  · rwa [h.unique h₂]

/-- The rings of fractions of the group rings of the abelianised fundamental group and of the
first homology. -/
def fractionEquiv [PathConnectedSpace X] (x : X) :
    FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))) ≃+*
    FractionRing (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :=
  IsFractionRing.ringEquivOfRingEquiv (MonoidAlgebra.mapDomainRingEquiv ℤ (hurewiczEquiv x).symm)

/-- **The maximal abelian torsion**: an element of the ring of fractions is the torsion in one
version when the corresponding element is the torsion in the other. -/
theorem isMaximalAbelianTorsion_iff [PathConnectedSpace X] (x : X) (e : Canon.EulerStructure X)
    (ω : Canon.HomologyOrientation X)
    (q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))))) :
    Topology.CWComplex.IsMaximalAbelianTorsion (eulerStructureEquiv X e) (orientationEquiv X ω) q ↔
      Canon.IsMaximalAbelianTorsion e ω (fractionEquiv x q) := by
  have back : ∀ q, Canon.IsMaximalAbelianTorsion e ω (fractionEquiv x q) →
      Topology.CWComplex.IsMaximalAbelianTorsion (eulerStructureEquiv X e)
        (orientationEquiv X ω) q := fun q h 𝔪 => by
    let _ := Ideal.Quotient.field 𝔪.asIdeal
    refine (isEulerTorsion_iff x _ e ω _).2 ?_
    have h' := h _ ((Ideal.Quotient.mk 𝔪.asIdeal).comp (fractionEquiv x).symm.toRingHom)
    have hφ : ((Ideal.Quotient.mk 𝔪.asIdeal).comp (fractionEquiv x).symm.toRingHom).comp
        (algebraMap (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) _) =
        ((Ideal.Quotient.mk 𝔪.asIdeal).comp (algebraMap _ _)).comp
          (MonoidAlgebra.mapDomainRingHom ℤ (hurewiczEquiv x).toMonoidHom) :=
      RingHom.ext fun a => congrArg (Ideal.Quotient.mk 𝔪.asIdeal)
        ((RingEquiv.symm_apply_eq _).2 (Eq.symm
          ((IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans (congrArg _
            ((MonoidAlgebra.mapDomainRingEquiv ℤ (hurewiczEquiv x)).symm_apply_apply a)))))
    rw [hφ] at h'
    exact (congrArg (Canon.IsTuraevTorsion _ e ω) (congrArg (Ideal.Quotient.mk 𝔪.asIdeal)
      ((fractionEquiv x).symm_apply_apply q))).mp h'
  refine ⟨fun h => ?_, back q⟩
  obtain ⟨τ, hτ⟩ := Canon.exists_isMaximalAbelianTorsion x e ω
  obtain ⟨q', rfl⟩ := (fractionEquiv x).surjective τ
  rwa [(Topology.CWComplex.IsMaximalAbelianTorsion.existsUnique_of_connectedSpace _ _).unique h
    (back q' hτ)]

end Published3.Links.EulerTorsion
