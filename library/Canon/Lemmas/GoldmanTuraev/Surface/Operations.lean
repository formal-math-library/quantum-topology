/-
Goldman's bracket and Turaev's cobrackets of a planar surface in a standard system.
-/
import Canon.Lemmas.GoldmanTuraev.Completion.Connected
import Canon.Lemmas.GoldmanTuraev.Gap.CobracketFormula
import Canon.Lemmas.GoldmanTuraev.Gap.Equivariance
import Canon.Lemmas.GoldmanTuraev.Geometry.Representatives
import Canon.Lemmas.GoldmanTuraev.Surface.ClassMap

/-!
# The operations in a standard system

Suppose that, in some free coordinates in which the boundary loops are the generators and their
product, the crossing sums of curves are the gap formulas of their words.  Then the coordinates of
any standard system differ by a map that keeps the boundary classes, so the three operations
exist, are unique and are given by the gap formulas in the standard system.

## Main result

* `GoldmanTuraev.exists_operations_of_coordinates`.
-/

open scoped Manifold ContDiff TensorProduct
open FreeGroup (of)

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable (K : Type*) [Field K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

/-- The change from a standard system to coordinates of the boundary keeps the boundary classes. -/
theorem exists_isConj_change (hγ : P.IsStandardSystem γ) {σ : Fin n → Fin n}
    {e : P.Pi ≃* FreeGroup (Fin n)}
    (hhole : ∀ i, P.classOf (e.symm (of (σ i))) = P.holeClass i)
    (houter : P.classOf (e.symm (List.ofFn of).prod) = P.classOf P.outerLoop) :
    (∀ i, ∃ j, IsConj (of j) ((e.toMonoidHom.comp (FreeGroup.lift γ)) (of i))) ∧
      IsConj ((e.toMonoidHom.comp (FreeGroup.lift γ)) (List.ofFn of).prod) (List.ofFn of).prod := by
  have key : ∀ (z : FreeGroup (Fin n)) (g : P.Pi), P.classOf (e.symm z) = P.classOf g →
      IsConj z (e g) := fun z g h => by
    obtain ⟨c, rfl⟩ := exists_eq_conj_of_classOf_eq h
    exact isConj_iff.2 ⟨e c, by rw [map_mul, map_mul, map_inv, e.apply_symm_apply]⟩
  refine ⟨fun i => ⟨σ i, ?_⟩, ?_⟩
  · rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact key _ _ ((hhole i).trans (hγ.2.1 i).symm)
  · rw [MonoidHom.comp_apply, map_list_prod, List.map_ofFn]
    have hl : (List.ofFn (⇑(FreeGroup.lift γ) ∘ of)).prod = P.outerLoop := by
      rw [← hγ.2.2]
      congr 2
      funext i
      exact FreeGroup.lift_apply_of
    rw [hl]
    exact (key _ _ houter).symm

/-- **The operations exist, are unique and are the gap formulas in a standard system.** -/
theorem exists_operations_of_coordinates (hγ : P.IsStandardSystem γ) {σ : Fin n → Fin n}
    {e : P.Pi ≃* FreeGroup (Fin n)}
    (hhole : ∀ i, P.classOf (e.symm (of (σ i))) = P.holeClass i)
    (houter : P.classOf (e.symm (List.ofFn of).prod) = P.classOf P.outerLoop)
    (hpair : ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, Goldman.IsGenericPair α β →
      ∃ w v : List (Gap.Letter n),
        interiorClass ⟨α, α.contMDiff.continuous⟩ =
            classMap e.symm.toMonoidHom (Gap.wordClass w) ∧
        interiorClass ⟨β, β.contMDiff.continuous⟩ =
            classMap e.symm.toMonoidHom (Gap.wordClass v) ∧
        ((Goldman.loopBracket P.orientation α β).sum fun c k =>
          (k : K) • Finsupp.single (Quotient.map
            (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
            (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c) 1) =
          Finsupp.mapDomain (classMap e.symm.toMonoidHom) (Gap.bracket K w v))
    (hself : ∀ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α →
      ∃ w : List (Gap.Letter n),
        interiorClass ⟨α, α.contMDiff.continuous⟩ =
            classMap e.symm.toMonoidHom (Gap.wordClass w) ∧
        selfCobracket K α - classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w) ∈
            trivialPairs K P ∧
        (HasRotationNumberZero α →
          selfCobracket K α = classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w))) :
    ∃ (br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P)
      (δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P),
      IsGoldmanBracket K br ∧ (∀ br', IsGoldmanBracket K br' → br' = br) ∧
      IsFramedTuraevCobracket K δ ∧ (∀ δ', IsFramedTuraevCobracket K δ' → δ' = δ) ∧
      δ (trivialLoop K P) = 0 ∧
      IsTuraevCobracket K ((trivialPairs K P).mkQ ∘ₗ δ) ∧
      (∀ δ', IsTuraevCobracket K δ' → δ' = (trivialPairs K P).mkQ ∘ₗ δ) ∧
      (∀ x y, br (Finsupp.single (classMap (FreeGroup.lift γ) x) 1)
          (Finsupp.single (classMap (FreeGroup.lift γ) y) 1) =
        Finsupp.mapDomain (classMap (FreeGroup.lift γ)) (Gap.classBracket K x y)) ∧
      ∀ x, δ (Finsupp.single (classMap (FreeGroup.lift γ) x) 1) =
        classPairs K (classMap (FreeGroup.lift γ)) (Gap.classCobracket K x) := by
  set φ : FreeGroup (Fin n) →* FreeGroup (Fin n) := e.toMonoidHom.comp (FreeGroup.lift γ)
  set c := classMap (P := P) (FreeGroup.lift γ)
  obtain ⟨hgen, hprod⟩ := exists_isConj_change hγ hhole houter
  have hcE : classMap e.symm.toMonoidHom ∘ ConjClasses.map φ = c := by
    rw [classMap_comp_map]
    congr 1
    exact MonoidHom.ext fun a => e.symm_apply_apply _
  let c' : ConjClasses (FreeGroup (Fin n)) ≃ Goldman.FreeLoopClass P.carrier :=
    Equiv.ofBijective c (classMap_bijective hγ.1 P.classOf_surjective)
  let br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P :=
    Finsupp.linearCombination K fun X => Finsupp.linearCombination K fun Y =>
      Finsupp.mapDomain c (Gap.classBracket K (c'.symm X) (c'.symm Y))
  let δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P :=
    Finsupp.linearCombination K fun X => classPairs K c (Gap.classCobracket K (c'.symm X))
  have hc : ∀ x, c'.symm (c x) = x := c'.symm_apply_apply
  have hbr : ∀ x y, br (Finsupp.single (c x) 1) (Finsupp.single (c y) 1) =
      Finsupp.mapDomain c (Gap.classBracket K x y) := fun x y => by
    simp [br, hc]
  have hδ : ∀ x, δ (Finsupp.single (c x) 1) = classPairs K c (Gap.classCobracket K x) := fun x => by
    simp [δ, hc]
  have hlift : ∀ X : ConjClasses (FreeGroup (Fin n)), ∃ x, ConjClasses.map φ x = X := fun X => by
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective X
    obtain ⟨b, hb⟩ := hγ.1.2 (e.symm a)
    exact ⟨ConjClasses.mk b, congrArg ConjClasses.mk
      (show e (FreeGroup.lift γ b) = a by rw [hb, e.apply_symm_apply])⟩
  have hw : ∀ (w : List (Gap.Letter n)) (x), ConjClasses.map φ x = Gap.wordClass w →
      classMap e.symm.toMonoidHom (Gap.wordClass w) = c x := fun w x h => by
    rw [← h, ← hcE]
    rfl
  have hisBr : IsGoldmanBracket K br := fun α β hαβ => by
    obtain ⟨w, v, hα, hβ, hval⟩ := hpair α β hαβ
    obtain ⟨x, hx⟩ := hlift (Gap.wordClass w)
    obtain ⟨y, hy⟩ := hlift (Gap.wordClass v)
    rw [hα, hβ, hw w x hx, hw v y hy, hbr]
    refine Eq.trans ?_ hval.symm
    rw [← Gap.classBracket_wordClass, ← hx, ← hy, Gap.classBracket_map K hgen hprod,
      ← Finsupp.mapDomain_comp, hcE]
  have hvalue : ∀ (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (w : List (Gap.Letter n)),
      interiorClass ⟨α, α.contMDiff.continuous⟩ =
          classMap e.symm.toMonoidHom (Gap.wordClass w) →
      δ (Finsupp.single (interiorClass ⟨α, α.contMDiff.continuous⟩) 1) =
        classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w) := fun α w hα => by
    obtain ⟨x, hx⟩ := hlift (Gap.wordClass w)
    rw [hα, hw w x hx, hδ, ← Gap.classCobracket_wordClass, ← hx,
      Gap.classCobracket_map K hgen hprod, classPairs_mapDomain, hcE]
  have hisFr : IsFramedTuraevCobracket K δ := fun α hα hrot => by
    obtain ⟨w, hclass, -, hval⟩ := hself α hα
    rw [hvalue α w hclass, hval hrot]
  have hisT : IsTuraevCobracket K ((trivialPairs K P).mkQ ∘ₗ δ) := fun α hα => by
    obtain ⟨w, hclass, hmem, -⟩ := hself α hα
    rw [LinearMap.comp_apply, hvalue α w hclass, Submodule.mkQ_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq _).2 hmem).symm
  refine ⟨br, δ, hisBr, fun br' h' => ?_, hisFr, fun δ' h' => ?_, ?_, hisT, fun δ' h' => ?_, hbr,
    hδ⟩
  · refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring (Finsupp.lhom_ext' fun Y =>
      LinearMap.ext_ring ?_)
    obtain ⟨α, β, hαβ, rfl, rfl⟩ := exists_isGenericPair_interiorClass X Y
    exact (h' α β hαβ).trans (hisBr α β hαβ).symm
  · refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring ?_
    obtain ⟨α, hα, hrot, rfl⟩ := exists_isGenericImmersion_hasRotationNumberZero X
    exact (h' α hα hrot).trans (hisFr α hα hrot).symm
  · have h1 : c (ConjClasses.mk 1) = P.classOf 1 := congrArg P.classOf (map_one _)
    rw [trivialLoop, ← h1, hδ, Gap.classCobracket_mk, Gap.basedCobracket_one, map_zero, map_zero]
  · refine Finsupp.lhom_ext' fun X => LinearMap.ext_ring ?_
    obtain ⟨α, hα, -, rfl⟩ := exists_isGenericImmersion_hasRotationNumberZero X
    exact (h' α hα).trans (hisT α hα).symm

end GoldmanTuraev

end
