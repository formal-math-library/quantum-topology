/-
Homomorphic expansions from solutions of the Kashiwara–Vergne problem, and conversely.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.TransportedCobracket
import Canon.Lemmas.GoldmanTuraev.Assembly.Transport
import Canon.Lemmas.GoldmanTuraev.Centre.Duflo
import Canon.Lemmas.GoldmanTuraev.Completion.Connected
import Canon.Lemmas.GoldmanTuraev.Gap.BasedCobracket

/-!
# Homomorphic expansions and Duflo functions

Let Goldman's bracket and the framed cobracket be given on the classes of the words in the
generators by the formulas of the free group.  A special expansion fitted by a tuple with a Duflo
function then transports both operations exactly, the bracket to minus the necklace bracket and
the cobracket to the divergence cobracket; conversely such a special expansion is fitted by a
tuple with a Duflo function.

## Main results

* `GoldmanTuraev.HasFormulas`
* `GoldmanTuraev.HasFormulas.transport`
* `GoldmanTuraev.HasFormulas.exists_hasLeftDufloFunction`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion Gap

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] {n : ℕ} {P : PlanarSurface n}

/-- The classes of the words in the generators cover the free classes, and `br`, `δ` are given on
them by the formulas of the free group. -/
structure HasFormulas (γ : Fin n → P.Pi)
    (br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P)
    (δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P)
    (c : ConjClasses (FreeGroup (Fin n)) → Goldman.FreeLoopClass P.carrier) : Prop where
  /-- The loops generate the group. -/
  lift_surjective : Function.Surjective (FreeGroup.lift γ)
  /-- The class of a word is that of its loop. -/
  apply_mk : ∀ g, c (ConjClasses.mk g) = P.classOf (FreeGroup.lift γ g)
  /-- The bracket on classes. -/
  bracket : ∀ x y, br (Finsupp.single (c x) 1) (Finsupp.single (c y) 1) =
    Finsupp.mapDomain c (classBracket K x y)
  /-- The cobracket on classes. -/
  cobracket : ∀ x, δ (Finsupp.single (c x) 1) = Finsupp.linearCombination K
    (fun p : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) =>
      Finsupp.single (c p.1) (1 : K) ⊗ₜ[K] Finsupp.single (c p.2) (1 : K)) (classCobracket K x)

variable {K} {γ : Fin n → P.Pi} {br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P}
  {δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P}
  {c : ConjClasses (FreeGroup (Fin n)) → Goldman.FreeLoopClass P.carrier}

/-- The classes of the words cover the free classes. -/
theorem HasFormulas.surjective (h : HasFormulas K γ br δ c) : Function.Surjective c := fun p => by
  obtain ⟨α, rfl⟩ := P.classOf_surjective p
  obtain ⟨g, rfl⟩ := h.lift_surjective α
  exact ⟨_, h.apply_mk g⟩

/-- The cobracket kills the trivial loop. -/
theorem HasFormulas.cobracket_trivialLoop (h : HasFormulas K γ br δ c) :
    δ (trivialLoop K P) = 0 := by
  rw [trivialLoop, ← map_one (FreeGroup.lift γ), ← h.apply_mk, h.cobracket, classCobracket_mk,
    basedCobracket_one, map_zero, map_zero]

variable [CharZero K] {θ : P.Pi →* Ass K (Fin n)}
  {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} {u : Fin n → Ass K (Fin n)}

/-- A value of a combination of pairs of transported classes. -/
theorem linearCombination_transPair_apply (u : Fin n → Ass K (Fin n))
    (z : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K)
    (cd : Cycle (Fin n) × Cycle (Fin n)) :
    Finsupp.linearCombination K (transPair u) z cd =
      Finsupp.linearCombination K
        (fun p : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) =>
          transClass u p.1 cd.1 * transClass u p.2 cd.2) z :=
  Finsupp.apply_linearCombination K (LinearMap.proj cd) (transPair u) z

/-- The series of the class of a word under the map induced by a fitting expansion. -/
theorem HasFormulas.apply_class (h : HasFormulas K γ br δ c) (hθ : IsSpecialExpansion γ θ)
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) (hf : IsInducedMap θ f)
    (x : ConjClasses (FreeGroup (Fin n))) :
    f (c x) = transClass u x := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
  rw [h.apply_mk, hf, apply_lift_eq_tanExp_thetaExp hθ hfit, transClass_mk]

/-- **A fitting tuple with a Duflo function makes the expansion homomorphic.** -/
theorem HasFormulas.transport (h : HasFormulas K γ br δ c) (hθ : IsSpecialExpansion γ θ)
    (hu : ∀ i, u i ∈ lie K (Fin n)) (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i)))
    (hD : HasLeftDufloFunction u) (hf : IsInducedMap θ f) :
    (∀ a b, extendLoops f (br a b) = (-necklaceBracket) (extendLoops f a) (extendLoops f b)) ∧
      ∀ a cd, pairCoeff f cd (δ a) = divCobracket (extendLoops f a) cd := by
  have hsum := tanExp_sum_eq_bchList_of_fits hθ hfit
  refine ⟨by
    rw [neg_necklaceBracket]
    exact extendLoops_bracket_of_values h.surjective (h.apply_class hθ hfit hf) h.bracket
      fun x y => (linearCombination_classBracket (fun k => coeff_nil_of_mem_lie (hu k)) hsum x
        y).trans (congrFun₂ neg_necklaceBracket _ _),
    fun a cd => ?_⟩
  obtain ⟨g, hg⟩ := hD
  exact (pairCoeff_cobracket_iff h.surjective (h.apply_class hθ hfit hf) h.cobracket cd).2
    (fun x => (linearCombination_transPair_apply u _ cd).symm.trans (congrFun
      ((forall_linearCombination_classCobracket_iff hu hsum hg).2
        ((hasLeftDufloFunction_iff_necklaceBracket_eq_zero
          (mem_tder_of_hasLeftDufloFunction hu hsum ⟨g, hg⟩) hsum hg).1 ⟨g, hg⟩) x) cd)) a

/-- **A homomorphic special expansion is fitted by a tuple with a Duflo function.** -/
theorem HasFormulas.exists_hasLeftDufloFunction (h : HasFormulas K γ br δ c)
    (hθ : IsSpecialExpansion γ θ) (hf : IsInducedMap θ f)
    (hC : ∀ a cd, pairCoeff f cd (δ a) = divCobracket (extendLoops f a) cd) :
    ∃ u : Fin n → Ass K (Fin n), (∀ i, u i ∈ lie K (Fin n)) ∧
      (∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) ∧ HasLeftDufloFunction u := by
  obtain ⟨u, hu, hfit⟩ := exists_tanExp_neg_gen_eq_log hθ
  have hsum := tanExp_sum_eq_bchList_of_fits hθ hfit
  obtain ⟨r, hr⟩ : ∃ r, leftJacobian u = Ass.cyclicClass r := ⟨_, rfl⟩
  have hcent := (forall_linearCombination_classCobracket_iff hu hsum hr).1 fun x => funext fun cd =>
    (linearCombination_transPair_apply u _ cd).trans <|
      (pairCoeff_cobracket_iff h.surjective (h.apply_class hθ hfit hf) h.cobracket cd).1
      (fun a => hC a cd) x
  obtain ⟨b, hb⟩ := (exists_hasLeftDufloFunction_add_smul_gen_iff hu hsum hr).2 hcent
  refine ⟨fun i => u i + b i • Ass.gen i,
    fun i => add_mem (hu i) ((lie K (Fin n)).smul_mem _ (gen_mem_lie i)), fun i => ?_, hb⟩
  have e : (-fun j => u j + b j • Ass.gen j) = fun j => (-u) j + (-b) j • Ass.gen j := by
    funext j
    simp [add_comm]
  rw [← hfit i]
  simp only [tanExp, e, tupleDer_add_smul_gen]

end GoldmanTuraev

end
