import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.QuotientAction
import Canon.Lemmas.RootDatum.HighestWeight.Restriction

/-!
# The invariants of the small quantum groups in a quotient

At a root of unity of odd order `ℓ > 1`, the invariants of the small quantum groups of all vertices
in the quotient of an algebra by a stable left ideal are a locally finite representation of the
product of the groups `GL_(d v)`: the simple roots act by the divided powers `E_p^(ℓ)`, `F_p^(ℓ)`,
and the weights are those of the quotient divided by `ℓ`.

## Main definitions and results

* `FurtherProofs.QuiverAzumaya.invariantSpace`: the invariants.
* `FurtherProofs.QuiverAzumaya.invariantRep`: the representation.
* `FurtherProofs.QuiverAzumaya.exists_finite_isStable`: it is locally finite.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum
open FurtherNotions.QuantumGroup.ReductiveDatum
open FurtherNotions.QuantumQuiver (act_mul_of_comul weightPiece_induction)
open RootPairing.Base (WeightRep)
open scoped TensorProduct

namespace FurtherProofs.QuiverAzumaya

/-- An operator that shifts the pieces of a grading and kills a vector kills its components. -/
theorem apply_eq_zero_of_shift {V Λ : Type*} [AddCommGroup V] [Module ℂ V] {W : Λ → Submodule ℂ V}
    (hW : iSupIndep W) {g : Λ →₀ V} (hg : ∀ x, g x ∈ W x) {D : Module.End ℂ V} {f : Λ → Λ}
    (hf : Function.Injective f) (hD : ∀ x, ∀ m ∈ W x, D m ∈ W (f x))
    (h0 : D (g.sum fun _ y => y) = 0) (x : Λ) : D (g x) = 0 := by
  by_cases hx : x ∈ g.support
  · refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (hW.comp hf) g.support
      (fun x => D (g x)) (fun x _ => hD x _ (hg x)) ?_ x hx
    rwa [Finsupp.sum, map_sum] at h0
  · rw [Finsupp.notMem_support_iff.1 hx, map_zero]

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type}
  [Ring A] [Algebra ℂ A] {ι : Type} {r c : ι → Q.I₀} {ρ : QuantumGlModuleAlgebra q d A}
  {M : ∀ n, Matrix (Fin (d (r n))) (Fin (d (c n))) A} {J : Submodule A A} (hJ : IsWeighted ρ M J)

/-- The invariants of the small quantum groups of all vertices in the quotient. -/
def invariantSpace : Submodule ℂ (A ⧸ J) where
  carrier := {m | ∀ v, (∀ p, quotientAct hJ v (RestrictedUq.E _ ℂ q p 1) m = 0) ∧
    (∀ p, quotientAct hJ v (RestrictedUq.F _ ℂ q p 1) m = 0) ∧
      ∀ μ, quotientAct hJ v (RestrictedUq.K _ ℂ q μ) m = m}
  zero_mem' v := by simp
  add_mem' hm hn v := ⟨fun p => by rw [map_add, (hm v).1, (hn v).1, add_zero],
    fun p => by rw [map_add, (hm v).2.1, (hn v).2.1, add_zero],
    fun μ => by rw [map_add, (hm v).2.2, (hn v).2.2]⟩
  smul_mem' z m hm v := ⟨fun p => by rw [map_smul, (hm v).1, smul_zero],
    fun p => by rw [map_smul, (hm v).2.1, smul_zero],
    fun μ => by rw [map_smul, (hm v).2.2]⟩

/-- The class of an element is invariant if modulo the ideal the `E_p` and `F_p` kill the element
and the `K_μ` fix it. -/
theorem quotientMk_mem_invariantSpace {a : A} : quotientMk J a ∈ invariantSpace hJ ↔
    ∀ v, (∀ μ, (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ) a - a ∈ J) ∧
      ∀ p, (ρ.atVertex v).act (RestrictedUq.E _ ℂ q p 1) a ∈ J ∧
        (ρ.atVertex v).act (RestrictedUq.F _ ℂ q p 1) a ∈ J := by
  refine forall_congr' fun v => ?_
  simp only [quotientAct_mk, quotientMk_eq_zero, quotientMk_eq, forall_and]
  tauto

/-- They are invariant at every vertex. -/
theorem mem_invariantSpace {m : A ⧸ J} :
    m ∈ invariantSpace hJ ↔ ∀ v, (m : (quotientRep hJ v).V) ∈ (quotientRep hJ v).smallInvariants :=
  forall_congr' fun v => ((quotientRep hJ v).mem_smallInvariants).symm

/-- An operator at `v` that keeps the invariants at `v` keeps those of all vertices. -/
theorem quotientAct_mem_invariantSpace {v : Q.I₀} {h : VertexUq d q v} {m : A ⧸ J}
    (hm : m ∈ invariantSpace hJ)
    (hv : (quotientAct hJ v h m : (quotientRep hJ v).V) ∈ (quotientRep hJ v).smallInvariants) :
    quotientAct hJ v h m ∈ invariantSpace hJ := by
  intro w
  by_cases hw : w = v
  · subst hw
    exact (quotientRep hJ w).mem_smallInvariants.1 hv
  · have hc : ∀ g, quotientAct hJ w g (quotientAct hJ v h m) =
        quotientAct hJ v h (quotientAct hJ w g m) := fun g =>
      LinearMap.congr_fun (commute_quotientAct hJ hw g h).eq m
    exact ⟨fun p => by rw [hc, (hm w).1, map_zero], fun p => by rw [hc, (hm w).2.1, map_zero],
      fun μ => by rw [hc, (hm w).2.2]⟩

variable (hq1 : 1 < orderOf q) (hq : Odd (orderOf q))

omit [DecidableEq Q.I₀] in
variable (d) in
include hq1 hq in
theorem isFrobeniusOrder_vertex (v : Q.I₀) : (gl (d v)).IsFrobeniusOrder q :=
  ⟨hq1, hq, fun p => by rw [cartan_d_gl]; exact Nat.coprime_one_right _⟩

/-- The operator of a simple root on the invariants, a divided power of `E`. -/
def invariantE (p : Σ v, Fin (d v - 1)) : Module.End ℂ (invariantSpace hJ) :=
  (quotientAct hJ p.1 (RestrictedUq.E _ ℂ q p.2 (orderOf q))).restrict fun _ hm =>
    quotientAct_mem_invariantSpace hJ hm (LusztigRep.E_order_mem_smallInvariants
      (isFrobeniusOrder_vertex d hq1 hq p.1) ((mem_invariantSpace hJ).1 hm p.1) p.2)

/-- The operator of a negative simple root on the invariants, a divided power of `F`. -/
def invariantF (p : Σ v, Fin (d v - 1)) : Module.End ℂ (invariantSpace hJ) :=
  (quotientAct hJ p.1 (RestrictedUq.F _ ℂ q p.2 (orderOf q))).restrict fun _ hm =>
    quotientAct_mem_invariantSpace hJ hm (LusztigRep.F_order_mem_smallInvariants
      (isFrobeniusOrder_vertex d hq1 hq p.1) ((mem_invariantSpace hJ).1 hm p.1) p.2)

/-- The part of the invariants of weight `μ`: the quotient has weight `ℓ μ` there. -/
def invariantWeight (μ : (Σ v, Fin (d v)) → ℤ) : Submodule ℂ (invariantSpace hJ) :=
  (quotientWeight M J (orderOf q • μ)).comap (invariantSpace hJ).subtype

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The commutators of the operators on a weight vector. -/
theorem invariantE_invariantF (p s : Σ v, Fin (d v - 1)) (μ : (Σ v, Fin (d v)) → ℤ)
    {m : invariantSpace hJ} (hm : m ∈ invariantWeight hJ μ) :
    invariantE hJ hq1 hq p (invariantF hJ hq1 hq s m) -
        invariantF hJ hq1 hq s (invariantE hJ hq1 hq p m) =
      if p = s then ((vertexCoroot d p μ : ℤ) : ℂ) • m else 0 := by
  obtain ⟨v, i⟩ := p
  obtain ⟨w, j⟩ := s
  refine Subtype.ext ?_
  by_cases hvw : v = w
  · subst hvw
    set V := quotientRep hJ v
    have hF := isFrobeniusOrder_vertex d hq1 hq v
    have hmV : (m.1 : V.V) ∈ V.smallInvariants := (mem_invariantSpace hJ).1 m.2 v
    by_cases hij : i = j
    · subst hij
      have h := congrArg Subtype.val (LinearMap.congr_fun (V.lie_invE_invF hF i) ⟨m.1, hmV⟩)
      have hm' : (m : A ⧸ J) ∈ quotientWeight M J (orderOf q • μ) := hm
      have hx : (m.1 : V.V) ∈ V.weight (vertexPart d v (orderOf q • μ)) := quotientWeight_le v _ hm'
      rw [V.invH_apply_of_mem _ ⟨m.1, hmV⟩ hx, map_nsmul, map_nsmul, nsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by omega))] at h
      rw [if_pos rfl]
      exact h
    · have h := congrArg Subtype.val
        (LinearMap.congr_fun (V.lie_invE_invF_of_ne hF hij) ⟨m.1, hmV⟩)
      have hne : (⟨v, i⟩ : Σ v, Fin (d v - 1)) ≠ ⟨v, j⟩ :=
        fun e => hij (eq_of_heq (Sigma.mk.inj e).2)
      rw [if_neg hne]
      exact h
  · have hne : (⟨v, i⟩ : Σ v, Fin (d v - 1)) ≠ ⟨w, j⟩ := fun e => hvw (congrArg Sigma.fst e)
    rw [if_neg hne]
    exact sub_eq_zero.2 (LinearMap.congr_fun (commute_quotientAct hJ hvw _ _).eq m.1)

/-- The weight of an invariant that is not zero is a multiple of `ℓ`. -/
theorem exists_eq_nsmul {x : (Σ v, Fin (d v)) → ℤ} {m : A ⧸ J} (hm : m ∈ invariantSpace hJ)
    (hx : m ∈ quotientWeight M J x) (h0 : m ≠ 0) : ∃ μ, x = orderOf q • μ := by
  choose y hy using fun v => LusztigRep.exists_eq_nsmul_of_mem_smallInvariants
    ((mem_invariantSpace hJ).1 hm v) (quotientWeight_le v x hx) h0
  exact ⟨fun s => y s.1 s.2, funext fun s => congrFun (hy s.1) s.2⟩

/-- The components of an invariant are invariants. -/
theorem mem_invariantSpace_of_sum [Fintype Q.I₀] {g : ((Σ v, Fin (d v)) → ℤ) →₀ A ⧸ J}
    (hg : ∀ x, g x ∈ quotientWeight M J x) (h : (g.sum fun _ y => y) ∈ invariantSpace hJ)
    (x : (Σ v, Fin (d v)) → ℤ) : g x ∈ invariantSpace hJ := by
  have hi := iSupIndep_quotientWeight hJ
  refine fun v => ⟨fun p => ?_, fun p => ?_, fun μ => ?_⟩
  · exact apply_eq_zero_of_shift hi hg (add_left_injective _)
      (fun _ _ hm => quotientAct_E_mem_quotientWeight hJ v p 1 hm) ((h v).1 p) x
  · exact apply_eq_zero_of_shift hi hg (add_left_injective _)
      (fun _ _ hm => quotientAct_F_mem_quotientWeight hJ v p 1 hm) ((h v).2.1 p) x
  · refine sub_eq_zero.1 (apply_eq_zero_of_shift hi hg
      (D := quotientAct hJ v (RestrictedUq.K _ ℂ q μ) - 1) Function.injective_id
      (fun y m hm => sub_mem ?_ hm) (sub_eq_zero.2 ((h v).2.2 μ)) x)
    have hK : quotientAct hJ v (RestrictedUq.K _ ℂ q μ) m = _ :=
      (quotientRep hJ v).K_apply μ _ m (quotientWeight_le v y hm)
    exact hK ▸ Submodule.smul_mem _ _ hm

/-- The invariants in a graded subspace are graded. -/
theorem comap_subtype_le [Fintype Q.I₀] {N : Submodule ℂ (A ⧸ J)}
    (hN : N ≤ ⨆ x, N ⊓ quotientWeight M J x) : N.comap (invariantSpace hJ).subtype ≤
      ⨆ μ, N.comap (invariantSpace hJ).subtype ⊓ invariantWeight hJ μ := by
  intro m hm
  obtain ⟨g, hg, hgm⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hN hm)
  have hE := mem_invariantSpace_of_sum hJ (fun x => (hg x).2) (hgm ▸ m.2)
  have e : m = ∑ x ∈ g.support, ⟨g x, hE x⟩ := Subtype.ext (hgm.symm.trans (by simp [Finsupp.sum]))
  rw [e]
  refine sum_mem fun x hx => ?_
  obtain ⟨μ, rfl⟩ := exists_eq_nsmul hJ (hE x) (hg x).2 (Finsupp.mem_support_iff.1 hx)
  exact Submodule.mem_iSup_of_mem μ (hg _)

include hq1 in
theorem iSupIndep_invariantWeight [Fintype Q.I₀] : iSupIndep (invariantWeight hJ) := by
  have hinj : Function.Injective fun μ : (Σ v, Fin (d v)) → ℤ => orderOf q • μ :=
    smul_right_injective _ (by omega)
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s m hm h0 μ hμ => Subtype.ext ?_
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 ((iSupIndep_quotientWeight hJ).comp hinj)
    s (fun μ => (m μ : A ⧸ J)) hm (by simpa using congrArg Subtype.val h0) μ hμ

theorem iSup_invariantWeight [Fintype Q.I₀] : ⨆ μ, invariantWeight hJ μ = ⊤ := by
  have h := comap_subtype_le hJ (N := ⊤) (by simp only [top_inf_eq, iSup_quotientWeight hJ]; rfl)
  simpa using h

omit [DecidableEq Q.I₀] in
/-- A weight is determined by its values on the simple coroots and its sums at the vertices. -/
theorem eq_of_vertexCoroot_eq {x y : (Σ v, Fin (d v)) → ℤ}
    (h : ∀ p, vertexCoroot d p x = vertexCoroot d p y)
    (hs : ∀ v, ∑ i, x ⟨v, i⟩ = ∑ i, y ⟨v, i⟩) : x = y := by
  have h0 : ∀ v (n : ℕ) (hn : n < d v), x ⟨v, ⟨n, hn⟩⟩ - y ⟨v, ⟨n, hn⟩⟩ =
      x ⟨v, ⟨0, by omega⟩⟩ - y ⟨v, ⟨0, by omega⟩⟩ := by
    intro v n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := h ⟨v, ⟨n, by omega⟩⟩
      rw [vertexCoroot_apply, vertexCoroot_apply] at e
      rw [← ih (by omega)]
      change x ⟨v, ⟨n, _⟩⟩ - x ⟨v, ⟨n + 1, _⟩⟩ = y ⟨v, ⟨n, _⟩⟩ - y ⟨v, ⟨n + 1, _⟩⟩ at e
      linarith
  funext ⟨v, i⟩
  have e : ∑ j, (x ⟨v, j⟩ - y ⟨v, j⟩) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [Finset.sum_congr rfl fun (j : Fin (d v)) _ => (h0 v j j.2).trans (h0 v i i.2).symm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_zero] at e
  exact sub_eq_zero.1 (e.resolve_left i.pos.ne')

/-- An invariant has the weight by which the simple coroots and the degrees at the vertices act on
it. -/
theorem mem_invariantWeight_of_eigen [Fintype Q.I₀] {D : Q.I₀ → Module.End ℂ (A ⧸ J)}
    (hD : ∀ v x, ∀ m ∈ quotientWeight M J x, D v m = ((∑ i, x ⟨v, i⟩ : ℤ) : ℂ) • m)
    {m : invariantSpace hJ} {μ : (Σ v, Fin (d v)) → ℤ}
    (he : ∀ p, invariantE hJ hq1 hq p (invariantF hJ hq1 hq p m) -
      invariantF hJ hq1 hq p (invariantE hJ hq1 hq p m) = ((vertexCoroot d p μ : ℤ) : ℂ) • m)
    (hv : ∀ v, D v m = ((∑ i, (orderOf q • μ) ⟨v, i⟩ : ℤ) : ℂ) • (m : A ⧸ J)) :
    m ∈ invariantWeight hJ μ := by
  have hm : m ∈ ⨆ μ, invariantWeight hJ μ := iSup_invariantWeight hJ ▸ Submodule.mem_top
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hm
  refine sum_mem fun y hy => ?_
  have h0 : g y ≠ 0 := Finsupp.mem_support_iff.1 hy
  suffices h : y = μ from h ▸ hg y
  refine eq_of_vertexCoroot_eq (fun p => ?_) fun v => ?_
  · have hE : ∀ x, ∀ n ∈ invariantWeight hJ x, (invariantE hJ hq1 hq p * invariantF hJ hq1 hq p -
          invariantF hJ hq1 hq p * invariantE hJ hq1 hq p) n = ((vertexCoroot d p x : ℤ) : ℂ) • n :=
      fun x n hn => (invariantE_invariantF hJ hq1 hq p p x hn).trans (if_pos rfl)
    have h := apply_eq_zero_of_shift (iSupIndep_invariantWeight hJ hq1) hg
      (D := invariantE hJ hq1 hq p * invariantF hJ hq1 hq p -
        invariantF hJ hq1 hq p * invariantE hJ hq1 hq p - ((vertexCoroot d p μ : ℤ) : ℂ) • 1)
      Function.injective_id (fun x n hn => ?_) (sub_eq_zero.2 (he p)) y
    · rw [LinearMap.sub_apply, hE y _ (hg y), LinearMap.smul_apply, Module.End.one_apply] at h
      exact Int.cast_injective (smul_left_injective ℂ h0 (sub_eq_zero.1 h))
    · rw [LinearMap.sub_apply, hE x n hn]
      exact sub_mem (Submodule.smul_mem _ _ hn) (Submodule.smul_mem _ _ hn)
  · have hinj : Function.Injective fun μ : (Σ v, Fin (d v)) → ℤ => orderOf q • μ :=
      smul_right_injective _ (by omega)
    have h := apply_eq_zero_of_shift ((iSupIndep_quotientWeight hJ).comp hinj)
      (g := g.mapRange Subtype.val rfl) hg
      (D := D v - ((∑ i, (orderOf q • μ) ⟨v, i⟩ : ℤ) : ℂ) • 1) Function.injective_id
      (fun x n hn => ?_) ?_ y
    · have hy' : (g y : A ⧸ J) ≠ 0 := fun e => h0 (Subtype.ext e)
      have e := Int.cast_injective (smul_left_injective ℂ hy'
        ((hD v _ _ (hg y)).symm.trans (sub_eq_zero.1 h)))
      simp only [Pi.smul_apply, ← Finset.smul_sum] at e
      exact smul_right_injective ℤ (by omega : orderOf q ≠ 0) e
    · rw [LinearMap.sub_apply, hD v _ n hn]
      exact sub_mem (Submodule.smul_mem _ _ hn) (Submodule.smul_mem _ _ hn)
    · have e : (g.sum fun _ n => (n : A ⧸ J)) = (g.sum fun _ n => n : invariantSpace hJ) := by
        simp [Finsupp.sum]
      rw [Finsupp.sum_mapRange_index fun _ => rfl, e]
      exact sub_eq_zero.2 (hv v)

/-- The invariants as a representation of the product of the groups `GL_(d v)`. -/
def invariantRep [Fintype Q.I₀] : WeightRep ℂ (base (vertexDatum d)) (invariantSpace hJ) :=
  weightRep (vertexDatum d) (invariantWeight hJ) (invariantE hJ hq1 hq) (invariantF hJ hq1 hq)
    (iSupIndep_invariantWeight hJ hq1) (iSup_invariantWeight hJ)
    (fun p μ m hm => by
      have hm' : (m : A ⧸ J) ∈ quotientWeight M J (orderOf q • μ) := hm
      have h := quotientAct_E_mem_quotientWeight hJ p.1 p.2 (orderOf q) hm'
      rwa [← smul_add] at h)
    (fun p μ m hm => by
      have hm' : (m : A ⧸ J) ∈ quotientWeight M J (orderOf q • μ) := hm
      have h := quotientAct_F_mem_quotientWeight hJ p.1 p.2 (orderOf q) hm'
      rwa [← smul_add, ← sub_eq_add_neg] at h)
    (invariantE_invariantF hJ hq1 hq)

theorem invariantRep_e [Fintype Q.I₀] (p : Σ v, Fin (d v - 1)) :
    (invariantRep hJ hq1 hq).e (simpleEquiv (vertexDatum d) p) = invariantE hJ hq1 hq p :=
  congrArg (invariantE hJ hq1 hq) (Equiv.symm_apply_apply _ p)

theorem invariantRep_f [Fintype Q.I₀] (p : Σ v, Fin (d v - 1)) :
    (invariantRep hJ hq1 hq).f (simpleEquiv (vertexDatum d) p) = invariantF hJ hq1 hq p :=
  congrArg (invariantF hJ hq1 hq) (Equiv.symm_apply_apply _ p)

/-- The representation is locally finite. -/
theorem exists_finite_isStable [Fintype Q.I₀] (m : invariantSpace hJ) :
    ∃ W : Submodule ℂ (invariantSpace hJ), m ∈ W ∧ Module.Finite ℂ W ∧
      (invariantRep hJ hq1 hq).IsStable W := by
  obtain ⟨a, ha⟩ := quotientMk_surjective J m
  obtain ⟨W, haW, hf, hW, hg⟩ := exists_finite_graded hJ a
  have hN : ∀ v (h : VertexUq d q v), ∀ n ∈ W.map (quotientMk J),
      quotientAct hJ v h n ∈ W.map (quotientMk J) := by
    rintro v h _ ⟨b, hb, rfl⟩
    exact ⟨_, hW v h b hb, rfl⟩
  refine ⟨(W.map (quotientMk J)).comap (invariantSpace hJ).subtype, ⟨a, haW, ha⟩, ?_,
    comap_subtype_le hJ ((Submodule.map_mono hg).trans ?_), fun i n hn => hN _ _ _ hn,
    fun i n hn => hN _ _ _ hn⟩
  · exact Module.Finite.of_injective
      (((invariantSpace hJ).subtype ∘ₗ Submodule.subtype _).codRestrict (W.map (quotientMk J))
        fun n => n.2) fun x y h => Subtype.ext (Subtype.ext (Subtype.ext_iff.1 h :))
  · rw [Submodule.map_iSup]
    exact iSup_mono fun x => Submodule.map_inf_le _

/-- The sum of the coordinates of the weight of a vector that is not zero is zero. -/
theorem sum_eq_zero_of_invariantWeight_ne_bot [Fintype Q.I₀] (h1 : 1 < orderOf q)
    {μ : (Σ v, Fin (d v)) → ℤ} (hμ : invariantWeight hJ μ ≠ ⊥) : ∑ s, μ s = 0 := by
  obtain ⟨m, ⟨a, ha, ham⟩, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  by_contra hne
  refine h0 (Subtype.ext (ham.symm.trans ?_))
  rw [weightPiece_induction (p := fun (x : (Σ v, Fin (d v)) → ℤ) (a : A) => ∑ s, x s ≠ 0 → a = 0)
    (fun _ _ => rfl) (fun _ _ _ ha hb h => by rw [ha h, hb h, add_zero])
    (fun _ _ _ ha h => by rw [ha h, smul_zero]) (fun h => absurd (by simp) h)
    (fun e x a _ ha h => by
      rw [ha (by simpa [letterWeight, Finset.sum_add_distrib] using h), mul_zero]) ha ?_, map_zero]
  · rfl
  · simp only [Pi.smul_apply, ← Finset.smul_sum]
    exact smul_ne_zero (by omega) hne

omit [DecidableEq Q.I₀] in
include hq1 hq in
/-- The binomial coefficients `[n + ℓ choose n]` do not vanish. -/
theorem qBinomial_add_order_ne_zero (v : Q.I₀) (p : Fin (d v - 1)) (n : ℕ) :
    QuantumGroup.qBinomial (q ^ (gl (d v)).cartan.d p) (n + orderOf q) n ≠ 0 := by
  rw [← qBinomial_symm _ (Nat.le_add_right n _), Nat.add_sub_cancel_left, Nat.add_comm,
    ← Nat.div_add_mod (orderOf q + n) (orderOf q), qBinomial_mul_order_add
      ((isFrobeniusOrder_vertex d hq1 hq v).isPrimitiveRoot_pow_d p) hq1 hq _
      (Nat.mod_lt _ (by omega)), Nat.cast_ne_zero]
  exact (Nat.div_pos (by omega) (by omega)).ne'

include hq1 hq in
/-- If `E_p^(ℓ)` kills an invariant then all divided powers of positive order do. -/
theorem quotientAct_E_eq_zero {v : Q.I₀} {p : Fin (d v - 1)} {m : A ⧸ J}
    (hm : m ∈ invariantSpace hJ) (h : quotientAct hJ v (RestrictedUq.E _ ℂ q p (orderOf q)) m = 0)
    {n : ℕ} (h0 : n ≠ 0) : quotientAct hJ v (RestrictedUq.E _ ℂ q p n) m = 0 := by
  rcases lt_or_ge n (orderOf q) with hn | hn
  · exact LusztigRep.E_apply_eq_zero (isFrobeniusOrder_vertex d hq1 hq v)
      ((mem_invariantSpace hJ).1 hm v) p h0 hn
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := congrArg (fun a => quotientAct hJ v a m)
      (RestrictedUq.E_mul_E (gl (d v)).latticeDatum ℂ q p n (orderOf q))
    simp only [map_mul, Module.End.mul_apply, h, map_zero, map_smul, LinearMap.smul_apply] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (qBinomial_add_order_ne_zero hq1 hq v p n)

include hq1 hq in
/-- If `F_p^(ℓ)` kills an invariant then all divided powers of positive order do. -/
theorem quotientAct_F_eq_zero {v : Q.I₀} {p : Fin (d v - 1)} {m : A ⧸ J}
    (hm : m ∈ invariantSpace hJ) (h : quotientAct hJ v (RestrictedUq.F _ ℂ q p (orderOf q)) m = 0)
    {n : ℕ} (h0 : n ≠ 0) : quotientAct hJ v (RestrictedUq.F _ ℂ q p n) m = 0 := by
  rcases lt_or_ge n (orderOf q) with hn | hn
  · exact LusztigRep.F_apply_eq_zero (isFrobeniusOrder_vertex d hq1 hq v)
      ((mem_invariantSpace hJ).1 hm v) p h0 hn
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := congrArg (fun a => quotientAct hJ v a m)
      (RestrictedUq.F_mul_F (gl (d v)).latticeDatum ℂ q p n (orderOf q))
    simp only [map_mul, Module.End.mul_apply, h, map_zero, map_smul, LinearMap.smul_apply] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (qBinomial_add_order_ne_zero hq1 hq v p n)

/-- The simple roots kill an invariant if all divided powers of positive order kill it. -/
theorem forall_invariantE_eq_zero_iff {a : A} (ha : quotientMk J a ∈ invariantSpace hJ) :
    (∀ p, invariantE hJ hq1 hq p ⟨_, ha⟩ = 0 ∧ invariantF hJ hq1 hq p ⟨_, ha⟩ = 0) ↔
      ∀ v p n, n ≠ 0 → (ρ.atVertex v).act (RestrictedUq.E _ ℂ q p n) a ∈ J ∧
        (ρ.atVertex v).act (RestrictedUq.F _ ℂ q p n) a ∈ J := by
  refine ⟨fun h v p n h0 => ⟨?_, ?_⟩, fun h p => ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · exact (quotientMk_eq_zero J).1 (quotientAct_E_eq_zero hJ hq1 hq ha
      (congrArg Subtype.val (h ⟨v, p⟩).1) h0)
  · exact (quotientMk_eq_zero J).1 (quotientAct_F_eq_zero hJ hq1 hq ha
      (congrArg Subtype.val (h ⟨v, p⟩).2) h0)
  · exact (quotientMk_eq_zero J).2 (h p.1 p.2 _ (by omega)).1
  · exact (quotientMk_eq_zero J).2 (h p.1 p.2 _ (by omega)).2

section Product

/-- The quantum group at a vertex acts on a multiple of a vector through the coproduct. -/
theorem quotientAct_smul {v : Q.I₀} {κ : Type*} {s : Finset κ} {l r : κ → VertexUq d q v}
    {h : VertexUq d q v} (hΔ : Coalgebra.comul (R := ℂ) h = ∑ i ∈ s, l i ⊗ₜ r i) (b : A)
    (m : A ⧸ J) : quotientAct hJ v h (b • m) =
      ∑ i ∈ s, (ρ.atVertex v).act (l i) b • quotientAct hJ v (r i) m := by
  obtain ⟨a, rfl⟩ := quotientMk_surjective J m
  refine (congrArg (quotientMk J) (act_mul_of_comul (ρ.atVertex v) hΔ b a)).trans ?_
  rw [map_sum]
  rfl

variable {hJ} {v : Q.I₀} {p : Fin (d v - 1)} {b : A} {m : A ⧸ J}

theorem quotientAct_K_smul {μ : (Fin (d v) → ℤ) →+ ℤ}
    (hb : (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ) b = b) :
    quotientAct hJ v (RestrictedUq.K _ ℂ q μ) (b • m) =
      b • quotientAct hJ v (RestrictedUq.K _ ℂ q μ) m := by
  rw [quotientAct_smul hJ ((RestrictedUq.comul_K _ ℂ q μ).trans (Finset.sum_singleton
    (fun _ => RestrictedUq.K _ ℂ q μ ⊗ₜ RestrictedUq.K _ ℂ q μ) ()).symm), Finset.sum_singleton, hb]

theorem quotientAct_K_pow (hm : m ∈ invariantSpace hJ) (μ : (Fin (d v) → ℤ) →+ ℤ) (n : ℕ) :
    quotientAct hJ v (RestrictedUq.K _ ℂ q μ ^ n) m = m := by
  rw [map_pow, Module.End.pow_apply]
  exact Function.iterate_fixed ((hm v).2.2 μ) n

/-- The divided powers `E_p^(n)`, `n ≤ ℓ`, act on products of invariants as derivations. -/
theorem quotientAct_E_smul (hm : m ∈ invariantSpace hJ)
    (hb : ∀ s, s ≠ 0 → s < orderOf q → (ρ.atVertex v).act (RestrictedUq.E _ ℂ q p s) b = 0) {n : ℕ}
    (h0 : n ≠ 0) (hn : n ≤ orderOf q) : quotientAct hJ v (RestrictedUq.E _ ℂ q p n) (b • m) =
      (ρ.atVertex v).act (RestrictedUq.E _ ℂ q p n) b • m +
        b • quotientAct hJ v (RestrictedUq.E _ ℂ q p n) m := by
  rw [quotientAct_smul hJ ((RestrictedUq.comul_E _ ℂ q p n).trans
    (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)),
    Finset.sum_eq_add n 0 h0]
  · simp only [Nat.sub_self, mul_zero, pow_zero, one_smul, RestrictedUq.E_zero, mul_one, zero_mul,
      Nat.sub_zero, one_mul, map_one, Module.End.one_apply, quotientAct_K_pow hm]
  · intro s hs hne
    rw [map_smul, LinearMap.smul_apply, hb s hne.2 (by have := Finset.mem_range.1 hs; omega),
      smul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

/-- The divided powers `F_p^(n)`, `n ≤ ℓ`, act on products of invariants as derivations. -/
theorem quotientAct_F_smul
    (hb : ∀ s, s ≠ 0 → s < orderOf q → (ρ.atVertex v).act (RestrictedUq.F _ ℂ q p s) b = 0)
    (hK : ∀ μ, (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ) b = b) {n : ℕ}
    (h0 : n ≠ 0) (hn : n ≤ orderOf q) : quotientAct hJ v (RestrictedUq.F _ ℂ q p n) (b • m) =
      (ρ.atVertex v).act (RestrictedUq.F _ ℂ q p n) b • m +
        b • quotientAct hJ v (RestrictedUq.F _ ℂ q p n) m := by
  have hK' : ∀ μ (n : ℕ), (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ ^ n) b = b := fun μ n => by
    rw [map_pow, Module.End.pow_apply]
    exact Function.iterate_fixed (hK μ) n
  rw [quotientAct_smul hJ ((RestrictedUq.comul_F _ ℂ q p n).trans
    (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)),
    Finset.sum_eq_add n 0 h0]
  · simp only [Nat.sub_self, mul_zero, pow_zero, one_smul, RestrictedUq.F_zero, mul_one, zero_mul,
      Nat.sub_zero, one_mul, map_one, Module.End.one_apply, hK']
  · intro s hs hne
    rw [map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, hK',
      hb s hne.2 (by have := Finset.mem_range.1 hs; omega), smul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

end Product

end FurtherProofs.QuiverAzumaya
