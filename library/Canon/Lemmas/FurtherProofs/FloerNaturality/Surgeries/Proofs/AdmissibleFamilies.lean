/-
Guards without a pairing are admissibility.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily

/-!
# Admissible families of circles

Families of circles are guarded for the pairing zero when they are those of an admissible
multi-diagram, whichever of them are lower and upper ones.  So one more family of a given handlebody
joins any two admissible sets of families.

## Main definitions

* `FurtherProofs.FloerNaturality.IsAdmissibleFamily`: admissible families of several handlebodies.

## Main results

* `FurtherProofs.FloerNaturality.AreGuarded.isAdmissible`: guarded families are admissible.
* `FurtherProofs.FloerNaturality.AreFamilies.areGuarded_zero`: admissible families are guarded.
* `FurtherProofs.FloerNaturality.IsAdmissibleFamily.exists_common`: one more family.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {N n : ℕ} {m : Fin E.k} {f : Flavour} {c : Fin N → CircleFamily E}
  {T T' : Set (Fin N)}

section Guards

variable (hk : E.k = 1) (h : AreFamilies E c)
include hk h

omit hk in
/-- **Multi-periodic domains** have lifts. -/
theorem AreFamilies.exists_mem_cutLifts_of_isMultiPeriodicDomain
    {F : Fin N → CutFamily E.Surface (Fin E.d)} (hF : ∀ a, (F a).union = circleSet (c a))
    {φ : E.Surface → ℤ} (hφ : h.multi.IsMultiPeriodicDomain φ) :
    ∃ q ∈ cutLifts F (E.w m), ∀ x ∉ ⋃ a, (F a).union, cutValue F x q = φ x := by
  obtain ⟨v, L, hL⟩ := exists_lift_of_isMultiPeriodicDomain hφ hF
  have hv : ∀ x ∉ ⋃ a, (F a).union, cutValue F x (v, L) = φ x := fun x hx =>
    sub_eq_of_eq_add (hL x hx)
  have hw : E.w m ∉ ⋃ a, (F a).union := fun hm => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact (h.isDiagramFamily a).w_notMem m (hF a ▸ ha)
  refine ⟨(v, L), mem_cutLifts.2 ⟨?_, ?_⟩, hv⟩
  · have hd : Dense (⋂ a, (F a).unionᶜ) := dense_iInter_of_isOpen
      (fun a => (F a).isClosed_union.isOpen_compl) fun a => (F a).dense_compl_union
    refine DFunLike.coe_injective (Continuous.ext_on hd (realClass L).continuous
      (cutClass F v).continuous fun x hx => ?_)
    rw [← compl_iUnion] at hx
    rw [realClass_apply, cutClass_apply, hL x hx, AddCircle.coe_add, add_eq_right]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨φ x, by simp⟩
  · rw [hv _ hw, (hφ ⟨0, by have := h.two_le; omega⟩).2.1 _ (mem_range_self m), Int.cast_zero]

omit hk in
/-- **Guarded families are admissible** when the pairing is zero. -/
theorem AreGuarded.isAdmissible (hg : AreGuarded 0 m .minus c T T') (hT : T ∪ T' = univ) :
    h.multi.IsAdmissible := by
  have : ConnectedSpace E.Surface := E.isOfType.connectedSpace
  obtain ⟨F, hF, hg⟩ := hg
  have hc : ⋃ a, (F a).union = ⋃ a, ⋃ k, range (h.multi.curve a k) := iUnion_congr hF
  refine isAdmissible_of_nonneg fun φ hφ hpos x hx => ?_
  obtain ⟨q, hq, hv⟩ := h.exists_mem_cutLifts_of_isMultiPeriodicDomain (m := m) hF hφ
  rw [← hc] at hpos hx
  have := cutValue_eq_zero hq (hg q hq (fun a ha => absurd (hT ▸ mem_univ a) ha) 0
    (by simp [sidePairing]) (.inr rfl) fun x hx => by rw [hv x hx]; exact_mod_cast hpos x hx) x
  rw [hv x hx] at this
  exact_mod_cast this

/-- **Admissible families are guarded** for the pairing zero, on any sides. -/
theorem AreFamilies.areGuarded_zero (hadm : h.multi.IsAdmissible) (T T' : Set (Fin N)) :
    AreGuarded 0 m f c T T' := by
  obtain ⟨F, hF, hg⟩ := h.areGuarded (χ := 0) (f := f) (m := m) hk hadm univ
  exact ⟨F, hF, fun q hq _ k hk' hP hle => hg q hq (by simp) k (by simpa [sidePairing] using hk') hP
    hle⟩

end Guards

variable {ι : Type*} {β : ι → CircleFamily E} {σ : Fin N → ι} {i : ι}

variable (m) in
/-- The families `c` are those of an admissible multi-diagram, and the family `a` is related to the
one of its side `σ a`. -/
def IsAdmissibleFamily (β : ι → CircleFamily E) (c : Fin N → CircleFamily E) (σ : Fin N → ι) :
    Prop :=
  ∃ h : AreFamilies E c, h.multi.IsAdmissible ∧
    ∀ a, AreEquivalentFamilies (E.w m) (β (σ a)) (c a)

/-- Such families are guarded for the pairing zero, with any side as the lower one. -/
theorem isAdmissibleFamily_iff (hk : E.k = 1) (o : ι) :
    IsAdmissibleFamily m β c σ ↔ IsGuardedFamily 0 m β o c σ :=
  ⟨fun ⟨h, hadm, hj⟩ => ⟨h, hj, h.areGuarded_zero hk hadm _ _⟩,
    fun h => ⟨h.areFamilies, h.isGuarded.isAdmissible h.areFamilies (by
      rw [← preimage_union, union_compl_self, preimage_univ]), h.joined⟩⟩

namespace IsAdmissibleFamily

/-- Some of the families. -/
theorem comp (h : IsAdmissibleFamily m β c σ) (hk : E.k = 1) {e : Fin n → Fin N} (he : Injective e)
    (hn : 2 ≤ n) : IsAdmissibleFamily m β (c ∘ e) (σ ∘ e) :=
  (isAdmissibleFamily_iff hk (σ (e ⟨0, by omega⟩))).2
    (((isAdmissibleFamily_iff hk _).1 h).comp he hn)

/-- Three of the families. -/
theorem triple (h : IsAdmissibleFamily m β c σ) (hk : E.k = 1) {i j l : Fin N} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) :
    IsAdmissibleFamily m ![β (σ i), β (σ j), β (σ l)] ![c i, c j, c l] ![0, 1, 2] := by
  obtain ⟨hc, hadm, -⟩ := h.comp hk (injective_vec₃ hij hjl hil) (by norm_num)
  have e : c ∘ ![i, j, l] = ![c i, c j, c l] := funext fun a => by fin_cases a <;> rfl
  have key : ∀ {c'}, c ∘ ![i, j, l] = c' → ∃ h : AreFamilies E c', h.multi.IsAdmissible := by
    rintro _ rfl
    exact ⟨hc, hadm⟩
  obtain ⟨hc', hadm'⟩ := key e
  refine ⟨hc', hadm', fun a => ?_⟩
  fin_cases a
  exacts [h.choose_spec.2 i, h.choose_spec.2 j, h.choose_spec.2 l]

/-- One family joins two admissible ones. -/
theorem exists_common {c' : Fin n → CircleFamily E} {σ' : Fin n → ι}
    (h : IsAdmissibleFamily m β c σ) (h' : IsAdmissibleFamily m β c' σ') (hk : E.k = 1)
    (hβ : MOV.IsSystem {E.w m} (β i)) : ∃ b,
      IsAdmissibleFamily m β (Fin.snoc c b : Fin (N + 1) → CircleFamily E)
        (Fin.snoc σ i : Fin (N + 1) → ι) ∧
      IsAdmissibleFamily m β (Fin.snoc c' b : Fin (n + 1) → CircleFamily E)
        (Fin.snoc σ' i : Fin (n + 1) → ι) :=
  let ⟨b, hb, hb'⟩ := ((isAdmissibleFamily_iff hk i).1 h).exists_common
    ((isAdmissibleFamily_iff hk i).1 h') hk (by simp) (by simp) hβ
  ⟨b, (isAdmissibleFamily_iff hk i).2 hb, (isAdmissibleFamily_iff hk i).2 hb'⟩

end IsAdmissibleFamily

/-- **Admissible families exist** for four handlebodies. -/
theorem exists_isAdmissibleQuadruple (hk : E.k = 1) (hβ : ∀ i, MOV.IsSystem {E.w m} (β i))
    {j l o : ι} (hij : i ≠ j) : ∃ a b c d, IsAdmissibleFamily m β ![a, b, c, d] ![i, j, l, o] := by
  obtain ⟨a, b, c, hg⟩ := exists_isGuardedFamily (χ := 0) (o := i) (i := j) (j := l) hk (by simp) hβ
    hij.symm
  have hg := (isAdmissibleFamily_iff hk i).2 hg
  obtain ⟨d, hd, -⟩ := hg.exists_common hg hk (hβ o)
  refine ⟨a, b, c, d, ?_⟩
  convert hd using 1 <;> funext x <;> fin_cases x <;> rfl

/-- **Admissible families exist** for three handlebodies. -/
theorem exists_isAdmissibleFamily {β : Fin 3 → CircleFamily E} (hk : E.k = 1)
    (hβ : ∀ i, MOV.IsSystem {E.w m} (β i)) : ∃ c, IsAdmissibleFamily m β c ![0, 1, 2] := by
  obtain ⟨a, b, b', hg⟩ := exists_isGuardedFamily (χ := 0) (o := 0) (i := 1) (j := 2) hk
    (by simp) hβ (by decide)
  exact ⟨_, (isAdmissibleFamily_iff hk 0).2 hg⟩

end FurtherProofs.FloerNaturality
