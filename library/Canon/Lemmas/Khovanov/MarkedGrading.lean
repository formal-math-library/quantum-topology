/-
A graded cyclic space of markings has a basis of labellings in the quantum degrees.
-/
import Canon.Lemmas.Khovanov.MarkedBasis
import Canon.Lemmas.Khovanov.MarkedCubeMaps
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Graded bases of labellings

Let a space be graded, let commuting operators lower the degree by a fixed positive step and let
one vector generate under them.  Then every nonzero vector of the top degree generates as well.
So if the pieces have the dimensions of the labellings of the circles of a state by quantum
degree, and the operators are constant on circles and square to zero, the labellings give a basis
in which each lies in the piece of its degree.

## Main results

* `KhovanovB.CubeCommutes.generates_of_mem_top`
* `KhovanovB.exists_labelling_basis_mem_qDegree`
-/

open Finset

namespace KhovanovB

namespace CubeCommutes

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **A nonzero vector of the top degree generates.** -/
theorem generates_of_mem_top (x : X → Module.End K V) (P : ℤ → Submodule K V) (hP : iSupIndep P)
    (htop : iSup P = ⊤) {δ t b : ℤ} (hδ : 0 < δ) (hx : ∀ e q, ∀ v ∈ P q, x e v ∈ P (q - δ))
    (hle : ∀ q, t < q → P q = ⊥) (hge : ∀ q, q < b → P q = ⊥) (v : V)
    (hgen : ∀ S : Submodule K V, v ∈ S → (∀ e, ∀ u ∈ S, x e u ∈ S) → S = ⊤)
    {u : V} (hu : u ∈ P t) (hu₀ : u ≠ 0) :
    ∀ S : Submodule K V, u ∈ S → (∀ e, ∀ z ∈ S, x e z ∈ S) → S = ⊤ := by
  let F : ℕ → Submodule K V := fun n => ⨆ q ≤ t - n, P q
  have hF₀ : F 0 = ⊤ := top_unique <| htop ▸ iSup_le fun q => by
    by_cases hq : q ≤ t - (0 : ℕ)
    · exact le_iSup₂_of_le q hq le_rfl
    · rw [hle q (by simpa using hq)]
      exact bot_le
  let I : Submodule K V := ⨆ e, LinearMap.range (x e)
  -- one step of an operator lowers the filtration
  have hstep : ∀ n e, (F n).map (x e) ≤ F (n + 1) := fun n e => by
    rw [Submodule.map_iSup]
    refine iSup_le fun q => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hq => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact Submodule.mem_iSup_of_mem (q - δ) (Submodule.mem_iSup_of_mem (by push_cast; omega)
      (hx e q z hz))
  have hI : I ≤ F 1 := iSup_le fun e => by
    rw [← Submodule.map_top, ← hF₀]
    exact hstep 0 e
  have hspan : K ∙ v ⊔ I = ⊤ :=
    hgen _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)) fun e z _ =>
      Submodule.mem_sup_right (Submodule.mem_iSup_of_mem e ⟨z, rfl⟩)
  have hv : v ∈ K ∙ u ⊔ I := by
    obtain ⟨a, ha, m, hm, he⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top : u ∈ K ∙ v ⊔ I)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at he
      refine hu₀ (Submodule.disjoint_def.1 (hP t) u hu ?_)
      refine ((hI.trans (iSup₂_le fun q hq => ?_)) (he ▸ hm))
      exact le_iSup₂_of_le q (by omega) le_rfl
    have : v = c⁻¹ • u - c⁻¹ • m := by
      rw [← he, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, add_sub_cancel_right]
    rw [this]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hm))
  intro S huS hS
  have hsup : S ⊔ I = ⊤ := by
    have hle' : K ∙ u ⊔ I ≤ S ⊔ I :=
      sup_le_sup ((Submodule.span_singleton_le_iff_mem u S).2 huS) le_rfl
    exact top_unique (hspan ▸ sup_le ((Submodule.span_singleton_le_iff_mem v _).2 (hle' hv))
      le_sup_right)
  have key : ∀ n, S ⊔ F n = ⊤ := by
    intro n
    induction n with
    | zero => rw [hF₀, sup_top_eq]
    | succ n ih =>
      refine top_unique (hsup ▸ sup_le le_sup_left (iSup_le fun e => ?_))
      rw [← Submodule.map_top, ← ih, Submodule.map_sup]
      refine sup_le_sup ?_ (hstep n e)
      rintro _ ⟨z, hz, rfl⟩
      exact hS e z hz
  have h := key (t - b + 1).toNat
  rwa [show F (t - b + 1).toNat = ⊥ from iSup₂_eq_bot.2 fun q hq => hge q (by omega),
    sup_bot_eq] at h

end CubeCommutes

open Diagram

variable {K : Type*} [Field K] {D : PD} {V : Type*} [AddCommGroup V] [Module K V]

/-- The extreme quantum degrees of a state. -/
theorem qDegree_mem_Icc (s : D.State) (ℓ : D.Circle s → Bool) :
    stateHeight s - Fintype.card (D.Circle s) ≤ (⟨s, ℓ⟩ : EnhancedState D).qDegree ∧
      (⟨s, ℓ⟩ : EnhancedState D).qDegree ≤ stateHeight s + Fintype.card (D.Circle s) := by
  have h₁ := card_le_univ (univ.filter fun C : D.Circle s => ℓ C = false)
  have h₂ := card_le_univ (univ.filter fun C : D.Circle s => ℓ C = true)
  simp only [EnhancedState.qDegree, EnhancedState.height, stateHeight]
  omega

/-- **A graded cyclic space of markings has a basis of labellings in the quantum degrees.** -/
theorem exists_labelling_basis_mem_qDegree (s : D.State) (x : D.Edge → Module.End K V)
    (hsq : ∀ e, x e * x e = 0) (hcomm : ∀ e e', Commute (x e) (x e'))
    (hcircle : ∀ e e', D.circleOf s e = D.circleOf s e' → x e = x e') (v : V)
    (hgen : ∀ S : Submodule K V, v ∈ S → (∀ e, ∀ u ∈ S, x e u ∈ S) → S = ⊤)
    (P : ℤ → Submodule K V) (hP : iSupIndep P) (htop : iSup P = ⊤)
    (hfin : ∀ q, Module.Finite K (P q))
    (hrank : ∀ q, Module.finrank K (P q) =
      Fintype.card {ℓ : D.Circle s → Bool // (⟨s, ℓ⟩ : EnhancedState D).qDegree = q})
    (hx : ∀ e q, ∀ u ∈ P q, x e u ∈ P (q - 2)) :
    ∃ b : Module.Basis (D.Circle s → Bool) K V,
      CubeCommutes.ActsByMarking (D.circleOf s) x b ∧
        ∀ ℓ, b ℓ ∈ P (⟨s, ℓ⟩ : EnhancedState D).qDegree := by
  classical
  let q : (D.Circle s → Bool) → ℤ := fun ℓ => (⟨s, ℓ⟩ : EnhancedState D).qDegree
  let Q : Finset ℤ := univ.image q
  have hbot : ∀ k ∉ Q, P k = ⊥ := fun k hk => by
    have := hfin k
    refine Submodule.finrank_eq_zero.1 ((hrank k).trans (Fintype.card_eq_zero_iff.2 ⟨fun l => ?_⟩))
    exact hk (mem_image.2 ⟨l.1, mem_univ _, l.2⟩)
  -- the dimension of the whole space
  have hint : DirectSum.IsInternal fun k : Q => P k := by
    refine DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.2
      ⟨hP.comp Subtype.val_injective, top_unique (htop ▸ iSup_le fun k => ?_)⟩
    by_cases hk : k ∈ Q
    · exact le_iSup (fun k : Q => P k) ⟨k, hk⟩
    · rw [hbot k hk]
      exact bot_le
  have hdim : Module.finrank K V = 2 ^ Fintype.card (D.Circle s) := by
    have := fun k : Q => hfin k
    rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun k : Q => P k) hint).finrank_eq,
      Module.finrank_directSum]
    simp only [hrank]
    rw [Finset.sum_coe_sort Q fun k => Fintype.card {ℓ // q ℓ = k}]
    simp only [Fintype.card_subtype]
    rw [← card_eq_sum_card_image, card_univ, Fintype.card_fun, Fintype.card_bool]
  let t : ℤ := stateHeight s + Fintype.card (D.Circle s)
  have ht : q (fun _ => false) = t := by
    simp only [q, t, EnhancedState.qDegree, EnhancedState.height, stateHeight]
    simp
    ring
  obtain ⟨u, hu, hu₀⟩ : ∃ u ∈ P t, u ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    have := hrank t
    rw [h, finrank_bot, eq_comm, Fintype.card_eq_zero_iff] at this
    exact this.false ⟨fun _ => false, ht⟩
  obtain ⟨b, hb₀, hb⟩ := CubeCommutes.exists_labelling_basis (D.circleOf_surjective s) x hsq hcomm
    hcircle u (CubeCommutes.generates_of_mem_top x P hP htop two_pos hx
      (b := stateHeight s - Fintype.card (D.Circle s))
      (fun k hk => hbot k fun h => by
        obtain ⟨l, -, rfl⟩ := mem_image.1 h
        have := (qDegree_mem_Icc s l).2
        simp only [q, t] at *
        omega)
      (fun k hk => hbot k fun h => by
        obtain ⟨l, -, rfl⟩ := mem_image.1 h
        have := (qDegree_mem_Icc s l).1
        simp only [q, t] at *
        omega) v hgen hu hu₀) hdim
  refine ⟨b, hb, fun ℓ => ?_⟩
  have h := CubeCommutes.labelling_mem (D.circleOf_surjective s) hb P (-2) t (hb₀ ▸ hu)
    (fun e k z hz => hx e k z hz) ℓ
  convert h using 2
  have hc : ((univ.filter fun C => ℓ C = false).card : ℤ) +
      (univ.filter fun C => ℓ C = true).card = Fintype.card (D.Circle s) := by
    rw [← Nat.cast_add, ← card_union_of_disjoint
      (disjoint_filter.2 fun C _ h => by simp [h]), ← filter_or]
    simp
  simp only [t, EnhancedState.qDegree, EnhancedState.height, stateHeight, nsmul_eq_mul]
  omega

end KhovanovB
