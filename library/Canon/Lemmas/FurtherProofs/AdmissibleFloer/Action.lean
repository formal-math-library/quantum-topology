/-
Actions of the homology of a complex through maps of chains.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Tensor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Actions of the homology of a complex

A family of maps of chains from a complex `V` to a complex `W`, indexed by a complex `A`, makes the
homology of `A` act when it is a chain map from the tensor product of `A` and `V`; a chain map to
the tensor product of `A` and `U` makes the dual of the homology act.  The sum of the composites
over a basis of `A` is a chain map, and on homology it is the sum over a basis of the homology
of `A`.  The signs of the tensor products are those of an involution `ε` of `A` that anticommutes
with the differential.

## Main definitions

* `FurtherProofs.AdmissibleFloer.IsAction`: a map of homologies is that of a family of maps.
* `FurtherProofs.AdmissibleFloer.IsCoaction`: the same for a family indexed by the dual.
* `FurtherProofs.AdmissibleFloer.basisSum`: the sum of the composites over a basis.

## Main results

* `FurtherProofs.AdmissibleFloer.exists_isAction`: a family of maps of chains has a map of
  homologies.
* `FurtherProofs.AdmissibleFloer.exists_isCoaction`: so has a family indexed by the dual.
* `FurtherProofs.AdmissibleFloer.exists_homologyMap_eq_sum`: the sum over a basis of the chains is
  on homology the sum over a basis of the homology.
-/

open Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.AdmissibleFloer

variable {A V W U : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {D ε : A →ₗ[ℂ] A} {d : V →ₗ[ℂ] V} {e : W →ₗ[ℂ] W} {f : U →ₗ[ℂ] U}

/-- An operator that anticommutes with the differential acts on the homology. -/
theorem inducedEndomorphism_mk_of_anticommute (hDε : D ∘ₗ ε = -(ε ∘ₗ D))
    (a : LinearMap.ker D) (ha : ε a ∈ LinearMap.ker D) :
    inducedEndomorphism D ε ((boundariesIn D).mkQ a) = (boundariesIn D).mkQ ⟨ε a, ha⟩ := by
  have h (x : A) : D (ε x) = -ε (D x) := LinearMap.congr_fun hDε x
  have h' : ∃ hT : ∀ z ∈ LinearMap.ker D, ε z ∈ LinearMap.ker D,
      boundariesIn D ≤ (boundariesIn D).comap (ε.restrict hT) := by
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [LinearMap.mem_ker, h, LinearMap.mem_ker.1 hz, map_zero, neg_zero]
    · rintro ⟨x, hx⟩ ⟨y, rfl⟩
      exact ⟨-ε y, by rw [map_neg, h, neg_neg]; rfl⟩
  rw [inducedEndomorphism, dif_pos h']
  rfl

/-- The classes of cycles have representatives that depend linearly on them. -/
theorem exists_representatives (D : A →ₗ[ℂ] A) :
    ∃ s : CyclesModBoundaries D →ₗ[ℂ] LinearMap.ker D, ∀ x, (boundariesIn D).mkQ (s x) = x := by
  obtain ⟨s, hs⟩ := (boundariesIn D).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  exact ⟨s, fun x => LinearMap.congr_fun hs x⟩

/-- The map `m` of homologies is that of the family `β` of maps of chains. -/
def IsAction (D : A →ₗ[ℂ] A) (d : V →ₗ[ℂ] V) (e : W →ₗ[ℂ] W) (β : A →ₗ[ℂ] V →ₗ[ℂ] W)
    (m : CyclesModBoundaries D →ₗ[ℂ] CyclesModBoundaries d →ₗ[ℂ] CyclesModBoundaries e) : Prop :=
  ∀ (a : LinearMap.ker D) (v : LinearMap.ker d), ∃ h : β a v ∈ LinearMap.ker e,
    m ((boundariesIn D).mkQ a) ((boundariesIn d).mkQ v) = (boundariesIn e).mkQ ⟨β a v, h⟩

/-- A bilinear map from cycles that vanishes on boundaries is one of the homologies. -/
theorem exists_bilinear_mk {X : Type*} [AddCommGroup X] [Module ℂ X]
    (B : LinearMap.ker D →ₗ[ℂ] LinearMap.ker d →ₗ[ℂ] X) (h₁ : ∀ a ∈ boundariesIn D, B a = 0)
    (h₂ : ∀ a, ∀ v ∈ boundariesIn d, B a v = 0) :
    ∃ m : CyclesModBoundaries D →ₗ[ℂ] CyclesModBoundaries d →ₗ[ℂ] X,
      ∀ a v, m ((boundariesIn D).mkQ a) ((boundariesIn d).mkQ v) = B a v := by
  obtain ⟨s, hs⟩ := exists_representatives D
  obtain ⟨t, ht⟩ := exists_representatives d
  refine ⟨B.compl₁₂ s t, fun a v => ?_⟩
  have ha := h₁ _ ((Submodule.Quotient.eq _).1 (hs ((boundariesIn D).mkQ a)))
  have hv := h₂ a _ ((Submodule.Quotient.eq _).1 (ht ((boundariesIn d).mkQ v)))
  rw [map_sub, sub_eq_zero] at ha hv
  rw [LinearMap.compl₁₂_apply, ha, hv]

/-- **Actions.** A chain map from a tensor product makes the homology of the first factor act. -/
theorem exists_isAction (hε : ε ∘ₗ ε = LinearMap.id) (hDε : D ∘ₗ ε = -(ε ∘ₗ D))
    {β : A →ₗ[ℂ] V →ₗ[ℂ] W} (hβ : ∀ a v, e (β a v) = β (D a) v + β (ε a) (d v)) :
    ∃ m, IsAction D d e β m := by
  have hc (a : LinearMap.ker D) (v : LinearMap.ker d) : β a v ∈ LinearMap.ker e := by
    rw [LinearMap.mem_ker, hβ, LinearMap.mem_ker.1 a.2, LinearMap.mem_ker.1 v.2]
    simp
  let B : LinearMap.ker D →ₗ[ℂ] LinearMap.ker d →ₗ[ℂ] CyclesModBoundaries e :=
    LinearMap.mk₂ ℂ (fun a v => (boundariesIn e).mkQ ⟨β a v, hc a v⟩)
      (fun a b v => by rw [← map_add]; congr 1; ext; simp)
      (fun c a v => by rw [← map_smul]; congr 1; ext; simp)
      (fun a v w => by rw [← map_add]; congr 1; ext; simp)
      (fun c a v => by rw [← map_smul]; congr 1; ext; simp)
  suffices h : (∀ a ∈ boundariesIn D, B a = 0) ∧ ∀ a, ∀ v ∈ boundariesIn d, B a v = 0 by
    obtain ⟨m, hm⟩ := exists_bilinear_mk B h.1 h.2
    exact ⟨m, fun a v => ⟨hc a v, hm a v⟩⟩
  constructor
  · rintro ⟨a, ha⟩ ⟨b, rfl⟩
    refine LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).2 ⟨β b v, ?_⟩
    rw [hβ, LinearMap.mem_ker.1 v.2, map_zero, add_zero]
    rfl
  · rintro a ⟨v, hv⟩ ⟨w, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨β (ε a) w, ?_⟩
    have h1 : D (ε a) = -ε (D a) := LinearMap.congr_fun hDε a
    have h2 : ε (ε (a : A)) = a := LinearMap.congr_fun hε a
    rw [hβ, h1, h2, LinearMap.mem_ker.1 a.2]
    simp

/-- The map `m` of homologies is that of the family `γ` of maps of chains. -/
def IsCoaction (D : A →ₗ[ℂ] A) (e : W →ₗ[ℂ] W) (f : U →ₗ[ℂ] U) (γ : Dual ℂ A →ₗ[ℂ] W →ₗ[ℂ] U)
    (m : Dual ℂ (CyclesModBoundaries D) →ₗ[ℂ] CyclesModBoundaries e →ₗ[ℂ] CyclesModBoundaries f) :
    Prop :=
  ∀ (ψ : Dual ℂ (CyclesModBoundaries D)) (φ : Dual ℂ A), φ ∘ₗ D = 0 →
    (∀ a : LinearMap.ker D, ψ ((boundariesIn D).mkQ a) = φ a) →
    ∀ w : LinearMap.ker e, ∃ h : γ φ w ∈ LinearMap.ker f,
      m ψ ((boundariesIn e).mkQ w) = (boundariesIn f).mkQ ⟨γ φ w, h⟩

/-- **Actions of the dual.** A chain map to a tensor product makes the dual of the homology of the
first factor act. -/
theorem exists_isCoaction (hD : D ∘ₗ D = 0) (hε : ε ∘ₗ ε = LinearMap.id)
    (hDε : D ∘ₗ ε = -(ε ∘ₗ D)) {γ : Dual ℂ A →ₗ[ℂ] W →ₗ[ℂ] U}
    (hγ : ∀ φ w, γ φ (e w) = γ (φ ∘ₗ D) w + f (γ (φ ∘ₗ ε) w)) :
    ∃ m, IsCoaction D e f γ m := by
  have hc {φ : Dual ℂ A} (hφ : φ ∘ₗ D = 0) (w : LinearMap.ker e) : γ φ w ∈ LinearMap.ker f := by
    have h := hγ (φ ∘ₗ ε) w
    rw [LinearMap.mem_ker.1 w.2, map_zero, LinearMap.comp_assoc, LinearMap.comp_assoc, hε,
      LinearMap.comp_id, ← neg_eq_iff_eq_neg.2 hDε, LinearMap.comp_neg, ← LinearMap.comp_assoc, hφ,
      LinearMap.zero_comp, neg_zero, map_zero, LinearMap.zero_apply, zero_add] at h
    exact h.symm
  obtain ⟨-, π, -, -, hπD, -, hπ, -⟩ := exists_homotopy_homology hD
  obtain ⟨t, ht⟩ := exists_representatives e
  have h0 (ψ : Dual ℂ (CyclesModBoundaries D)) : (ψ ∘ₗ π) ∘ₗ D = 0 := by
    rw [LinearMap.comp_assoc, hπD, LinearMap.comp_zero]
  let C : Dual ℂ (CyclesModBoundaries D) →ₗ[ℂ] LinearMap.ker e →ₗ[ℂ] CyclesModBoundaries f :=
    LinearMap.mk₂ ℂ (fun ψ w => (boundariesIn f).mkQ ⟨γ (ψ ∘ₗ π) w, hc (h0 ψ) w⟩)
      (fun a b v => by rw [← map_add]; congr 1; ext; simp [LinearMap.add_comp])
      (fun c a v => by rw [← map_smul]; congr 1; ext; simp [LinearMap.smul_comp])
      (fun a v w => by rw [← map_add]; congr 1; ext; simp)
      (fun c a v => by rw [← map_smul]; congr 1; ext; simp)
  refine ⟨C.compl₂ t, fun ψ φ hφ hψ w => ⟨hc hφ w, ?_⟩⟩
  obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 (ht ((boundariesIn e).mkQ w))
  obtain ⟨χ, hχ⟩ : ψ ∘ₗ π - φ ∈ LinearMap.range D.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro a ha
    rw [LinearMap.sub_apply, LinearMap.comp_apply, hπ ⟨a, ha⟩, hψ, sub_self]
  refine (Submodule.Quotient.eq _).2 ⟨γ ((ψ ∘ₗ π) ∘ₗ ε) u - γ (χ ∘ₗ ε) w, ?_⟩
  have h1 := hγ (ψ ∘ₗ π) u
  have h2 := hγ χ w
  have h3 := LinearMap.congr_fun (congrArg γ hχ) (w : W)
  rw [h0, map_zero, LinearMap.zero_apply, zero_add, hu] at h1
  rw [LinearMap.mem_ker.1 w.2, map_zero] at h2
  change f _ = γ (ψ ∘ₗ π) (t _ : W) - γ φ w
  change γ (χ ∘ₗ D) w = _ at h3
  rw [map_sub, ← h1, eq_neg_of_add_eq_zero_right h2.symm, h3]
  simp

section Sums

variable {ι : Type*} [Fintype ι] (β : A →ₗ[ℂ] V →ₗ[ℂ] W) (γ : Dual ℂ A →ₗ[ℂ] W →ₗ[ℂ] U)
  (b : Basis ι ℂ A)

/-- The sum over a basis of the chains `A` of the composites, with an operator of `A` between. -/
def basisSum (X : A →ₗ[ℂ] A) : V →ₗ[ℂ] U := ∑ i, γ (b.coord i) ∘ₗ β (X (b i))

/-- The sum over a basis is that of any way to write the operator by forms and vectors. -/
theorem basisSum_eq {κ : Type*} [Fintype κ] {X : A →ₗ[ℂ] A} {φ : κ → Dual ℂ A} {x : κ → A}
    (h : ∀ a, X a = ∑ l, φ l a • x l) : basisSum β γ b X = ∑ l, γ (φ l) ∘ₗ β (x l) := by
  ext v
  have h1 (l : κ) : γ (φ l) (β (x l) v) = ∑ i, φ l (b i) • γ (b.coord i) (β (x l) v) := by
    conv_lhs => rw [← b.sum_dual_apply_smul_coord (φ l)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [basisSum, h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, h1]
  exact Finset.sum_comm

theorem basisSum_comp (X Y : A →ₗ[ℂ] A) :
    basisSum β γ b (Y ∘ₗ X) = ∑ i, γ (b.coord i ∘ₗ X) ∘ₗ β (Y (b i)) :=
  basisSum_eq β γ b fun a => by
    conv_lhs => rw [LinearMap.comp_apply, ← b.sum_repr (X a), map_sum]
    simp

theorem basisSum_add (X Y : A →ₗ[ℂ] A) :
    basisSum β γ b (X + Y) = basisSum β γ b X + basisSum β γ b Y := by
  simp [basisSum, LinearMap.comp_add, Finset.sum_add_distrib]

variable {β γ}

/-- The differentials of the sum over a basis. -/
theorem comp_basisSum (hβ : ∀ a v, e (β a v) = β (D a) v + β (ε a) (d v))
    (hγ : ∀ φ w, γ φ (e w) = γ (φ ∘ₗ D) w + f (γ (φ ∘ₗ ε) w)) (Y : A →ₗ[ℂ] A) :
    f ∘ₗ basisSum β γ b (Y ∘ₗ ε) = basisSum β γ b (D ∘ₗ Y) + basisSum β γ b (ε ∘ₗ Y) ∘ₗ d -
      basisSum β γ b (Y ∘ₗ D) := by
  rw [basisSum_comp β γ b ε, basisSum_comp β γ b D, eq_sub_iff_add_eq]
  ext v
  simp only [basisSum, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add, ← hβ, hγ, add_comm]

/-- **The sum over the generators of a neck** may be taken over the homology. -/
theorem exists_homologyMap_eq_sum (hD : D ∘ₗ D = 0) (hDε : D ∘ₗ ε = -(ε ∘ₗ D))
    {β : A →ₗ[ℂ] V →ₗ[ℂ] W} (hβ : ∀ a v, e (β a v) = β (D a) v + β (ε a) (d v))
    {γ : Dual ℂ A →ₗ[ℂ] W →ₗ[ℂ] U}
    (hγ : ∀ φ w, γ φ (e w) = γ (φ ∘ₗ D) w + f (γ (φ ∘ₗ ε) w)) {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ A) {m₁ : CyclesModBoundaries D →ₗ[ℂ] CyclesModBoundaries d →ₗ[ℂ]
      CyclesModBoundaries e} (h₁ : IsAction D d e β m₁)
    {m₂ : Dual ℂ (CyclesModBoundaries D) →ₗ[ℂ] CyclesModBoundaries e →ₗ[ℂ] CyclesModBoundaries f}
    (h₂ : IsCoaction D e f γ m₂) :
    ∃ hT : f ∘ₗ (∑ i, γ (b.coord i) ∘ₗ β (ε (b i))) = (∑ i, γ (b.coord i) ∘ₗ β (ε (b i))) ∘ₗ d,
      ∀ {κ : Type*} [Fintype κ] (c : Basis κ ℂ (CyclesModBoundaries D)) x, homologyMap _ hT x =
        ∑ j, m₂ (c.coord j) (m₁ (inducedEndomorphism D ε (c j)) x) := by
  have hT : f ∘ₗ basisSum β γ b ε = basisSum β γ b ε ∘ₗ d := by
    simpa using comp_basisSum b hβ hγ LinearMap.id
  refine ⟨hT, fun {κ} _ c x => ?_⟩
  obtain ⟨v, rfl⟩ := (boundariesIn d).mkQ_surjective x
  obtain ⟨s, π, K, hs, hπD, hπs, hπ, hK⟩ := exists_homotopy_homology hD
  have hs' (x : CyclesModBoundaries D) : s x ∈ LinearMap.ker D := LinearMap.congr_fun hs x
  have hj (j : κ) : ∃ h : γ (c.coord j ∘ₗ π) (β (ε (s (c j))) v) ∈ LinearMap.ker f,
      m₂ (c.coord j) (m₁ (inducedEndomorphism D ε (c j)) ((boundariesIn d).mkQ v)) =
        (boundariesIn f).mkQ ⟨_, h⟩ := by
    have h1 : ε (s (c j)) ∈ LinearMap.ker D := by
      have h2 : D (ε (s (c j))) = -ε (D (s (c j))) := LinearMap.congr_fun hDε _
      rw [LinearMap.mem_ker, h2, LinearMap.mem_ker.1 (hs' _), map_zero, neg_zero]
    obtain ⟨h3, h4⟩ := h₁ ⟨_, h1⟩ v
    obtain ⟨h5, h6⟩ := h₂ (c.coord j) (c.coord j ∘ₗ π)
      (by rw [LinearMap.comp_assoc, hπD, LinearMap.comp_zero])
      (fun a => congrArg (c.coord j) (hπ a).symm) ⟨_, h3⟩
    refine ⟨h5, ?_⟩
    rw [← h6, ← h4, ← inducedEndomorphism_mk_of_anticommute hDε ⟨_, hs' (c j)⟩, ← hπ]
    exact congrArg (fun x => m₂ _ (m₁ (inducedEndomorphism D ε x) _))
      (LinearMap.congr_fun hπs (c j)).symm
  choose h hm using hj
  have h1 := LinearMap.congr_fun (comp_basisSum b hβ hγ (ε ∘ₗ K)) (v : V)
  have h2 : ε + D ∘ₗ ε ∘ₗ K = ε ∘ₗ s ∘ₗ π + (ε ∘ₗ K) ∘ₗ D := by
    rw [← LinearMap.comp_assoc, hDε, LinearMap.neg_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← sub_eq_add_neg, sub_eq_iff_eq_add, add_assoc, add_comm (ε ∘ₗ K ∘ₗ D), ← LinearMap.comp_add,
      hK, ← LinearMap.comp_add, add_sub_cancel, LinearMap.comp_id]
  have h3 := congrArg (basisSum β γ b) h2
  rw [basisSum_add, basisSum_add, basisSum_eq β γ b (X := ε ∘ₗ s ∘ₗ π)
    (φ := fun j => c.coord j ∘ₗ π) (x := fun j => ε (s (c j))) fun a => by
      conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, ← c.sum_repr (π a)]
      simp only [map_sum, map_smul]
      rfl] at h3
  simp only [hm, ← map_sum]
  refine (Submodule.Quotient.eq _).2 ⟨-basisSum β γ b ((ε ∘ₗ K) ∘ₗ ε) v, ?_⟩
  have h4 := LinearMap.congr_fun h3 (v : V)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.mem_ker.1 v.2, map_zero, add_zero] at h1 h4
  rw [map_neg, h1]
  change _ = basisSum β γ b ε v - (LinearMap.ker f).subtype _
  rw [map_sum, neg_sub, sub_eq_sub_iff_add_eq_add, eq_comm, h4]
  exact add_comm _ _

end Sums

end FurtherProofs.AdmissibleFloer

end
