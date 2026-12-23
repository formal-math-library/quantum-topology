/-
The Čech complex of a constant ring.
-/
import Canon.Lemmas.FieldTheory.WeissDescentCriterion
import Canon.Lemmas.FurtherNotions.CompletedDescent.Cech
import Canon.Lemmas.FurtherNotions.CompletedDescent.Examples
import Canon.Lemmas.FurtherNotions.CompletedDescent.Filtration
import Mathlib.Topology.Instances.Nat

/-!
# The Čech complex of a constant ring

The constant prefactorization algebra of a ring satisfies descent for Weiss covers with plain direct
sums.  A finite family of elements of the ring, one for each member of a cover, gives a cochain of
the Čech complex, and its image on the whole is the sum.

* `FurtherNotions.PrefactorizationAlgebra.ConstantRing.satisfiesCompletedWeissDescent`: descent.
* `FurtherNotions.PrefactorizationAlgebra.ConstantRing.cochain`: the cochain of a family.
* `FurtherNotions.PrefactorizationAlgebra.ConstantRing.cechAugmentation_cochain`: its image.
-/

open TopologicalSpace

noncomputable section

namespace FurtherNotions.PrefactorizationAlgebra.ConstantRing

/-- The finite sets of natural numbers are a Weiss cover. -/
theorem exists_isWeissCover : ∃ V : Finset ℕ → Opens ℕ, (⊤ : Opens ℕ).IsWeissCover V :=
  ⟨fun s => ⟨s, isOpen_discrete _⟩, fun _ => le_top, fun s _ => ⟨s, subset_rfl⟩⟩

/-- Constant coefficients satisfy descent: the elements of subgroups of a group, the same on every
open and in degrees that are bounded above, with the zero differential. -/
theorem satisfiesSeriesDescent_constant {X G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {S : ℤ → AddSubgroup G} (hS : ∃ N, ∀ q, N < q → S q = ⊥) :
    SatisfiesSeriesDescent (fun (_ : Opens X) q => {x : Unit → G | x () ∈ S q}) 0 := by
  obtain ⟨N, hN⟩ := hS
  refine satisfiesSeriesDescent_of_exact (T := fun _ q _ => S q) (dep := fun _ => ∅)
    ⟨fun _ _ _ => le_rfl, fun _ => ⟨N, fun _ => hN⟩, fun _ _ _ _ _ => zero_mem _,
      fun _ _ _ _ _ _ => (add_zero 0).symm, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    (fun U q x => ⟨fun hx _ => hx, fun hx => hx ()⟩) fun U ι V hV q a => ?_
  obtain ⟨j, -⟩ := hV.2 ∅ (by simp)
  have hmem {p : ℕ} (f : Cech.Chain ι G p) (hf : ∀ J, f J ∈ S q) (J : Fin (p + 2) → ι) :
      Cech.contraction (R := ℤ) {j} (fun _ => LinearMap.id) p f J ∈ S q := by
    classical
    rw [← f.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine sum_mem fun J' _ => ?_
    rw [Cech.contraction_single, Finset.sum_singleton, Finsupp.single_apply]
    split_ifs
    · exact hf J'
    · exact zero_mem _
  exact ⟨fun p f hf h0 => ⟨_, hmem f hf, Cech.boundary_contraction {j} (fun _ => LinearMap.id) f
    (fun J _ => by simp) h0⟩, fun f hf h0 => ⟨_, hmem f hf, Cech.boundary_contraction_zero {j}
    (fun _ => LinearMap.id) f (fun J _ => by simp) h0⟩, fun y hy =>
    ⟨Finsupp.single (fun _ => j) y, fun J => by
      classical
      rw [Finsupp.single_apply]
      split_ifs
      · exact hy
      · exact zero_mem _, by simp [Cech.augmentation]⟩⟩

variable (A : Type) [CommRing A] [Algebra ℝ A]

variable {A} in
/-- The elements of the ring are in degree zero. -/
theorem mem_S_iff {U : Opens ℕ} {p : ℤ} {a : A} : a ∈ (ringData ℕ A).S U p ↔ p ≠ 0 → a = 0 := by
  change a ∈ (if p = 0 then (⊤ : Submodule ℝ A) else ⊥) ↔ _
  split_ifs with h <;> simp [h]

/-- The elements of the ring, as families with one member. -/
def single (U : Opens ℕ) (p : ℤ) : ((ringData ℕ A).algebra.obj U).X p →ₗ[ℝ] Unit → A :=
  (LinearMap.pi fun _ => LinearMap.id).comp ((ringData ℕ A).S U p).subtype

theorem isAlgebraOfElements_single : (ringData ℕ A).algebra.IsAlgebraOfElements (single A)
    (fun U p => {x | x () ∈ (ringData ℕ A).S U p}) 1 (fun x y => x * y) 0 where
  injective _ _ _ _ h := Subtype.ext (congrFun h ())
  range_eq U p := Set.ext fun x => ⟨fun ⟨a, ha⟩ => ha ▸ Subtype.property
    (p := (· ∈ (ringData ℕ A).S U p)) a, fun hx => ⟨⟨x (), hx⟩, rfl⟩⟩
  map_extend _ _ _ := rfl
  map_d U p a := by
    rw [d_eq_zero rfl, map_zero]
    rfl
  map_mul _ _ _ _ _ _ _ _ _ := rfl
  map_one := rfl

theorem plainFiltration_eq : plainFiltration (ringData ℕ A).algebra = fun k U p =>
    {x | ∀ a : Unit, 0 < k → single A U p x a = 0} := by
  funext k U p
  ext x
  refine ⟨fun h _ hk => congrArg Subtype.val (h.resolve_left hk.ne'), fun h =>
    k.eq_zero_or_pos.imp_right fun hk => Subtype.ext (h () hk)⟩

/-- **A constant ring satisfies descent** with plain direct sums. -/
theorem satisfiesCompletedWeissDescent : SatisfiesCompletedWeissDescent (ringData ℕ A).algebra
    (plainFiltration (ringData ℕ A).algebra) := by
  rw [plainFiltration_eq]
  refine satisfiesCompletedWeissDescent_of_elements (wt := fun _ => 0)
    (isCompleteFiltration_of_elements (wt := fun _ => 0) (isAlgebraOfElements_single A)
      (fun k r x hx a ha => by rw [Pi.smul_apply, hx a ha, smul_zero]) (fun _ _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ x _ y _ j k hx hy a ha => ?_) fun U p x hx _ => hx 1)
    (isAlgebraOfElements_single A) (fun _ => Set.toFinite _) fun k => ?_
  · obtain hj | hk : 0 < j ∨ 0 < k := by omega
    · rw [Pi.mul_apply, hx a hj, zero_mul]
    · rw [Pi.mul_apply, hy a hk, mul_zero]
  let S (q : ℤ) : AddSubgroup A :=
    { carrier := {x | x ∈ (ringData ℕ A).S ⊥ q ∧ ∀ _ : Unit, 0 < k → x = 0}
      add_mem' := fun hx hy =>
        ⟨add_mem hx.1 hy.1, fun a h => by rw [hx.2 a h, hy.2 a h, add_zero]⟩
      zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
      neg_mem' := fun hx => ⟨neg_mem hx.1, fun a h => by rw [hx.2 a h, neg_zero]⟩ }
  exact satisfiesSeriesDescent_constant (S := S) ⟨0, fun q hq => (AddSubgroup.eq_bot_iff_forall _).2
    fun _ hx => mem_S_iff.1 hx.1 hq.ne'⟩

variable {A} {ι : Type} (V : ι → Opens ℕ) (g : ι → A)

/-- The family with the element `g j` on the member `V j` and zero on intersections of more. -/
def cochain : CechFamily (ringData ℕ A).algebra V := fun p => match p with
  | 0 => fun i => Pi.single 0 (ringElement _ (g (i 0)))
  | _ + 1 => 0

variable {V g}

/-- It has degree zero. -/
theorem cochain_eq_zero (p : ℕ) (i : Fin (p + 1) → ι) (q : ℤ) (hq : q ≠ 0 + p) :
    cochain V g p i q = 0 := by
  obtain _ | p := p
  · exact Pi.single_eq_of_ne (by simpa using hq) _
  · rfl

/-- Its component on one member. -/
theorem cochain_zero (j : ι) : cochain V g 0 (fun _ => j) 0 = ringElement _ (g j) :=
  Pi.single_eq_same _ _

/-- Its nonzero components lie on the members with a nonzero element. -/
theorem eq_of_cochain_ne_zero {σ : Σ p : ℕ, Fin (p + 1) → ι} {q : ℤ}
    (h : cochain V g σ.1 σ.2 q ≠ 0) : ∃ j, g j ≠ 0 ∧ σ = ⟨0, fun _ => j⟩ := by
  obtain ⟨_ | p, i⟩ := σ
  · refine ⟨i 0, fun h0 => h ?_, congrArg (Sigma.mk 0) (funext fun k => by rw [Fin.eq_zero k])⟩
    change Pi.single (M := fun q => ((ringData ℕ A).algebra.obj (⨅ k, V (i k))).X q) 0
      (ringElement _ (g (i 0))) q = 0
    rw [h0, show ringElement (⨅ k, V (i k)) (0 : A) = 0 from rfl, Pi.single_zero, Pi.zero_apply]
  · exact (h rfl).elim

/-- With plain direct sums the sum of a finite family is its sum. -/
theorem filteredSum_plainFiltration {F : PrefactorizationAlgebra ℝ ℕ} {U : Opens ℕ} {q : ℤ}
    {f : ι → (F.obj U).X q} (hf : f.support.Finite) :
    filteredSum (fun k => plainFiltration F k U q) f = ∑ᶠ j, f j := by
  refine filteredSum_eq (fun k => ?_) (fun a ha => (ha 1).resolve_left one_ne_zero)
    fun k => ⟨hf.toFinset, fun t ht => Or.inr ?_⟩
  · obtain rfl | hk := eq_or_ne k 0
    · exact ⟨⊤, (Set.eq_univ_of_forall fun _ => Or.inl rfl).symm⟩
    · exact ⟨⊥, Set.ext fun a => ⟨Or.inr, fun h => h.resolve_left hk⟩⟩
  · rw [finsum_eq_sum_of_support_subset f fun j hj => ht (hf.mem_toFinset.2 hj), sub_self]

/-- Its image on an open set is the sum of the elements. -/
theorem cechAugmentation_cochain {U : Opens ℕ} (hV : ∀ j, V j ≤ U) (hg : g.support.Finite) :
    cechAugmentation (ringData ℕ A).algebra (plainFiltration _) V hV (cochain V g) 0 =
      ringElement U (∑ᶠ j, g j) := by
  have h0 {j : ι} (h : ringElement U (g j) ≠ 0) : g j ≠ 0 := fun hj => h (by rw [hj]; rfl)
  refine (filteredSum_plainFiltration (hg.subset fun j hj => h0 ?_)).trans (Subtype.ext ?_)
  · intro h
    refine hj ?_
    dsimp only
    rw [cochain_zero]
    exact h
  · simp only [cochain_zero]
    exact ((ringData ℕ A).S U 0).subtype.toAddMonoidHom.map_finsum (hg.subset fun j hj => h0 hj)

end FurtherNotions.PrefactorizationAlgebra.ConstantRing
