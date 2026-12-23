import Canon.Lemmas.FurtherNotions.LevinWen.Constraints
import Canon.Lemmas.FurtherNotions.LevinWen.FarLabels
import Canon.Quantum.CommutingProjectors

/-!
# The terms of the Levin–Wen model are local

The term of a vertex acts on its spin and the labels of the links there, and that of a plaquette on
the same sites of its corners. So the Hamiltonian is a sum of commuting local projectors.

## Main definitions

* `FurtherNotions.LevinWen.Sees`: the sites of a constraint.

## Main results

* `FurtherNotions.LevinWen.support_subset_of_entries`: matrices that see only some sites.
* `FurtherNotions.LevinWen.isCommutingLocalProjectors_term`: the commuting local projectors.
-/

universe v u

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat DaggerCategory StringNet FurtherTheory.StringNet
  Supplements.LevinWen Quantum
open scoped Classical

section Support

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- A matrix whose elements vanish between configurations that differ away from `S` and otherwise
depend only on what the two are on `S` is that of an operator supported on `S`. -/
theorem support_subset_of_entries (S : Finset X) (N : Matrix (∀ x, L x) (∀ x, L x) ℂ)
    (h0 : ∀ x y, (∃ i, i ∉ S ∧ x i ≠ y i) → N x y = 0)
    (h1 : ∀ x y x' y', (∀ i ∈ S, x' i = x i) → (∀ i ∈ S, y' i = y i) → (∀ i, i ∉ S → x i = y i) →
      (∀ i, i ∉ S → x' i = y' i) → N x' y' = N x y) :
    support (Matrix.toEuclideanCLM (𝕜 := ℂ) N) ⊆ (S : Set X) := by
  intro i hi
  refine hi S ?_
  by_cases hX : Nonempty (∀ x, L x)
  · obtain ⟨z⟩ := hX
    let e : (∀ i : S, L i) → ∀ x, L x := fun a x => if hx : x ∈ S then a ⟨x, hx⟩ else z x
    refine ⟨Matrix.of fun a b => N (e a) (e b), ?_⟩
    rw [localOpOn]
    congr 1
    ext x y
    rw [Matrix.of_apply]
    split_ifs with h
    · refine h1 _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) h <;> simp [e, hi]
    · exact h0 x y (by push Not at h; exact h)
  · refine ⟨0, ?_⟩
    have := not_nonempty_iff.1 hX
    exact ContinuousLinearMap.ext fun ψ => WithLp.ofLp_injective 2 (Subsingleton.elim _ _)

end Support

variable {D V E F : Type} [Fintype D] {Γ : CombinatorialMapB D V E F}

/-- A site of the model belongs to a vertex or to a link that ends there. -/
def IsAt (Γ : CombinatorialMapB D V E F) (v : V) : E ⊕ V → Prop
  | Sum.inl e => ∃ h, Γ.vert h = v ∧ Γ.edge h = e
  | Sum.inr w => w = v

/-- The sites that a constraint sees: a vertex with the links that end there, and the same at all
corners of a plaquette. -/
def Sees (Γ : CombinatorialMapB D V E F) : V ⊕ F → E ⊕ V → Prop
  | Sum.inl v, s => IsAt Γ v s
  | Sum.inr p, s => ∃ v, PlaquetteHasVertex Γ p v ∧ IsAt Γ v s

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C] {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  {x y x' y' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} {v : V}

/-- Whether a spin is stable depends on the labels and the spin at its vertex. -/
theorem isStable_congr (h : ∀ t, IsAt Γ v t → y t = x t) : IsStable y v ↔ IsStable x v :=
  forall_congr' fun d => by rw [h (Sum.inr v) rfl, h (Sum.inl (Γ.edge d.1)) ⟨d.1, d.2, rfl⟩]

variable [Fintype V] [Fintype E]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [DaggerCategory C]
  [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- **The plaquette operators are local.** Their matrix elements depend only on what the
configurations are at the corners of the plaquette, if they agree elsewhere. -/
theorem plaquetteEntry_congr {p : F} (h : ∀ t, Sees Γ (Sum.inr p) t → y t = x t)
    (h' : ∀ t, Sees Γ (Sum.inr p) t → y' t = x' t) (hs : ∀ t, y' t = y t ↔ x' t = x t) :
    plaquetteEntry B p y y' = plaquetteEntry B p x x' := by
  have hv := fun v (hv : PlaquetteHasVertex Γ p v) t (ht : IsAt Γ v t) => h t ⟨v, hv, ht⟩
  have hv' := fun v (hv : PlaquetteHasVertex Γ p v) t (ht : IsAt Γ v t) => h' t ⟨v, hv, ht⟩
  unfold plaquetteEntry
  refine dite_congr (propext (and_congr (forall_congr' fun d => imp_congr_right fun _ => hs _)
    (and_congr (forall_congr' fun v => imp_congr_right fun _ => hs _) (forall_congr' fun v =>
      forall_congr' fun hp => and_congr (isStable_congr (hv v hp)) (isStable_congr (hv' v hp))))))
    (fun hh => ?_) fun _ => rfl
  have hl := fun d (hd : PlaquetteHasVertex Γ p (Γ.vert d)) =>
    congrArg ULift.down (hv _ hd (Sum.inl (Γ.edge d)) ⟨d, rfl, rfl⟩)
  have hl' := fun d (hd : PlaquetteHasVertex Γ p (Γ.vert d)) =>
    congrArg ULift.down (hv' _ hd (Sum.inl (Γ.edge d)) ⟨d, rfl, rfl⟩)
  refine (loopAmplitude_congr_near hl hl' (fun v => ?_) fun v => ?_).symm
  · exact frame_heq B.1 (hv v.1 v.2 (Sum.inr v.1) rfl).symm _ _ (boundaryWord_congr_near fun d hd =>
      congrArg (fun a : SimpleClass C => a.out) (hl d (hd ▸ v.2)))
  · exact frame_heq B.1 (hv' v.1 v.2 (Sum.inr v.1) rfl).symm _ _ (boundaryWord_congr_near
      fun d hd => congrArg (fun a : SimpleClass C => a.out) (hl' d (hd ▸ v.2)))

/-- The matrix elements of a constraint depend only on what the configurations are at the sites
that it sees, if they agree elsewhere. -/
theorem constraint_congr (i : V ⊕ F) (h : ∀ t, Sees Γ i t → y t = x t)
    (h' : ∀ t, Sees Γ i t → y' t = x' t) (hs : ∀ t, y' t = y t ↔ x' t = x t) :
    constraint (o := o) (first := first) B i y' y = constraint B i x' x := by
  rcases i with v | p
  · rw [constraint_vertex_apply, constraint_vertex_apply]
    exact if_congr (and_congr (funext_iff.trans ((forall_congr' hs).trans funext_iff.symm))
      (isStable_congr h)) rfl rfl
  · exact plaquetteEntry_congr B h h' hs

/-- The matrix elements of a constraint vanish if the configurations differ at a site that it does
not see. -/
theorem constraint_eq_zero (i : V ⊕ F) {t : E ⊕ V} (ht : ¬ Sees Γ i t) (h : x' t ≠ x t) :
    constraint (o := o) (first := first) B i x' x = 0 := by
  rcases i with v | p
  · exact Matrix.diagonal_apply_ne _ fun e => h (by rw [e])
  · refine plaquetteEntry_eq_zero B fun hh => h ?_
    rcases t with e | v
    · refine hh.1 e fun he => ht ?_
      obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      exact ⟨_, plaquetteHasVertex_of_plaquetteHasLink d he, d, rfl, rfl⟩
    · exact hh.2.1 v fun hv => ht ⟨v, hv, rfl⟩

/-- **The terms of the Hamiltonian are commuting local projectors.** -/
theorem isCommutingLocalProjectors_term [Fintype F] (R : V ⊕ F → Finset (E ⊕ V))
    (hR : ∀ i t, t ∈ R i ↔ Sees Γ i t) :
    IsCommutingLocalProjectors (L := SplitEdgeSite C Γ o first false) R
      fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - constraint (o := o) (first := first) B i) where
  isStarProjection i := (isStarProjection_constraint B i).one_sub.map _
  support_subset i := by
    refine support_subset_of_entries (L := SplitEdgeSite C Γ o first false) (R i)
      (1 - constraint (o := o) (first := first) B i) (fun x y ⟨s, hs, hxy⟩ => ?_)
        fun x y x' y' hx hy h h' => ?_
    · rw [Matrix.sub_apply, Matrix.one_apply_ne fun e => hxy (congrFun e _),
        constraint_eq_zero B i (mt (hR i s).2 hs) hxy, sub_zero]
    · have e : ∀ s, x' s = y' s ↔ x s = y s := fun s => by
        by_cases hs : s ∈ R i
        · rw [hx s hs, hy s hs]
        · exact iff_of_true (h' s hs) (h s hs)
      have e' : x' = y' ↔ x = y := by
        rw [funext_iff, funext_iff]
        exact forall_congr' e
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply,
        if_congr e' rfl rfl, constraint_congr B i (fun t ht => hy _ ((hR i t).2 ht))
          (fun t ht => hx _ ((hR i t).2 ht)) e]
  commute i j := ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
    (commute_constraint B i j))).map _

end FurtherNotions.LevinWen
