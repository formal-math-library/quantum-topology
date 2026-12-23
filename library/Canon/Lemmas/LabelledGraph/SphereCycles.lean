/-
Simple cycles of a labelled graph on the sphere separate its faces.
-/
import Canon.Lemmas.LabelledGraph.ConnectedFaces

/-!
# Cycles of labelled graphs on the sphere

On the sphere every simple cycle of a labelled graph separates its faces, whether the graph is
connected or not. The proof counts dimensions over `ZMod 2`: the edge sets that bound a set of faces
are as many as the edge sets that meet every vertex evenly.

## Main results

* `Knot.LabelledGraph.IsSphereFaceMap.range_faceBoundary`: every edge set that meets the vertices
  evenly bounds a set of faces.
* `Knot.LabelledGraph.IsSphereFaceMap.exists_side`: a simple cycle separates the faces.
-/

open Equiv Equiv.Perm Module CombinatorialMapB

namespace Knot.LabelledGraph

variable {V F : Type*} {m : ℕ} {Γ : LabelledGraph V m} {face : V × ZMod m → F}

/-- The corner that follows the next endpoint clockwise. -/
theorem ccwCorner_turn (e : V × ZMod m) : Γ.ccwCorner (Γ.turn e) = Γ.cwCorner e :=
  Γ.cornerEndpoint.symm_apply_apply _

variable (Γ face) in
/-- The boundary of a set of faces: the edges with one side in it. -/
def faceBoundary : (F → ZMod 2) →ₗ[ZMod 2] (V × ZMod m → ZMod 2) :=
  LinearMap.funLeft _ _ (fun e => face (Γ.ccwCorner e)) +
    LinearMap.funLeft _ _ fun e => face (Γ.cwCorner e)

/-- An edge is in the boundary of a set of faces if exactly one of its sides is in the set. -/
theorem faceBoundary_apply (s : F → ZMod 2) (e : V × ZMod m) :
    Γ.faceBoundary face s e = s (face (Γ.ccwCorner e)) + s (face (Γ.cwCorner e)) :=
  rfl

/-- The boundary of a set of faces meets every vertex evenly. -/
theorem IsFaceMap.range_faceBoundary_le [Fintype (V × ZMod m)] (h : Γ.IsFaceMap face) :
    LinearMap.range (Γ.faceBoundary face) ≤ edgeCycles Γ.turn Γ.partner := by
  rintro _ ⟨s, rfl⟩
  refine ⟨?_, fun u hu => ?_⟩
  · rintro _ rfl e
    have h' := h (Γ.partner e)
    rw [Γ.partner_partner] at h'
    rw [faceBoundary_apply, faceBoundary_apply, h', ← h e, add_comm]
  · change dotForm u _ = 0
    simp only [dotForm_apply, faceBoundary_apply, mul_add, Finset.sum_add_distrib]
    rw [← Equiv.sum_comp Γ.turn fun e => u e * s (face (Γ.ccwCorner e))]
    simp only [ccwCorner_turn, hu Γ.turn rfl]
    exact CharTwo.add_self_eq_zero _

/-- Only the empty set and the set of all faces have no boundary. -/
theorem IsSphereFaceMap.finrank_ker_le [Fintype F] (h : Γ.IsSphereFaceMap face) :
    finrank (ZMod 2) (LinearMap.ker (Γ.faceBoundary face)) ≤ 1 := by
  refine finrank_le_one ⟨1, ?_⟩ fun s => ?_
  · ext e
    rw [faceBoundary_apply]
    exact CharTwo.add_self_eq_zero _
  have hs {a b : F} (hab : Γ.SameRegion face ∅ a b) : s.1 a = s.1 b := by
    induction hab with
    | rel a b hab =>
      obtain ⟨e, -, rfl, rfl⟩ := hab
      exact CharTwo.add_eq_zero.1 (congrFun (LinearMap.mem_ker.1 s.2) e)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  cases isEmpty_or_nonempty F with
  | inl _ => exact ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
  | inr hF =>
    obtain ⟨c, -⟩ := h.surjective hF.some
    refine ⟨s.1 (face c), Subtype.ext (funext fun f => ?_)⟩
    obtain ⟨c', rfl⟩ := h.surjective f
    exact (mul_one _).trans (hs (h.connected c c'))

/-- **Even edge sets on the sphere are boundaries.** -/
theorem IsSphereFaceMap.range_faceBoundary [Fintype F] [Fintype (V × ZMod m)] [NeZero m]
    (h : Γ.IsSphereFaceMap face) :
    LinearMap.range (Γ.faceBoundary face) = edgeCycles Γ.turn Γ.partner := by
  classical
  refine Submodule.eq_of_le_of_finrank_le h.isFaceMap.range_faceBoundary_le ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker (Γ.faceBoundary face)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := h.finrank_ker_le
  have h3 := finrank_edgeCycles_le (σ := Γ.turn) Γ.partner_partner Γ.partner_ne_self
  have h4 := two_mul_numOrbits_involution Γ.partner Γ.partner_partner Γ.partner_ne_self
  have h5 : numOrbits {Γ.turn} = Nat.card V := by rw [numOrbits_singleton, card_quotient_turn]
  have h6 : numOrbits {Γ.turn * Γ.partner} = ∑ f, (Γ.boundaryWalks face f).ncard := by
    rw [numOrbits_singleton, h.isFaceMap.sum_ncard_boundaryWalks]
    exact (Nat.card_congr
      (Quotient.congr Γ.cornerEndpoint fun _ _ => Γ.sameCycle_boundaryStep_iff)).symm
  have h7 := h.euler_formula
  simp only [faceEuler, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h7
  have h8 : Fintype.card F + numOrbits {Γ.turn, Γ.partner} ≤
      numOrbits {Γ.turn * Γ.partner} + 1 := by
    let R : (F → ZMod 2) →ₗ[ZMod 2] (V × ZMod m → ZMod 2) :=
      LinearMap.funLeft _ _ fun e => face (Γ.ccwCorner e)
    have hR : finrank (ZMod 2) (LinearMap.range R) = Fintype.card F :=
      (LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective _ _ _
        (h.surjective.comp Γ.cornerEndpoint.symm.surjective))).trans
          (finrank_fintype_fun_eq_card _)
    have hinf : finrank (ZMod 2) (LinearMap.range R ⊓ invariants {Γ.turn, Γ.partner} :
        Submodule _ _) ≤ 1 := by
      refine (Submodule.finrank_mono ?_).trans ((Submodule.finrank_map_le R _).trans h2)
      rintro _ ⟨⟨s, rfl⟩, hs⟩
      refine ⟨s, LinearMap.mem_ker.2 (funext fun e => ?_), rfl⟩
      have he : s (face (Γ.ccwCorner (Γ.turn e))) = s (face (Γ.ccwCorner e)) :=
        hs Γ.turn (Or.inl rfl) e
      rw [faceBoundary_apply, ← ccwCorner_turn, he]
      exact CharTwo.add_self_eq_zero _
    have hsup : finrank (ZMod 2) (LinearMap.range R ⊔ invariants {Γ.turn, Γ.partner} :
        Submodule _ _) ≤ finrank (ZMod 2) (invariants {Γ.turn * Γ.partner}) := by
      refine Submodule.finrank_mono (sup_le ?_ fun x hx => ?_)
      · rintro _ ⟨s, rfl⟩ _ rfl e
        change s (face (Γ.ccwCorner (Γ.turn (Γ.partner e)))) = s (face (Γ.ccwCorner e))
        rw [ccwCorner_turn, h.isFaceMap e]
      · rintro _ rfl e
        exact (hx Γ.turn (Or.inl rfl) _).trans (hx Γ.partner (Or.inr rfl) _)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range R)
      (invariants {Γ.turn, Γ.partner})
    rw [← finrank_invariants, ← finrank_invariants]
    omega
  have h9 : (∑ f, ((Γ.boundaryWalks face f).ncard : ℤ)) =
    ((∑ f, (Γ.boundaryWalks face f).ncard : ℕ) : ℤ) := by push_cast; rfl
  rw [Nat.card_eq_fintype_card (α := V × ZMod m)] at h7
  omega

/-- The sum of the indicators of distinct points. -/
private theorem sum_single {ι D : Type*} [Fintype ι] [DecidableEq D] {f : ι → D}
    (hf : Function.Injective f) (e : D) [Decidable (∃ k, e = f k)] :
    ∑ k, (if e = f k then 1 else 0 : ZMod 2) = if ∃ k, e = f k then 1 else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun h => hj (hf h).symm) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun k _ => if_neg fun h' => h ⟨k, h'⟩

/-- **On the sphere simple cycles separate**: the faces fall into two sides such that an edge has
one face on each side exactly when it is an edge of the cycle. -/
theorem IsSphereFaceMap.exists_side [Fintype F] (h : Γ.IsSphereFaceMap face) {p : ℕ} [NeZero p]
    {d : ZMod p → V × ZMod m} (hd : Γ.IsSimpleCycle d) :
    ∃ side : F → Bool, ∀ e, side (face (Γ.ccwCorner e)) ≠ side (face (Γ.cwCorner e)) ↔
      ∃ k, e = d k ∨ e = Γ.partner (d k) := by
  classical
  obtain ⟨hinj, hnext, hne⟩ := hd
  have := h.finite
  have : Nonempty V := ⟨(d 0).1⟩
  have : NeZero m := ⟨by
    rintro rfl
    exact not_finite (V × ZMod 0)⟩
  have := Fintype.ofFinite (V × ZMod m)
  have hd : Function.Injective d := fun i j hij => hinj (congrArg Prod.fst hij)
  let z : V × ZMod m → ZMod 2 := fun e =>
    ∑ k, ((if e = d k then 1 else 0) + if e = Γ.partner (d k) then 1 else 0)
  have hz : z ∈ edgeCycles Γ.turn Γ.partner := by
    refine ⟨?_, fun u hu => ?_⟩
    · rintro _ rfl e
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : Γ.partner e = d k ↔ e = Γ.partner (d k) := by
        rw [← Γ.partner.injective.eq_iff, Γ.partner_partner]
      simp only [hk, Γ.partner.injective.eq_iff]
      exact add_comm _ _
    · have hu' {a b : V × ZMod m} (hab : a.1 = b.1) : u a = u b := by
        obtain ⟨k, rfl⟩ := Γ.sameCycle_turn_iff.2 hab
        have hk : Γ.turn ^ k ∈ Subgroup.closure {Γ.turn} :=
          zpow_mem (Subgroup.subset_closure (Set.mem_singleton _)) k
        exact (invariants_closure hu hk a).symm
      change dotForm u _ = 0
      simp only [dotForm_apply, z, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hu' (hnext _)]
      rw [← Equiv.sum_comp (Equiv.addRight 1) fun k => u (d k)]
      exact CharTwo.add_self_eq_zero _
  rw [← h.range_faceBoundary] at hz
  obtain ⟨s, hs⟩ := hz
  refine ⟨fun f => decide (s f = 1), fun e => ?_⟩
  have he : s (face (Γ.ccwCorner e)) + s (face (Γ.cwCorner e)) = z e := congrFun hs e
  have hze : z e = if ∃ k, e = d k ∨ e = Γ.partner (d k) then 1 else 0 := by
    have h1 := sum_single hd e
    have h2 := sum_single (f := fun k => Γ.partner (d k)) (Γ.partner.injective.comp hd) e
    have h3 : ¬ ((∃ k, e = d k) ∧ ∃ k, e = Γ.partner (d k)) := by
      rintro ⟨⟨i, rfl⟩, j, hij⟩
      obtain rfl : i = j + 1 := hinj ((congrArg Prod.fst hij).trans (hnext j))
      exact hne j hij.symm
    simp only [z, Finset.sum_add_distrib, h1, h2, exists_or]
    by_cases ha : ∃ k, e = d k <;> by_cases hb : ∃ k, e = Γ.partner (d k)
    · exact absurd ⟨ha, hb⟩ h3
    all_goals simp [ha, hb]
  have hab : ∀ a b : ZMod 2, decide (a = 1) ≠ decide (b = 1) ↔ a + b = 1 := by decide
  rw [hab, he, hze]
  split_ifs with hk <;> simp [hk]

end Knot.LabelledGraph
